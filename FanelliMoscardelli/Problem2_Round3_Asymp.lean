module

public import FanelliMoscardelli.Problem2_Defs
public import FanelliMoscardelli.Problem2_Bounds
public import FanelliMoscardelli.Problem2_Upper_Tutte
public import FanelliMoscardelli.Problem2_Upper
public import FanelliMoscardelli.Problem2_Upper_CaseIb
public import FanelliMoscardelli.Problem2_Upper_UltraIb
public import FanelliMoscardelli.Problem2_Round3

/-!
# Problem 2 Round 3: Multi-Cycle Theory (Theorems 2A & 2B) and Sparse-`M₁` Closure (Theorem 3)

Formalizes in Lean 4 core (`Init` only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`):
1. **Cycle Decomposition (`cycleDecomp_aux`)**: Any derangement bijection `f : U₀ → U₀` with no
   2-cycles decomposes `U₀` into pairwise disjoint `f`-cycles of length `≥ 3`.
2. **`even_multicycle_rank1_forcing` (Theorem 2A)**: Generalizes `even_rank1_forcing` to
   arbitrary multi-cycle `f : U₀ → U₀` (any even cycles `≥ 4` and `2c + 1 ≥ 1` odd cycles).
   If any `u₀ ∈ U₀` has `2 ≤ P'.rank (f u₀) u₀`, then `admitsKStable P' (m - 1)`.
3. **`admitsKStable_of_zeroAsym_altPath_multicycle` (Theorem 2B + Theorem 1)**: Under
   `∀ v ∈ U₀, P'.rank v (f⁻¹ v) = 1`, any `0-Asym` alternating path `u₀ - v₁ = ... = w_r - z`
   whose active pairs `(u₀, w_r), (v₁, z), (v₁, w_r)` do not block extends to a global
   `(m - 1)`-stable matching across arbitrary even and odd cycles of `f`.
-/

@[expose] public section

namespace StableRoommates

/-! ### 1. General Cycle Decomposition for `f : U₀ → U₀` -/

private def iterF {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterF f n x)

private theorem iterF_add {α : Type} (f : α → α) :
    ∀ (a b : Nat) (x : α), iterF f (a + b) x = iterF f a (iterF f b x)
  | 0, _, _ => by simp [iterF]
  | a + 1, b, x => by
    rw [show (a + 1) + b = (a + b) + 1 by omega]
    simp only [iterF]
    rw [iterF_add f a b x]

private theorem iterF_mem_of_closed {α : Type} (f : α → α) (S : List α)
    (hclosed : ∀ y ∈ S, f y ∈ S) {x : α} (hx : x ∈ S) :
    ∀ n : Nat, iterF f n x ∈ S
  | 0 => hx
  | n + 1 => hclosed _ (iterF_mem_of_closed f S hclosed hx n)

private theorem iterF_inj_cancel {α : Type} (f : α → α) (S : List α)
    (hclosed : ∀ y ∈ S, f y ∈ S)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    ∀ n : Nat, iterF f n x = iterF f n y → x = y
  | 0, h => h
  | n + 1, h => by
    have hxn := iterF_mem_of_closed f S hclosed hx n
    have hyn := iterF_mem_of_closed f S hclosed hy n
    exact iterF_inj_cancel f S hclosed hinj hx hy n (hinj _ hxn _ hyn h)

private theorem exists_period_of_closed {α : Type} [DecidableEq α] (f : α → α) (S : List α)
    (hclosed : ∀ y ∈ S, f y ∈ S)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    {x : α} (hx : x ∈ S) :
    ∃ L : Nat, 1 ≤ L ∧ L ≤ S.length ∧ iterF f L x = x := by
  let orb := (List.range (S.length + 1)).map (fun j => iterF f j x)
  have hnot_nd : ¬ orb.Nodup := by
    intro hnd
    have hsub : ∀ y ∈ orb, y ∈ S := by
      intro y hy
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      exact iterF_mem_of_closed f S hclosed hx j
    have hle := list_nodup_length_le hnd hsub
    simp only [orb, List.length_map, List.length_range] at hle
    omega
  have hdup_nd : ∀ (l : List Nat) (g : Nat → α), l.Nodup →
      ¬ (l.map g).Nodup → ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ g i = g j := by
    intro l g hnd hnot
    induction l with
    | nil => exact absurd List.nodup_nil hnot
    | cons a as ih =>
      have hnd' := List.nodup_cons.mp hnd
      rw [List.map_cons, List.nodup_cons] at hnot
      by_cases hm : g a ∈ as.map g
      · obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
        have hab : a ≠ b := fun h => hnd'.1 (h ▸ hb)
        exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ hb, hab, hba.symm⟩
      · have hnot' : ¬ (as.map g).Nodup := fun hnd2 => hnot ⟨hm, hnd2⟩
        obtain ⟨i, hi, j, hj, hij, hge⟩ := ih hnd'.2 hnot'
        exact ⟨i, List.mem_cons_of_mem _ hi, j, List.mem_cons_of_mem _ hj, hij, hge⟩
  obtain ⟨i, hi, j, hj, hij, heq⟩ := hdup_nd (List.range (S.length + 1)) (fun j => iterF f j x)
    List.nodup_range hnot_nd
  rw [List.mem_range] at hi hj
  by_cases hlt : i < j
  · refine ⟨j - i, by omega, by omega, ?_⟩
    have hadd : iterF f i (iterF f (j - i) x) = iterF f i x := by
      rw [← iterF_add f i (j - i) x, show i + (j - i) = j by omega]
      exact heq.symm
    exact iterF_inj_cancel f S hclosed hinj (iterF_mem_of_closed f S hclosed hx (j - i)) hx i hadd
  · have hlt' : j < i := by omega
    refine ⟨i - j, by omega, by omega, ?_⟩
    have hadd : iterF f j (iterF f (i - j) x) = iterF f j x := by
      rw [← iterF_add f j (i - j) x, show j + (i - j) = i by omega]
      exact heq
    exact iterF_inj_cancel f S hclosed hinj (iterF_mem_of_closed f S hclosed hx (i - j)) hx j hadd

private theorem findMinPeriod_exists {α : Type} (f : α → α) (x : α)
    (bd : Nat) (hex : ∃ L : Nat, 1 ≤ L ∧ L ≤ bd ∧ iterF f L x = x) :
    ∃ L : Nat, 1 ≤ L ∧ L ≤ bd ∧ iterF f L x = x ∧
      ∀ L' : Nat, 1 ≤ L' → L' < L → iterF f L' x ≠ x := by
  induction bd with
  | zero =>
    obtain ⟨L, h1, h0, _⟩ := hex
    omega
  | succ bd' ih =>
    by_cases hex' : ∃ L : Nat, 1 ≤ L ∧ L ≤ bd' ∧ iterF f L x = x
    · obtain ⟨L, h1, hle, hL, hmin⟩ := ih hex'
      exact ⟨L, h1, by omega, hL, hmin⟩
    · obtain ⟨L, h1, hle, hL⟩ := hex
      have hLeq : L = bd' + 1 := by
        apply Classical.byContradiction
        intro hne
        exact hex' ⟨L, h1, by omega, hL⟩
      subst hLeq
      exact ⟨bd' + 1, h1, Nat.le_refl _, hL, fun L' h1' hlt' hL' => hex' ⟨L', h1', by omega, hL'⟩⟩

/-- Structure of a directed `f`-cycle `C` of length `≥ 3`. -/
def IsFCycle {α : Type} (f : α → α) (C : List α) : Prop :=
  C.Nodup ∧ 3 ≤ C.length ∧
  ∀ (i : Nat) (hi : i < C.length),
    f (C[i]'hi) = C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))

private theorem orbitCycle_exists {α : Type} [DecidableEq α] (f : α → α) (S : List α)
    (hclosed : ∀ y ∈ S, f y ∈ S)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    (hno1 : ∀ y ∈ S, f y ≠ y)
    (hno2 : ∀ y ∈ S, f (f y) ≠ y)
    {x : α} (hx : x ∈ S) :
    ∃ C : List α, IsFCycle f C ∧ C[0]? = some x ∧
      (∀ y ∈ C, y ∈ S) ∧ (∀ y ∈ C, f y ∈ C) ∧
      (∀ y ∈ S, y ∉ C → f y ∉ C) := by
  obtain ⟨L, hL1, hLbd, hLx, hLmin⟩ :=
    findMinPeriod_exists f x S.length (exists_period_of_closed f S hclosed hinj hx)
  have hL3 : 3 ≤ L := by
    by_cases h1 : L = 1
    · rw [h1] at hLx; exact absurd hLx (hno1 x hx)
    · by_cases h2 : L = 2
      · rw [h2] at hLx; exact absurd hLx (hno2 x hx)
      · omega
  let C : List α := (List.range L).map (fun j => iterF f j x)
  have hC_len : C.length = L := by simp [C]
  have hC_nd : C.Nodup := by
    apply nodup_map_inj_on _ List.nodup_range
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    by_cases hab : a = b
    · exact hab
    · by_cases hlt : a < b
      · exfalso
        have hadd : iterF f a (iterF f (b - a) x) = iterF f a x := by
          rw [← iterF_add f a (b - a) x, show a + (b - a) = b by omega]
          exact heq.symm
        have hper := iterF_inj_cancel f S hclosed hinj (iterF_mem_of_closed f S hclosed hx (b - a)) hx a hadd
        exact hLmin (b - a) (by omega) (by omega) hper
      · exfalso
        have hadd : iterF f b (iterF f (a - b) x) = iterF f b x := by
          rw [← iterF_add f b (a - b) x, show b + (a - b) = a by omega]
          exact heq
        have hper := iterF_inj_cancel f S hclosed hinj (iterF_mem_of_closed f S hclosed hx (a - b)) hx b hadd
        exact hLmin (a - b) (by omega) (by omega) hper
  have hC_step : ∀ (i : Nat) (hi : i < C.length),
      f (C[i]'hi) = C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
    intro i hi
    have hiL : i < L := by simpa [hC_len] using hi
    have hci : C[i]'hi = iterF f i x := by simp [C]
    rw [hci]
    by_cases hlast : i + 1 < L
    · have hmod : (i + 1) % C.length = i + 1 := by rw [hC_len]; exact Nat.mod_eq_of_lt hlast
      have hcnext : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = iterF f (i + 1) x := by
        simp only [C, hmod, List.getElem_map, List.getElem_range]
      rw [hcnext]
      rfl
    · have hi_eq : i + 1 = L := by omega
      have hmod : (i + 1) % C.length = 0 := by rw [hC_len, hi_eq, Nat.mod_self]
      have hc0 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = iterF f 0 x := by
        simp only [C, hmod, List.getElem_map, List.getElem_range]
      rw [hc0]
      change iterF f (i + 1) x = x
      rw [hi_eq, hLx]
  have hC_sub : ∀ y ∈ C, y ∈ S := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact iterF_mem_of_closed f S hclosed hx j
  have hC_closed : ∀ y ∈ C, f y ∈ C := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    rw [List.mem_range] at hj
    have hstep := hC_step j (by rw [hC_len]; exact hj)
    have hcj : C[j]'(by rw [hC_len]; exact hj) = iterF f j x := by simp [C]
    rw [hcj] at hstep
    rw [hstep]
    exact List.getElem_mem (Nat.mod_lt _ (by omega))
  have hC_out : ∀ y ∈ S, y ∉ C → f y ∉ C := by
    intro y hy hyn hfy
    obtain ⟨j, hj, hj_eq⟩ := List.mem_map.mp hfy
    rw [List.mem_range] at hj
    let prev := (j + L - 1) % L
    have hprev_lt : prev < L := Nat.mod_lt _ (by omega)
    have hprev_C : iterF f prev x ∈ C := List.mem_map.mpr ⟨prev, List.mem_range.mpr hprev_lt, rfl⟩
    have hprev_S : iterF f prev x ∈ S := hC_sub _ hprev_C
    have hfprev : f (iterF f prev x) = iterF f j x := by
      have hs := hC_step prev (by rw [hC_len]; exact hprev_lt)
      have hc1 : C[prev]'(by rw [hC_len]; exact hprev_lt) = iterF f prev x := by simp [C]
      have hmod : (prev + 1) % C.length = j := by
        rw [hC_len]; dsimp [prev]
        by_cases hj0 : j = 0
        · subst hj0
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
            show L - 1 + 1 = L by omega, Nat.mod_self]
        · rw [show j + L - 1 = (j - 1) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : j - 1 < L), show j - 1 + 1 = j by omega,
            Nat.mod_eq_of_lt hj]
      have hc2 : C[(prev + 1) % C.length]'(Nat.mod_lt _ (by omega)) = iterF f j x := by
        simp only [C, hmod, List.getElem_map, List.getElem_range]
      rw [hc1, hc2] at hs
      exact hs
    have hy_eq : y = iterF f prev x := hinj y hy _ hprev_S (hj_eq.symm.trans hfprev.symm)
    exact hyn (hy_eq ▸ hprev_C)
  refine ⟨C, ⟨hC_nd, by omega, hC_step⟩, ?_, hC_sub, hC_closed, hC_out⟩
  have h0 : 0 < C.length := by rw [hC_len]; omega
  simp [C, List.getElem?_eq_getElem h0, iterF]

/-- Decompose any `f`-closed `Nodup` list `S` into pairwise disjoint `f`-cycles. -/
private theorem cycleDecomp_aux {α : Type} [DecidableEq α] (f : α → α) :
    ∀ (bd : Nat) (S : List α), S.length ≤ bd → S.Nodup →
      (∀ y ∈ S, f y ∈ S) →
      (∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) →
      (∀ y ∈ S, f y ≠ y) →
      (∀ y ∈ S, f (f y) ≠ y) →
      ∃ Cs : List (List α),
        (∀ C ∈ Cs, IsFCycle f C) ∧
        (Cs.flatten.Nodup) ∧
        (∀ y : α, y ∈ Cs.flatten ↔ y ∈ S)
  | 0, [], _, _, _, _, _, _ => ⟨[], fun _ h => absurd h (by simp), List.nodup_nil, fun y => by simp⟩
  | 0, _ :: _, hbd, _, _, _, _, _ => by simp at hbd
  | bd + 1, [], _, _, _, _, _, _ => ⟨[], fun _ h => absurd h (by simp), List.nodup_nil, fun y => by simp⟩
  | bd + 1, x :: xs, hbd, hS_nd, hclosed, hinj, hno1, hno2 => by
    let S := x :: xs
    obtain ⟨C, hC_cyc, hC0, hC_sub, _, hC_out⟩ :=
      orbitCycle_exists f S hclosed hinj hno1 hno2 List.mem_cons_self
    let S' := S.filter (fun y => decide (y ∉ C))
    have hS'_nd : S'.Nodup := hS_nd.filter _
    have hS'_sub_er : ∀ y ∈ S', y ∈ S.erase x := by
      intro y hy
      have hy' := List.mem_filter.mp hy
      simp only [decide_eq_true_eq] at hy'
      have hxC : x ∈ C := by
        have hlen := hC_cyc.2.1
        cases C with
        | nil => simp at hlen
        | cons c0 cs =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hC0
          rw [hC0]; exact List.mem_cons_self
      exact (List.Nodup.mem_erase_iff hS_nd).mpr ⟨fun heq => hy'.2 (heq ▸ hxC), hy'.1⟩
    have hS'_len : S'.length ≤ bd := by
      have hle := list_nodup_length_le hS'_nd hS'_sub_er
      rw [List.length_erase_of_mem List.mem_cons_self] at hle
      simp only [S, List.length_cons] at hle hbd
      omega
    have hS'_closed : ∀ y ∈ S', f y ∈ S' := by
      intro y hy
      have hy' := List.mem_filter.mp hy
      simp only [decide_eq_true_eq] at hy'
      exact List.mem_filter.mpr ⟨hclosed y hy'.1, by simp [hC_out y hy'.1 hy'.2]⟩
    have hS'_inj : ∀ a ∈ S', ∀ b ∈ S', f a = f b → a = b :=
      fun a ha b hb => hinj a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
    have hS'_no1 : ∀ y ∈ S', f y ≠ y := fun y hy => hno1 y (List.mem_filter.mp hy).1
    have hS'_no2 : ∀ y ∈ S', f (f y) ≠ y := fun y hy => hno2 y (List.mem_filter.mp hy).1
    obtain ⟨Cs, hCs_cyc, hCs_nd, hCs_mem⟩ :=
      cycleDecomp_aux f bd S' hS'_len hS'_nd hS'_closed hS'_inj hS'_no1 hS'_no2
    refine ⟨C :: Cs, ?_, ?_, ?_⟩
    · intro D hD
      rcases List.mem_cons.mp hD with rfl | hD'
      · exact hC_cyc
      · exact hCs_cyc D hD'
    · rw [List.flatten_cons, List.nodup_append]
      refine ⟨hC_cyc.1, hCs_nd, fun a ha b hb heq => ?_⟩
      subst heq
      have hb' := (hCs_mem a).mp hb
      have hb_f := List.mem_filter.mp hb'
      simp only [decide_eq_true_eq] at hb_f
      exact hb_f.2 ha
    · intro y
      rw [List.flatten_cons, List.mem_append, hCs_mem y]
      constructor
      · intro hy
        rcases hy with hy1 | hy2
        · exact hC_sub y hy1
        · exact (List.mem_filter.mp hy2).1
      · intro hy
        by_cases hyC : y ∈ C
        · exact Or.inl hyC
        · exact Or.inr (List.mem_filter.mpr ⟨hy, by simp [hyC]⟩)

/-! ### 2. Cycle-Rotation & Pair-Partition Helpers -/

private def fAdjPairs {α : Type} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: fAdjPairs rest

private theorem pairsVerts_fAdjPairs {n : Nat} :
    ∀ (l : List (Fin n)), l.length % 2 = 0 → pairsVerts (fAdjPairs l) = l
  | [], _ => rfl
  | [_], h => by simp at h
  | _ :: _ :: rest, h => by
    have hrest : rest.length % 2 = 0 := by simp at h; omega
    simp [fAdjPairs, pairsVerts, pairsVerts_fAdjPairs rest hrest]

private theorem fAdjPairs_step_f {n : Nat} (f : Fin n → Fin n) :
    ∀ (l : List (Fin n)), l.length % 2 = 0 →
      (∀ (i : Nat) (hi : i + 1 < l.length), f (l[i]'(by omega)) = l[i + 1]'hi) →
      ∀ p ∈ fAdjPairs l, p.2 = f p.1
  | [], _, _, _, hp => by cases hp
  | [_], h, _, _, _ => by simp at h
  | a :: b :: rest, h, hstep, p, hp => by
    have hrest_ev : rest.length % 2 = 0 := by simp at h; omega
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (hstep 0 (by simp)).symm
    · exact fAdjPairs_step_f f rest hrest_ev (fun i hi => by
        have hs := hstep (i + 2) (by simp at hi ⊢; omega)
        simpa using hs) p hp'

private def rotList {α : Type} (C : List α) (s : Nat) (hpos : 0 < C.length) : List α :=
  (List.range C.length).map (fun j => C[(s + j) % C.length]'(Nat.mod_lt _ hpos))

private theorem rotList_len {α : Type} (C : List α) (s : Nat) (hpos : 0 < C.length) :
    (rotList C s hpos).length = C.length := by
  simp [rotList]

private theorem getElem_inj_of_nodup {α : Type} :
    ∀ (l : List α), l.Nodup → ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j
  | [], _, i, _, hi, _, _ => by simp at hi
  | a :: as, hnd, 0, 0, _, _, _ => rfl
  | a :: as, hnd, 0, j + 1, _, hj, heq => by
    have hnd' := List.nodup_cons.mp hnd
    have hm : a ∈ as := by rw [show a = (a :: as)[0]'(by simp) from rfl, heq]; exact List.getElem_mem (by simp at hj; omega)
    exact absurd hm hnd'.1
  | a :: as, hnd, i + 1, 0, hi, _, heq => by
    have hnd' := List.nodup_cons.mp hnd
    have hm : a ∈ as := by rw [show a = (a :: as)[0]'(by simp) from rfl, ← heq]; exact List.getElem_mem (by simp at hi; omega)
    exact absurd hm hnd'.1
  | a :: as, hnd, i + 1, j + 1, hi, hj, heq => by
    have hnd' := List.nodup_cons.mp hnd
    congr 1
    exact getElem_inj_of_nodup as hnd'.2 i j (by simp at hi; omega) (by simp at hj; omega) heq

private theorem rotList_isFCycle {α : Type} {f : α → α} {C : List α} (hC : IsFCycle f C)
    (s : Nat) :
    let hpos : 0 < C.length := by have := hC.2.1; omega
    let R := rotList C s hpos
    IsFCycle f R ∧ (∀ y : α, y ∈ R ↔ y ∈ C) ∧
    R[0]'(by rw [rotList_len]; exact hpos) = C[s % C.length]'(Nat.mod_lt _ hpos) := by
  have hpos : 0 < C.length := by have := hC.2.1; omega
  dsimp only
  have hnd : (rotList C s hpos).Nodup := by
    apply nodup_map_inj_on _ List.nodup_range
    intro j1 hj1 j2 hj2 heq
    rw [List.mem_range] at hj1 hj2
    have hidx : (s + j1) % C.length = (s + j2) % C.length :=
      getElem_inj_of_nodup C hC.1 ((s + j1) % C.length) ((s + j2) % C.length)
        (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) heq
    have hmod_eq : ∀ a b : Nat, a < C.length → b < C.length →
        (s + a) % C.length = (s + b) % C.length → a = b := by
      intro a b ha hb h
      rw [Nat.add_mod s a C.length, Nat.add_mod s b C.length] at h
      have hs := Nat.mod_lt s hpos
      have hla_or : s % C.length + a < C.length ∨ C.length ≤ s % C.length + a := by omega
      have hlb_or : s % C.length + b < C.length ∨ C.length ≤ s % C.length + b := by omega
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
      rcases hla_or with hla | hla <;> rcases hlb_or with hlb | hlb
      · rw [Nat.mod_eq_of_lt hla, Nat.mod_eq_of_lt hlb] at h; omega
      · have hmb : (s % C.length + b) % C.length = s % C.length + b - C.length := by
          rw [Nat.mod_eq_sub_mod hlb, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt hla, hmb] at h; omega
      · have hma : (s % C.length + a) % C.length = s % C.length + a - C.length := by
          rw [Nat.mod_eq_sub_mod hla, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt hlb, hma] at h; omega
      · have hma : (s % C.length + a) % C.length = s % C.length + a - C.length := by
          rw [Nat.mod_eq_sub_mod hla, Nat.mod_eq_of_lt (by omega)]
        have hmb : (s % C.length + b) % C.length = s % C.length + b - C.length := by
          rw [Nat.mod_eq_sub_mod hlb, Nat.mod_eq_of_lt (by omega)]
        rw [hma, hmb] at h; omega
    exact hmod_eq j1 j2 hj1 hj2 hidx
  have hstep : ∀ (i : Nat) (hi : i < (rotList C s hpos).length),
      f ((rotList C s hpos)[i]'hi) =
        (rotList C s hpos)[(i + 1) % (rotList C s hpos).length]'(Nat.mod_lt _ (by rw [rotList_len]; exact hpos)) := by
    intro i hi
    have hiC : i < C.length := by simpa [rotList_len] using hi
    have hr1 : (rotList C s hpos)[i]'hi = C[(s + i) % C.length]'(Nat.mod_lt _ hpos) := by simp [rotList]
    have hidx_next : ((i + 1) % (rotList C s hpos).length) < C.length := by
      rw [rotList_len]; exact Nat.mod_lt _ hpos
    have hr2 : (rotList C s hpos)[(i + 1) % (rotList C s hpos).length]'(Nat.mod_lt _ (by rw [rotList_len]; exact hpos)) =
        C[(s + (i + 1) % C.length) % C.length]'(Nat.mod_lt _ hpos) := by
      simp [rotList, rotList_len]
    rw [hr1, hr2]
    have hs := hC.2.2 ((s + i) % C.length) (Nat.mod_lt _ hpos)
    have hmod_eq : ((s + i) % C.length + 1) % C.length = (s + (i + 1) % C.length) % C.length := by
      rw [Nat.add_mod ((s + i) % C.length) 1 C.length, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod s ((i + 1) % C.length) C.length, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_assoc s i 1]
    rw [hs]
    congr 1
  have hmem : ∀ y : α, y ∈ rotList C s hpos ↔ y ∈ C := by
    intro y
    constructor
    · intro hy
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      exact List.getElem_mem _
    · intro hy
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy
      let j := (idx + C.length - s % C.length) % C.length
      have hj : j < C.length := Nat.mod_lt _ hpos
      have hmod : (s + j) % C.length = idx := by
        have hdiv := Nat.div_add_mod s C.length
        have hs' := Nat.mod_lt s hpos
        have h1 : (s + j) % C.length = (s + (idx + C.length - s % C.length)) % C.length := by
          dsimp [j]
          rw [Nat.add_mod s _ C.length, Nat.mod_mod, ← Nat.add_mod]
        have h2 : s + (idx + C.length - s % C.length) = idx + C.length * (s / C.length + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h1, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hidx]
      refine List.mem_map.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
      congr 1
  refine ⟨⟨hnd, by rw [rotList_len]; exact hC.2.1, hstep⟩, hmem, ?_⟩
  simp [rotList]

private theorem cycle_consecutive_pairs_of_f {n : Nat} {f : Fin n → Fin n}
    {C : List (Fin n)} (hC : IsFCycle f C) :
    ∀ (i : Nat) (hi : i + 1 < C.length), f (C[i]'(by omega)) = C[i + 1]'hi := by
  intro i hi
  have hs := hC.2.2 i (by omega)
  have hm : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hi
  have hc : C[(i + 1) % C.length]'(Nat.mod_lt _ (by have := hC.2.1; omega)) = C[i + 1]'hi := by
    congr 1
  rw [hc] at hs
  exact hs

private theorem cycle_preimage_mem {α : Type} [DecidableEq α] {f : α → α} {C : List α}
    (hC : IsFCycle f C) (hinj : ∀ a ∈ C, ∀ b ∈ C, f a = f b → a = b)
    {y : α} (hy : y ∈ C) {o : α} (ho : o ∈ C) (hf : f y = o) :
    ∀ (k : Nat) (hk : k < C.length), C[k]'hk = o →
      y = C[(k + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := hC.2.1; omega)) := by
  intro k hk hko
  have hpos : 0 < C.length := by have := hC.2.1; omega
  let prev := (k + C.length - 1) % C.length
  have hprev : prev < C.length := Nat.mod_lt _ hpos
  have hs := hC.2.2 prev hprev
  have hmod : (prev + 1) % C.length = k := by
    dsimp [prev]
    rw [Nat.add_mod _ 1 C.length, Nat.mod_mod, ← Nat.add_mod]
    by_cases hk0 : k = 0
    · subst hk0; simp [show C.length - 1 + 1 = C.length by omega]
    · rw [show k + C.length - 1 + 1 = k + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have hfeq : f (C[prev]'hprev) = o := by
    rw [hs]
    have hc : C[(prev + 1) % C.length]'(Nat.mod_lt _ hpos) = C[k]'hk := by congr 1
    rw [hc, hko]
  exact hinj y hy (C[prev]'hprev) (List.getElem_mem hprev) (hf.trans hfeq.symm)

/-! ### 3. Unified Cycle-Partition Lemma for `U₀ \ {u₀}` -/

private theorem pairsVerts_append_gen {n : Nat} :
    ∀ (A B : List (Fin n × Fin n)), pairsVerts (A ++ B) = pairsVerts A ++ pairsVerts B
  | [], _ => rfl
  | _ :: as, B => by simp only [List.cons_append, pairsVerts, pairsVerts_append_gen as B]

private theorem mem_pairsVerts_gen {n : Nat} :
    ∀ (ps : List (Fin n × Fin n)) (x : Fin n),
      x ∈ pairsVerts ps ↔ ∃ p ∈ ps, x = p.1 ∨ x = p.2
  | [], _ => by simp [pairsVerts]
  | (a, b) :: rest, x => by
    simp only [pairsVerts, List.mem_cons]
    constructor
    · intro h
      rcases h with rfl | rfl | h
      · exact ⟨(x, b), Or.inl rfl, Or.inl rfl⟩
      · exact ⟨(a, x), Or.inl rfl, Or.inr rfl⟩
      · obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts_gen rest x).mp h
        exact ⟨p, Or.inr hp, hpx⟩
    · rintro ⟨p, hp, hpx⟩
      rcases hp with rfl | hp
      · rcases hpx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((mem_pairsVerts_gen rest x).mpr ⟨p, hp, hpx⟩))

private theorem fAdjPairs_last_pair_snd {n : Nat} :
    ∀ (l : List (Fin n)) (hl : l.length % 2 = 0) (hne : l ≠ []),
      ∃ p ∈ fAdjPairs l, p.2 = l[l.length - 1]'(by
        cases l with
        | nil => exact absurd rfl hne
        | cons _ _ => simp)
  | [], _, hne => absurd rfl hne
  | [_], hl, _ => by simp at hl
  | [a, b], _, _ => ⟨(a, b), List.mem_cons_self, rfl⟩
  | [_, _, _], hl, _ => by simp at hl
  | a :: b :: c :: d :: rest, hl, _ => by
    have hrest_ev : (c :: d :: rest).length % 2 = 0 := by simp at hl ⊢; omega
    obtain ⟨p, hp, hps⟩ := fAdjPairs_last_pair_snd (c :: d :: rest) hrest_ev (by simp)
    refine ⟨p, List.mem_cons_of_mem _ hp, ?_⟩
    simpa [List.length_cons] using hps

private theorem u0_cycle_pairing_step {n : Nat} (f : Fin n → Fin n)
    (C : List (Fin n)) (hC : IsFCycle f C)
    (hinj : ∀ a ∈ C, ∀ b ∈ C, f a = f b → a = b)
    (u0 : Fin n) (bad : Fin n) :
    (u0 ∈ C →
      ∃ (fP : List (Fin n × Fin n)) (orps : List (Fin n)),
        (pairsVerts fP ++ orps).Nodup ∧
        (∀ x, x ∈ pairsVerts fP ∨ x ∈ orps ↔ x ∈ C ∧ x ≠ u0) ∧
        (∀ p ∈ fP, p.2 = f p.1) ∧
        (∀ o ∈ orps, o ≠ bad) ∧
        (∀ o ∈ orps, ∀ y ∈ C, f y = o → y = u0 ∨ ∃ p ∈ fP, p.2 = y)) ∧
    (u0 ∉ C →
      ∃ (fP : List (Fin n × Fin n)) (orps : List (Fin n)),
        (pairsVerts fP ++ orps).Nodup ∧
        (∀ x, x ∈ pairsVerts fP ∨ x ∈ orps ↔ x ∈ C) ∧
        (∀ p ∈ fP, p.2 = f p.1) ∧
        (∀ o ∈ orps, o ≠ bad) ∧
        (∀ o ∈ orps, ∀ y ∈ C, f y = o → ∃ p ∈ fP, p.2 = y)) := by
  have hpos : 0 < C.length := by have := hC.2.1; omega
  constructor
  · intro hu0
    obtain ⟨idx0, hidx0, rfl⟩ := List.mem_iff_getElem.mp hu0
    let R := rotList C idx0 hpos
    obtain ⟨hR_cyc, hR_mem, hR0⟩ := rotList_isFCycle hC idx0
    change IsFCycle f R at hR_cyc
    change ∀ y, y ∈ R ↔ y ∈ C at hR_mem
    have hidx0_mod : idx0 % C.length = idx0 := Nat.mod_eq_of_lt hidx0
    simp only [hidx0_mod] at hR0
    have hR_inj : ∀ a ∈ R, ∀ b ∈ R, f a = f b → a = b :=
      fun a ha b hb => hinj a ((hR_mem a).mp ha) b ((hR_mem b).mp hb)
    have hR_len : 3 ≤ R.length := hR_cyc.2.1
    cases hR_eq : R with
    | nil => rw [hR_eq] at hR_len; simp at hR_len
    | cons r0 rtail =>
      have hr0_eq : r0 = C[idx0]'hidx0 := by
        have : R[0]'(by omega) = r0 := by simp [hR_eq]
        rw [← this, hR0]
      have hrtail_len : 2 ≤ rtail.length := by rw [hR_eq, List.length_cons] at hR_len; omega
      have hrtail_nd : rtail.Nodup := by
        have hnd := hR_cyc.1; rw [hR_eq] at hnd; exact (List.nodup_cons.mp hnd).2
      have hr0_nmem : r0 ∉ rtail := by
        have hnd := hR_cyc.1; rw [hR_eq] at hnd; exact (List.nodup_cons.mp hnd).1
      by_cases hev : R.length % 2 = 1
      · have htail_ev : rtail.length % 2 = 0 := by rw [hR_eq, List.length_cons] at hev; omega
        let fP := fAdjPairs rtail
        refine ⟨fP, [], ?_, ?_, ?_, fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩
        · simp [fP, pairsVerts_fAdjPairs rtail htail_ev, hrtail_nd]
        · intro x
          rw [pairsVerts_fAdjPairs rtail htail_ev, ← hR_mem x, hR_eq, List.mem_cons]
          simp only [List.not_mem_nil, or_false, hr0_eq]
          constructor
          · intro hx
            refine ⟨Or.inr hx, fun heq => hr0_nmem (hr0_eq ▸ heq ▸ hx)⟩
          · rintro ⟨rfl | hx, hne⟩
            · exact absurd rfl hne
            · exact hx
        · apply fAdjPairs_step_f f rtail htail_ev
          intro i hi
          have hs := cycle_consecutive_pairs_of_f hR_cyc (i + 1) (by rw [hR_eq, List.length_cons]; omega)
          simpa [hR_eq] using hs
      · have hR_ge4 : 4 ≤ R.length := by omega
        cases hrt_eq : rtail with
        | nil => rw [hrt_eq] at hrtail_len; simp at hrtail_len
        | cons r1 rt1 =>
          cases rt1 with
          | nil => rw [hrt_eq] at hrtail_len; simp at hrtail_len
          | cons r2 rt2 =>
            cases rt2 with
            | nil => rw [hR_eq, hrt_eq, List.length_cons, List.length_cons, List.length_cons] at hR_ge4; simp at hR_ge4
            | cons r3 rt3 =>
              have hrt3_ev : rt3.length % 2 = 0 := by
                rw [hR_eq, hrt_eq] at hev; simp at hev; omega
              have hnd4 : (r0 :: r1 :: r2 :: r3 :: rt3).Nodup := by
                rw [← hrt_eq, ← hR_eq]; exact hR_cyc.1
              have hstep_R : ∀ (i : Nat) (hi : i + 1 < (r0 :: r1 :: r2 :: r3 :: rt3).length),
                  f ((r0 :: r1 :: r2 :: r3 :: rt3)[i]'(by omega)) =
                    (r0 :: r1 :: r2 :: r3 :: rt3)[i + 1]'hi := by
                intro i hi
                have hs := cycle_consecutive_pairs_of_f hR_cyc i (by rw [hR_eq, hrt_eq]; exact hi)
                simpa [hR_eq, hrt_eq] using hs
              have hr1_f : r1 = f r0 := (hstep_R 0 (by simp)).symm
              have hr2_f : r2 = f r1 := (hstep_R 1 (by simp)).symm
              have hr3_f : r3 = f r2 := (hstep_R 2 (by simp)).symm
              have hr1_ne_r3 : r1 ≠ r3 := by
                have hnd1 := List.nodup_cons.mp hnd4
                have hnd2 := List.nodup_cons.mp hnd1.2
                intro heq; exact hnd2.1 (by rw [heq]; simp)
              by_cases hr1_bad : r1 = bad
              · -- Pick orphan `r3 ≠ bad`, pair `(r1, r2) :: fAdjPairs rt3`
                have hr3_nbad : r3 ≠ bad := fun h => hr1_ne_r3 (hr1_bad.trans h.symm)
                let fP := (r1, r2) :: fAdjPairs rt3
                refine ⟨fP, [r3], ?_, ?_, ?_, ?_, ?_⟩
                · have hpv : pairsVerts fP = r1 :: r2 :: rt3 := by
                    simp [fP, pairsVerts, pairsVerts_fAdjPairs rt3 hrt3_ev]
                  rw [hpv]
                  have hnd1 := (List.nodup_cons.mp hnd4).2
                  have hnd2 := List.nodup_cons.mp hnd1
                  have hnd3 := List.nodup_cons.mp hnd2.2
                  have hnd4' := List.nodup_cons.mp hnd3.2
                  rw [List.nodup_append]
                  refine ⟨?_, by simp, fun a ha b hb heq => ?_⟩
                  · rw [List.nodup_cons, List.nodup_cons]
                    refine ⟨fun hm => ?_, fun hm => ?_, hnd4'.2⟩
                    · rcases List.mem_cons.mp hm with heq | hm
                      · exact hnd2.1 (by rw [heq]; simp)
                      · exact hnd2.1 (by simp [hm])
                    · exact hnd3.1 (List.mem_cons_of_mem _ hm)
                  · rw [List.mem_singleton] at hb
                    rcases List.mem_cons.mp ha with ha1 | ha'
                    · exact hr1_ne_r3 (ha1.symm.trans (heq.trans hb))
                    · rcases List.mem_cons.mp ha' with ha2 | ha''
                      · exact hnd3.1 (by rw [← ha2, heq, hb]; exact List.mem_cons_self)
                      · rw [heq, hb] at ha''; exact hnd4'.1 ha''
                · intro x
                  have hpv : pairsVerts fP = r1 :: r2 :: rt3 := by
                    simp [fP, pairsVerts, pairsVerts_fAdjPairs rt3 hrt3_ev]
                  rw [hpv, ← hR_mem x, hR_eq, hrt_eq, ← hr0_eq]
                  simp only [List.mem_cons, List.not_mem_nil, or_false]
                  have hnd1 := (List.nodup_cons.mp hnd4).1
                  constructor
                  · rintro ((rfl | rfl | hx) | rfl)
                    · exact ⟨Or.inr (Or.inl rfl), fun h => hnd1 (by rw [← h]; simp)⟩
                    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun h => hnd1 (by rw [← h]; simp)⟩
                    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr hx))), fun h => hnd1 (by rw [← h]; simp [hx])⟩
                    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun h => hnd1 (by rw [← h]; simp)⟩
                  · rintro ⟨rfl | rfl | rfl | rfl | hx, hne⟩
                    · exact absurd rfl hne
                    · exact Or.inl (Or.inl rfl)
                    · exact Or.inl (Or.inr (Or.inl rfl))
                    · exact Or.inr rfl
                    · exact Or.inl (Or.inr (Or.inr hx))
                · intro p hp
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact hr2_f
                  · refine fAdjPairs_step_f f rt3 hrt3_ev (fun i hi => ?_) p hp'
                    have hs := hstep_R (i + 4) (by simp only [List.length_cons] at hi ⊢; omega)
                    simpa using hs
                · intro o ho; rw [List.mem_singleton] at ho; rw [ho]; exact hr3_nbad
                · intro o ho y hy hfy
                  rw [List.mem_singleton] at ho
                  have hyR : y ∈ R := (hR_mem y).mpr hy
                  have hr2R : r2 ∈ R := by rw [hR_eq, hrt_eq]; simp
                  have hy2 : y = r2 := hR_inj y hyR r2 hr2R (hfy.trans (ho.trans hr3_f))
                  exact Or.inr ⟨(r1, r2), List.mem_cons_self, hy2.symm⟩
              · -- Pick orphan `r1 ≠ bad`, pair `fAdjPairs (r2 :: r3 :: rt3)`
                let fP := fAdjPairs (r2 :: r3 :: rt3)
                have h23_ev : (r2 :: r3 :: rt3).length % 2 = 0 := by simp; omega
                have h23_nd : (r2 :: r3 :: rt3).Nodup :=
                  (List.nodup_cons.mp (List.nodup_cons.mp hnd4).2).2
                refine ⟨fP, [r1], ?_, ?_, ?_, ?_, ?_⟩
                · rw [pairsVerts_fAdjPairs (r2 :: r3 :: rt3) h23_ev, List.nodup_append]
                  have hnd1 := (List.nodup_cons.mp hnd4).2
                  have hnd2 := List.nodup_cons.mp hnd1
                  refine ⟨h23_nd, by simp, fun a ha b hb heq => ?_⟩
                  rw [List.mem_singleton] at hb; rw [heq, hb] at ha; exact hnd2.1 ha
                · intro x
                  rw [pairsVerts_fAdjPairs (r2 :: r3 :: rt3) h23_ev, ← hR_mem x, hR_eq, hrt_eq, ← hr0_eq]
                  simp only [List.mem_cons, List.not_mem_nil, or_false]
                  have hnd1 := (List.nodup_cons.mp hnd4).1
                  constructor
                  · rintro ((rfl | rfl | hx) | rfl)
                    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun h => hnd1 (by rw [← h]; simp)⟩
                    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun h => hnd1 (by rw [← h]; simp)⟩
                    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr hx))), fun h => hnd1 (by rw [← h]; simp [hx])⟩
                    · exact ⟨Or.inr (Or.inl rfl), fun h => hnd1 (by rw [← h]; simp)⟩
                  · rintro ⟨rfl | rfl | rfl | rfl | hx, hne⟩
                    · exact absurd rfl hne
                    · exact Or.inr rfl
                    · exact Or.inl (Or.inl rfl)
                    · exact Or.inl (Or.inr (Or.inl rfl))
                    · exact Or.inl (Or.inr (Or.inr hx))
                · refine fAdjPairs_step_f f (r2 :: r3 :: rt3) h23_ev (fun i hi => ?_)
                  have hs := hstep_R (i + 2) (by simp only [List.length_cons] at hi ⊢; omega)
                  simpa using hs
                · intro o ho; rw [List.mem_singleton] at ho; rw [ho]; exact hr1_bad
                · intro o ho y hy hfy
                  rw [List.mem_singleton] at ho
                  have hyR : y ∈ R := (hR_mem y).mpr hy
                  have hr0R : r0 ∈ R := by rw [hR_eq, hrt_eq]; simp
                  have hy0 : y = r0 := hR_inj y hyR r0 hr0R (hfy.trans (ho.trans hr1_f))
                  exact Or.inl (hy0.trans hr0_eq)
  · intro _
    by_cases hev : C.length % 2 = 0
    · refine ⟨fAdjPairs C, [], ?_, ?_, ?_, fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩
      · simp [pairsVerts_fAdjPairs C hev, hC.1]
      · intro x; simp [pairsVerts_fAdjPairs C hev]
      · exact fAdjPairs_step_f f C hev (cycle_consecutive_pairs_of_f hC)
    · have hc01 : C[0]'(by omega) ≠ C[1]'(by have := hC.2.1; omega) := by
        intro h
        have hidx := getElem_inj_of_nodup C hC.1 0 1 (by omega) (by have := hC.2.1; omega) h
        simp at hidx
      let s : Nat := if C[0]'(by omega) = bad then 1 else 0
      have hs_lt : s < C.length := by
        dsimp [s]
        split
        · have := hC.2.1; omega
        · exact hpos
      let R := rotList C s hpos
      obtain ⟨hR_cyc, hR_mem, hR0⟩ := rotList_isFCycle hC s
      change IsFCycle f R at hR_cyc
      change ∀ y, y ∈ R ↔ y ∈ C at hR_mem
      have hs_mod : s % C.length = s := Nat.mod_eq_of_lt hs_lt
      simp only [hs_mod] at hR0
      have ho_nbad : C[s]'hs_lt ≠ bad := by
        dsimp [s]; split
        · next heq => intro h; exact hc01 (heq.trans h.symm)
        · next hne => exact hne
      have hR_len : 3 ≤ R.length := hR_cyc.2.1
      cases hR_eq : R with
      | nil => rw [hR_eq] at hR_len; simp at hR_len
      | cons o rtail =>
        have ho_eq : o = C[s]'hs_lt := by
          have : R[0]'(by omega) = o := by simp [hR_eq]
          rw [← this, hR0]
        have htail_ev : rtail.length % 2 = 0 := by
          have hrl : R.length = C.length := rotList_len C s hpos
          rw [hR_eq, List.length_cons] at hrl
          omega
        have htail_ne : rtail ≠ [] := by
          intro hnil; rw [hR_eq, hnil] at hR_len; simp at hR_len
        have htail_nd : rtail.Nodup := by
          have hnd := hR_cyc.1; rw [hR_eq] at hnd; exact (List.nodup_cons.mp hnd).2
        have ho_nmem : o ∉ rtail := by
          have hnd := hR_cyc.1; rw [hR_eq] at hnd; exact (List.nodup_cons.mp hnd).1
        let fP := fAdjPairs rtail
        refine ⟨fP, [o], ?_, ?_, ?_, ?_, ?_⟩
        · rw [pairsVerts_fAdjPairs rtail htail_ev, List.nodup_append]
          exact ⟨htail_nd, by simp, fun a ha b hb heq => by
            rw [List.mem_singleton] at hb; subst hb; rw [heq] at ha; exact ho_nmem ha⟩
        · intro x
          rw [pairsVerts_fAdjPairs rtail htail_ev, ← hR_mem x, hR_eq]
          simp [List.mem_cons, or_comm]
        · refine fAdjPairs_step_f f rtail htail_ev (fun i hi => ?_)
          have hs := cycle_consecutive_pairs_of_f hR_cyc (i + 1) (by rw [hR_eq, List.length_cons]; omega)
          simpa [hR_eq] using hs
        · intro o' ho'; rw [List.mem_singleton] at ho'; subst ho'; rw [ho_eq]; exact ho_nbad
        · intro o' ho' y hy hfy
          rw [List.mem_singleton] at ho'; subst ho'
          have hR_inj : ∀ a ∈ R, ∀ b ∈ R, f a = f b → a = b :=
            fun a ha b hb => hinj a ((hR_mem a).mp ha) b ((hR_mem b).mp hb)
          have hR_pos : 0 < R.length := by rw [hR_eq]; simp
          have hpre := cycle_preimage_mem hR_cyc hR_inj ((hR_mem y).mpr hy)
            (by rw [hR_eq]; exact List.mem_cons_self) hfy 0 hR_pos (by simp [hR_eq])
          have hmod_last : (0 + R.length - 1) % R.length = R.length - 1 := by
            rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          have hlast_eq : R[(0 + R.length - 1) % R.length]'(Nat.mod_lt _ hR_pos) =
              rtail[rtail.length - 1]'(by cases rtail <;> simp_all) := by
            have hidx_eq : (0 + R.length - 1) % R.length = rtail.length := by
              rw [hmod_last, hR_eq, List.length_cons]; omega
            simp only [hR_eq]
            cases rtail with
            | nil => exact absurd rfl htail_ne
            | cons t0 ts => simp [hidx_eq]
          rw [hlast_eq] at hpre
          obtain ⟨p, hp, hps⟩ := fAdjPairs_last_pair_snd rtail htail_ev htail_ne
          exact ⟨p, hp, hps.trans hpre.symm⟩

private theorem u0_cycles_pairing_aux {n : Nat} (f : Fin n → Fin n) :
    ∀ Cs : List (List (Fin n)),
      (∀ C ∈ Cs, IsFCycle f C) → Cs.flatten.Nodup →
      (∀ a ∈ Cs.flatten, ∀ b ∈ Cs.flatten, f a = f b → a = b) →
      ∀ (u0 bad : Fin n),
      ∃ (fP : List (Fin n × Fin n)) (orps : List (Fin n)),
        (pairsVerts fP ++ orps).Nodup ∧
        (∀ x, x ∈ pairsVerts fP ∨ x ∈ orps ↔ x ∈ Cs.flatten ∧ x ≠ u0) ∧
        (∀ p ∈ fP, p.2 = f p.1) ∧
        (∀ o ∈ orps, o ≠ bad) ∧
        (∀ o ∈ orps, ∀ y ∈ Cs.flatten, f y = o → y = u0 ∨ ∃ p ∈ fP, p.2 = y) := by
  intro Cs
  induction Cs with
  | nil =>
    intro _ _ _ _ _
    exact ⟨[], [], List.nodup_nil, fun x => by simp [pairsVerts], fun _ h => absurd h (by simp),
      fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩
  | cons C Cs ih =>
    intro hCs hflat_nd hinj u0 bad
    rw [List.flatten_cons, List.nodup_append] at hflat_nd
    have hC := hCs C List.mem_cons_self
    have hCs' : ∀ D ∈ Cs, IsFCycle f D := fun D hD => hCs D (List.mem_cons_of_mem _ hD)
    have hinjC : ∀ a ∈ C, ∀ b ∈ C, f a = f b → a = b :=
      fun a ha b hb => hinj a (List.mem_flatten.mpr ⟨C, List.mem_cons_self, ha⟩)
        b (List.mem_flatten.mpr ⟨C, List.mem_cons_self, hb⟩)
    have hinjCs : ∀ a ∈ Cs.flatten, ∀ b ∈ Cs.flatten, f a = f b → a = b :=
      fun a ha b hb => hinj a (by rw [List.flatten_cons]; exact List.mem_append_right _ ha)
        b (by rw [List.flatten_cons]; exact List.mem_append_right _ hb)
    obtain ⟨fP2, orps2, hnd2, hmem2, hstep2, hbad2, hpre2⟩ := ih hCs' hflat_nd.2.1 hinjCs u0 bad
    have hstep_comb : (∃ fP1 orps1,
        (pairsVerts fP1 ++ orps1).Nodup ∧
        (∀ x, x ∈ pairsVerts fP1 ∨ x ∈ orps1 ↔ x ∈ C ∧ x ≠ u0) ∧
        (∀ p ∈ fP1, p.2 = f p.1) ∧
        (∀ o ∈ orps1, o ≠ bad) ∧
        (∀ o ∈ orps1, ∀ y ∈ C, f y = o → y = u0 ∨ ∃ p ∈ fP1, p.2 = y)) := by
      have hst := u0_cycle_pairing_step f C hC hinjC u0 bad
      by_cases hu0 : u0 ∈ C
      · exact hst.1 hu0
      · obtain ⟨fP1, orps1, ha, hb, hc, hd, he⟩ := hst.2 hu0
        refine ⟨fP1, orps1, ha, fun x => ?_, hc, hd, fun o ho y hy hfy => Or.inr (he o ho y hy hfy)⟩
        rw [hb x]
        exact ⟨fun hx => ⟨hx, fun h => hu0 (h ▸ hx)⟩, fun ⟨hx, _⟩ => hx⟩
    obtain ⟨fP1, orps1, hnd1, hmem1, hstep1, hbad1, hpre1⟩ := hstep_comb
    refine ⟨fP1 ++ fP2, orps1 ++ orps2, ?_, ?_, ?_, ?_, ?_⟩
    · have hsub1 : ∀ x ∈ pairsVerts fP1 ++ orps1, x ∈ C := by
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact ((hmem1 x).mp (Or.inl h)).1
        · exact ((hmem1 x).mp (Or.inr h)).1
      have hsub2 : ∀ x ∈ pairsVerts fP2 ++ orps2, x ∈ Cs.flatten := by
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact ((hmem2 x).mp (Or.inl h)).1
        · exact ((hmem2 x).mp (Or.inr h)).1
      rw [pairsVerts_append_gen]
      -- Reorder `(pairsVerts fP1 ++ pairsVerts fP2) ++ (orps1 ++ orps2)` vs `(pairsVerts fP1 ++ orps1) ++ (pairsVerts fP2 ++ orps2)`
      have hperm : ∀ l1 l2 l3 l4 : List (Fin n),
          (l1 ++ l3).Nodup → (l2 ++ l4).Nodup →
          (∀ x ∈ l1 ++ l3, ∀ y ∈ l2 ++ l4, x ≠ y) →
          ((l1 ++ l2) ++ (l3 ++ l4)).Nodup := by
        intro l1 l2 l3 l4 hn1 hn2 hdisj
        rw [List.nodup_append] at hn1 hn2
        rw [List.nodup_append, List.nodup_append, List.nodup_append]
        refine ⟨⟨hn1.1, hn2.1, fun a ha b hb heq =>
          hdisj a (List.mem_append_left _ ha) b (List.mem_append_left _ hb) heq⟩,
          ⟨hn1.2.1, hn2.2.1, fun a ha b hb heq =>
            hdisj a (List.mem_append_right _ ha) b (List.mem_append_right _ hb) heq⟩,
          fun a ha b hb heq => ?_⟩
        rcases List.mem_append.mp ha with ha1 | ha2 <;>
          rcases List.mem_append.mp hb with hb1 | hb2
        · exact hn1.2.2 a ha1 b hb1 heq
        · exact hdisj a (List.mem_append_left _ ha1) b (List.mem_append_right _ hb2) heq
        · exact (hdisj b (List.mem_append_right _ hb1) a (List.mem_append_left _ ha2) heq.symm)
        · exact hn2.2.2 a ha2 b hb2 heq
      exact hperm _ _ _ _ hnd1 hnd2 (fun a ha b hb heq => hflat_nd.2.2 a (hsub1 a ha) b (hsub2 b hb) heq)
    · intro x
      rw [pairsVerts_append_gen, List.mem_append, List.mem_append, List.flatten_cons, List.mem_append]
      constructor
      · intro hx
        rcases hx with (h | h) | (h | h)
        · have hx1 := (hmem1 x).mp (Or.inl h); exact ⟨Or.inl hx1.1, hx1.2⟩
        · have hx2 := (hmem2 x).mp (Or.inl h); exact ⟨Or.inr hx2.1, hx2.2⟩
        · have hx1 := (hmem1 x).mp (Or.inr h); exact ⟨Or.inl hx1.1, hx1.2⟩
        · have hx2 := (hmem2 x).mp (Or.inr h); exact ⟨Or.inr hx2.1, hx2.2⟩
      · rintro ⟨hx | hx, hne⟩
        · rcases (hmem1 x).mpr ⟨hx, hne⟩ with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
        · rcases (hmem2 x).mpr ⟨hx, hne⟩ with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact hstep1 p h
      · exact hstep2 p h
    · intro o ho
      rcases List.mem_append.mp ho with h | h
      · exact hbad1 o h
      · exact hbad2 o h
    · intro o ho y hy hfy
      rw [List.flatten_cons, List.mem_append] at hy
      rcases List.mem_append.mp ho with ho1 | ho2
      · have hoC : o ∈ C := ((hmem1 o).mp (Or.inr ho1)).1
        rcases hy with hyC | hyCs
        · rcases hpre1 o ho1 y hyC hfy with rfl | ⟨p, hp, hpy⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨p, List.mem_append_left _ hp, hpy⟩
        · exfalso
          have hfy_C : f y ∈ C := hfy ▸ hoC
          -- Wait: since `f` is surjective on `C` (every `o ∈ C` has preimage in `C`), `hinj` forces `y ∈ C`!
          obtain ⟨idxo, hidxo, hco⟩ := List.mem_iff_getElem.mp hoC
          have hposC : 0 < C.length := by have := hC.2.1; omega
          let prev := (idxo + C.length - 1) % C.length
          have hprev_lt : prev < C.length := Nat.mod_lt _ hposC
          have hprev_C : C[prev]'hprev_lt ∈ C := List.getElem_mem hprev_lt
          have hfprev : f (C[prev]'hprev_lt) = o := by
            have hs := hC.2.2 prev hprev_lt
            have hmod : (prev + 1) % C.length = idxo := by
              dsimp [prev]; rw [Nat.add_mod _ 1 C.length, Nat.mod_mod, ← Nat.add_mod]
              by_cases hi0 : idxo = 0
              · subst hi0; simp [show C.length - 1 + 1 = C.length by omega]
              · rw [show idxo + C.length - 1 + 1 = idxo + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hidxo]
            have hc2 : C[(prev + 1) % C.length]'(Nat.mod_lt _ hposC) = C[idxo]'hidxo := by congr 1
            rw [hs, hc2, hco]
          have hy_eq := hinj y (by rw [List.flatten_cons]; exact List.mem_append_right _ hyCs)
            _ (by rw [List.flatten_cons]; exact List.mem_append_left _ hprev_C) (hfy.trans hfprev.symm)
          exact hflat_nd.2.2 y (hy_eq ▸ hprev_C) y hyCs rfl
      · have hoCs : o ∈ Cs.flatten := ((hmem2 o).mp (Or.inr ho2)).1
        rcases hy with hyC | hyCs
        · exfalso
          have hfo_C : f y ∈ C := by
            obtain ⟨idxy, hidxy, rfl⟩ := List.mem_iff_getElem.mp hyC
            rw [hC.2.2 idxy hidxy]
            exact List.getElem_mem (Nat.mod_lt _ (by have := hC.2.1; omega))
          exact hflat_nd.2.2 (f y) hfo_C o hoCs hfy
        · rcases hpre2 o ho2 y hyCs hfy with rfl | ⟨p, hp, hpy⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨p, List.mem_append_right _ hp, hpy⟩

/-! ### 4. Unified `U₀` Pairing & Theorems 2A / 2B -/

private theorem u0_pairing_exists {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (f : Fin (2 * m) → Fin (2 * m))
    (hf_in : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      2 * t ≤ (f u).val ∧ (f u).val < 2 * m - 1 ∧ f u ≠ u ∧ f (f u) ≠ u)
    (hf_inj : ∀ u1 u2 : Fin (2 * m), 2 * t ≤ u1.val → u1.val < 2 * m - 1 →
      2 * t ≤ u2.val → u2.val < 2 * m - 1 → f u1 = f u2 → u1 = u2)
    (u0 : Fin (2 * m)) (hu0_1 : 2 * t ≤ u0.val) (hu0_2 : u0.val < 2 * m - 1)
    (bad : Fin (2 * m)) :
    ∃ (fP : List (Fin (2 * m) × Fin (2 * m))) (orps : List (Fin (2 * m))),
      (pairsVerts fP ++ orps).Nodup ∧
      orps.length % 2 = 0 ∧
      (∀ x : Fin (2 * m), x ∈ pairsVerts fP ∨ x ∈ orps ↔
        2 * t ≤ x.val ∧ x.val < 2 * m - 1 ∧ x ≠ u0) ∧
      (∀ p ∈ fP, p.2 = f p.1) ∧
      (∀ o ∈ orps, o ≠ bad) ∧
      (∀ o ∈ orps, ∀ y : Fin (2 * m), 2 * t ≤ y.val → y.val < 2 * m - 1 →
        f y = o → y = u0 ∨ ∃ p ∈ fP, p.2 = y) := by
  have ht1 : t ≤ m - 1 := by omega
  let u0List := uBaseList m t ht1
  have hu0_nd : u0List.Nodup := nodup_uBaseList m t ht1
  have hu0_len : u0List.length = 2 * m - 1 - 2 * t := uBaseList_length m t ht1
  have hclosed : ∀ y ∈ u0List, f y ∈ u0List := fun y hy => by
    have hy' := (mem_uBaseList m t ht1 y).mp hy
    have hfy := hf_in y hy'.1 hy'.2
    exact (mem_uBaseList m t ht1 _).mpr ⟨hfy.1, hfy.2.1⟩
  have hinj : ∀ a ∈ u0List, ∀ b ∈ u0List, f a = f b → a = b := fun a ha b hb => by
    have ha' := (mem_uBaseList m t ht1 a).mp ha
    have hb' := (mem_uBaseList m t ht1 b).mp hb
    exact hf_inj a b ha'.1 ha'.2 hb'.1 hb'.2
  have hno1 : ∀ y ∈ u0List, f y ≠ y := fun y hy =>
    (hf_in y ((mem_uBaseList m t ht1 y).mp hy).1 ((mem_uBaseList m t ht1 y).mp hy).2).2.2.1
  have hno2 : ∀ y ∈ u0List, f (f y) ≠ y := fun y hy =>
    (hf_in y ((mem_uBaseList m t ht1 y).mp hy).1 ((mem_uBaseList m t ht1 y).mp hy).2).2.2.2
  obtain ⟨Cs, hCs, hflat_nd, hflat_mem⟩ :=
    cycleDecomp_aux f u0List.length u0List (Nat.le_refl _) hu0_nd hclosed hinj hno1 hno2
  have hinj_flat : ∀ a ∈ Cs.flatten, ∀ b ∈ Cs.flatten, f a = f b → a = b :=
    fun a ha b hb => hinj a ((hflat_mem a).mp ha) b ((hflat_mem b).mp hb)
  obtain ⟨fP, orps, hnd, hmem, hstep, hbad, hpre⟩ :=
    u0_cycles_pairing_aux f Cs hCs hflat_nd hinj_flat u0 bad
  have hmem' : ∀ x : Fin (2 * m), x ∈ pairsVerts fP ∨ x ∈ orps ↔
      2 * t ≤ x.val ∧ x.val < 2 * m - 1 ∧ x ≠ u0 := by
    intro x
    rw [hmem x, hflat_mem x, mem_uBaseList]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
  have horp_ev : orps.length % 2 = 0 := by
    let allU := pairsVerts fP ++ orps
    let er := u0List.erase u0
    have her_nd : er.Nodup := hu0_nd.erase u0
    have hu0_in : u0 ∈ u0List := (mem_uBaseList m t ht1 u0).mpr ⟨hu0_1, hu0_2⟩
    have her_len : er.length = u0List.length - 1 := List.length_erase_of_mem hu0_in
    have hsub1 : ∀ x ∈ allU, x ∈ er := fun x hx => by
      have hx' := (hmem' x).mp (List.mem_append.mp hx)
      exact (List.Nodup.mem_erase_iff hu0_nd).mpr ⟨hx'.2.2, (mem_uBaseList m t ht1 x).mpr ⟨hx'.1, hx'.2.1⟩⟩
    have hsub2 : ∀ x ∈ er, x ∈ allU := fun x hx => by
      have hx' := (List.Nodup.mem_erase_iff hu0_nd).mp hx
      have hx'' := (mem_uBaseList m t ht1 x).mp hx'.2
      exact List.mem_append.mpr ((hmem' x).mpr ⟨hx''.1, hx''.2, hx'.1⟩)
    have hle1 := list_nodup_length_le hnd hsub1
    have hle2 := list_nodup_length_le her_nd hsub2
    have hlen_pv : ∀ ps : List (Fin (2 * m) × Fin (2 * m)), (pairsVerts ps).length = 2 * ps.length := by
      intro ps; induction ps with
      | nil => simp [pairsVerts]
      | cons _ _ ih => simp [pairsVerts, ih]; omega
    have hlen_all : allU.length = 2 * fP.length + orps.length := by
      simp [allU, List.length_append, hlen_pv fP]
    have hu0_pos : 1 ≤ u0List.length := List.length_pos_of_mem hu0_in
    rw [hu0_len] at her_len hu0_pos
    rw [hlen_all, her_len] at hle1 hle2
    omega
  refine ⟨fP, orps, hnd, horp_ev, hmem', hstep, hbad, fun o ho y hy1 hy2 hfy => ?_⟩
  exact hpre o ho y ((hflat_mem y).mpr ((mem_uBaseList m t ht1 y).mpr ⟨hy1, hy2⟩)) hfy

/-- **Theorem 2A (`even_multicycle_rank1_forcing`)**:
    In Ultra-Rigid Case Ib (`3 ≤ m`, `t ≤ m - 2`), for **arbitrary** cycle structure of `f`,
    if there exists any `u₀ ∈ U₀` with `2 ≤ P'.rank (f u₀) u₀`, then `P'` admits an
    `(m - 1)`-stable matching retaining `M₁`. -/
theorem even_multicycle_rank1_forcing {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (f : Fin (2 * m) → Fin (2 * m))
    (hf_prop : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      2 * t ≤ (f u).val ∧ (f u).val < 2 * m - 1 ∧ f u ≠ u ∧ f (f u) ≠ u ∧
      P'.rank u (f u) = m ∧ P'.rank (f u) u ≤ m - 1 ∧
      ∀ w : Fin (2 * m), 2 * t ≤ w.val → w.val < 2 * m - 1 → w ≠ u → w ≠ f u →
        m ≤ P'.rank (f u) w)
    (hf_inj : ∀ u1 u2 : Fin (2 * m), 2 * t ≤ u1.val → u1.val < 2 * m - 1 →
      2 * t ≤ u2.val → u2.val < 2 * m - 1 → f u1 = f u2 → u1 = u2)
    (hf_surj : ∀ v : Fin (2 * m), 2 * t ≤ v.val → v.val < 2 * m - 1 →
      ∃ u : Fin (2 * m), 2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ f u = v)
    (u0 : Fin (2 * m)) (hu0_ge : 2 * t ≤ u0.val) (hu0_lt : u0.val < 2 * m - 1)
    (hge2 : 2 ≤ P'.rank (f u0) u0) :
    admitsKStable P' (m - 1) := by
  let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  obtain ⟨fP, orps, hnd, horp_ev, hmem, hstep, hbad, hpre⟩ :=
    u0_pairing_exists hm ht f
      (fun u h1 h2 => let h := hf_prop u h1 h2; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      hf_inj u0 hu0_ge hu0_lt (f u0)
  have horp_nd : orps.Nodup := (List.nodup_append.mp hnd).2.1
  have hfp_nd : (pairsVerts fP).Nodup := (List.nodup_append.mp hnd).1
  let M_orp := matchingOfList orps horp_nd horp_ev
  let v1Pairs : List (Fin (2 * m) × Fin (2 * m)) :=
    (List.finRange t).map (fun i => (⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩))
  let uPairs := (u0, z) :: fP
  have huPairs_nd : (pairsVerts uPairs).Nodup := by
    have hu0_nfP : u0 ∉ pairsVerts fP := fun h => ((hmem u0).mp (Or.inl h)).2.2 rfl
    have hz_nfP : z ∉ pairsVerts fP := fun h => by
      have := ((hmem z).mp (Or.inl h)).2.1; simp [z] at this
    have hu0z : u0 ≠ z := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
    rw [pairsVerts, List.nodup_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, hz_nfP, hfp_nd⟩
    rcases List.mem_cons.mp hm with heq | hm'
    · exact hu0z heq
    · exact hu0_nfP hm'
  let partnerFn : Fin (2 * m) → Fin (2 * m) := fun x =>
    if x.val < 2 * t then m1Partner x
    else if x ∈ orps then M_orp.partner x
    else pairPartner uPairs x
  have horp_info : ∀ o ∈ orps, 2 * t ≤ o.val ∧ o.val < 2 * m - 1 ∧ o ≠ u0 := fun o ho =>
    (hmem o).mp (Or.inr ho)
  have huPairs_mem : ∀ x ∈ pairsVerts uPairs, x ∉ orps ∧ 2 * t ≤ x.val := by
    intro x hx
    simp only [uPairs, pairsVerts, List.mem_cons] at hx
    rcases hx with hx1 | hx2 | hxf
    · rw [hx1]; exact ⟨fun h => (horp_info u0 h).2.2 rfl, hu0_ge⟩
    · rw [hx2]; exact ⟨fun h => by have := (horp_info z h).2.1; simp [z] at this, by simp [z]; omega⟩
    · have hnd' := List.nodup_append.mp hnd
      have hx' := (hmem x).mp (Or.inl hxf)
      exact ⟨fun h => hnd'.2.2 x hxf x h rfl, hx'.1⟩
  have huPairs_closed : ∀ x : Fin (2 * m), ¬ x.val < 2 * t → x ∉ orps →
      ¬ (pairPartner uPairs x).val < 2 * t ∧ pairPartner uPairs x ∉ orps := by
    intro x hx1 hx2
    by_cases hxu : x ∈ pairsVerts uPairs
    · have hpx_in : pairPartner uPairs x ∈ pairsVerts uPairs := by
        apply Classical.byContradiction; intro hnot
        have hinv := pairPartner_involution_of_nodup uPairs huPairs_nd x
        rw [pairPartner_not_mem uPairs _ hnot] at hinv
        rw [hinv] at hnot
        exact hnot hxu
      have hi := huPairs_mem _ hpx_in
      exact ⟨by omega, hi.1⟩
    · rw [pairPartner_not_mem uPairs x hxu]
      exact ⟨hx1, hx2⟩
  let M : Matching (2 * m) := {
    partner := partnerFn
    involution := fun x => by
      dsimp only [partnerFn]
      by_cases hx1 : x.val < 2 * t
      · have hm1 := m1Partner_lt hx1
        simp only [hx1, hm1, ite_true]
        exact m1Partner_involution x
      · by_cases hx2 : x ∈ orps
        · have hmx := ((matchingOfList_spec orps horp_nd horp_ev x).1 hx2).1
          have hi := horp_info _ hmx
          have hn1 : ¬ (M_orp.partner x).val < 2 * t := by
            change ¬ ((matchingOfList orps horp_nd horp_ev).partner x).val < 2 * t
            omega
          have hmx' : M_orp.partner x ∈ orps := hmx
          simp only [hx1, hx2, hn1, hmx', ite_false, ite_true]
          exact M_orp.involution x
        · have hc := huPairs_closed x hx1 hx2
          simp only [hx1, hx2, hc.1, hc.2, ite_false]
          exact pairPartner_involution_of_nodup uPairs huPairs_nd x
  }
  have hM_v1 : ∀ x : Fin (2 * m), x.val < 2 * t → P'.rank x (M.partner x) ≤ m - 1 := by
    intro x hx
    have hpx : M.partner x = m1Partner x := by simp [M, partnerFn, hx]
    rw [hpx]
    exact m1Partner_rank_le ht P' hM1 hx
  have hM_u0z : M.partner u0 = z ∧ M.partner z = u0 := by
    have hu0_n1 : ¬ u0.val < 2 * t := by omega
    have hz_n1 : ¬ z.val < 2 * t := by simp [z]; omega
    have hu0_n2 : u0 ∉ orps := fun h => (horp_info u0 h).2.2 rfl
    have hz_n2 : z ∉ orps := fun h => by have := (horp_info z h).2.1; simp [z] at this
    have hpp := pairPartner_of_mem_pairs uPairs huPairs_nd (u0, z) List.mem_cons_self
    simp only [M, partnerFn, hu0_n1, hu0_n2, hz_n1, hz_n2, ite_false]
    exact hpp
  have hM_fP : ∀ p ∈ fP, M.partner p.1 = p.2 ∧ M.partner p.2 = p.1 := by
    intro p hp
    have hp_u : p ∈ uPairs := List.mem_cons_of_mem _ hp
    have hp1_v : p.1 ∈ pairsVerts uPairs :=
      (mem_pairsVerts_gen uPairs p.1).mpr ⟨p, hp_u, Or.inl rfl⟩
    have hp2_v : p.2 ∈ pairsVerts uPairs :=
      (mem_pairsVerts_gen uPairs p.2).mpr ⟨p, hp_u, Or.inr rfl⟩
    have hp1_i := huPairs_mem p.1 hp1_v
    have hp2_i := huPairs_mem p.2 hp2_v
    have hn1 : ¬ p.1.val < 2 * t := by omega
    have hn2 : ¬ p.2.val < 2 * t := by omega
    have hpp := pairPartner_of_mem_pairs uPairs huPairs_nd p hp_u
    simp only [M, partnerFn, hn1, hn2, hp1_i.1, hp2_i.1, ite_false]
    exact hpp
  have hM_f_pair : ∀ v : Fin (2 * m), v ∈ pairsVerts fP →
      P'.rank v (M.partner v) ≤ m - 1 ∨ M.partner v = f v := by
    intro v hv
    obtain ⟨p, hp, hvp⟩ := (mem_pairsVerts_gen fP v).mp hv
    have hm_p := hM_fP p hp
    have hpf := hstep p hp
    have hp1_i := (hmem p.1).mp (Or.inl ((mem_pairsVerts_gen fP p.1).mpr ⟨p, hp, Or.inl rfl⟩))
    have hpr := hf_prop p.1 hp1_i.1 hp1_i.2.1
    rcases hvp with rfl | rfl
    · right; exact hm_p.1.trans hpf
    · left; rw [hm_p.2, hpf]; exact hpr.2.2.2.2.2.1
  have hM_orp : ∀ o ∈ orps, M.partner o ∈ orps ∧ M.partner o ≠ o ∧
      P'.rank o (M.partner o) ≤ 2 * m - 2 := by
    intro o ho
    have ho_i := horp_info o ho
    have hn1 : ¬ o.val < 2 * t := by omega
    have hme : M.partner o = M_orp.partner o := by simp [M, partnerFn, hn1, ho]
    rw [hme]
    have hsp := (matchingOfList_spec orps horp_nd horp_ev o).1 ho
    have hnz : M_orp.partner o ≠ z := fun h => by
      have := (horp_info _ hsp.1).2.1
      change ((matchingOfList orps horp_nd horp_ev).partner o).val < 2 * m - 1 at this
      rw [h] at this; simp [z] at this
    have hrz := hCaseIb o ho_i.1 ho_i.2.1
    have hne_r : P'.rank o (M_orp.partner o) ≠ P'.rank o z := fun h => hnz (P'.valid.2.2 o _ z h)
    have hbd := (P'.valid.2.1 o (M_orp.partner o) hsp.2).2
    change P'.rank o z = 2 * m - 1 at hrz
    exact ⟨hsp.1, hsp.2, by change P'.rank o (M_orp.partner o) ≤ 2 * m - 2; omega⟩
  -- Now prove zero `(m - 1)`-blocking pairs!
  refine ⟨M, fun a b hbp => ?_⟩
  have hnot_v1 : ∀ x y : Fin (2 * m), isKBlockingPair P' M (m - 1) x y → ¬ x.val < 2 * t := by
    intro x y hbp' hx
    have himm := hM_v1 x hx
    have hpos := (P'.valid.2.1 x y hbp'.1.symm).1
    have h1 := hbp'.2.2.1
    omega
  have hnot_z : ∀ x y : Fin (2 * m), isKBlockingPair P' M (m - 1) x y → x ≠ z := by
    intro x y ⟨hxy, hMxy, h1, h2⟩ hxz
    rw [hxz] at hxy hMxy h1 h2
    have hy_ge : 2 * t ≤ y.val := by
      apply Classical.byContradiction; intro hlt
      exact hnot_v1 y z (isKBlockingPair_symm P' M (m - 1) ⟨hxy, hMxy, h1, h2⟩) (by omega)
    have hy_ne_u0 : y ≠ u0 := fun h => hMxy (h ▸ hM_u0z.2)
    have hy_lt : y.val < 2 * m - 1 := by
      have : y.val ≠ 2 * m - 1 := fun h => hxy (Fin.ext (by simp [z]; exact h)).symm
      omega
    have hryz : P'.rank y z = 2 * m - 1 := hCaseIb y hy_ge hy_lt
    have hbd_y : P'.rank y (M.partner y) ≤ 2 * m := by
      by_cases heq : M.partner y = y
      · rw [heq, P'.valid.1 y]; exact Nat.le_refl _
      · have := (P'.valid.2.1 y (M.partner y) heq).2; omega
    omega
  have hnot_fP : ∀ x y : Fin (2 * m), isKBlockingPair P' M (m - 1) x y → x ∉ pairsVerts fP := by
    intro x y ⟨hxy, hMxy, h1, h2⟩ hx
    have hx_i := (hmem x).mp (Or.inl hx)
    rcases hM_f_pair x hx with himm | hfx
    · have hpos := (P'.valid.2.1 x y hxy.symm).1; omega
    · have hxm : P'.rank x (M.partner x) = m := by
        rw [hfx]; exact (hf_prop x hx_i.1 hx_i.2.1).2.2.2.2.1
      have hxy1 : P'.rank x y = 1 := by
        have hpos := (P'.valid.2.1 x y hxy.symm).1; omega
      have hy_ge : 2 * t ≤ y.val := by
        apply Classical.byContradiction; intro hlt
        exact hnot_v1 y x (isKBlockingPair_symm P' M (m - 1) ⟨hxy, hMxy, h1, h2⟩) (by omega)
      have hy_nz : y ≠ z := hnot_z y x (isKBlockingPair_symm P' M (m - 1) ⟨hxy, hMxy, h1, h2⟩)
      have hy_lt : y.val < 2 * m - 1 := by
        have : y.val ≠ 2 * m - 1 := fun h => hy_nz (Fin.ext (by simp [z]; exact h))
        omega
      obtain ⟨y_pre, hyp1, hyp2, hyp_f⟩ := hf_surj x hx_i.1 hx_i.2.1
      have hyp_prop := hf_prop y_pre hyp1 hyp2
      rw [hyp_f] at hyp_prop
      have hy_eq : y = y_pre := by
        apply Classical.byContradiction; intro hne
        have hlt := hyp_prop.2.2.2.2.2.2 y hy_ge hy_lt hne hxy.symm
        omega
      subst hy_eq
      by_cases hyu0 : y = u0
      · rw [hyu0] at hyp_f hxy1
        rw [← hyp_f] at hxy1
        omega
      · rcases (hmem y).mpr ⟨hyp1, hyp2, hyu0⟩ with hy_fP | hy_o
        · rcases hM_f_pair y hy_fP with himm | hfy
          · have hpos := (P'.valid.2.1 y x hxy).1; omega
          · apply hMxy
            have : M.partner y = x := hfy.trans hyp_f
            rw [← this, M.involution]
        · have hy_o_i := hM_orp y hy_o
          have hym : P'.rank y x = m := hyp_prop.2.2.2.2.1
          omega
  have hnot_orp : ∀ x y : Fin (2 * m), isKBlockingPair P' M (m - 1) x y → x ∉ orps := by
    intro x y ⟨hxy, hMxy, h1, h2⟩ hx
    have hx_i := horp_info x hx
    have hx_o := hM_orp x hx
    have hxy_le : P'.rank x y ≤ m - 1 := by omega
    have hy_ge : 2 * t ≤ y.val := by
      apply Classical.byContradiction; intro hlt
      exact hnot_v1 y x (isKBlockingPair_symm P' M (m - 1) ⟨hxy, hMxy, h1, h2⟩) (by omega)
    have hy_nz : y ≠ z := hnot_z y x (isKBlockingPair_symm P' M (m - 1) ⟨hxy, hMxy, h1, h2⟩)
    have hy_lt : y.val < 2 * m - 1 := by
      have : y.val ≠ 2 * m - 1 := fun h => hy_nz (Fin.ext (by simp [z]; exact h))
      omega
    obtain ⟨x_pre, hxp1, hxp2, hxp_f⟩ := hf_surj x hx_i.1 hx_i.2.1
    have hxp_prop := hf_prop x_pre hxp1 hxp2
    rw [hxp_f] at hxp_prop
    have hy_eq : y = x_pre := by
      apply Classical.byContradiction; intro hne
      have hlt := hxp_prop.2.2.2.2.2.2 y hy_ge hy_lt hne hxy.symm
      omega
    subst hy_eq
    rcases hpre x hx y hxp1 hxp2 hxp_f with hy_u0 | ⟨p, hp, hpy⟩
    · rw [hy_u0] at hxp_f
      exact absurd hxp_f.symm (hbad x hx)
    · have hp1_i := (hmem p.1).mp (Or.inl ((mem_pairsVerts_gen fP p.1).mpr ⟨p, hp, Or.inl rfl⟩))
      have hpr := (hf_prop p.1 hp1_i.1 hp1_i.2.1).2.2.2.2.2.1
      have hmp := (hM_fP p hp).2
      have hstp := hstep p hp
      have himm : P'.rank y (M.partner y) ≤ m - 1 := by
        rw [← hpy, hmp, hstp]; exact hpr
      have hpos := (P'.valid.2.1 y x hxy).1
      omega
  -- Now `a` and `b` cannot be in `V₁`, `z`, `pairsVerts fP`, or `orps`, forcing `a = u0` and `b = u0`!
  have ha_u0 : a = u0 := by
    by_cases ha1 : a.val < 2 * t
    · exact absurd ha1 (hnot_v1 a b hbp)
    · by_cases haz : a = z
      · exact absurd haz (hnot_z a b hbp)
      · have ha_lt : a.val < 2 * m - 1 := by
          have : a.val ≠ 2 * m - 1 := fun h => haz (Fin.ext (by simp [z]; exact h))
          omega
        by_cases hau : a = u0
        · exact hau
        · exfalso
          rcases (hmem a).mpr ⟨by omega, ha_lt, hau⟩ with ha_fP | ha_o
          · exact hnot_fP a b hbp ha_fP
          · exact hnot_orp a b hbp ha_o
  have hb_u0 : b = u0 := by
    have hbp' := isKBlockingPair_symm P' M (m - 1) hbp
    by_cases hb1 : b.val < 2 * t
    · exact absurd hb1 (hnot_v1 b a hbp')
    · by_cases hbz : b = z
      · exact absurd hbz (hnot_z b a hbp')
      · have hb_lt : b.val < 2 * m - 1 := by
          have : b.val ≠ 2 * m - 1 := fun h => hbz (Fin.ext (by simp [z]; exact h))
          omega
        by_cases hbu : b = u0
        · exact hbu
        · exfalso
          rcases (hmem b).mpr ⟨by omega, hb_lt, hbu⟩ with hb_fP | hb_o
          · exact hnot_fP b a hbp' hb_fP
          · exact hnot_orp b a hbp' hb_o
  exact hbp.1 (ha_u0.trans hb_u0.symm)

private theorem pairsVerts_alt_eq {n : Nat} :
    ∀ (pt : List (Fin n × Fin n)) (c z' : Fin n),
      pairsVerts (altBridges c pt z') = c :: (pairsVerts pt ++ [z'])
  | [], _, _ => rfl
  | (_, w) :: rs, c, z' => by
    simp only [altBridges, pairsVerts, List.cons_append, pairsVerts_alt_eq rs w z']

private theorem lastW_mem_altBridges {n : Nat} :
    ∀ (q_ps : List (Fin n × Fin n)) (cu z' : Fin n) (q0 : Fin n × Fin n),
      (lastW q0 q_ps, z') ∈ altBridges cu (q0 :: q_ps) z'
  | [], _, _, _ => by simp [lastW, altBridges]
  | q1 :: qs, cu, z', q0 => by
    simp only [lastW, altBridges]
    exact List.mem_cons_of_mem _ (lastW_mem_altBridges qs q0.2 z' q1)

private theorem intBridges_sub_altBridges {n : Nat} :
    ∀ (q_ps : List (Fin n × Fin n)) (cu z' : Fin n) (q0 ab : Fin n × Fin n),
      ab ∈ internalBridges q0 q_ps → ab ∈ altBridges cu (q0 :: q_ps) z'
  | [], _, _, _, _, h => by cases h
  | q1 :: qs, cu, z', q0, ab, h => by
    simp only [internalBridges, List.mem_cons] at h
    simp only [altBridges]
    rcases h with rfl | h'
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (intBridges_sub_altBridges qs q0.2 z' q1 ab h')

private theorem pathVerts_cases {n : Nat} :
    ∀ (q_ps : List (Fin n × Fin n)) (q0 : Fin n × Fin n) (x : Fin n),
      x ∈ pairsVerts (q0 :: q_ps) →
      x = q0.1 ∨ x = lastW q0 q_ps ∨ ∃ ab ∈ internalBridges q0 q_ps, x = ab.1 ∨ x = ab.2
  | [], q0, x, hx => by
    simp only [pairsVerts, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
  | q1 :: qs, q0, x, hx => by
    dsimp only [pairsVerts] at hx
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact Or.inl rfl
    · rcases List.mem_cons.mp hx1 with rfl | hx'
      · exact Or.inr (Or.inr ⟨(q0.2, q1.1), List.mem_cons_self, Or.inl rfl⟩)
      · rcases pathVerts_cases qs q1 x hx' with rfl | hl | ⟨ab, hab, hxy⟩
        · exact Or.inr (Or.inr ⟨(q0.2, q1.1), List.mem_cons_self, Or.inr rfl⟩)
        · exact Or.inr (Or.inl hl)
        · exact Or.inr (Or.inr ⟨ab, List.mem_cons_of_mem _ hab, hxy⟩)

private theorem lastW_mem_pairsVerts {n : Nat} :
    ∀ (q_ps : List (Fin n × Fin n)) (q0 : Fin n × Fin n),
      lastW q0 q_ps ∈ pairsVerts (q0 :: q_ps)
  | [], q0 => by simp [lastW, pairsVerts]
  | q1 :: qs, q0 => by
    simp only [lastW, pairsVerts]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (lastW_mem_pairsVerts qs q1))

private theorem add_pred_not_le {m : Nat} (hm : 3 ≤ m) (h : m + (m - 1) ≤ 2 * m - 2) : False := by
  omega

private theorem pos_add_not_le {a k : Nat} (h1 : 1 ≤ a) (h2 : a + k ≤ k) : False := by
  omega

set_option maxHeartbeats 800000 in
/-- **Theorem 2B + Theorem 1 (`admitsKStable_of_zeroAsym_altPath_multicycle`)**:
    In Ultra-Rigid Case Ib (`3 ≤ m`, `t ≤ m - 2`) with `P'.rank (f u) u = 1` for all `u ∈ U₀`,
    **for arbitrary cycle decomposition of `f`**, any `0-Asym` alternating path
    `u₀ - v₁ = w₁ - ... - v_r = w_r - z` (`r ≥ 1`) with `P'.rank v₁ u₀ ≤ 2 * m - 2` whose
    `3` active pairs `(u₀, w_r), (v₁, z), (v₁, w_r)` do not block extends to an
    `(m - 1)`-stable matching via safe cross-cycle orphan pairing avoiding `y_{w_r}`. -/
theorem admitsKStable_of_zeroAsym_altPath_multicycle {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (f : Fin (2 * m) → Fin (2 * m))
    (hf_prop : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      2 * t ≤ (f u).val ∧ (f u).val < 2 * m - 1 ∧ f u ≠ u ∧ f (f u) ≠ u ∧
      P'.rank u (f u) = m ∧ P'.rank (f u) u = 1 ∧
      ∀ w : Fin (2 * m), 2 * t ≤ w.val → w.val < 2 * m - 1 → w ≠ u → w ≠ f u →
        m ≤ P'.rank (f u) w)
    (hf_inj : ∀ u1 u2 : Fin (2 * m), 2 * t ≤ u1.val → u1.val < 2 * m - 1 →
      2 * t ≤ u2.val → u2.val < 2 * m - 1 → f u1 = f u2 → u1 = u2)
    (hf_surj : ∀ v : Fin (2 * m), 2 * t ≤ v.val → v.val < 2 * m - 1 →
      ∃ u : Fin (2 * m), 2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ f u = v)
    (u0 : Fin (2 * m)) (hu0_ge : 2 * t ≤ u0.val) (hu0_lt : u0.val < 2 * m - 1)
    (p0 : Fin (2 * m) × Fin (2 * m)) (ps : List (Fin (2 * m) × Fin (2 * m)))
    (hpath_m1 : ∀ p ∈ p0 :: ps, p.1.val < 2 * t ∧ p.2 = m1Partner p.1)
    (hpath_nd : (pairsVerts (p0 :: ps)).Nodup)
    (hbridges : ∀ ab ∈ internalBridges p0 ps,
      P'.rank ab.1 ab.2 ≤ m - 1 ∧ P'.rank ab.2 ab.1 ≤ m - 1)
    (hv1_bd_u0 : P'.rank p0.1 u0 ≤ 2 * m - 2)
    (hno_u0_wr : ¬ (P'.rank u0 (lastW p0 ps) + (m - 1) ≤ P'.rank u0 p0.1 ∧
                    P'.rank (lastW p0 ps) u0 + (m - 1) ≤ P'.rank (lastW p0 ps) ⟨2 * m - 1, by omega⟩))
    (hno_v1_z : ¬ (P'.rank p0.1 ⟨2 * m - 1, by omega⟩ + (m - 1) ≤ P'.rank p0.1 u0 ∧
                   P'.rank ⟨2 * m - 1, by omega⟩ p0.1 + (m - 1) ≤ P'.rank ⟨2 * m - 1, by omega⟩ (lastW p0 ps)))
    (hno_v1_wr : ¬ (P'.rank p0.1 (lastW p0 ps) + (m - 1) ≤ P'.rank p0.1 u0 ∧
                    P'.rank (lastW p0 ps) p0.1 + (m - 1) ≤ P'.rank (lastW p0 ps) ⟨2 * m - 1, by omega⟩)) :
    admitsKStable P' (m - 1) := by
  let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  let path := p0 :: ps
  let pathVerts := pairsVerts path
  let v1 := p0.1
  let wr := lastW p0 ps
  have hpath_lt : ∀ x ∈ pathVerts, x.val < 2 * t := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts_gen path x).mp hx
    have hpm := hpath_m1 p hp
    rcases hpx with rfl | rfl
    · exact hpm.1
    · rw [hpm.2]; exact m1Partner_lt hpm.1
  have hpath_m1_closed : ∀ x ∈ pathVerts, m1Partner x ∈ pathVerts := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts_gen path x).mp hx
    have hpm := hpath_m1 p hp
    apply (mem_pairsVerts_gen path (m1Partner x)).mpr
    refine ⟨p, hp, ?_⟩
    rcases hpx with rfl | rfl
    · exact Or.inr hpm.2.symm
    · rw [hpm.2, m1Partner_involution]; exact Or.inl rfl
  let keptIdx : List (Fin t) :=
    (List.finRange t).filter (fun i => decide (⟨2 * i.val, by omega⟩ ∉ pathVerts))
  let v1Kept : List (Fin (2 * m) × Fin (2 * m)) :=
    keptIdx.map (fun i => (⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩))
  let activePairs := v1Kept ++ altBridges u0 path z
  have hv1Kept_mem : ∀ x : Fin (2 * m), x ∈ pairsVerts v1Kept ↔ x.val < 2 * t ∧ x ∉ pathVerts := by
    intro x
    constructor
    · intro hx
      obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts_gen v1Kept x).mp hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi_nmem : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ∉ pathVerts := by
        simpa [keptIdx] using (List.mem_filter.mp hi).2
      have hx_lt : x.val < 2 * t := by
        rcases hpx with rfl | rfl <;> simp <;> omega
      have hx_nmem : x ∉ pathVerts := by
        rcases hpx with h1 | h2
        · rw [h1]; exact hi_nmem
        · intro hmem
          have hm1 := hpath_m1_closed _ hmem
          have hm1_eq : m1Partner x = ⟨2 * i.val, by omega⟩ := by
            rw [h2]; apply Fin.ext; simp [m1Partner]
          rw [hm1_eq] at hm1
          exact hi_nmem hm1
      exact ⟨hx_lt, hx_nmem⟩
    · intro ⟨hx_lt, hx_nmem⟩
      let i : Fin t := ⟨x.val / 2, by omega⟩
      have hi_nmem : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ∉ pathVerts := by
        intro hmem
        by_cases hev : x.val % 2 = 0
        · have hxeq : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) = x := Fin.ext (by simp [i]; omega)
          rw [hxeq] at hmem; exact hx_nmem hmem
        · have hm1 := hpath_m1_closed _ hmem
          have hev2 : (2 * i.val) % 2 = 0 := by omega
          have hm1_eq : m1Partner ⟨2 * i.val, by omega⟩ = x := by
            apply Fin.ext; simp [m1Partner, hev2, i]; omega
          rw [hm1_eq] at hm1
          exact hx_nmem hm1
      have hi_mem : i ∈ keptIdx := by simp [keptIdx, hi_nmem]
      apply (mem_pairsVerts_gen v1Kept x).mpr
      refine ⟨(⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩), List.mem_map_of_mem hi_mem, ?_⟩
      by_cases hev : x.val % 2 = 0
      · left; exact Fin.ext (by simp [i]; omega)
      · right; exact Fin.ext (by simp [i]; omega)
  have hv1Kept_nd : (pairsVerts v1Kept).Nodup := by
    have aux : ∀ (l : List (Fin t)), l.Nodup →
        (pairsVerts (l.map (fun i => ((⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩) :
          Fin (2 * m) × Fin (2 * m))))).Nodup := by
      intro l hnd
      induction l with
      | nil => simp [pairsVerts]
      | cons i is ih =>
        have hnd' := List.nodup_cons.mp hnd
        simp only [List.map_cons, pairsVerts, List.nodup_cons]
        have hne : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * i.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        have h1_is : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ∉
            pairsVerts (is.map (fun j => (⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩))) := by
          intro hm
          obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts_gen _ _).mp hm
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
          have hveq : (2 * i.val = 2 * j.val) ∨ (2 * i.val = 2 * j.val + 1) := by
            rcases hpx with h | h <;> have := congrArg Fin.val h <;> simp at this <;> omega
          have hij : i = j := Fin.ext (by omega)
          exact hnd'.1 (hij ▸ hj)
        have h2_is : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) ∉
            pairsVerts (is.map (fun j => (⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩))) := by
          intro hm
          obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts_gen _ _).mp hm
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
          have hveq : (2 * i.val + 1 = 2 * j.val) ∨ (2 * i.val + 1 = 2 * j.val + 1) := by
            rcases hpx with h | h <;> have := congrArg Fin.val h <;> simp at this <;> omega
          have hij : i = j := Fin.ext (by omega)
          exact hnd'.1 (hij ▸ hj)
        refine ⟨fun hm => ?_, h2_is, ih hnd'.2⟩
        rcases List.mem_cons.mp hm with heq | hm'
        · exact hne heq
        · exact h1_is hm'
    exact aux keptIdx ((List.nodup_finRange t).filter _)
  have halt_nd : (pairsVerts (altBridges u0 path z)).Nodup := by
    rw [pairsVerts_alt_eq path u0 z, List.nodup_cons]
    have hu0_nmem_p : u0 ∉ pathVerts := fun h => by have := hpath_lt u0 h; omega
    have hz_nmem_p : z ∉ pathVerts := fun h => by have := hpath_lt z h; simp [z] at this; omega
    have hu0z : u0 ≠ z := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
    refine ⟨fun hm => ?_, ?_⟩
    · rcases List.mem_append.mp hm with hm1 | hm2
      · exact hu0_nmem_p hm1
      · rw [List.mem_singleton] at hm2; exact hu0z hm2
    · rw [List.nodup_append]
      exact ⟨hpath_nd, by simp, fun a ha b hb heq => by
        rw [List.mem_singleton] at hb; subst hb; exact hz_nmem_p (heq ▸ ha)⟩
  have hact_nd : (pairsVerts activePairs).Nodup := by
    dsimp only [activePairs]
    rw [pairsVerts_append_gen, List.nodup_append]
    refine ⟨hv1Kept_nd, halt_nd, fun a ha b hb heq => ?_⟩
    subst heq
    have ha' := (hv1Kept_mem a).mp ha
    rw [pairsVerts_alt_eq path u0 z, List.mem_cons] at hb
    rcases hb with rfl | hb'
    · omega
    · rcases List.mem_append.mp hb' with hp | hz'
      · exact ha'.2 hp
      · rw [List.mem_singleton] at hz'; subst hz'; simp [z] at ha'; omega
  -- Choose `bad` = unique `y ∈ U₀` with `P'.rank wr y = m` if one exists
  let bad : Fin (2 * m) :=
    if h : ∃ y : Fin (2 * m), 2 * t ≤ y.val ∧ y.val < 2 * m - 1 ∧ P'.rank wr y = m
    then h.choose else u0
  obtain ⟨fP, orps, hnd, horp_ev, hmem, hstep, hbad, hpre⟩ :=
    u0_pairing_exists hm ht f
      (fun u h1 h2 => let h := hf_prop u h1 h2; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      hf_inj u0 hu0_ge hu0_lt bad
  have horp_rank_ne : ∀ o ∈ orps, P'.rank wr o ≠ m := by
    intro o ho heq
    have ho_i := (hmem o).mp (Or.inr ho)
    have hex : ∃ y : Fin (2 * m), 2 * t ≤ y.val ∧ y.val < 2 * m - 1 ∧ P'.rank wr y = m :=
      ⟨o, ho_i.1, ho_i.2.1, heq⟩
    have hbad_eq : P'.rank wr bad = m := by
      simp only [bad, dif_pos hex]
      exact hex.choose_spec.2.2
    exact hbad o ho (P'.valid.2.2 wr o bad (heq.trans hbad_eq.symm))
  have horp_nd : orps.Nodup := (List.nodup_append.mp hnd).2.1
  have hfp_nd : (pairsVerts fP).Nodup := (List.nodup_append.mp hnd).1
  let M_orp := matchingOfList orps horp_nd horp_ev
  have horp_info : ∀ o ∈ orps, 2 * t ≤ o.val ∧ o.val < 2 * m - 1 ∧ o ≠ u0 := fun o ho =>
    (hmem o).mp (Or.inr ho)
  have hact_disj_u0 : ∀ x : Fin (2 * m), (x ∈ pairsVerts fP ∨ x ∈ orps) → x ∉ pairsVerts activePairs := by
    intro x hx hact
    have hx_info := (hmem x).mp hx
    dsimp only [activePairs] at hact
    rw [pairsVerts_append_gen, List.mem_append] at hact
    rcases hact with h1 | h2
    · have := (hv1Kept_mem x).mp h1; omega
    · rw [pairsVerts_alt_eq path u0 z, List.mem_cons] at h2
      rcases h2 with rfl | h2'
      · exact hx_info.2.2 rfl
      · rcases List.mem_append.mp h2' with hp | hz'
        · have := hpath_lt x hp; omega
        · rw [List.mem_singleton] at hz'; subst hz'; simp [z] at hx_info
  let partnerFn : Fin (2 * m) → Fin (2 * m) := fun x =>
    if x ∈ orps then M_orp.partner x
    else if x ∈ pairsVerts fP then pairPartner fP x
    else pairPartner activePairs x
  have hfP_closed : ∀ x : Fin (2 * m), x ∈ pairsVerts fP →
      pairPartner fP x ∈ pairsVerts fP ∧ pairPartner fP x ∉ orps := by
    intro x hx
    have hpx_in : pairPartner fP x ∈ pairsVerts fP := by
      apply Classical.byContradiction; intro hnot
      have hinv := pairPartner_involution_of_nodup fP hfp_nd x
      rw [pairPartner_not_mem fP _ hnot] at hinv
      rw [hinv] at hnot
      exact hnot hx
    have hnd' := (List.nodup_append.mp hnd).2.2
    exact ⟨hpx_in, fun ho => hnd' _ hpx_in _ ho rfl⟩
  have hact_closed : ∀ x : Fin (2 * m), x ∉ orps → x ∉ pairsVerts fP →
      pairPartner activePairs x ∉ orps ∧ pairPartner activePairs x ∉ pairsVerts fP := by
    intro x hx1 hx2
    by_cases hxa : x ∈ pairsVerts activePairs
    · have hpx_in : pairPartner activePairs x ∈ pairsVerts activePairs := by
        apply Classical.byContradiction; intro hnot
        have hinv := pairPartner_involution_of_nodup activePairs hact_nd x
        rw [pairPartner_not_mem activePairs _ hnot] at hinv
        rw [hinv] at hnot
        exact hnot hxa
      exact ⟨fun ho => hact_disj_u0 _ (Or.inr ho) hpx_in,
        fun hf => hact_disj_u0 _ (Or.inl hf) hpx_in⟩
    · rw [pairPartner_not_mem activePairs x hxa]
      exact ⟨hx1, hx2⟩
  let M : Matching (2 * m) := {
    partner := partnerFn
    involution := fun x => by
      dsimp only [partnerFn]
      by_cases hx1 : x ∈ orps
      · have hmx : M_orp.partner x ∈ orps := ((matchingOfList_spec orps horp_nd horp_ev x).1 hx1).1
        simp only [hx1, hmx, ite_true]
        exact M_orp.involution x
      · by_cases hx2 : x ∈ pairsVerts fP
        · have hc := hfP_closed x hx2
          simp only [hx1, hx2, hc.2, hc.1, ite_false, ite_true]
          exact pairPartner_involution_of_nodup fP hfp_nd x
        · have hc := hact_closed x hx1 hx2
          simp only [hx1, hx2, hc.1, hc.2, ite_false]
          exact pairPartner_involution_of_nodup activePairs hact_nd x
  }
  have hM_act_pair : ∀ (a b : Fin (2 * m)), (a, b) ∈ altBridges u0 path z →
      M.partner a = b ∧ M.partner b = a := by
    intro a b hab
    have hab_act : (a, b) ∈ activePairs := List.mem_append_right _ hab
    have ha_v : a ∈ pairsVerts activePairs :=
      (mem_pairsVerts_gen activePairs a).mpr ⟨(a, b), hab_act, Or.inl rfl⟩
    have hb_v : b ∈ pairsVerts activePairs :=
      (mem_pairsVerts_gen activePairs b).mpr ⟨(a, b), hab_act, Or.inr rfl⟩
    have ha_no : a ∉ orps := fun h => hact_disj_u0 a (Or.inr h) ha_v
    have hb_no : b ∉ orps := fun h => hact_disj_u0 b (Or.inr h) hb_v
    have ha_nf : a ∉ pairsVerts fP := fun h => hact_disj_u0 a (Or.inl h) ha_v
    have hb_nf : b ∉ pairsVerts fP := fun h => hact_disj_u0 b (Or.inl h) hb_v
    have hpp := pairPartner_of_mem_pairs activePairs hact_nd (a, b) hab_act
    simp only [M, partnerFn, ha_no, ha_nf, hb_no, hb_nf, ite_false]
    exact hpp
  have hM_u0 : M.partner u0 = v1 ∧ M.partner v1 = u0 := hM_act_pair u0 v1 List.mem_cons_self
  have hM_wr : M.partner wr = z ∧ M.partner z = wr := hM_act_pair wr z (lastW_mem_altBridges ps u0 z p0)
  have hM_kept : ∀ x : Fin (2 * m), x.val < 2 * t → x ∉ pathVerts →
      P'.rank x (M.partner x) ≤ m - 1 := by
    intro x hx_lt hx_nmem
    have hx_no : x ∉ orps := fun h => by have := (horp_info x h).1; omega
    have hx_nf : x ∉ pairsVerts fP := fun h => by have := ((hmem x).mp (Or.inl h)).1; omega
    have hx_kept : x ∈ pairsVerts v1Kept := (hv1Kept_mem x).mpr ⟨hx_lt, hx_nmem⟩
    obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts_gen v1Kept x).mp hx_kept
    have hp_act : p ∈ activePairs := List.mem_append_left _ hp
    have hpp := pairPartner_of_mem_pairs activePairs hact_nd p hp_act
    have hpx_eq : M.partner x = m1Partner x := by
      simp only [M, partnerFn, hx_no, hx_nf, ite_false]
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      rcases hpx with h1 | h2
      · rw [h1, hpp.1]; apply Fin.ext; simp [m1Partner]
      · rw [h2, hpp.2]; apply Fin.ext; simp [m1Partner]
    rw [hpx_eq]
    exact m1Partner_rank_le ht P' hM1 hx_lt
  have hM_path_imm : ∀ x ∈ pathVerts, x ≠ v1 → x ≠ wr →
      P'.rank x (M.partner x) ≤ m - 1 := by
    intro x hx hxv hxw
    rcases pathVerts_cases ps p0 x hx with heq | heq | ⟨ab, hab, hxab⟩
    · exact absurd heq hxv
    · exact absurd heq hxw
    · have hab_act := hM_act_pair ab.1 ab.2 (intBridges_sub_altBridges ps u0 z p0 ab hab)
      have hbr := hbridges ab hab
      rcases hxab with rfl | rfl
      · rw [hab_act.1]; exact hbr.1
      · rw [hab_act.2]; exact hbr.2
  have hM_fP : ∀ p ∈ fP, M.partner p.1 = p.2 ∧ M.partner p.2 = p.1 := by
    intro p hp
    have hp1_f : p.1 ∈ pairsVerts fP := (mem_pairsVerts_gen fP p.1).mpr ⟨p, hp, Or.inl rfl⟩
    have hp2_f : p.2 ∈ pairsVerts fP := (mem_pairsVerts_gen fP p.2).mpr ⟨p, hp, Or.inr rfl⟩
    have hnd' := (List.nodup_append.mp hnd).2.2
    have hp1_no : p.1 ∉ orps := fun h => hnd' _ hp1_f _ h rfl
    have hp2_no : p.2 ∉ orps := fun h => hnd' _ hp2_f _ h rfl
    have hpp := pairPartner_of_mem_pairs fP hfp_nd p hp
    simp only [M, partnerFn, hp1_no, hp2_no, hp1_f, hp2_f, ite_false, ite_true]
    exact hpp
  have hM_f_pair : ∀ v : Fin (2 * m), v ∈ pairsVerts fP →
      P'.rank v (M.partner v) ≤ m - 1 ∨ M.partner v = f v := by
    intro v hv
    obtain ⟨p, hp, hvp⟩ := (mem_pairsVerts_gen fP v).mp hv
    have hm_p := hM_fP p hp
    have hpf := hstep p hp
    have hp1_i := (hmem p.1).mp (Or.inl ((mem_pairsVerts_gen fP p.1).mpr ⟨p, hp, Or.inl rfl⟩))
    have hpr := (hf_prop p.1 hp1_i.1 hp1_i.2.1).2.2.2.2.2.1
    rcases hvp with rfl | rfl
    · right; exact hm_p.1.trans hpf
    · left; rw [hm_p.2, hpf]; omega
  have hM_orp : ∀ o ∈ orps, M.partner o ∈ orps ∧ M.partner o ≠ o ∧
      P'.rank o (M.partner o) ≤ 2 * m - 2 := by
    intro o ho
    have ho_i := horp_info o ho
    have hme : M.partner o = M_orp.partner o := by simp [M, partnerFn, ho]
    rw [hme]
    have hsp := (matchingOfList_spec orps horp_nd horp_ev o).1 ho
    have hnz : M_orp.partner o ≠ z := fun h => by
      have := (horp_info _ hsp.1).2.1
      change ((matchingOfList orps horp_nd horp_ev).partner o).val < 2 * m - 1 at this
      rw [h] at this; simp [z] at this
    have hrz := hCaseIb o ho_i.1 ho_i.2.1
    have hne_r : P'.rank o (M_orp.partner o) ≠ P'.rank o z := fun h => hnz (P'.valid.2.2 o _ z h)
    have hbd := (P'.valid.2.1 o (M_orp.partner o) hsp.2).2
    change P'.rank o z = 2 * m - 1 at hrz
    exact ⟨hsp.1, hsp.2, by change P'.rank o (M_orp.partner o) ≤ 2 * m - 2; omega⟩
  have hv1_lt : v1.val < 2 * t := (hpath_m1 p0 List.mem_cons_self).1
  have hwr_lt : wr.val < 2 * t := hpath_lt wr (lastW_mem_pairsVerts ps p0)
  have hu0_bd : P'.rank u0 (M.partner u0) ≤ 2 * m - 2 := by
    rw [hM_u0.1]
    have hne_z : v1 ≠ z := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
    have hne_u0 : v1 ≠ u0 := fun h => by subst h; omega
    have hle := (P'.valid.2.1 u0 v1 hne_u0).2
    have hneq_r : P'.rank u0 v1 ≠ P'.rank u0 z := fun h => hne_z (P'.valid.2.2 u0 v1 z h)
    have hrz : P'.rank u0 z = 2 * m - 1 := hCaseIb u0 hu0_ge hu0_lt
    omega
  have hv1_bd : P'.rank v1 (M.partner v1) ≤ 2 * m - 2 := by
    rw [hM_u0.2]; exact hv1_bd_u0
  have hwr_bd : P'.rank wr (M.partner wr) ≤ 2 * m - 1 := by
    rw [hM_wr.1]
    have hne : z ≠ wr := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
    exact (P'.valid.2.1 wr z hne).2
  -- Show no blocking pair can touch `V₁ \ {v1, wr}`, `pairsVerts fP`, or `orps`
  have hnot_v1_other : ∀ x y : Fin (2 * m), isKBlockingPair P' M (m - 1) x y →
      x.val < 2 * t → x = v1 ∨ x = wr := by
    intro x y hbp hx
    by_cases hxv : x = v1
    · exact Or.inl hxv
    · by_cases hxw : x = wr
      · exact Or.inr hxw
      · exfalso
        have himm : P'.rank x (M.partner x) ≤ m - 1 := by
          by_cases hxp : x ∈ pathVerts
          · exact hM_path_imm x hxp hxv hxw
          · exact hM_kept x hx hxp
        have hpos := (P'.valid.2.1 x y hbp.1.symm).1
        have h1 := hbp.2.2.1
        omega
  have hnot_fP_orps : ∀ x y : Fin (2 * m), isKBlockingPair P' M (m - 1) x y →
      x ∉ pairsVerts fP ∧ x ∉ orps := by
    have hnot_fP : ∀ x y : Fin (2 * m), isKBlockingPair P' M (m - 1) x y → x ∉ pairsVerts fP := by
      intro x y ⟨hxy, hMxy, h1, h2⟩ hx
      have hx_i := (hmem x).mp (Or.inl hx)
      rcases hM_f_pair x hx with himm | hfx
      · have hpos := (P'.valid.2.1 x y hxy.symm).1; omega
      · have hxm : P'.rank x (M.partner x) = m := by
          rw [hfx]; exact (hf_prop x hx_i.1 hx_i.2.1).2.2.2.2.1
        have hxy1 : P'.rank x y = 1 := by
          have hpos := (P'.valid.2.1 x y hxy.symm).1; omega
        obtain ⟨y_pre, hyp1, hyp2, hyp_f⟩ := hf_surj x hx_i.1 hx_i.2.1
        have hyp_prop := hf_prop y_pre hyp1 hyp2
        rw [hyp_f] at hyp_prop
        have hy_eq : y = y_pre := P'.valid.2.2 x y y_pre (hxy1.trans hyp_prop.2.2.2.2.2.1.symm)
        subst hy_eq
        by_cases hyu0 : y = u0
        · rw [hyu0] at hyp_f h2
          have hrm : P'.rank u0 x = m := by
            have := (hf_prop u0 hu0_ge hu0_lt).2.2.2.2.1
            rwa [hyp_f] at this
          omega
        · rcases (hmem y).mpr ⟨hyp1, hyp2, hyu0⟩ with hy_fP | hy_o
          · rcases hM_f_pair y hy_fP with himm | hfy
            · have hpos := (P'.valid.2.1 y x hxy).1; omega
            · apply hMxy
              have : M.partner y = x := hfy.trans hyp_f
              rw [← this, M.involution]
          · have hy_o_i := hM_orp y hy_o
            have hym : P'.rank y x = m := hyp_prop.2.2.2.2.1
            omega
    refine fun x y hbp => ⟨hnot_fP x y hbp, fun hx => ?_⟩
    obtain ⟨hxy, hMxy, h1, h2⟩ := hbp
    have hx_i := horp_info x hx
    have hx_o := hM_orp x hx
    have hxy_le : P'.rank x y ≤ m - 1 := by omega
    by_cases hy_lt : y.val < 2 * t
    · rcases hnot_v1_other y x (isKBlockingPair_symm P' M (m - 1) ⟨hxy, hMxy, h1, h2⟩) hy_lt with hyv | hyw
      · have hxy_le' : P'.rank x v1 ≤ m - 1 := hyv ▸ hxy_le
        have hge_m : m ≤ P'.rank v1 x := by
          apply Classical.byContradiction; intro hlt
          exact hpiv x v1 hx_i.1 hv1_lt ⟨hxy_le', Nat.le_sub_one_of_lt (Nat.lt_of_not_le hlt)⟩
        rw [hyv] at h2
        have hle := Nat.le_trans h2 hv1_bd
        omega
      · have hxy_le' : P'.rank x wr ≤ m - 1 := hyw ▸ hxy_le
        have hge_m : m ≤ P'.rank wr x := by
          apply Classical.byContradiction; intro hlt
          exact hpiv x wr hx_i.1 hwr_lt ⟨hxy_le', Nat.le_sub_one_of_lt (Nat.lt_of_not_le hlt)⟩
        rw [hyw] at h2
        have hle := Nat.le_trans h2 hwr_bd
        have hreq : P'.rank wr x = m := by omega
        exact horp_rank_ne x hx hreq
    · by_cases hyz : y = z
      · rw [hyz] at hxy_le
        have := hCaseIb x hx_i.1 hx_i.2.1
        change P'.rank x z = 2 * m - 1 at this
        omega
      · have hy_lt' : y.val < 2 * m - 1 := by
          have : y.val ≠ 2 * m - 1 := fun h => hyz (Fin.ext (by simp [z]; exact h))
          omega
        obtain ⟨x_pre, hxp1, hxp2, hxp_f⟩ := hf_surj x hx_i.1 hx_i.2.1
        have hxp_prop := hf_prop x_pre hxp1 hxp2
        rw [hxp_f] at hxp_prop
        have hy_eq : y = x_pre := by
          apply Classical.byContradiction; intro hne
          have hlt := hxp_prop.2.2.2.2.2.2 y (Nat.not_lt.mp hy_lt) hy_lt' hne hxy.symm
          exact absurd (Nat.le_trans hlt hxy_le)
            (Nat.not_le.mpr (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hm) Nat.zero_lt_one))
        subst hy_eq
        rcases hpre x hx y hxp1 hxp2 hxp_f with hy_u0 | ⟨p, hp, hpy⟩
        · rw [hy_u0] at hxp_f h2
          have hrm : P'.rank u0 x = m := by
            have := (hf_prop u0 hu0_ge hu0_lt).2.2.2.2.1
            rwa [hxp_f] at this
          exact add_pred_not_le hm (by have hle := Nat.le_trans h2 hu0_bd; rwa [hrm] at hle)
        · have hp1_i := (hmem p.1).mp (Or.inl ((mem_pairsVerts_gen fP p.1).mpr ⟨p, hp, Or.inl rfl⟩))
          have hpr := (hf_prop p.1 hp1_i.1 hp1_i.2.1).2.2.2.2.2.1
          have hmp := (hM_fP p hp).2
          have hstp := hstep p hp
          have himm : P'.rank y (M.partner y) ≤ m - 1 := by
            rw [← hpy, hmp, hstp, hpr]
            exact Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (by decide) hm)
          have hpos := (P'.valid.2.1 y x hxy).1
          exact pos_add_not_le hpos (Nat.le_trans h2 himm)
  have hactive_mem : ∀ x y : Fin (2 * m), isKBlockingPair P' M (m - 1) x y →
      x = u0 ∨ x = v1 ∨ x = wr ∨ x = z := by
    intro x y hbp
    by_cases hx_lt : x.val < 2 * t
    · rcases hnot_v1_other x y hbp hx_lt with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
    · by_cases hxz : x = z
      · exact Or.inr (Or.inr (Or.inr hxz))
      · by_cases hxu : x = u0
        · exact Or.inl hxu
        · exfalso
          have hx_lt' : x.val < 2 * m - 1 := by
            have : x.val ≠ 2 * m - 1 := fun h => hxz (Fin.ext (by simp [z]; exact h))
            omega
          rcases (hmem x).mpr ⟨by omega, hx_lt', hxu⟩ with hx_fP | hx_o
          · exact (hnot_fP_orps x y hbp).1 hx_fP
          · exact (hnot_fP_orps x y hbp).2 hx_o
  have hno_u0_z : ∀ x y : Fin (2 * m), isKBlockingPair P' M (m - 1) x y →
      ¬ (x = u0 ∧ y = z) := by
    intro x y hbp ⟨hx, hy⟩
    rw [hx, hy] at hbp
    have h1 := hbp.2.2.1
    rw [hCaseIb u0 hu0_ge hu0_lt] at h1
    omega
  refine ⟨M, fun a b hbp => ?_⟩
  rcases hactive_mem a b hbp with ha | ha | ha | ha <;>
    rcases hactive_mem b a (isKBlockingPair_symm P' M (m - 1) hbp) with hb | hb | hb | hb
  · exact hbp.1 (ha.trans hb.symm)
  · rw [ha, hb] at hbp; exact hbp.2.1 hM_u0.1
  · rw [ha, hb] at hbp; apply hno_u0_wr; refine ⟨?_, ?_⟩
    · have h1 := hbp.2.2.1; rwa [hM_u0.1] at h1
    · have h2 := hbp.2.2.2; rwa [hM_wr.1] at h2
  · exact hno_u0_z a b hbp ⟨ha, hb⟩
  · rw [ha, hb] at hbp; exact hbp.2.1 hM_u0.2
  · exact hbp.1 (ha.trans hb.symm)
  · rw [ha, hb] at hbp; apply hno_v1_wr; refine ⟨?_, ?_⟩
    · have h1 := hbp.2.2.1; rwa [hM_u0.2] at h1
    · have h2 := hbp.2.2.2; rwa [hM_wr.1] at h2
  · rw [ha, hb] at hbp; apply hno_v1_z; refine ⟨?_, ?_⟩
    · have h1 := hbp.2.2.1; rwa [hM_u0.2] at h1
    · have h2 := hbp.2.2.2; rwa [hM_wr.2] at h2
  · rw [ha, hb] at hbp; apply hno_u0_wr; refine ⟨?_, ?_⟩
    · have h2 := hbp.2.2.2; rwa [hM_u0.1] at h2
    · have h1 := hbp.2.2.1; rwa [hM_wr.1] at h1
  · rw [ha, hb] at hbp; apply hno_v1_wr; refine ⟨?_, ?_⟩
    · have h2 := hbp.2.2.2; rwa [hM_u0.2] at h2
    · have h1 := hbp.2.2.1; rwa [hM_wr.1] at h1
  · exact hbp.1 (ha.trans hb.symm)
  · rw [ha, hb] at hbp; exact hbp.2.1 hM_wr.1
  · exact hno_u0_z b a (isKBlockingPair_symm P' M (m - 1) hbp) ⟨hb, ha⟩
  · rw [ha, hb] at hbp; apply hno_v1_z; refine ⟨?_, ?_⟩
    · have h2 := hbp.2.2.2; rwa [hM_u0.2] at h2
    · have h1 := hbp.2.2.1; rwa [hM_wr.2] at h1
  · rw [ha, hb] at hbp; exact hbp.2.1 hM_wr.2
  · exact hbp.1 (ha.trans hb.symm)

/-! ### 4. Theorem 3: Sparse-`M₁` / Dense-`H_{m-1}[V₁]` Closure (`even_ultra_ib_sparse_m1_2case`) -/

private theorem m1Partner_ne_self {m : Nat} (x : Fin (2 * m)) : m1Partner x ≠ x := by
  dsimp only [m1Partner]
  split <;> intro h <;> have := congrArg Fin.val h <;> simp at this <;> omega

private theorem nodup_map_on {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have hnd' := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hnd'.2 (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    obtain ⟨b, hb, hfab⟩ := List.mem_map.mp hm
    exact hnd'.1 ((hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfab) ▸ hb)

private def v1List {m : Nat} (t : Nat) (ht : 2 * t ≤ 2 * m) : List (Fin (2 * m)) :=
  (List.finRange (2 * t)).map (fun i => ⟨i.val, by omega⟩)

private theorem nodup_v1List {m t : Nat} (ht : 2 * t ≤ 2 * m) : (v1List t ht).Nodup := by
  dsimp only [v1List]
  refine nodup_map_on (List.nodup_finRange (2 * t)) ?_
  intro a _ b _ h
  exact Fin.ext (by have := congrArg Fin.val h; simpa using this)

private theorem length_v1List {m t : Nat} (ht : 2 * t ≤ 2 * m) : (v1List t ht).length = 2 * t := by
  simp [v1List]

private theorem mem_v1List {m t : Nat} (ht : 2 * t ≤ 2 * m) (x : Fin (2 * m)) :
    x ∈ v1List t ht ↔ x.val < 2 * t := by
  dsimp only [v1List]
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact i.isLt
  · intro hx
    exact List.mem_map.mpr ⟨⟨x.val, hx⟩, List.mem_finRange _, Fin.ext rfl⟩

private theorem sum_map_add {α : Type} (L : List α) (g h : α → Nat) :
    (L.map (fun a => g a + h a)).sum = (L.map g).sum + (L.map h).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_const {α : Type} (L : List α) (c : Nat) :
    (L.map (fun _ => c)).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega

private theorem sum_map_countP_swap {α β : Type} (L1 : List α) (L2 : List β) (p : α → β → Bool) :
    (L1.map (fun a => (L2.filter (fun b => p a b)).length)).sum =
    (L2.map (fun b => (L1.filter (fun a => p a b)).length)).sum := by
  induction L1 with
  | nil => simp [sum_map_const]
  | cons a as ih =>
    have hsplit : (L2.map (fun b => ((a :: as).filter (fun x => p x b)).length)).sum =
        (L2.filter (fun b => p a b)).length + (L2.map (fun b => (as.filter (fun x => p x b)).length)).sum := by
      clear ih
      induction L2 with
      | nil => simp
      | cons b bs ih2 =>
        by_cases h : p a b = true
        · simp only [List.map_cons, List.sum_cons, List.filter_cons, h, ↓reduceIte, List.length_cons] at ih2 ⊢
          omega
        · have hf : p a b = false := by cases hb : p a b <;> simp_all
          simp only [List.map_cons, List.sum_cons, List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte] at ih2 ⊢
          omega
    simp only [List.map_cons, List.sum_cons, ih, hsplit]

private theorem sum_map_le_of_le {α : Type} (L : List α) (g h : α → Nat)
    (hle : ∀ a ∈ L, g a ≤ h a) :
    (L.map g).sum ≤ (L.map h).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hle a List.mem_cons_self
    have h2 := ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))
    omega

private theorem sum_filter_partition {α : Type} (L : List α) (p : α → Bool) (g : α → Nat) :
    ((L.filter p).map g).sum + ((L.filter (fun x => !p x)).map g).sum = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    cases h : p a <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.sum_cons] at ih ⊢ <;> omega

private theorem filter_length_partition {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  have h := sum_filter_partition L p (fun _ => 1)
  simpa [sum_map_const] using h

private theorem exists_lt_of_sum_lt {α : Type} (L : List α) (g : α → Nat) (B : Nat)
    (hlt : (L.map g).sum < L.length * B) :
    ∃ a ∈ L, g a < B := by
  induction L with
  | nil => simp at hlt
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at hlt
    by_cases ha : g a < B
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨b, hb, hgb⟩ := ih (by omega)
      exact ⟨b, List.mem_cons_of_mem _ hb, hgb⟩

private theorem inj_list_len_le_range {α : Type} (L : List α) (hnd : L.Nodup)
    (f : α → Nat) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b)
    (lo len : Nat) (hbd : ∀ a ∈ L, lo ≤ f a ∧ f a < lo + len) :
    L.length ≤ len := by
  have hfnd : (L.map f).Nodup := nodup_map_on hnd hinj
  have hsub : ∀ x ∈ L.map f, x ∈ List.range' lo len := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have h := hbd a ha
    exact List.mem_range'.mpr ⟨f a - lo, by omega, by omega⟩
  have hle := list_nodup_length_le hfnd hsub
  simp only [List.length_map, List.length_range'] at hle
  exact hle

private theorem nodup_nat_exists_ge_len (L : List Nat) (hnd : L.Nodup)
    (hpos : ∀ x ∈ L, 1 ≤ x) (hne : L ≠ []) :
    ∃ x ∈ L, L.length ≤ x := by
  apply Classical.byContradiction; intro hnone
  have hbd : ∀ x ∈ L, 1 ≤ x ∧ x < 1 + (L.length - 1) := by
    intro x hx
    have h1 := hpos x hx
    have h2 : ¬ L.length ≤ x := fun h => hnone ⟨x, hx, h⟩
    omega
  have hle := inj_list_len_le_range L hnd id (fun _ _ _ _ h => h) 1 (L.length - 1) hbd
  cases L with
  | nil => exact hne rfl
  | cons _ _ => simp only [List.length_cons, Nat.add_sub_cancel] at hle; omega

private theorem rank_filter_le_len {n : Nat} (P : PrefProfile n) (x : Fin n) (k : Nat)
    (hk : k ≤ n - 1) :
    ((List.finRange n).filter (fun y => decide (y ≠ x ∧ P.rank x y ≤ k))).length = k := by
  let S := (List.finRange n).filter (fun y => decide (y ≠ x))
  have hS_nd : S.Nodup := (List.nodup_finRange n).filter _
  have hS_len : S.length = n - 1 := by
    have hp := filter_length_partition (List.finRange n) (fun y => decide (y ≠ x))
    have hx_only : ((List.finRange n).filter (fun y => !decide (y ≠ x))).length = 1 := by
      have hsub1 : ∀ y ∈ (List.finRange n).filter (fun y => !decide (y ≠ x)), y ∈ [x] := by
        intro y hy
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hy
        exact List.mem_singleton.mpr hy.2
      have hsub2 : ∀ y ∈ [x], y ∈ (List.finRange n).filter (fun y => !decide (y ≠ x)) := by
        intro y hy
        rw [List.mem_singleton] at hy; subst hy
        simp [List.mem_filter, List.mem_finRange]
      have hnd1 := ((List.nodup_finRange n).filter (fun y => !decide (y ≠ x)))
      have hnd2 : ([x] : List (Fin n)).Nodup := by simp
      have ha := list_nodup_length_le hnd1 hsub1
      have hb := list_nodup_length_le hnd2 hsub2
      simp only [List.length_singleton] at ha hb
      omega
    have hfr : (List.finRange n).length = n := List.length_finRange
    have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
    dsimp only [S]
    omega
  let p : Fin n → Bool := fun y => decide (P.rank x y ≤ k)
  have hpart := filter_length_partition S p
  have hA_eq : S.filter p = (List.finRange n).filter (fun y => decide (y ≠ x ∧ P.rank x y ≤ k)) := by
    dsimp only [S, p]
    rw [List.filter_filter]
    congr 1; funext y
    cases h1 : decide (y ≠ x) <;> cases h2 : decide (P.rank x y ≤ k) <;> simp_all
  have hA_le : (S.filter p).length ≤ k := by
    apply inj_list_len_le_range (S.filter p) (hS_nd.filter p) (P.rank x)
      (fun a _ b _ => P.valid.2.2 x a b) 1 k
    intro a ha
    have ha' := List.mem_filter.mp ha
    have hax : a ≠ x := by simpa [S] using (List.mem_filter.mp ha'.1).2
    have hle : P.rank x a ≤ k := by simpa [p] using ha'.2
    have hpos := (P.valid.2.1 x a hax).1
    omega
  have hB_le : (S.filter (fun y => !p y)).length ≤ n - 1 - k := by
    apply inj_list_len_le_range (S.filter (fun y => !p y)) (hS_nd.filter _) (P.rank x)
      (fun a _ b _ => P.valid.2.2 x a b) (k + 1) (n - 1 - k)
    intro a ha
    have ha' := List.mem_filter.mp ha
    have hax : a ≠ x := by simpa [S] using (List.mem_filter.mp ha'.1).2
    have hgt : ¬ P.rank x a ≤ k := by simpa [p] using ha'.2
    have hbd := (P.valid.2.1 x a hax).2
    omega
  rw [← hA_eq]
  omega

private theorem rank_min_le_sub_len {n : Nat} (P : PrefProfile n) (x : Fin n)
    (S : List (Fin n)) (hnd : S.Nodup) (hne : S ≠ [])
    (hS : ∀ y ∈ S, y ≠ x) :
    ∃ y ∈ S, P.rank x y + S.length ≤ n := by
  have hex : ∃ y ∈ S, ∀ w ∈ S, P.rank x y ≤ P.rank x w := by
    clear hnd hS
    induction S with
    | nil => exact absurd rfl hne
    | cons a as ih =>
      cases as with
      | nil => exact ⟨a, List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]; exact Nat.le_refl _⟩
      | cons b bs =>
        obtain ⟨y, hy, hmin⟩ := ih (by simp)
        by_cases hle : P.rank x a ≤ P.rank x y
        · refine ⟨a, List.mem_cons_self, fun w hw => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact Nat.le_refl _
          · exact Nat.le_trans hle (hmin w hw')
        · refine ⟨y, List.mem_cons_of_mem _ hy, fun w hw => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · omega
          · exact hmin w hw'
  obtain ⟨y, hy, hmin⟩ := hex
  have hy_bd := (P.valid.2.1 x y (hS y hy)).2
  have hy_pos := (P.valid.2.1 x y (hS y hy)).1
  have hle := inj_list_len_le_range S hnd (P.rank x)
    (fun a _ b _ => P.valid.2.2 x a b) (P.rank x y) (n - P.rank x y) (fun w hw => by
      have hw1 := hmin w hw
      have hw2 := (P.valid.2.1 x w (hS w hw)).2
      have hwp := (P.valid.2.1 x w (hS w hw)).1
      have hadd : P.rank x y + (n - P.rank x y) = n := by omega
      rw [hadd]
      exact ⟨hw1, by omega⟩)
  have hle' : P.rank x y + S.length ≤ P.rank x y + (n - P.rank x y) := Nat.add_le_add_left hle _
  exact ⟨y, hy, by omega⟩

private theorem nodup_length_eq_of_mem_iff {α : Type} [DecidableEq α] {L1 L2 : List α}
    (h1 : L1.Nodup) (h2 : L2.Nodup) (hiff : ∀ x, x ∈ L1 ↔ x ∈ L2) :
    L1.length = L2.length :=
  Nat.le_antisymm (list_nodup_length_le h1 (fun x hx => (hiff x).mp hx))
    (list_nodup_length_le h2 (fun x hx => (hiff x).mpr hx))

private theorem filter_sub_length {α : Type} (L : List α) (p q : α → Bool)
    (hpq : ∀ a ∈ L, p a = true → q a = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    have ih' := ih (fun x hx => hpq x (List.mem_cons_of_mem _ hx))
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hq : q a <;> simp <;> omega
    · have hq := hpq a List.mem_cons_self hp
      simp only [hp, hq, ↓reduceIte, List.length_cons]
      omega

private theorem ultra_ib_nonH_and_deficit_bounds {m t : Nat} (hm : 5 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (f : Fin (2 * m) → Fin (2 * m))
    (hf_prop : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      2 * t ≤ (f u).val ∧ (f u).val < 2 * m - 1 ∧ f u ≠ u ∧ f (f u) ≠ u ∧
      P'.rank u (f u) = m ∧ P'.rank (f u) u ≤ m - 1 ∧
      ∀ w : Fin (2 * m), 2 * t ≤ w.val → w.val < 2 * m - 1 → w ≠ u → w ≠ f u →
        m ≤ P'.rank (f u) w)
    (hf_surj : ∀ v : Fin (2 * m), 2 * t ≤ v.val → v.val < 2 * m - 1 →
      ∃ u : Fin (2 * m), 2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ f u = v) :
    let htV : 2 * t ≤ 2 * m := by omega
    let ht1 : t ≤ m - 1 := by omega
    let V1 := v1List t htV
    let U0 := uBaseList m t ht1
    let nonH (a : Fin (2 * m)) :=
      V1.filter (fun b => decide (b ≠ a ∧ ¬ (P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1)))
    let dN (a : Fin (2 * m)) := (U0.filter (fun u => decide (P'.rank u a ≤ m - 1))).length
    (V1.map (fun a => (nonH a).length)).sum + 2 * (2 * m - 1) * (m - 2) ≤ 8 * t * (m - 1) ∧
    (V1.map (fun a => (2 * m - 1 - 2 * t) - dN a)).sum + (2 * m - 1 - 2 * t) * (m - 2) =
      2 * t * (2 * m - 1 - 2 * t) ∧
    (∀ a ∈ V1, dN a ≤ 2 * m - 1 - 2 * t) := by
  intro htV ht1 V1 U0 nonH dN
  have hV1_mem : ∀ x, x ∈ V1 ↔ x.val < 2 * t := mem_v1List htV
  have hU0_mem : ∀ u, u ∈ U0 ↔ 2 * t ≤ u.val ∧ u.val < 2 * m - 1 := mem_uBaseList m t ht1
  have hV1_len : V1.length = 2 * t := length_v1List htV
  have hU0_len : U0.length = 2 * m - 1 - 2 * t := uBaseList_length m t ht1
  have hV1_nd : V1.Nodup := nodup_v1List htV
  have hU0_nd : U0.Nodup := nodup_uBaseList m t ht1
  -- 1. For every `u ∈ U0`, `|{a ∈ V1 | P'.rank u a ≤ m - 1}| = m - 2`.
  have hu_degV1 : ∀ u ∈ U0, (V1.filter (fun a => decide (P'.rank u a ≤ m - 1))).length = m - 2 := by
    intro u hu
    have hu' := (hU0_mem u).mp hu
    obtain ⟨u_pre, hup1, hup2, hup_f⟩ := hf_surj u hu'.1 hu'.2
    have hup_prop := hf_prop u_pre hup1 hup2
    rw [hup_f] at hup_prop
    let topU := (List.finRange (2 * m)).filter (fun y => decide (y ≠ u ∧ P'.rank u y ≤ m - 1))
    have htopU_len : topU.length = m - 1 := rank_filter_le_len P' u (m - 1) (by omega)
    have htopU_nd : topU.Nodup := (List.nodup_finRange (2 * m)).filter _
    let pV1 : Fin (2 * m) → Bool := fun y => decide (y.val < 2 * t)
    have hpart := filter_length_partition topU pV1
    have htop_V1_len : (topU.filter pV1).length = (V1.filter (fun a => decide (P'.rank u a ≤ m - 1))).length := by
      apply nodup_length_eq_of_mem_iff (htopU_nd.filter pV1) (hV1_nd.filter _)
      intro y
      simp only [topU, pV1, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, hV1_mem]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨fun h => by subst h; omega, h2⟩, h1⟩
    have htop_U_len : (topU.filter (fun y => !pV1 y)).length = 1 := by
      have heq : (topU.filter (fun y => !pV1 y)).length = ([u_pre] : List (Fin (2 * m))).length := by
        apply nodup_length_eq_of_mem_iff (htopU_nd.filter _) (by simp : ([u_pre] : List (Fin (2 * m))).Nodup)
        intro y
        simp only [topU, pV1, List.mem_filter, List.mem_finRange, true_and,
          Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt, List.mem_singleton]
        constructor
        · rintro ⟨⟨hyu, hyr⟩, hy_ge⟩
          by_cases hyz : y = ⟨2 * m - 1, by omega⟩
          · rw [hyz] at hyr
            have hrz := hCaseIb u hu'.1 hu'.2
            omega
          · have hy_lt : y.val < 2 * m - 1 := by
              have : y.val ≠ 2 * m - 1 := fun h => hyz (Fin.ext (by simpa using h))
              omega
            apply Classical.byContradiction; intro hne
            have hge := hup_prop.2.2.2.2.2.2 y hy_ge hy_lt hne hyu
            omega
        · intro hy; subst hy
          exact ⟨⟨fun h => hup_prop.2.2.1 h.symm, by have := hup_prop.2.2.2.2.2.1; omega⟩, hup1⟩
      simpa only [List.length_singleton] using heq
    omega
  -- 2. Double-count `dN` and deficit sums.
  have hdN_le : ∀ a ∈ V1, dN a ≤ 2 * m - 1 - 2 * t := fun a _ =>
    Nat.le_trans (List.length_filter_le _ _) (by rw [hU0_len]; exact Nat.le_refl _)
  have hsum_dN : (V1.map dN).sum = (2 * m - 1 - 2 * t) * (m - 2) := by
    dsimp only [dN]
    rw [sum_map_countP_swap V1 U0 (fun a u => decide (P'.rank u a ≤ m - 1))]
    have hconst : (U0.map (fun u => (V1.filter (fun a => decide (P'.rank u a ≤ m - 1))).length)).sum =
        (U0.map (fun _ => m - 2)).sum := by
      congr 1; apply List.map_congr_left; intro u hu; exact hu_degV1 u hu
    rw [hconst, sum_map_const, hU0_len]
  have hsum_def : (V1.map (fun a => (2 * m - 1 - 2 * t) - dN a)).sum + (2 * m - 1 - 2 * t) * (m - 2) =
      2 * t * (2 * m - 1 - 2 * t) := by
    rw [← hsum_dN, ← sum_map_add]
    have hconst : (V1.map (fun a => (2 * m - 1 - 2 * t - dN a) + dN a)).sum =
        (V1.map (fun _ => 2 * m - 1 - 2 * t)).sum := by
      congr 1; apply List.map_congr_left; intro a ha
      have := hdN_le a ha; omega
    rw [hconst, sum_map_const, hV1_len]
  -- 3. Bound `|B_a| + (2*m - 2*t) ≥ (m - 2) + dN a` and double-count asymmetric pairs vs `nonH`.
  let UList := (List.finRange (2 * m)).filter (fun u => decide (2 * t ≤ u.val))
  have hUList_nd : UList.Nodup := (List.nodup_finRange (2 * m)).filter _
  have hUList_len : UList.length = 2 * m - 2 * t := by
    have hp := filter_length_partition (List.finRange (2 * m)) (fun u => decide (u.val < 2 * t))
    have hV1_eq : ((List.finRange (2 * m)).filter (fun u => decide (u.val < 2 * t))).length = 2 * t := by
      have hlen : ((List.finRange (2 * m)).filter (fun u => decide (u.val < 2 * t))).length = V1.length := by
        apply nodup_length_eq_of_mem_iff ((List.nodup_finRange (2 * m)).filter _) hV1_nd
        intro u
        rw [List.mem_filter, hV1_mem]
        simp only [List.mem_finRange, true_and, decide_eq_true_eq]
      exact hlen.trans hV1_len
    have hU_eq : UList.length = ((List.finRange (2 * m)).filter (fun u => !decide (u.val < 2 * t))).length := by
      apply nodup_length_eq_of_mem_iff hUList_nd ((List.nodup_finRange (2 * m)).filter _)
      intro u
      simp only [UList, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt]
    have hfr : (List.finRange (2 * m)).length = 2 * m := List.length_finRange
    omega
  let M1Free (a : Fin (2 * m)) := V1.filter (fun b => decide (b ≠ a ∧ b ≠ m1Partner a))
  let B_list (a : Fin (2 * m)) := M1Free a |>.filter (fun b => decide (P'.rank a b ≤ m - 1))
  have hB_bound : ∀ a ∈ V1, (m - 2) + dN a ≤ (B_list a).length + (2 * m - 2 * t) := by
    intro a ha
    have ha_lt := (hV1_mem a).mp ha
    have hm1_a : m1Partner a ∈ V1 ∧ m1Partner a ≠ a ∧
        P'.rank a (m1Partner a) ≤ m - 1 ∧ P'.rank (m1Partner a) a ≤ m - 1 := by
      have hm1_lt := m1Partner_lt ha_lt
      have hm1_ne := m1Partner_ne_self a
      let idx : Nat := a.val / 2
      have hidx : idx < t := by omega
      have hm1_e := hM1 idx hidx
      by_cases hev : a.val % 2 = 0
      · have hae : (⟨2 * idx, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by simp [idx]; omega)
        have hme : (⟨2 * idx + 1, by omega⟩ : Fin (2 * m)) = m1Partner a :=
          Fin.ext (by simp [m1Partner, hev, idx]; omega)
        rw [hae, hme] at hm1_e
        exact ⟨(hV1_mem _).mpr hm1_lt, hm1_ne, hm1_e⟩
      · have hae : (⟨2 * idx + 1, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by simp [idx]; omega)
        have hme : (⟨2 * idx, by omega⟩ : Fin (2 * m)) = m1Partner a :=
          Fin.ext (by simp [m1Partner, hev, idx]; omega)
        rw [hae, hme] at hm1_e
        exact ⟨(hV1_mem _).mpr hm1_lt, hm1_ne, hm1_e.2, hm1_e.1⟩
    let topA := (List.finRange (2 * m)).filter (fun y => decide (y ≠ a ∧ P'.rank a y ≤ m - 1))
    have htopA_len : topA.length = m - 1 := rank_filter_le_len P' a (m - 1) (by omega)
    have htopA_nd : topA.Nodup := (List.nodup_finRange (2 * m)).filter _
    let pV1 : Fin (2 * m) → Bool := fun y => decide (y.val < 2 * t)
    have hpart := filter_length_partition topA pV1
    have htop_V1 : (topA.filter pV1).length = 1 + (B_list a).length := by
      have hp2 := filter_length_partition (topA.filter pV1) (fun b => decide (b = m1Partner a))
      have h1 : ((topA.filter pV1).filter (fun b => decide (b = m1Partner a))).length = 1 := by
        have heq : ((topA.filter pV1).filter (fun b => decide (b = m1Partner a))).length =
            ([m1Partner a] : List (Fin (2 * m))).length := by
          apply nodup_length_eq_of_mem_iff ((htopA_nd.filter pV1).filter _) (by simp : ([m1Partner a] : List (Fin (2 * m))).Nodup)
          intro y
          simp only [topA, pV1, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
            List.mem_singleton]
          constructor
          · rintro ⟨_, hy⟩; exact hy
          · intro rfl; exact ⟨⟨⟨hm1_a.2.1, hm1_a.2.2.1⟩, (hV1_mem _).mp hm1_a.1⟩, rfl⟩
        simpa using heq
      have h2 : ((topA.filter pV1).filter (fun b => !decide (b = m1Partner a))).length = (B_list a).length := by
        apply nodup_length_eq_of_mem_iff ((htopA_nd.filter pV1).filter _)
          ((hV1_nd.filter _).filter _)
        intro y
        simp only [topA, pV1, B_list, M1Free, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, hV1_mem]
        constructor
        · rintro ⟨⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩; exact ⟨⟨hy3, hy1, hy4⟩, hy2⟩
        · rintro ⟨⟨hy1, hy2, hy3⟩, hy4⟩; exact ⟨⟨⟨hy2, hy4⟩, hy1⟩, hy3⟩
      omega
    have htop_U : (topA.filter (fun y => !pV1 y)).length ≤ (2 * m - 2 * t) - dN a := by
      let qN : Fin (2 * m) → Bool := fun u => decide (u ∈ U0 ∧ P'.rank u a ≤ m - 1)
      have hpartU := filter_length_partition UList qN
      have hU_qN : (UList.filter qN).length = dN a := by
        apply nodup_length_eq_of_mem_iff (hUList_nd.filter qN) (hU0_nd.filter _)
        intro u
        simp only [UList, qN, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, hU0_mem]
        constructor
        · rintro ⟨_, hu0, hur⟩; exact ⟨hu0, hur⟩
        · rintro ⟨hu0, hur⟩; exact ⟨hu0.1, hu0, hur⟩
      have hsubU : (topA.filter (fun y => !pV1 y)).length ≤ (UList.filter (fun u => !qN u)).length := by
        apply list_nodup_length_le (htopA_nd.filter _)
        intro u hu
        simp only [topA, pV1, UList, qN, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hu ⊢
        refine ⟨hu.2, fun ⟨_, hua⟩ => hpiv u a hu.2 ha_lt ⟨hua, hu.1.2⟩⟩
      omega
    have hdN_bd := hdN_le a ha
    omega
  have hsum_B_lb : (2 * m - 1) * (m - 2) ≤
      (V1.map (fun a => (B_list a).length)).sum + 2 * t * (2 * m - 2 * t) := by
    have hle_sum := sum_map_le_of_le V1 (fun a => (m - 2) + dN a)
      (fun a => (B_list a).length + (2 * m - 2 * t)) hB_bound
    rw [sum_map_add, sum_map_add, sum_map_const, sum_map_const, hV1_len, hsum_dN] at hle_sum
    have hmul : 2 * t * (m - 2) + (2 * m - 1 - 2 * t) * (m - 2) = (2 * m - 1) * (m - 2) := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega
  -- 4. Double-count `nonH` vs `B_list`.
  have hm1_m1 : ∀ a ∈ V1, P'.rank a (m1Partner a) ≤ m - 1 ∧ P'.rank (m1Partner a) a ≤ m - 1 := by
    intro a ha
    have ha_lt := (hV1_mem a).mp ha
    let idx : Nat := a.val / 2
    have hidx : idx < t := by omega
    have hm1_e := hM1 idx hidx
    by_cases hev : a.val % 2 = 0
    · have hae : (⟨2 * idx, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by simp [idx]; omega)
      have hme : (⟨2 * idx + 1, by omega⟩ : Fin (2 * m)) = m1Partner a :=
        Fin.ext (by simp [m1Partner, hev, idx]; omega)
      rwa [hae, hme] at hm1_e
    · have hae : (⟨2 * idx + 1, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by simp [idx]; omega)
      have hme : (⟨2 * idx, by omega⟩ : Fin (2 * m)) = m1Partner a :=
        Fin.ext (by simp [m1Partner, hev, idx]; omega)
      rw [hae, hme] at hm1_e
      exact ⟨hm1_e.2, hm1_e.1⟩
  have hM1Free_len : ∀ a ∈ V1, (M1Free a).length = 2 * t - 2 := by
    intro a ha
    have ha_lt := (hV1_mem a).mp ha
    have hm1_lt := m1Partner_lt ha_lt
    have hm1_ne := m1Partner_ne_self a
    have hp := filter_length_partition V1 (fun b => decide (b ≠ a ∧ b ≠ m1Partner a))
    have h2 : (V1.filter (fun b => !decide (b ≠ a ∧ b ≠ m1Partner a))).length = 2 := by
      have heq : (V1.filter (fun b => !decide (b ≠ a ∧ b ≠ m1Partner a))).length =
          ([a, m1Partner a] : List (Fin (2 * m))).length := by
        apply nodup_length_eq_of_mem_iff (hV1_nd.filter _) (by simp [hm1_ne.symm])
        intro b
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_cons,
          List.not_mem_nil, or_false, hV1_mem]
        constructor
        · rintro ⟨_, hb⟩
          by_cases hba : b = a
          · exact Or.inl hba
          · exact Or.inr (Classical.byContradiction fun hne => hb ⟨hba, hne⟩)
        · rintro (hba | hbm)
          · rw [hba]; exact ⟨ha_lt, fun h => h.1 rfl⟩
          · rw [hbm]; exact ⟨hm1_lt, fun h => h.2 rfl⟩
      simpa using heq
    dsimp only [M1Free]
    omega
  have hnonH_eq : ∀ a ∈ V1, (nonH a).length =
      ((M1Free a).filter (fun b => decide (¬ (P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1)))).length := by
    intro a ha
    apply nodup_length_eq_of_mem_iff (hV1_nd.filter _) ((hV1_nd.filter _).filter _)
    intro b
    simp only [nonH, M1Free, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hb, hba, hnh⟩
      have hbm : b ≠ m1Partner a := fun h => by subst h; exact hnh (hm1_m1 a ha)
      exact ⟨⟨hb, hba, hbm⟩, hnh⟩
    · rintro ⟨⟨hb, hba, _⟩, hnh⟩
      exact ⟨hb, hba, hnh⟩
  let H_nonM1 (a : Fin (2 * m)) :=
    (M1Free a).filter (fun b => decide (P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))
  let nonH' (a : Fin (2 * m)) :=
    (M1Free a).filter (fun b => decide (¬ (P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1)))
  let asym_out (a : Fin (2 * m)) :=
    (M1Free a).filter (fun b => decide (P'.rank a b ≤ m - 1 ∧ ¬ (P'.rank b a ≤ m - 1)))
  let asym_in (a : Fin (2 * m)) :=
    (M1Free a).filter (fun b => decide (¬ (P'.rank a b ≤ m - 1) ∧ P'.rank b a ≤ m - 1))
  have hpart_free : ∀ a ∈ V1, (H_nonM1 a).length + (nonH' a).length = 2 * t - 2 := by
    intro a ha
    have hp := filter_length_partition (M1Free a)
      (fun b => decide (P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))
    have heq1 : (nonH' a).length =
        ((M1Free a).filter (fun b => !decide (P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length := by
      apply nodup_length_eq_of_mem_iff ((hV1_nd.filter _).filter _) ((hV1_nd.filter _).filter _)
      intro b; simp [nonH']
    have hM := hM1Free_len a ha
    dsimp only [H_nonM1]
    omega
  have hpart_B : ∀ a ∈ V1, (B_list a).length = (H_nonM1 a).length + (asym_out a).length := by
    intro a _
    have hp := filter_length_partition (B_list a) (fun b => decide (P'.rank b a ≤ m - 1))
    have heq1 : ((B_list a).filter (fun b => decide (P'.rank b a ≤ m - 1))).length = (H_nonM1 a).length := by
      apply nodup_length_eq_of_mem_iff (((hV1_nd.filter _).filter _).filter _) ((hV1_nd.filter _).filter _)
      intro b; simp only [B_list, H_nonM1, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hb, h1⟩, h2⟩; exact ⟨hb, h1, h2⟩
      · rintro ⟨hb, h1, h2⟩; exact ⟨⟨hb, h1⟩, h2⟩
    have heq2 : ((B_list a).filter (fun b => !decide (P'.rank b a ≤ m - 1))).length = (asym_out a).length := by
      apply nodup_length_eq_of_mem_iff (((hV1_nd.filter _).filter _).filter _) ((hV1_nd.filter _).filter _)
      intro b; simp only [B_list, asym_out, List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not]
      constructor
      · rintro ⟨⟨hb, h1⟩, h2⟩; exact ⟨hb, h1, h2⟩
      · rintro ⟨hb, h1, h2⟩; exact ⟨⟨hb, h1⟩, h2⟩
    omega
  have hasym_disj : ∀ a ∈ V1, (asym_out a).length + (asym_in a).length ≤ (nonH' a).length := by
    intro a _
    have hp := filter_length_partition (nonH' a) (fun b => decide (P'.rank a b ≤ m - 1))
    have heq1 : ((nonH' a).filter (fun b => decide (P'.rank a b ≤ m - 1))).length = (asym_out a).length := by
      apply nodup_length_eq_of_mem_iff (((hV1_nd.filter _).filter _).filter _) ((hV1_nd.filter _).filter _)
      intro b; simp only [nonH', asym_out, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hb, hnh⟩, h1⟩; exact ⟨hb, h1, fun h2 => hnh ⟨h1, h2⟩⟩
      · rintro ⟨hb, h1, h2⟩; exact ⟨⟨hb, fun ⟨_, h⟩ => h2 h⟩, h1⟩
    have hsub2 : (asym_in a).length ≤ ((nonH' a).filter (fun b => !decide (P'.rank a b ≤ m - 1))).length := by
      apply list_nodup_length_le ((hV1_nd.filter _).filter _)
      intro b hb
      simp only [asym_in, nonH', M1Free, List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at hb ⊢
      exact ⟨⟨⟨hb.1.1, hb.1.2⟩, fun ⟨h1, _⟩ => hb.2.1 h1⟩, hb.2.1⟩
    omega
  have hasym_swap : (V1.map (fun a => (asym_out a).length)).sum =
      (V1.map (fun a => (asym_in a).length)).sum := by
    let p_out : Fin (2 * m) → Fin (2 * m) → Bool := fun a b =>
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ ¬ (P'.rank b a ≤ m - 1))
    have hL : (V1.map (fun a => (asym_out a).length)).sum =
        (V1.map (fun a => (V1.filter (fun b => p_out a b)).length)).sum := by
      congr 1; apply List.map_congr_left; intro a _
      apply nodup_length_eq_of_mem_iff ((hV1_nd.filter _).filter _) (hV1_nd.filter _)
      intro b
      simp only [asym_out, M1Free, p_out, List.mem_filter, decide_eq_true_eq, and_assoc]
    have hR : (V1.map (fun b => (asym_in b).length)).sum =
        (V1.map (fun b => (V1.filter (fun a => p_out a b)).length)).sum := by
      congr 1; apply List.map_congr_left; intro b _
      apply nodup_length_eq_of_mem_iff ((hV1_nd.filter _).filter _) (hV1_nd.filter _)
      intro a
      simp only [asym_in, M1Free, p_out, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨ha, hab, ham⟩, h1, h2⟩
        have hbm : b ≠ m1Partner a := fun h => ham (by rw [h, m1Partner_involution])
        exact ⟨ha, hab.symm, hbm, h2, h1⟩
      · rintro ⟨ha, hba, hbm, h2, h1⟩
        have ham : a ≠ m1Partner b := fun h => hbm (by rw [h, m1Partner_involution])
        exact ⟨⟨ha, hba.symm, ham⟩, h1, h2⟩
    rw [hL, hR, sum_map_countP_swap]
  have hnonH'_eq : (V1.map (fun a => (nonH a).length)).sum =
      (V1.map (fun a => (nonH' a).length)).sum := by
    congr 1; apply List.map_congr_left; intro a ha; exact hnonH_eq a ha
  have hsum_asym_le : 2 * (V1.map (fun a => (asym_out a).length)).sum ≤
      (V1.map (fun a => (nonH' a).length)).sum := by
    have hle := sum_map_le_of_le V1 (fun a => (asym_out a).length + (asym_in a).length)
      (fun a => (nonH' a).length) hasym_disj
    rw [sum_map_add, ← hasym_swap] at hle
    omega
  have hsum_B_eq : (V1.map (fun a => (B_list a).length)).sum =
      (V1.map (fun a => (H_nonM1 a).length)).sum + (V1.map (fun a => (asym_out a).length)).sum := by
    have hle : (V1.map (fun a => (B_list a).length)).sum =
        (V1.map (fun a => (H_nonM1 a).length + (asym_out a).length)).sum := by
      congr 1; apply List.map_congr_left; intro a ha; exact hpart_B a ha
    rw [hle, sum_map_add]
  have hsum_free : (V1.map (fun a => (H_nonM1 a).length)).sum +
      (V1.map (fun a => (nonH' a).length)).sum = 2 * t * (2 * t - 2) := by
    rw [← sum_map_add]
    have hle : (V1.map (fun a => (H_nonM1 a).length + (nonH' a).length)).sum =
        (V1.map (fun _ => 2 * t - 2)).sum := by
      congr 1; apply List.map_congr_left; intro a ha; exact hpart_free a ha
    rw [hle, sum_map_const, hV1_len]
  have ht_ge1 : 1 ≤ t := by
    have hu0_mem_z : (⟨2 * t, by omega⟩ : Fin (2 * m)) ∈ U0 := by
      rw [hU0_mem]; simp; omega
    have hdeg := hu_degV1 ⟨2 * t, by omega⟩ hu0_mem_z
    have hle_v1 : (V1.filter (fun a => decide (P'.rank ⟨2 * t, by omega⟩ a ≤ m - 1))).length ≤ V1.length :=
      List.length_filter_le _ _
    rw [hV1_len, hdeg] at hle_v1
    omega
  have h_final_nonH : (V1.map (fun a => (nonH a).length)).sum + 2 * (2 * m - 1) * (m - 2) ≤
      8 * t * (m - 1) := by
    have h1 : 4 * t * (2 * t - 2) + 4 * t * (2 * m - 2 * t) = 8 * t * (m - 1) := by
      have hmul : 4 * t * (2 * t - 2) + 4 * t * (2 * m - 2 * t) =
          4 * t * ((2 * t - 2) + (2 * m - 2 * t)) := (Nat.mul_add (4 * t) _ _).symm
      rw [hmul, show (2 * t - 2) + (2 * m - 2 * t) = 2 * (m - 1) by omega]
      calc 4 * t * (2 * (m - 1)) = 4 * (t * (2 * (m - 1))) := Nat.mul_assoc 4 t (2 * (m - 1))
        _ = 4 * (2 * (t * (m - 1))) := by rw [Nat.mul_left_comm t 2 (m - 1)]
        _ = (4 * 2) * (t * (m - 1)) := (Nat.mul_assoc 4 2 (t * (m - 1))).symm
        _ = 8 * t * (m - 1) := (Nat.mul_assoc 8 t (m - 1)).symm
    have h2B_lb : 2 * (2 * m - 1) * (m - 2) ≤
        2 * (V1.map (fun a => (B_list a).length)).sum + 4 * t * (2 * m - 2 * t) := by
      have hm2 := Nat.mul_le_mul_left 2 hsum_B_lb
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc] at hm2
      simpa only [show 2 * (2 * t) = 4 * t by omega] using hm2
    have h2B_ub : 2 * (V1.map (fun a => (B_list a).length)).sum + (V1.map (fun a => (nonH a).length)).sum ≤
        4 * t * (2 * t - 2) := by
      have hsf := congrArg (2 * ·) hsum_free
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, show 2 * 2 = 4 by rfl] at hsf
      omega
    omega
  exact ⟨h_final_nonH, hsum_def, hdN_le⟩

/-- **Step 1 of Theorem 3 (`zeroAsym_altPath_in_Cprime`)**:
    Inside the core `C'` (vertices `a ∈ V₁` where both `a` and `m1Partner a` have `≤ t - 4`
    non-`H_{m-1}` neighbors in `V₁`), any two distinct `v₁, w_r ∈ C'` are joined by a
    `0-Asym` alternating `M₁`-path of length `r ≤ 3`. -/
private theorem zeroAsym_altPath_in_Cprime {m t : Nat} (hm : 3 ≤ m) (ht : 4 ≤ t) (ht_ub : 2 * t ≤ 2 * m)
    (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (v1 wr : Fin (2 * m)) (hv1_lt : v1.val < 2 * t) (hwr_lt : wr.val < 2 * t) (hne : v1 ≠ wr)
    (hw1_deg : ((v1List t ht_ub).filter (fun b =>
      decide (b ≠ m1Partner v1 ∧ ¬ (P'.rank (m1Partner v1) b ≤ m - 1 ∧ P'.rank b (m1Partner v1) ≤ m - 1)))).length ≤ t - 4)
    (hv2_deg : ((v1List t ht_ub).filter (fun b =>
      decide (b ≠ m1Partner wr ∧ ¬ (P'.rank (m1Partner wr) b ≤ m - 1 ∧ P'.rank b (m1Partner wr) ≤ m - 1)))).length ≤ t - 4) :
    ∃ (p0 : Fin (2 * m) × Fin (2 * m)) (ps : List (Fin (2 * m) × Fin (2 * m))),
      p0.1 = v1 ∧ lastW p0 ps = wr ∧
      (∀ p ∈ p0 :: ps, p.1.val < 2 * t ∧ p.2 = m1Partner p.1) ∧
      (pairsVerts (p0 :: ps)).Nodup ∧
      (∀ ab ∈ internalBridges p0 ps, P'.rank ab.1 ab.2 ≤ m - 1 ∧ P'.rank ab.2 ab.1 ≤ m - 1) := by
  let w1 := m1Partner v1
  let v2 := m1Partner wr
  have hw1_lt : w1.val < 2 * t := m1Partner_lt hv1_lt
  have hv2_lt : v2.val < 2 * t := m1Partner_lt hwr_lt
  have hv1_w1 : v1 ≠ w1 := (m1Partner_ne_self v1).symm
  have hv2_wr : v2 ≠ wr := m1Partner_ne_self wr
  by_cases hwr_w1 : wr = w1
  · refine ⟨(v1, wr), [], rfl, rfl, ?_, ?_, ?_⟩
    · intro p hp; rw [List.mem_singleton.mp hp]; exact ⟨hv1_lt, hwr_w1⟩
    · simp [pairsVerts, hne]
    · intro ab hab; simp [internalBridges] at hab
  · have hv1_v2 : v1 ≠ v2 := fun h => hwr_w1 (by
      have := congrArg m1Partner h
      dsimp only [v2] at this
      rw [m1Partner_involution wr] at this
      exact this.symm)
    have hw1_v2 : w1 ≠ v2 := fun h => hne (by
      have := congrArg m1Partner h
      dsimp only [w1, v2] at this
      rwa [m1Partner_involution v1, m1Partner_involution wr] at this)
    have hw1_wr : w1 ≠ wr := fun h => hwr_w1 h.symm
    by_cases hbr : P'.rank w1 v2 ≤ m - 1 ∧ P'.rank v2 w1 ≤ m - 1
    · refine ⟨(v1, w1), [(v2, wr)], rfl, rfl, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hv1_lt, rfl⟩
        · rw [List.mem_singleton.mp hp']; exact ⟨hv2_lt, (m1Partner_involution wr).symm⟩
      · simp [pairsVerts, hv1_w1, hv1_v2, hne, hw1_v2, hw1_wr, hv2_wr]
      · intro ab hab
        simp only [internalBridges, List.mem_singleton] at hab
        subst hab; exact hbr
    · -- `r = 3`: pigeonhole on `V1`!
      let V1 := v1List t ht_ub
      have hV1_mem : ∀ x, x ∈ V1 ↔ x.val < 2 * t := mem_v1List ht_ub
      have hV1_nd : V1.Nodup := nodup_v1List ht_ub
      have hV1_len : V1.length = 2 * t := length_v1List ht_ub
      let pA : Fin (2 * m) → Bool := fun x =>
        decide (x ≠ w1 ∧ P'.rank w1 x ≤ m - 1 ∧ P'.rank x w1 ≤ m - 1)
      let pB : Fin (2 * m) → Bool := fun x =>
        decide (m1Partner x ≠ v2 ∧ P'.rank v2 (m1Partner x) ≤ m - 1 ∧ P'.rank (m1Partner x) v2 ≤ m - 1)
      have hA_len : (V1.filter pA).length ≥ t + 3 := by
        have hp := filter_length_partition V1 pA
        have hnot : (V1.filter (fun x => !pA x)).length ≤ t - 3 := by
          have hp2 := filter_length_partition (V1.filter (fun x => !pA x)) (fun x => decide (x = w1))
          have h1 : ((V1.filter (fun x => !pA x)).filter (fun x => decide (x = w1))).length = 1 := by
            have heq : ((V1.filter (fun x => !pA x)).filter (fun x => decide (x = w1))).length =
                ([w1] : List (Fin (2 * m))).length := by
              apply nodup_length_eq_of_mem_iff ((hV1_nd.filter _).filter _) (by simp : ([w1] : List (Fin (2 * m))).Nodup)
              intro x
              simp only [List.mem_filter, pA, decide_eq_true_eq, Bool.not_eq_true',
                decide_eq_false_iff_not, List.mem_singleton, hV1_mem]
              constructor
              · rintro ⟨_, hx⟩; exact hx
              · intro rfl; exact ⟨⟨hw1_lt, fun h => h.1 rfl⟩, rfl⟩
            simpa using heq
          have h2 : ((V1.filter (fun x => !pA x)).filter (fun x => !decide (x = w1))).length ≤ t - 4 := by
            refine Nat.le_trans ?_ hw1_deg
            apply list_nodup_length_le ((hV1_nd.filter _).filter _)
            intro x hx
            simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, pA, decide_eq_true_eq] at hx ⊢
            exact ⟨hx.1.1, hx.2, fun h => hx.1.2 ⟨hx.2, h⟩⟩
          omega
        omega
      have hB_len : (V1.filter pB).length ≥ t + 3 := by
        have hsub : (V1.filter (fun b => decide (b ≠ v2 ∧ P'.rank v2 b ≤ m - 1 ∧ P'.rank b v2 ≤ m - 1))).length ≤
            (V1.filter pB).length := by
          let g : Fin (2 * m) → Fin (2 * m) := m1Partner
          have hgnd : ((V1.filter (fun b => decide (b ≠ v2 ∧ P'.rank v2 b ≤ m - 1 ∧ P'.rank b v2 ≤ m - 1))).map g).Nodup := by
            refine nodup_map_on (hV1_nd.filter _) ?_
            intro a _ b _ hab
            dsimp only [g] at hab
            rw [← m1Partner_involution a, ← m1Partner_involution b, hab]
          rw [← List.length_map (f := g)]
          apply list_nodup_length_le hgnd
          intro x hx
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
          simp only [List.mem_filter, decide_eq_true_eq, pB, g] at hb ⊢
          rw [m1Partner_involution]
          exact ⟨(hV1_mem _).mpr (m1Partner_lt ((hV1_mem b).mp hb.1)), hb.2⟩
        have hv2_A : (V1.filter (fun b => decide (b ≠ v2 ∧ P'.rank v2 b ≤ m - 1 ∧ P'.rank b v2 ≤ m - 1))).length ≥ t + 3 := by
          have hp := filter_length_partition V1 (fun b => decide (b ≠ v2 ∧ P'.rank v2 b ≤ m - 1 ∧ P'.rank b v2 ≤ m - 1))
          have hnot : (V1.filter (fun b => !decide (b ≠ v2 ∧ P'.rank v2 b ≤ m - 1 ∧ P'.rank b v2 ≤ m - 1))).length ≤ t - 3 := by
            have hp2 := filter_length_partition
              (V1.filter (fun b => !decide (b ≠ v2 ∧ P'.rank v2 b ≤ m - 1 ∧ P'.rank b v2 ≤ m - 1)))
              (fun b => decide (b = v2))
            have h1 : ((V1.filter (fun b => !decide (b ≠ v2 ∧ P'.rank v2 b ≤ m - 1 ∧ P'.rank b v2 ≤ m - 1))).filter
                (fun b => decide (b = v2))).length = 1 := by
              have heq : ((V1.filter (fun b => !decide (b ≠ v2 ∧ P'.rank v2 b ≤ m - 1 ∧ P'.rank b v2 ≤ m - 1))).filter
                  (fun b => decide (b = v2))).length = ([v2] : List (Fin (2 * m))).length := by
                apply nodup_length_eq_of_mem_iff ((hV1_nd.filter _).filter _) (by simp : ([v2] : List (Fin (2 * m))).Nodup)
                intro x
                simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
                  decide_eq_false_iff_not, List.mem_singleton, hV1_mem]
                constructor
                · rintro ⟨_, hx⟩; exact hx
                · intro rfl; exact ⟨⟨hv2_lt, fun h => h.1 rfl⟩, rfl⟩
              simpa using heq
            have h2 : ((V1.filter (fun b => !decide (b ≠ v2 ∧ P'.rank v2 b ≤ m - 1 ∧ P'.rank b v2 ≤ m - 1))).filter
                (fun b => !decide (b = v2))).length ≤ t - 4 := by
              refine Nat.le_trans ?_ hv2_deg
              apply list_nodup_length_le ((hV1_nd.filter _).filter _)
              intro x hx
              simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hx ⊢
              exact ⟨hx.1.1, hx.2, fun h => hx.1.2 ⟨hx.2, h⟩⟩
            omega
          omega
        omega
      let AB := V1.filter (fun x => pA x && pB x)
      have hAB_len : AB.length ≥ 6 := by
        have hpart := filter_length_partition (V1.filter pA) pB
        have hsub1 : (V1.filter pA |>.filter pB).length ≤ AB.length := by
          apply list_nodup_length_le ((hV1_nd.filter pA).filter pB)
          intro x hx; simp only [AB, List.mem_filter, Bool.and_eq_true] at hx ⊢
          exact ⟨hx.1.1, hx.1.2, hx.2⟩
        have hsub2 : (V1.filter pA |>.filter (fun x => !pB x)).length ≤ (V1.filter (fun x => !pB x)).length := by
          apply list_nodup_length_le ((hV1_nd.filter pA).filter _)
          intro x hx; simp only [List.mem_filter] at hx ⊢
          exact ⟨hx.1.1, hx.2⟩
        have hpartB := filter_length_partition V1 pB
        rw [hV1_len] at hpartB
        omega
      let bad4 : List (Fin (2 * m)) := [v1, w1, v2, wr]
      let good := AB.filter (fun x => decide (x ∉ bad4))
      have hgood_pos : 1 ≤ good.length := by
        have hp := filter_length_partition AB (fun x => decide (x ∉ bad4))
        have hbad_le : (AB.filter (fun x => !decide (x ∉ bad4))).length ≤ bad4.length := by
          apply list_nodup_length_le ((hV1_nd.filter _).filter _)
          intro x hx
          simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hx
          exact hx.2
        have hb4 : bad4.length = 4 := by simp [bad4]
        dsimp only [good]
        omega
      have hgood_ne : good ≠ [] := fun h => by rw [h] at hgood_pos; simp at hgood_pos
      obtain ⟨x, hx_mem⟩ := List.exists_mem_of_ne_nil good hgood_ne
      simp only [good, AB, pA, pB, bad4, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hx_mem
      rcases hx_mem with ⟨⟨hxV1, ⟨hxw1, hwx1, hxw_r⟩, ⟨hyv2, hvy2, hyw_r⟩⟩, hxv1, hxw1', hxv2, hxwr⟩
      let y := m1Partner x
      have hx_lt := (hV1_mem x).mp hxV1
      have hy_lt := m1Partner_lt hx_lt
      have hxy : x ≠ y := (m1Partner_ne_self x).symm
      have hyv1 : y ≠ v1 := fun h => hxw1' (by dsimp only [y] at h; rw [← m1Partner_involution x, h])
      have hyw1 : y ≠ w1 := fun h => hxv1 (by dsimp only [y] at h; rw [← m1Partner_involution x, h]; exact m1Partner_involution v1)
      have hywr : y ≠ wr := fun h => hxv2 (by dsimp only [y] at h; rw [← m1Partner_involution x, h])
      refine ⟨(v1, w1), [(x, y), (v2, wr)], rfl, rfl, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hv1_lt, rfl⟩
        · rcases List.mem_cons.mp hp' with rfl | hp''
          · exact ⟨hx_lt, rfl⟩
          · rw [List.mem_singleton.mp hp'']; exact ⟨hv2_lt, (m1Partner_involution wr).symm⟩
      · simp only [pairsVerts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, not_false_eq_true, and_true, List.nodup_nil]
        exact ⟨⟨hv1_w1, fun h => hxv1 h.symm, hyv1.symm, hv1_v2, hne⟩,
          ⟨hxw1.symm, hyw1.symm, hw1_v2, hw1_wr⟩,
          ⟨hxy, hxv2, hxwr⟩,
          ⟨hyv2, hywr⟩,
          hv2_wr⟩
      · intro ab hab
        simp only [internalBridges, List.mem_cons] at hab
        rcases hab with h1 | h2
        · rw [h1]; exact ⟨hwx1, hxw_r⟩
        · have h2' : ab = (y, v2) := by simpa using h2
          rw [h2']; exact ⟨hyw_r, hvy2⟩

/-- **Theorem 3 (`even_ultra_ib_sparse_m1_2case`)**:
    In Ultra-Rigid Case Ib, both tight boundary regimes `odd m ≥ 23` with `2t = m - 1` (`c = -1`)
    and `even m ≥ 42` with `2t = m` (`c = 0`) admit an `(m - 1)`-stable matching via Theorem 2A
    or a `0-Asym` length `r ≤ 3` alternating path + Theorem 2B multi-cycle completion. -/
theorem even_ultra_ib_sparse_m1_2case {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (hregime : (m % 2 = 1 ∧ 23 ≤ m ∧ 2 * t = m - 1) ∨ (m % 2 = 0 ∧ 42 ≤ m ∧ 2 * t = m))
    (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1) :
    admitsKStable P' (m - 1) := by
  apply Classical.byContradiction; intro hno
  have hm5 : 5 ≤ m := by omega
  have ht4 : 4 ≤ t := by omega
  have htV : 2 * t ≤ 2 * m := by omega
  have ht1 : t ≤ m - 1 := by omega
  obtain ⟨f, hf_prop, hf_inj, hf_surj⟩ := even_caseIb_bijection hm ht P' hno hM1 hUH hCaseIb
  by_cases hgt1 : ∃ u0 : Fin (2 * m), 2 * t ≤ u0.val ∧ u0.val < 2 * m - 1 ∧ 2 ≤ P'.rank (f u0) u0
  · obtain ⟨u0, hu01, hu02, hge2⟩ := hgt1
    exact hno (even_multicycle_rank1_forcing hm ht P' hM1 hUH hpiv hCaseIb f hf_prop hf_inj hf_surj u0 hu01 hu02 hge2)
  · have hf_rank1 : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
        2 * t ≤ (f u).val ∧ (f u).val < 2 * m - 1 ∧ f u ≠ u ∧ f (f u) ≠ u ∧
        P'.rank u (f u) = m ∧ P'.rank (f u) u = 1 ∧
        ∀ w : Fin (2 * m), 2 * t ≤ w.val → w.val < 2 * m - 1 → w ≠ u → w ≠ f u →
          m ≤ P'.rank (f u) w := by
      intro u hu1 hu2
      have h := hf_prop u hu1 hu2
      have hle1 : P'.rank (f u) u ≤ 1 := by
        apply Classical.byContradiction; intro h2; exact hgt1 ⟨u, hu1, hu2, by omega⟩
      have hpos := (P'.valid.2.1 (f u) u h.2.2.1.symm).1
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by omega, h.2.2.2.2.2.2⟩
    let V1 := v1List t htV
    let U0 := uBaseList m t ht1
    let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    let nonH (a : Fin (2 * m)) :=
      V1.filter (fun b => decide (b ≠ a ∧ ¬ (P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1)))
    let dN (a : Fin (2 * m)) := (U0.filter (fun u => decide (P'.rank u a ≤ m - 1))).length
    let defA (a : Fin (2 * m)) := (2 * m - 1 - 2 * t) - dN a
    obtain ⟨hnonH_sum, hdef_sum, hdN_le⟩ :=
      ultra_ib_nonH_and_deficit_bounds hm5 ht P' hM1 hUH hpiv hCaseIb f hf_prop hf_surj
    have hV1_mem : ∀ x, x ∈ V1 ↔ x.val < 2 * t := mem_v1List htV
    have hU0_mem : ∀ u, u ∈ U0 ↔ 2 * t ≤ u.val ∧ u.val < 2 * m - 1 := mem_uBaseList m t ht1
    have hV1_len : V1.length = 2 * t := length_v1List htV
    have hV1_nd : V1.Nodup := nodup_v1List htV
    have hU0_nd : U0.Nodup := nodup_uBaseList m t ht1
    let C := V1.filter (fun a => decide ((nonH a).length ≤ t - 4))
    let C' := C.filter (fun a => decide (m1Partner a ∈ C))
    have hC_nd : C.Nodup := hV1_nd.filter _
    have hC'_nd : C'.Nodup := hC_nd.filter _
    have hC'_sub : ∀ a ∈ C', a ∈ V1 := fun a ha => (List.mem_filter.mp (List.mem_filter.mp ha).1).1
    have hC_sub_out : (V1.filter (fun a => !decide ((nonH a).length ≤ t - 4))).length * (t - 3) ≤
        (V1.map (fun a => (nonH a).length)).sum := by
      have hp := sum_filter_partition V1 (fun a => decide ((nonH a).length ≤ t - 4))
        (fun a => (nonH a).length)
      have hge := sum_map_le_of_le (V1.filter (fun a => !decide ((nonH a).length ≤ t - 4)))
        (fun _ => t - 3) (fun a => (nonH a).length) (fun a ha => by
          have := (List.mem_filter.mp ha).2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le] at this
          omega)
      rw [sum_map_const] at hge
      omega
    have hC'_len_lb : C'.length + 2 * (V1.filter (fun a => !decide ((nonH a).length ≤ t - 4))).length ≥ 2 * t := by
      have hp := filter_length_partition V1 (fun a => decide (a ∈ C'))
      have heq1 : (V1.filter (fun a => decide (a ∈ C'))).length = C'.length :=
        nodup_length_eq_of_mem_iff (hV1_nd.filter _) hC'_nd (fun a => by
          simp only [List.mem_filter, decide_eq_true_eq]
          exact ⟨fun h => h.2, fun ha => ⟨hC'_sub a ha, ha⟩⟩)
      have hout1 : (V1.filter (fun a => !decide (a ∈ C'))).length ≤
          (V1.filter (fun a => !decide ((nonH a).length ≤ t - 4))).length +
          (V1.filter (fun a => !decide ((nonH a).length ≤ t - 4))).length := by
        have hpart := filter_length_partition (V1.filter (fun a => !decide (a ∈ C')))
          (fun a => !decide ((nonH a).length ≤ t - 4))
        have hsubA : ((V1.filter (fun a => !decide (a ∈ C'))).filter (fun a => !decide ((nonH a).length ≤ t - 4))).length ≤
            (V1.filter (fun a => !decide ((nonH a).length ≤ t - 4))).length := by
          apply list_nodup_length_le ((hV1_nd.filter _).filter _)
          intro a ha; simp only [List.mem_filter] at ha ⊢; exact ⟨ha.1.1, ha.2⟩
        have hsubB : ((V1.filter (fun a => !decide (a ∈ C'))).filter (fun a => !(!decide ((nonH a).length ≤ t - 4)))).length ≤
            (V1.filter (fun a => !decide ((nonH a).length ≤ t - 4))).length := by
          let g : Fin (2 * m) → Fin (2 * m) := m1Partner
          have hgnd : (((V1.filter (fun a => !decide (a ∈ C'))).filter
              (fun a => !(!decide ((nonH a).length ≤ t - 4)))).map g).Nodup := by
            refine nodup_map_on ((hV1_nd.filter _).filter _) ?_
            intro a _ b _ hab
            dsimp only [g] at hab
            rw [← m1Partner_involution a, ← m1Partner_involution b]; exact congrArg m1Partner hab
          rw [← List.length_map (f := g)]
          apply list_nodup_length_le hgnd
          intro x hx
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at ha ⊢
          have hdec : (nonH a).length ≤ t - 4 := by
            cases h : decide ((nonH a).length ≤ t - 4) <;> simp_all
          have haC : a ∈ C := List.mem_filter.mpr ⟨ha.1.1, decide_eq_true_eq.mpr hdec⟩
          have hm1_lt := m1Partner_lt ((hV1_mem a).mp ha.1.1)
          refine ⟨(hV1_mem _).mpr hm1_lt, fun hle => ha.1.2 ?_⟩
          exact List.mem_filter.mpr ⟨haC, decide_eq_true_eq.mpr (List.mem_filter.mpr ⟨(hV1_mem _).mpr hm1_lt, decide_eq_true_eq.mpr hle⟩)⟩
        omega
      omega
    -- Helper: given `v1 ∈ C'`, `wr ∈ C'`, `v1 ≠ wr`, `u0 ∈ U0` with `P'.rank u0 v1 ≤ m - 1`,
    -- `P'.rank v1 u0 ≤ 2 * m - 2`, and the 2 active checks (`v1-z`, `v1-wr`), close `admitsKStable P' (m - 1)`!
    have close_with_triple : ∀ (v1 wr u0 : Fin (2 * m)),
        v1 ∈ C' → wr ∈ C' → v1 ≠ wr →
        u0 ∈ U0 → P'.rank u0 v1 ≤ m - 1 → P'.rank v1 u0 ≤ 2 * m - 2 →
        ¬ (P'.rank v1 z + (m - 1) ≤ P'.rank v1 u0 ∧ P'.rank z v1 + (m - 1) ≤ P'.rank z wr) →
        ¬ (P'.rank v1 wr + (m - 1) ≤ P'.rank v1 u0 ∧ P'.rank wr v1 + (m - 1) ≤ P'.rank wr z) →
        admitsKStable P' (m - 1) := by
      intro v1 wr u0 hv1C hwrC hne hu0 hu0_v1 hv1_u0 hno_v1z hno_v1wr
      have hv1_lt := (hV1_mem v1).mp (hC'_sub v1 hv1C)
      have hwr_lt := (hV1_mem wr).mp (hC'_sub wr hwrC)
      have hu0_i := (hU0_mem u0).mp hu0
      have hw1_C : m1Partner v1 ∈ C := by
        simpa [C'] using (List.mem_filter.mp hv1C).2
      have hv2_C : m1Partner wr ∈ C := by
        simpa [C'] using (List.mem_filter.mp hwrC).2
      have hw1_deg : (nonH (m1Partner v1)).length ≤ t - 4 := by
        simpa [C] using (List.mem_filter.mp hw1_C).2
      have hv2_deg : (nonH (m1Partner wr)).length ≤ t - 4 := by
        simpa [C] using (List.mem_filter.mp hv2_C).2
      obtain ⟨p0, ps, hp01, hlast, hpath_m1, hpath_nd, hbridges⟩ :=
        zeroAsym_altPath_in_Cprime hm ht4 htV P' hM1 v1 wr hv1_lt hwr_lt hne hw1_deg hv2_deg
      rw [← hp01] at hv1_u0 hu0_v1 hno_v1z hno_v1wr
      rw [← hlast] at hno_v1z hno_v1wr
      refine admitsKStable_of_zeroAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb f hf_rank1
        hf_inj hf_surj u0 hu0_i.1 hu0_i.2 p0 ps hpath_m1 hpath_nd hbridges hv1_u0 ?_ hno_v1z hno_v1wr
      rintro ⟨h1, _⟩
      have hpos := (P'.valid.2.1 u0 (lastW p0 ps) (fun h => by
        have hwl : (lastW p0 ps).val < 2 * t := by rw [hlast]; exact hwr_lt
        rw [h] at hwl; omega)).1
      omega
    -- Helper: given `v1 ∈ C'` with `1 ≤ dN v1`, produce `u0 ∈ U0`
    -- with `P'.rank u0 v1 ≤ m - 1` and `P'.rank v1 u0 + dN v1 ≤ 2 * m`.
    have pick_u0 : ∀ (v1 : Fin (2 * m)) (hv1_lt : v1.val < 2 * t) (hd_pos : 1 ≤ dN v1),
        ∃ u0 ∈ U0, P'.rank u0 v1 ≤ m - 1 ∧ P'.rank v1 u0 + dN v1 ≤ 2 * m := by
      intro v1 hv1_lt hd_pos
      let Su := U0.filter (fun u => decide (P'.rank u v1 ≤ m - 1))
      have hSu_ne : Su ≠ [] := fun h => by
        have : dN v1 = 0 := by dsimp only [dN]; rw [show U0.filter (fun u => decide (P'.rank u v1 ≤ m - 1)) = [] from h]; rfl
        omega
      have hSu_nd : Su.Nodup := hU0_nd.filter _
      have hSu_neq : ∀ u ∈ Su, u ≠ v1 := fun u hu => by
        have := (hU0_mem u).mp (List.mem_filter.mp hu).1
        intro h; subst h; omega
      obtain ⟨u0, hu0_Su, hrank⟩ := rank_min_le_sub_len P' v1 Su hSu_nd hSu_ne hSu_neq
      have hu0_f := List.mem_filter.mp hu0_Su
      exact ⟨u0, hu0_f.1, decide_eq_true_eq.mp hu0_f.2, by simpa [dN, Su] using hrank⟩
    -- Helper: given non-empty `W : List (Fin (2 * m))` with `W.Nodup`, `∀ w ∈ W, w ≠ v1`, `1 ≤ W.length`,
    -- produce `wr ∈ W` with `W.length ≤ P'.rank v1 wr`.
    have pick_wr : ∀ (v1 : Fin (2 * m)) (W : List (Fin (2 * m))) (hW_nd : W.Nodup)
        (hW_ne : ∀ w ∈ W, w ≠ v1) (hW_len : 1 ≤ W.length),
        ∃ wr ∈ W, W.length ≤ P'.rank v1 wr := by
      intro v1 W hW_nd hW_ne hW_len
      let R := W.map (P'.rank v1)
      have hR_nd : R.Nodup := nodup_map_on hW_nd (fun a _ b _ => P'.valid.2.2 v1 a b)
      have hR_pos : ∀ r ∈ R, 1 ≤ r := by
        intro r hr
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
        exact (P'.valid.2.1 v1 w (hW_ne w hw)).1
      have hR_nne : R ≠ [] := fun h => by
        have := congrArg List.length h
        simp [R] at this
        rw [this] at hW_len
        simp at hW_len
      obtain ⟨r, hr, hr_ge⟩ := nodup_nat_exists_ge_len R hR_nd hR_pos hR_nne
      obtain ⟨wr, hwr, rfl⟩ := List.mem_map.mp hr
      exact ⟨wr, hwr, by simpa [R] using hr_ge⟩
    let Cz := C'.filter (fun w => decide (P'.rank z w ≤ m - 1))
    let Cz_eq := C'.filter (fun w => decide (P'.rank z w = m))
    let T := C'.filter (fun v => decide (m + 1 ≤ P'.rank z v))
    have hCz_nd : Cz.Nodup := hC'_nd.filter _
    have hT_nd : T.Nodup := hC'_nd.filter _
    have hCz_eq_le1 : Cz_eq.length ≤ 1 := by
      apply inj_list_len_le_range Cz_eq (hC'_nd.filter _) (P'.rank z)
        (fun a _ b _ => P'.valid.2.2 z a b) m 1
      intro a ha
      have h := decide_eq_true_eq.mp (List.mem_filter.mp ha).2
      omega
    have hT_len_lb : C'.length ≤ T.length + Cz.length + 1 := by
      have hp1 := filter_length_partition C' (fun v => decide (P'.rank z v ≤ m - 1))
      let Cge := C'.filter (fun v => !decide (P'.rank z v ≤ m - 1))
      have hp2 := filter_length_partition Cge (fun v => decide (P'.rank z v = m))
      have h1 : (Cge.filter (fun v => decide (P'.rank z v = m))).length = Cz_eq.length := by
        apply nodup_length_eq_of_mem_iff ((hC'_nd.filter _).filter _) (hC'_nd.filter _)
        intro v
        simp only [Cge, Cz_eq, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
      have h2 : (Cge.filter (fun v => !decide (P'.rank z v = m))).length = T.length := by
        apply nodup_length_eq_of_mem_iff ((hC'_nd.filter _).filter _) hT_nd
        intro v; simp [Cge, T, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq]
        omega
      dsimp only [Cz, Cge] at hp1 hp2 h1 h2 ⊢
      omega
    have hC'_def_le : (C'.map defA).sum ≤ (V1.map defA).sum := by
      have hp1 := sum_filter_partition V1 (fun a => decide ((nonH a).length ≤ t - 4)) defA
      have hp2 := sum_filter_partition C (fun a => decide (m1Partner a ∈ C)) defA
      dsimp only [C, C'] at hp1 hp2 ⊢
      omega
    have hT_def_le : (T.map defA).sum ≤ (C'.map defA).sum := by
      have hp := sum_filter_partition C' (fun v => decide (m + 1 ≤ P'.rank z v)) defA
      dsimp only [T] at hp ⊢
      omega
    -- Split into Case (odd `m ≥ 23`, `2t = m - 1`) vs Case (even `m ≥ 42`, `2t = m`)
    change (V1.map (fun a => (nonH a).length)).sum + 2 * (2 * m - 1) * (m - 2) ≤ 8 * t * (m - 1) at hnonH_sum
    change (V1.map defA).sum + (2 * m - 1 - 2 * t) * (m - 2) = 2 * t * (2 * m - 1 - 2 * t) at hdef_sum
    rcases hregime with ⟨_, hm23, ht_eq⟩ | ⟨_, hm42, ht_eq⟩
    · -- ODD `m ≥ 23`, `2t = m - 1` (`|U0| = m`, `sum_def = m`, `nonH_sum ≤ 2m`)
      have hnonH_le : (V1.map (fun a => (nonH a).length)).sum ≤ 2 * m := by
        obtain ⟨k, hmk⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        have heq_alg : 8 * t * (m - 1) = 2 * (2 * m - 1) * (m - 2) + 2 * m := by
          have h8 : 8 * t * (m - 1) = (4 * (2 * t)) * (m - 1) := by
            rw [show 8 * t = 4 * (2 * t) by omega]
          rw [h8, ht_eq, hmk]
          have ha1 : 4 * (k + 2 - 1) * (k + 2 - 1) = 4 * (k * k) + 8 * k + 4 := by
            rw [show k + 2 - 1 = k + 1 by omega, Nat.mul_assoc 4 (k + 1) (k + 1),
              show (k + 1) * (k + 1) = k * k + 2 * k + 1 by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega,
              Nat.mul_add, Nat.mul_add]
            omega
          have ha2 : 2 * (2 * (k + 2) - 1) * (k + 2 - 2) + 2 * (k + 2) = 4 * (k * k) + 8 * k + 4 := by
            rw [show k + 2 - 2 = k by omega, show 2 * (k + 2) - 1 = 2 * k + 3 by omega,
              Nat.mul_assoc 2 (2 * k + 3) k,
              show (2 * k + 3) * k = 2 * (k * k) + 3 * k by
                rw [Nat.add_mul, show 2 * k * k = 2 * (k * k) by rw [Nat.mul_assoc]],
              Nat.mul_add, show 2 * (2 * (k * k)) = 4 * (k * k) by rw [← Nat.mul_assoc]]
            omega
          rw [ha1, ha2]
        omega
      have hout_le5 : (V1.filter (fun a => !decide ((nonH a).length ≤ t - 4))).length ≤ 5 := by
        apply Classical.byContradiction; intro h6
        have hmul := Nat.mul_le_mul_right (t - 3) (show 6 ≤ (V1.filter (fun a => !decide ((nonH a).length ≤ t - 4))).length by omega)
        have h6t : 6 * (t - 3) ≤ 2 * m := Nat.le_trans hmul (Nat.le_trans hC_sub_out hnonH_le)
        omega
      have hC'_ge : m - 11 ≤ C'.length := by omega
      have hdef_sum_eq : (V1.map defA).sum = m := by
        have h1 : 2 * m - 1 - 2 * t = m := by omega
        have hm_eq : (2 * m - 1 - 2 * t) * (m - 2) = m * (m - 2) := by rw [h1]
        have htm_eq : 2 * t * (2 * m - 1 - 2 * t) = (m - 1) * m := by rw [h1, ht_eq]
        have hmul : (m - 1) * m = m * (m - 2) + m := by
          calc (m - 1) * m = m * (m - 1) := Nat.mul_comm _ _
            _ = m * ((m - 2) + 1) := by rw [show m - 1 = (m - 2) + 1 by omega]
            _ = m * (m - 2) + m := by rw [Nat.mul_add, Nat.mul_one]
        omega
      by_cases hCz : 4 ≤ Cz.length
      · -- Case 1 (odd): `4 ≤ k_z`, `min_{C'} defA ≤ 1`
        have hsum_lt : (C'.map defA).sum < C'.length * 2 := by omega
        obtain ⟨v1, hv1C, hv1_def⟩ := exists_lt_of_sum_lt C' defA 2 hsum_lt
        have hv1_lt := (hV1_mem v1).mp (hC'_sub v1 hv1C)
        have hd_pos : 1 ≤ dN v1 := by have := hdN_le v1 (hC'_sub v1 hv1C); dsimp only [defA] at hv1_def; omega
        obtain ⟨u0, hu0, hu0_v1, hu0_rank⟩ := pick_u0 v1 hv1_lt hd_pos
        have hv1_u0 : P'.rank v1 u0 ≤ m + 1 := by
          have := hdN_le v1 (hC'_sub v1 hv1C); dsimp only [defA] at hv1_def; omega
        let W := Cz.filter (fun w => decide (w ≠ v1))
        have hW_nd : W.Nodup := hCz_nd.filter _
        have hW_len : 3 ≤ W.length := by
          have hp := filter_length_partition Cz (fun w => decide (w ≠ v1))
          have hle1 : (Cz.filter (fun w => !decide (w ≠ v1))).length ≤ ([v1] : List (Fin (2 * m))).length :=
            list_nodup_length_le (hCz_nd.filter _) (fun w hw => by
              simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not,
                List.mem_singleton] at hw ⊢; exact hw.2)
          simp only [List.length_singleton] at hle1
          dsimp only [W]
          omega
        obtain ⟨wr, hwrW, hwr_rank⟩ := pick_wr v1 W hW_nd
          (fun w hw => decide_eq_true_eq.mp (List.mem_filter.mp hw).2) (by omega)
        have hwr_Cz : wr ∈ Cz := (List.mem_filter.mp hwrW).1
        have hwrC : wr ∈ C' := (List.mem_filter.mp hwr_Cz).1
        have hwr_z : P'.rank z wr ≤ m - 1 := decide_eq_true_eq.mp (List.mem_filter.mp hwr_Cz).2
        have hne : v1 ≠ wr := (decide_eq_true_eq.mp (List.mem_filter.mp hwrW).2).symm
        exact hno (close_with_triple v1 wr u0 hv1C hwrC hne hu0 hu0_v1 (by omega)
          (fun ⟨_, h2⟩ => by have hpos := (P'.valid.2.1 z v1 (fun h => by have := congrArg Fin.val h; simp [z] at this; omega)).1; omega)
          (fun ⟨h1, _⟩ => by omega))
      · -- Case 2 (odd): `k_z ≤ 3`, `|T| ≥ m - 15 ≥ 8`, `min_T defA ≤ 2`
        have hT_ge : m - 15 ≤ T.length := by omega
        have hsum_lt : (T.map defA).sum < T.length * 3 := by omega
        obtain ⟨v1, hv1T, hv1_def⟩ := exists_lt_of_sum_lt T defA 3 hsum_lt
        have hv1C : v1 ∈ C' := (List.mem_filter.mp hv1T).1
        have hv1_z : m + 1 ≤ P'.rank z v1 := decide_eq_true_eq.mp (List.mem_filter.mp hv1T).2
        have hv1_lt := (hV1_mem v1).mp (hC'_sub v1 hv1C)
        have hd_pos : 1 ≤ dN v1 := by have := hdN_le v1 (hC'_sub v1 hv1C); dsimp only [defA] at hv1_def; omega
        obtain ⟨u0, hu0, hu0_v1, hu0_rank⟩ := pick_u0 v1 hv1_lt hd_pos
        have hv1_u0 : P'.rank v1 u0 ≤ m + 2 := by
          have := hdN_le v1 (hC'_sub v1 hv1C); dsimp only [defA] at hv1_def; omega
        let W := C'.filter (fun w => decide (w ≠ v1))
        have hW_nd : W.Nodup := hC'_nd.filter _
        have hW_len : 11 ≤ W.length := by
          have hp := filter_length_partition C' (fun w => decide (w ≠ v1))
          have hle1 : (C'.filter (fun w => !decide (w ≠ v1))).length ≤ ([v1] : List (Fin (2 * m))).length :=
            list_nodup_length_le (hC'_nd.filter _) (fun w hw => by
              simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not,
                List.mem_singleton] at hw ⊢; exact hw.2)
          simp only [List.length_singleton] at hle1
          dsimp only [W]
          omega
        obtain ⟨wr, hwrW, hwr_rank⟩ := pick_wr v1 W hW_nd
          (fun w hw => decide_eq_true_eq.mp (List.mem_filter.mp hw).2) (by omega)
        have hwrC : wr ∈ C' := (List.mem_filter.mp hwrW).1
        have hwr_lt := (hV1_mem wr).mp (hC'_sub wr hwrC)
        have hne : v1 ≠ wr := (decide_eq_true_eq.mp (List.mem_filter.mp hwrW).2).symm
        have hzw_bd : P'.rank z wr ≤ 2 * m - 1 :=
          (P'.valid.2.1 z wr (fun h => by have := congrArg Fin.val h; simp [z] at this; omega)).2
        exact hno (close_with_triple v1 wr u0 hv1C hwrC hne hu0 hu0_v1 (by omega)
          (fun ⟨_, h2⟩ => by omega) (fun ⟨h1, _⟩ => by omega))
    · -- EVEN `m ≥ 42`, `2t = m` (`|U0| = m - 1`, `sum_def = 2m - 2`, `nonH_sum ≤ 6m - 4`)
      have hnonH_le : (V1.map (fun a => (nonH a).length)).sum ≤ 6 * m - 4 := by
        obtain ⟨k, hmk⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        have heq_alg : 8 * t * (m - 1) = 2 * (2 * m - 1) * (m - 2) + (6 * m - 4) := by
          have h8 : 8 * t * (m - 1) = (4 * (2 * t)) * (m - 1) := by
            rw [show 8 * t = 4 * (2 * t) by omega]
          rw [h8, ht_eq, hmk]
          have ha1 : 4 * (k + 2) * (k + 2 - 1) = 4 * (k * k) + 12 * k + 8 := by
            rw [show k + 2 - 1 = k + 1 by omega, Nat.mul_assoc 4 (k + 2) (k + 1),
              show (k + 2) * (k + 1) = k * k + 3 * k + 2 by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega,
              Nat.mul_add, Nat.mul_add]
            omega
          have ha2 : 2 * (2 * (k + 2) - 1) * (k + 2 - 2) + (6 * (k + 2) - 4) = 4 * (k * k) + 12 * k + 8 := by
            rw [show k + 2 - 2 = k by omega, show 2 * (k + 2) - 1 = 2 * k + 3 by omega,
              Nat.mul_assoc 2 (2 * k + 3) k,
              show (2 * k + 3) * k = 2 * (k * k) + 3 * k by
                rw [Nat.add_mul, show 2 * k * k = 2 * (k * k) by rw [Nat.mul_assoc]],
              Nat.mul_add, show 2 * (2 * (k * k)) = 4 * (k * k) by rw [← Nat.mul_assoc]]
            omega
          rw [ha1, ha2]
        omega
      have hout_le13 : (V1.filter (fun a => !decide ((nonH a).length ≤ t - 4))).length ≤ 13 := by
        apply Classical.byContradiction; intro h14
        have hmul := Nat.mul_le_mul_right (t - 3) (show 14 ≤ (V1.filter (fun a => !decide ((nonH a).length ≤ t - 4))).length by omega)
        have h14t : 14 * (t - 3) ≤ 6 * m - 4 := Nat.le_trans hmul (Nat.le_trans hC_sub_out hnonH_le)
        omega
      have hC'_ge : m - 26 ≤ C'.length := by omega
      have hdef_sum_eq : (V1.map defA).sum = 2 * m - 2 := by
        have h1 : 2 * m - 1 - 2 * t = m - 1 := by omega
        have hm_eq : (2 * m - 1 - 2 * t) * (m - 2) = (m - 1) * (m - 2) := by rw [h1]
        have htm_eq : 2 * t * (2 * m - 1 - 2 * t) = m * (m - 1) := by rw [h1, ht_eq]
        have hmul : m * (m - 1) = (m - 1) * (m - 2) + (2 * m - 2) := by
          have hadd : m = (m - 2) + 2 := by omega
          calc m * (m - 1) = (m - 1) * m := Nat.mul_comm _ _
            _ = (m - 1) * ((m - 2) + 2) := congrArg ((m - 1) * ·) hadd
            _ = (m - 1) * (m - 2) + (m - 1) * 2 := Nat.mul_add _ _ _
            _ = (m - 1) * (m - 2) + (2 * m - 2) := by omega
        omega
      by_cases hCz : 9 ≤ Cz.length
      · -- Case 1 (even): `9 ≤ k_z`, `min_{C'} defA ≤ 5`
        have hsum_lt : (C'.map defA).sum < C'.length * 6 := by omega
        obtain ⟨v1, hv1C, hv1_def⟩ := exists_lt_of_sum_lt C' defA 6 hsum_lt
        have hv1_lt := (hV1_mem v1).mp (hC'_sub v1 hv1C)
        have hd_pos : 1 ≤ dN v1 := by have := hdN_le v1 (hC'_sub v1 hv1C); dsimp only [defA] at hv1_def; omega
        obtain ⟨u0, hu0, hu0_v1, hu0_rank⟩ := pick_u0 v1 hv1_lt hd_pos
        have hv1_u0 : P'.rank v1 u0 ≤ m + 6 := by
          have := hdN_le v1 (hC'_sub v1 hv1C); dsimp only [defA] at hv1_def; omega
        let W := Cz.filter (fun w => decide (w ≠ v1))
        have hW_nd : W.Nodup := hCz_nd.filter _
        have hW_len : 8 ≤ W.length := by
          have hp := filter_length_partition Cz (fun w => decide (w ≠ v1))
          have hle1 : (Cz.filter (fun w => !decide (w ≠ v1))).length ≤ ([v1] : List (Fin (2 * m))).length :=
            list_nodup_length_le (hCz_nd.filter _) (fun w hw => by
              simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not,
                List.mem_singleton] at hw ⊢; exact hw.2)
          simp only [List.length_singleton] at hle1
          dsimp only [W]
          omega
        obtain ⟨wr, hwrW, hwr_rank⟩ := pick_wr v1 W hW_nd
          (fun w hw => decide_eq_true_eq.mp (List.mem_filter.mp hw).2) (by omega)
        have hwr_Cz : wr ∈ Cz := (List.mem_filter.mp hwrW).1
        have hwrC : wr ∈ C' := (List.mem_filter.mp hwr_Cz).1
        have hwr_z : P'.rank z wr ≤ m - 1 := decide_eq_true_eq.mp (List.mem_filter.mp hwr_Cz).2
        have hne : v1 ≠ wr := (decide_eq_true_eq.mp (List.mem_filter.mp hwrW).2).symm
        exact hno (close_with_triple v1 wr u0 hv1C hwrC hne hu0 hu0_v1 (by omega)
          (fun ⟨_, h2⟩ => by have hpos := (P'.valid.2.1 z v1 (fun h => by have := congrArg Fin.val h; simp [z] at this; omega)).1; omega)
          (fun ⟨h1, _⟩ => by omega))
      · -- Case 2 (even): `k_z ≤ 8`, `|T| ≥ m - 35 ≥ 7`, `min_T defA ≤ 11`
        have hT_ge : m - 35 ≤ T.length := by omega
        have hsum_lt : (T.map defA).sum < T.length * 12 := by omega
        obtain ⟨v1, hv1T, hv1_def⟩ := exists_lt_of_sum_lt T defA 12 hsum_lt
        have hv1C : v1 ∈ C' := (List.mem_filter.mp hv1T).1
        have hv1_z : m + 1 ≤ P'.rank z v1 := decide_eq_true_eq.mp (List.mem_filter.mp hv1T).2
        have hv1_lt := (hV1_mem v1).mp (hC'_sub v1 hv1C)
        have hd_pos : 1 ≤ dN v1 := by have := hdN_le v1 (hC'_sub v1 hv1C); dsimp only [defA] at hv1_def; omega
        obtain ⟨u0, hu0, hu0_v1, hu0_rank⟩ := pick_u0 v1 hv1_lt hd_pos
        have hv1_u0 : P'.rank v1 u0 ≤ m + 12 := by
          have := hdN_le v1 (hC'_sub v1 hv1C); dsimp only [defA] at hv1_def; omega
        let W := C'.filter (fun w => decide (w ≠ v1))
        have hW_nd : W.Nodup := hC'_nd.filter _
        have hW_len : 15 ≤ W.length := by
          have hp := filter_length_partition C' (fun w => decide (w ≠ v1))
          have hle1 : (C'.filter (fun w => !decide (w ≠ v1))).length ≤ ([v1] : List (Fin (2 * m))).length :=
            list_nodup_length_le (hC'_nd.filter _) (fun w hw => by
              simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not,
                List.mem_singleton] at hw ⊢; exact hw.2)
          simp only [List.length_singleton] at hle1
          dsimp only [W]
          omega
        obtain ⟨wr, hwrW, hwr_rank⟩ := pick_wr v1 W hW_nd
          (fun w hw => decide_eq_true_eq.mp (List.mem_filter.mp hw).2) (by omega)
        have hwrC : wr ∈ C' := (List.mem_filter.mp hwrW).1
        have hwr_lt := (hV1_mem wr).mp (hC'_sub wr hwrC)
        have hne : v1 ≠ wr := (decide_eq_true_eq.mp (List.mem_filter.mp hwrW).2).symm
        have hzw_bd : P'.rank z wr ≤ 2 * m - 1 :=
          (P'.valid.2.1 z wr (fun h => by have := congrArg Fin.val h; simp [z] at this; omega)).2
        exact hno (close_with_triple v1 wr u0 hv1C hwrC hne hu0 hu0_v1 (by omega)
          (fun ⟨_, h2⟩ => by omega) (fun ⟨h1, _⟩ => by omega))

/-- **Corollary 3a (`even_ultra_ib_odd_ge23_2t_eq_m_minus_1`)**:
    In Ultra-Rigid Case Ib with odd `m ≥ 23` and `2t = m - 1` (`|V₁| = m - 1`, `|U₀| = m`),
    `P'` always admits an `(m - 1)`-stable matching. -/
theorem even_ultra_ib_odd_ge23_2t_eq_m_minus_1 {m t : Nat} (hm_odd : m % 2 = 1) (hm23 : 23 ≤ m)
    (ht_eq : 2 * t = m - 1) (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1) :
    admitsKStable P' (m - 1) :=
  even_ultra_ib_sparse_m1_2case (by omega) (by omega) (Or.inl ⟨hm_odd, hm23, ht_eq⟩)
    P' hM1 hUH hpiv hCaseIb

/-- **Corollary 3b (`even_ultra_ib_even_ge42_2t_eq_m`)**:
    In Ultra-Rigid Case Ib with even `m ≥ 42` and `2t = m` (`|V₁| = m`, `|U₀| = m - 1`),
    `P'` always admits an `(m - 1)`-stable matching. -/
theorem even_ultra_ib_even_ge42_2t_eq_m {m t : Nat} (hm_even : m % 2 = 0) (hm42 : 42 ≤ m)
    (ht_eq : 2 * t = m) (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1) :
    admitsKStable P' (m - 1) :=
  even_ultra_ib_sparse_m1_2case (by omega) (by omega) (Or.inr ⟨hm_even, hm42, ht_eq⟩)
    P' hM1 hUH hpiv hCaseIb

end StableRoommates

