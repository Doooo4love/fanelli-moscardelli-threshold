module

public import FanelliMoscardelli.Problem2_Defs
public import FanelliMoscardelli.Problem2_Bounds
public import FanelliMoscardelli.Problem2_Upper_Tutte
public import FanelliMoscardelli.Problem2_Upper
public import FanelliMoscardelli.Problem2_Upper_CaseIb
public import FanelliMoscardelli.Problem2_Upper_UltraIb
public import FanelliMoscardelli.Problem2_Round3
public import FanelliMoscardelli.Problem2_Round3_Asymp

/-!
# Problem 2 Round 4: Rigid `g_out` / `No-z_in` Forcing, Master Edge Identity, and `A_u`-Pivot `r = 2`

Formalizes in Lean 4 core (`Init` only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`):
1. **`admitsKStable_of_oneAsym_altPath_multicycle`**: Multi-cycle `≤ 1-Asym + H_{m-1}` alternating-path
   stability theorem for arbitrary `r ≥ 1` and arbitrary cycle decomposition of `f : U₀ → U₀`
   (when `qOpt = some (q, p)` satisfies `P'.rank q p ≤ 2 * m - 2`).
2. **Breakthrough A (`g_out` / `z_in` / `No-z_in` Forcing & Master Edge Identity):**
   - **`even_gout_forcing` (Theorem A1)**: For all `a ∈ V₁` (`b = m1Partner a`) and `u ∈ U₀` (odd or
     even cycle of `f`), `P'.rank a u ≤ m - 1` forces `P'.rank u b ≤ m - 1`, `P'.rank b u = m`,
     `P'.rank b z = 2 * m - 1`, and `P'.rank u b + (m - 1) ≤ P'.rank u a`.
   - **`even_zin_forcing` (Theorem A2)**: Unconditionally (without `d_N(b) ≥ 1`), `P'.rank a z ≤ m - 1`
     forces `P'.rank b z ≤ m - 1` and `P'.rank z b + (m - 1) ≤ P'.rank z a`.
   - **`even_no_zin` (Theorem A0 — Universal `No-z_in` / `b10` Forced)**: In any Ultra-Rigid Case Ib
     counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`), **`m ≤ P'.rank a z`**
     for **every `a ∈ V₁`** unconditionally across all `(m, t)` and all cycle types of `f`.
   - **`even_Ua_card_le_one`**: For every `a ∈ V₁`, `|U_a| ≤ 1` unconditionally (`U_a ⊆ U₀`).
   - **`even_master_edge_identity` & `even_master_edge_lower_bound`**: Exact identity
     `e_H + ∑_{a ∈ V₁} |U_a| = e_0 + 2 * t * (m - t - 1)` and `e_0 + 2 * t * (m - t - 2) ≤ e_H`.
3. **Breakthrough B (`A_u`-Pivot `r = 2` Lemma):**
   - **`even_Au_pivot_r2`**: For `u ∈ U₀`, `a₁ ∈ A_u` (`b₁ = m1Partner a₁ ∈ B_u`), and `{a₂, b₂} ∈ M₁`
     disjoint from `{a₁, b₁}` with `m ≤ P'.rank u a₂` (`a₂ ∉ N_u`) and `P'.rank b₂ b₁ ≤ m - 1`,
     forces `P'.rank b₁ a₂ ≤ m - 1`, `P'.rank b₁ a₂ + (m - 1) ≤ P'.rank b₁ b₂`,
     `m ≤ P'.rank b₁ b₂`, `P'.rank a₂ b₁ + (m - 1) ≤ P'.rank a₂ z`, and `P'.rank a₂ b₁ ≤ m`.
   - **`even_Bu_independent_in_H`**: `H_{m-1}[B_u] = ∅` (no two vertices in `B_u` form an `H_{m-1}`-edge).
   - **`even_Au_pivot_per_a2_bound` & `even_Bu_choose2_bound`**: Exact per-`a₂` bound and
     `k_u * (k_u - 1) ≤ 2 * (k_u + e_H[A_u, B_u] + e_0[B_u])`.
-/

@[expose] public section

namespace StableRoommates

/-! ### 1. List, Arithmetic & Cycle-Pairing Helpers -/

def iterF4 {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterF4 f n x)

private theorem iterF4_add {α : Type} (f : α → α) :
    ∀ (a b : Nat) (x : α), iterF4 f (a + b) x = iterF4 f a (iterF4 f b x)
  | 0, _, _ => by simp [iterF4]
  | a + 1, b, x => by
    rw [show (a + 1) + b = (a + b) + 1 by omega]
    simp only [iterF4]
    rw [iterF4_add f a b x]

private theorem iterF4_mem_of_closed {α : Type} (f : α → α) (S : List α)
    (hclosed : ∀ y ∈ S, f y ∈ S) {x : α} (hx : x ∈ S) :
    ∀ n : Nat, iterF4 f n x ∈ S
  | 0 => hx
  | n + 1 => hclosed _ (iterF4_mem_of_closed f S hclosed hx n)

private theorem iterF4_inj_cancel {α : Type} (f : α → α) (S : List α)
    (hclosed : ∀ y ∈ S, f y ∈ S)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    ∀ n : Nat, iterF4 f n x = iterF4 f n y → x = y
  | 0, h => h
  | n + 1, h => by
    have hxn := iterF4_mem_of_closed f S hclosed hx n
    have hyn := iterF4_mem_of_closed f S hclosed hy n
    exact iterF4_inj_cancel f S hclosed hinj hx hy n (hinj _ hxn _ hyn h)

private theorem exists_period_of_closed4 {α : Type} [DecidableEq α] (f : α → α) (S : List α)
    (hclosed : ∀ y ∈ S, f y ∈ S)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    {x : α} (hx : x ∈ S) :
    ∃ L : Nat, 1 ≤ L ∧ L ≤ S.length ∧ iterF4 f L x = x := by
  let orb := (List.range (S.length + 1)).map (fun j => iterF4 f j x)
  have hnot_nd : ¬ orb.Nodup := by
    intro hnd
    have hsub : ∀ y ∈ orb, y ∈ S := by
      intro y hy
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      exact iterF4_mem_of_closed f S hclosed hx j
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
  obtain ⟨i, hi, j, hj, hij, heq⟩ := hdup_nd (List.range (S.length + 1)) (fun j => iterF4 f j x)
    List.nodup_range hnot_nd
  rw [List.mem_range] at hi hj
  by_cases hlt : i < j
  · refine ⟨j - i, by omega, by omega, ?_⟩
    have hadd : iterF4 f i (iterF4 f (j - i) x) = iterF4 f i x := by
      rw [← iterF4_add f i (j - i) x, show i + (j - i) = j by omega]
      exact heq.symm
    exact iterF4_inj_cancel f S hclosed hinj (iterF4_mem_of_closed f S hclosed hx (j - i)) hx i hadd
  · have hlt' : j < i := by omega
    refine ⟨i - j, by omega, by omega, ?_⟩
    have hadd : iterF4 f j (iterF4 f (i - j) x) = iterF4 f j x := by
      rw [← iterF4_add f j (i - j) x, show j + (i - j) = i by omega]
      exact heq
    exact iterF4_inj_cancel f S hclosed hinj (iterF4_mem_of_closed f S hclosed hx (i - j)) hx j hadd

private theorem findMinPeriod_exists4 {α : Type} (f : α → α) (x : α)
    (bd : Nat) (hex : ∃ L : Nat, 1 ≤ L ∧ L ≤ bd ∧ iterF4 f L x = x) :
    ∃ L : Nat, 1 ≤ L ∧ L ≤ bd ∧ iterF4 f L x = x ∧
      ∀ L' : Nat, 1 ≤ L' → L' < L → iterF4 f L' x ≠ x := by
  induction bd with
  | zero =>
    obtain ⟨L, h1, h0, _⟩ := hex
    omega
  | succ bd' ih =>
    by_cases hex' : ∃ L : Nat, 1 ≤ L ∧ L ≤ bd' ∧ iterF4 f L x = x
    · obtain ⟨L, h1, hle, hL, hmin⟩ := ih hex'
      exact ⟨L, h1, by omega, hL, hmin⟩
    · obtain ⟨L, h1, hle, hL⟩ := hex
      have hLeq : L = bd' + 1 := by
        apply Classical.byContradiction
        intro hne
        exact hex' ⟨L, h1, by omega, hL⟩
      subst hLeq
      exact ⟨bd' + 1, h1, Nat.le_refl _, hL, fun L' h1' hlt' hL' => hex' ⟨L', h1', by omega, hL'⟩⟩

private theorem orbitCycle_exists4 {α : Type} [DecidableEq α] (f : α → α) (S : List α)
    (hclosed : ∀ y ∈ S, f y ∈ S)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    (hno1 : ∀ y ∈ S, f y ≠ y)
    (hno2 : ∀ y ∈ S, f (f y) ≠ y)
    {x : α} (hx : x ∈ S) :
    ∃ C : List α, IsFCycle f C ∧ C[0]? = some x ∧
      (∀ y ∈ C, y ∈ S) ∧ (∀ y ∈ C, f y ∈ C) ∧
      (∀ y ∈ S, y ∉ C → f y ∉ C) := by
  obtain ⟨L, hL1, hLbd, hLx, hLmin⟩ :=
    findMinPeriod_exists4 f x S.length (exists_period_of_closed4 f S hclosed hinj hx)
  have hL3 : 3 ≤ L := by
    by_cases h1 : L = 1
    · rw [h1] at hLx; exact absurd hLx (hno1 x hx)
    · by_cases h2 : L = 2
      · rw [h2] at hLx; exact absurd hLx (hno2 x hx)
      · omega
  let C : List α := (List.range L).map (fun j => iterF4 f j x)
  have hC_len : C.length = L := by simp [C]
  have hC_nd : C.Nodup := by
    apply nodup_map_inj_on _ List.nodup_range
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    by_cases hab : a = b
    · exact hab
    · by_cases hlt : a < b
      · exfalso
        have hadd : iterF4 f a (iterF4 f (b - a) x) = iterF4 f a x := by
          rw [← iterF4_add f a (b - a) x, show a + (b - a) = b by omega]
          exact heq.symm
        have hper := iterF4_inj_cancel f S hclosed hinj (iterF4_mem_of_closed f S hclosed hx (b - a)) hx a hadd
        exact hLmin (b - a) (by omega) (by omega) hper
      · exfalso
        have hadd : iterF4 f b (iterF4 f (a - b) x) = iterF4 f b x := by
          rw [← iterF4_add f b (a - b) x, show b + (a - b) = a by omega]
          exact heq
        have hper := iterF4_inj_cancel f S hclosed hinj (iterF4_mem_of_closed f S hclosed hx (a - b)) hx b hadd
        exact hLmin (a - b) (by omega) (by omega) hper
  have hC_step : ∀ (i : Nat) (hi : i < C.length),
      f (C[i]'hi) = C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
    intro i hi
    have hiL : i < L := by simpa [hC_len] using hi
    have hci : C[i]'hi = iterF4 f i x := by simp [C]
    rw [hci]
    by_cases hlast : i + 1 < L
    · have hmod : (i + 1) % C.length = i + 1 := by rw [hC_len]; exact Nat.mod_eq_of_lt hlast
      have hcnext : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = iterF4 f (i + 1) x := by
        simp only [C, hmod, List.getElem_map, List.getElem_range]
      rw [hcnext]
      rfl
    · have hi_eq : i + 1 = L := by omega
      have hmod : (i + 1) % C.length = 0 := by rw [hC_len, hi_eq, Nat.mod_self]
      have hc0 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = iterF4 f 0 x := by
        simp only [C, hmod, List.getElem_map, List.getElem_range]
      rw [hc0]
      change iterF4 f (i + 1) x = x
      rw [hi_eq, hLx]
  have hC_sub : ∀ y ∈ C, y ∈ S := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact iterF4_mem_of_closed f S hclosed hx j
  have hC_closed : ∀ y ∈ C, f y ∈ C := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    rw [List.mem_range] at hj
    have hstep := hC_step j (by rw [hC_len]; exact hj)
    have hcj : C[j]'(by rw [hC_len]; exact hj) = iterF4 f j x := by simp [C]
    rw [hcj] at hstep
    rw [hstep]
    exact List.getElem_mem (Nat.mod_lt _ (by omega))
  have hC_out : ∀ y ∈ S, y ∉ C → f y ∉ C := by
    intro y hy hyn hfy
    obtain ⟨j, hj, hj_eq⟩ := List.mem_map.mp hfy
    rw [List.mem_range] at hj
    let prev := (j + L - 1) % L
    have hprev_lt : prev < L := Nat.mod_lt _ (by omega)
    have hprev_C : iterF4 f prev x ∈ C := List.mem_map.mpr ⟨prev, List.mem_range.mpr hprev_lt, rfl⟩
    have hprev_S : iterF4 f prev x ∈ S := hC_sub _ hprev_C
    have hfprev : f (iterF4 f prev x) = iterF4 f j x := by
      have hs := hC_step prev (by rw [hC_len]; exact hprev_lt)
      have hc1 : C[prev]'(by rw [hC_len]; exact hprev_lt) = iterF4 f prev x := by simp [C]
      have hmod : (prev + 1) % C.length = j := by
        rw [hC_len]; dsimp [prev]
        by_cases hj0 : j = 0
        · subst hj0
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
            show L - 1 + 1 = L by omega, Nat.mod_self]
        · rw [show j + L - 1 = (j - 1) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : j - 1 < L), show j - 1 + 1 = j by omega,
            Nat.mod_eq_of_lt hj]
      have hc2 : C[(prev + 1) % C.length]'(Nat.mod_lt _ (by omega)) = iterF4 f j x := by
        simp only [C, hmod, List.getElem_map, List.getElem_range]
      rw [hc1, hc2] at hs
      exact hs
    have hy_eq : y = iterF4 f prev x := hinj y hy _ hprev_S (hj_eq.symm.trans hfprev.symm)
    exact hyn (hy_eq ▸ hprev_C)
  refine ⟨C, ⟨hC_nd, by omega, hC_step⟩, ?_, hC_sub, hC_closed, hC_out⟩
  have h0 : 0 < C.length := by rw [hC_len]; omega
  simp [C, List.getElem?_eq_getElem h0, iterF4]

private theorem cycleDecomp_aux4 {α : Type} [DecidableEq α] (f : α → α) :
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
      orbitCycle_exists4 f S hclosed hinj hno1 hno2 List.mem_cons_self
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
      simp only [List.length_cons] at hle hbd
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
      cycleDecomp_aux4 f bd S' hS'_len hS'_nd hS'_closed hS'_inj hS'_no1 hS'_no2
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

def fAdjPairs4 {α : Type} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: fAdjPairs4 rest

private theorem pairsVerts_fAdjPairs4 {n : Nat} :
    ∀ (l : List (Fin n)), l.length % 2 = 0 → pairsVerts (fAdjPairs4 l) = l
  | [], _ => rfl
  | [_], h => by simp at h
  | _ :: _ :: rest, h => by
    have hrest : rest.length % 2 = 0 := by simp at h; omega
    simp [fAdjPairs4, pairsVerts, pairsVerts_fAdjPairs4 rest hrest]

private theorem fAdjPairs_step_f4 {n : Nat} (f : Fin n → Fin n) :
    ∀ (l : List (Fin n)), l.length % 2 = 0 →
      (∀ (i : Nat) (hi : i + 1 < l.length), f (l[i]'(by omega)) = l[i + 1]'hi) →
      ∀ p ∈ fAdjPairs4 l, p.2 = f p.1
  | [], _, _, _, hp => by cases hp
  | [_], h, _, _, _ => by simp at h
  | a :: b :: rest, h, hstep, p, hp => by
    have hrest_ev : rest.length % 2 = 0 := by simp at h; omega
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (hstep 0 (by simp)).symm
    · exact fAdjPairs_step_f4 f rest hrest_ev (fun i hi => by
        have hs := hstep (i + 2) (by simp at hi ⊢; omega)
        simpa using hs) p hp'

def rotList4 {α : Type} (C : List α) (s : Nat) (hpos : 0 < C.length) : List α :=
  (List.range C.length).map (fun j => C[(s + j) % C.length]'(Nat.mod_lt _ hpos))

private theorem rotList_len4 {α : Type} (C : List α) (s : Nat) (hpos : 0 < C.length) :
    (rotList4 C s hpos).length = C.length := by
  simp [rotList4]

private theorem getElem_inj_of_nodup4 {α : Type} :
    ∀ (l : List α), l.Nodup → ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j
  | [], _, i, _, hi, _, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | a :: as, hnd, 0, j + 1, _, hj, heq => by
    have hnd' := List.nodup_cons.mp hnd
    have hm : a ∈ as := by
      rw [show a = (a :: as)[0]'(by simp) from rfl, heq]
      exact List.getElem_mem (by simp at hj; omega)
    exact absurd hm hnd'.1
  | a :: as, hnd, i + 1, 0, hi, _, heq => by
    have hnd' := List.nodup_cons.mp hnd
    have hm : a ∈ as := by
      rw [show a = (a :: as)[0]'(by simp) from rfl, ← heq]
      exact List.getElem_mem (by simp at hi; omega)
    exact absurd hm hnd'.1
  | _ :: as, hnd, i + 1, j + 1, hi, hj, heq => by
    have hnd' := List.nodup_cons.mp hnd
    congr 1
    exact getElem_inj_of_nodup4 as hnd'.2 i j (by simp at hi; omega) (by simp at hj; omega) heq

private theorem rotList_isFCycle4 {α : Type} {f : α → α} {C : List α} (hC : IsFCycle f C)
    (s : Nat) :
    let hpos : 0 < C.length := by have := hC.2.1; omega
    let R := rotList4 C s hpos
    IsFCycle f R ∧ (∀ y : α, y ∈ R ↔ y ∈ C) ∧
    R[0]'(by rw [rotList_len4]; exact hpos) = C[s % C.length]'(Nat.mod_lt _ hpos) := by
  have hpos : 0 < C.length := by have := hC.2.1; omega
  dsimp only
  have hnd : (rotList4 C s hpos).Nodup := by
    apply nodup_map_inj_on _ List.nodup_range
    intro j1 hj1 j2 hj2 heq
    rw [List.mem_range] at hj1 hj2
    have hidx : (s + j1) % C.length = (s + j2) % C.length :=
      getElem_inj_of_nodup4 C hC.1 ((s + j1) % C.length) ((s + j2) % C.length)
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
  have hstep : ∀ (i : Nat) (hi : i < (rotList4 C s hpos).length),
      f ((rotList4 C s hpos)[i]'hi) =
        (rotList4 C s hpos)[(i + 1) % (rotList4 C s hpos).length]'(Nat.mod_lt _ (by rw [rotList_len4]; exact hpos)) := by
    intro i hi
    have hiC : i < C.length := by simpa [rotList_len4] using hi
    have hr1 : (rotList4 C s hpos)[i]'hi = C[(s + i) % C.length]'(Nat.mod_lt _ hpos) := by simp [rotList4]
    have hr2 : (rotList4 C s hpos)[(i + 1) % (rotList4 C s hpos).length]'(Nat.mod_lt _ (by rw [rotList_len4]; exact hpos)) =
        C[(s + (i + 1) % C.length) % C.length]'(Nat.mod_lt _ hpos) := by
      simp [rotList4]
    rw [hr1, hr2]
    have hs := hC.2.2 ((s + i) % C.length) (Nat.mod_lt _ hpos)
    have hmod_eq : ((s + i) % C.length + 1) % C.length = (s + (i + 1) % C.length) % C.length := by
      rw [Nat.add_mod ((s + i) % C.length) 1 C.length, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod s ((i + 1) % C.length) C.length, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_assoc s i 1]
    rw [hs]
    congr 1
  have hmem : ∀ y : α, y ∈ rotList4 C s hpos ↔ y ∈ C := by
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
  refine ⟨⟨hnd, by rw [rotList_len4]; exact hC.2.1, hstep⟩, hmem, ?_⟩
  simp [rotList4]

private theorem cycle_consecutive_pairs_of_f4 {n : Nat} {f : Fin n → Fin n}
    {C : List (Fin n)} (hC : IsFCycle f C) :
    ∀ (i : Nat) (hi : i + 1 < C.length), f (C[i]'(by omega)) = C[i + 1]'hi := by
  intro i hi
  have hs := hC.2.2 i (by omega)
  have hm : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hi
  have hc : C[(i + 1) % C.length]'(Nat.mod_lt _ (by have := hC.2.1; omega)) = C[i + 1]'hi := by
    congr 1
  rw [hc] at hs
  exact hs

private theorem cycle_preimage_mem4 {α : Type} [DecidableEq α] {f : α → α} {C : List α}
    (hC : IsFCycle f C) (hinj : ∀ a ∈ C, ∀ b ∈ C, f a = f b → a = b)
    {y : α} (hy : y ∈ C) {o : α} (_ho : o ∈ C) (hf : f y = o) :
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

private theorem pairsVerts_append4 {n : Nat} :
    ∀ (A B : List (Fin n × Fin n)), pairsVerts (A ++ B) = pairsVerts A ++ pairsVerts B
  | [], _ => rfl
  | _ :: as, B => by simp only [List.cons_append, pairsVerts, pairsVerts_append4 as B]

private theorem mem_pairsVerts4 {n : Nat} :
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
      · obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts4 rest x).mp h
        exact ⟨p, Or.inr hp, hpx⟩
    · rintro ⟨p, hp, hpx⟩
      rcases hp with rfl | hp
      · rcases hpx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((mem_pairsVerts4 rest x).mpr ⟨p, hp, hpx⟩))

private theorem fAdjPairs_last_pair_snd4 {n : Nat} :
    ∀ (l : List (Fin n)) (hl : l.length % 2 = 0) (hne : l ≠ []),
      ∃ p ∈ fAdjPairs4 l, p.2 = l[l.length - 1]'(by
        cases l with
        | nil => exact absurd rfl hne
        | cons _ _ => simp)
  | [], _, hne => absurd rfl hne
  | [_], hl, _ => by simp at hl
  | [a, b], _, _ => ⟨(a, b), List.mem_cons_self, rfl⟩
  | [_, _, _], hl, _ => by simp at hl
  | a :: b :: c :: d :: rest, hl, _ => by
    have hrest_ev : (c :: d :: rest).length % 2 = 0 := by simp at hl ⊢; omega
    obtain ⟨p, hp, hps⟩ := fAdjPairs_last_pair_snd4 (c :: d :: rest) hrest_ev (by simp)
    refine ⟨p, List.mem_cons_of_mem _ hp, ?_⟩
    simpa [List.length_cons] using hps

private theorem u0_cycle_pairing_step4 {n : Nat} (f : Fin n → Fin n)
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
    let R := rotList4 C idx0 hpos
    obtain ⟨hR_cyc, hR_mem, hR0⟩ := rotList_isFCycle4 hC idx0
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
        let fP := fAdjPairs4 rtail
        refine ⟨fP, [], ?_, ?_, ?_, fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩
        · simp [fP, pairsVerts_fAdjPairs4 rtail htail_ev, hrtail_nd]
        · intro x
          rw [pairsVerts_fAdjPairs4 rtail htail_ev, ← hR_mem x, hR_eq, List.mem_cons]
          simp only [List.not_mem_nil, or_false, hr0_eq]
          constructor
          · intro hx
            refine ⟨Or.inr hx, fun heq => hr0_nmem (hr0_eq ▸ heq ▸ hx)⟩
          · rintro ⟨rfl | hx, hne⟩
            · exact absurd rfl hne
            · exact hx
        · apply fAdjPairs_step_f4 f rtail htail_ev
          intro i hi
          have hs := cycle_consecutive_pairs_of_f4 hR_cyc (i + 1) (by rw [hR_eq, List.length_cons]; omega)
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
                have hs := cycle_consecutive_pairs_of_f4 hR_cyc i (by rw [hR_eq, hrt_eq]; exact hi)
                simpa [hR_eq, hrt_eq] using hs
              have hr1_f : r1 = f r0 := (hstep_R 0 (by simp)).symm
              have hr2_f : r2 = f r1 := (hstep_R 1 (by simp)).symm
              have hr3_f : r3 = f r2 := (hstep_R 2 (by simp)).symm
              have hr1_ne_r3 : r1 ≠ r3 := by
                have hnd1 := List.nodup_cons.mp hnd4
                have hnd2 := List.nodup_cons.mp hnd1.2
                intro heq; exact hnd2.1 (by rw [heq]; simp)
              by_cases hr1_bad : r1 = bad
              · have hr3_nbad : r3 ≠ bad := fun h => hr1_ne_r3 (hr1_bad.trans h.symm)
                let fP := (r1, r2) :: fAdjPairs4 rt3
                refine ⟨fP, [r3], ?_, ?_, ?_, ?_, ?_⟩
                · have hpv : pairsVerts fP = r1 :: r2 :: rt3 := by
                    simp [fP, pairsVerts, pairsVerts_fAdjPairs4 rt3 hrt3_ev]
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
                    simp [fP, pairsVerts, pairsVerts_fAdjPairs4 rt3 hrt3_ev]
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
                  · refine fAdjPairs_step_f4 f rt3 hrt3_ev (fun i hi => ?_) p hp'
                    have hs := hstep_R (i + 4) (by simp only [List.length_cons] at hi ⊢; omega)
                    simpa using hs
                · intro o ho; rw [List.mem_singleton] at ho; rw [ho]; exact hr3_nbad
                · intro o ho y hy hfy
                  rw [List.mem_singleton] at ho
                  have hyR : y ∈ R := (hR_mem y).mpr hy
                  have hr2R : r2 ∈ R := by rw [hR_eq, hrt_eq]; simp
                  have hy2 : y = r2 := hR_inj y hyR r2 hr2R (hfy.trans (ho.trans hr3_f))
                  exact Or.inr ⟨(r1, r2), List.mem_cons_self, hy2.symm⟩
              · let fP := fAdjPairs4 (r2 :: r3 :: rt3)
                have h23_ev : (r2 :: r3 :: rt3).length % 2 = 0 := by simp; omega
                have h23_nd : (r2 :: r3 :: rt3).Nodup :=
                  (List.nodup_cons.mp (List.nodup_cons.mp hnd4).2).2
                refine ⟨fP, [r1], ?_, ?_, ?_, ?_, ?_⟩
                · rw [pairsVerts_fAdjPairs4 (r2 :: r3 :: rt3) h23_ev, List.nodup_append]
                  have hnd1 := (List.nodup_cons.mp hnd4).2
                  have hnd2 := List.nodup_cons.mp hnd1
                  refine ⟨h23_nd, by simp, fun a ha b hb heq => ?_⟩
                  rw [List.mem_singleton] at hb; rw [heq, hb] at ha; exact hnd2.1 ha
                · intro x
                  rw [pairsVerts_fAdjPairs4 (r2 :: r3 :: rt3) h23_ev, ← hR_mem x, hR_eq, hrt_eq, ← hr0_eq]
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
                · refine fAdjPairs_step_f4 f (r2 :: r3 :: rt3) h23_ev (fun i hi => ?_)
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
    · refine ⟨fAdjPairs4 C, [], ?_, ?_, ?_, fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩
      · simp [pairsVerts_fAdjPairs4 C hev, hC.1]
      · intro x; simp [pairsVerts_fAdjPairs4 C hev]
      · exact fAdjPairs_step_f4 f C hev (cycle_consecutive_pairs_of_f4 hC)
    · have hc01 : C[0]'(by omega) ≠ C[1]'(by have := hC.2.1; omega) := by
        intro h
        have hidx := getElem_inj_of_nodup4 C hC.1 0 1 (by omega) (by have := hC.2.1; omega) h
        simp at hidx
      let s : Nat := if C[0]'(by omega) = bad then 1 else 0
      have hs_lt : s < C.length := by
        dsimp [s]
        split
        · have := hC.2.1; omega
        · exact hpos
      let R := rotList4 C s hpos
      obtain ⟨hR_cyc, hR_mem, hR0⟩ := rotList_isFCycle4 hC s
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
          have hrl : R.length = C.length := rotList_len4 C s hpos
          rw [hR_eq, List.length_cons] at hrl
          omega
        have htail_ne : rtail ≠ [] := by
          intro hnil; rw [hR_eq, hnil] at hR_len; simp at hR_len
        have htail_nd : rtail.Nodup := by
          have hnd := hR_cyc.1; rw [hR_eq] at hnd; exact (List.nodup_cons.mp hnd).2
        have ho_nmem : o ∉ rtail := by
          have hnd := hR_cyc.1; rw [hR_eq] at hnd; exact (List.nodup_cons.mp hnd).1
        let fP := fAdjPairs4 rtail
        refine ⟨fP, [o], ?_, ?_, ?_, ?_, ?_⟩
        · rw [pairsVerts_fAdjPairs4 rtail htail_ev, List.nodup_append]
          exact ⟨htail_nd, by simp, fun a ha b hb heq => by
            rw [List.mem_singleton] at hb; subst hb; rw [heq] at ha; exact ho_nmem ha⟩
        · intro x
          rw [pairsVerts_fAdjPairs4 rtail htail_ev, ← hR_mem x, hR_eq]
          simp [List.mem_cons, or_comm]
        · refine fAdjPairs_step_f4 f rtail htail_ev (fun i hi => ?_)
          have hs := cycle_consecutive_pairs_of_f4 hR_cyc (i + 1) (by rw [hR_eq, List.length_cons]; omega)
          simpa [hR_eq] using hs
        · intro o' ho'; rw [List.mem_singleton] at ho'; subst ho'; rw [ho_eq]; exact ho_nbad
        · intro o' ho' y hy hfy
          rw [List.mem_singleton] at ho'; subst ho'
          have hR_inj : ∀ a ∈ R, ∀ b ∈ R, f a = f b → a = b :=
            fun a ha b hb => hinj a ((hR_mem a).mp ha) b ((hR_mem b).mp hb)
          have hR_pos : 0 < R.length := by rw [hR_eq]; simp
          have hpre := cycle_preimage_mem4 hR_cyc hR_inj ((hR_mem y).mpr hy)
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
            | cons _ _ => simp
          rw [hlast_eq] at hpre
          obtain ⟨p, hp, hps⟩ := fAdjPairs_last_pair_snd4 rtail htail_ev htail_ne
          exact ⟨p, hp, hps.trans hpre.symm⟩

private theorem u0_cycles_pairing_aux4 {n : Nat} (f : Fin n → Fin n) :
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
      have hst := u0_cycle_pairing_step4 f C hC hinjC u0 bad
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
      rw [pairsVerts_append4]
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
        · exact hdisj b (List.mem_append_right _ hb1) a (List.mem_append_left _ ha2) heq.symm
        · exact hn2.2.2 a ha2 b hb2 heq
      exact hperm _ _ _ _ hnd1 hnd2 (fun a ha b hb heq => hflat_nd.2.2 a (hsub1 a ha) b (hsub2 b hb) heq)
    · intro x
      rw [pairsVerts_append4, List.mem_append, List.mem_append, List.flatten_cons, List.mem_append]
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

private theorem u0_pairing_exists4 {m t : Nat} (_hm : 3 ≤ m) (_ht : t ≤ m - 2)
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
    cycleDecomp_aux4 f u0List.length u0List (Nat.le_refl _) hu0_nd hclosed hinj hno1 hno2
  have hinj_flat : ∀ a ∈ Cs.flatten, ∀ b ∈ Cs.flatten, f a = f b → a = b :=
    fun a ha b hb => hinj a ((hflat_mem a).mp ha) b ((hflat_mem b).mp hb)
  obtain ⟨fP, orps, hnd, hmem, hstep, hbad, hpre⟩ :=
    u0_cycles_pairing_aux4 f Cs hCs hflat_nd hinj_flat u0 bad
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

/-! ### 2. Multi-Cycle `≤ 1-Asym + H_{m-1}` Alternating-Path Stability -/

private theorem pairsVerts_alt_eq4 {n : Nat} :
    ∀ (pt : List (Fin n × Fin n)) (c z' : Fin n),
      pairsVerts (altBridges c pt z') = c :: (pairsVerts pt ++ [z'])
  | [], _, _ => rfl
  | (_, w) :: rs, c, z' => by
    simp only [altBridges, pairsVerts, List.cons_append, pairsVerts_alt_eq4 rs w z']

private theorem lastW_mem_altBridges4 {n : Nat} :
    ∀ (q_ps : List (Fin n × Fin n)) (cu z' : Fin n) (q0 : Fin n × Fin n),
      (lastW q0 q_ps, z') ∈ altBridges cu (q0 :: q_ps) z'
  | [], _, _, _ => by simp [lastW, altBridges]
  | q1 :: qs, cu, z', q0 => by
    simp only [lastW, altBridges]
    exact List.mem_cons_of_mem _ (lastW_mem_altBridges4 qs q0.2 z' q1)

private theorem intBridges_sub_altBridges4 {n : Nat} :
    ∀ (q_ps : List (Fin n × Fin n)) (cu z' : Fin n) (q0 ab : Fin n × Fin n),
      ab ∈ internalBridges q0 q_ps → ab ∈ altBridges cu (q0 :: q_ps) z'
  | [], _, _, _, _, h => by cases h
  | q1 :: qs, cu, z', q0, ab, h => by
    simp only [internalBridges, List.mem_cons] at h
    simp only [altBridges]
    rcases h with rfl | h'
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (intBridges_sub_altBridges4 qs q0.2 z' q1 ab h')

private theorem pathVerts_cases4 {n : Nat} :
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
      · rcases pathVerts_cases4 qs q1 x hx' with rfl | hl | ⟨ab, hab, hxy⟩
        · exact Or.inr (Or.inr ⟨(q0.2, q1.1), List.mem_cons_self, Or.inr rfl⟩)
        · exact Or.inr (Or.inl hl)
        · exact Or.inr (Or.inr ⟨ab, List.mem_cons_of_mem _ hab, hxy⟩)

private theorem lastW_mem_pairsVerts4 {n : Nat} :
    ∀ (q_ps : List (Fin n × Fin n)) (q0 : Fin n × Fin n),
      lastW q0 q_ps ∈ pairsVerts (q0 :: q_ps)
  | [], q0 => by simp [lastW, pairsVerts]
  | q1 :: qs, q0 => by
    simp only [lastW, pairsVerts]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (lastW_mem_pairsVerts4 qs q1))

private theorem add_pred_not_le4 {m : Nat} (hm : 3 ≤ m) (h : m + (m - 1) ≤ 2 * m - 2) : False := by
  omega

private theorem pos_add_not_le4 {a k : Nat} (h1 : 1 ≤ a) (h2 : a + k ≤ k) : False := by
  omega

private theorem mem_pairsVerts_of_internalBridges4 {n : Nat} :
    ∀ (ps : List (Fin n × Fin n)) (p0 ab : Fin n × Fin n),
      ab ∈ internalBridges p0 ps → ab.1 ∈ pairsVerts (p0 :: ps) ∧ ab.2 ∈ pairsVerts (p0 :: ps)
  | [], _, _, h => by cases h
  | p1 :: ps', p0, ab, h => by
    simp only [internalBridges, List.mem_cons] at h
    rcases h with rfl | h'
    · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · have ih := mem_pairsVerts_of_internalBridges4 ps' p1 ab h'
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ih.1),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ih.2)⟩

/-- **Multi-Cycle `≤ 1-Asym + H_{m-1}` Alternating-Path Stability Lemma**:
    Generalizes `admitsKStable_of_zeroAsym_altPath_multicycle` to allow at most one
    asymmetric internal bridge (`qOpt = some (q*, p*)`) with `P'.rank p* q* ≤ m - 1`
    and `P'.rank q* p* ≤ 2 * m - 2` (so orphans in `orps` cannot block with `q*`),
    across arbitrary odd and even cycles of `f : U₀ → U₀`. -/
theorem admitsKStable_of_oneAsym_altPath_multicycle {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (qOpt : Option (Fin (2 * m) × Fin (2 * m)))
    (hq_bridge : ∀ q p : Fin (2 * m), qOpt = some (q, p) →
      (q, p) ∈ internalBridges p0 ps ∨ (p, q) ∈ internalBridges p0 ps)
    (hq_bd : ∀ q p : Fin (2 * m), qOpt = some (q, p) → P'.rank q p ≤ 2 * m - 2)
    (hbridges : ∀ ab ∈ internalBridges p0 ps,
      (P'.rank ab.1 ab.2 ≤ m - 1 ∧ P'.rank ab.2 ab.1 ≤ m - 1) ∨
      (∃ q p, qOpt = some (q, p) ∧
        ((ab.1 = q ∧ ab.2 = p ∧ P'.rank ab.2 ab.1 ≤ m - 1) ∨
         (ab.2 = q ∧ ab.1 = p ∧ P'.rank ab.1 ab.2 ≤ m - 1))))
    (hv1_bd_u0 : P'.rank p0.1 u0 ≤ 2 * m - 2)
    (hno_u0_wr : ¬ (P'.rank u0 (lastW p0 ps) + (m - 1) ≤ P'.rank u0 p0.1 ∧
                    P'.rank (lastW p0 ps) u0 + (m - 1) ≤ P'.rank (lastW p0 ps) ⟨2 * m - 1, by omega⟩))
    (hno_v1_z : ¬ (P'.rank p0.1 ⟨2 * m - 1, by omega⟩ + (m - 1) ≤ P'.rank p0.1 u0 ∧
                   P'.rank ⟨2 * m - 1, by omega⟩ p0.1 + (m - 1) ≤ P'.rank ⟨2 * m - 1, by omega⟩ (lastW p0 ps)))
    (hno_v1_wr : ¬ (P'.rank p0.1 (lastW p0 ps) + (m - 1) ≤ P'.rank p0.1 u0 ∧
                    P'.rank (lastW p0 ps) p0.1 + (m - 1) ≤ P'.rank (lastW p0 ps) ⟨2 * m - 1, by omega⟩))
    (hno_q : ∀ q p : Fin (2 * m), qOpt = some (q, p) →
      ¬ (P'.rank u0 q + (m - 1) ≤ P'.rank u0 p0.1 ∧ P'.rank q u0 + (m - 1) ≤ P'.rank q p) ∧
      ¬ (P'.rank p0.1 q + (m - 1) ≤ P'.rank p0.1 u0 ∧ P'.rank q p0.1 + (m - 1) ≤ P'.rank q p) ∧
      ¬ (P'.rank q (lastW p0 ps) + (m - 1) ≤ P'.rank q p ∧
         P'.rank (lastW p0 ps) q + (m - 1) ≤ P'.rank (lastW p0 ps) ⟨2 * m - 1, by omega⟩) ∧
      ¬ (P'.rank q ⟨2 * m - 1, by omega⟩ + (m - 1) ≤ P'.rank q p ∧
         P'.rank ⟨2 * m - 1, by omega⟩ q + (m - 1) ≤ P'.rank ⟨2 * m - 1, by omega⟩ (lastW p0 ps))) :
    admitsKStable P' (m - 1) := by
  let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  let path := p0 :: ps
  let pathVerts := pairsVerts path
  let v1 := p0.1
  let wr := lastW p0 ps
  have hpath_lt : ∀ x ∈ pathVerts, x.val < 2 * t := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts4 path x).mp hx
    have hpm := hpath_m1 p hp
    rcases hpx with rfl | rfl
    · exact hpm.1
    · rw [hpm.2]; exact m1Partner_lt hpm.1
  have hpath_m1_closed : ∀ x ∈ pathVerts, m1Partner x ∈ pathVerts := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts4 path x).mp hx
    have hpm := hpath_m1 p hp
    apply (mem_pairsVerts4 path (m1Partner x)).mpr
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
      obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts4 v1Kept x).mp hx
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
      apply (mem_pairsVerts4 v1Kept x).mpr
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
          obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts4 _ _).mp hm
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
          have hveq : (2 * i.val = 2 * j.val) ∨ (2 * i.val = 2 * j.val + 1) := by
            rcases hpx with h | h <;> have := congrArg Fin.val h <;> simp at this <;> omega
          have hij : i = j := Fin.ext (by omega)
          exact hnd'.1 (hij ▸ hj)
        have h2_is : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) ∉
            pairsVerts (is.map (fun j => (⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩))) := by
          intro hm
          obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts4 _ _).mp hm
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
    rw [pairsVerts_alt_eq4 path u0 z, List.nodup_cons]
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
    rw [pairsVerts_append4, List.nodup_append]
    refine ⟨hv1Kept_nd, halt_nd, fun a ha b hb heq => ?_⟩
    subst heq
    have ha' := (hv1Kept_mem a).mp ha
    rw [pairsVerts_alt_eq4 path u0 z, List.mem_cons] at hb
    rcases hb with rfl | hb'
    · omega
    · rcases List.mem_append.mp hb' with hp | hz'
      · exact ha'.2 hp
      · rw [List.mem_singleton] at hz'; subst hz'; simp [z] at ha'; omega
  let bad : Fin (2 * m) :=
    if h : ∃ y : Fin (2 * m), 2 * t ≤ y.val ∧ y.val < 2 * m - 1 ∧ P'.rank wr y = m
    then h.choose else u0
  obtain ⟨fP, orps, hnd, horp_ev, hmem, hstep, hbad, hpre⟩ :=
    u0_pairing_exists4 hm ht f
      (fun u h1 h2 => let h := hf_prop u h1 h2; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      hf_inj u0 hu0_ge hu0_lt bad
  have horp_rank_ne : ∀ o ∈ orps, P'.rank wr o ≠ m := by
    intro o ho heq
    have ho_i := (hmem o).mp (Or.inr ho)
    have hex : ∃ y : Fin (2 * m), 2 * t ≤ y.val ∧ y.val < 2 * m - 1 ∧ P'.rank wr y = m :=
      ⟨o, ho_i.1, ho_i.2.1, heq⟩
    have hbad_eq : P'.rank wr bad = m := by
      simp only [bad]
      split
      · exact hex.choose_spec.2.2
      · next hnot => exact absurd hex hnot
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
    rw [pairsVerts_append4, List.mem_append] at hact
    rcases hact with h1 | h2
    · have := (hv1Kept_mem x).mp h1; omega
    · rw [pairsVerts_alt_eq4 path u0 z, List.mem_cons] at h2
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
      (mem_pairsVerts4 activePairs a).mpr ⟨(a, b), hab_act, Or.inl rfl⟩
    have hb_v : b ∈ pairsVerts activePairs :=
      (mem_pairsVerts4 activePairs b).mpr ⟨(a, b), hab_act, Or.inr rfl⟩
    have ha_no : a ∉ orps := fun h => hact_disj_u0 a (Or.inr h) ha_v
    have hb_no : b ∉ orps := fun h => hact_disj_u0 b (Or.inr h) hb_v
    have ha_nf : a ∉ pairsVerts fP := fun h => hact_disj_u0 a (Or.inl h) ha_v
    have hb_nf : b ∉ pairsVerts fP := fun h => hact_disj_u0 b (Or.inl h) hb_v
    have hpp := pairPartner_of_mem_pairs activePairs hact_nd (a, b) hab_act
    simp only [M, partnerFn, ha_no, ha_nf, hb_no, hb_nf, ite_false]
    exact hpp
  have hM_u0 : M.partner u0 = v1 ∧ M.partner v1 = u0 := hM_act_pair u0 v1 List.mem_cons_self
  have hM_wr : M.partner wr = z ∧ M.partner z = wr := hM_act_pair wr z (lastW_mem_altBridges4 ps u0 z p0)
  have hM_q : ∀ q p : Fin (2 * m), qOpt = some (q, p) → M.partner q = p := by
    intro q p hqp
    rcases hq_bridge q p hqp with hmem_b | hmem_b
    · exact (hM_act_pair q p (intBridges_sub_altBridges4 ps u0 z p0 (q, p) hmem_b)).1
    · exact (hM_act_pair p q (intBridges_sub_altBridges4 ps u0 z p0 (p, q) hmem_b)).2
  have hM_kept : ∀ x : Fin (2 * m), x.val < 2 * t → x ∉ pathVerts →
      P'.rank x (M.partner x) ≤ m - 1 := by
    intro x hx_lt hx_nmem
    have hx_no : x ∉ orps := fun h => by have := (horp_info x h).1; omega
    have hx_nf : x ∉ pairsVerts fP := fun h => by have := ((hmem x).mp (Or.inl h)).1; omega
    have hx_kept : x ∈ pairsVerts v1Kept := (hv1Kept_mem x).mpr ⟨hx_lt, hx_nmem⟩
    obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts4 v1Kept x).mp hx_kept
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
      (∀ q p : Fin (2 * m), qOpt = some (q, p) → x ≠ q) →
      P'.rank x (M.partner x) ≤ m - 1 := by
    intro x hx hxv hxw hxq
    rcases pathVerts_cases4 ps p0 x hx with heq | heq | ⟨ab, hab, hxab⟩
    · exact absurd heq hxv
    · exact absurd heq hxw
    · have hab_act := hM_act_pair ab.1 ab.2 (intBridges_sub_altBridges4 ps u0 z p0 ab hab)
      rcases hbridges ab hab with ⟨h1, h2⟩ | ⟨q, p, hqp, hcas⟩
      · rcases hxab with rfl | rfl
        · rw [hab_act.1]; exact h1
        · rw [hab_act.2]; exact h2
      · have hne_q := hxq q p hqp
        rcases hcas with ⟨rfl, rfl, hle⟩ | ⟨rfl, rfl, hle⟩
        · rcases hxab with h1 | h2
          · exact absurd h1 hne_q
          · subst h2; rw [hab_act.2]; exact hle
        · rcases hxab with h1 | h2
          · subst h1; rw [hab_act.1]; exact hle
          · exact absurd h2 hne_q
  have hM_fP : ∀ p ∈ fP, M.partner p.1 = p.2 ∧ M.partner p.2 = p.1 := by
    intro p hp
    have hp1_f : p.1 ∈ pairsVerts fP := (mem_pairsVerts4 fP p.1).mpr ⟨p, hp, Or.inl rfl⟩
    have hp2_f : p.2 ∈ pairsVerts fP := (mem_pairsVerts4 fP p.2).mpr ⟨p, hp, Or.inr rfl⟩
    have hnd' := (List.nodup_append.mp hnd).2.2
    have hp1_no : p.1 ∉ orps := fun h => hnd' _ hp1_f _ h rfl
    have hp2_no : p.2 ∉ orps := fun h => hnd' _ hp2_f _ h rfl
    have hpp := pairPartner_of_mem_pairs fP hfp_nd p hp
    simp only [M, partnerFn, hp1_no, hp2_no, hp1_f, hp2_f, ite_false, ite_true]
    exact hpp
  have hM_f_pair : ∀ v : Fin (2 * m), v ∈ pairsVerts fP →
      P'.rank v (M.partner v) ≤ m - 1 ∨ M.partner v = f v := by
    intro v hv
    obtain ⟨p, hp, hvp⟩ := (mem_pairsVerts4 fP v).mp hv
    have hm_p := hM_fP p hp
    have hpf := hstep p hp
    have hp1_i := (hmem p.1).mp (Or.inl ((mem_pairsVerts4 fP p.1).mpr ⟨p, hp, Or.inl rfl⟩))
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
  have hwr_lt : wr.val < 2 * t := hpath_lt wr (lastW_mem_pairsVerts4 ps p0)
  have hq_lt : ∀ q p : Fin (2 * m), qOpt = some (q, p) → q.val < 2 * t := by
    intro q p hqp
    apply hpath_lt q
    rcases hq_bridge q p hqp with hm_b | hm_b
    · exact (mem_pairsVerts_of_internalBridges4 ps p0 (q, p) hm_b).1
    · exact (mem_pairsVerts_of_internalBridges4 ps p0 (p, q) hm_b).2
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
  have hnot_v1_other : ∀ x y : Fin (2 * m), isKBlockingPair P' M (m - 1) x y →
      x.val < 2 * t → x = v1 ∨ x = wr ∨ (∃ q p, qOpt = some (q, p) ∧ x = q) := by
    intro x y hbp hx
    by_cases hxv : x = v1
    · exact Or.inl hxv
    · by_cases hxw : x = wr
      · exact Or.inr (Or.inl hxw)
      · by_cases hxq : ∃ q p, qOpt = some (q, p) ∧ x = q
        · exact Or.inr (Or.inr hxq)
        · exfalso
          have himm : P'.rank x (M.partner x) ≤ m - 1 := by
            by_cases hxp : x ∈ pathVerts
            · exact hM_path_imm x hxp hxv hxw (fun q p hqp h => hxq ⟨q, p, hqp, h⟩)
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
    · rcases hnot_v1_other y x (isKBlockingPair_symm P' M (m - 1) ⟨hxy, hMxy, h1, h2⟩) hy_lt with
        hyv | hyw | ⟨q, p, hqp, hyq⟩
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
      · have hxy_le' : P'.rank x q ≤ m - 1 := hyq ▸ hxy_le
        have hge_m : m ≤ P'.rank q x := by
          apply Classical.byContradiction; intro hlt
          exact hpiv x q hx_i.1 (hq_lt q p hqp) ⟨hxy_le', Nat.le_sub_one_of_lt (Nat.lt_of_not_le hlt)⟩
        have hq_m := hM_q q p hqp
        have hq_bd' : P'.rank q (M.partner q) ≤ 2 * m - 2 := by rw [hq_m]; exact hq_bd q p hqp
        rw [hyq] at h2
        have hle := Nat.le_trans h2 hq_bd'
        omega
    · by_cases hyz : y = z
      · rw [hyz] at hxy_le
        have := hCaseIb x hx_i.1 hx_i.2.1
        change P'.rank x z = 2 * m - 1 at this
        omega
      · have hy_lt' : y.val < 2 * m - 1 :=
          Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt y.isLt)
            (fun h => hyz (Fin.ext (by dsimp [z]; exact h)))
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
          exact add_pred_not_le4 hm (by have hle := Nat.le_trans h2 hu0_bd; rwa [hrm] at hle)
        · have hp1_i := (hmem p.1).mp (Or.inl ((mem_pairsVerts4 fP p.1).mpr ⟨p, hp, Or.inl rfl⟩))
          have hpr := (hf_prop p.1 hp1_i.1 hp1_i.2.1).2.2.2.2.2.1
          have hmp := (hM_fP p hp).2
          have hstp := hstep p hp
          have himm : P'.rank y (M.partner y) ≤ m - 1 := by
            rw [← hpy, hmp, hstp, hpr]
            exact Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (by decide) hm)
          have hpos := (P'.valid.2.1 y x hxy).1
          exact pos_add_not_le4 hpos (Nat.le_trans h2 himm)
  have hactive_mem : ∀ x y : Fin (2 * m), isKBlockingPair P' M (m - 1) x y →
      x = u0 ∨ x = v1 ∨ x = wr ∨ x = z ∨ (∃ q p, qOpt = some (q, p) ∧ x = q) := by
    intro x y hbp
    by_cases hx_lt : x.val < 2 * t
    · rcases hnot_v1_other x y hbp hx_lt with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
    · by_cases hxz : x = z
      · exact Or.inr (Or.inr (Or.inr (Or.inl hxz)))
      · by_cases hxu : x = u0
        · exact Or.inl hxu
        · exfalso
          have hx_lt' : x.val < 2 * m - 1 :=
            Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt x.isLt)
              (fun h => hxz (Fin.ext (by dsimp [z]; exact h)))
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
  have check_ord : ∀ a b : Fin (2 * m), isKBlockingPair P' M (m - 1) a b →
      (a = u0 ∨ a = v1 ∨ a = wr ∨ a = z ∨ (∃ q p, qOpt = some (q, p) ∧ a = q)) →
      (b = u0 ∨ b = v1 ∨ b = wr ∨ b = z ∨ (∃ q p, qOpt = some (q, p) ∧ b = q)) →
      False := by
    intro a b hbp ha hb
    rcases ha with ha | ha | ha | ha | ⟨q, p, hqp, ha⟩ <;>
      rcases hb with hb | hb | hb | hb | ⟨q', p', hqp', hb⟩
    · exact hbp.1 (ha.trans hb.symm)
    · rw [ha, hb] at hbp; exact hbp.2.1 hM_u0.1
    · rw [ha, hb] at hbp; apply hno_u0_wr; refine ⟨?_, ?_⟩
      · have h1 := hbp.2.2.1; rwa [hM_u0.1] at h1
      · have h2 := hbp.2.2.2; rwa [hM_wr.1] at h2
    · exact hno_u0_z a b hbp ⟨ha, hb⟩
    · rw [ha, hb] at hbp; apply (hno_q q' p' hqp').1; refine ⟨?_, ?_⟩
      · have h1 := hbp.2.2.1; rwa [hM_u0.1] at h1
      · have h2 := hbp.2.2.2; rwa [hM_q q' p' hqp'] at h2
    · rw [ha, hb] at hbp; exact hbp.2.1 hM_u0.2
    · exact hbp.1 (ha.trans hb.symm)
    · rw [ha, hb] at hbp; apply hno_v1_wr; refine ⟨?_, ?_⟩
      · have h1 := hbp.2.2.1; rwa [hM_u0.2] at h1
      · have h2 := hbp.2.2.2; rwa [hM_wr.1] at h2
    · rw [ha, hb] at hbp; apply hno_v1_z; refine ⟨?_, ?_⟩
      · have h1 := hbp.2.2.1; rwa [hM_u0.2] at h1
      · have h2 := hbp.2.2.2; rwa [hM_wr.2] at h2
    · rw [ha, hb] at hbp; apply (hno_q q' p' hqp').2.1; refine ⟨?_, ?_⟩
      · have h1 := hbp.2.2.1; rwa [hM_u0.2] at h1
      · have h2 := hbp.2.2.2; rwa [hM_q q' p' hqp'] at h2
    · rw [ha, hb] at hbp; apply hno_u0_wr; refine ⟨?_, ?_⟩
      · have h2 := hbp.2.2.2; rwa [hM_u0.1] at h2
      · have h1 := hbp.2.2.1; rwa [hM_wr.1] at h1
    · rw [ha, hb] at hbp; apply hno_v1_wr; refine ⟨?_, ?_⟩
      · have h2 := hbp.2.2.2; rwa [hM_u0.2] at h2
      · have h1 := hbp.2.2.1; rwa [hM_wr.1] at h1
    · exact hbp.1 (ha.trans hb.symm)
    · rw [ha, hb] at hbp; exact hbp.2.1 hM_wr.1
    · rw [ha, hb] at hbp; apply (hno_q q' p' hqp').2.2.1; refine ⟨?_, ?_⟩
      · have h2 := hbp.2.2.2; rwa [hM_q q' p' hqp'] at h2
      · have h1 := hbp.2.2.1; rwa [hM_wr.1] at h1
    · exact hno_u0_z b a (isKBlockingPair_symm P' M (m - 1) hbp) ⟨hb, ha⟩
    · rw [ha, hb] at hbp; apply hno_v1_z; refine ⟨?_, ?_⟩
      · have h2 := hbp.2.2.2; rwa [hM_u0.2] at h2
      · have h1 := hbp.2.2.1; rwa [hM_wr.2] at h1
    · rw [ha, hb] at hbp; exact hbp.2.1 hM_wr.2
    · exact hbp.1 (ha.trans hb.symm)
    · rw [ha, hb] at hbp; apply (hno_q q' p' hqp').2.2.2; refine ⟨?_, ?_⟩
      · have h2 := hbp.2.2.2; rwa [hM_q q' p' hqp'] at h2
      · have h1 := hbp.2.2.1; rwa [hM_wr.2] at h1
    · rw [ha, hb] at hbp; apply (hno_q q p hqp).1; refine ⟨?_, ?_⟩
      · have h2 := hbp.2.2.2; rwa [hM_u0.1] at h2
      · have h1 := hbp.2.2.1; rwa [hM_q q p hqp] at h1
    · rw [ha, hb] at hbp; apply (hno_q q p hqp).2.1; refine ⟨?_, ?_⟩
      · have h2 := hbp.2.2.2; rwa [hM_u0.2] at h2
      · have h1 := hbp.2.2.1; rwa [hM_q q p hqp] at h1
    · rw [ha, hb] at hbp; apply (hno_q q p hqp).2.2.1; refine ⟨?_, ?_⟩
      · have h1 := hbp.2.2.1; rwa [hM_q q p hqp] at h1
      · have h2 := hbp.2.2.2; rwa [hM_wr.1] at h2
    · rw [ha, hb] at hbp; apply (hno_q q p hqp).2.2.2; refine ⟨?_, ?_⟩
      · have h1 := hbp.2.2.1; rwa [hM_q q p hqp] at h1
      · have h2 := hbp.2.2.2; rwa [hM_wr.2] at h2
    · rw [hqp] at hqp'
      have hqq : q = q' := congrArg Prod.fst (Option.some.inj hqp')
      exact hbp.1 (ha.trans (hqq.trans hb.symm))
  exact ⟨M, fun x y hbp =>
    check_ord x y hbp (hactive_mem x y hbp) (hactive_mem y x (isKBlockingPair_symm P' M (m - 1) hbp))⟩

/-! ### 3. Breakthrough A: Rigid `g_out` / `z_in` / `No-z_in` Forcing & Master Identity -/

/-- Helper: obtain `f` with `P'.rank (f u) u = 1` for all `u ∈ U₀` from `¬ admitsKStable P' (m - 1)`. -/
private theorem caseIb_rank1_bijection {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1) :
    ∃ f : Fin (2 * m) → Fin (2 * m),
      (∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
        2 * t ≤ (f u).val ∧ (f u).val < 2 * m - 1 ∧ f u ≠ u ∧ f (f u) ≠ u ∧
        P'.rank u (f u) = m ∧ P'.rank (f u) u = 1 ∧
        ∀ w : Fin (2 * m), 2 * t ≤ w.val → w.val < 2 * m - 1 → w ≠ u → w ≠ f u →
          m ≤ P'.rank (f u) w) ∧
      (∀ u1 u2 : Fin (2 * m), 2 * t ≤ u1.val → u1.val < 2 * m - 1 →
        2 * t ≤ u2.val → u2.val < 2 * m - 1 → f u1 = f u2 → u1 = u2) ∧
      (∀ v : Fin (2 * m), 2 * t ≤ v.val → v.val < 2 * m - 1 →
        ∃ u : Fin (2 * m), 2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ f u = v) := by
  obtain ⟨f, hf_prop, hf_inj, hf_surj⟩ := even_caseIb_bijection hm ht P' hno hM1 hUH hCaseIb
  refine ⟨f, fun u hu1 hu2 => ?_, hf_inj, hf_surj⟩
  have h := hf_prop u hu1 hu2
  have hle1 : P'.rank (f u) u ≤ 1 := by
    apply Classical.byContradiction
    intro h2
    exact hno (even_multicycle_rank1_forcing hm ht P' hM1 hUH hpiv hCaseIb f hf_prop hf_inj hf_surj
      u hu1 hu2 (by omega))
  have hpos := (P'.valid.2.1 (f u) u h.2.2.1.symm).1
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by omega, h.2.2.2.2.2.2⟩

/-- **Theorem A1 (`even_gout_forcing`)**:
    In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    for every `a ∈ V₁` (`b := m1Partner a`) and every `u ∈ U₀` (regardless of whether `u` lies in
    an odd or even cycle of `f`), if `P'.rank a u ≤ m - 1`, then:
    1. `P'.rank u b ≤ m - 1` (`b ∈ N_u`),
    2. `P'.rank b u = m`,
    3. `P'.rank b z = 2 * m - 1`,
    4. `P'.rank u b + (m - 1) ≤ P'.rank u a`. -/
theorem even_gout_forcing {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (a u : Fin (2 * m)) (ha : a.val < 2 * t) (hu1 : 2 * t ≤ u.val) (hu2 : u.val < 2 * m - 1)
    (hau : P'.rank a u ≤ m - 1) :
    let b := m1Partner a
    let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    P'.rank u b ≤ m - 1 ∧
    P'.rank b u = m ∧
    P'.rank b z = 2 * m - 1 ∧
    P'.rank u b + (m - 1) ≤ P'.rank u a := by
  intro b z
  obtain ⟨f, hf_prop, hf_inj, hf_surj⟩ :=
    caseIb_rank1_bijection hm ht P' hno hM1 hUH hpiv hCaseIb
  have hb_lt : b.val < 2 * t := m1Partner_lt ha
  have hab_ne : a ≠ b := by
    dsimp only [b, m1Partner]
    split <;> intro h <;> have := congrArg Fin.val h <;> simp at this <;> omega
  have hau_bd : P'.rank a u ≤ 2 * m - 2 := by omega
  have hno_ub : P'.rank u b + (m - 1) ≤ P'.rank u a ∧ P'.rank b u + (m - 1) ≤ P'.rank b z := by
    apply Classical.byContradiction
    intro hnot
    apply hno
    refine admitsKStable_of_zeroAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb f hf_prop
      hf_inj hf_surj u hu1 hu2 (a, b) [] (fun p hp => by
        rw [List.mem_singleton.mp hp]; exact ⟨ha, rfl⟩)
      (by simp [pairsVerts, hab_ne])
      (fun ab hab => by simp [internalBridges] at hab)
      hau_bd hnot ?_ ?_
    · rintro ⟨h1, _⟩
      change P'.rank a z + (m - 1) ≤ P'.rank a u at h1
      have hne_az : z ≠ a := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
      have hpos := (P'.valid.2.1 a z hne_az).1
      omega
    · rintro ⟨h1, _⟩
      change P'.rank a b + (m - 1) ≤ P'.rank a u at h1
      have hpos := (P'.valid.2.1 a b hab_ne.symm).1
      omega
  have hub_ne : u ≠ b := fun h => by subst h; omega
  have hua_ne : a ≠ u := fun h => by subst h; omega
  have hbz_ne : z ≠ b := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
  have hua_bd : P'.rank u a ≤ 2 * m - 2 := by
    have hle := (P'.valid.2.1 u a hua_ne).2
    have hneq : P'.rank u a ≠ P'.rank u z := fun h => by
      have haz : a = z := P'.valid.2.2 u a z h
      have := congrArg Fin.val haz; simp [z] at this; omega
    have hrz := hCaseIb u hu1 hu2
    change P'.rank u z = 2 * m - 1 at hrz
    omega
  have hub_le : P'.rank u b ≤ m - 1 := by omega
  have hbu_ge : m ≤ P'.rank b u := by
    apply Classical.byContradiction
    intro hlt
    exact hpiv u b hu1 hb_lt ⟨hub_le, by omega⟩
  have hbz_bd := (P'.valid.2.1 b z hbz_ne).2
  exact ⟨hub_le, by omega, by omega, hno_ub.1⟩

/-- **Theorem A2 (`even_zin_forcing`)**:
    In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    unconditionally (without requiring `d_N(b) ≥ 1`), for every `a ∈ V₁` (`b := m1Partner a`),
    if `P'.rank a z ≤ m - 1`, then:
    1. `P'.rank b z ≤ m - 1` (strengthening `≤ m`),
    2. `P'.rank z b + (m - 1) ≤ P'.rank z a`. -/
theorem even_zin_forcing {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (a : Fin (2 * m)) (ha : a.val < 2 * t)
    (haz : P'.rank a ⟨2 * m - 1, by omega⟩ ≤ m - 1) :
    let b := m1Partner a
    let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    P'.rank b z ≤ m - 1 ∧ P'.rank z b + (m - 1) ≤ P'.rank z a := by
  intro b z
  obtain ⟨f, hf_prop, hf_inj, hf_surj⟩ :=
    caseIb_rank1_bijection hm ht P' hno hM1 hUH hpiv hCaseIb
  have hb_lt : b.val < 2 * t := m1Partner_lt ha
  have hba_ne : b ≠ a := by
    dsimp only [b, m1Partner]
    split <;> intro h <;> have := congrArg Fin.val h <;> simp at this <;> omega
  have hm1_ba : m1Partner b = a := m1Partner_involution a
  let u1 : Fin (2 * m) := ⟨2 * t, by omega⟩
  let u2 : Fin (2 * m) := ⟨2 * t + 1, by omega⟩
  have hu12_ne : u1 ≠ u2 := fun h => by have := congrArg Fin.val h; simp [u1, u2] at this
  have hex_u : ∃ u0 : Fin (2 * m), 2 * t ≤ u0.val ∧ u0.val < 2 * m - 1 ∧ P'.rank b u0 ≤ 2 * m - 2 := by
    by_cases h1 : P'.rank b u1 ≤ 2 * m - 2
    · exact ⟨u1, by simp [u1], by simp [u1]; omega, h1⟩
    · have hbu1_ne : u1 ≠ b := fun h => by have := congrArg Fin.val h; simp [u1] at this; omega
      have hbu2_ne : u2 ≠ b := fun h => by have := congrArg Fin.val h; simp [u2] at this; omega
      have hbd1 := (P'.valid.2.1 b u1 hbu1_ne).2
      have hbd2 := (P'.valid.2.1 b u2 hbu2_ne).2
      have heq1 : P'.rank b u1 = 2 * m - 1 := by omega
      have hne2 : P'.rank b u2 ≠ 2 * m - 1 := fun h => hu12_ne (P'.valid.2.2 b u1 u2 (heq1.trans h.symm))
      exact ⟨u2, by simp [u2], by simp [u2]; omega, by omega⟩
  obtain ⟨u0, hu0_1, hu0_2, hbu0_bd⟩ := hex_u
  have hbz_zb : P'.rank b z + (m - 1) ≤ P'.rank b u0 ∧ P'.rank z b + (m - 1) ≤ P'.rank z a := by
    apply Classical.byContradiction
    intro hnot
    apply hno
    refine admitsKStable_of_zeroAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb f hf_prop
      hf_inj hf_surj u0 hu0_1 hu0_2 (b, a) [] (fun p hp => by
        rw [List.mem_singleton.mp hp]; exact ⟨hb_lt, hm1_ba.symm⟩)
      (by simp [pairsVerts, hba_ne])
      (fun ab hab => by simp [internalBridges] at hab)
      hbu0_bd ?_ hnot ?_
    · rintro ⟨_, h2⟩
      change P'.rank a u0 + (m - 1) ≤ P'.rank a z at h2
      have hau_ne : u0 ≠ a := fun h => by subst h; omega
      have hpos := (P'.valid.2.1 a u0 hau_ne).1
      have haz' : P'.rank a z ≤ m - 1 := haz
      omega
    · rintro ⟨_, h2⟩
      change P'.rank a b + (m - 1) ≤ P'.rank a z at h2
      have hpos := (P'.valid.2.1 a b hba_ne).1
      have haz' : P'.rank a z ≤ m - 1 := haz
      omega
  exact ⟨by omega, hbz_zb.2⟩

/-- **Theorem A0 (`even_no_zin` — Universal `No-z_in` / `b10` Forced Unconditionally)**:
    In ANY Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    **`m ≤ P'.rank a z`** holds for **every `a ∈ V₁`** unconditionally across all `(m, t)`
    and all cycle decompositions of `f`. -/
theorem even_no_zin {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (a : Fin (2 * m)) (ha : a.val < 2 * t) :
    m ≤ P'.rank a ⟨2 * m - 1, by omega⟩ := by
  apply Classical.byContradiction
  intro hlt
  have haz : P'.rank a ⟨2 * m - 1, by omega⟩ ≤ m - 1 := by omega
  have h1 := even_zin_forcing hm ht P' hno hM1 hUH hpiv hCaseIb a ha haz
  have hb_lt : (m1Partner a).val < 2 * t := m1Partner_lt ha
  have h2 := even_zin_forcing hm ht P' hno hM1 hUH hpiv hCaseIb (m1Partner a) hb_lt h1.1
  rw [m1Partner_involution a] at h2
  omega

/-- **Corollary A1/A2 (`even_Ua_card_le_one`)**:
    For every `a ∈ V₁`, `U_a := {u ∈ U : P'.rank a u ≤ m - 1}` is contained in `U₀` (`z ∉ U_a`)
    and has cardinality **`|U_a| ≤ 1`** unconditionally. -/
theorem even_Ua_card_le_one {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (a : Fin (2 * m)) (ha : a.val < 2 * t) :
    ((List.finRange (2 * m)).filter (fun u => decide (2 * t ≤ u.val ∧ P'.rank a u ≤ m - 1))).length ≤ 1 := by
  let Ua := (List.finRange (2 * m)).filter (fun u => decide (2 * t ≤ u.val ∧ P'.rank a u ≤ m - 1))
  have hUa_nd : Ua.Nodup := (List.nodup_finRange (2 * m)).filter _
  have _hno_z := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb a ha
  -- Show any two elements of `Ua` are equal (both force `P'.rank (m1Partner a) u = m`)
  have hall_eq : ∀ u1 ∈ Ua, ∀ u2 ∈ Ua, u1 = u2 := by
    intro u1 hu1 u2 hu2
    have h1 := decide_eq_true_eq.mp (List.mem_filter.mp hu1).2
    have h2 := decide_eq_true_eq.mp (List.mem_filter.mp hu2).2
    have h1_lt : u1.val < 2 * m - 1 := by
      have hne : u1 ≠ ⟨2 * m - 1, by omega⟩ := fun h => by
        rw [h] at h1; omega
      have hne_val : u1.val ≠ 2 * m - 1 := fun h => hne (Fin.ext h)
      have := u1.isLt
      omega
    have h2_lt : u2.val < 2 * m - 1 := by
      have hne : u2 ≠ ⟨2 * m - 1, by omega⟩ := fun h => by
        rw [h] at h2; omega
      have hne_val : u2.val ≠ 2 * m - 1 := fun h => hne (Fin.ext h)
      have := u2.isLt
      omega
    have g1 := (even_gout_forcing hm ht P' hno hM1 hUH hpiv hCaseIb a u1 ha h1.1 h1_lt h1.2).2.1
    have g2 := (even_gout_forcing hm ht P' hno hM1 hUH hpiv hCaseIb a u2 ha h2.1 h2_lt h2.2).2.1
    exact P'.valid.2.2 (m1Partner a) u1 u2 (g1.trans g2.symm)
  change Ua.length ≤ 1
  cases hUa_eq : Ua with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hx : x ∈ Ua := by rw [hUa_eq]; simp
      have hy : y ∈ Ua := by rw [hUa_eq]; simp
      have hxy := hall_eq x hx y hy
      rw [hUa_eq] at hUa_nd
      have hnd' := List.nodup_cons.mp hUa_nd
      exact absurd (hxy ▸ List.mem_cons_self) hnd'.1

private theorem sum_map_add4 {α : Type} (L : List α) (g h : α → Nat) :
    (L.map (fun a => g a + h a)).sum = (L.map g).sum + (L.map h).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_const4 {α : Type} (L : List α) (c : Nat) :
    (L.map (fun _ => c)).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega

private theorem sum_map_countP_swap4 {α β : Type} (L1 : List α) (L2 : List β) (p : α → β → Bool) :
    (L1.map (fun a => (L2.filter (fun b => p a b)).length)).sum =
    (L2.map (fun b => (L1.filter (fun a => p a b)).length)).sum := by
  induction L1 with
  | nil => simp [sum_map_const4]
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

private theorem sum_map_le_of_le4 {α : Type} (L : List α) (g h : α → Nat)
    (hle : ∀ a ∈ L, g a ≤ h a) :
    (L.map g).sum ≤ (L.map h).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hle a List.mem_cons_self
    have h2 := ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))
    omega

private theorem filter_length_partition4 {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  induction L with
  | nil => simp
  | cons a _ ih =>
    simp only [List.filter_cons]
    cases h : p a <;> simp <;> omega

private theorem nodup_length_eq_of_mem_iff4 {α : Type} [DecidableEq α] {L1 L2 : List α}
    (h1 : L1.Nodup) (h2 : L2.Nodup) (hiff : ∀ x, x ∈ L1 ↔ x ∈ L2) :
    L1.length = L2.length :=
  Nat.le_antisymm (list_nodup_length_le h1 (fun x hx => (hiff x).mp hx))
    (list_nodup_length_le h2 (fun x hx => (hiff x).mpr hx))

private theorem nodup_map_on4 {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have hnd' := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hnd'.2 (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    obtain ⟨b, hb, hfab⟩ := List.mem_map.mp hm
    exact hnd'.1 ((hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfab) ▸ hb)

private theorem inj_list_len_le_range4 {α : Type} (L : List α) (hnd : L.Nodup)
    (f : α → Nat) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b)
    (lo len : Nat) (hbd : ∀ a ∈ L, lo ≤ f a ∧ f a < lo + len) :
    L.length ≤ len := by
  have hfnd : (L.map f).Nodup := nodup_map_on4 hnd hinj
  have hsub : ∀ x ∈ L.map f, x ∈ List.range' lo len := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have h := hbd a ha
    exact List.mem_range'.mpr ⟨f a - lo, by omega, by omega⟩
  have hle := list_nodup_length_le hfnd hsub
  simp only [List.length_map, List.length_range'] at hle
  exact hle

private theorem rank_filter_le_len4 {n : Nat} (P : PrefProfile n) (x : Fin n) (k : Nat)
    (hk : k ≤ n - 1) :
    ((List.finRange n).filter (fun y => decide (y ≠ x ∧ P.rank x y ≤ k))).length = k := by
  let S := (List.finRange n).filter (fun y => decide (y ≠ x))
  have hS_nd : S.Nodup := (List.nodup_finRange n).filter _
  have hS_len : S.length = n - 1 := by
    have hp := filter_length_partition4 (List.finRange n) (fun y => decide (y ≠ x))
    have hx_only : ((List.finRange n).filter (fun y => !decide (y ≠ x))).length = 1 := by
      have heq : ((List.finRange n).filter (fun y => !decide (y ≠ x))).length = ([x] : List (Fin n)).length := by
        apply nodup_length_eq_of_mem_iff4 ((List.nodup_finRange n).filter _) (by simp)
        intro y
        simp only [List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
          decide_eq_false_iff_not, Classical.not_not, List.mem_singleton]
      simpa using heq
    have hfr : (List.finRange n).length = n := List.length_finRange
    have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
    dsimp only [S]
    omega
  let p : Fin n → Bool := fun y => decide (P.rank x y ≤ k)
  have hpart := filter_length_partition4 S p
  have hA_eq : S.filter p = (List.finRange n).filter (fun y => decide (y ≠ x ∧ P.rank x y ≤ k)) := by
    dsimp only [S, p]
    rw [List.filter_filter]
    congr 1; funext y
    cases h1 : decide (y ≠ x) <;> cases h2 : decide (P.rank x y ≤ k) <;> simp_all
  have hA_le : (S.filter p).length ≤ k := by
    apply inj_list_len_le_range4 (S.filter p) (hS_nd.filter p) (P.rank x)
      (fun a _ b _ => P.valid.2.2 x a b) 1 k
    intro a ha
    have ha' := List.mem_filter.mp ha
    have hax : a ≠ x := by simpa [S] using (List.mem_filter.mp ha'.1).2
    have hle : P.rank x a ≤ k := by simpa [p] using ha'.2
    have hpos := (P.valid.2.1 x a hax).1
    omega
  have hB_le : (S.filter (fun y => !p y)).length ≤ n - 1 - k := by
    apply inj_list_len_le_range4 (S.filter (fun y => !p y)) (hS_nd.filter _) (P.rank x)
      (fun a _ b _ => P.valid.2.2 x a b) (k + 1) (n - 1 - k)
    intro a ha
    have ha' := List.mem_filter.mp ha
    have hax : a ≠ x := by simpa [S] using (List.mem_filter.mp ha'.1).2
    have hgt : ¬ P.rank x a ≤ k := by simpa [p] using ha'.2
    have hbd := (P.valid.2.1 x a hax).2
    omega
  rw [← hA_eq]
  omega

def v1List4 {m : Nat} (t : Nat) (ht : 2 * t ≤ 2 * m) : List (Fin (2 * m)) :=
  (List.finRange (2 * t)).map (fun i => ⟨i.val, by omega⟩)

private theorem nodup_v1List4 {m t : Nat} (ht : 2 * t ≤ 2 * m) : (v1List4 t ht).Nodup := by
  dsimp only [v1List4]
  refine nodup_map_on4 (List.nodup_finRange (2 * t)) ?_
  intro a _ b _ h
  exact Fin.ext (by have := congrArg Fin.val h; simpa using this)

private theorem length_v1List4 {m t : Nat} (ht : 2 * t ≤ 2 * m) : (v1List4 t ht).length = 2 * t := by
  simp [v1List4]

private theorem mem_v1List4 {m t : Nat} (ht : 2 * t ≤ 2 * m) (x : Fin (2 * m)) :
    x ∈ v1List4 t ht ↔ x.val < 2 * t := by
  dsimp only [v1List4]
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact i.isLt
  · intro hx
    exact List.mem_map.mpr ⟨⟨x.val, hx⟩, List.mem_finRange _, Fin.ext rfl⟩

private theorem m1Partner_ne_self4 {m : Nat} (x : Fin (2 * m)) : m1Partner x ≠ x := by
  dsimp only [m1Partner]
  split <;> intro h <;> have := congrArg Fin.val h <;> simp at this <;> omega

private theorem double_sum_lt_of_symm {m : Nat} (L : List (Fin (2 * m))) (hnd : L.Nodup)
    (p : Fin (2 * m) → Fin (2 * m) → Bool)
    (hsymm : ∀ a ∈ L, ∀ b ∈ L, p a b = p b a)
    (hirrefl : ∀ a ∈ L, p a a = false) :
    2 * (L.map (fun a => (L.filter (fun b => decide (a.val < b.val) && p a b)).length)).sum =
    (L.map (fun a => (L.filter (fun b => p a b)).length)).sum := by
  have h1 : (L.map (fun a => (L.filter (fun b => decide (a.val < b.val) && p a b)).length)).sum =
      (L.map (fun a => (L.filter (fun b => decide (b.val < a.val) && p a b)).length)).sum := by
    rw [sum_map_countP_swap4 L L (fun a b => decide (a.val < b.val) && p a b)]
    congr 1
    apply List.map_congr_left
    intro a ha
    apply nodup_length_eq_of_mem_iff4 (hnd.filter _) (hnd.filter _)
    intro b
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hb, hlt, hp⟩
      exact ⟨hb, hlt, by rw [hsymm a ha b hb]; exact hp⟩
    · rintro ⟨hb, hlt, hp⟩
      exact ⟨hb, hlt, by rw [hsymm b hb a ha]; exact hp⟩
  have hpart : ∀ a ∈ L,
      (L.filter (fun b => decide (a.val < b.val) && p a b)).length +
      (L.filter (fun b => decide (b.val < a.val) && p a b)).length =
      (L.filter (fun b => p a b)).length := by
    intro a ha
    have hp := filter_length_partition4 (L.filter (fun b => p a b)) (fun b => decide (a.val < b.val))
    have heq1 : ((L.filter (fun b => p a b)).filter (fun b => decide (a.val < b.val))).length =
        (L.filter (fun b => decide (a.val < b.val) && p a b)).length := by
      apply nodup_length_eq_of_mem_iff4 ((hnd.filter _).filter _) (hnd.filter _)
      intro b
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨⟨hb, hp⟩, hlt⟩ => ⟨hb, hlt, hp⟩, fun ⟨hb, hlt, hp⟩ => ⟨⟨hb, hp⟩, hlt⟩⟩
    have heq2 : ((L.filter (fun b => p a b)).filter (fun b => !decide (a.val < b.val))).length =
        (L.filter (fun b => decide (b.val < a.val) && p a b)).length := by
      apply nodup_length_eq_of_mem_iff4 ((hnd.filter _).filter _) (hnd.filter _)
      intro b
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hb, hp⟩, hnot⟩
        have hne : b ≠ a := fun h => by rw [h, hirrefl a ha] at hp; cases hp
        have hne_v : b.val ≠ a.val := fun h => hne (Fin.ext h)
        exact ⟨hb, by omega, hp⟩
      · rintro ⟨hb, hlt, hp⟩
        exact ⟨⟨hb, hp⟩, by omega⟩
    omega
  have hsum : (L.map (fun a => (L.filter (fun b => decide (a.val < b.val) && p a b)).length)).sum +
      (L.map (fun a => (L.filter (fun b => decide (b.val < a.val) && p a b)).length)).sum =
      (L.map (fun a => (L.filter (fun b => p a b)).length)).sum := by
    rw [← sum_map_add4]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact hpart a ha
  omega

/-- **Corollary A3 (Master Exact Identity, `even_master_edge_identity`)**:
    In Case Ib (`3 ≤ m`, `t ≤ m - 2`), letting `e_H` be the number of unordered `H_{m-1}`-edges
    in `V₁ \ M₁`, `e_0` be the number of unordered non-edges of `G_{≤ m-1}[V₁]`, and
    `sumUa = ∑_{a ∈ V₁} |U_a|`, we have:
    **`e_H + sumUa = e_0 + 2 * t * (m - t - 1)`**. -/
theorem even_master_edge_identity {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1) :
    let htV : 2 * t ≤ 2 * m := by omega
    let V1 := v1List4 t htV
    let eH := (V1.map (fun a => (V1.filter (fun b =>
      decide (a.val < b.val) &&
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length)).sum
    let e0 := (V1.map (fun a => (V1.filter (fun b =>
      decide (a.val < b.val) &&
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ m ≤ P'.rank a b ∧ m ≤ P'.rank b a))).length)).sum
    let sumUa := (V1.map (fun a => ((List.finRange (2 * m)).filter (fun u =>
      decide (2 * t ≤ u.val ∧ P'.rank a u ≤ m - 1))).length)).sum
    eH + sumUa = e0 + 2 * t * (m - t - 1) := by
  intro htV V1 eH e0 sumUa
  have hV1_nd : V1.Nodup := nodup_v1List4 htV
  have hV1_len : V1.length = 2 * t := length_v1List4 htV
  have hV1_mem : ∀ x, x ∈ V1 ↔ x.val < 2 * t := mem_v1List4 htV
  let M1Free (a : Fin (2 * m)) := V1.filter (fun b => decide (b ≠ a ∧ b ≠ m1Partner a))
  let H_nonM1 (a : Fin (2 * m)) :=
    M1Free a |>.filter (fun b => decide (P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))
  let asym_out (a : Fin (2 * m)) :=
    M1Free a |>.filter (fun b => decide (P'.rank a b ≤ m - 1 ∧ m ≤ P'.rank b a))
  let asym_in (a : Fin (2 * m)) :=
    M1Free a |>.filter (fun b => decide (m ≤ P'.rank a b ∧ P'.rank b a ≤ m - 1))
  let nonEdge (a : Fin (2 * m)) :=
    M1Free a |>.filter (fun b => decide (m ≤ P'.rank a b ∧ m ≤ P'.rank b a))
  let Ua (a : Fin (2 * m)) :=
    (List.finRange (2 * m)).filter (fun u => decide (2 * t ≤ u.val ∧ P'.rank a u ≤ m - 1))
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
    have hm1_ne := m1Partner_ne_self4 a
    have hp := filter_length_partition4 V1 (fun b => decide (b ≠ a ∧ b ≠ m1Partner a))
    have h2 : (V1.filter (fun b => !decide (b ≠ a ∧ b ≠ m1Partner a))).length = 2 := by
      have heq : (V1.filter (fun b => !decide (b ≠ a ∧ b ≠ m1Partner a))).length =
          ([a, m1Partner a] : List (Fin (2 * m))).length := by
        apply nodup_length_eq_of_mem_iff4 (hV1_nd.filter _) (by simp [hm1_ne.symm])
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
  have hdeg_a : ∀ a ∈ V1,
      (H_nonM1 a).length + (asym_out a).length + (Ua a).length = m - 2 := by
    intro a ha
    have ha_lt := (hV1_mem a).mp ha
    have hm1_lt := m1Partner_lt ha_lt
    have hm1_ne := m1Partner_ne_self4 a
    have hm1_r := (hm1_m1 a ha).1
    let topA := (List.finRange (2 * m)).filter (fun y => decide (y ≠ a ∧ P'.rank a y ≤ m - 1))
    have htopA_len : topA.length = m - 1 := rank_filter_le_len4 P' a (m - 1) (by omega)
    have htopA_nd : topA.Nodup := (List.nodup_finRange (2 * m)).filter _
    have hp1 := filter_length_partition4 topA (fun y => decide (y.val < 2 * t))
    have hU_eq : (topA.filter (fun y => !decide (y.val < 2 * t))).length = (Ua a).length := by
      apply nodup_length_eq_of_mem_iff4 (htopA_nd.filter _) ((List.nodup_finRange (2 * m)).filter _)
      intro y
      simp only [topA, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
      constructor
      · rintro ⟨⟨_, hr⟩, hge⟩; exact ⟨hge, hr⟩
      · rintro ⟨hge, hr⟩; exact ⟨⟨fun h => by subst h; omega, hr⟩, hge⟩
    have hp2 := filter_length_partition4 (topA.filter (fun y => decide (y.val < 2 * t)))
      (fun b => decide (b = m1Partner a))
    have hm1_eq : ((topA.filter (fun y => decide (y.val < 2 * t))).filter
        (fun b => decide (b = m1Partner a))).length = 1 := by
      have heq : ((topA.filter (fun y => decide (y.val < 2 * t))).filter
          (fun b => decide (b = m1Partner a))).length = ([m1Partner a] : List (Fin (2 * m))).length := by
        apply nodup_length_eq_of_mem_iff4 ((htopA_nd.filter _).filter _) (by simp)
        intro b
        simp only [topA, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          List.mem_singleton]
        constructor
        · rintro ⟨_, hb⟩; exact hb
        · intro rfl; exact ⟨⟨⟨hm1_ne, hm1_r⟩, hm1_lt⟩, rfl⟩
      simpa using heq
    let B_a := M1Free a |>.filter (fun b => decide (P'.rank a b ≤ m - 1))
    have hB_eq : ((topA.filter (fun y => decide (y.val < 2 * t))).filter
        (fun b => !decide (b = m1Partner a))).length = B_a.length := by
      apply nodup_length_eq_of_mem_iff4 ((htopA_nd.filter _).filter _) ((hV1_nd.filter _).filter _)
      intro b
      simp only [topA, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, hV1_mem]
      constructor
      · rintro ⟨⟨⟨hba, hbr⟩, hblt⟩, hbm⟩; exact ⟨⟨hblt, hba, hbm⟩, hbr⟩
      · rintro ⟨⟨hblt, hba, hbm⟩, hbr⟩; exact ⟨⟨⟨hba, hbr⟩, hblt⟩, hbm⟩
    have hpB := filter_length_partition4 B_a (fun b => decide (P'.rank b a ≤ m - 1))
    have hH_eq : (B_a.filter (fun b => decide (P'.rank b a ≤ m - 1))).length = (H_nonM1 a).length := by
      apply nodup_length_eq_of_mem_iff4 (((hV1_nd.filter _).filter _).filter _) ((hV1_nd.filter _).filter _)
      intro b
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨⟨hb, h1⟩, h2⟩ => ⟨hb, h1, h2⟩, fun ⟨hb, h1, h2⟩ => ⟨⟨hb, h1⟩, h2⟩⟩
    have hO_eq : (B_a.filter (fun b => !decide (P'.rank b a ≤ m - 1))).length = (asym_out a).length := by
      apply nodup_length_eq_of_mem_iff4 (((hV1_nd.filter _).filter _).filter _) ((hV1_nd.filter _).filter _)
      intro b
      simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not]
      constructor
      · rintro ⟨⟨hb, h1⟩, h2⟩; exact ⟨hb, h1, by omega⟩
      · rintro ⟨hb, h1, h2⟩; exact ⟨⟨hb, h1⟩, by omega⟩
    omega
  have hpart_free : ∀ a ∈ V1,
      (H_nonM1 a).length + (asym_out a).length + (asym_in a).length + (nonEdge a).length = 2 * t - 2 := by
    intro a ha
    have hp1 := filter_length_partition4 (M1Free a) (fun b => decide (P'.rank a b ≤ m - 1))
    let F1 := (M1Free a).filter (fun b => decide (P'.rank a b ≤ m - 1))
    let F2 := (M1Free a).filter (fun b => !decide (P'.rank a b ≤ m - 1))
    have hp2 := filter_length_partition4 F1 (fun b => decide (P'.rank b a ≤ m - 1))
    have hp3 := filter_length_partition4 F2 (fun b => decide (P'.rank b a ≤ m - 1))
    have hH : (F1.filter (fun b => decide (P'.rank b a ≤ m - 1))).length = (H_nonM1 a).length := by
      apply nodup_length_eq_of_mem_iff4 (((hV1_nd.filter _).filter _).filter _) ((hV1_nd.filter _).filter _)
      intro b; simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨⟨hb, h1⟩, h2⟩ => ⟨hb, h1, h2⟩, fun ⟨hb, h1, h2⟩ => ⟨⟨hb, h1⟩, h2⟩⟩
    have hO : (F1.filter (fun b => !decide (P'.rank b a ≤ m - 1))).length = (asym_out a).length := by
      apply nodup_length_eq_of_mem_iff4 (((hV1_nd.filter _).filter _).filter _) ((hV1_nd.filter _).filter _)
      intro b; simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact ⟨fun ⟨⟨hb, h1⟩, h2⟩ => ⟨hb, h1, by omega⟩, fun ⟨hb, h1, h2⟩ => ⟨⟨hb, h1⟩, by omega⟩⟩
    have hI : (F2.filter (fun b => decide (P'.rank b a ≤ m - 1))).length = (asym_in a).length := by
      apply nodup_length_eq_of_mem_iff4 (((hV1_nd.filter _).filter _).filter _) ((hV1_nd.filter _).filter _)
      intro b; simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact ⟨fun ⟨⟨hb, h1⟩, h2⟩ => ⟨hb, by omega, h2⟩, fun ⟨hb, h1, h2⟩ => ⟨⟨hb, by omega⟩, h2⟩⟩
    have hN : (F2.filter (fun b => !decide (P'.rank b a ≤ m - 1))).length = (nonEdge a).length := by
      apply nodup_length_eq_of_mem_iff4 (((hV1_nd.filter _).filter _).filter _) ((hV1_nd.filter _).filter _)
      intro b; simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact ⟨fun ⟨⟨hb, h1⟩, h2⟩ => ⟨hb, by omega, by omega⟩, fun ⟨hb, h1, h2⟩ => ⟨⟨hb, by omega⟩, by omega⟩⟩
    have hF := hM1Free_len a ha
    rw [hH, hO] at hp2
    rw [hI, hN] at hp3
    dsimp only [F1, F2] at hp2 hp3
    omega
  have hasym_swap : (V1.map (fun a => (asym_out a).length)).sum =
      (V1.map (fun a => (asym_in a).length)).sum := by
    let p_out : Fin (2 * m) → Fin (2 * m) → Bool := fun a b =>
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ m ≤ P'.rank b a)
    have hL : (V1.map (fun a => (asym_out a).length)).sum =
        (V1.map (fun a => (V1.filter (fun b => p_out a b)).length)).sum := by
      congr 1; apply List.map_congr_left; intro a _
      apply nodup_length_eq_of_mem_iff4 ((hV1_nd.filter _).filter _) (hV1_nd.filter _)
      intro b
      simp only [p_out, List.mem_filter, decide_eq_true_eq, and_assoc]
    have hR : (V1.map (fun b => (asym_in b).length)).sum =
        (V1.map (fun b => (V1.filter (fun a => p_out a b)).length)).sum := by
      congr 1; apply List.map_congr_left; intro b _
      apply nodup_length_eq_of_mem_iff4 ((hV1_nd.filter _).filter _) (hV1_nd.filter _)
      intro a
      simp only [p_out, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨ha, hab, ham⟩, h1, h2⟩
        have hbm : b ≠ m1Partner a := fun h => ham (by rw [h, m1Partner_involution])
        exact ⟨ha, hab.symm, hbm, h2, h1⟩
      · rintro ⟨ha, hba, hbm, h2, h1⟩
        have ham : a ≠ m1Partner b := fun h => hbm (by rw [h, m1Partner_involution])
        exact ⟨⟨ha, hba.symm, ham⟩, h1, h2⟩
    rw [hL, hR, sum_map_countP_swap4]
  have h2eH : 2 * eH = (V1.map (fun a => (H_nonM1 a).length)).sum := by
    let pH : Fin (2 * m) → Fin (2 * m) → Bool := fun a b =>
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1)
    have hs := double_sum_lt_of_symm V1 hV1_nd pH (fun a _ b _ => by
      simp only [pH]
      by_cases hab : b = a
      · subst hab; simp
      · have hba : a ≠ b := fun h => hab h.symm
        have hm1_eq : (b ≠ m1Partner a) ↔ (a ≠ m1Partner b) :=
          ⟨fun h h' => h (by rw [h', m1Partner_involution]),
           fun h h' => h (by rw [h', m1Partner_involution])⟩
        cases h1 : decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1) <;>
          cases h2 : decide (a ≠ b ∧ a ≠ m1Partner b ∧ P'.rank b a ≤ m - 1 ∧ P'.rank a b ≤ m - 1)
        · rfl
        · simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h1 h2
          exact absurd ⟨h2.1.symm, hm1_eq.mpr h2.2.1, h2.2.2.2, h2.2.2.1⟩ h1
        · simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h1 h2
          exact absurd ⟨h1.1.symm, hm1_eq.mp h1.2.1, h1.2.2.2, h1.2.2.1⟩ h2
        · rfl) (fun a _ => by simp [pH])
    have hL : eH = (V1.map (fun a => (V1.filter (fun b => decide (a.val < b.val) && pH a b)).length)).sum := rfl
    have hR : (V1.map (fun a => (H_nonM1 a).length)).sum =
        (V1.map (fun a => (V1.filter (fun b => pH a b)).length)).sum := by
      congr 1; apply List.map_congr_left; intro a _
      apply nodup_length_eq_of_mem_iff4 ((hV1_nd.filter _).filter _) (hV1_nd.filter _)
      intro b; simp only [pH, List.mem_filter, decide_eq_true_eq, and_assoc]
    rw [hL, hR, hs]
  have h2e0 : 2 * e0 = (V1.map (fun a => (nonEdge a).length)).sum := by
    let p0 : Fin (2 * m) → Fin (2 * m) → Bool := fun a b =>
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ m ≤ P'.rank a b ∧ m ≤ P'.rank b a)
    have hs := double_sum_lt_of_symm V1 hV1_nd p0 (fun a _ b _ => by
      simp only [p0]
      by_cases hab : b = a
      · subst hab; simp
      · have hm1_eq : (b ≠ m1Partner a) ↔ (a ≠ m1Partner b) :=
          ⟨fun h h' => h (by rw [h', m1Partner_involution]),
           fun h h' => h (by rw [h', m1Partner_involution])⟩
        cases h1 : decide (b ≠ a ∧ b ≠ m1Partner a ∧ m ≤ P'.rank a b ∧ m ≤ P'.rank b a) <;>
          cases h2 : decide (a ≠ b ∧ a ≠ m1Partner b ∧ m ≤ P'.rank b a ∧ m ≤ P'.rank a b)
        · rfl
        · simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h1 h2
          exact absurd ⟨h2.1.symm, hm1_eq.mpr h2.2.1, h2.2.2.2, h2.2.2.1⟩ h1
        · simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h1 h2
          exact absurd ⟨h1.1.symm, hm1_eq.mp h1.2.1, h1.2.2.2, h1.2.2.1⟩ h2
        · rfl) (fun a _ => by simp [p0])
    have hL : e0 = (V1.map (fun a => (V1.filter (fun b => decide (a.val < b.val) && p0 a b)).length)).sum := rfl
    have hR : (V1.map (fun a => (nonEdge a).length)).sum =
        (V1.map (fun a => (V1.filter (fun b => p0 a b)).length)).sum := by
      congr 1; apply List.map_congr_left; intro a _
      apply nodup_length_eq_of_mem_iff4 ((hV1_nd.filter _).filter _) (hV1_nd.filter _)
      intro b; simp only [p0, List.mem_filter, decide_eq_true_eq, and_assoc]
    rw [hL, hR, hs]
  have hsum_deg : (V1.map (fun a => (H_nonM1 a).length)).sum +
      (V1.map (fun a => (asym_out a).length)).sum + sumUa = 2 * t * (m - 2) := by
    have h1 : (V1.map (fun a => (H_nonM1 a).length + (asym_out a).length + (Ua a).length)).sum =
        (V1.map (fun _ => m - 2)).sum := by
      congr 1; apply List.map_congr_left; intro a ha; exact hdeg_a a ha
    rw [sum_map_add4, sum_map_add4, sum_map_const4, hV1_len] at h1
    exact h1
  have hsum_free : (V1.map (fun a => (H_nonM1 a).length)).sum +
      (V1.map (fun a => (asym_out a).length)).sum +
      (V1.map (fun a => (asym_in a).length)).sum +
      (V1.map (fun a => (nonEdge a).length)).sum = 2 * t * (2 * t - 2) := by
    have h1 : (V1.map (fun a => (H_nonM1 a).length + (asym_out a).length +
        (asym_in a).length + (nonEdge a).length)).sum =
        (V1.map (fun _ => 2 * t - 2)).sum := by
      congr 1; apply List.map_congr_left; intro a ha; exact hpart_free a ha
    rw [sum_map_add4, sum_map_add4, sum_map_add4, sum_map_const4, hV1_len] at h1
    exact h1
  have halg2 : 2 * (2 * t * (m - 2)) = 2 * t * (2 * t - 2) + 2 * (2 * t * (m - t - 1)) := by
    by_cases ht0 : t = 0
    · subst ht0; simp
    · have h2t2 : 2 * t - 2 = 2 * (t - 1) := by omega
      have hsub : t - 1 + (m - t - 1) = m - 2 := by omega
      have hadd := Nat.mul_add t (t - 1) (m - t - 1)
      rw [hsub] at hadd
      calc 2 * (2 * t * (m - 2))
          = 4 * (t * (m - 2)) := by rw [← Nat.mul_assoc, show 2 * (2 * t) = 4 * t by omega, Nat.mul_assoc]
        _ = 4 * (t * (t - 1) + t * (m - t - 1)) := by rw [hadd]
        _ = 4 * (t * (t - 1)) + 4 * (t * (m - t - 1)) := Nat.mul_add _ _ _
        _ = 2 * t * (2 * t - 2) + 2 * (2 * t * (m - t - 1)) := by
          rw [h2t2]
          have ha1 : 4 * (t * (t - 1)) = 2 * t * (2 * (t - 1)) := by
            rw [Nat.mul_assoc 2 t (2 * (t - 1)), Nat.mul_left_comm t 2 (t - 1), ← Nat.mul_assoc 2 2 _]
          have ha2 : 4 * (t * (m - t - 1)) = 2 * (2 * t * (m - t - 1)) := by
            rw [Nat.mul_assoc 2 t (m - t - 1), ← Nat.mul_assoc 2 2 _]
          rw [ha1, ha2]
  omega

/-- **Corollary A3 Lower Bound (`even_master_edge_lower_bound`)**:
    In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    combining `even_master_edge_identity` with `even_Ua_card_le_one` (`|U_a| ≤ 1`) gives
    **`e_0 + 2 * t * (m - t - 2) ≤ e_H`**. -/
theorem even_master_edge_lower_bound {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1) :
    let htV : 2 * t ≤ 2 * m := by omega
    let V1 := v1List4 t htV
    let eH := (V1.map (fun a => (V1.filter (fun b =>
      decide (a.val < b.val) &&
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length)).sum
    let e0 := (V1.map (fun a => (V1.filter (fun b =>
      decide (a.val < b.val) &&
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ m ≤ P'.rank a b ∧ m ≤ P'.rank b a))).length)).sum
    e0 + 2 * t * (m - t - 2) ≤ eH := by
  intro htV V1 eH e0
  have hid := even_master_edge_identity hm ht P' hM1
  dsimp only at hid
  let Ua (a : Fin (2 * m)) :=
    (List.finRange (2 * m)).filter (fun u => decide (2 * t ≤ u.val ∧ P'.rank a u ≤ m - 1))
  change eH + (V1.map (fun a => (Ua a).length)).sum = e0 + 2 * t * (m - t - 1) at hid
  have hsum_le : (V1.map (fun a => (Ua a).length)).sum ≤ 2 * t := by
    have hle := sum_map_le_of_le4 V1 (fun a => (Ua a).length) (fun _ => 1) (fun a ha =>
      even_Ua_card_le_one hm ht P' hno hM1 hUH hpiv hCaseIb a ((mem_v1List4 htV a).mp ha))
    rw [sum_map_const4, length_v1List4, Nat.mul_one] at hle
    omega
  have hmul : 2 * t * (m - t - 1) = 2 * t * (m - t - 2) + 2 * t := by
    have h1 : m - t - 1 = (m - t - 2) + 1 := by omega
    rw [h1, Nat.mul_add, Nat.mul_one]
  rw [hmul] at hid
  omega

/-! ### 4. Breakthrough B: `A_u`-Pivot `r = 2` Lemma & `B_u` Bounds -/

/-- **Breakthrough B (`even_Au_pivot_r2`)**:
    In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    for any `u ∈ U₀`, `a₁ ∈ V₁` (`b₁ := m1Partner a₁`) with `P'.rank a₁ u ≤ m - 1`, and any
    `M₁`-pair `{a₂, b₂}` (`b₂ := m1Partner a₂`) disjoint from `{a₁, b₁}` with `m ≤ P'.rank u a₂`
    (`a₂ ∉ N_u`) and `P'.rank b₂ b₁ ≤ m - 1`:
    1. `P'.rank b₁ a₂ ≤ m - 1`,
    2. `P'.rank b₁ a₂ + (m - 1) ≤ P'.rank b₁ b₂`,
    3. `m ≤ P'.rank b₁ b₂` (`{b₁, b₂} ∉ H_{m-1}`),
    4. `P'.rank a₂ b₁ + (m - 1) ≤ P'.rank a₂ z`,
    5. `P'.rank a₂ b₁ ≤ m`. -/
theorem even_Au_pivot_r2 {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (u a1 a2 : Fin (2 * m))
    (hu1 : 2 * t ≤ u.val) (hu2 : u.val < 2 * m - 1)
    (ha1 : a1.val < 2 * t) (ha2 : a2.val < 2 * t)
    (ha1_u : P'.rank a1 u ≤ m - 1)
    (hne1 : a2 ≠ a1) (hne2 : a2 ≠ m1Partner a1)
    (ha2_notN : m ≤ P'.rank u a2)
    (hb2_b1 : P'.rank (m1Partner a2) (m1Partner a1) ≤ m - 1) :
    let b1 := m1Partner a1
    let b2 := m1Partner a2
    let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    P'.rank b1 a2 ≤ m - 1 ∧
    P'.rank b1 a2 + (m - 1) ≤ P'.rank b1 b2 ∧
    m ≤ P'.rank b1 b2 ∧
    P'.rank a2 b1 + (m - 1) ≤ P'.rank a2 z ∧
    P'.rank a2 b1 ≤ m := by
  intro b1 b2 z
  obtain ⟨f, hf_prop, hf_inj, hf_surj⟩ :=
    caseIb_rank1_bijection hm ht P' hno hM1 hUH hpiv hCaseIb
  have hg := even_gout_forcing hm ht P' hno hM1 hUH hpiv hCaseIb a1 u ha1 hu1 hu2 ha1_u
  change P'.rank u b1 ≤ m - 1 ∧ P'.rank b1 u = m ∧ P'.rank b1 z = 2 * m - 1 ∧
    P'.rank u b1 + (m - 1) ≤ P'.rank u a1 at hg
  have hb1_lt : b1.val < 2 * t := m1Partner_lt ha1
  have hb2_lt : b2.val < 2 * t := m1Partner_lt ha2
  have ha1_b1 : a1 ≠ b1 := (m1Partner_ne_self4 a1).symm
  have hb2_a2 : b2 ≠ a2 := m1Partner_ne_self4 a2
  have hb2_a1 : b2 ≠ a1 := fun h => hne2 (by
    have := congrArg m1Partner h; dsimp only [b2] at this
    rwa [m1Partner_involution a2] at this)
  have hb2_b1_ne : b2 ≠ b1 := fun h => hne1 (by
    have := congrArg m1Partner h; dsimp only [b1, b2] at this
    rwa [m1Partner_involution a2, m1Partner_involution a1] at this)
  have hb1_b2_bd : P'.rank b1 b2 ≤ 2 * m - 2 := by
    have hle := (P'.valid.2.1 b1 b2 hb2_b1_ne).2
    have hneq : P'.rank b1 b2 ≠ P'.rank b1 z := fun h => by
      have hbz : b2 = z := P'.valid.2.2 b1 b2 z h
      have := congrArg Fin.val hbz; simp [z] at this; omega
    omega
  have _hua1_bd : P'.rank u a1 ≤ 2 * m - 2 := by
    have hua_ne : a1 ≠ u := fun h => by subst h; omega
    have hle := (P'.valid.2.1 u a1 hua_ne).2
    have hneq : P'.rank u a1 ≠ P'.rank u z := fun h => by
      have haz : a1 = z := P'.valid.2.2 u a1 z h
      have := congrArg Fin.val haz; simp [z] at this; omega
    have hrz := hCaseIb u hu1 hu2
    change P'.rank u z = 2 * m - 1 at hrz
    omega
  have ha1_bd : P'.rank a1 u ≤ 2 * m - 2 := by omega
  have hblk_b1_a2 : P'.rank b1 a2 + (m - 1) ≤ P'.rank b1 b2 ∧
      P'.rank a2 b1 + (m - 1) ≤ P'.rank a2 z := by
    apply Classical.byContradiction
    intro hnot
    apply hno
    refine admitsKStable_of_oneAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb f hf_prop
      hf_inj hf_surj u hu1 hu2 (a1, b1) [(b2, a2)]
      (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨ha1, rfl⟩
        · rw [List.mem_singleton.mp hp']; exact ⟨hb2_lt, (m1Partner_involution a2).symm⟩)
      (by
        simp only [pairsVerts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, not_false_eq_true, and_true, List.nodup_nil]
        exact ⟨⟨ha1_b1, hb2_a1.symm, hne1.symm⟩, ⟨hb2_b1_ne.symm, hne2.symm⟩, hb2_a2⟩)
      (some (b1, b2))
      (fun q p hqp => by
        have hqp' := Option.some.inj hqp
        have hq : q = b1 := (congrArg Prod.fst hqp').symm
        have hp' : p = b2 := (congrArg Prod.snd hqp').symm
        rw [hq, hp']; left; simp [internalBridges])
      (fun q p hqp => by
        have hqp' := Option.some.inj hqp
        have hq : q = b1 := (congrArg Prod.fst hqp').symm
        have hp' : p = b2 := (congrArg Prod.snd hqp').symm
        rw [hq, hp']; exact hb1_b2_bd)
      (fun ab hab => by
        simp only [internalBridges, List.mem_singleton] at hab
        rw [hab]
        right
        exact ⟨b1, b2, rfl, Or.inl ⟨rfl, rfl, hb2_b1⟩⟩)
      ha1_bd ?_ ?_ ?_ ?_
    · rintro ⟨h1, _⟩; change P'.rank u a2 + (m - 1) ≤ P'.rank u a1 at h1; omega
    · rintro ⟨h1, _⟩
      change P'.rank a1 z + (m - 1) ≤ P'.rank a1 u at h1
      have hne_az : z ≠ a1 := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
      have hpos := (P'.valid.2.1 a1 z hne_az).1
      omega
    · rintro ⟨h1, _⟩
      change P'.rank a1 a2 + (m - 1) ≤ P'.rank a1 u at h1
      have hpos := (P'.valid.2.1 a1 a2 hne1).1
      omega
    · intro q p hqp
      have hqp' := Option.some.inj hqp
      have hq : q = b1 := (congrArg Prod.fst hqp').symm
      have hp' : p = b2 := (congrArg Prod.snd hqp').symm
      rw [hq, hp']
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨_, h2⟩; change P'.rank b1 u + (m - 1) ≤ P'.rank b1 b2 at h2; omega
      · rintro ⟨h1, _⟩
        change P'.rank a1 b1 + (m - 1) ≤ P'.rank a1 u at h1
        have hpos := (P'.valid.2.1 a1 b1 ha1_b1.symm).1
        omega
      · exact hnot
      · rintro ⟨h1, _⟩
        change P'.rank b1 z + (m - 1) ≤ P'.rank b1 b2 at h1
        omega
  have ha2_z_bd : P'.rank a2 z ≤ 2 * m - 1 := by
    have hne : z ≠ a2 := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
    exact (P'.valid.2.1 a2 z hne).2
  have hb1_a2_le : P'.rank b1 a2 ≤ m - 1 := by omega
  have hb1_b2_ge : m ≤ P'.rank b1 b2 := by
    have hpos := (P'.valid.2.1 b1 a2 hne2).1
    omega
  exact ⟨hb1_a2_le, hblk_b1_a2.1, hb1_b2_ge, hblk_b1_a2.2, by omega⟩

/-- Helper: in any Ultra-Rigid Case Ib CE, `A_u` and `B_u` are disjoint (`a ∉ N_u` for `a ∈ A_u`). -/
theorem even_Au_Bu_disjoint {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (u a : Fin (2 * m)) (hu1 : 2 * t ≤ u.val) (hu2 : u.val < 2 * m - 1)
    (ha : a.val < 2 * t) (hau : P'.rank a u ≤ m - 1) :
    m ≤ P'.rank u a ∧ m ≤ P'.rank (m1Partner a) u := by
  have hua : m ≤ P'.rank u a := by
    apply Classical.byContradiction
    intro hlt
    exact hpiv u a hu1 ha ⟨by omega, hau⟩
  have hg := even_gout_forcing hm ht P' hno hM1 hUH hpiv hCaseIb a u ha hu1 hu2 hau
  exact ⟨hua, by omega⟩

/-- **Breakthrough B Corollary (`even_Bu_independent_in_H`)**:
    In any Ultra-Rigid Case Ib counterexample, for every `u ∈ U₀`, `H_{m-1}[B_u] = ∅`
    (no two distinct vertices `b₁, b₂ ∈ B_u` satisfy `P'.rank b₁ b₂ ≤ m - 1 ∧ P'.rank b₂ b₁ ≤ m - 1`). -/
theorem even_Bu_independent_in_H {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (u b1 b2 : Fin (2 * m)) (hu1 : 2 * t ≤ u.val) (hu2 : u.val < 2 * m - 1)
    (hb1 : b1.val < 2 * t) (hb2 : b2.val < 2 * t)
    (hb1_B : P'.rank (m1Partner b1) u ≤ m - 1)
    (hb2_B : P'.rank (m1Partner b2) u ≤ m - 1)
    (hne : b1 ≠ b2) :
    ¬ (P'.rank b1 b2 ≤ m - 1 ∧ P'.rank b2 b1 ≤ m - 1) := by
  rintro ⟨h12, h21⟩
  let a1 := m1Partner b1
  let a2 := m1Partner b2
  have ha1_lt : a1.val < 2 * t := m1Partner_lt hb1
  have ha2_lt : a2.val < 2 * t := m1Partner_lt hb2
  have hd2 := even_Au_Bu_disjoint hm ht P' hno hM1 hUH hpiv hCaseIb u a2 hu1 hu2 ha2_lt hb2_B
  have ha2_ne_a1 : a2 ≠ a1 := fun h => hne (by
    have := congrArg m1Partner h; dsimp only [a1, a2] at this
    rw [m1Partner_involution b1, m1Partner_involution b2] at this
    exact this.symm)
  have ha2_ne_b1 : a2 ≠ b1 := fun h => by
    have h1 : m1Partner a2 = m1Partner b1 := congrArg m1Partner h
    dsimp only [a2] at h1
    rw [m1Partner_involution b2] at h1
    have h2 : b2 = m1Partner b1 := h1
    have hd2' := hd2.2
    dsimp only [a2] at hd2'
    rw [m1Partner_involution b2, h2] at hd2'
    omega
  have hm1_a1 : m1Partner a1 = b1 := m1Partner_involution b1
  have hm1_a2 : m1Partner a2 = b2 := m1Partner_involution b2
  have hpiv_r2 := even_Au_pivot_r2 hm ht P' hno hM1 hUH hpiv hCaseIb u a1 a2 hu1 hu2 ha1_lt ha2_lt
    hb1_B ha2_ne_a1 (by rw [hm1_a1]; exact ha2_ne_b1)
    hd2.1 (by rw [hm1_a1, hm1_a2]; exact h21)
  have hge_m : m ≤ P'.rank b1 b2 := by
    rw [← hm1_a1, ← hm1_a2]
    exact hpiv_r2.2.2.1
  omega

/-- **Breakthrough B Per-`a₂` Bound (`even_Au_pivot_per_a2_bound`)**:
    For every `u ∈ U₀` and every `a₂ ∈ V₁` (`b₂ := m1Partner a₂`) with `m ≤ P'.rank u a₂`:
    `|(B_u \ {a₂, b₂}) ∩ N^-_{b₂}| ≤ 1 + |(B_u \ {a₂, b₂}) ∩ H_{m-1}(a₂)|`. -/
theorem even_Au_pivot_per_a2_bound {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (u a2 : Fin (2 * m)) (hu1 : 2 * t ≤ u.val) (hu2 : u.val < 2 * m - 1)
    (ha2 : a2.val < 2 * t) (ha2_notN : m ≤ P'.rank u a2) :
    let htV : 2 * t ≤ 2 * m := by omega
    let V1 := v1List4 t htV
    let Bu := V1.filter (fun b => decide (P'.rank (m1Partner b) u ≤ m - 1))
    let b2 := m1Partner a2
    (Bu.filter (fun b1 => decide (b1 ≠ a2 ∧ b1 ≠ b2 ∧ P'.rank b2 b1 ≤ m - 1))).length ≤
    1 + (Bu.filter (fun b1 => decide (b1 ≠ a2 ∧ b1 ≠ b2 ∧
      P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1))).length := by
  intro htV V1 Bu b2
  have hBu_nd : Bu.Nodup := (nodup_v1List4 htV).filter _
  let L := Bu.filter (fun b1 => decide (b1 ≠ a2 ∧ b1 ≠ b2 ∧ P'.rank b2 b1 ≤ m - 1))
  have hL_nd : L.Nodup := hBu_nd.filter _
  have hp := filter_length_partition4 L (fun b1 => decide (P'.rank a2 b1 ≤ m - 1))
  have h1 : (L.filter (fun b1 => decide (P'.rank a2 b1 ≤ m - 1))).length ≤
      (Bu.filter (fun b1 => decide (b1 ≠ a2 ∧ b1 ≠ b2 ∧
        P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1))).length := by
    apply list_nodup_length_le (hL_nd.filter _)
    intro b1 hb1
    simp only [L, Bu, List.mem_filter, decide_eq_true_eq] at hb1 ⊢
    rcases hb1 with ⟨⟨⟨hb1_V, hb1_B⟩, hb1_a2, hb1_b2, hb2_b1⟩, ha2_b1⟩
    have hb1_lt := (mem_v1List4 htV b1).mp hb1_V
    let a1 := m1Partner b1
    have ha1_lt : a1.val < 2 * t := m1Partner_lt hb1_lt
    have hm1_a1 : m1Partner a1 = b1 := m1Partner_involution b1
    have ha2_ne_a1 : a2 ≠ a1 := fun h => hb1_b2 (by
      have := congrArg m1Partner h; dsimp only [a1, b2] at this
      rw [m1Partner_involution b1] at this; exact this.symm)
    have hpiv_r2 := even_Au_pivot_r2 hm ht P' hno hM1 hUH hpiv hCaseIb u a1 a2 hu1 hu2 ha1_lt ha2
      hb1_B ha2_ne_a1 (by rw [hm1_a1]; exact hb1_a2.symm)
      ha2_notN (by rw [hm1_a1]; exact hb2_b1)
    have hb1_a2_r : P'.rank b1 a2 ≤ m - 1 := by
      rw [← hm1_a1]; exact hpiv_r2.1
    exact ⟨⟨hb1_V, hb1_B⟩, hb1_a2, hb1_b2, ha2_b1, hb1_a2_r⟩
  have h2 : (L.filter (fun b1 => !decide (P'.rank a2 b1 ≤ m - 1))).length ≤ 1 := by
    apply inj_list_len_le_range4 (L.filter (fun b1 => !decide (P'.rank a2 b1 ≤ m - 1)))
      (hL_nd.filter _) (P'.rank a2) (fun x _ y _ => P'.valid.2.2 a2 x y) m 1
    intro b1 hb1
    simp only [L, Bu, List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hb1
    rcases hb1 with ⟨⟨⟨hb1_V, hb1_B⟩, hb1_a2, hb1_b2, hb2_b1⟩, hnot_le⟩
    have hb1_lt := (mem_v1List4 htV b1).mp hb1_V
    let a1 := m1Partner b1
    have ha1_lt : a1.val < 2 * t := m1Partner_lt hb1_lt
    have hm1_a1 : m1Partner a1 = b1 := m1Partner_involution b1
    have ha2_ne_a1 : a2 ≠ a1 := fun h => hb1_b2 (by
      have := congrArg m1Partner h; dsimp only [a1, b2] at this
      rw [m1Partner_involution b1] at this; exact this.symm)
    have hpiv_r2 := even_Au_pivot_r2 hm ht P' hno hM1 hUH hpiv hCaseIb u a1 a2 hu1 hu2 ha1_lt ha2
      hb1_B ha2_ne_a1 (by rw [hm1_a1]; exact hb1_a2.symm)
      ha2_notN (by rw [hm1_a1]; exact hb2_b1)
    have hbd : P'.rank a2 b1 ≤ m := by
      rw [← hm1_a1]; exact hpiv_r2.2.2.2.2
    omega
  change L.length ≤ 1 + (Bu.filter (fun b1 => decide (b1 ≠ a2 ∧ b1 ≠ b2 ∧
    P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1))).length
  omega

private theorem sum_erase_add {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ (L : List α) (a : α), a ∈ L → f a + ((L.erase a).map f).sum = (L.map f).sum
  | [], _, ha => by simp at ha
  | x :: xs, a, ha => by
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head]
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (fun h => hxa h.symm)
      have hne : x ≠ a := hxa
      have h_er : (x :: xs).erase a = x :: xs.erase a := by
        rw [List.erase_cons]
        have hb : (x == a) = false := beq_eq_false_iff_ne.mpr hne
        simp [hb]
      rw [h_er]
      simp only [List.map_cons, List.sum_cons]
      have ih := sum_erase_add f xs a ha'
      omega

private theorem mem_erase_of_ne4 {α : Type} [DecidableEq α] :
    ∀ (L : List α) {a x : α}, x ≠ a → x ∈ L → x ∈ L.erase a
  | [], _, _, _, hx => by simp at hx
  | y :: ys, a, x, hne, hx => by
    by_cases hya : y = a
    · subst hya
      have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left hne
      simpa [List.erase_cons_head] using hx'
    · have hb : (y == a) = false := beq_eq_false_iff_ne.mpr hya
      have h_er : (y :: ys).erase a = y :: ys.erase a := by
        rw [List.erase_cons]; simp [hb]
      rw [h_er]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_erase_of_ne4 ys hne hx')

private theorem sum_map_le_of_nodup_sub4 {α : Type} [DecidableEq α] (L1 L2 : List α)
    (h1 : L1.Nodup) (hsub : ∀ x ∈ L1, x ∈ L2) (f : α → Nat) :
    (L1.map f).sum ≤ (L2.map f).sum := by
  induction L1 generalizing L2 with
  | nil => simp
  | cons a as ih =>
    have hnd := List.nodup_cons.mp h1
    have ha2 : a ∈ L2 := hsub a List.mem_cons_self
    have ih' := ih (L2.erase a) hnd.2 (fun x hx =>
      mem_erase_of_ne4 L2 (fun h => hnd.1 (h ▸ hx)) (hsub x (List.mem_cons_of_mem _ hx)))
    have hsum := sum_erase_add f L2 a ha2
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **Breakthrough B Sum Bound (`even_Bu_choose2_bound`)**:
    In any Ultra-Rigid Case Ib counterexample, for every `u ∈ U₀`, letting `k_u = |B_u| = |A_u|`,
    `e_H[A_u, B_u]` be the count of `(a₂, b₁) ∈ A_u × B_u` with `b₁ ≠ m1Partner a₂` and
    `{a₂, b₁} ∈ H_{m-1}`, and `e_0[B_u]` be the count of unordered pairs `{b₁, b₂} ⊆ B_u`
    with `m ≤ P'.rank b₁ b₂ ∧ m ≤ P'.rank b₂ b₁`, we have:
    **`k_u * (k_u - 1) ≤ 2 * (k_u + e_H[A_u, B_u] + e_0[B_u])`**. -/
theorem even_Bu_choose2_bound {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (u : Fin (2 * m)) (hu1 : 2 * t ≤ u.val) (hu2 : u.val < 2 * m - 1) :
    let htV : 2 * t ≤ 2 * m := by omega
    let V1 := v1List4 t htV
    let Au := V1.filter (fun a => decide (P'.rank a u ≤ m - 1))
    let Bu := V1.filter (fun b => decide (P'.rank (m1Partner b) u ≤ m - 1))
    let eH_AB := (Au.map (fun a2 => (Bu.filter (fun b1 =>
      decide (b1 ≠ m1Partner a2 ∧ P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1))).length)).sum
    let e0_B := (Bu.map (fun b1 => (Bu.filter (fun b2 =>
      decide (b1.val < b2.val ∧ m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1))).length)).sum
    Bu.length * (Bu.length - 1) ≤ 2 * (Bu.length + eH_AB + e0_B) := by
  intro htV V1 Au Bu eH_AB e0_B
  have hV1_nd : V1.Nodup := nodup_v1List4 htV
  have hBu_nd : Bu.Nodup := hV1_nd.filter _
  have hAu_nd : Au.Nodup := hV1_nd.filter _
  have hBu_sum : (Bu.map (fun b2 => (Bu.filter (fun b1 => decide (b1 ≠ b2))).length)).sum =
      Bu.length * (Bu.length - 1) := by
    have hconst : (Bu.map (fun b2 => (Bu.filter (fun b1 => decide (b1 ≠ b2))).length)).sum =
        (Bu.map (fun _ => Bu.length - 1)).sum := by
      congr 1; apply List.map_congr_left; intro b2 hb2
      have hp := filter_length_partition4 Bu (fun b1 => decide (b1 ≠ b2))
      have h1 : (Bu.filter (fun b1 => !decide (b1 ≠ b2))).length = 1 := by
        have heq : (Bu.filter (fun b1 => !decide (b1 ≠ b2))).length = ([b2] : List (Fin (2 * m))).length := by
          apply nodup_length_eq_of_mem_iff4 (hBu_nd.filter _) (by simp)
          intro x
          simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
            Classical.not_not, List.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hb2, h⟩⟩
        simpa using heq
      omega
    rw [hconst, sum_map_const4]
  let pairs_lt := (Bu.map (fun b1 => (Bu.filter (fun b2 => decide (b1.val < b2.val))).length)).sum
  have h2lt : 2 * pairs_lt = Bu.length * (Bu.length - 1) := by
    have hs := double_sum_lt_of_symm Bu hBu_nd (fun x y => decide (x ≠ y))
      (fun a _ b _ => by
        by_cases h : a = b
        · subst h; simp
        · have h' : b ≠ a := fun hba => h hba.symm
          simp [h, h'])
      (fun a _ => by simp)
    have hL : pairs_lt = (Bu.map (fun b1 => (Bu.filter (fun b2 =>
        decide (b1.val < b2.val) && decide (b1 ≠ b2))).length)).sum := by
      dsimp only [pairs_lt]
      congr 1; apply List.map_congr_left; intro b1 _
      apply nodup_length_eq_of_mem_iff4 (hBu_nd.filter _) (hBu_nd.filter _)
      intro b2
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨hb, hlt⟩ => ⟨hb, hlt, fun h => by rw [h] at hlt; omega⟩,
        fun ⟨hb, hlt, _⟩ => ⟨hb, hlt⟩⟩
    have hR : (Bu.map (fun a => (Bu.filter (fun b => decide (a ≠ b))).length)).sum =
        (Bu.map (fun b2 => (Bu.filter (fun b1 => decide (b1 ≠ b2))).length)).sum := by
      congr 1; apply List.map_congr_left; intro b2 _
      apply nodup_length_eq_of_mem_iff4 (hBu_nd.filter _) (hBu_nd.filter _)
      intro b1
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨hb, hne⟩ => ⟨hb, hne.symm⟩, fun ⟨hb, hne⟩ => ⟨hb, hne.symm⟩⟩
    rw [hL, hs, hR, hBu_sum]
  let dirB := (Bu.map (fun b2 => (Bu.filter (fun b1 =>
    decide (b1 ≠ b2 ∧ P'.rank b2 b1 ≤ m - 1))).length)).sum
  have hpart_lt : pairs_lt ≤ dirB + e0_B := by
    let p_lt1 := (Bu.map (fun b1 => (Bu.filter (fun b2 =>
      decide (b1.val < b2.val ∧ P'.rank b2 b1 ≤ m - 1))).length)).sum
    let p_lt2 := (Bu.map (fun b1 => (Bu.filter (fun b2 =>
      decide (b1.val < b2.val ∧ P'.rank b1 b2 ≤ m - 1 ∧ m ≤ P'.rank b2 b1))).length)).sum
    have hlt_split : pairs_lt ≤ p_lt1 + p_lt2 + e0_B := by
      dsimp only [pairs_lt, p_lt1, p_lt2, e0_B]
      rw [← sum_map_add4, ← sum_map_add4]
      apply sum_map_le_of_le4
      intro b1 hb1
      have hp1 := filter_length_partition4 (Bu.filter (fun b2 => decide (b1.val < b2.val)))
        (fun b2 => decide (P'.rank b2 b1 ≤ m - 1))
      have hp2 := filter_length_partition4
        ((Bu.filter (fun b2 => decide (b1.val < b2.val))).filter
          (fun b2 => !decide (P'.rank b2 b1 ≤ m - 1)))
        (fun b2 => decide (P'.rank b1 b2 ≤ m - 1))
      have ha1 : ((Bu.filter (fun b2 => decide (b1.val < b2.val))).filter
          (fun b2 => decide (P'.rank b2 b1 ≤ m - 1))).length =
          (Bu.filter (fun b2 => decide (b1.val < b2.val ∧ P'.rank b2 b1 ≤ m - 1))).length := by
        apply nodup_length_eq_of_mem_iff4 ((hBu_nd.filter _).filter _) (hBu_nd.filter _)
        intro b2; simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun ⟨⟨hb, h1⟩, h2⟩ => ⟨hb, h1, h2⟩, fun ⟨hb, h1, h2⟩ => ⟨⟨hb, h1⟩, h2⟩⟩
      have ha2 : (((Bu.filter (fun b2 => decide (b1.val < b2.val))).filter
          (fun b2 => !decide (P'.rank b2 b1 ≤ m - 1))).filter
          (fun b2 => decide (P'.rank b1 b2 ≤ m - 1))).length =
          (Bu.filter (fun b2 => decide (b1.val < b2.val ∧ P'.rank b1 b2 ≤ m - 1 ∧ m ≤ P'.rank b2 b1))).length := by
        apply nodup_length_eq_of_mem_iff4 (((hBu_nd.filter _).filter _).filter _) (hBu_nd.filter _)
        intro b2; simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not]
        exact ⟨fun ⟨⟨⟨hb, h1⟩, h2⟩, h3⟩ => ⟨hb, h1, h3, by omega⟩,
          fun ⟨hb, h1, h3, h2⟩ => ⟨⟨⟨hb, h1⟩, by omega⟩, h3⟩⟩
      have ha3 : (((Bu.filter (fun b2 => decide (b1.val < b2.val))).filter
          (fun b2 => !decide (P'.rank b2 b1 ≤ m - 1))).filter
          (fun b2 => !decide (P'.rank b1 b2 ≤ m - 1))).length =
          (Bu.filter (fun b2 => decide (b1.val < b2.val ∧ m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1))).length := by
        apply nodup_length_eq_of_mem_iff4 (((hBu_nd.filter _).filter _).filter _) (hBu_nd.filter _)
        intro b2; simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not]
        exact ⟨fun ⟨⟨⟨hb, h1⟩, h2⟩, h3⟩ => ⟨hb, h1, by omega, by omega⟩,
          fun ⟨hb, h1, h3, h2⟩ => ⟨⟨⟨hb, h1⟩, by omega⟩, by omega⟩⟩
      omega
    have hdir_sum : p_lt1 + p_lt2 ≤ dirB := by
      have hp1_eq : p_lt1 = (Bu.map (fun b2 => (Bu.filter (fun b1 =>
          decide (b1.val < b2.val ∧ P'.rank b2 b1 ≤ m - 1))).length)).sum := by
        dsimp only [p_lt1]
        rw [sum_map_countP_swap4 Bu Bu (fun b1 b2 => decide (b1.val < b2.val ∧ P'.rank b2 b1 ≤ m - 1))]
      have hp2_eq : p_lt2 ≤ (Bu.map (fun b2 => (Bu.filter (fun b1 =>
          decide (b2.val < b1.val ∧ P'.rank b2 b1 ≤ m - 1))).length)).sum := by
        dsimp only [p_lt2]
        apply sum_map_le_of_le4
        intro b1 _
        apply list_nodup_length_le (hBu_nd.filter _)
        intro b2 hb2
        simp only [List.mem_filter, decide_eq_true_eq] at hb2 ⊢
        exact ⟨hb2.1, hb2.2.1, hb2.2.2.1⟩
      have hjoin : (Bu.map (fun b2 => (Bu.filter (fun b1 =>
          decide (b1.val < b2.val ∧ P'.rank b2 b1 ≤ m - 1))).length)).sum +
          (Bu.map (fun b2 => (Bu.filter (fun b1 =>
          decide (b2.val < b1.val ∧ P'.rank b2 b1 ≤ m - 1))).length)).sum = dirB := by
        dsimp only [dirB]
        rw [← sum_map_add4]
        congr 1; apply List.map_congr_left; intro b2 _
        have hp := filter_length_partition4 (Bu.filter (fun b1 => decide (b1 ≠ b2 ∧ P'.rank b2 b1 ≤ m - 1)))
          (fun b1 => decide (b1.val < b2.val))
        have h1 : ((Bu.filter (fun b1 => decide (b1 ≠ b2 ∧ P'.rank b2 b1 ≤ m - 1))).filter
            (fun b1 => decide (b1.val < b2.val))).length =
            (Bu.filter (fun b1 => decide (b1.val < b2.val ∧ P'.rank b2 b1 ≤ m - 1))).length := by
          apply nodup_length_eq_of_mem_iff4 ((hBu_nd.filter _).filter _) (hBu_nd.filter _)
          intro b1; simp only [List.mem_filter, decide_eq_true_eq]
          exact ⟨fun ⟨⟨hb, _, h2⟩, hlt⟩ => ⟨hb, hlt, h2⟩,
            fun ⟨hb, hlt, h2⟩ => ⟨⟨hb, fun h => by rw [h] at hlt; omega, h2⟩, hlt⟩⟩
        have h2 : ((Bu.filter (fun b1 => decide (b1 ≠ b2 ∧ P'.rank b2 b1 ≤ m - 1))).filter
            (fun b1 => !decide (b1.val < b2.val))).length =
            (Bu.filter (fun b1 => decide (b2.val < b1.val ∧ P'.rank b2 b1 ≤ m - 1))).length := by
          apply nodup_length_eq_of_mem_iff4 ((hBu_nd.filter _).filter _) (hBu_nd.filter _)
          intro b1; simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
            decide_eq_false_iff_not]
          constructor
          · rintro ⟨⟨hb, hne, h2⟩, hnot⟩
            have hnev : b1.val ≠ b2.val := fun h => hne (Fin.ext h)
            exact ⟨hb, by omega, h2⟩
          · rintro ⟨hb, hlt, h2⟩
            exact ⟨⟨hb, fun h => by rw [h] at hlt; omega, h2⟩, by omega⟩
        omega
      omega
    omega
  -- Now bound `dirB ≤ Bu.length + eH_AB` using `even_Au_pivot_per_a2_bound` over `b2 ∈ Bu` (`a2 = m1Partner b2 ∈ Au`)!
  have hdir_ub : dirB ≤ Bu.length + eH_AB := by
    have hBu_map_nd : (Bu.map m1Partner).Nodup := by
      refine nodup_map_on4 hBu_nd ?_
      intro x _ y _ hxy
      rw [← m1Partner_involution x, ← m1Partner_involution y, hxy]
    have hmem_map : ∀ a, a ∈ Bu.map m1Partner ↔ a ∈ Au := by
      intro a
      constructor
      · intro ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        simp only [Bu, List.mem_filter, decide_eq_true_eq] at hb
        have hblt := (mem_v1List4 htV b).mp hb.1
        simp only [Au, List.mem_filter, decide_eq_true_eq]
        exact ⟨(mem_v1List4 htV _).mpr (m1Partner_lt hblt), hb.2⟩
      · intro ha
        simp only [Au, List.mem_filter, decide_eq_true_eq] at ha
        have halt := (mem_v1List4 htV a).mp ha.1
        refine List.mem_map.mpr ⟨m1Partner a, ?_, m1Partner_involution a⟩
        simp only [Bu, List.mem_filter, decide_eq_true_eq]
        rw [m1Partner_involution a]
        exact ⟨(mem_v1List4 htV _).mpr (m1Partner_lt halt), ha.2⟩
    let g_ab (a2 : Fin (2 * m)) : Nat :=
      (Bu.filter (fun b1 => decide (b1 ≠ m1Partner a2 ∧
        P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1))).length
    have heH_perm : (Bu.map (fun b2 => g_ab (m1Partner b2))).sum ≤ eH_AB := by
      have hmap_comp : (Bu.map (fun b2 => g_ab (m1Partner b2))).sum = ((Bu.map m1Partner).map g_ab).sum := by
        clear h2lt hpart_lt hBu_map_nd hmem_map
        induction Bu with
        | nil => simp
        | cons _ _ ih => simp [ih]
      rw [hmap_comp]
      exact sum_map_le_of_nodup_sub4 (Bu.map m1Partner) Au hBu_map_nd (fun a ha => (hmem_map a).mp ha) g_ab
    have hper_b2 : ∀ b2 ∈ Bu,
        (Bu.filter (fun b1 => decide (b1 ≠ b2 ∧ P'.rank b2 b1 ≤ m - 1))).length ≤
        1 + g_ab (m1Partner b2) := by
      intro b2 hb2
      have hb2_i := List.mem_filter.mp hb2
      have hb2_lt := (mem_v1List4 htV b2).mp hb2_i.1
      have ha2_u : P'.rank (m1Partner b2) u ≤ m - 1 := decide_eq_true_eq.mp hb2_i.2
      have ha2_lt : (m1Partner b2).val < 2 * t := m1Partner_lt hb2_lt
      have hd := even_Au_Bu_disjoint hm ht P' hno hM1 hUH hpiv hCaseIb u
        (m1Partner b2) hu1 hu2 ha2_lt ha2_u
      have hpb := even_Au_pivot_per_a2_bound hm ht P' hno hM1 hUH hpiv hCaseIb u (m1Partner b2)
        hu1 hu2 ha2_lt hd.1
      dsimp only at hpb
      rw [m1Partner_involution b2] at hpb
      change (Bu.filter (fun b1 => decide (b1 ≠ m1Partner b2 ∧ b1 ≠ b2 ∧ P'.rank b2 b1 ≤ m - 1))).length ≤
        1 + (Bu.filter (fun b1 => decide (b1 ≠ m1Partner b2 ∧ b1 ≠ b2 ∧
          P'.rank (m1Partner b2) b1 ≤ m - 1 ∧ P'.rank b1 (m1Partner b2) ≤ m - 1))).length at hpb
      have hL_eq : (Bu.filter (fun b1 => decide (b1 ≠ b2 ∧ P'.rank b2 b1 ≤ m - 1))).length =
          (Bu.filter (fun b1 => decide (b1 ≠ m1Partner b2 ∧ b1 ≠ b2 ∧ P'.rank b2 b1 ≤ m - 1))).length := by
        apply nodup_length_eq_of_mem_iff4 (hBu_nd.filter _) (hBu_nd.filter _)
        intro b1
        simp only [List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨hb1, hne, hr⟩
          have hb1_B : P'.rank (m1Partner b1) u ≤ m - 1 := decide_eq_true_eq.mp (List.mem_filter.mp hb1).2
          have hne_a2 : b1 ≠ m1Partner b2 := fun heq => by
            rw [heq, m1Partner_involution b2] at hb1_B
            have hd2 := hd.2
            rw [m1Partner_involution b2] at hd2
            omega
          exact ⟨hb1, hne_a2, hne, hr⟩
        · rintro ⟨hb1, _, hne, hr⟩
          exact ⟨hb1, hne, hr⟩
      have hR_eq : (Bu.filter (fun b1 => decide (b1 ≠ m1Partner b2 ∧ b1 ≠ b2 ∧
          P'.rank (m1Partner b2) b1 ≤ m - 1 ∧ P'.rank b1 (m1Partner b2) ≤ m - 1))).length =
          g_ab (m1Partner b2) := by
        dsimp only [g_ab]
        rw [m1Partner_involution b2]
        apply nodup_length_eq_of_mem_iff4 (hBu_nd.filter _) (hBu_nd.filter _)
        intro b1
        simp only [List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨hb1, _, hne, hr1, hr2⟩
          exact ⟨hb1, hne, hr1, hr2⟩
        · rintro ⟨hb1, hne, hr1, hr2⟩
          have hb1_B : P'.rank (m1Partner b1) u ≤ m - 1 := decide_eq_true_eq.mp (List.mem_filter.mp hb1).2
          have hne_a2 : b1 ≠ m1Partner b2 := fun heq => by
            rw [heq, m1Partner_involution b2] at hb1_B
            have hd2 := hd.2
            rw [m1Partner_involution b2] at hd2
            omega
          exact ⟨hb1, hne_a2, hne, hr1, hr2⟩
      rw [← hL_eq, hR_eq] at hpb
      omega
    have hsum_b2 := sum_map_le_of_le4 Bu
      (fun b2 => (Bu.filter (fun b1 => decide (b1 ≠ b2 ∧ P'.rank b2 b1 ≤ m - 1))).length)
      (fun b2 => 1 + g_ab (m1Partner b2)) hper_b2
    rw [sum_map_add4, sum_map_const4, Nat.mul_one] at hsum_b2
    dsimp only [dirB]
    omega
  omega

end StableRoommates
