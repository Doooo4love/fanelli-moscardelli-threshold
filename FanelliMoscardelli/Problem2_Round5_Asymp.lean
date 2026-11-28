module

public import FanelliMoscardelli.Problem2_Defs
public import FanelliMoscardelli.Problem2_Bounds
public import FanelliMoscardelli.Problem2_Upper_Tutte
public import FanelliMoscardelli.Problem2_Upper
public import FanelliMoscardelli.Problem2_Upper_CaseIb
public import FanelliMoscardelli.Problem2_Upper_UltraIb
public import FanelliMoscardelli.Problem2_Round3
public import FanelliMoscardelli.Problem2_Round3_Asymp
public import FanelliMoscardelli.Problem2_Round4_Forcing
public import FanelliMoscardelli.Problem2_Round4_Asymp
public import FanelliMoscardelli.Problem2_Round5_Bridge

/-!
# Problem 2 Round 5 Asymptotic Closures: Tail-Slot Pressure & `r ≤ 3` `0-Asym` Polynomial Closure

Formalizes in Lean 4 core (`Init` only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`):
1. **`even_tail_slot_pressure`**:
   For `5 ≤ m` and `t ≤ m - 5` in any Ultra-Rigid Case Ib counterexample (`¬ admitsKStable P' (m - 1)`),
   `even_tail_slot_identity` + `K ≤ 2 * t` unconditionally force
   `∃ x ∈ V₁, m + 2 ≤ d_N(x) + d_in(x) + deg_H(x)`.
2. **`even_ultra_ib_r3_zeroAsym_poly`**:
   Unconditional `r ≤ 3` `0-Asym` polynomial contradiction theorem decomposing `V₁` into
   `D ⊔ S₁` (`d_N ≥ 2` vs `d_N ≤ 1`) and `B ⊔ (S₁₁ ⊔ (D \ B))` (`B = M₁(D)`), proving
   `2t + 4t(m - t - 2) ≤ min b₁ b₂ + degH_B_ub` via `even_r3_S11_bound` and `even_zeroAsym_reach_bound`.
3. **`even_ultra_ib_linear_137_200` & `even_ultra_ib_linear_138_200`**:
   Unconditional Ultra-Rigid Case Ib closures for:
   - `96 ≤ m` and `200 * t ≤ 137 * m` (`2t ≤ 1.37m`),
   - `159 ≤ m` and `200 * t ≤ 138 * m` (`2t ≤ 1.38m`),
   using the `1/3` convex combination of `b₁, b₂` and concavity in `s`.
-/

@[expose] public section

namespace StableRoommates

/-! ### 1. List & Sum Helpers -/

def v1List5A {m : Nat} (t : Nat) (ht : 2 * t ≤ 2 * m) : List (Fin (2 * m)) :=
  (List.finRange (2 * t)).map (fun i => ⟨i.val, by omega⟩)

def u0List5A {m : Nat} (t : Nat) : List (Fin (2 * m)) :=
  (List.finRange (2 * m)).filter (fun u => decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1))

private theorem nodup_map_on5A {α β : Type} {f : α → β} {L : List α}
    (hL : L.Nodup) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    constructor
    · rintro ⟨b, hb, hfab⟩
      exact hL.1 (hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfab ▸ hb)
    · exact ih hL.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

private theorem nodup_v1List5A {m t : Nat} (ht : 2 * t ≤ 2 * m) : (v1List5A t ht).Nodup := by
  dsimp only [v1List5A]
  refine nodup_map_on5A (List.nodup_finRange (2 * t)) ?_
  intro a _ b _ h
  exact Fin.ext (by have := congrArg Fin.val h; simpa using this)

private theorem nodup_u0List5A {m t : Nat} : (u0List5A (m := m) t).Nodup :=
  (List.nodup_finRange (2 * m)).filter _

private theorem length_v1List5A {m t : Nat} (ht : 2 * t ≤ 2 * m) : (v1List5A t ht).length = 2 * t := by
  simp [v1List5A]

private theorem mem_v1List5A {m t : Nat} (ht : 2 * t ≤ 2 * m) (x : Fin (2 * m)) :
    x ∈ v1List5A t ht ↔ x.val < 2 * t := by
  dsimp only [v1List5A]
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact i.isLt
  · intro hx
    exact List.mem_map.mpr ⟨⟨x.val, hx⟩, List.mem_finRange _, Fin.ext rfl⟩

private theorem mem_u0List5A {m t : Nat} (u : Fin (2 * m)) :
    u ∈ u0List5A (m := m) t ↔ 2 * t ≤ u.val ∧ u.val < 2 * m - 1 := by
  simp [u0List5A, List.mem_finRange]

private theorem nodup_length_eq_of_mem_iff5A {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length :=
  Nat.le_antisymm
    (list_nodup_length_le h₁ (fun x hx => (hiff x).mp hx))
    (list_nodup_length_le h₂ (fun x hx => (hiff x).mpr hx))

private theorem length_u0List5A {m t : Nat} (_hm : 1 ≤ m) (_ht : 2 * t ≤ 2 * m - 1) :
    (u0List5A (m := m) t).length = 2 * m - 2 * t - 1 := by
  have heq : (u0List5A (m := m) t).length = ((List.finRange (2 * m - 2 * t - 1)).map
      (fun i => (⟨2 * t + i.val, by omega⟩ : Fin (2 * m)))).length := by
    apply nodup_length_eq_of_mem_iff5A nodup_u0List5A
    · apply nodup_map_on5A (List.nodup_finRange _)
      intro a _ b _ hab
      have hval := congrArg Fin.val hab
      simp at hval
      exact Fin.ext (by omega)
    · intro x
      rw [mem_u0List5A, List.mem_map]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨⟨x.val - 2 * t, by omega⟩, List.mem_finRange _, Fin.ext (by simp; omega)⟩
      · rintro ⟨i, _, rfl⟩
        simp; omega
  simpa using heq

private theorem m1Partner_ne_self5A {m : Nat} (x : Fin (2 * m)) : m1Partner x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  by_cases he : x.val % 2 = 0 <;> simp [m1Partner, he] at hv <;> omega

private theorem filter_length_partition5A {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a _ ih =>
    simp only [List.filter_cons]
    cases h : p a <;> simp <;> omega

private theorem sum_map_add5A {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_const5A {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega

private theorem sum_map_le_of_le5A {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have has := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem sum_filter_map_eq5A {α : Type} (l : List α) (p : α → Bool) (g : α → Nat) :
    ((l.filter p).map g).sum = (l.map (fun x => if p x then g x else 0)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    by_cases hp : p a = true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, List.sum_cons, ih]
    · have hf : p a = false := by cases h : p a <;> simp_all
      simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons, ih, Nat.zero_add]

private theorem sum_map_partition5A {α : Type} (l : List α) (p : α → Bool) (g : α → Nat) :
    (l.map g).sum = ((l.filter p).map g).sum + ((l.filter (fun x => !p x)).map g).sum := by
  rw [sum_filter_map_eq5A l p g, sum_filter_map_eq5A l (fun x => !p x) g, ← sum_map_add5A]
  congr 1
  apply List.map_congr_left
  intro x _
  cases p x <;> simp

private theorem sum_map_eq_of_nodup_mem_iff5A {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
      (l₁.map f).sum = (l₂.map f).sum := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hiff
    have hnil : l₂ = [] := by
      cases l₂ with
      | nil => rfl
      | cons b _ => exfalso; exact absurd ((hiff b).mpr List.mem_cons_self) (by simp)
    subst hnil; simp
  | cons a as ih =>
    intro l₂ hnd₁ hnd₂ hiff
    rw [List.nodup_cons] at hnd₁
    have ha₂ : a ∈ l₂ := (hiff a).mp List.mem_cons_self
    have hsum₂ : (l₂.map f).sum = f a + ((l₂.erase a).map f).sum := by
      clear ih hiff hnd₁
      induction l₂ with
      | nil => cases ha₂
      | cons b bs ihb =>
        rw [List.nodup_cons] at hnd₂
        rcases List.mem_cons.mp ha₂ with rfl | hmem
        · simp [List.erase_cons_head]
        · have hne : b ≠ a := fun heq => hnd₂.1 (heq ▸ hmem)
          have hne' : (b == a) = false := by
            cases hb : b == a
            · rfl
            · exact absurd (beq_iff_eq.mp hb) hne
          simp only [List.erase_cons, hne', Bool.false_eq_true, ↓reduceIte, List.map_cons,
            List.sum_cons, ihb hnd₂.2 hmem]
          omega
    rw [List.map_cons, List.sum_cons, hsum₂]
    congr 1
    apply ih hnd₁.2 (hnd₂.erase a)
    intro x
    rw [List.Nodup.mem_erase_iff hnd₂]
    constructor
    · intro hx
      exact ⟨fun h => hnd₁.1 (h ▸ hx), (hiff x).mp (List.mem_cons_of_mem _ hx)⟩
    · rintro ⟨hxne, hx₂⟩
      rcases List.mem_cons.mp ((hiff x).mpr hx₂) with rfl | hxas
      · exact absurd rfl hxne
      · exact hxas

private theorem sum_map_bij5A {α : Type} [DecidableEq α] (l : List α) (f : α → Nat) (g : α → α)
    (hnd : l.Nodup) (hmem : ∀ x ∈ l, g x ∈ l) (hinv : ∀ x ∈ l, g (g x) = x) :
    (l.map (fun x => f (g x))).sum = (l.map f).sum := by
  have heq : (l.map (fun x => f (g x))).sum = ((l.map g).map f).sum := by
    rw [List.map_map]; rfl
  rw [heq]
  apply sum_map_eq_of_nodup_mem_iff5A f
  · apply nodup_map_on5A hnd
    intro a ha b hb hab
    have := congrArg g hab
    rwa [hinv a ha, hinv b hb] at this
  · exact hnd
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hmem y hy
    · intro hx; exact ⟨g x, hmem x hx, hinv x hx⟩

private theorem sum_map_countP_swap5A {α β : Type} (L1 : List α) (L2 : List β) (p : α → β → Bool) :
    (L1.map (fun a => (L2.filter (fun b => p a b)).length)).sum =
    (L2.map (fun b => (L1.filter (fun a => p a b)).length)).sum := by
  induction L1 with
  | nil => simp [sum_map_const5A]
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

private theorem double_sum_lt_of_symm5A {m : Nat} (L : List (Fin (2 * m))) (hnd : L.Nodup)
    (p : Fin (2 * m) → Fin (2 * m) → Bool)
    (hsymm : ∀ a ∈ L, ∀ b ∈ L, p a b = p b a)
    (hirr : ∀ a ∈ L, p a a = false) :
    2 * (L.map (fun a => (L.filter (fun b => decide (a.val < b.val) && p a b)).length)).sum =
      (L.map (fun a => (L.filter (fun b => p a b)).length)).sum := by
  have hpart : ∀ a ∈ L,
      (L.filter (fun b => p a b)).length =
        (L.filter (fun b => decide (a.val < b.val) && p a b)).length +
        (L.filter (fun b => decide (b.val < a.val) && p a b)).length := by
    intro a ha
    have hp := filter_length_partition5A (L.filter (fun b => p a b)) (fun b => decide (a.val < b.val))
    have h1 : ((L.filter (fun b => p a b)).filter (fun b => decide (a.val < b.val))).length =
        (L.filter (fun b => decide (a.val < b.val) && p a b)).length := by
      rw [List.filter_filter]
    have h2 : ((L.filter (fun b => p a b)).filter (fun b => !decide (a.val < b.val))).length =
        (L.filter (fun b => decide (b.val < a.val) && p a b)).length := by
      apply nodup_length_eq_of_mem_iff5A ((hnd.filter _).filter _) (hnd.filter _)
      intro b
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hb, hpab⟩, hge⟩
        have hne : b ≠ a := fun heq => by subst heq; simp [hirr b hb] at hpab
        exact ⟨hb, Nat.lt_of_le_of_ne (Nat.not_lt.mp hge) (fun h => hne (Fin.ext h)), hpab⟩
      · rintro ⟨hb, hlt, hpab⟩
        exact ⟨⟨hb, hpab⟩, by omega⟩
    omega
  have hsum_split : (L.map (fun a => (L.filter (fun b => p a b)).length)).sum =
      (L.map (fun a => (L.filter (fun b => decide (a.val < b.val) && p a b)).length)).sum +
      (L.map (fun a => (L.filter (fun b => decide (b.val < a.val) && p a b)).length)).sum := by
    rw [← sum_map_add5A]
    congr 1; exact List.map_congr_left hpart
  have hswap := sum_map_countP_swap5A L L (fun a b => decide (b.val < a.val) && p a b)
  have hsymm_sum : (L.map (fun b => (L.filter (fun a => decide (b.val < a.val) && p a b)).length)).sum =
      (L.map (fun a => (L.filter (fun b => decide (a.val < b.val) && p a b)).length)).sum := by
    congr 1
    apply List.map_congr_left
    intro b hb
    congr 1
    apply List.filter_congr
    intro a ha
    rw [hsymm a ha b hb]
  omega

private theorem inj_list_len_le_range5A {α : Type} (L : List α) (hnd : L.Nodup)
    (f : α → Nat) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b)
    (lo len : Nat) (hmem : ∀ a ∈ L, lo ≤ f a ∧ f a < lo + len) :
    L.length ≤ len := by
  have hf_nd : (L.map f).Nodup := nodup_map_on5A hnd hinj
  have hsub : ∀ x ∈ L.map f, x ∈ (List.range len).map (fun i => lo + i) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have hbd := hmem a ha
    exact List.mem_map.mpr ⟨f a - lo, List.mem_range.mpr (by omega), by omega⟩
  have hle := list_nodup_length_le hf_nd hsub
  simp only [List.length_map, List.length_range] at hle
  exact hle

private theorem rank_filter_le_len5A {n : Nat} (P : PrefProfile n) (x : Fin n) (k : Nat)
    (hk : k ≤ n - 1) :
    ((List.finRange n).filter (fun y => decide (y ≠ x ∧ P.rank x y ≤ k))).length = k := by
  let S := (List.finRange n).filter (fun y => decide (y ≠ x))
  have hS_nd : S.Nodup := (List.nodup_finRange n).filter _
  have hS_len : S.length = n - 1 := by
    have hp := filter_length_partition5A (List.finRange n) (fun y => decide (y ≠ x))
    have hx_only : ((List.finRange n).filter (fun y => !decide (y ≠ x))).length = 1 := by
      have heq : ((List.finRange n).filter (fun y => !decide (y ≠ x))).length = ([x] : List (Fin n)).length := by
        apply nodup_length_eq_of_mem_iff5A ((List.nodup_finRange n).filter _) (by simp)
        intro y
        simp only [List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
          decide_eq_false_iff_not, Classical.not_not, List.mem_singleton]
      simpa using heq
    have hfr : (List.finRange n).length = n := List.length_finRange
    have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
    dsimp only [S]
    omega
  let p : Fin n → Bool := fun y => decide (P.rank x y ≤ k)
  have hpart := filter_length_partition5A S p
  have hA_eq : S.filter p = (List.finRange n).filter (fun y => decide (y ≠ x ∧ P.rank x y ≤ k)) := by
    dsimp only [S, p]
    rw [List.filter_filter]
    congr 1; funext y
    cases h1 : decide (y ≠ x) <;> cases h2 : decide (P.rank x y ≤ k) <;> simp_all
  have hA_le : (S.filter p).length ≤ k := by
    apply inj_list_len_le_range5A (S.filter p) (hS_nd.filter p) (P.rank x)
      (fun a _ b _ => P.valid.2.2 x a b) 1 k
    intro a ha
    have ha' := List.mem_filter.mp ha
    have hax : a ≠ x := by simpa [S] using (List.mem_filter.mp ha'.1).2
    have hle : P.rank x a ≤ k := by simpa [p] using ha'.2
    have hpos := (P.valid.2.1 x a hax).1
    omega
  have hB_le : (S.filter (fun y => !p y)).length ≤ n - 1 - k := by
    apply inj_list_len_le_range5A (S.filter (fun y => !p y)) (hS_nd.filter _) (P.rank x)
      (fun a _ b _ => P.valid.2.2 x a b) (k + 1) (n - 1 - k)
    intro a ha
    have ha' := List.mem_filter.mp ha
    have hax : a ≠ x := by simpa [S] using (List.mem_filter.mp ha'.1).2
    have hgt : ¬ P.rank x a ≤ k := by simpa [p] using ha'.2
    have hbd := (P.valid.2.1 x a hax).2
    omega
  rw [← hA_eq]
  omega

/-! ### 2. Tail-Slot Pressure (`even_tail_slot_pressure`) -/

/-- **Tail-Slot Pressure (`even_tail_slot_pressure`)**:
    In any Ultra-Rigid Case Ib counterexample with `5 ≤ m` and `t ≤ m - 5`,
    `even_tail_slot_identity` + `K ≤ 2 * t` (`even_Ua_card_le_one`) unconditionally force
    `∃ x ∈ V₁, m + 2 ≤ d_N(x) + d_in(x) + deg_H(x)`. -/
theorem even_tail_slot_pressure {m t : Nat} (hm : 5 ≤ m) (ht : t ≤ m - 5)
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
    let V1 := (List.finRange (2 * t)).map (fun i => (⟨i.val, by omega⟩ : Fin (2 * m)))
    let dN (x : Fin (2 * m)) := ((List.finRange (2 * m)).filter (fun u =>
      decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u x ≤ m - 1))).length
    let d_in (x : Fin (2 * m)) := (V1.filter (fun y =>
      decide (y ≠ x ∧ P'.rank y x ≤ m - 1 ∧ m ≤ P'.rank x y))).length
    let degH (x : Fin (2 * m)) := (V1.filter (fun y =>
      decide (y ≠ x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length
    ∃ x ∈ V1, m + 2 ≤ dN x + d_in x + degH x := by
  intro htV V1 dN d_in degH
  have hid := even_tail_slot_identity (by omega) (by omega) P' hno hM1 hUH hpiv hCaseIb
  dsimp only at hid
  let K := (V1.map (fun x => ((List.finRange (2 * m)).filter (fun u =>
    decide (2 * t ≤ u.val ∧ P'.rank x u ≤ m - 1))).length)).sum
  have hK_le : K ≤ 2 * t := by
    have hper : ∀ x ∈ V1, ((List.finRange (2 * m)).filter (fun u =>
        decide (2 * t ≤ u.val ∧ P'.rank x u ≤ m - 1))).length ≤ 1 := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact even_Ua_card_le_one (by omega) (by omega) P' hno hM1 hUH hpiv hCaseIb ⟨i.val, by omega⟩ i.isLt
    have hsum := sum_map_le_of_le5A V1 (fun x => ((List.finRange (2 * m)).filter (fun u =>
      decide (2 * t ≤ u.val ∧ P'.rank x u ≤ m - 1))).length) (fun _ => 1) hper
    have hlen : V1.length = 2 * t := by simp [V1]
    rw [sum_map_const5A, hlen, Nat.mul_one] at hsum
    exact hsum
  apply Classical.byContradiction
  intro hnone
  have hle : ∀ x ∈ V1, dN x + d_in x + degH x ≤ m + 1 := by
    intro x hx
    apply Classical.byContradiction
    intro hgt
    exact hnone ⟨x, hx, by omega⟩
  have hsum_le := sum_map_le_of_le5A V1 (fun x => dN x + d_in x + degH x) (fun _ => m + 1) hle
  have hlen : V1.length = 2 * t := by simp [V1]
  rw [sum_map_const5A, hlen] at hsum_le
  have hid' : 2 * t * (m - 1) + (2 * m - 2 * t - 1) * (m - 2) ≤
      (V1.map (fun x => dN x + d_in x + degH x)).sum + K := by
    have hV1_eq : v1List5 t htV = V1 := rfl
    have hdN_eq : ∀ x, ((u0List5 (m := m) t).filter (fun u => decide (P'.rank u x ≤ m - 1))).length = dN x := by
      intro x
      apply nodup_length_eq_of_mem_iff5A ((List.nodup_finRange _).filter _ |>.filter _) ((List.nodup_finRange _).filter _)
      intro u
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    have hKu_eq : ∀ x, ((u0List5 (m := m) t).filter (fun u => decide (P'.rank x u ≤ m - 1))).length =
        ((List.finRange (2 * m)).filter (fun u => decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank x u ≤ m - 1))).length := by
      intro x
      apply nodup_length_eq_of_mem_iff5A ((List.nodup_finRange _).filter _ |>.filter _) ((List.nodup_finRange _).filter _)
      intro u
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    have hKu_le : ∀ x ∈ V1,
        ((List.finRange (2 * m)).filter (fun u => decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank x u ≤ m - 1))).length ≤
        ((List.finRange (2 * m)).filter (fun u => decide (2 * t ≤ u.val ∧ P'.rank x u ≤ m - 1))).length := by
      intro x _
      apply list_nodup_length_le ((List.nodup_finRange _).filter _)
      intro u hu
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hu ⊢
      exact ⟨hu.1, hu.2.2⟩
    have h1 : (V1.map (fun x => (u0List5 (m := m) t |>.filter (fun u => decide (P'.rank u x ≤ m - 1))).length +
          d_in x + degH x)).sum = (V1.map (fun x => dN x + d_in x + degH x)).sum := by
      congr 1; exact List.map_congr_left (fun x _ => by rw [hdN_eq x])
    have h2 : (V1.map (fun a => ((u0List5 (m := m) t).filter (fun u => decide (P'.rank a u ≤ m - 1))).length)).sum ≤ K := by
      dsimp only [K]
      rw [show (V1.map (fun a => ((u0List5 (m := m) t).filter (fun u => decide (P'.rank a u ≤ m - 1))).length)).sum =
          (V1.map (fun x => ((List.finRange (2 * m)).filter (fun u =>
            decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank x u ≤ m - 1))).length)).sum from
        by congr 1; exact List.map_congr_left (fun x _ => hKu_eq x)]
      exact sum_map_le_of_le5A V1 _ _ hKu_le
    change (V1.map (fun x => (u0List5 (m := m) t |>.filter (fun u => decide (P'.rank u x ≤ m - 1))).length +
        d_in x + degH x)).sum +
        (V1.map (fun a => ((u0List5 (m := m) t).filter (fun u => decide (P'.rank a u ≤ m - 1))).length)).sum =
        2 * t * (m - 1) + (2 * m - 2 * t - 1) * (m - 2) at hid
    omega
  have h9 : 9 ≤ 2 * m - 2 * t - 1 := by omega
  have hmul_lb : 9 * (m - 2) ≤ (2 * m - 2 * t - 1) * (m - 2) :=
    Nat.mul_le_mul_right (m - 2) h9
  have h6t : 2 * t * (m + 1) + 2 * t = 2 * t * (m - 1) + 6 * t := by
    have hm1 : m + 1 = (m - 1) + 2 := by omega
    rw [hm1, Nat.mul_add]
    omega
  omega

/-! ### 3. Theorem 5A-3: Exact `r ≤ 3` `0-Asym` Polynomial Bound (`even_ultra_ib_r3_zeroAsym_poly`) -/

private theorem pair_degH_sum_ge5A {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    let V1 := v1List5A t htV
    let degH (x : Fin (2 * m)) :=
      (V1.filter (fun y => decide (y ≠ x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length
    2 * t + 4 * t * (m - t - 2) ≤ (V1.map degH).sum := by
  intro htV V1 degH
  have hm_pair : ∀ x ∈ V1,
      P'.rank x (m1Partner x) ≤ m - 1 ∧ P'.rank (m1Partner x) x ≤ m - 1 := by
    intro x hx
    have hx_lt := (mem_v1List5A htV x).mp hx
    let i := x.val / 2
    have hi : i < t := Nat.div_lt_of_lt_mul (by omega)
    have hpair := hM1 i hi
    by_cases he : x.val % 2 = 0
    · have hx_eq : x = ⟨2 * i, by omega⟩ := Fin.ext (by simp [i]; omega)
      have hm_eq : m1Partner x = ⟨2 * i + 1, by omega⟩ := Fin.ext (by simp [m1Partner, he, i]; omega)
      have hr1 : P'.rank x (m1Partner x) = P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ := by
        congr 1
      have hr2 : P'.rank (m1Partner x) x = P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ := by
        congr 1
      rw [hr1, hr2]; exact hpair
    · have hx_eq : x = ⟨2 * i + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
      have hm_eq : m1Partner x = ⟨2 * i, by omega⟩ := Fin.ext (by simp [m1Partner, he, i]; omega)
      have hr1 : P'.rank x (m1Partner x) = P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ := by
        congr 1
      have hr2 : P'.rank (m1Partner x) x = P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ := by
        congr 1
      rw [hr1, hr2]; exact ⟨hpair.2, hpair.1⟩
  have hsplit : ∀ x ∈ V1,
      degH x = 1 + (V1.filter (fun y => decide (y ≠ x ∧ y ≠ m1Partner x ∧
        P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length := by
    intro x hx
    have hx_lt := (mem_v1List5A htV x).mp hx
    have hm_lt := m1Partner_lt hx_lt
    have hm_p := hm_pair x hx
    let Hx := V1.filter (fun y => decide (y ≠ x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))
    let S_noM1 := V1.filter (fun y => decide (y ≠ x ∧ y ≠ m1Partner x ∧
      P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))
    have hnd_Hx : Hx.Nodup := (nodup_v1List5A htV).filter _
    have hnd_Sn : S_noM1.Nodup := (nodup_v1List5A htV).filter _
    have hm_not_Sn : m1Partner x ∉ S_noM1 := by
      intro hmem
      have hf := (List.mem_filter.mp hmem).2
      simp only [decide_eq_true_eq] at hf
      exact hf.2.1 rfl
    have heq : Hx.length = (m1Partner x :: S_noM1).length := by
      apply nodup_length_eq_of_mem_iff5A hnd_Hx (List.nodup_cons.mpr ⟨hm_not_Sn, hnd_Sn⟩)
      intro y
      rw [List.mem_cons]
      simp only [Hx, S_noM1, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨hy, h1, h2, h3⟩
        by_cases hyM : y = m1Partner x
        · exact Or.inl hyM
        · exact Or.inr ⟨hy, h1, hyM, h2, h3⟩
      · rintro (rfl | ⟨hy, h1, _, h2, h3⟩)
        · exact ⟨(mem_v1List5A htV _).mpr hm_lt, m1Partner_ne_self5A x, hm_p.1, hm_p.2⟩
        · exact ⟨hy, h1, h2, h3⟩
    rw [List.length_cons] at heq
    dsimp only [Hx, S_noM1, degH] at heq ⊢
    omega
  have hsum_split : (V1.map degH).sum = 2 * t +
      (V1.map (fun x => (V1.filter (fun y => decide (y ≠ x ∧ y ≠ m1Partner x ∧
        P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length)).sum := by
    have h1 := List.map_congr_left hsplit
    change (V1.map degH).sum = _
    rw [h1, sum_map_add5A, sum_map_const5A, length_v1List5A htV, Nat.mul_one]
  have h2eH : (V1.map (fun x => (V1.filter (fun y => decide (y ≠ x ∧ y ≠ m1Partner x ∧
      P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length)).sum =
      2 * (V1.map (fun a => (V1.filter (fun b =>
        decide (a.val < b.val) &&
        decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length)).sum := by
    symm
    apply double_sum_lt_of_symm5A V1 (nodup_v1List5A htV)
      (fun a b => decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))
    · intro a _ b _
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
        exact ⟨h1.symm, fun h => h2 (by rw [h, m1Partner_involution]), h4, h3⟩
    · intro a _; simp
  have hlb := even_master_edge_lower_bound hm ht P' hno hM1 hUH hpiv hCaseIb
  dsimp only at hlb
  have hle_eH : 2 * t * (m - t - 2) ≤ (V1.map (fun a => (V1.filter (fun b =>
      decide (a.val < b.val) &&
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length)).sum :=
    Nat.le_trans (Nat.le_add_left _ _) hlb
  have hmul4 : 4 * t * (m - t - 2) = 2 * (2 * t * (m - t - 2)) := by
    have h42 : 4 * t = 2 * (2 * t) := by omega
    rw [h42, Nat.mul_assoc]
  omega

private theorem degH_B_node_bound5A {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (b : Fin (2 * m)) (hb : b.val < 2 * t)
    (hdN : 2 ≤ ((List.finRange (2 * m)).filter (fun u =>
      decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u (m1Partner b) ≤ m - 1))).length) :
    let htV : 2 * t ≤ 2 * m := by omega
    let V1 := v1List5A t htV
    let degH_b := (V1.filter (fun y =>
      decide (y ≠ b ∧ P'.rank b y ≤ m - 1 ∧ P'.rank y b ≤ m - 1))).length
    let dNv := ((List.finRange (2 * m)).filter (fun u =>
      decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u (m1Partner b) ≤ m - 1))).length
    degH_b ≤ m + 1 - dNv := by
  intro htV V1 degH_b dNv
  let v := m1Partner b
  have hv_lt : v.val < 2 * t := m1Partner_lt hb
  have hmv : m1Partner v = b := m1Partner_involution b
  let Hb := V1.filter (fun y => decide (y ≠ b ∧ P'.rank b y ≤ m - 1 ∧ P'.rank y b ≤ m - 1))
  have hHb_nd : Hb.Nodup := (nodup_v1List5A htV).filter _
  let R := Hb.map m1Partner
  have hR_nd : R.Nodup := by
    apply nodup_map_on5A hHb_nd
    intro x _ y _ hxy
    have := congrArg m1Partner hxy
    rwa [m1Partner_involution x, m1Partner_involution y] at this
  have hR_reach : ∀ w ∈ R, ∃ p0 ps, IsZeroAsymAltPath P' t v w p0 ps := by
    intro w hw
    obtain ⟨y, hy_mem, rfl⟩ := List.mem_map.mp hw
    have hy_f := List.mem_filter.mp hy_mem
    have hy_lt : y.val < 2 * t := (mem_v1List5A htV y).mp hy_f.1
    have hy_prop := decide_eq_true_eq.mp hy_f.2
    by_cases hyv : y = v
    · rw [hyv, hmv]
      have hv_nb : v ≠ b := fun h => m1Partner_ne_self5A v (hmv.trans h.symm)
      refine ⟨(v, b), [], rfl, rfl, ?_, ?_, fun ab hab => by cases hab⟩
      · intro p hp
        have hpe := List.mem_singleton.mp hp
        subst hpe
        exact ⟨hv_lt, hmv.symm⟩
      · simp only [pairsVerts, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
          not_false_eq_true, List.nodup_nil, and_true]
        exact hv_nb
    · have hmy_nv : m1Partner y ≠ v := fun h => hy_prop.1 (by
        have := congrArg m1Partner h
        rwa [m1Partner_involution y, hmv] at this)
      have hmy_nb : m1Partner y ≠ b := fun h => hyv (by
        have := congrArg m1Partner h
        have hmb : m1Partner b = v := rfl
        rwa [m1Partner_involution y, hmb] at this)
      have hv_nb : v ≠ b := fun h => m1Partner_ne_self5A v (hmv.trans h.symm)
      refine ⟨(v, b), [(y, m1Partner y)], rfl, by simp [lastW], ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with hpe | hp1
        · subst hpe; exact ⟨hv_lt, hmv.symm⟩
        · have hpe := List.mem_singleton.mp hp1
          subst hpe; exact ⟨hy_lt, rfl⟩
      · simp only [pairsVerts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hv_nb, Ne.symm hyv, hmy_nv.symm⟩,
          ⟨hy_prop.1.symm, hmy_nb.symm⟩, (m1Partner_ne_self5A y).symm⟩
      · intro ab hab
        simp only [internalBridges, List.mem_singleton] at hab
        subst hab; exact hy_prop.2
  have hR_bd := even_zeroAsym_reach_bound hm ht P' hno hM1 hUH hpiv hCaseIb v hv_lt hdN R hR_nd hR_reach
  dsimp only [R] at hR_bd
  rw [List.length_map] at hR_bd
  exact hR_bd

private theorem sum_dN_eq5A {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    let V1 := v1List5A t htV
    let dN (v : Fin (2 * m)) := ((List.finRange (2 * m)).filter (fun u =>
      decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u v ≤ m - 1))).length
    (V1.map dN).sum = (2 * m - 2 * t - 1) * (m - 2) := by
  intro htV V1 dN
  obtain ⟨f, hf_prop, _, hf_surj⟩ :=
    caseIb_rank1_bijection5 hm ht P' hno hM1 hUH hpiv hCaseIb
  let U0 := u0List5A (m := m) t
  have hdN_eq : ∀ v : Fin (2 * m), dN v = (U0.filter (fun u => decide (P'.rank u v ≤ m - 1))).length := by
    intro v
    apply nodup_length_eq_of_mem_iff5A ((List.nodup_finRange _).filter _) (nodup_u0List5A.filter _)
    intro u
    simp only [List.mem_filter, List.mem_finRange, true_and, mem_u0List5A, decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
  have hmap_eq : (V1.map dN).sum =
      (V1.map (fun v => (U0.filter (fun u => decide (P'.rank u v ≤ m - 1))).length)).sum := by
    congr 1; exact List.map_congr_left (fun v _ => hdN_eq v)
  rw [hmap_eq, sum_map_countP_swap5A V1 U0 (fun v u => decide (P'.rank u v ≤ m - 1))]
  have hper_u : ∀ u ∈ U0, (V1.filter (fun v => decide (P'.rank u v ≤ m - 1))).length = m - 2 := by
    intro u hu
    have hu_i := (mem_u0List5A u).mp hu
    obtain ⟨u_pre, hup1, hup2, hup_f⟩ := hf_surj u hu_i.1 hu_i.2
    have hup_prop := hf_prop u_pre hup1 hup2
    rw [hup_f] at hup_prop
    have hall : ((List.finRange (2 * m)).filter (fun x => decide (x ≠ u ∧ P'.rank u x ≤ m - 1))).length = m - 1 :=
      rank_filter_le_len5A P' u (m - 1) (by omega)
    let all := (List.finRange (2 * m)).filter (fun x => decide (x ≠ u ∧ P'.rank u x ≤ m - 1))
    let Av1 := V1.filter (fun x => decide (P'.rank u x ≤ m - 1))
    have heq : all.length = (u_pre :: Av1).length := by
      apply nodup_length_eq_of_mem_iff5A ((List.nodup_finRange _).filter _)
      · refine List.nodup_cons.mpr ⟨fun hmem => ?_, (nodup_v1List5A htV).filter _⟩
        have hm' := (mem_v1List5A htV u_pre).mp (List.mem_filter.mp hmem).1
        omega
      · intro x
        rw [List.mem_cons]
        simp only [Av1, V1, List.mem_filter, List.mem_finRange, true_and, mem_v1List5A, decide_eq_true_eq]
        constructor
        · rintro ⟨hx_ne, hx_rk⟩
          by_cases hx_lt : x.val < 2 * t
          · exact Or.inr ⟨hx_lt, hx_rk⟩
          · by_cases hxz : x.val = 2 * m - 1
            · exfalso
              have hxe : x = ⟨2 * m - 1, by omega⟩ := Fin.ext hxz
              rw [hxe, hCaseIb u hu_i.1 hu_i.2] at hx_rk
              omega
            · left
              apply Classical.byContradiction
              intro hne
              have hx_ge := hup_prop.2.2.2.2.2.2 x (by omega) (by omega) hne hx_ne
              omega
        · rintro (rfl | ⟨hx_lt, hx_rk⟩)
          · exact ⟨hup_prop.2.2.1.symm, by rw [hup_prop.2.2.2.2.2.1]; omega⟩
          · exact ⟨fun h => by subst h; omega, hx_rk⟩
    rw [List.length_cons] at heq
    dsimp only [all, Av1] at heq
    rw [hall] at heq
    omega
  have hsum : (U0.map (fun u => (V1.filter (fun v => decide (P'.rank u v ≤ m - 1))).length)).sum =
      (U0.map (fun _ => m - 2)).sum := by
    congr 1; exact List.map_congr_left hper_u
  rw [hsum, sum_map_const5A, length_u0List5A (by omega) (by omega)]

/-- **Theorem 5A-3 (`even_ultra_ib_r3_zeroAsym_poly`)**:
    Exact `r ≤ 3` `0-Asym` polynomial contradiction bound on Ultra-Rigid Case Ib (`3 ≤ m`, `t ≤ m - 2`).
    If `P'` admits no `(m - 1)`-stable matching, then there exist `s, k₁, p₁, p₂ : Nat` satisfying the
    exact degree-sum and `(B, S₁₁, D \ B)` partition inequalities. -/
theorem even_ultra_ib_r3_zeroAsym_poly {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    ∃ s k1 p1 p2 : Nat,
      s ≤ 2 * t ∧
      2 * k1 ≤ s ∧
      s - 2 * k1 ≤ 2 * t - s ∧
      p1 + p2 ≤ k1 ∧
      (2 * m - 2 * t - 1) * (m - 2) - s ≤ (2 * t - s) * (m - 1) ∧
      (2 * m - 2 * t - 1) * (m - 2) - s ≤ (2 * t - s) * (2 * m - 2 * t - 1) ∧
      (let d_len := 2 * t - s
       let dN_D_lb := (2 * m - 2 * t - 1) * (m - 2) - s
       let degH_B_ub := d_len * (m + 1) - dN_D_lb
       let k1D := s - 2 * k1
       let p0 := k1 - p1 - p2
       let b1 := s * (s - 1) + min degH_B_ub ((p1 + 2 * p2 + k1D) * d_len)
       let b2 := 2 * p0 * (s - 1) + p1 * ((m - 1) + (s - 1) + d_len) + 2 * p2 * m + k1D * (m - 1)
       2 * t + 4 * t * (m - t - 2) ≤ min b1 b2 + degH_B_ub) := by
  let htV : 2 * t ≤ 2 * m := by omega
  let V1 := v1List5A t htV
  have hV1_nd : V1.Nodup := nodup_v1List5A htV
  have hV1_len : V1.length = 2 * t := length_v1List5A htV
  let dN (x : Fin (2 * m)) := ((List.finRange (2 * m)).filter (fun u =>
    decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u x ≤ m - 1))).length
  let degH (x : Fin (2 * m)) := (V1.filter (fun y =>
    decide (y ≠ x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length
  let isS1 (x : Fin (2 * m)) : Bool := decide (dN x ≤ 1)
  let S1 := V1.filter isS1
  let D := V1.filter (fun x => !isS1 x)
  let isB (x : Fin (2 * m)) : Bool := decide (2 ≤ dN (m1Partner x))
  let B := V1.filter isB
  let NB := V1.filter (fun x => !isB x)
  let s := S1.length
  let d_len := D.length
  have hpart_SD : s + d_len = 2 * t := by
    simpa [s, d_len, S1, D, hV1_len] using filter_length_partition5A V1 isS1
  have hd_len_eq : d_len = 2 * t - s := by omega
  -- B has the same length as D via involution m1Partner
  have hB_eq_D : B.length = d_len := by
    have hdm : (D.map m1Partner).length = d_len := List.length_map _
    rw [← hdm]
    apply nodup_length_eq_of_mem_iff5A (hV1_nd.filter _)
    · apply nodup_map_on5A (hV1_nd.filter _)
      intro a _ b _ h
      have := congrArg m1Partner h
      rwa [m1Partner_involution a, m1Partner_involution b] at this
    · intro x
      rw [List.mem_map]
      simp only [D, V1, List.mem_filter, mem_v1List5A, isB, isS1, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_le]
      constructor
      · rintro ⟨hx_lt, hge⟩
        exact ⟨m1Partner x, ⟨m1Partner_lt hx_lt, hge⟩, m1Partner_involution x⟩
      · rintro ⟨y, ⟨hy_lt, hy_ge⟩, rfl⟩
        exact ⟨m1Partner_lt hy_lt, by rw [m1Partner_involution y]; exact hy_ge⟩
  have hNB_len : NB.length = s := by
    have hp := filter_length_partition5A V1 isB
    dsimp only [B, NB] at hp hB_eq_D ⊢
    omega
  -- Global sum of dN
  have hsum_dN : (V1.map dN).sum = (2 * m - 2 * t - 1) * (m - 2) :=
    sum_dN_eq5A hm ht P' hno hM1 hUH hpiv hCaseIb
  have hsplit_dN : (V1.map dN).sum = (S1.map dN).sum + (D.map dN).sum :=
    sum_map_partition5A V1 isS1 dN
  have hS1_dN : (S1.map dN).sum ≤ s := by
    have hper : ∀ x ∈ S1, dN x ≤ 1 := fun x hx =>
      decide_eq_true_eq.mp (List.mem_filter.mp hx).2
    simpa [sum_map_const5A, s] using sum_map_le_of_le5A S1 dN (fun _ => 1) hper
  have hD_dN_lb : (2 * m - 2 * t - 1) * (m - 2) - s ≤ (D.map dN).sum := by omega
  have hdN_D_per : ∀ v ∈ D, dN v ≤ m - 1 ∧ dN v ≤ 2 * m - 2 * t - 1 := by
    intro v hv
    have hv_f := List.mem_filter.mp hv
    have hv_lt := (mem_v1List5A htV v).mp hv_f.1
    have hv_ge : 2 ≤ dN v := by
      have : isS1 v = false := Bool.not_eq_true' _ ▸ hv_f.2
      simp only [isS1, decide_eq_false_iff_not, Nat.not_le] at this
      exact this
    have hle1 : dN v ≤ m - 1 := by
      have hv_pos : 1 ≤ ((List.finRange (2 * m)).filter (fun u =>
          decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u v ≤ m - 1))).length := by
        change 1 ≤ dN v; omega
      exact (even_dual_sided_rank_slot hm ht P' hno hM1 hUH hpiv hCaseIb v hv_lt hv_pos).1
    have hle2 : dN v ≤ 2 * m - 2 * t - 1 := by
      have hsub : dN v ≤ (u0List5A (m := m) t).length := by
        apply list_nodup_length_le ((List.nodup_finRange (2 * m)).filter _)
        intro u hu
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, mem_u0List5A] at hu ⊢
        exact ⟨hu.1, hu.2.1⟩
      rwa [length_u0List5A (by omega) (by omega)] at hsub
    exact ⟨hle1, hle2⟩
  have hD_dN_ub1 : (D.map dN).sum ≤ (2 * t - s) * (m - 1) := by
    rw [← hd_len_eq, ← sum_map_const5A D (m - 1)]
    exact sum_map_le_of_le5A D dN (fun _ => m - 1) (fun v hv => (hdN_D_per v hv).1)
  have hD_dN_ub2 : (D.map dN).sum ≤ (2 * t - s) * (2 * m - 2 * t - 1) := by
    rw [← hd_len_eq, ← sum_map_const5A D (2 * m - 2 * t - 1)]
    exact sum_map_le_of_le5A D dN (fun _ => 2 * m - 2 * t - 1) (fun v hv => (hdN_D_per v hv).2)
  have hdN_D_le_m1 : (2 * m - 2 * t - 1) * (m - 2) - s ≤ (2 * t - s) * (m - 1) :=
    Nat.le_trans hD_dN_lb hD_dN_ub1
  have hdN_D_le_U0 : (2 * m - 2 * t - 1) * (m - 2) - s ≤ (2 * t - s) * (2 * m - 2 * t - 1) :=
    Nat.le_trans hD_dN_lb hD_dN_ub2
  -- Bound sum_{b ∈ B} degH b
  have hB_per : ∀ b ∈ B, degH b ≤ m + 1 - dN (m1Partner b) := by
    intro b hb
    have hb_f := List.mem_filter.mp hb
    have hb_lt := (mem_v1List5A htV b).mp hb_f.1
    have hdN_mb := decide_eq_true_eq.mp hb_f.2
    exact degH_B_node_bound5A hm ht P' hno hM1 hUH hpiv hCaseIb b hb_lt hdN_mb
  have hB_sum_ub : (B.map degH).sum ≤ (2 * t - s) * (m + 1) - ((2 * m - 2 * t - 1) * (m - 2) - s) := by
    have h1 := sum_map_le_of_le5A B degH (fun b => m + 1 - dN (m1Partner b)) hB_per
    -- Note dN (m1Partner b) ≤ m - 1 ≤ m + 1 for every b ∈ B, so ∑ (m + 1 - dN(m1Partner b)) + ∑ dN(m1Partner b) = |B|*(m+1)
    have hadd : ∀ b ∈ B, (m + 1 - dN (m1Partner b)) + dN (m1Partner b) = m + 1 := by
      intro b hb
      have hb_f := List.mem_filter.mp hb
      have hm_in_D : m1Partner b ∈ D := by
        refine List.mem_filter.mpr ⟨(mem_v1List5A htV _).mpr (m1Partner_lt ((mem_v1List5A htV b).mp hb_f.1)), ?_⟩
        simp only [isS1, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le]
        exact decide_eq_true_eq.mp hb_f.2
      have hle := (hdN_D_per _ hm_in_D).1
      omega
    have hsum_add : (B.map (fun b => m + 1 - dN (m1Partner b))).sum +
        (B.map (fun b => dN (m1Partner b))).sum = d_len * (m + 1) := by
      rw [← sum_map_add5A]
      have hconst := List.map_congr_left hadd
      rw [hconst, sum_map_const5A, hB_eq_D]
    have hB_dN_eq_D : (B.map (fun b => dN (m1Partner b))).sum = (D.map dN).sum := by
      have hcomp : (B.map (fun b => dN (m1Partner b))).sum = ((B.map m1Partner).map dN).sum := by
        rw [List.map_map]; rfl
      rw [hcomp]
      apply sum_map_eq_of_nodup_mem_iff5A dN
      · apply nodup_map_on5A (hV1_nd.filter _)
        intro x _ y _ hxy
        have := congrArg m1Partner hxy
        rwa [m1Partner_involution x, m1Partner_involution y] at this
      · exact hV1_nd.filter _
      · intro v
        rw [List.mem_map]
        simp only [B, D, V1, List.mem_filter, mem_v1List5A, isB, isS1, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_le]
        constructor
        · rintro ⟨b, ⟨hb_lt, hge⟩, rfl⟩
          exact ⟨m1Partner_lt hb_lt, hge⟩
        · rintro ⟨hv_lt, hge⟩
          exact ⟨m1Partner v, ⟨m1Partner_lt hv_lt, by rw [m1Partner_involution v]; exact hge⟩,
            m1Partner_involution v⟩
    have h1' : (B.map (fun b => m + 1 - dN (m1Partner b))).sum + (D.map dN).sum = (2 * t - s) * (m + 1) := by
      rw [← hB_dN_eq_D, ← hd_len_eq]; exact hsum_add
    have hB_sum_le : (B.map degH).sum ≤ (B.map (fun b => m + 1 - dN (m1Partner b))).sum := h1
    omega
  -- Partition NB into S11 (via Fin t pairs) and DB (= D \ B)
  let pairs := List.finRange t
  let pA (i : Fin t) : Fin (2 * m) := ⟨2 * i.val, by omega⟩
  let pB (i : Fin t) : Fin (2 * m) := ⟨2 * i.val + 1, by omega⟩
  let isS11Pair (i : Fin t) : Bool := decide (dN (pA i) ≤ 1 ∧ dN (pB i) ≤ 1)
  let S11_pairs := pairs.filter isS11Pair
  let DB := NB.filter (fun x => !isS1 x)
  let S11 := NB.filter isS1
  have hNB_part : S11.length + DB.length = s := by
    simpa [S11, DB, hNB_len] using filter_length_partition5A NB isS1
  -- DB ⊆ D, so DB.length ≤ d_len
  have hDB_le_d : DB.length ≤ d_len := by
    apply list_nodup_length_le ((hV1_nd.filter _).filter _)
    intro x hx
    simp only [D, List.mem_filter] at hx ⊢
    exact ⟨hx.1.1, hx.2⟩
  -- S11_pairs bijects onto half of S11: S11.length = 2 * S11_pairs.length
  have hS11_len : S11.length = 2 * S11_pairs.length := by
    let expanded := S11_pairs.flatMap (fun i => [pA i, pB i])
    have hexp_nd : expanded.Nodup := by
      have hp_nd : S11_pairs.Nodup := (List.nodup_finRange t).filter _
      -- prove directly by mem_iff? Easier: prove Nodup by induction on any sub-list of Fin t!
      clear hpart_SD hsum_dN hsplit_dN hS1_dN hD_dN_lb hD_dN_ub1 hD_dN_ub2 hB_sum_ub hNB_part hDB_le_d
      have hgen : ∀ (L : List (Fin t)), L.Nodup → (L.flatMap (fun i => [pA i, pB i])).Nodup := by
        intro L hL
        induction L with
        | nil => simp
        | cons i is ih =>
          rw [List.nodup_cons] at hL
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
            List.mem_cons, List.mem_flatMap, not_or]
          refine ⟨⟨fun heq => by have hv := congrArg Fin.val heq; simp [pA, pB] at hv,
              fun ⟨j, hj, hmem⟩ => ?_⟩,
            fun ⟨j, hj, hmem⟩ => ?_, ih hL.2⟩
          · simp only [List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h
            · have hv := congrArg Fin.val h; dsimp [pA] at hv
              have hij : j = i := Fin.ext (by omega)
              exact hL.1 (hij ▸ hj)
            · have hv := congrArg Fin.val h; simp [pA, pB] at hv; omega
          · simp only [List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h
            · have hv := congrArg Fin.val h; simp [pA, pB] at hv; omega
            · have hv := congrArg Fin.val h; dsimp [pB] at hv
              have hij : j = i := Fin.ext (by omega)
              exact hL.1 (hij ▸ hj)
      exact hgen S11_pairs hp_nd
    have heq_len : S11.length = expanded.length := by
      apply nodup_length_eq_of_mem_iff5A ((hV1_nd.filter _).filter _) hexp_nd
      intro x
      simp only [expanded, List.mem_flatMap, V1, S11_pairs, pairs, List.mem_filter,
        mem_v1List5A, List.mem_finRange, true_and, isB, isS1, isS11Pair, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_le]
      constructor
      · rintro ⟨⟨hx_lt, hm_le⟩, hx_le⟩
        have hx_le' : dN x ≤ 1 := hx_le
        have hm_le' : dN (m1Partner x) ≤ 1 := by omega
        have hi_lt : x.val / 2 < t := Nat.div_lt_of_lt_mul (by omega)
        refine ⟨⟨x.val / 2, hi_lt⟩, ?_, ?_⟩
        · by_cases he : x.val % 2 = 0
          · have hpA : pA ⟨x.val / 2, hi_lt⟩ = x := Fin.ext (by simp [pA]; omega)
            have hpB : pB ⟨x.val / 2, hi_lt⟩ = m1Partner x := Fin.ext (by simp [pB, m1Partner, he]; omega)
            rw [hpA, hpB]; exact ⟨hx_le', hm_le'⟩
          · have hpA : pA ⟨x.val / 2, hi_lt⟩ = m1Partner x := Fin.ext (by simp [pA, m1Partner, he]; omega)
            have hpB : pB ⟨x.val / 2, hi_lt⟩ = x := Fin.ext (by simp [pB]; omega)
            rw [hpA, hpB]; exact ⟨hm_le', hx_le'⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          by_cases he : x.val % 2 = 0
          · left; exact (Fin.ext (by simp [pA]; omega)).symm
          · right; exact (Fin.ext (by simp [pB]; omega)).symm
      · rintro ⟨i, ⟨hiA, hiB⟩, hx_mem⟩
        have hi_lt : i.val < t := i.isLt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_mem
        rcases hx_mem with rfl | rfl
        · have hm_eq : m1Partner (pA i) = pB i := by
            have he : (2 * i.val) % 2 = 0 := by omega
            exact Fin.ext (by simp [m1Partner, pA, pB, he])
          have hltA : (pA i).val < 2 * t := by dsimp [pA]; omega
          have hm1 : dN (m1Partner (pA i)) < 2 := by rw [hm_eq]; omega
          exact ⟨⟨hltA, hm1⟩, hiA⟩
        · have hm_eq : m1Partner (pB i) = pA i := by
            have he : (2 * i.val + 1) % 2 ≠ 0 := by omega
            exact Fin.ext (by simp [m1Partner, pA, pB])
          have hltB : (pB i).val < 2 * t := by dsimp [pB]; omega
          have hm1 : dN (m1Partner (pB i)) < 2 := by rw [hm_eq]; omega
          exact ⟨⟨hltB, hm1⟩, hiB⟩
    have hexp_len : expanded.length = 2 * S11_pairs.length := by
      clear hpart_SD hsum_dN hsplit_dN hS1_dN hD_dN_lb hD_dN_ub1 hD_dN_ub2 hB_sum_ub hNB_part hDB_le_d
      dsimp only [expanded]
      induction S11_pairs with
      | nil => simp
      | cons i is ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
        omega
    omega
  let k1 := S11_pairs.length
  let k1D := DB.length
  have hk1_2 : 2 * k1 ≤ s := by dsimp only [k1]; omega
  have hk1D_eq : k1D = s - 2 * k1 := by dsimp only [k1, k1D]; omega
  have hk1D_le_d : s - 2 * k1 ≤ 2 * t - s := by omega
  -- Partition S11_pairs into P0, P1, P2 by number of endpoints with H-edge to B
  let hasEdgeB (x : Fin (2 * m)) : Bool :=
    B.any (fun b => decide (P'.rank x b ≤ m - 1 ∧ P'.rank b x ≤ m - 1))
  let edgeCnt (i : Fin t) : Nat :=
    (if hasEdgeB (pA i) then 1 else 0) + (if hasEdgeB (pB i) then 1 else 0)
  let P0 := S11_pairs.filter (fun i => decide (edgeCnt i = 0))
  let P1 := S11_pairs.filter (fun i => decide (edgeCnt i = 1))
  let P2 := S11_pairs.filter (fun i => decide (edgeCnt i = 2))
  let p0 := P0.length
  let p1 := P1.length
  let p2 := P2.length
  have hp_sum : p0 + p1 + p2 = k1 := by
    have h012 : ∀ i : Fin t, edgeCnt i = 0 ∨ edgeCnt i = 1 ∨ edgeCnt i = 2 := by
      intro i; dsimp only [edgeCnt]
      cases hasEdgeB (pA i) <;> cases hasEdgeB (pB i) <;> simp
    have hp_0 : (S11_pairs.filter (fun i => decide (edgeCnt i = 0))).length +
        (S11_pairs.filter (fun i => !decide (edgeCnt i = 0))).length = k1 :=
      filter_length_partition5A S11_pairs _
    have hp_1 : ((S11_pairs.filter (fun i => !decide (edgeCnt i = 0))).filter (fun i => decide (edgeCnt i = 1))).length +
        ((S11_pairs.filter (fun i => !decide (edgeCnt i = 0))).filter (fun i => !decide (edgeCnt i = 1))).length =
        (S11_pairs.filter (fun i => !decide (edgeCnt i = 0))).length :=
      filter_length_partition5A _ _
    have hp1_eq : ((S11_pairs.filter (fun i => !decide (edgeCnt i = 0))).filter (fun i => decide (edgeCnt i = 1))).length = p1 := by
      apply nodup_length_eq_of_mem_iff5A (((List.nodup_finRange t).filter _).filter _ |>.filter _)
        (((List.nodup_finRange t).filter _).filter _)
      intro i
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hi, _⟩, h1⟩; exact ⟨hi, h1⟩
      · rintro ⟨hi, h1⟩; exact ⟨⟨hi, by omega⟩, h1⟩
    have hp2_eq : ((S11_pairs.filter (fun i => !decide (edgeCnt i = 0))).filter (fun i => !decide (edgeCnt i = 1))).length = p2 := by
      apply nodup_length_eq_of_mem_iff5A (((List.nodup_finRange t).filter _).filter _ |>.filter _)
        (((List.nodup_finRange t).filter _).filter _)
      intro i
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases h012 i with h | h | h
      · constructor <;> rintro ⟨⟨hi, _⟩, _⟩ <;> simp_all
      · constructor <;> rintro ⟨⟨hi, _⟩, _⟩ <;> simp_all
      · constructor
        · rintro ⟨⟨hi, _⟩, _⟩; exact ⟨hi, h⟩
        · rintro ⟨hi, _⟩; refine ⟨⟨hi, by omega⟩, by omega⟩
    dsimp only [p0, P0] at hp_0 ⊢
    omega
  have hp12_le : p1 + p2 ≤ k1 := by omega
  -- Helper: sum of degH over S11 matches sum over S11_pairs of (degH (pA i) + degH (pB i))
  have hsum_NB_split : ∀ (f : Fin (2 * m) → Nat),
      (NB.map f).sum = (S11_pairs.map (fun i => f (pA i) + f (pB i))).sum + (DB.map f).sum := by
    intro f
    rw [sum_map_partition5A NB isS1 f]
    congr 1
    -- show (S11.map f).sum = (S11_pairs.map (fun i => f (pA i) + f (pB i))).sum
    have hexp_sum : ∀ (L : List (Fin t)),
        L.Nodup → (∀ x, x ∈ S11 ↔ ∃ i ∈ L, x = pA i ∨ x = pB i) →
        (S11.map f).sum = (L.map (fun i => f (pA i) + f (pB i))).sum := by
      intro L hL_nd hmem_iff
      have heq : (S11.map f).sum = ((L.flatMap (fun i => [pA i, pB i])).map f).sum := by
        apply sum_map_eq_of_nodup_mem_iff5A f ((hV1_nd.filter _).filter _)
        · clear hV1_nd hmem_iff
          induction L with
          | nil => simp
          | cons i is ih =>
            rw [List.nodup_cons] at hL_nd
            simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
              List.mem_cons, List.mem_flatMap, not_or]
            refine ⟨⟨fun heq => by have := congrArg Fin.val heq; simp [pA, pB] at this,
                fun ⟨j, hj, hm⟩ => ?_⟩, fun ⟨j, hj, hm⟩ => ?_, ih hL_nd.2⟩
            · simp only [List.not_mem_nil, or_false] at hm
              rcases hm with h | h
              · have hv := congrArg Fin.val h; dsimp [pA] at hv
                have hij : j = i := Fin.ext (by omega)
                exact hL_nd.1 (hij ▸ hj)
              · have := congrArg Fin.val h; simp [pA, pB] at this; omega
            · simp only [List.not_mem_nil, or_false] at hm
              rcases hm with h | h
              · have := congrArg Fin.val h; simp [pA, pB] at this; omega
              · have hv := congrArg Fin.val h; dsimp [pB] at hv
                have hij : j = i := Fin.ext (by omega)
                exact hL_nd.1 (hij ▸ hj)
        · intro x
          rw [hmem_iff x, List.mem_flatMap]
          constructor
          · rintro ⟨i, hi, rfl | rfl⟩
            · exact ⟨i, hi, by simp⟩
            · exact ⟨i, hi, by simp⟩
          · rintro ⟨i, hi, hm⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact ⟨i, hi, Or.inl rfl⟩
            · rw [List.mem_singleton] at hm'; exact ⟨i, hi, Or.inr hm'⟩
      rw [heq]
      clear heq hmem_iff hL_nd
      induction L with
      | nil => simp
      | cons i is ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero, ih]
    apply hexp_sum S11_pairs (List.nodup_finRange t |>.filter _)
    · intro x
      simp only [S11, NB, V1, S11_pairs, pairs, List.mem_filter, mem_v1List5A, List.mem_finRange,
        true_and, isB, isS1, isS11Pair, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
        Nat.not_le]
      constructor
      · rintro ⟨⟨hx_lt, hm_le⟩, hx_le⟩
        have hi_lt : x.val / 2 < t := Nat.div_lt_of_lt_mul (by omega)
        refine ⟨⟨x.val / 2, hi_lt⟩, ?_, ?_⟩
        · by_cases he : x.val % 2 = 0
          · have h1 : pA ⟨x.val / 2, hi_lt⟩ = x := Fin.ext (by simp [pA]; omega)
            have h2 : pB ⟨x.val / 2, hi_lt⟩ = m1Partner x := Fin.ext (by simp [pB, m1Partner, he]; omega)
            rw [h1, h2]; exact ⟨hx_le, by omega⟩
          · have h1 : pA ⟨x.val / 2, hi_lt⟩ = m1Partner x := Fin.ext (by simp [pA, m1Partner, he]; omega)
            have h2 : pB ⟨x.val / 2, hi_lt⟩ = x := Fin.ext (by simp [pB]; omega)
            rw [h1, h2]; exact ⟨by omega, hx_le⟩
        · by_cases he : x.val % 2 = 0
          · left; exact (Fin.ext (by simp [pA]; omega)).symm
          · right; exact (Fin.ext (by simp [pB]; omega)).symm
      · rintro ⟨i, ⟨hiA, hiB⟩, rfl | rfl⟩
        · have hi_lt : i.val < t := i.isLt
          have he : (2 * i.val) % 2 = 0 := by omega
          have hmA : m1Partner (pA i) = pB i := Fin.ext (by simp [m1Partner, pA, pB, he])
          have hltA : (pA i).val < 2 * t := by dsimp [pA]; omega
          have hm1 : dN (m1Partner (pA i)) < 2 := by rw [hmA]; omega
          exact ⟨⟨hltA, hm1⟩, hiA⟩
        · have hi_lt : i.val < t := i.isLt
          have he : (2 * i.val + 1) % 2 ≠ 0 := by omega
          have hmB : m1Partner (pB i) = pA i := Fin.ext (by simp [m1Partner, pA, pB])
          have hltB : (pB i).val < 2 * t := by dsimp [pB]; omega
          have hm1 : dN (m1Partner (pB i)) < 2 := by rw [hmB]; omega
          exact ⟨⟨hltB, hm1⟩, hiB⟩
  -- Splitting degH(x) for x ∈ NB into NB-part and B-part
  let degH_NB (x : Fin (2 * m)) := (NB.filter (fun y =>
    decide (y ≠ x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length
  let degH_toB (x : Fin (2 * m)) := (B.filter (fun b =>
    decide (P'.rank x b ≤ m - 1 ∧ P'.rank b x ≤ m - 1))).length
  have hdegH_split : ∀ x ∈ NB, degH x = degH_NB x + degH_toB x := by
    intro x hx
    have hx_f := List.mem_filter.mp hx
    have hx_isB : isB x = false := Bool.not_eq_true' _ ▸ hx_f.2
    have hpart_x := filter_length_partition5A
      (V1.filter (fun y => decide (y ≠ x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))) isB
    have h1 : ((V1.filter (fun y => decide (y ≠ x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).filter isB).length =
        degH_toB x := by
      apply nodup_length_eq_of_mem_iff5A ((hV1_nd.filter _).filter _) ((hV1_nd.filter _).filter _)
      intro b
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hbV, _, hr1, hr2⟩, hbB⟩; exact ⟨⟨hbV, hbB⟩, hr1, hr2⟩
      · rintro ⟨⟨hbV, hbB⟩, hr1, hr2⟩
        have hne : b ≠ x := fun h => by rw [h, hx_isB] at hbB; cases hbB
        exact ⟨⟨hbV, hne, hr1, hr2⟩, hbB⟩
    have h2 : ((V1.filter (fun y => decide (y ≠ x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).filter (fun y => !isB y)).length =
        degH_NB x := by
      apply nodup_length_eq_of_mem_iff5A ((hV1_nd.filter _).filter _) ((hV1_nd.filter _).filter _)
      intro y
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩⟩
    dsimp only [degH]
    omega
  -- Bound b1 on (NB.map degH).sum
  have hb1 : (NB.map degH).sum ≤ s * (s - 1) +
      min ((2 * t - s) * (m + 1) - ((2 * m - 2 * t - 1) * (m - 2) - s))
          ((p1 + 2 * p2 + k1D) * (2 * t - s)) := by
    have hsum_s : (NB.map degH).sum = (NB.map degH_NB).sum + (NB.map degH_toB).sum := by
      rw [← sum_map_add5A]
      congr 1; exact List.map_congr_left hdegH_split
    have hNB_le : (NB.map degH_NB).sum ≤ s * (s - 1) := by
      have hper : ∀ x ∈ NB, degH_NB x ≤ s - 1 := by
        intro x hx
        have hle : degH_NB x ≤ (NB.erase x).length := by
          apply list_nodup_length_le ((hV1_nd.filter _).filter _)
          intro y hy
          have hy' := List.mem_filter.mp hy
          exact (List.Nodup.mem_erase_iff (hV1_nd.filter _)).mpr ⟨(decide_eq_true_eq.mp hy'.2).1, hy'.1⟩
        rw [List.length_erase_of_mem hx, hNB_len] at hle
        exact hle
      simpa [sum_map_const5A, hNB_len] using sum_map_le_of_le5A NB degH_NB (fun _ => s - 1) hper
    have htoB_le1 : (NB.map degH_toB).sum ≤
        (2 * t - s) * (m + 1) - ((2 * m - 2 * t - 1) * (m - 2) - s) := by
      rw [sum_map_countP_swap5A NB B (fun x b => decide (P'.rank x b ≤ m - 1 ∧ P'.rank b x ≤ m - 1))]
      have hper : ∀ b ∈ B, (NB.filter (fun x => decide (P'.rank x b ≤ m - 1 ∧ P'.rank b x ≤ m - 1))).length ≤ degH b := by
        intro b hb
        have hb_isB := (List.mem_filter.mp hb).2
        apply list_nodup_length_le ((hV1_nd.filter _).filter _)
        intro x hx
        simp only [List.mem_filter, decide_eq_true_eq] at hx ⊢
        have hne : x ≠ b := fun h => by rw [h, hb_isB] at hx; simp at hx
        exact ⟨hx.1.1, hne, hx.2.2, hx.2.1⟩
      exact Nat.le_trans (sum_map_le_of_le5A B _ degH hper) hB_sum_ub
    have htoB_le2 : (NB.map degH_toB).sum ≤ (p1 + 2 * p2 + k1D) * (2 * t - s) := by
      rw [hsum_NB_split degH_toB]
      have htoB_bd : ∀ x : Fin (2 * m), degH_toB x ≤ 2 * t - s := by
        intro x
        have hle : degH_toB x ≤ B.length := List.length_filter_le _ _
        omega
      have htoB_zero : ∀ x : Fin (2 * m), hasEdgeB x = false → degH_toB x = 0 := by
        intro x hx
        apply Nat.eq_zero_of_le_zero
        apply Nat.le_of_eq
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro b hb hdec
        have : hasEdgeB x = true := List.any_eq_true.mpr ⟨b, hb, hdec⟩
        rw [hx] at this; cases this
      -- Partition S11_pairs into P0, P1, P2
      have hS11_part : (S11_pairs.map (fun i => degH_toB (pA i) + degH_toB (pB i))).sum =
          (P0.map (fun i => degH_toB (pA i) + degH_toB (pB i))).sum +
          (P1.map (fun i => degH_toB (pA i) + degH_toB (pB i))).sum +
          (P2.map (fun i => degH_toB (pA i) + degH_toB (pB i))).sum := by
        let fP := fun i => degH_toB (pA i) + degH_toB (pB i)
        rw [sum_map_partition5A S11_pairs (fun i => decide (edgeCnt i = 0)) fP, Nat.add_assoc]
        congr 1
        have hp' := sum_map_partition5A (S11_pairs.filter (fun i => !decide (edgeCnt i = 0)))
          (fun i => decide (edgeCnt i = 1)) fP
        have h1eq : (((S11_pairs.filter (fun i => !decide (edgeCnt i = 0))).filter (fun i => decide (edgeCnt i = 1))).map fP).sum = (P1.map fP).sum := by
          apply sum_map_eq_of_nodup_mem_iff5A fP
            (((List.nodup_finRange t).filter _).filter _ |>.filter _)
            (((List.nodup_finRange t).filter _).filter _)
          intro i
          simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨hi, _⟩, h1⟩; exact ⟨hi, h1⟩
          · rintro ⟨hi, h1⟩; exact ⟨⟨hi, by omega⟩, h1⟩
        have h2eq : (((S11_pairs.filter (fun i => !decide (edgeCnt i = 0))).filter (fun i => !decide (edgeCnt i = 1))).map fP).sum = (P2.map fP).sum := by
          apply sum_map_eq_of_nodup_mem_iff5A fP
            ((((List.nodup_finRange t).filter _).filter _).filter _)
            (((List.nodup_finRange t).filter _).filter _)
          intro i
          simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
          have h012 : edgeCnt i = 0 ∨ edgeCnt i = 1 ∨ edgeCnt i = 2 := by
            dsimp only [edgeCnt]; cases hasEdgeB (pA i) <;> cases hasEdgeB (pB i) <;> simp
          constructor
          · rintro ⟨⟨hi, hne0⟩, hne1⟩
            rcases h012 with h | h | h
            · exact absurd h hne0
            · exact absurd h hne1
            · exact ⟨hi, h⟩
          · rintro ⟨hi, h2⟩
            exact ⟨⟨hi, by omega⟩, by omega⟩
        rw [hp', h1eq, h2eq]
      have hP0_sum : (P0.map (fun i => degH_toB (pA i) + degH_toB (pB i))).sum = 0 := by
        have hper : ∀ i ∈ P0, degH_toB (pA i) + degH_toB (pB i) ≤ 0 := by
          intro i hi
          have h0 := decide_eq_true_eq.mp (List.mem_filter.mp hi).2
          dsimp only [edgeCnt] at h0
          have hA : hasEdgeB (pA i) = false := by cases h : hasEdgeB (pA i) <;> simp_all
          have hB' : hasEdgeB (pB i) = false := by cases h : hasEdgeB (pB i) <;> simp_all
          rw [htoB_zero _ hA, htoB_zero _ hB']
          simp
        exact Nat.eq_zero_of_le_zero (by simpa [sum_map_const5A] using sum_map_le_of_le5A P0 _ (fun _ => 0) hper)
      have hP1_sum : (P1.map (fun i => degH_toB (pA i) + degH_toB (pB i))).sum ≤ p1 * (2 * t - s) := by
        have hper : ∀ i ∈ P1, degH_toB (pA i) + degH_toB (pB i) ≤ 2 * t - s := by
          intro i hi
          have h1 := decide_eq_true_eq.mp (List.mem_filter.mp hi).2
          dsimp only [edgeCnt] at h1
          cases hA : hasEdgeB (pA i) <;> cases hB' : hasEdgeB (pB i)
          · simp [hA, hB'] at h1
          · have h0 := htoB_zero _ hA; have := htoB_bd (pB i); omega
          · have h0 := htoB_zero _ hB'; have := htoB_bd (pA i); omega
          · simp [hA, hB'] at h1
        simpa [sum_map_const5A, p1] using sum_map_le_of_le5A P1 _ (fun _ => 2 * t - s) hper
      have hP2_sum : (P2.map (fun i => degH_toB (pA i) + degH_toB (pB i))).sum ≤ (2 * p2) * (2 * t - s) := by
        have hper : ∀ i ∈ P2, degH_toB (pA i) + degH_toB (pB i) ≤ 2 * (2 * t - s) := fun i _ => by
          have := htoB_bd (pA i); have := htoB_bd (pB i); omega
        have hsum := sum_map_le_of_le5A P2 _ (fun _ => 2 * (2 * t - s)) hper
        rw [sum_map_const5A] at hsum
        rw [← Nat.mul_assoc, Nat.mul_comm P2.length 2] at hsum
        exact hsum
      have hDB_sum : (DB.map degH_toB).sum ≤ k1D * (2 * t - s) := by
        simpa [sum_map_const5A, k1D] using sum_map_le_of_le5A DB degH_toB (fun _ => 2 * t - s) (fun x _ => htoB_bd x)
      rw [hS11_part, hP0_sum, Nat.zero_add]
      have hd1 : (p1 + 2 * p2 + k1D) * (2 * t - s) = p1 * (2 * t - s) + (2 * p2) * (2 * t - s) + k1D * (2 * t - s) := by
        simp only [Nat.add_mul]
      rw [hd1]
      exact Nat.add_le_add (Nat.add_le_add hP1_sum hP2_sum) hDB_sum
    rw [hsum_s]
    exact Nat.add_le_add hNB_le (Nat.le_min.mpr ⟨htoB_le1, htoB_le2⟩)
  -- Bound b2 on (NB.map degH).sum
  have hb2 : (NB.map degH).sum ≤
      2 * (k1 - p1 - p2) * (s - 1) + p1 * ((m - 1) + (s - 1) + (2 * t - s)) +
      2 * p2 * m + k1D * (m - 1) := by
    have hdegH_triv : ∀ x : Fin (2 * m), degH x ≤ m - 1 := by
      intro x
      have hle : degH x ≤ ((List.finRange (2 * m)).filter (fun y => decide (y ≠ x ∧ P'.rank x y ≤ m - 1))).length := by
        apply list_nodup_length_le (hV1_nd.filter _)
        intro y hy
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hy ⊢
        exact ⟨hy.2.1, hy.2.2.1⟩
      rwa [rank_filter_le_len5A P' x (m - 1) (by omega)] at hle
    have hdegH_noB : ∀ x ∈ NB, hasEdgeB x = false → degH x ≤ s - 1 := by
      intro x hx hx_noB
      have hle : degH x ≤ (NB.erase x).length := by
        apply list_nodup_length_le (hV1_nd.filter _)
        intro y hy
        have hy' := List.mem_filter.mp hy
        have hyp := decide_eq_true_eq.mp hy'.2
        have hy_NB : y ∈ NB := by
          rw [List.mem_filter]
          refine ⟨hy'.1, ?_⟩
          cases hyB : isB y
          · simp
          · exfalso
            have : hasEdgeB x = true := List.any_eq_true.mpr
              ⟨y, List.mem_filter.mpr ⟨hy'.1, hyB⟩, decide_eq_true_eq.mpr hyp.2⟩
            rw [hx_noB] at this; cases this
        exact (List.Nodup.mem_erase_iff (hV1_nd.filter _)).mpr ⟨hyp.1, hy_NB⟩
      rwa [List.length_erase_of_mem hx, hNB_len] at hle
    have hdegH_NB_bd : ∀ x ∈ NB, degH x ≤ (s - 1) + (2 * t - s) := by
      intro x hx
      rw [hdegH_split x hx]
      have h1 : degH_NB x ≤ (NB.erase x).length := by
        apply list_nodup_length_le ((hV1_nd.filter _).filter _)
        intro y hy
        have hy' := List.mem_filter.mp hy
        exact (List.Nodup.mem_erase_iff (hV1_nd.filter _)).mpr ⟨(decide_eq_true_eq.mp hy'.2).1, hy'.1⟩
      rw [List.length_erase_of_mem hx, hNB_len] at h1
      have h2 : degH_toB x ≤ B.length := List.length_filter_le _ _
      omega
    have hS11_mem : ∀ i ∈ S11_pairs, pA i ∈ NB ∧ pB i ∈ NB ∧ dN (pA i) ≤ 1 ∧ dN (pB i) ≤ 1 ∧
        m1Partner (pA i) = pB i ∧ m1Partner (pB i) = pA i := by
      intro i hi
      have hf := decide_eq_true_eq.mp (List.mem_filter.mp hi).2
      have heA : (2 * i.val) % 2 = 0 := by omega
      have heB : (2 * i.val + 1) % 2 ≠ 0 := by omega
      have hmA : m1Partner (pA i) = pB i := Fin.ext (by simp [m1Partner, pA, pB, heA])
      have hmB : m1Partner (pB i) = pA i := Fin.ext (by simp [m1Partner, pA, pB])
      have hi_lt : i.val < t := i.isLt
      have hA_NB : pA i ∈ NB := by
        simp only [NB, V1, List.mem_filter, mem_v1List5A, isB, Bool.not_eq_true',
          decide_eq_false_iff_not, Nat.not_le]
        have hm1 : dN (m1Partner (pA i)) < 2 := by rw [hmA]; omega
        exact ⟨by dsimp [pA]; omega, hm1⟩
      have hB_NB : pB i ∈ NB := by
        simp only [NB, V1, List.mem_filter, mem_v1List5A, isB, Bool.not_eq_true',
          decide_eq_false_iff_not, Nat.not_le]
        have hm1 : dN (m1Partner (pB i)) < 2 := by rw [hmB]; omega
        exact ⟨by dsimp [pB]; omega, hm1⟩
      exact ⟨hA_NB, hB_NB, hf.1, hf.2, hmA, hmB⟩
    have hS11_part2 : (S11_pairs.map (fun i => degH (pA i) + degH (pB i))).sum =
        (P0.map (fun i => degH (pA i) + degH (pB i))).sum +
        (P1.map (fun i => degH (pA i) + degH (pB i))).sum +
        (P2.map (fun i => degH (pA i) + degH (pB i))).sum := by
      let fP := fun i => degH (pA i) + degH (pB i)
      rw [sum_map_partition5A S11_pairs (fun i => decide (edgeCnt i = 0)) fP, Nat.add_assoc]
      congr 1
      have hp' := sum_map_partition5A (S11_pairs.filter (fun i => !decide (edgeCnt i = 0)))
        (fun i => decide (edgeCnt i = 1)) fP
      have h1eq : (((S11_pairs.filter (fun i => !decide (edgeCnt i = 0))).filter (fun i => decide (edgeCnt i = 1))).map fP).sum = (P1.map fP).sum := by
        apply sum_map_eq_of_nodup_mem_iff5A fP
          ((((List.nodup_finRange t).filter _).filter _).filter _)
          (((List.nodup_finRange t).filter _).filter _)
        intro i
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hi, _⟩, h1⟩; exact ⟨hi, h1⟩
        · rintro ⟨hi, h1⟩; exact ⟨⟨hi, by omega⟩, h1⟩
      have h2eq : (((S11_pairs.filter (fun i => !decide (edgeCnt i = 0))).filter (fun i => !decide (edgeCnt i = 1))).map fP).sum = (P2.map fP).sum := by
        apply sum_map_eq_of_nodup_mem_iff5A fP
          ((((List.nodup_finRange t).filter _).filter _).filter _)
          (((List.nodup_finRange t).filter _).filter _)
        intro i
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        have h012 : edgeCnt i = 0 ∨ edgeCnt i = 1 ∨ edgeCnt i = 2 := by
          dsimp only [edgeCnt]; cases hasEdgeB (pA i) <;> cases hasEdgeB (pB i) <;> simp
        constructor
        · rintro ⟨⟨hi, hne0⟩, hne1⟩
          rcases h012 with h | h | h
          · exact absurd h hne0
          · exact absurd h hne1
          · exact ⟨hi, h⟩
        · rintro ⟨hi, h2⟩
          exact ⟨⟨hi, by omega⟩, by omega⟩
      rw [hp', h1eq, h2eq]
    have hP0_sum2 : (P0.map (fun i => degH (pA i) + degH (pB i))).sum ≤ 2 * (k1 - p1 - p2) * (s - 1) := by
      have hper : ∀ i ∈ P0, degH (pA i) + degH (pB i) ≤ 2 * (s - 1) := by
        intro i hi
        have hi_S := (List.mem_filter.mp hi).1
        have hm := hS11_mem i hi_S
        have h0 := decide_eq_true_eq.mp (List.mem_filter.mp hi).2
        dsimp only [edgeCnt] at h0
        have hA : hasEdgeB (pA i) = false := by cases h : hasEdgeB (pA i) <;> simp_all
        have hB' : hasEdgeB (pB i) = false := by cases h : hasEdgeB (pB i) <;> simp_all
        have dA := hdegH_noB (pA i) hm.1 hA
        have dB := hdegH_noB (pB i) hm.2.1 hB'
        omega
      have hsum := sum_map_le_of_le5A P0 _ (fun _ => 2 * (s - 1)) hper
      rw [sum_map_const5A, ← Nat.mul_assoc, Nat.mul_comm P0.length 2] at hsum
      have hp0' : P0.length = k1 - p1 - p2 := by dsimp only [p0] at hp_sum; omega
      rw [hp0'] at hsum
      exact hsum
    have hP1_sum2 : (P1.map (fun i => degH (pA i) + degH (pB i))).sum ≤
        p1 * ((m - 1) + (s - 1) + (2 * t - s)) := by
      have hper : ∀ i ∈ P1, degH (pA i) + degH (pB i) ≤ (m - 1) + (s - 1) + (2 * t - s) := by
        intro i hi
        have hi_S := (List.mem_filter.mp hi).1
        have hm_i := hS11_mem i hi_S
        have h1 := decide_eq_true_eq.mp (List.mem_filter.mp hi).2
        dsimp only [edgeCnt] at h1
        have step_half : ∀ a ma : Fin (2 * m),
            a.val < 2 * t → ma = m1Partner a → dN a ≤ 1 → dN ma ≤ 1 →
            hasEdgeB a = true → hasEdgeB ma = false → degH ma ≤ m - 1 := by
          intro a ma ha_lt hma ha_le hma_le ha_has hma_no
          obtain ⟨b, hb_mem, hb_rk⟩ := List.any_eq_true.mp ha_has
          have hb_f := List.mem_filter.mp hb_mem
          have hb_lt := (mem_v1List5A htV b).mp hb_f.1
          have hb_dN : 2 ≤ dN (m1Partner b) := decide_eq_true_eq.mp hb_f.2
          have hb_rk' := decide_eq_true_eq.mp hb_rk
          let v := m1Partner b
          have hv_lt : v.val < 2 * t := m1Partner_lt hb_lt
          have hmv : m1Partner v = b := m1Partner_involution b
          have hno_mab : ¬ (P'.rank ma b ≤ m - 1 ∧ P'.rank b ma ≤ m - 1) := by
            intro h
            have : hasEdgeB ma = true := List.any_eq_true.mpr ⟨b, hb_mem, decide_eq_true_eq.mpr h⟩
            rw [hma_no] at this; cases this
          have hr3 := even_r3_S11_bound hm ht P' hno hM1 hUH hpiv hCaseIb v a hv_lt ha_lt
            hb_dN ha_le (by rw [← hma]; exact hma_le) (by rw [hmv]; exact hb_rk')
          dsimp only at hr3
          rw [← hma, hmv] at hr3
          have hle := hr3.2 hno_mab
          change degH ma ≤ m + 1 - dN v at hle
          have hv2 : 2 ≤ dN v := hb_dN
          omega
        cases hA : hasEdgeB (pA i) <;> cases hB' : hasEdgeB (pB i)
        · simp [hA, hB'] at h1
        · -- pB has edge, pA has no edge
          have hltB : (pB i).val < 2 * t := (mem_v1List5A htV _).mp (List.mem_filter.mp hm_i.2.1).1
          have dA := step_half (pB i) (pA i) hltB hm_i.2.2.2.2.2.symm hm_i.2.2.2.1 hm_i.2.2.1 hB' hA
          have dB := hdegH_NB_bd (pB i) hm_i.2.1
          omega
        · -- pA has edge, pB has no edge
          have hltA : (pA i).val < 2 * t := (mem_v1List5A htV _).mp (List.mem_filter.mp hm_i.1).1
          have dB := step_half (pA i) (pB i) hltA hm_i.2.2.2.2.1.symm hm_i.2.2.1 hm_i.2.2.2.1 hA hB'
          have dA := hdegH_NB_bd (pA i) hm_i.1
          omega
        · simp [hA, hB'] at h1
      simpa [sum_map_const5A, p1] using sum_map_le_of_le5A P1 _ (fun _ => (m - 1) + (s - 1) + (2 * t - s)) hper
    have hP2_sum2 : (P2.map (fun i => degH (pA i) + degH (pB i))).sum ≤ 2 * p2 * m := by
      have hper : ∀ i ∈ P2, degH (pA i) + degH (pB i) ≤ 2 * m := fun i _ => by
        have := hdegH_triv (pA i); have := hdegH_triv (pB i); omega
      have hsum := sum_map_le_of_le5A P2 _ (fun _ => 2 * m) hper
      rw [sum_map_const5A] at hsum
      rw [← Nat.mul_assoc, Nat.mul_comm P2.length 2] at hsum
      exact hsum
    have hDB_sum2 : (DB.map degH).sum ≤ k1D * (m - 1) := by
      simpa [sum_map_const5A, k1D] using sum_map_le_of_le5A DB degH (fun _ => m - 1) (fun x _ => hdegH_triv x)
    rw [hsum_NB_split degH, hS11_part2]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hP0_sum2 hP1_sum2) hP2_sum2) hDB_sum2
  -- Combine V1 = B ⊔ NB
  have hV1_part : (V1.map degH).sum = (B.map degH).sum + (NB.map degH).sum :=
    sum_map_partition5A V1 isB degH
  have hsum_degH := pair_degH_sum_ge5A hm ht P' hno hM1 hUH hpiv hCaseIb
  have hfin : 2 * t + 4 * t * (m - t - 2) ≤
      min (s * (s - 1) + min ((2 * t - s) * (m + 1) - ((2 * m - 2 * t - 1) * (m - 2) - s))
            ((p1 + 2 * p2 + k1D) * (2 * t - s)))
          (2 * (k1 - p1 - p2) * (s - 1) + p1 * ((m - 1) + (s - 1) + (2 * t - s)) +
            2 * p2 * m + k1D * (m - 1)) +
      ((2 * t - s) * (m + 1) - ((2 * m - 2 * t - 1) * (m - 2) - s)) := by
    change 2 * t + 4 * t * (m - t - 2) ≤ (V1.map degH).sum at hsum_degH
    have hV1_le : (V1.map degH).sum ≤
        min (s * (s - 1) + min ((2 * t - s) * (m + 1) - ((2 * m - 2 * t - 1) * (m - 2) - s))
              ((p1 + 2 * p2 + k1D) * (2 * t - s)))
            (2 * (k1 - p1 - p2) * (s - 1) + p1 * ((m - 1) + (s - 1) + (2 * t - s)) +
              2 * p2 * m + k1D * (m - 1)) +
        ((2 * t - s) * (m + 1) - ((2 * m - 2 * t - 1) * (m - 2) - s)) := by
      rw [hV1_part, Nat.add_comm (B.map degH).sum (NB.map degH).sum]
      exact Nat.add_le_add (Nat.le_min.mpr ⟨hb1, hb2⟩) hB_sum_ub
    exact Nat.le_trans hsum_degH hV1_le
  rw [hk1D_eq] at hfin
  exact ⟨s, k1, p1, p2, by omega, hk1_2, hk1D_le_d, hp12_le, hdN_D_le_m1, hdN_D_le_U0, hfin⟩

/-! ### 4. Pure-`Int` Polynomial Closure Proofs for `2t ≤ 1.37m` (`m ≥ 96`) and `2t ≤ 1.38m` (`m ≥ 159`) -/

private theorem weighted_max3 (a b c w1 w2 w3 : Nat) :
    a * w1 + b * w2 + c * w3 ≤ (a + b + c) * max w1 (max w2 w3) := by
  have h1 : w1 ≤ max w1 (max w2 w3) := Nat.le_max_left _ _
  have h2 : w2 ≤ max w1 (max w2 w3) := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have h3 : w3 ≤ max w1 (max w2 w3) := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have ha := Nat.mul_le_mul_left a h1
  have hb := Nat.mul_le_mul_left b h2
  have hc := Nat.mul_le_mul_left c h3
  simp only [Nat.add_mul]
  omega

private theorem convex_comb_elim (k1 p1 p2 s d_len m : Nat)
    (hm1 : 1 ≤ m) (hk1 : 2 * k1 ≤ s) (hp : p1 + p2 ≤ k1) :
    let k1D := s - 2 * k1
    let p0 := k1 - p1 - p2
    let b1' := s * (s - 1) + (p1 + 2 * p2 + k1D) * d_len
    let b2 := 2 * p0 * (s - 1) + p1 * ((m - 1) + (s - 1) + d_len) + 2 * p2 * m + k1D * (m - 1)
    let C1 := 6 * s * (s - 1)
    let C2 := s * (4 * (s - 1) + 3 * d_len + 2 * m - 2)
    let C3 := 2 * s * ((s - 1) + d_len + 2 * m)
    2 * b1' + 4 * b2 ≤ max C1 (max C2 C3) := by
  intro k1D p0 b1' b2 C1 C2 C3
  have hs_eq : 2 * p0 + 2 * p1 + (2 * p2 + k1D) = s := by omega
  have hDB_le : k1D * (4 * (m - 1) + 2 * d_len) ≤ k1D * (4 * m + 2 * d_len) :=
    Nat.mul_le_mul_left k1D (by omega)
  have hmul : 2 * b1' + 4 * b2 ≤ 2 * s * (s - 1) +
      ((2 * p0) * (4 * (s - 1)) + (2 * p1) * (2 * (m - 1) + 2 * (s - 1) + 3 * d_len) +
        (2 * p2 + k1D) * (4 * m + 2 * d_len)) := by
    have h_b1' : 2 * b1' = 2 * (s * (s - 1)) + 2 * (p1 * d_len) + 4 * (p2 * d_len) + 2 * (k1D * d_len) := by
      dsimp only [b1']; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
    have h_b2 : 4 * b2 = 8 * (p0 * (s - 1)) + 4 * (p1 * (m - 1)) + 4 * (p1 * (s - 1)) +
        4 * (p1 * d_len) + 8 * (p2 * m) + 4 * (k1D * (m - 1)) := by
      dsimp only [b2]; simp only [Nat.mul_add, Nat.mul_assoc]; omega
    have h_rhs : 2 * s * (s - 1) + ((2 * p0) * (4 * (s - 1)) +
        (2 * p1) * (2 * (m - 1) + 2 * (s - 1) + 3 * d_len) + (2 * p2 + k1D) * (4 * m + 2 * d_len)) =
        2 * (s * (s - 1)) + 8 * (p0 * (s - 1)) + 4 * (p1 * (m - 1)) + 4 * (p1 * (s - 1)) +
        6 * (p1 * d_len) + 8 * (p2 * m) + 4 * (p2 * d_len) + 4 * (k1D * m) + 2 * (k1D * d_len) := by
      have ha : 2 * s * (s - 1) = 2 * (s * (s - 1)) := Nat.mul_assoc 2 s (s - 1)
      have hb : (2 * p0) * (4 * (s - 1)) = 8 * (p0 * (s - 1)) := by
        rw [Nat.mul_assoc 2 p0 _, Nat.mul_left_comm p0 4 (s - 1), ← Nat.mul_assoc 2 4 (p0 * (s - 1))]
      have hc1 : (2 * p1) * (2 * (m - 1)) = 4 * (p1 * (m - 1)) := by
        rw [Nat.mul_assoc 2 p1 _, Nat.mul_left_comm p1 2 (m - 1), ← Nat.mul_assoc 2 2 (p1 * (m - 1))]
      have hc2 : (2 * p1) * (2 * (s - 1)) = 4 * (p1 * (s - 1)) := by
        rw [Nat.mul_assoc 2 p1 _, Nat.mul_left_comm p1 2 (s - 1), ← Nat.mul_assoc 2 2 (p1 * (s - 1))]
      have hc3 : (2 * p1) * (3 * d_len) = 6 * (p1 * d_len) := by
        rw [Nat.mul_assoc 2 p1 _, Nat.mul_left_comm p1 3 d_len, ← Nat.mul_assoc 2 3 (p1 * d_len)]
      have hd1 : (2 * p2) * (4 * m) = 8 * (p2 * m) := by
        rw [Nat.mul_assoc 2 p2 _, Nat.mul_left_comm p2 4 m, ← Nat.mul_assoc 2 4 (p2 * m)]
      have hd2 : (2 * p2) * (2 * d_len) = 4 * (p2 * d_len) := by
        rw [Nat.mul_assoc 2 p2 _, Nat.mul_left_comm p2 2 d_len, ← Nat.mul_assoc 2 2 (p2 * d_len)]
      have he1 : k1D * (4 * m) = 4 * (k1D * m) := Nat.mul_left_comm k1D 4 m
      have he2 : k1D * (2 * d_len) = 2 * (k1D * d_len) := Nat.mul_left_comm k1D 2 d_len
      simp only [Nat.mul_add, Nat.add_mul]
      omega
    have hkD_m : 4 * (k1D * (m - 1)) ≤ 4 * (k1D * m) :=
      Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left k1D (by omega))
    omega
  have hw := weighted_max3 (2 * p0) (2 * p1) (2 * p2 + k1D)
    (4 * (s - 1)) (2 * (m - 1) + 2 * (s - 1) + 3 * d_len) (4 * m + 2 * d_len)
  rw [hs_eq] at hw
  have hmax : max (2 * s * (s - 1) + s * (4 * (s - 1)))
      (max (2 * s * (s - 1) + s * (2 * (m - 1) + 2 * (s - 1) + 3 * d_len))
           (2 * s * (s - 1) + s * (4 * m + 2 * d_len))) = max C1 (max C2 C3) := by
    have hC1 : 2 * s * (s - 1) + s * (4 * (s - 1)) = C1 := by
      dsimp only [C1]
      have ha : 2 * s * (s - 1) = 2 * (s * (s - 1)) := Nat.mul_assoc 2 s (s - 1)
      have hb : s * (4 * (s - 1)) = 4 * (s * (s - 1)) := Nat.mul_left_comm s 4 (s - 1)
      have hc : 6 * s * (s - 1) = 6 * (s * (s - 1)) := Nat.mul_assoc 6 s (s - 1)
      omega
    have hC2 : 2 * s * (s - 1) + s * (2 * (m - 1) + 2 * (s - 1) + 3 * d_len) = C2 := by
      dsimp only [C2]
      have h2m : 2 * (m - 1) = 2 * m - 2 := by omega
      rw [h2m]
      have hsub2 : 4 * (s - 1) + 3 * d_len + 2 * m - 2 = (2 * m - 2) + 4 * (s - 1) + 3 * d_len := by omega
      rw [hsub2]
      simp only [Nat.mul_add, Nat.mul_assoc]
      have ha1 : s * (2 * (s - 1)) = 2 * (s * (s - 1)) := Nat.mul_left_comm s 2 (s - 1)
      have ha2 : s * (4 * (s - 1)) = 4 * (s * (s - 1)) := Nat.mul_left_comm s 4 (s - 1)
      have ha3 : s * (3 * d_len) = 3 * (s * d_len) := Nat.mul_left_comm s 3 d_len
      omega
    have hC3 : 2 * s * (s - 1) + s * (4 * m + 2 * d_len) = C3 := by
      dsimp only [C3]
      have ha0 : 2 * s * (s - 1) = 2 * (s * (s - 1)) := Nat.mul_assoc 2 s (s - 1)
      have ha1 : s * (4 * m) = 4 * (s * m) := Nat.mul_left_comm s 4 m
      have ha2 : s * (2 * d_len) = 2 * (s * d_len) := Nat.mul_left_comm s 2 d_len
      have ha3 : 2 * (s * (2 * m)) = 4 * (s * m) := by
        rw [Nat.mul_left_comm s 2 m, ← Nat.mul_assoc 2 2 (s * m)]
      have ha4 : 2 * s * ((s - 1) + d_len + 2 * m) =
          2 * (s * (s - 1)) + 2 * (s * d_len) + 2 * (s * (2 * m)) := by
        rw [Nat.mul_assoc 2 s _]
        simp only [Nat.mul_add]
      rw [Nat.mul_add s (4 * m) (2 * d_len), ha0, ha1, ha2, ha4, ha3]
      omega
    rw [hC1, hC2, hC3]
  have hdist : 2 * s * (s - 1) + s * max (4 * (s - 1)) (max (2 * (m - 1) + 2 * (s - 1) + 3 * d_len) (4 * m + 2 * d_len)) ≤
      max (2 * s * (s - 1) + s * (4 * (s - 1)))
        (max (2 * s * (s - 1) + s * (2 * (m - 1) + 2 * (s - 1) + 3 * d_len))
             (2 * s * (s - 1) + s * (4 * m + 2 * d_len))) := by
    by_cases h1 : 4 * (s - 1) ≤ max (2 * (m - 1) + 2 * (s - 1) + 3 * d_len) (4 * m + 2 * d_len)
    · rw [Nat.max_eq_right h1]
      by_cases h2 : 2 * (m - 1) + 2 * (s - 1) + 3 * d_len ≤ 4 * m + 2 * d_len
      · rw [Nat.max_eq_right h2]
        exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      · have h2' : 4 * m + 2 * d_len ≤ 2 * (m - 1) + 2 * (s - 1) + 3 * d_len := by omega
        rw [Nat.max_eq_left h2']
        exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    · have h1' : max (2 * (m - 1) + 2 * (s - 1) + 3 * d_len) (4 * m + 2 * d_len) ≤ 4 * (s - 1) := by omega
      rw [Nat.max_eq_left h1']
      exact Nat.le_max_left _ _
  exact Nat.le_trans hmul (Nat.le_trans (Nat.add_le_add_left hw _) (hmax ▸ hdist))

private theorem lin2_mulI (a0 a1 a2 b0 b1 b2 u c : Int) :
    (a0 + a1 * u + a2 * c) * (b0 + b1 * u + b2 * c) =
      a0 * b0 + (a0 * b1 + a1 * b0) * u + (a0 * b2 + a2 * b0) * c +
      (a1 * b1) * (u * u) + (a1 * b2 + a2 * b1) * (u * c) + (a2 * b2) * (c * c) := by
  have h1 : ∀ p q y : Int, p * (q * y) = (p * q) * y := fun p q y => (Int.mul_assoc p q y).symm
  have h2 : ∀ p q y : Int, (p * y) * q = (p * q) * y := fun p q y => Int.mul_right_comm p y q
  simp only [Int.add_mul, Int.mul_add, h1, h2]
  have hcu : c * u = u * c := Int.mul_comm c u
  have hm1 : (a1 * b2) * u * c = (a1 * b2) * (u * c) := Int.mul_assoc _ u c
  have hm2 : (a2 * b1) * c * u = (a2 * b1) * (u * c) := by rw [Int.mul_assoc _ c u, hcu]
  omega

private theorem quad2_mul_lin2I (d0 d1 d2 d3 d4 d5 b0 b1 b2 u c : Int) :
    (d0 + d1 * u + d2 * c + d3 * (u * u) + d4 * (u * c) + d5 * (c * c)) *
      (b0 + b1 * u + b2 * c) =
      d0 * b0 + (d0 * b1 + d1 * b0) * u + (d0 * b2 + d2 * b0) * c +
      (d1 * b1 + d3 * b0) * (u * u) + (d1 * b2 + d2 * b1 + d4 * b0) * (u * c) +
      (d2 * b2 + d5 * b0) * (c * c) +
      (d3 * b1) * (u * u * u) + (d3 * b2 + d4 * b1) * (u * u * c) +
      (d4 * b2 + d5 * b1) * (u * c * c) + (d5 * b2) * (c * c * c) := by
  have h1 : ∀ p q y : Int, p * (q * y) = (p * q) * y := fun p q y => (Int.mul_assoc p q y).symm
  have h2 : ∀ p q y : Int, (p * y) * q = (p * q) * y := fun p q y => Int.mul_right_comm p y q
  simp only [Int.add_mul, Int.mul_add, h1, h2]
  have hcu : c * u = u * c := Int.mul_comm c u
  have ha1 : (d1 * b2) * u * c = (d1 * b2) * (u * c) := Int.mul_assoc _ u c
  have ha2 : (d2 * b1) * c * u = (d2 * b1) * (u * c) := by rw [Int.mul_assoc _ c u, hcu]
  have ha3 : (d4 * b1) * (u * c) * u = (d4 * b1) * (u * u * c) := by
    rw [Int.mul_assoc _ (u * c) u, Int.mul_right_comm u c u]
  have ha4 : (d4 * b2) * (u * c) * c = (d4 * b2) * (u * c * c) := by
    rw [Int.mul_assoc _ (u * c) c, Int.mul_assoc u c c]
  have ha5 : (d5 * b1) * (c * c) * u = (d5 * b1) * (u * c * c) := by
    rw [Int.mul_assoc _ (c * c) u, Int.mul_comm (c * c) u, ← Int.mul_assoc u c c]
  omega

private theorem cub2_mul_lin2I (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 b0 b1 b2 u c : Int) :
    (e0 + e1 * u + e2 * c + e3 * (u * u) + e4 * (u * c) + e5 * (c * c) +
        e6 * (u * u * u) + e7 * (u * u * c) + e8 * (u * c * c) + e9 * (c * c * c)) *
      (b0 + b1 * u + b2 * c) =
      e0 * b0 + (e0 * b1 + e1 * b0) * u + (e0 * b2 + e2 * b0) * c +
      (e1 * b1 + e3 * b0) * (u * u) + (e1 * b2 + e2 * b1 + e4 * b0) * (u * c) +
      (e2 * b2 + e5 * b0) * (c * c) +
      (e3 * b1 + e6 * b0) * (u * u * u) + (e3 * b2 + e4 * b1 + e7 * b0) * (u * u * c) +
      (e4 * b2 + e5 * b1 + e8 * b0) * (u * c * c) + (e5 * b2 + e9 * b0) * (c * c * c) +
      (e6 * b1) * (u * u * u * u) + (e6 * b2 + e7 * b1) * (u * u * u * c) +
      (e7 * b2 + e8 * b1) * (u * u * c * c) + (e8 * b2 + e9 * b1) * (u * c * c * c) +
      (e9 * b2) * (c * c * c * c) := by
  have h1 : ∀ p q y : Int, p * (q * y) = (p * q) * y := fun p q y => (Int.mul_assoc p q y).symm
  have h2 : ∀ p q y : Int, (p * y) * q = (p * q) * y := fun p q y => Int.mul_right_comm p y q
  simp only [Int.add_mul, Int.mul_add, h1, h2]
  have hcu : c * u = u * c := Int.mul_comm c u
  have ha1 : (e1 * b2) * u * c = (e1 * b2) * (u * c) := Int.mul_assoc _ u c
  have ha2 : (e2 * b1) * c * u = (e2 * b1) * (u * c) := by rw [Int.mul_assoc _ c u, hcu]
  have ha3 : (e4 * b1) * (u * c) * u = (e4 * b1) * (u * u * c) := by
    rw [Int.mul_assoc _ (u * c) u, Int.mul_right_comm u c u]
  have ha4 : (e4 * b2) * (u * c) * c = (e4 * b2) * (u * c * c) := by
    rw [Int.mul_assoc _ (u * c) c, Int.mul_assoc u c c]
  have ha5 : (e5 * b1) * (c * c) * u = (e5 * b1) * (u * c * c) := by
    rw [Int.mul_assoc _ (c * c) u, Int.mul_comm (c * c) u, ← Int.mul_assoc u c c]
  have ha6 : (e7 * b1) * (u * u * c) * u = (e7 * b1) * (u * u * u * c) := by
    rw [Int.mul_assoc _ (u * u * c) u, Int.mul_right_comm (u * u) c u]
  have ha7 : (e7 * b2) * (u * u * c) * c = (e7 * b2) * (u * u * c * c) := by
    rw [Int.mul_assoc _ (u * u * c) c, Int.mul_assoc (u * u) c c]
  have ha8 : (e8 * b1) * (u * c * c) * u = (e8 * b1) * (u * u * c * c) := by
    rw [Int.mul_assoc _ (u * c * c) u, Int.mul_right_comm (u * c) c u, Int.mul_right_comm u c u]
  have ha9 : (e8 * b2) * (u * c * c) * c = (e8 * b2) * (u * c * c * c) := by
    rw [Int.mul_assoc _ (u * c * c) c, Int.mul_assoc (u * c) c c]
  have ha10 : (e9 * b1) * (c * c * c) * u = (e9 * b1) * (u * c * c * c) := by
    rw [Int.mul_assoc _ (c * c * c) u, Int.mul_comm (c * c * c) u,
      ← Int.mul_assoc u (c * c) c, ← Int.mul_assoc u c c]
  omega

private theorem concav_posI (A B Q Ms X : Int)
    (hMs : 0 < Ms) (hX0 : 0 ≤ X) (hXMs : X ≤ Ms) (hQ : 0 ≤ Q)
    (h0 : 0 < A) (hEnd : 0 < A + B * Ms - Q * (Ms * Ms)) :
    0 < A + B * X - Q * (X * X) := by
  have hid : Ms * (A + B * X - Q * (X * X)) =
      (Ms - X) * A + X * (A + B * Ms - Q * (Ms * Ms)) + Q * (Ms * X * (Ms - X)) := by
    have h1 : Ms * (B * X) = X * (B * Ms) := by
      calc Ms * (B * X) = (Ms * B) * X := (Int.mul_assoc Ms B X).symm
        _ = X * (Ms * B) := Int.mul_comm (Ms * B) X
        _ = X * (B * Ms) := by rw [Int.mul_comm Ms B]
    have h2 : Ms * (Q * (X * X)) = Q * (Ms * (X * X)) := Int.mul_left_comm Ms Q (X * X)
    have h3 : X * (Q * (Ms * Ms)) = Q * (X * (Ms * Ms)) := Int.mul_left_comm X Q (Ms * Ms)
    have h4 : Ms * (X * X) + Ms * X * (Ms - X) = X * (Ms * Ms) := by
      simp only [Int.mul_sub]
      have ha : Ms * X * Ms = X * (Ms * Ms) := by
        rw [Int.mul_comm Ms X, Int.mul_assoc X Ms Ms]
      have hb : Ms * X * X = Ms * (X * X) := Int.mul_assoc Ms X X
      omega
    have h5 : Q * (Ms * (X * X)) + Q * (Ms * X * (Ms - X)) = Q * (X * (Ms * Ms)) := by
      rw [← Int.mul_add, h4]
    have h6 : (Ms - X) * A + X * A = Ms * A := by
      rw [← Int.add_mul]; congr 1; omega
    have h7 : Ms * A + X * (B * Ms - Q * (Ms * Ms)) + Q * (Ms * X * (Ms - X)) =
        Ms * A + X * (B * Ms) - Q * (X * (Ms * Ms)) + Q * (Ms * X * (Ms - X)) := by
      rw [Int.mul_sub]; omega
    have h8 : Ms * (A + B * X - Q * (X * X)) = Ms * A + Ms * (B * X) - Ms * (Q * (X * X)) := by
      simp only [Int.mul_sub, Int.mul_add]
    have h9 : (Ms - X) * A + X * (A + B * Ms - Q * (Ms * Ms)) + Q * (Ms * X * (Ms - X)) =
        Ms * A + X * (B * Ms) - X * (Q * (Ms * Ms)) + Q * (Ms * X * (Ms - X)) := by
      have ha : X * (A + B * Ms - Q * (Ms * Ms)) = X * A + X * (B * Ms) - X * (Q * (Ms * Ms)) := by
        simp only [Int.mul_sub, Int.mul_add]
      rw [ha]; omega
    omega
  have t1 : 0 ≤ (Ms - X) * A := Int.mul_nonneg (by omega) (by omega)
  have t2 : 0 ≤ X * (A + B * Ms - Q * (Ms * Ms)) := Int.mul_nonneg hX0 (by omega)
  have t3 : 0 ≤ Q * (Ms * X * (Ms - X)) :=
    Int.mul_nonneg hQ (Int.mul_nonneg (Int.mul_nonneg (by omega) hX0) (by omega))
  have hstrict : 0 < (Ms - X) * A + X * (A + B * Ms - Q * (Ms * Ms)) + Q * (Ms * X * (Ms - X)) := by
    by_cases hXz : X = 0
    · subst hXz
      have : 0 < Ms * A := Int.mul_pos hMs h0
      simp only [Int.sub_zero, Int.zero_mul, Int.add_zero, Int.mul_zero]
      exact this
    · have hXp : 0 < X := by omega
      have hXp2 : 0 < X * (A + B * Ms - Q * (Ms * Ms)) := Int.mul_pos hXp hEnd
      omega
  have hprod : 0 < Ms * (A + B * X - Q * (X * X)) := by rw [hid]; exact hstrict
  have hnot : ¬ (A + B * X - Q * (X * X) ≤ 0) := by
    intro hle'
    have hprod_le : Ms * (A + B * X - Q * (X * X)) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle'
    omega
  omega

private theorem g_expr_bridgeI (m t s : Int) :
    let S := 2 * t
    let k := 2 * m - S - 2
    let degH_B_ub := (S - s) * (m + 1) - ((k + 1) * (m - 2) - s)
    let tot_degH := S * (k - 1)
    let g0 := 6 * (-k * k + 4 * k * m - 2 * k - 2 * m * m - m + 2)
    let g1 := 6 * tot_degH - 6 * degH_B_ub - 6 * s * (s - 1)
    let g2 := 6 * tot_degH - 6 * degH_B_ub - s * (4 * (s - 1) + 3 * (S - s) + 2 * m - 2)
    let g3 := 6 * tot_degH - 6 * degH_B_ub - 2 * s * ((s - 1) + (S - s) + 2 * m)
    g0 = 6 * tot_degH - 6 * (S * (m + 1) - (k + 1) * (m - 2)) ∧
    (k * k) * g1 = (k * k) * g0 + (6 * k * (m + 1)) * (k * s) - 6 * ((k * s) * (k * s)) ∧
    (k * k) * g2 = (k * k) * g0 + (k * (3 * k - 2 * m + 12)) * (k * s) - 1 * ((k * s) * (k * s)) ∧
    k * g3 = k * g0 + (2 * (k - m + 3)) * (k * s) - 0 * ((k * s) * (k * s)) := by
  intro S k degH_B_ub tot_degH g0 g1 g2 g3
  have hS : S = 2 * m - k - 2 := by dsimp only [S, k]; omega
  -- Rewrite everything in terms of (m, k, s) cleanly using lin2_mulI / quad2_mul_lin2I
  dsimp only [g0, g1, g2, g3, degH_B_ub, tot_degH]
  rw [hS]
  have h_km : (2 * m - k - 2) = (-2) + 2 * m + (-1) * k := by omega
  have hmk_comm : m * k = k * m := Int.mul_comm m k
  have h_tot : (2 * m - k - 2) * (k - 1) =
      2 + (-2) * m + (-1) * k + 0 * (m * m) + 2 * (m * k) + (-1) * (k * k) := by
    have hk1 : (k - 1) = (-1) + 0 * m + 1 * k := by omega
    have hmul := lin2_mulI (-2) 2 (-1) (-1) 0 1 m k
    rw [h_km, hk1]
    rw [hmul]
    simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]
    omega
  have h_db0 : (2 * m - k - 2) * (m + 1) - (k + 1) * (m - 2) =
      0 + (-1) * m + 1 * k + 2 * (m * m) + (-2) * (m * k) + 0 * (k * k) := by
    have hm1 : (m + 1) = 1 + 1 * m + 0 * k := by omega
    have hk1 : (k + 1) = 1 + 0 * m + 1 * k := by omega
    have hm2 : (m - 2) = (-2) + 1 * m + 0 * k := by omega
    have h1 : (2 * m - k - 2) * (m + 1) =
        ((-2) + 2 * m + (-1) * k) * (1 + 1 * m + 0 * k) := by rw [h_km, hm1]
    have h2 : (k + 1) * (m - 2) = (1 + 0 * m + 1 * k) * ((-2) + 1 * m + 0 * k) := by rw [hk1, hm2]
    rw [h1, h2, lin2_mulI (-2) 2 (-1) 1 1 0 m k, lin2_mulI 1 0 1 (-2) 1 0 m k]
    simp only [Int.zero_mul, Int.mul_zero, Int.one_mul, Int.add_zero]
    omega
  have hg0' : 6 * (-k * k + 4 * k * m - 2 * k - 2 * m * m - m + 2) =
      6 * ((2 * m - k - 2) * (k - 1)) - 6 * ((2 * m - k - 2) * (m + 1) - (k + 1) * (m - 2)) := by
    have hnegk : (-k) * k = -(k * k) := Int.neg_mul k k
    have h4km : 4 * k * m = 4 * (k * m) := Int.mul_assoc 4 k m
    have h2m2 : 2 * m * m = 2 * (m * m) := Int.mul_assoc 2 m m
    rw [h_tot, h_db0, hmk_comm, hnegk, h4km, h2m2]
    omega
  have hms_comm : s * m = m * s := Int.mul_comm s m
  have hks_comm : s * k = k * s := Int.mul_comm s k
  have h_s : ((2 * m - k - 2 - s) * (m + 1) - ((k + 1) * (m - 2) - s)) =
      ((2 * m - k - 2) * (m + 1) - (k + 1) * (m - 2)) - m * s := by
    simp only [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_one]
    rw [hms_comm]; omega
  refine ⟨hg0', ?_, ?_, ?_⟩
  · rw [h_s]
    have hdiff : 6 * ((2 * m - k - 2) * (k - 1)) -
        6 * ((2 * m - k - 2) * (m + 1) - (k + 1) * (m - 2) - m * s) - 6 * s * (s - 1) =
        6 * (-k * k + 4 * k * m - 2 * k - 2 * m * m - m + 2) + 6 * (m * s) - 6 * (s * s) + 6 * s := by
      have hs1 : 6 * s * (s - 1) = 6 * (s * s) - 6 * s := by
        simp only [Int.mul_sub, Int.mul_one, Int.mul_assoc]
      have hs6 : 6 * ((2 * m - k - 2) * (m + 1) - (k + 1) * (m - 2) - m * s) =
          6 * ((2 * m - k - 2) * (m + 1) - (k + 1) * (m - 2)) - 6 * (m * s) := by
        rw [Int.mul_sub]
      rw [hs1, hs6, hg0']
      omega
    have hsq : (k * k) * (s * s) = (k * s) * (k * s) := by
      rw [Int.mul_assoc k k (s * s), Int.mul_left_comm k s s, ← Int.mul_assoc k s (k * s)]
    have hks : (k * k) * (6 * s) = 6 * (k * (k * s)) := by
      rw [Int.mul_left_comm (k * k) 6 s, Int.mul_assoc k k s]
    have hm1 : (k * k) * (6 * (m * s)) = 6 * (k * k * (m * s)) := Int.mul_left_comm (k * k) 6 (m * s)
    have h_l : (6 * k * (m + 1)) * (k * s) = 6 * (k * k * (m * s)) + 6 * (k * (k * s)) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_one]
      have ha : 6 * k * m * (k * s) = 6 * (k * k * (m * s)) := by
        rw [Int.mul_assoc (6 * k) m (k * s), Int.mul_left_comm m k s, ← Int.mul_assoc (6 * k) k (m * s),
          Int.mul_assoc 6 k k, Int.mul_assoc 6 (k * k) (m * s)]
      have hb : 6 * k * (k * s) = 6 * (k * (k * s)) := Int.mul_assoc 6 k (k * s)
      omega
    have h_6sq : (k * k) * (6 * (s * s)) = 6 * ((k * s) * (k * s)) := by
      rw [Int.mul_left_comm (k * k) 6 (s * s), hsq]
    rw [hdiff, Int.mul_add, Int.mul_sub, Int.mul_add, hm1, h_6sq, hks, h_l]
    omega
  · rw [h_s]
    have hF2 : s * (4 * (s - 1) + 3 * (2 * m - k - 2 - s) + 2 * m - 2) =
        s * s + (8 * m - 3 * k - 12) * s := by
      have h1 : 4 * (s - 1) + 3 * (2 * m - k - 2 - s) + 2 * m - 2 = s + (8 * m - 3 * k - 12) := by omega
      rw [h1, Int.mul_add, Int.mul_comm s (8 * m - 3 * k - 12)]
    rw [hF2]
    have hdiff : 6 * ((2 * m - k - 2) * (k - 1)) -
        6 * ((2 * m - k - 2) * (m + 1) - (k + 1) * (m - 2) - m * s) - (s * s + (8 * m - 3 * k - 12) * s) =
        6 * (-k * k + 4 * k * m - 2 * k - 2 * m * m - m + 2) + (3 * k - 2 * m + 12) * s - s * s := by
      have hsub1 : (8 * m - 3 * k - 12) * s = 8 * (m * s) - 3 * (k * s) - 12 * s := by
        simp only [Int.sub_mul, Int.mul_assoc]
      have hsub2 : (3 * k - 2 * m + 12) * s = 3 * (k * s) - 2 * (m * s) + 12 * s := by
        simp only [Int.add_mul, Int.sub_mul, Int.mul_assoc]
      have hs6 : 6 * ((2 * m - k - 2) * (m + 1) - (k + 1) * (m - 2) - m * s) =
          6 * ((2 * m - k - 2) * (m + 1) - (k + 1) * (m - 2)) - 6 * (m * s) := by
        rw [Int.mul_sub]
      rw [hsub1, hsub2, hs6, hg0']
      omega
    rw [hdiff, Int.mul_sub, Int.mul_add]
    have hsq : (k * k) * (s * s) = (k * s) * (k * s) := by
      rw [Int.mul_assoc k k (s * s), Int.mul_left_comm k s s, ← Int.mul_assoc k s (k * s)]
    have hmul : (k * k) * ((3 * k - 2 * m + 12) * s) = (k * (3 * k - 2 * m + 12)) * (k * s) := by
      calc (k * k) * ((3 * k - 2 * m + 12) * s)
          = k * (k * ((3 * k - 2 * m + 12) * s)) := Int.mul_assoc k k _
        _ = k * ((3 * k - 2 * m + 12) * (k * s)) := by rw [Int.mul_left_comm k (3 * k - 2 * m + 12) s]
        _ = (k * (3 * k - 2 * m + 12)) * (k * s) := (Int.mul_assoc k (3 * k - 2 * m + 12) (k * s)).symm
    rw [hsq, hmul]
    omega
  · rw [h_s]
    have hF3 : 2 * s * ((s - 1) + (2 * m - k - 2 - s) + 2 * m) = (8 * m - 2 * k - 6) * s := by
      have h1 : (s - 1) + (2 * m - k - 2 - s) + 2 * m = 4 * m - k - 3 := by omega
      rw [h1, Int.mul_assoc 2 s _, Int.mul_comm s _, ← Int.mul_assoc 2 (4 * m - k - 3) s]
      have h2 : 2 * (4 * m - k - 3) = 8 * m - 2 * k - 6 := by omega
      rw [h2]
    rw [hF3]
    have hdiff : 6 * ((2 * m - k - 2) * (k - 1)) -
        6 * ((2 * m - k - 2) * (m + 1) - (k + 1) * (m - 2) - m * s) - (8 * m - 2 * k - 6) * s =
        6 * (-k * k + 4 * k * m - 2 * k - 2 * m * m - m + 2) + (2 * k - 2 * m + 6) * s := by
      have hsub1 : (8 * m - 2 * k - 6) * s = 8 * (m * s) - 2 * (k * s) - 6 * s := by
        simp only [Int.sub_mul, Int.mul_assoc]
      have hsub2 : (2 * k - 2 * m + 6) * s = 2 * (k * s) - 2 * (m * s) + 6 * s := by
        simp only [Int.add_mul, Int.sub_mul, Int.mul_assoc]
      have hs6 : 6 * ((2 * m - k - 2) * (m + 1) - (k + 1) * (m - 2) - m * s) =
          6 * ((2 * m - k - 2) * (m + 1) - (k + 1) * (m - 2)) - 6 * (m * s) := by
        rw [Int.mul_sub]
      rw [hsub1, hsub2, hs6, hg0']
      omega
    rw [hdiff, Int.mul_add, Int.zero_mul, Int.sub_zero]
    have hmul : k * ((2 * k - 2 * m + 6) * s) = (2 * (k - m + 3)) * (k * s) := by
      have h1 : 2 * k - 2 * m + 6 = 2 * (k - m + 3) := by omega
      rw [h1, ← Int.mul_assoc k (2 * (k - m + 3)) s, Int.mul_comm k (2 * (k - m + 3)),
        Int.mul_assoc (2 * (k - m + 3)) k s]
    rw [hmul]

private theorem deg2_pos_of_nonneg (a0 a1 a2 a3 a4 a5 u c u2 uc c2 : Int)
    (ha0 : 0 < a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5)
    (hu : 0 ≤ u) (hc : 0 ≤ c) (hu2 : 0 ≤ u2) (huc : 0 ≤ uc) (hc2 : 0 ≤ c2) :
    0 < a0 + a1 * u + a2 * c + a3 * u2 + a4 * uc + a5 * c2 := by
  have h1 := Int.mul_nonneg ha1 hu
  have h2 := Int.mul_nonneg ha2 hc
  have h3 := Int.mul_nonneg ha3 hu2
  have h4 := Int.mul_nonneg ha4 huc
  have h5 := Int.mul_nonneg ha5 hc2
  omega

private theorem deg3_pos_of_nonneg (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 u c u2 uc c2 u3 u2c uc2 c3 : Int)
    (ha0 : 0 < a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5)
    (ha6 : 0 ≤ a6) (ha7 : 0 ≤ a7) (ha8 : 0 ≤ a8) (ha9 : 0 ≤ a9)
    (hu : 0 ≤ u) (hc : 0 ≤ c) (hu2 : 0 ≤ u2) (huc : 0 ≤ uc) (hc2 : 0 ≤ c2)
    (hu3 : 0 ≤ u3) (hu2c : 0 ≤ u2c) (huc2 : 0 ≤ uc2) (hc3 : 0 ≤ c3) :
    0 < a0 + a1 * u + a2 * c + a3 * u2 + a4 * uc + a5 * c2 + a6 * u3 + a7 * u2c + a8 * uc2 + a9 * c3 := by
  have h1 := Int.mul_nonneg ha1 hu; have h2 := Int.mul_nonneg ha2 hc
  have h3 := Int.mul_nonneg ha3 hu2; have h4 := Int.mul_nonneg ha4 huc
  have h5 := Int.mul_nonneg ha5 hc2; have h6 := Int.mul_nonneg ha6 hu3
  have h7 := Int.mul_nonneg ha7 hu2c; have h8 := Int.mul_nonneg ha8 huc2
  have h9 := Int.mul_nonneg ha9 hc3
  omega

private theorem deg4_pos_of_nonneg
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Int)
    (u c u2 uc c2 u3 u2c uc2 c3 u4 u3c u2c2 uc3 c4 : Int)
    (ha0 : 0 < a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5)
    (ha6 : 0 ≤ a6) (ha7 : 0 ≤ a7) (ha8 : 0 ≤ a8) (ha9 : 0 ≤ a9) (ha10 : 0 ≤ a10)
    (ha11 : 0 ≤ a11) (ha12 : 0 ≤ a12) (ha13 : 0 ≤ a13) (ha14 : 0 ≤ a14)
    (hu : 0 ≤ u) (hc : 0 ≤ c) (hu2 : 0 ≤ u2) (huc : 0 ≤ uc) (hc2 : 0 ≤ c2)
    (hu3 : 0 ≤ u3) (hu2c : 0 ≤ u2c) (huc2 : 0 ≤ uc2) (hc3 : 0 ≤ c3)
    (hu4 : 0 ≤ u4) (hu3c : 0 ≤ u3c) (hu2c2 : 0 ≤ u2c2) (huc3 : 0 ≤ uc3) (hc4 : 0 ≤ c4) :
    0 < a0 + a1 * u + a2 * c + a3 * u2 + a4 * uc + a5 * c2 + a6 * u3 + a7 * u2c +
        a8 * uc2 + a9 * c3 + a10 * u4 + a11 * u3c + a12 * u2c2 + a13 * uc3 + a14 * c4 := by
  have h1 := Int.mul_nonneg ha1 hu; have h2 := Int.mul_nonneg ha2 hc
  have h3 := Int.mul_nonneg ha3 hu2; have h4 := Int.mul_nonneg ha4 huc
  have h5 := Int.mul_nonneg ha5 hc2; have h6 := Int.mul_nonneg ha6 hu3
  have h7 := Int.mul_nonneg ha7 hu2c; have h8 := Int.mul_nonneg ha8 huc2
  have h9 := Int.mul_nonneg ha9 hc3; have h10 := Int.mul_nonneg ha10 hu4
  have h11 := Int.mul_nonneg ha11 hu3c; have h12 := Int.mul_nonneg ha12 hu2c2
  have h13 := Int.mul_nonneg ha13 huc3; have h14 := Int.mul_nonneg ha14 hc4
  omega

private theorem eval_KM_poly_137 (u c : Int) (hu : 0 ≤ u) (hc : 0 ≤ c) (hc_ub : c ≤ 7 * (96 + u)) :
    let K := 5848 + 63 * u + c
    let M := 9600 + 100 * u
    0 < -6 * (K * K) + 24 * (K * M) - 1200 * K - 12 * (M * M) - 600 * M + 120000 ∧
    0 < -12 * (K * K * K * K) + 30 * (K * K * K * M) - 3000 * (K * K * K) - 12 * (K * K * M * M) +
        1800 * (K * K * M) - 600 * (K * M * M) + 180000 * (K * M) - 60000 * (M * M) ∧
    0 < -10 * (K * K * K * K) + 31 * (K * K * K * M) - 2900 * (K * K * K) - 15 * (K * K * M * M) +
        1500 * (K * K * M) - 10000 * (K * K) - 400 * (K * M * M) + 140000 * (K * M) - 10000 * (M * M) := by
  intro K M
  have hK' : K = 5848 + 63 * u + 1 * c := by dsimp only [K]; omega
  have hM' : M = 9600 + 100 * u + 0 * c := by dsimp only [M]; omega
  have hK2 : K * K = 34199104 + 736848 * u + 11696 * c + 3969 * (u * u) + 126 * (u * c) + 1 * (c * c) := by
    simpa [K] using lin2_mulI 5848 63 1 5848 63 1 u c
  have hM2 : M * M = 92160000 + 1920000 * u + 0 * c + 10000 * (u * u) + 0 * (u * c) + 0 * (c * c) := by
    simpa [M] using lin2_mulI 9600 100 0 9600 100 0 u c
  have hKM : K * M = 56140800 + 1189600 * u + 9600 * c + 6300 * (u * u) + 100 * (u * c) + 0 * (c * c) := by
    simpa [K, M] using lin2_mulI 5848 63 1 9600 100 0 u c
  have hK3 : K * K * K =
      (34199104 * 5848) +
      (34199104 * 63 + 736848 * 5848) * u +
      (34199104 * 1 + 11696 * 5848) * c +
      (736848 * 63 + 3969 * 5848) * (u * u) +
      (736848 * 1 + 11696 * 63 + 126 * 5848) * (u * c) +
      (11696 * 1 + 1 * 5848) * (c * c) +
      (3969 * 63) * (u * u * u) +
      (3969 * 1 + 126 * 63) * (u * u * c) +
      (126 * 1 + 1 * 63) * (u * c * c) +
      (1 * 1) * (c * c * c) := by
    rw [hK2, hK']; exact quad2_mul_lin2I 34199104 736848 11696 3969 126 1 5848 63 1 u c
  have hK3M : K * K * K * M =
      (199996360192 * 9600) +
      (199996360192 * 100 + 6463630656 * 9600) * u +
      (102597312 * 9600) * c +
      (6463630656 * 100 + 69632136 * 9600) * (u * u) +
      (102597312 * 100 + 2210544 * 9600) * (u * c) +
      (17544 * 9600) * (c * c) +
      (69632136 * 100 + 250047 * 9600) * (u * u * u) +
      (2210544 * 100 + 11907 * 9600) * (u * u * c) +
      (17544 * 100 + 189 * 9600) * (u * c * c) +
      (1 * 9600) * (c * c * c) +
      (250047 * 100) * (u * u * u * u) +
      (11907 * 100) * (u * u * u * c) +
      (189 * 100) * (u * u * c * c) +
      (1 * 100) * (u * c * c * c) +
      0 * (c * c * c * c) := by
    have hK3s : K * K * K = 199996360192 + 6463630656 * u + 102597312 * c +
        69632136 * (u * u) + 2210544 * (u * c) + 17544 * (c * c) +
        250047 * (u * u * u) + 11907 * (u * u * c) + 189 * (u * c * c) + 1 * (c * c * c) := by
      rw [hK3]; omega
    rw [hK3s, hM']; exact cub2_mul_lin2I 199996360192 6463630656 102597312 69632136 2210544 17544
      250047 11907 189 1 9600 100 0 u c
  have hK4 : K * K * K * K =
      (199996360192 * 5848) +
      (199996360192 * 63 + 6463630656 * 5848) * u +
      (199996360192 * 1 + 102597312 * 5848) * c +
      (6463630656 * 63 + 69632136 * 5848) * (u * u) +
      (6463630656 * 1 + 102597312 * 63 + 2210544 * 5848) * (u * c) +
      (102597312 * 1 + 17544 * 5848) * (c * c) +
      (69632136 * 63 + 250047 * 5848) * (u * u * u) +
      (69632136 * 1 + 2210544 * 63 + 11907 * 5848) * (u * u * c) +
      (2210544 * 1 + 17544 * 63 + 189 * 5848) * (u * c * c) +
      (17544 * 1 + 1 * 5848) * (c * c * c) +
      (250047 * 63) * (u * u * u * u) +
      (250047 * 1 + 11907 * 63) * (u * u * u * c) +
      (11907 * 1 + 189 * 63) * (u * u * c * c) +
      (189 * 1 + 1 * 63) * (u * c * c * c) +
      (1 * 1) * (c * c * c * c) := by
    have hK3s : K * K * K = 199996360192 + 6463630656 * u + 102597312 * c +
        69632136 * (u * u) + 2210544 * (u * c) + 17544 * (c * c) +
        250047 * (u * u * u) + 11907 * (u * u * c) + 189 * (u * c * c) + 1 * (c * c * c) := by
      rw [hK3]; omega
    rw [hK3s, hK']; exact cub2_mul_lin2I 199996360192 6463630656 102597312 69632136 2210544 17544
      250047 11907 189 1 5848 63 1 u c
  have hK2M : K * K * M =
      (34199104 * 9600) +
      (34199104 * 100 + 736848 * 9600) * u +
      (11696 * 9600) * c +
      (736848 * 100 + 3969 * 9600) * (u * u) +
      (11696 * 100 + 126 * 9600) * (u * c) +
      (1 * 9600) * (c * c) +
      (3969 * 100) * (u * u * u) +
      (126 * 100) * (u * u * c) +
      (1 * 100) * (u * c * c) +
      0 * (c * c * c) := by
    rw [hK2, hM']; exact quad2_mul_lin2I 34199104 736848 11696 3969 126 1 9600 100 0 u c
  have hKM2 : K * M * M =
      (56140800 * 9600) +
      (56140800 * 100 + 1189600 * 9600) * u +
      (9600 * 9600) * c +
      (1189600 * 100 + 6300 * 9600) * (u * u) +
      (9600 * 100 + 100 * 9600) * (u * c) +
      0 * (c * c) +
      (6300 * 100) * (u * u * u) +
      (100 * 100) * (u * u * c) +
      0 * (u * c * c) +
      0 * (c * c * c) := by
    rw [hKM, hM']; exact quad2_mul_lin2I 56140800 1189600 9600 6300 100 0 9600 100 0 u c
  have hK2M2 : K * K * M * M =
      (328311398400 * 9600) +
      (328311398400 * 100 + 10493651200 * 9600) * u +
      (112281600 * 9600) * c +
      (10493651200 * 100 + 111787200 * 9600) * (u * u) +
      (112281600 * 100 + 2379200 * 9600) * (u * c) +
      (9600 * 9600) * (c * c) +
      (111787200 * 100 + 396900 * 9600) * (u * u * u) +
      (2379200 * 100 + 12600 * 9600) * (u * u * c) +
      (9600 * 100 + 100 * 9600) * (u * c * c) +
      0 * (c * c * c) +
      (396900 * 100) * (u * u * u * u) +
      (12600 * 100) * (u * u * u * c) +
      (100 * 100) * (u * u * c * c) +
      0 * (u * c * c * c) + 0 * (c * c * c * c) := by
    have hK2Ms : K * K * M = 328311398400 + 10493651200 * u + 112281600 * c +
        111787200 * (u * u) + 2379200 * (u * c) + 9600 * (c * c) +
        396900 * (u * u * u) + 12600 * (u * u * c) + 100 * (u * c * c) + 0 * (c * c * c) := by
      rw [hK2M]; omega
    rw [hK2Ms, hM']; exact cub2_mul_lin2I 328311398400 10493651200 112281600 111787200 2379200 9600
      396900 12600 100 0 9600 100 0 u c
  -- Also express K * M * M in K * M * M = (K * M) * M, and notice K * K * M * M = (K * K * M) * M!
  -- Nonnegativity of monomials:
  have hu2 : 0 ≤ u * u := Int.mul_nonneg hu hu
  have hc2 : 0 ≤ c * c := Int.mul_nonneg hc hc
  have huc : 0 ≤ u * c := Int.mul_nonneg hu hc
  have hu3 : 0 ≤ u * u * u := Int.mul_nonneg hu2 hu
  have hu2c : 0 ≤ u * u * c := Int.mul_nonneg hu2 hc
  have huc2 : 0 ≤ u * c * c := Int.mul_nonneg huc hc
  have hc3 : 0 ≤ c * c * c := Int.mul_nonneg hc2 hc
  have hu4 : 0 ≤ u * u * u * u := Int.mul_nonneg hu3 hu
  have hu3c : 0 ≤ u * u * u * c := Int.mul_nonneg hu3 hc
  have hu2c2 : 0 ≤ u * u * c * c := Int.mul_nonneg hu2c hc
  have huc3 : 0 ≤ u * c * c * c := Int.mul_nonneg huc2 hc
  have hc4 : 0 ≤ c * c * c * c := Int.mul_nonneg hc3 hc
  -- Bound negative monomials using c ≤ 7 * (96 + u):
  have hb_c2 : c * c ≤ 672 * c + 7 * (u * c) := by
    have h1 : (c * c) ≤ (7 * (96 + u)) * c := Int.mul_le_mul_of_nonneg_right hc_ub hc
    have h2 : (7 * (96 + u)) * c = 672 * c + 7 * (u * c) := by
      simp only [Int.mul_add, Int.add_mul]
      rw [Int.mul_assoc 7 u c]
      omega
    omega
  have hc_ub_sq : c * c ≤ 49 * (9216 + 192 * u + u * u) := by
    have h1 : c * c ≤ (7 * (96 + u)) * (7 * (96 + u)) :=
      Int.mul_le_mul hc_ub hc_ub hc (by omega)
    have h2 : (7 * (96 + u)) * (7 * (96 + u)) = 49 * (9216 + 192 * u + u * u) := by
      have hm := lin2_mulI 672 7 0 672 7 0 u c
      have h7 : 672 + 7 * u + 0 * c = 7 * (96 + u) := by omega
      rw [← h7, hm]
      omega
    omega
  have hb_c4 : c * c * c * c ≤ 451584 * (c * c) + 9408 * (u * c * c) + 49 * (u * u * c * c) := by
    have hassoc : c * c * c * c = (c * c) * (c * c) := by rw [Int.mul_assoc (c * c) c c]
    have h1 : (c * c) * (c * c) ≤ (49 * (9216 + 192 * u + u * u)) * (c * c) :=
      Int.mul_le_mul_of_nonneg_right hc_ub_sq hc2
    have h2 : (49 * (9216 + 192 * u + u * u)) * (c * c) =
        451584 * (c * c) + 9408 * (u * c * c) + 49 * (u * u * c * c) := by
      simp only [Int.mul_add, Int.add_mul]
      have h0 : 49 * 9216 * (c * c) = 451584 * (c * c) := by omega
      have h1' : 49 * (192 * u) * (c * c) = 9408 * (u * c * c) := by
        rw [← Int.mul_assoc 49 192 u, Int.mul_assoc (49 * 192) u (c * c), ← Int.mul_assoc u c c]; omega
      have h2' : 49 * (u * u) * (c * c) = 49 * (u * u * c * c) := by
        rw [Int.mul_assoc 49 (u * u) (c * c), ← Int.mul_assoc (u * u) c c]
      omega
    rw [hassoc]; omega
  have hb_uc3 : u * c * c * c ≤ 672 * (u * c * c) + 7 * (u * u * c * c) := by
    have h3 : (u * c * c) * c ≤ (7 * (96 + u) * (u * c)) * c := by
      have ha : (u * c * c) * c = (u * c) * (c * c) := by rw [Int.mul_assoc (u * c) c c]
      have hb : (7 * (96 + u) * (u * c)) * c = (u * c) * (672 * c + 7 * (u * c)) := by
        rw [Int.mul_comm (7 * (96 + u)) (u * c), Int.mul_assoc (u * c) (7 * (96 + u)) c]
        have hx : (7 * (96 + u)) * c = 672 * c + 7 * (u * c) := by
          simp only [Int.mul_add, Int.add_mul]
          rw [Int.mul_assoc 7 u c]
          omega
        rw [hx]
      rw [ha, hb]
      exact Int.mul_le_mul_of_nonneg_left hb_c2 huc
    have h4 : (7 * (96 + u) * (u * c)) * c = 672 * (u * c * c) + 7 * (u * u * c * c) := by
      simp only [Int.mul_add, Int.add_mul]
      have a1 : 7 * 96 * (u * c) * c = 672 * (u * c * c) := by
        rw [Int.mul_assoc (7 * 96) (u * c) c]; omega
      have a2 : 7 * u * (u * c) * c = 7 * (u * u * c * c) := by
        rw [Int.mul_assoc 7 u (u * c), ← Int.mul_assoc u u c, Int.mul_assoc 7 (u * u * c) c]
      omega
    omega
  refine ⟨?_, ?_, ?_⟩
  · -- g0
    have heq : -6 * (K * K) + 24 * (K * M) - 1200 * K - 12 * (M * M) - 600 * M + 120000 =
        23606976 + 953712 * u + 159024 * c + 7386 * (u * u) + 1644 * (u * c) + (-6) * (c * c) := by
      clear hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hc4 hb_c2 hc_ub_sq hb_c4 hb_uc3
      rw [hK2, hKM, hM2]; omega
    have hlb := deg2_pos_of_nonneg 23606976 953712 154992 7386 1602 0 u c (u * u) (u * c) (c * c)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hu hc hu2 huc hc2
    have hcc : -4032 * c - 42 * (u * c) ≤ (-6) * (c * c) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hb_c2 (show (0 : Int) ≤ 6 by omega)
      clear heq hlb hK2 hM2 hKM hK3 hK3M hK4 hK2M hKM2 hK2M2 hK' hM' K M hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hc4 hc_ub_sq hb_c4 hb_uc3
      omega
    rw [heq]
    clear heq hK2 hM2 hKM hK3 hK3M hK4 hK2M hKM2 hK2M2 hK' hM' K M hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hc4 hb_c2 hc_ub_sq hb_c4 hb_uc3
    omega
  · -- g1
    have heq : -12 * (K * K * K * K) + 30 * (K * K * K * M) - 3000 * (K * K * K) -
        12 * (K * K * M * M) + 1800 * (K * K * M) - 600 * (K * M * M) +
        180000 * (K * M) - 60000 * (M * M) =
        5414710239326208 + 243259484155392 * u + 6854107190784 * c + 4086861256128 * (u * u) +
        221869504512 * (u * c) + 1449064512 * (c * c) + 30439509912 * (u * u * u) +
        2392904472 * (u * u * c) + 30583944 * (u * c * c) + 4296 * (c * c * c) +
        84825468 * (u * u * u * u) + 8598744 * (u * u * u * c) + 161232 * (u * u * c * c) +
        (-24) * (u * c * c * c) + (-12) * (c * c * c * c) := by
      clear hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hc4 hb_c2 hc_ub_sq hb_c4 hb_uc3
      rw [hK4, hK3M, hK3, hK2M2, hK2M, hKM2, hKM, hM2]; omega
    have hlb := deg4_pos_of_nonneg
      5414710239326208 243259484155392 6854107190784 4086861256128 221869504512
      1443645504 30439509912 2392904472 30454920 4296 84825468 8598744 160476 0 0
      u c (u * u) (u * c) (c * c) (u * u * u) (u * u * c) (u * c * c) (c * c * c)
      (u * u * u * u) (u * u * u * c) (u * u * c * c) (u * c * c * c) (c * c * c * c)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hu hc hu2 huc hc2 hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hc4
    have hb1 : -16128 * (u * c * c) - 168 * (u * u * c * c) ≤ (-24) * (u * c * c * c) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hb_uc3 (show (0 : Int) ≤ 24 by omega)
      clear heq hlb hK2 hM2 hKM hK3 hK3M hK4 hK2M hKM2 hK2M2 hK' hM' K M hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hc4 hb_c2 hc_ub_sq hb_c4
      omega
    have hb2 : -5419008 * (c * c) - 112896 * (u * c * c) - 588 * (u * u * c * c) ≤ (-12) * (c * c * c * c) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hb_c4 (show (0 : Int) ≤ 12 by omega)
      clear heq hlb hb1 hK2 hM2 hKM hK3 hK3M hK4 hK2M hKM2 hK2M2 hK' hM' K M hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hc4 hb_c2 hc_ub_sq hb_uc3
      omega
    have hcmp :
        5414710239326208 + 243259484155392 * u + 6854107190784 * c + 4086861256128 * (u * u) +
        221869504512 * (u * c) + 1443645504 * (c * c) + 30439509912 * (u * u * u) +
        2392904472 * (u * u * c) + 30454920 * (u * c * c) + 4296 * (c * c * c) +
        84825468 * (u * u * u * u) + 8598744 * (u * u * u * c) + 160476 * (u * u * c * c) +
        0 * (u * c * c * c) + 0 * (c * c * c * c) ≤
        5414710239326208 + 243259484155392 * u + 6854107190784 * c + 4086861256128 * (u * u) +
        221869504512 * (u * c) + 1449064512 * (c * c) + 30439509912 * (u * u * u) +
        2392904472 * (u * u * c) + 30583944 * (u * c * c) + 4296 * (c * c * c) +
        84825468 * (u * u * u * u) + 8598744 * (u * u * u * c) + 161232 * (u * u * c * c) +
        (-24) * (u * c * c * c) + (-12) * (c * c * c * c) := by
      clear heq hlb hK2 hM2 hKM hK3 hK3M hK4 hK2M hKM2 hK2M2 hK' hM' K M hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hc4 hb_c2 hc_ub_sq hb_c4 hb_uc3
      omega
    rw [heq]; exact Int.lt_of_lt_of_le hlb hcmp
  · -- g2
    have heq : -10 * (K * K * K * K) + 31 * (K * K * K * M) - 2900 * (K * K * K) -
        15 * (K * K * M * M) + 1500 * (K * K * M) - 10000 * (K * K) - 400 * (K * M * M) +
        140000 * (K * M) - 10000 * (M * M) =
        249781381514240 + 26343729154560 * u + 6199808478720 * c + 672484396240 * (u * u) +
        202740097760 * (u * c) + 1750260560 * (c * c) + 6566428260 * (u * u * u) +
        2208093860 * (u * u * c) + 37223820 * (u * c * c) + 60780 * (c * c * c) +
        22266090 * (u * u * u * u) + 8009820 * (u * u * u * c) + 197760 * (u * u * c * c) +
        580 * (u * c * c * c) + (-10) * (c * c * c * c) := by
      clear hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hc4 hb_c2 hc_ub_sq hb_c4 hb_uc3
      rw [hK4, hK3M, hK3, hK2M2, hK2M, hK2, hKM2, hKM, hM2]; omega
    have hlb := deg4_pos_of_nonneg
      249781381514240 26343729154560 6199808478720 672484396240 202740097760
      1745744720 6566428260 2208093860 37129740 60780 22266090 8009820 197270 580 0
      u c (u * u) (u * c) (c * c) (u * u * u) (u * u * c) (u * c * c) (c * c * c)
      (u * u * u * u) (u * u * u * c) (u * u * c * c) (u * c * c * c) (c * c * c * c)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hu hc hu2 huc hc2 hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hc4
    have hb2 : -4515840 * (c * c) - 94080 * (u * c * c) - 490 * (u * u * c * c) ≤ (-10) * (c * c * c * c) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hb_c4 (show (0 : Int) ≤ 10 by omega)
      clear heq hlb hK2 hM2 hKM hK3 hK3M hK4 hK2M hKM2 hK2M2 hK' hM' K M hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hc4 hb_c2 hc_ub_sq hb_uc3
      omega
    have hcmp :
        249781381514240 + 26343729154560 * u + 6199808478720 * c + 672484396240 * (u * u) +
        202740097760 * (u * c) + 1745744720 * (c * c) + 6566428260 * (u * u * u) +
        2208093860 * (u * u * c) + 37129740 * (u * c * c) + 60780 * (c * c * c) +
        22266090 * (u * u * u * u) + 8009820 * (u * u * u * c) + 197270 * (u * u * c * c) +
        580 * (u * c * c * c) + 0 * (c * c * c * c) ≤
        249781381514240 + 26343729154560 * u + 6199808478720 * c + 672484396240 * (u * u) +
        202740097760 * (u * c) + 1750260560 * (c * c) + 6566428260 * (u * u * u) +
        2208093860 * (u * u * c) + 37223820 * (u * c * c) + 60780 * (c * c * c) +
        22266090 * (u * u * u * u) + 8009820 * (u * u * u * c) + 197760 * (u * u * c * c) +
        580 * (u * c * c * c) + (-10) * (c * c * c * c) := by
      clear heq hlb hK2 hM2 hKM hK3 hK3M hK4 hK2M hKM2 hK2M2 hK' hM' K M hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hc4 hb_c2 hc_ub_sq hb_c4 hb_uc3
      omega
    rw [heq]; exact Int.lt_of_lt_of_le hlb hcmp

private theorem eval_g3_poly_137 (u c : Int) (hu : 0 ≤ u) (hc : 0 ≤ c) (hc_ub : c ≤ 7 * (115 + u)) :
    let K := 7045 + 63 * u + c
    let M := 11500 + 100 * u
    0 < -8 * (K * K * K) + 28 * (K * K * M) - 2000 * (K * K) - 14 * (K * M * M) +
        400 * (K * M) + 60000 * K - 200 * (M * M) + 60000 * M := by
  intro K M
  have hK' : K = 7045 + 63 * u + 1 * c := by dsimp only [K]; omega
  have hM' : M = 11500 + 100 * u + 0 * c := by dsimp only [M]; omega
  have hK2 : K * K = 49632025 + 887670 * u + 14090 * c + 3969 * (u * u) + 126 * (u * c) + 1 * (c * c) := by
    simpa [K] using lin2_mulI 7045 63 1 7045 63 1 u c
  have hM2 : M * M = 132250000 + 2300000 * u + 0 * c + 10000 * (u * u) + 0 * (u * c) + 0 * (c * c) := by
    simpa [M] using lin2_mulI 11500 100 0 11500 100 0 u c
  have hKM : K * M = 81017500 + 1429000 * u + 11500 * c + 6300 * (u * u) + 100 * (u * c) + 0 * (c * c) := by
    simpa [K, M] using lin2_mulI 7045 63 1 11500 100 0 u c
  have hK3 : K * K * K =
      (49632025 * 7045) +
      (49632025 * 63 + 887670 * 7045) * u +
      (49632025 * 1 + 14090 * 7045) * c +
      (887670 * 63 + 3969 * 7045) * (u * u) +
      (887670 * 1 + 14090 * 63 + 126 * 7045) * (u * c) +
      (14090 * 1 + 1 * 7045) * (c * c) +
      (3969 * 63) * (u * u * u) +
      (3969 * 1 + 126 * 63) * (u * u * c) +
      (126 * 1 + 1 * 63) * (u * c * c) +
      (1 * 1) * (c * c * c) := by
    rw [hK2, hK']; exact quad2_mul_lin2I 49632025 887670 14090 3969 126 1 7045 63 1 u c
  have hK2M : K * K * M =
      (49632025 * 11500) +
      (49632025 * 100 + 887670 * 11500) * u +
      (14090 * 11500) * c +
      (887670 * 100 + 3969 * 11500) * (u * u) +
      (14090 * 100 + 126 * 11500) * (u * c) +
      (1 * 11500) * (c * c) +
      (3969 * 100) * (u * u * u) +
      (126 * 100) * (u * u * c) +
      (1 * 100) * (u * c * c) +
      0 * (c * c * c) := by
    rw [hK2, hM']; exact quad2_mul_lin2I 49632025 887670 14090 3969 126 1 11500 100 0 u c
  have hKM2 : K * M * M =
      (81017500 * 11500) +
      (81017500 * 100 + 1429000 * 11500) * u +
      (11500 * 11500) * c +
      (1429000 * 100 + 6300 * 11500) * (u * u) +
      (11500 * 100 + 100 * 11500) * (u * c) +
      0 * (c * c) +
      (6300 * 100) * (u * u * u) +
      (100 * 100) * (u * u * c) +
      0 * (u * c * c) +
      0 * (c * c * c) := by
    rw [hKM, hM']; exact quad2_mul_lin2I 81017500 1429000 11500 6300 100 0 11500 100 0 u c
  have hu2 : 0 ≤ u * u := Int.mul_nonneg hu hu
  have hc2 : 0 ≤ c * c := Int.mul_nonneg hc hc
  have huc : 0 ≤ u * c := Int.mul_nonneg hu hc
  have hu3 : 0 ≤ u * u * u := Int.mul_nonneg hu2 hu
  have hu2c : 0 ≤ u * u * c := Int.mul_nonneg hu2 hc
  have huc2 : 0 ≤ u * c * c := Int.mul_nonneg huc hc
  have hb_c3 : c * c * c ≤ 805 * (c * c) + 7 * (u * c * c) := by
    have h1 : (c * c) * c ≤ (c * c) * (7 * (115 + u)) := Int.mul_le_mul_of_nonneg_left hc_ub hc2
    have h2 : (c * c) * (7 * (115 + u)) = 805 * (c * c) + 7 * (u * c * c) := by
      simp only [Int.mul_add]
      have ha : (c * c) * (7 * u) = 7 * (u * c * c) := by
        rw [Int.mul_comm (c * c) (7 * u), Int.mul_assoc 7 u (c * c), ← Int.mul_assoc u c c]
      have hb : (c * c) * (7 * 115) = 805 * (c * c) := by
        rw [Int.mul_comm (c * c) (7 * 115)]; omega
      omega
    omega
  have heq : -8 * (K * K * K) + 28 * (K * K * M) - 2000 * (K * K) - 14 * (K * M * M) +
      400 * (K * M) + 60000 * K - 200 * (M * M) + 60000 * M =
      48239271000 + 4608328200 * u + 1470791400 * c + 70097480 * (u * u) +
      26307920 * (u * c) + 150920 * (c * c) + 292824 * (u * u * u) +
      117544 * (u * u * c) + 1288 * (u * c * c) + (-8) * (c * c * c) := by
    clear hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hb_c3
    rw [hK3, hK2M, hK2, hKM2, hKM, hM2]; omega
  have hlb := deg3_pos_of_nonneg
    48239271000 4608328200 1470791400 70097480 26307920 144480 292824 117544 1232 0
    u c (u * u) (u * c) (c * c) (u * u * u) (u * u * c) (u * c * c) (c * c * c)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    hu hc hu2 huc hc2 hu3 hu2c huc2 (Int.mul_nonneg hc2 hc)
  have hb3 : -6440 * (c * c) - 56 * (u * c * c) ≤ (-8) * (c * c * c) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hb_c3 (show (0 : Int) ≤ 8 by omega)
    clear heq hlb hK2 hM2 hKM hK3 hK2M hKM2 hK' hM' K M hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2
    omega
  rw [heq]
  clear heq hK2 hM2 hKM hK3 hK2M hKM2 hK' hM' K M hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hb_c3
  omega

private theorem eval_KM_poly_138 (u c : Int) (hu : 0 ≤ u) (hc : 0 ≤ c) (hc_ub : c ≤ 8 * (159 + u)) :
    let K := 9658 + 62 * u + c
    let M := 15900 + 100 * u
    0 < -6 * (K * K) + 24 * (K * M) - 1200 * K - 12 * (M * M) - 600 * M + 120000 ∧
    0 < -12 * (K * K * K * K) + 30 * (K * K * K * M) - 3000 * (K * K * K) - 12 * (K * K * M * M) +
        1800 * (K * K * M) - 600 * (K * M * M) + 180000 * (K * M) - 60000 * (M * M) ∧
    0 < -10 * (K * K * K * K) + 31 * (K * K * K * M) - 2900 * (K * K * K) - 15 * (K * K * M * M) +
        1500 * (K * K * M) - 10000 * (K * K) - 400 * (K * M * M) + 140000 * (K * M) - 10000 * (M * M) := by
  intro K M
  have hK' : K = 9658 + 62 * u + 1 * c := by dsimp only [K]; omega
  have hM' : M = 15900 + 100 * u + 0 * c := by dsimp only [M]; omega
  have hK2 : K * K = 93276964 + 1197592 * u + 19316 * c + 3844 * (u * u) + 124 * (u * c) + 1 * (c * c) := by
    simpa [K] using lin2_mulI 9658 62 1 9658 62 1 u c
  have hM2 : M * M = 252810000 + 3180000 * u + 0 * c + 10000 * (u * u) + 0 * (u * c) + 0 * (c * c) := by
    simpa [M] using lin2_mulI 15900 100 0 15900 100 0 u c
  have hKM : K * M = 153562200 + 1951600 * u + 15900 * c + 6200 * (u * u) + 100 * (u * c) + 0 * (c * c) := by
    simpa [K, M] using lin2_mulI 9658 62 1 15900 100 0 u c
  have hK3 : K * K * K =
      (93276964 * 9658) +
      (93276964 * 62 + 1197592 * 9658) * u +
      (93276964 * 1 + 19316 * 9658) * c +
      (1197592 * 62 + 3844 * 9658) * (u * u) +
      (1197592 * 1 + 19316 * 62 + 124 * 9658) * (u * c) +
      (19316 * 1 + 1 * 9658) * (c * c) +
      (3844 * 62) * (u * u * u) +
      (3844 * 1 + 124 * 62) * (u * u * c) +
      (124 * 1 + 1 * 62) * (u * c * c) +
      (1 * 1) * (c * c * c) := by
    rw [hK2, hK']; exact quad2_mul_lin2I 93276964 1197592 19316 3844 124 1 9658 62 1 u c
  have hK3M : K * K * K * M =
      (900868918312 * 15900) +
      (900868918312 * 100 + 17349515304 * 15900) * u +
      (279830892 * 15900) * c +
      (17349515304 * 100 + 111376056 * 15900) * (u * u) +
      (279830892 * 100 + 3592776 * 15900) * (u * c) +
      (28974 * 15900) * (c * c) +
      (111376056 * 100 + 238328 * 15900) * (u * u * u) +
      (3592776 * 100 + 11532 * 15900) * (u * u * c) +
      (28974 * 100 + 186 * 15900) * (u * c * c) +
      (1 * 15900) * (c * c * c) +
      (238328 * 100) * (u * u * u * u) +
      (11532 * 100) * (u * u * u * c) +
      (186 * 100) * (u * u * c * c) +
      (1 * 100) * (u * c * c * c) +
      0 * (c * c * c * c) := by
    have hK3s : K * K * K = 900868918312 + 17349515304 * u + 279830892 * c +
        111376056 * (u * u) + 3592776 * (u * c) + 28974 * (c * c) +
        238328 * (u * u * u) + 11532 * (u * u * c) + 186 * (u * c * c) + 1 * (c * c * c) := by
      rw [hK3]; omega
    rw [hK3s, hM']; exact cub2_mul_lin2I 900868918312 17349515304 279830892 111376056 3592776 28974
      238328 11532 186 1 15900 100 0 u c
  have hK4 : K * K * K * K =
      (900868918312 * 9658) +
      (900868918312 * 62 + 17349515304 * 9658) * u +
      (900868918312 * 1 + 279830892 * 9658) * c +
      (17349515304 * 62 + 111376056 * 9658) * (u * u) +
      (17349515304 * 1 + 279830892 * 62 + 3592776 * 9658) * (u * c) +
      (279830892 * 1 + 28974 * 9658) * (c * c) +
      (111376056 * 62 + 238328 * 9658) * (u * u * u) +
      (111376056 * 1 + 3592776 * 62 + 11532 * 9658) * (u * u * c) +
      (3592776 * 1 + 28974 * 62 + 186 * 9658) * (u * c * c) +
      (28974 * 1 + 1 * 9658) * (c * c * c) +
      (238328 * 62) * (u * u * u * u) +
      (238328 * 1 + 11532 * 62) * (u * u * u * c) +
      (11532 * 1 + 186 * 62) * (u * u * c * c) +
      (186 * 1 + 1 * 62) * (u * c * c * c) +
      (1 * 1) * (c * c * c * c) := by
    have hK3s : K * K * K = 900868918312 + 17349515304 * u + 279830892 * c +
        111376056 * (u * u) + 3592776 * (u * c) + 28974 * (c * c) +
        238328 * (u * u * u) + 11532 * (u * u * c) + 186 * (u * c * c) + 1 * (c * c * c) := by
      rw [hK3]; omega
    rw [hK3s, hK']; exact cub2_mul_lin2I 900868918312 17349515304 279830892 111376056 3592776 28974
      238328 11532 186 1 9658 62 1 u c
  have hK2M : K * K * M =
      (93276964 * 15900) +
      (93276964 * 100 + 1197592 * 15900) * u +
      (19316 * 15900) * c +
      (1197592 * 100 + 3844 * 15900) * (u * u) +
      (19316 * 100 + 124 * 15900) * (u * c) +
      (1 * 15900) * (c * c) +
      (3844 * 100) * (u * u * u) +
      (124 * 100) * (u * u * c) +
      (1 * 100) * (u * c * c) +
      0 * (c * c * c) := by
    rw [hK2, hM']; exact quad2_mul_lin2I 93276964 1197592 19316 3844 124 1 15900 100 0 u c
  have hKM2 : K * M * M =
      (153562200 * 15900) +
      (153562200 * 100 + 1951600 * 15900) * u +
      (15900 * 15900) * c +
      (1951600 * 100 + 6200 * 15900) * (u * u) +
      (15900 * 100 + 100 * 15900) * (u * c) +
      0 * (c * c) +
      (6200 * 100) * (u * u * u) +
      (100 * 100) * (u * u * c) +
      0 * (u * c * c) +
      0 * (c * c * c) := by
    rw [hKM, hM']; exact quad2_mul_lin2I 153562200 1951600 15900 6200 100 0 15900 100 0 u c
  have hK2M2 : K * K * M * M =
      (1483103727600 * 15900) +
      (1483103727600 * 100 + 28369409200 * 15900) * u +
      (307124400 * 15900) * c +
      (28369409200 * 100 + 180878800 * 15900) * (u * u) +
      (307124400 * 100 + 3903200 * 15900) * (u * c) +
      (15900 * 15900) * (c * c) +
      (180878800 * 100 + 384400 * 15900) * (u * u * u) +
      (3903200 * 100 + 12400 * 15900) * (u * u * c) +
      (15900 * 100 + 100 * 15900) * (u * c * c) +
      0 * (c * c * c) +
      (384400 * 100) * (u * u * u * u) +
      (12400 * 100) * (u * u * u * c) +
      (100 * 100) * (u * u * c * c) +
      0 * (u * c * c * c) + 0 * (c * c * c * c) := by
    have hK2Ms : K * K * M = 1483103727600 + 28369409200 * u + 307124400 * c +
        180878800 * (u * u) + 3903200 * (u * c) + 15900 * (c * c) +
        384400 * (u * u * u) + 12400 * (u * u * c) + 100 * (u * c * c) + 0 * (c * c * c) := by
      rw [hK2M]; omega
    rw [hK2Ms, hM']; exact cub2_mul_lin2I 1483103727600 28369409200 307124400 180878800 3903200 15900
      384400 12400 100 0 15900 100 0 u c
  have hu2 : 0 ≤ u * u := Int.mul_nonneg hu hu
  have hc2 : 0 ≤ c * c := Int.mul_nonneg hc hc
  have huc : 0 ≤ u * c := Int.mul_nonneg hu hc
  have hu3 : 0 ≤ u * u * u := Int.mul_nonneg hu2 hu
  have hu2c : 0 ≤ u * u * c := Int.mul_nonneg hu2 hc
  have huc2 : 0 ≤ u * c * c := Int.mul_nonneg huc hc
  have hc3 : 0 ≤ c * c * c := Int.mul_nonneg hc2 hc
  have hu4 : 0 ≤ u * u * u * u := Int.mul_nonneg hu3 hu
  have hu3c : 0 ≤ u * u * u * c := Int.mul_nonneg hu3 hc
  have hu2c2 : 0 ≤ u * u * c * c := Int.mul_nonneg hu2c hc
  have huc3 : 0 ≤ u * c * c * c := Int.mul_nonneg huc2 hc
  have hb_c2 : c * c ≤ 1272 * c + 8 * (u * c) := by
    have h1 : c * c ≤ (8 * (159 + u)) * c := Int.mul_le_mul_of_nonneg_right hc_ub hc
    have h2 : (8 * (159 + u)) * c = 1272 * c + 8 * (u * c) := by
      simp only [Int.mul_add, Int.add_mul]
      rw [Int.mul_assoc 8 u c]
      omega
    omega
  have hc_ub_sq : c * c ≤ 64 * (25281 + 318 * u + u * u) := by
    have h1 : c * c ≤ (8 * (159 + u)) * (8 * (159 + u)) :=
      Int.mul_le_mul hc_ub hc_ub hc (by omega)
    have h2 : (8 * (159 + u)) * (8 * (159 + u)) = 64 * (25281 + 318 * u + u * u) := by
      have hm := lin2_mulI 1272 8 0 1272 8 0 u c
      have h8 : 1272 + 8 * u + 0 * c = 8 * (159 + u) := by omega
      rw [← h8, hm]
      omega
    omega
  have hb_c4 : c * c * c * c ≤ 1617984 * (c * c) + 20352 * (u * c * c) + 64 * (u * u * c * c) := by
    have hassoc : c * c * c * c = (c * c) * (c * c) := by rw [Int.mul_assoc (c * c) c c]
    have h1 : (c * c) * (c * c) ≤ (64 * (25281 + 318 * u + u * u)) * (c * c) :=
      Int.mul_le_mul_of_nonneg_right hc_ub_sq hc2
    have h2 : (64 * (25281 + 318 * u + u * u)) * (c * c) =
        1617984 * (c * c) + 20352 * (u * c * c) + 64 * (u * u * c * c) := by
      simp only [Int.mul_add, Int.add_mul]
      have h0 : 64 * 25281 * (c * c) = 1617984 * (c * c) := by omega
      have h1' : 64 * (318 * u) * (c * c) = 20352 * (u * c * c) := by
        rw [← Int.mul_assoc 64 318 u, Int.mul_assoc (64 * 318) u (c * c), ← Int.mul_assoc u c c]; omega
      have h2' : 64 * (u * u) * (c * c) = 64 * (u * u * c * c) := by
        rw [Int.mul_assoc 64 (u * u) (c * c), ← Int.mul_assoc (u * u) c c]
      omega
    rw [hassoc]; omega
  refine ⟨?_, ?_, ?_⟩
  · have heq : -6 * (K * K) + 24 * (K * M) - 1200 * K - 12 * (M * M) - 600 * M + 120000 =
        71101416 + 1358448 * u + 264504 * c + 5736 * (u * u) + 1656 * (u * c) + (-6) * (c * c) := by
      clear hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hb_c2 hc_ub_sq hb_c4
      rw [hK2, hKM, hM2]; omega
    have hlb := deg2_pos_of_nonneg 71101416 1358448 256872 5736 1608 0 u c (u * u) (u * c) (c * c)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hu hc hu2 huc hc2
    have hcc : -7632 * c - 48 * (u * c) ≤ (-6) * (c * c) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hb_c2 (show (0 : Int) ≤ 6 by omega)
      clear heq hlb hK2 hM2 hKM hK3 hK3M hK4 hK2M hKM2 hK2M2 hK' hM' K M hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hc_ub_sq hb_c4
      omega
    rw [heq]
    clear heq hK2 hM2 hKM hK3 hK3M hK4 hK2M hKM2 hK2M2 hK' hM' K M hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hb_c2 hc_ub_sq hb_c4
    omega
  · have heq : -12 * (K * K * K * K) + 30 * (K * K * K * M) - 3000 * (K * K * K) -
        12 * (K * K * M * M) + 1800 * (K * K * M) - 600 * (K * M * M) +
        180000 * (K * M) - 60000 * (M * M) =
        40845647814800448 + 1076076788215488 * u + 31202799129024 * c +
        10619605443648 * (u * u) + 601547685408 * (u * c) + 4012634592 * (c * c) +
        46532432448 * (u * u * u) + 3865005312 * (u * u * c) + 50879376 * (u * c * c) +
        10416 * (c * c * c) + 76387968 * (u * u * u * u) + 8276256 * (u * u * u * c) +
        161232 * (u * u * c * c) + 24 * (u * c * c * c) + (-12) * (c * c * c * c) := by
      clear hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hb_c2 hc_ub_sq hb_c4
      rw [hK4, hK3M, hK3, hK2M2, hK2M, hKM2, hKM, hM2]; omega
    have hlb := deg4_pos_of_nonneg
      40845647814800448 1076076788215488 31202799129024 10619605443648 601547685408
      3993218784 46532432448 3865005312 50635152 10416 76387968 8276256 160464 24 0
      u c (u * u) (u * c) (c * c) (u * u * u) (u * u * c) (u * c * c) (c * c * c)
      (u * u * u * u) (u * u * u * c) (u * u * c * c) (u * c * c * c) (c * c * c * c)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hu hc hu2 huc hc2 hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 (Int.mul_nonneg hc3 hc)
    have hb2 : -19415808 * (c * c) - 244224 * (u * c * c) - 768 * (u * u * c * c) ≤ (-12) * (c * c * c * c) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hb_c4 (show (0 : Int) ≤ 12 by omega)
      clear heq hlb hK2 hM2 hKM hK3 hK3M hK4 hK2M hKM2 hK2M2 hK' hM' K M hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hb_c2 hc_ub_sq
      omega
    have hcmp :
        40845647814800448 + 1076076788215488 * u + 31202799129024 * c +
        10619605443648 * (u * u) + 601547685408 * (u * c) + 3993218784 * (c * c) +
        46532432448 * (u * u * u) + 3865005312 * (u * u * c) + 50635152 * (u * c * c) +
        10416 * (c * c * c) + 76387968 * (u * u * u * u) + 8276256 * (u * u * u * c) +
        160464 * (u * u * c * c) + 24 * (u * c * c * c) + 0 * (c * c * c * c) ≤
        40845647814800448 + 1076076788215488 * u + 31202799129024 * c +
        10619605443648 * (u * u) + 601547685408 * (u * c) + 4012634592 * (c * c) +
        46532432448 * (u * u * u) + 3865005312 * (u * u * c) + 50879376 * (u * c * c) +
        10416 * (c * c * c) + 76387968 * (u * u * u * u) + 8276256 * (u * u * u * c) +
        161232 * (u * u * c * c) + 24 * (u * c * c * c) + (-12) * (c * c * c * c) := by
      clear heq hlb hK2 hM2 hKM hK3 hK3M hK4 hK2M hKM2 hK2M2 hK' hM' K M hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hb_c2 hc_ub_sq hb_c4
      omega
    rw [heq]; exact Int.lt_of_lt_of_le hlb hcmp
  · have heq : -10 * (K * K * K * K) + 31 * (K * K * K * M) - 2900 * (K * K * K) -
        15 * (K * K * M * M) + 1500 * (K * K * M) - 10000 * (K * K) - 400 * (K * M * M) +
        140000 * (K * M) - 10000 * (M * M) =
        1965648647467040 + 93270440593440 * u + 28194806387520 * c +
        1305210065440 * (u * u) + 546951153040 * (u * c) + 4832332160 * (c * c) +
        7306620640 * (u * u * u) + 3535643360 * (u * u * c) + 61553880 * (u * c * c) +
        103680 * (c * c * c) + 14453440 * (u * u * u * u) + 7616080 * (u * u * u * c) +
        195960 * (u * u * c * c) + 620 * (u * c * c * c) + (-10) * (c * c * c * c) := by
      clear hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hb_c2 hc_ub_sq hb_c4
      rw [hK4, hK3M, hK3, hK2M2, hK2M, hK2, hKM2, hKM, hM2]; omega
    have hlb := deg4_pos_of_nonneg
      1965648647467040 93270440593440 28194806387520 1305210065440 546951153040
      4816152320 7306620640 3535643360 61350360 103680 14453440 7616080 195320 620 0
      u c (u * u) (u * c) (c * c) (u * u * u) (u * u * c) (u * c * c) (c * c * c)
      (u * u * u * u) (u * u * u * c) (u * u * c * c) (u * c * c * c) (c * c * c * c)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hu hc hu2 huc hc2 hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 (Int.mul_nonneg hc3 hc)
    have hb2 : -16179840 * (c * c) - 203520 * (u * c * c) - 640 * (u * u * c * c) ≤ (-10) * (c * c * c * c) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hb_c4 (show (0 : Int) ≤ 10 by omega)
      clear heq hlb hK2 hM2 hKM hK3 hK3M hK4 hK2M hKM2 hK2M2 hK' hM' K M hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hb_c2 hc_ub_sq
      omega
    have hcmp :
        1965648647467040 + 93270440593440 * u + 28194806387520 * c +
        1305210065440 * (u * u) + 546951153040 * (u * c) + 4816152320 * (c * c) +
        7306620640 * (u * u * u) + 3535643360 * (u * u * c) + 61350360 * (u * c * c) +
        103680 * (c * c * c) + 14453440 * (u * u * u * u) + 7616080 * (u * u * u * c) +
        195320 * (u * u * c * c) + 620 * (u * c * c * c) + 0 * (c * c * c * c) ≤
        1965648647467040 + 93270440593440 * u + 28194806387520 * c +
        1305210065440 * (u * u) + 546951153040 * (u * c) + 4832332160 * (c * c) +
        7306620640 * (u * u * u) + 3535643360 * (u * u * c) + 61553880 * (u * c * c) +
        103680 * (c * c * c) + 14453440 * (u * u * u * u) + 7616080 * (u * u * u * c) +
        195960 * (u * u * c * c) + 620 * (u * c * c * c) + (-10) * (c * c * c * c) := by
      clear heq hlb hK2 hM2 hKM hK3 hK3M hK4 hK2M hKM2 hK2M2 hK' hM' K M hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hc3 hu4 hu3c hu2c2 huc3 hb_c2 hc_ub_sq hb_c4
      omega
    rw [heq]; exact Int.lt_of_lt_of_le hlb hcmp

private theorem eval_g3_poly_138 (u c : Int) (hu : 0 ≤ u) (hc : 0 ≤ c) (hc_ub : c ≤ 8 * (185 + u)) :
    let K := 11270 + 62 * u + c
    let M := 18500 + 100 * u
    0 < -8 * (K * K * K) + 28 * (K * K * M) - 2000 * (K * K) - 14 * (K * M * M) +
        400 * (K * M) + 60000 * K - 200 * (M * M) + 60000 * M := by
  intro K M
  have hK' : K = 11270 + 62 * u + 1 * c := by dsimp only [K]; omega
  have hM' : M = 18500 + 100 * u + 0 * c := by dsimp only [M]; omega
  have hK2 : K * K = 127012900 + 1397480 * u + 22540 * c + 3844 * (u * u) + 124 * (u * c) + 1 * (c * c) := by
    simpa [K] using lin2_mulI 11270 62 1 11270 62 1 u c
  have hM2 : M * M = 342250000 + 3700000 * u + 0 * c + 10000 * (u * u) + 0 * (u * c) + 0 * (c * c) := by
    simpa [M] using lin2_mulI 18500 100 0 18500 100 0 u c
  have hKM : K * M = 208495000 + 2274000 * u + 18500 * c + 6200 * (u * u) + 100 * (u * c) + 0 * (c * c) := by
    simpa [K, M] using lin2_mulI 11270 62 1 18500 100 0 u c
  have hK3 : K * K * K =
      (127012900 * 11270) +
      (127012900 * 62 + 1397480 * 11270) * u +
      (127012900 * 1 + 22540 * 11270) * c +
      (1397480 * 62 + 3844 * 11270) * (u * u) +
      (1397480 * 1 + 22540 * 62 + 124 * 11270) * (u * c) +
      (22540 * 1 + 1 * 11270) * (c * c) +
      (3844 * 62) * (u * u * u) +
      (3844 * 1 + 124 * 62) * (u * u * c) +
      (124 * 1 + 1 * 62) * (u * c * c) +
      (1 * 1) * (c * c * c) := by
    rw [hK2, hK']; exact quad2_mul_lin2I 127012900 1397480 22540 3844 124 1 11270 62 1 u c
  have hK2M : K * K * M =
      (127012900 * 18500) +
      (127012900 * 100 + 1397480 * 18500) * u +
      (22540 * 18500) * c +
      (1397480 * 100 + 3844 * 18500) * (u * u) +
      (22540 * 100 + 124 * 18500) * (u * c) +
      (1 * 18500) * (c * c) +
      (3844 * 100) * (u * u * u) +
      (124 * 100) * (u * u * c) +
      (1 * 100) * (u * c * c) +
      0 * (c * c * c) := by
    rw [hK2, hM']; exact quad2_mul_lin2I 127012900 1397480 22540 3844 124 1 18500 100 0 u c
  have hKM2 : K * M * M =
      (208495000 * 18500) +
      (208495000 * 100 + 2274000 * 18500) * u +
      (18500 * 18500) * c +
      (2274000 * 100 + 6200 * 18500) * (u * u) +
      (18500 * 100 + 100 * 18500) * (u * c) +
      0 * (c * c) +
      (6200 * 100) * (u * u * u) +
      (100 * 100) * (u * u * c) +
      0 * (u * c * c) +
      0 * (c * c * c) := by
    rw [hKM, hM']; exact quad2_mul_lin2I 208495000 2274000 18500 6200 100 0 18500 100 0 u c
  have hu2 : 0 ≤ u * u := Int.mul_nonneg hu hu
  have hc2 : 0 ≤ c * c := Int.mul_nonneg hc hc
  have huc : 0 ≤ u * c := Int.mul_nonneg hu hc
  have hu3 : 0 ≤ u * u * u := Int.mul_nonneg hu2 hu
  have hu2c : 0 ≤ u * u * c := Int.mul_nonneg hu2 hc
  have huc2 : 0 ≤ u * c * c := Int.mul_nonneg huc hc
  have hb_c3 : c * c * c ≤ 1480 * (c * c) + 8 * (u * c * c) := by
    have h1 : (c * c) * c ≤ (c * c) * (8 * (185 + u)) := Int.mul_le_mul_of_nonneg_left hc_ub hc2
    have h2 : (c * c) * (8 * (185 + u)) = 1480 * (c * c) + 8 * (u * c * c) := by
      simp only [Int.mul_add]
      have ha : (c * c) * (8 * u) = 8 * (u * c * c) := by
        rw [Int.mul_comm (c * c) (8 * u), Int.mul_assoc 8 u (c * c), ← Int.mul_assoc u c c]
      have hb : (c * c) * (8 * 185) = 1480 * (c * c) := by
        rw [Int.mul_comm (c * c) (8 * 185)]; omega
      omega
    omega
  have heq : -8 * (K * K * K) + 28 * (K * K * M) - 2000 * (K * K) - 14 * (K * M * M) +
      400 * (K * M) + 60000 * K - 200 * (M * M) + 60000 * M =
      103702536000 + 7060924800 * u + 3798290400 * c + 67802880 * (u * u) +
      41796480 * (u * c) + 245520 * (c * c) + 176576 * (u * u * u) +
      114944 * (u * u * c) + 1312 * (u * c * c) + (-8) * (c * c * c) := by
    clear hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hb_c3
    rw [hK3, hK2M, hK2, hKM2, hKM, hM2]; omega
  have hlb := deg3_pos_of_nonneg
    103702536000 7060924800 3798290400 67802880 41796480 233680 176576 114944 1248 0
    u c (u * u) (u * c) (c * c) (u * u * u) (u * u * c) (u * c * c) (c * c * c)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    hu hc hu2 huc hc2 hu3 hu2c huc2 (Int.mul_nonneg hc2 hc)
  have hb3 : -11840 * (c * c) - 64 * (u * c * c) ≤ (-8) * (c * c * c) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hb_c3 (show (0 : Int) ≤ 8 by omega)
    clear heq hlb hK2 hM2 hKM hK3 hK2M hKM2 hK' hM' K M hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2
    omega
  rw [heq]
  clear heq hK2 hM2 hKM hK3 hK2M hKM2 hK' hM' K M hu hc hc_ub hu2 hc2 huc hu3 hu2c huc2 hb_c3
  omega

def checkG3Range (m_lo m_hi ratio : Nat) : Bool :=
  (List.range (m_hi + 1 - m_lo)).all fun dm =>
    let mv := m_lo + dm
    (List.range mv).all fun tv =>
      if 13 * mv < 20 * tv ∧ 200 * tv ≤ ratio * mv then
        let m : Int := mv
        let k : Int := 2 * m - 2 * (tv : Int) - 2
        0 < -8 * (k * k * k) + 28 * (k * k * m) - 20 * (k * k) - 14 * (k * m * m) +
            4 * (k * m) + 6 * k - 2 * (m * m) + 6 * m
      else true

private theorem checkG3_137_ok : checkG3Range 96 114 137 = true := by decide
private theorem checkG3_138_ok : checkG3Range 159 184 138 = true := by decide

private theorem checkG3_extract {m_lo m_hi ratio mv tv : Nat}
    (hchk : checkG3Range m_lo m_hi ratio = true)
    (hm_lo : m_lo ≤ mv) (hm_hi : mv ≤ m_hi)
    (ht_lt : tv < mv) (h13 : 13 * mv < 20 * tv) (hr : 200 * tv ≤ ratio * mv) :
    let m : Int := mv
    let k : Int := 2 * m - 2 * (tv : Int) - 2
    0 < -8 * (k * k * k) + 28 * (k * k * m) - 20 * (k * k) - 14 * (k * m * m) +
        4 * (k * m) + 6 * k - 2 * (m * m) + 6 * m := by
  dsimp only [checkG3Range] at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk (mv - m_lo) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 tv (List.mem_range.mpr (by omega))
  have hdm : m_lo + (mv - m_lo) = mv := by omega
  simp only [hdm, h13, hr, and_self, ↓reduceIte, decide_eq_true_eq] at h2
  exact h2

private theorem km_scale4_pos (A B : Int) (h100 : 0 < B)
    (hscale : B = 100000000 * A) : 0 < A := by omega

private theorem km_scale3_pos (A B : Int) (h100 : 0 < B)
    (hscale : B = 1000000 * A) : 0 < A := by omega

private theorem km_scale2_pos (A B : Int) (h100 : 0 < B)
    (hscale : B = 10000 * A) : 0 < A := by omega

private theorem scale2 (a b x y : Int) : (a * x) * (b * y) = (a * b) * (x * y) := by
  rw [Int.mul_assoc a x _, Int.mul_left_comm x b y, ← Int.mul_assoc a b _]

private theorem poly_scale_100 (K M k m : Int) (hK : K = 100 * k) (hM : M = 100 * m) :
    K * K = 10000 * (k * k) ∧
    K * M = 10000 * (k * m) ∧
    M * M = 10000 * (m * m) ∧
    K * K * K = 1000000 * (k * k * k) ∧
    K * K * M = 1000000 * (k * k * m) ∧
    K * M * M = 1000000 * (k * m * m) ∧
    K * K * K * K = 100000000 * (k * k * k * k) ∧
    K * K * K * M = 100000000 * (k * k * k * m) ∧
    K * K * M * M = 100000000 * (k * k * m * m) := by
  subst hK hM
  have hkk : (100 * k) * (100 * k) = 10000 * (k * k) := scale2 100 100 k k
  have hkm : (100 * k) * (100 * m) = 10000 * (k * m) := scale2 100 100 k m
  have hmm : (100 * m) * (100 * m) = 10000 * (m * m) := scale2 100 100 m m
  have hk3 : (100 * k) * (100 * k) * (100 * k) = 1000000 * (k * k * k) := by
    rw [hkk]; exact scale2 10000 100 (k * k) k
  have hk2m : (100 * k) * (100 * k) * (100 * m) = 1000000 * (k * k * m) := by
    rw [hkk]; exact scale2 10000 100 (k * k) m
  have hkm2 : (100 * k) * (100 * m) * (100 * m) = 1000000 * (k * m * m) := by
    rw [hkm]; exact scale2 10000 100 (k * m) m
  have hk4 : (100 * k) * (100 * k) * (100 * k) * (100 * k) = 100000000 * (k * k * k * k) := by
    rw [hk3]; exact scale2 1000000 100 (k * k * k) k
  have hk3m : (100 * k) * (100 * k) * (100 * k) * (100 * m) = 100000000 * (k * k * k * m) := by
    rw [hk3]; exact scale2 1000000 100 (k * k * k) m
  have hk2m2 : (100 * k) * (100 * k) * (100 * m) * (100 * m) = 100000000 * (k * k * m * m) := by
    rw [hk2m]; exact scale2 1000000 100 (k * k * m) m
  exact ⟨hkk, hkm, hmm, hk3, hk2m, hkm2, hk4, hk3m, hk2m2⟩

private theorem endpoint_km_ids (k m : Int) :
    let Ms := (k + 1) * (m - k)
    let g0 := 6 * (-k * k + 4 * k * m - 2 * k - 2 * m * m - m + 2)
    (k * k) * g0 + (6 * k * (m + 1)) * Ms - 6 * (Ms * Ms) =
      -12 * (k * k * k * k) + 30 * (k * k * k * m) - 30 * (k * k * k) -
      12 * (k * k * m * m) + 18 * (k * k * m) - 6 * (k * m * m) +
      18 * (k * m) - 6 * (m * m) ∧
    (k * k) * g0 + (k * (3 * k - 2 * m + 12)) * Ms - 1 * (Ms * Ms) =
      -10 * (k * k * k * k) + 31 * (k * k * k * m) - 29 * (k * k * k) -
      15 * (k * k * m * m) + 15 * (k * k * m) - k * k -
      4 * (k * m * m) + 14 * (k * m) - m * m ∧
    k * g0 + (2 * (k - m + 3)) * Ms - 0 * (Ms * Ms) =
      -8 * (k * k * k) + 28 * (k * k * m) - 20 * (k * k) - 14 * (k * m * m) +
      4 * (k * m) + 6 * k - 2 * (m * m) + 6 * m := by
  intro Ms g0
  have hMs : Ms = 0 + (-1) * k + 1 * m + (-1) * (k * k) + 1 * (k * m) + 0 * (m * m) := by
    have hk1 : k + 1 = 1 + 1 * k + 0 * m := by omega
    have hmk : m - k = 0 + (-1) * k + 1 * m := by omega
    dsimp only [Ms]
    rw [hk1, hmk, lin2_mulI 1 1 0 0 (-1) 1 k m]
    omega
  have hMs_sq : Ms * Ms =
      ((0 + (-1) * k + 1 * m + (-1) * (k * k) + 1 * (k * m) + 0 * (m * m)) * (1 + 1 * k + 0 * m)) *
      (0 + (-1) * k + 1 * m) := by
    have ha : (0 + (-1) * k + 1 * m + (-1) * (k * k) + 1 * (k * m) + 0 * (m * m)) * (1 + 1 * k + 0 * m) *
        (0 + (-1) * k + 1 * m) = Ms * Ms := by
      rw [← hMs]
      have hk1 : 1 + 1 * k + 0 * m = k + 1 := by omega
      have hmk : 0 + (-1) * k + 1 * m = m - k := by omega
      rw [hk1, hmk, Int.mul_assoc Ms (k + 1) (m - k)]
    exact ha.symm
  have hMs_k1 := quad2_mul_lin2I 0 (-1) 1 (-1) 1 0 1 1 0 k m
  have hMs_k1_val : (0 + (-1) * k + 1 * m + (-1) * (k * k) + 1 * (k * m) + 0 * (m * m)) * (1 + 1 * k + 0 * m) =
      0 + (-1) * k + 1 * m + (-2) * (k * k) + 2 * (k * m) + 0 * (m * m) +
      (-1) * (k * k * k) + 1 * (k * k * m) + 0 * (k * m * m) + 0 * (m * m * m) := by
    rw [hMs_k1]; omega
  have hMs_sq_val : Ms * Ms =
      0 + 0 * k + 0 * m + 1 * (k * k) + (-2) * (k * m) + 1 * (m * m) +
      2 * (k * k * k) + (-4) * (k * k * m) + 2 * (k * m * m) + 0 * (m * m * m) +
      1 * (k * k * k * k) + (-2) * (k * k * k * m) + 1 * (k * k * m * m) + 0 * (k * m * m * m) +
      0 * (m * m * m * m) := by
    rw [hMs_sq, hMs_k1_val]
    rw [cub2_mul_lin2I 0 (-1) 1 (-2) 2 0 (-1) 1 0 0 0 (-1) 1 k m]
    omega
  have hg0_val : g0 = 12 + (-12) * k + (-6) * m + (-6) * (k * k) + 24 * (k * m) + (-12) * (m * m) := by
    dsimp only [g0]
    have ha : (-k) * k = -(k * k) := Int.neg_mul k k
    have hb : 4 * k * m = 4 * (k * m) := Int.mul_assoc 4 k m
    have hc : 2 * m * m = 2 * (m * m) := Int.mul_assoc 2 m m
    rw [ha, hb, hc]; omega
  have hkg0_val : k * g0 = g0 * (0 + 1 * k + 0 * m) := by
    rw [Int.mul_comm k g0]; congr 1; omega
  have hkg0_exp : k * g0 =
      0 + 12 * k + 0 * m + (-12) * (k * k) + (-6) * (k * m) + 0 * (m * m) +
      (-6) * (k * k * k) + 24 * (k * k * m) + (-12) * (k * m * m) + 0 * (m * m * m) := by
    rw [hkg0_val, hg0_val, quad2_mul_lin2I 12 (-12) (-6) (-6) 24 (-12) 0 1 0 k m]; omega
  have hk2g0_exp : (k * k) * g0 =
      0 + 0 * k + 0 * m + 12 * (k * k) + 0 * (k * m) + 0 * (m * m) +
      (-12) * (k * k * k) + (-6) * (k * k * m) + 0 * (k * m * m) + 0 * (m * m * m) +
      (-6) * (k * k * k * k) + 24 * (k * k * k * m) + (-12) * (k * k * m * m) + 0 * (k * m * m * m) +
      0 * (m * m * m * m) := by
    have hass : (k * k) * g0 = (k * g0) * (0 + 1 * k + 0 * m) := by
      have h0 : 0 + 1 * k + 0 * m = k := by omega
      rw [h0, Int.mul_comm (k * g0) k, ← Int.mul_assoc k k g0]
    rw [hass, hkg0_exp, cub2_mul_lin2I 0 12 0 (-12) (-6) 0 (-6) 24 (-12) 0 0 1 0 k m]; omega
  have hMsk_val : Ms * k =
      0 + 0 * k + 0 * m + (-1) * (k * k) + 1 * (k * m) + 0 * (m * m) +
      (-1) * (k * k * k) + 1 * (k * k * m) + 0 * (k * m * m) + 0 * (m * m * m) := by
    have h0 : Ms * k = (0 + (-1) * k + 1 * m + (-1) * (k * k) + 1 * (k * m) + 0 * (m * m)) * (0 + 1 * k + 0 * m) := by
      rw [← hMs]; congr 1; omega
    rw [h0, quad2_mul_lin2I 0 (-1) 1 (-1) 1 0 0 1 0 k m]; omega
  have hB1Ms : (6 * k * (m + 1)) * Ms =
      6 * ((0 + 0 * k + 0 * m + (-1) * (k * k) + 1 * (k * m) + 0 * (m * m) +
        (-1) * (k * k * k) + 1 * (k * k * m) + 0 * (k * m * m) + 0 * (m * m * m)) * (1 + 0 * k + 1 * m)) := by
    rw [← hMsk_val]
    have hm1 : 1 + 0 * k + 1 * m = m + 1 := by omega
    rw [hm1, Int.mul_assoc 6 k (m + 1), Int.mul_assoc 6 (k * (m + 1)) Ms, Int.mul_comm (k * (m + 1)) Ms,
      ← Int.mul_assoc Ms k (m + 1)]
  have hB1_exp : (6 * k * (m + 1)) * Ms =
      6 * (0 + 0 * k + 0 * m + (-1) * (k * k) + 1 * (k * m) + 0 * (m * m) +
        (-1) * (k * k * k) + 0 * (k * k * m) + 1 * (k * m * m) + 0 * (m * m * m) +
        0 * (k * k * k * k) + (-1) * (k * k * k * m) + 1 * (k * k * m * m) + 0 * (k * m * m * m) +
        0 * (m * m * m * m)) := by
    rw [hB1Ms, cub2_mul_lin2I 0 0 0 (-1) 1 0 (-1) 1 0 0 1 0 1 k m]; congr 1
  have hB2Ms : (k * (3 * k - 2 * m + 12)) * Ms =
      (0 + 0 * k + 0 * m + (-1) * (k * k) + 1 * (k * m) + 0 * (m * m) +
        (-1) * (k * k * k) + 1 * (k * k * m) + 0 * (k * m * m) + 0 * (m * m * m)) * (12 + 3 * k + (-2) * m) := by
    rw [← hMsk_val]
    have h0 : 12 + 3 * k + (-2) * m = 3 * k - 2 * m + 12 := by omega
    rw [h0, Int.mul_comm (k * (3 * k - 2 * m + 12)) Ms, ← Int.mul_assoc Ms k _]
  have hB2_exp : (k * (3 * k - 2 * m + 12)) * Ms =
      0 + 0 * k + 0 * m + (-12) * (k * k) + 12 * (k * m) + 0 * (m * m) +
      (-15) * (k * k * k) + 17 * (k * k * m) + (-2) * (k * m * m) + 0 * (m * m * m) +
      (-3) * (k * k * k * k) + 5 * (k * k * k * m) + (-2) * (k * k * m * m) + 0 * (k * m * m * m) +
      0 * (m * m * m * m) := by
    rw [hB2Ms, cub2_mul_lin2I 0 0 0 (-1) 1 0 (-1) 1 0 0 12 3 (-2) k m]; omega
  have hB3Ms : (2 * (k - m + 3)) * Ms =
      2 * ((0 + (-1) * k + 1 * m + (-1) * (k * k) + 1 * (k * m) + 0 * (m * m)) * (3 + 1 * k + (-1) * m)) := by
    rw [← hMs]
    have h0 : 3 + 1 * k + (-1) * m = k - m + 3 := by omega
    rw [h0, Int.mul_assoc 2 (k - m + 3) Ms, Int.mul_comm (k - m + 3) Ms]
  have hB3_exp : (2 * (k - m + 3)) * Ms =
      2 * (0 + (-3) * k + 3 * m + (-4) * (k * k) + 5 * (k * m) + (-1) * (m * m) +
        (-1) * (k * k * k) + 2 * (k * k * m) + (-1) * (k * m * m) + 0 * (m * m * m)) := by
    rw [hB3Ms, quad2_mul_lin2I 0 (-1) 1 (-1) 1 0 3 1 (-1) k m]; congr 1
  refine ⟨?_, ?_, ?_⟩
  · rw [hk2g0_exp, hB1_exp, hMs_sq_val]; simp only [Int.mul_add]; omega
  · rw [hk2g0_exp, hB2_exp, hMs_sq_val]; simp only [Int.mul_add]; omega
  · rw [hkg0_exp, hB3_exp]; simp only [Int.mul_add]; omega

private theorem r3_contradiction_from_pos {m t s k1 p1 p2 : Nat}
    (hm : 10 ≤ m) (ht : t ≤ m - 2) (ht13 : 13 * m < 20 * t)
    (hs : s ≤ 2 * t) (hk1 : 2 * k1 ≤ s) (hp : p1 + p2 ≤ k1)
    (hdN_U0 : (2 * m - 2 * t - 1) * (m - 2) - s ≤ (2 * t - s) * (2 * m - 2 * t - 1))
    (hpoly :
      let d_len := 2 * t - s
      let dN_D_lb := (2 * m - 2 * t - 1) * (m - 2) - s
      let degH_B_ub := d_len * (m + 1) - dN_D_lb
      let k1D := s - 2 * k1
      let p0 := k1 - p1 - p2
      let b1 := s * (s - 1) + min degH_B_ub ((p1 + 2 * p2 + k1D) * d_len)
      let b2 := 2 * p0 * (s - 1) + p1 * ((m - 1) + (s - 1) + d_len) + 2 * p2 * m + k1D * (m - 1)
      2 * t + 4 * t * (m - t - 2) ≤ min b1 b2 + degH_B_ub)
    (hg0 :
      let k : Int := 2 * (m : Int) - 2 * (t : Int) - 2
      0 < 6 * (-k * k + 4 * k * m - 2 * k - 2 * (m : Int) * m - m + 2))
    (hg123 :
      let k : Int := 2 * (m : Int) - 2 * (t : Int) - 2
      0 < -12 * (k * k * k * k) + 30 * (k * k * k * m) - 30 * (k * k * k) -
          12 * (k * k * m * m) + 18 * (k * k * m) - 6 * (k * m * m) +
          18 * (k * m) - 6 * (m * m) ∧
      0 < -10 * (k * k * k * k) + 31 * (k * k * k * m) - 29 * (k * k * k) -
          15 * (k * k * m * m) + 15 * (k * k * m) - k * k -
          4 * (k * m * m) + 14 * (k * m) - m * m ∧
      0 < -8 * (k * k * k) + 28 * (k * k * m) - 20 * (k * k) - 14 * (k * m * m) +
          4 * (k * m) + 6 * k - 2 * (m * m) + 6 * m) :
    False := by
  dsimp only at hpoly hg0 hg123
  have hm_ge1 : 1 ≤ m := by omega
  have helim := convex_comb_elim k1 p1 p2 s (2 * t - s) m hm_ge1 hk1 hp
  dsimp only at helim
  have hb1_le : s * (s - 1) + min ((2 * t - s) * (m + 1) - ((2 * m - 2 * t - 1) * (m - 2) - s))
      ((p1 + 2 * p2 + (s - 2 * k1)) * (2 * t - s)) ≤
      s * (s - 1) + (p1 + 2 * p2 + (s - 2 * k1)) * (2 * t - s) := by omega
  have h6_min : 6 * min (s * (s - 1) + min ((2 * t - s) * (m + 1) - ((2 * m - 2 * t - 1) * (m - 2) - s))
        ((p1 + 2 * p2 + (s - 2 * k1)) * (2 * t - s)))
      (2 * (k1 - p1 - p2) * (s - 1) + p1 * ((m - 1) + (s - 1) + (2 * t - s)) +
        2 * p2 * m + (s - 2 * k1) * (m - 1)) ≤
      2 * (s * (s - 1) + (p1 + 2 * p2 + (s - 2 * k1)) * (2 * t - s)) +
      4 * (2 * (k1 - p1 - p2) * (s - 1) + p1 * ((m - 1) + (s - 1) + (2 * t - s)) +
        2 * p2 * m + (s - 2 * k1) * (m - 1)) := by omega
  have hk_ge : 2 ≤ 2 * m - 2 * t - 2 := by omega
  have ht_pos : 1 ≤ t := by omega
  have hm_t : m + 1 ≤ 2 * t := by omega
  have hsum_dN_ge_s : s ≤ (2 * m - 2 * t - 1) * (m - 2) := by
    have h3t : 3 * t ≤ (2 * m - 2 * t - 1) * (m - 2) :=
      Nat.mul_le_mul (show 3 ≤ 2 * m - 2 * t - 1 by omega) ht
    omega
  have htot_eq : 2 * t + 4 * t * (m - t - 2) = 2 * t * (2 * m - 2 * t - 3) := by
    have h1 : 2 * m - 2 * t - 3 = 1 + 2 * (m - t - 2) := by omega
    have h2 : 4 * t * (m - t - 2) = 2 * t * (2 * (m - t - 2)) := by
      have : 4 * t = (2 * t) * 2 := by omega
      rw [this, Nat.mul_assoc]
    rw [h1, Nat.mul_add, Nat.mul_one, h2]
  have hs_k_ub : (2 * m - 2 * t - 2) * s ≤ (2 * m - 2 * t - 1) * (2 * t - m + 2) := by
    have h1 : (2 * t - s) * (2 * m - 2 * t - 1) + s * (2 * m - 2 * t - 1) =
        (2 * m - 2 * t - 1) * (2 * t) := by
      rw [← Nat.add_mul, Nat.mul_comm _ (2 * m - 2 * t - 1)]
      congr 1; omega
    have h2 : (2 * m - 2 * t - 1) * (m - 2) + (2 * m - 2 * t - 1) * (2 * t - m + 2) =
        (2 * m - 2 * t - 1) * (2 * t) := by
      rw [← Nat.mul_add]; congr 1; omega
    have h3 : s * (2 * m - 2 * t - 1) = s * (2 * m - 2 * t - 2) + s := by
      have h4 : 2 * m - 2 * t - 1 = (2 * m - 2 * t - 2) + 1 := by omega
      rw [h4, Nat.mul_add, Nat.mul_one]
    have hsub : (2 * m - 2 * t - 1) * (m - 2) - s + s = (2 * m - 2 * t - 1) * (m - 2) :=
      Nat.sub_add_cancel hsum_dN_ge_s
    have hmul_comm : (2 * m - 2 * t - 2) * s = s * (2 * m - 2 * t - 2) :=
      Nat.mul_comm _ _
    omega
  let mi : Int := m
  let ti : Int := t
  let si : Int := s
  let Si : Int := 2 * ti
  let ki : Int := 2 * mi - Si - 2
  let Ms : Int := (ki + 1) * (mi - ki)
  let X : Int := ki * si
  have hX0 : 0 ≤ X := Int.mul_nonneg (by omega) (by omega)
  have hXMs : X ≤ Ms := by
    have h1 : ki + 1 = ((2 * m - 2 * t - 1 : Nat) : Int) := by dsimp only [ki, Si]; omega
    have h2 : mi - ki = ((2 * t - m + 2 : Nat) : Int) := by dsimp only [ki, Si]; omega
    have h3 : ki = ((2 * m - 2 * t - 2 : Nat) : Int) := by dsimp only [ki, Si]; omega
    have hMs_nat : Ms = ((2 * m - 2 * t - 1) * (2 * t - m + 2) : Nat) := by
      dsimp only [Ms]; rw [h1, h2, Int.natCast_mul]
    have hX_nat : X = ((2 * m - 2 * t - 2) * s : Nat) := by
      dsimp only [X, si]; rw [h3, Int.natCast_mul]
    rw [hX_nat, hMs_nat]
    exact Int.ofNat_le.mpr hs_k_ub
  have hMs_pos : 0 < Ms := Int.mul_pos (by dsimp only [ki, Si]; omega) (by dsimp only [ki, Si]; omega)
  have hki_pos : 0 < ki := by dsimp only [ki, Si]; omega
  have hki2_pos : 0 < ki * ki := Int.mul_pos hki_pos hki_pos
  have hbridge := g_expr_bridgeI mi ti si
  dsimp only at hbridge
  rcases hbridge with ⟨_, hbr1, hbr2, hbr3⟩
  have hend := endpoint_km_ids ki mi
  dsimp only at hend
  rcases hend with ⟨hend1, hend2, hend3⟩
  have hdb_sub1 : (2 * m - 2 * t - 1) * (m - 2) - s ≤ (2 * t - s) * (m + 1) := by
    have h1' := Nat.le_trans hdN_U0 (Nat.mul_le_mul_left (2 * t - s) (show 2 * m - 2 * t - 1 ≤ m + 1 by omega))
    omega
  have hdb_cast : (((2 * t - s) * (m + 1) - ((2 * m - 2 * t - 1) * (m - 2) - s) : Nat) : Int) =
      (Si - si) * (mi + 1) - ((ki + 1) * (mi - 2) - si) := by
    have h1 : ((2 * t - s : Nat) : Int) = Si - si := by dsimp only [Si, si]; omega
    have h2 : ((2 * m - 2 * t - 1 : Nat) : Int) = ki + 1 := by dsimp only [ki, Si]; omega
    have h3 : ((m - 2 : Nat) : Int) = mi - 2 := by omega
    have hA : (((2 * t - s) * (m + 1) : Nat) : Int) = (Si - si) * (mi + 1) := by
      rw [Int.natCast_mul, h1]; congr 1
    have hB0 : (((2 * m - 2 * t - 1) * (m - 2) : Nat) : Int) = (ki + 1) * (mi - 2) := by
      rw [Int.natCast_mul, h2, h3]
    have hB : (((2 * m - 2 * t - 1) * (m - 2) - s : Nat) : Int) = (ki + 1) * (mi - 2) - si := by
      rw [Int.natCast_sub hsum_dN_ge_s, hB0]
    rw [Int.natCast_sub hdb_sub1, hA, hB]
  have htot_cast : ((2 * t * (2 * m - 2 * t - 3) : Nat) : Int) = Si * (ki - 1) := by
    have h1 : ((2 * m - 2 * t - 3 : Nat) : Int) = ki - 1 := by dsimp only [ki, Si]; omega
    have h2 : ((2 * t : Nat) : Int) = Si := by dsimp only [Si]; omega
    rw [Int.natCast_mul, h1, h2]
  have hcc := convex_comb_elim k1 p1 p2 s (2 * t - s) m (by omega) hk1 hp
  dsimp only at hcc
  have hle_max : 6 * (2 * t * (2 * m - 2 * t - 3)) ≤
      max (6 * s * (s - 1)) (max (s * (4 * (s - 1) + 3 * (2 * t - s) + 2 * m - 2))
        (2 * s * ((s - 1) + (2 * t - s) + 2 * m))) +
      6 * ((2 * t - s) * (m + 1) - ((2 * m - 2 * t - 1) * (m - 2) - s)) := by
    rw [← htot_eq]
    have hm1 : min (s * (s - 1) + min ((2 * t - s) * (m + 1) - ((2 * m - 2 * t - 1) * (m - 2) - s))
          ((p1 + 2 * p2 + (s - 2 * k1)) * (2 * t - s)))
        (2 * (k1 - p1 - p2) * (s - 1) + p1 * ((m - 1) + (s - 1) + (2 * t - s)) +
          2 * p2 * m + (s - 2 * k1) * (m - 1)) ≤
        s * (s - 1) + (p1 + 2 * p2 + (s - 2 * k1)) * (2 * t - s) :=
      Nat.le_trans (Nat.min_le_left _ _) (Nat.add_le_add_left (Nat.min_le_right _ _) _)
    have hm2 : min (s * (s - 1) + min ((2 * t - s) * (m + 1) - ((2 * m - 2 * t - 1) * (m - 2) - s))
          ((p1 + 2 * p2 + (s - 2 * k1)) * (2 * t - s)))
        (2 * (k1 - p1 - p2) * (s - 1) + p1 * ((m - 1) + (s - 1) + (2 * t - s)) +
          2 * p2 * m + (s - 2 * k1) * (m - 1)) ≤
        2 * (k1 - p1 - p2) * (s - 1) + p1 * ((m - 1) + (s - 1) + (2 * t - s)) +
          2 * p2 * m + (s - 2 * k1) * (m - 1) :=
      Nat.min_le_right _ _
    omega
  have hs_sub1 : ((s * (s - 1) : Nat) : Int) = si * (si - 1) := by
    by_cases hs0 : s = 0
    · simp [si, hs0]
    · have : ((s - 1 : Nat) : Int) = si - 1 := by omega
      simp [si]; rw [this]
  have h0_scaled : 0 < (ki * ki) * (6 * (-ki * ki + 4 * ki * mi - 2 * ki - 2 * mi * mi - mi + 2)) :=
    Int.mul_pos hki2_pos hg0
  have hcases :
      6 * (2 * t * (2 * m - 2 * t - 3)) ≤
        6 * s * (s - 1) + 6 * ((2 * t - s) * (m + 1) - ((2 * m - 2 * t - 1) * (m - 2) - s)) ∨
      6 * (2 * t * (2 * m - 2 * t - 3)) ≤
        s * (4 * (s - 1) + 3 * (2 * t - s) + 2 * m - 2) +
        6 * ((2 * t - s) * (m + 1) - ((2 * m - 2 * t - 1) * (m - 2) - s)) ∨
      6 * (2 * t * (2 * m - 2 * t - 3)) ≤
        2 * s * ((s - 1) + (2 * t - s) + 2 * m) +
        6 * ((2 * t - s) * (m + 1) - ((2 * m - 2 * t - 1) * (m - 2) - s)) := by
    rcases Nat.le_total (s * (4 * (s - 1) + 3 * (2 * t - s) + 2 * m - 2))
        (2 * s * ((s - 1) + (2 * t - s) + 2 * m)) with h23 | h23
    · rw [Nat.max_eq_right h23] at hle_max
      rcases Nat.le_total (6 * s * (s - 1)) (2 * s * ((s - 1) + (2 * t - s) + 2 * m)) with h13' | h13'
      · rw [Nat.max_eq_right h13'] at hle_max; exact Or.inr (Or.inr hle_max)
      · rw [Nat.max_eq_left h13'] at hle_max; exact Or.inl hle_max
    · rw [Nat.max_eq_left h23] at hle_max
      rcases Nat.le_total (6 * s * (s - 1)) (s * (4 * (s - 1) + 3 * (2 * t - s) + 2 * m - 2)) with h12 | h12
      · rw [Nat.max_eq_right h12] at hle_max; exact Or.inr (Or.inl hle_max)
      · rw [Nat.max_eq_left h12] at hle_max; exact Or.inl hle_max
  rcases hcases with hC1_nat | hC2_nat | hC3_nat
  · have hC1_int : 6 * (Si * (ki - 1)) - 6 * ((Si - si) * (mi + 1) - ((ki + 1) * (mi - 2) - si)) -
        6 * si * (si - 1) ≤ 0 := by
      have hs6 : ((6 * s * (s - 1) : Nat) : Int) = 6 * si * (si - 1) := by
        rw [Nat.mul_assoc, Int.natCast_mul, hs_sub1]; simp [Int.mul_assoc]
      have hle := Int.ofNat_le.mpr hC1_nat
      rw [Int.natCast_add, Int.natCast_mul 6 _, Int.natCast_mul 6 _, htot_cast, hdb_cast, hs6] at hle
      omega
    have hconc := concav_posI _ (6 * ki * (mi + 1)) 6 Ms X hMs_pos hX0 hXMs (by omega)
      h0_scaled (by rw [hend1]; exact hg123.1)
    rw [← hbr1] at hconc
    have hnonpos : (ki * ki) * (6 * (Si * (ki - 1)) -
        6 * ((Si - si) * (mi + 1) - ((ki + 1) * (mi - 2) - si)) - 6 * si * (si - 1)) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hC1_int
    dsimp only [Si, ki] at hnonpos
    omega
  · have hC2_int : 6 * (Si * (ki - 1)) - 6 * ((Si - si) * (mi + 1) - ((ki + 1) * (mi - 2) - si)) -
        si * (4 * (si - 1) + 3 * (Si - si) + 2 * mi - 2) ≤ 0 := by
      have hle := Int.ofNat_le.mpr hC2_nat
      rw [Int.natCast_add, Int.natCast_mul 6 _, Int.natCast_mul 6 _, htot_cast, hdb_cast] at hle
      by_cases hs0 : s = 0
      · have hsi0 : si = 0 := by simp [si, hs0]
        rw [hsi0] at hle ⊢
        simp only [hs0, Nat.zero_mul, Int.natCast_zero, Int.zero_add] at hle
        simp only [Int.zero_mul, Int.sub_zero] at hle ⊢
        have h6 : ((6 : Nat) : Int) = 6 := rfl
        rw [h6] at hle
        omega
      · have hs1 : ((s - 1 : Nat) : Int) = si - 1 := by omega
        have hd_cast : ((2 * t - s : Nat) : Int) = Si - si := by dsimp only [Si, si]; omega
        have hsum_pos : 2 ≤ 4 * (s - 1) + 3 * (2 * t - s) + 2 * m := by omega
        have h4 : ((4 * (s - 1) + 3 * (2 * t - s) + 2 * m - 2 : Nat) : Int) =
            4 * (si - 1) + 3 * (Si - si) + 2 * mi - 2 := by
          rw [Int.natCast_sub hsum_pos]
          simp only [Int.natCast_add, Int.natCast_mul, hs1, hd_cast]
          omega
        have hmul : ((s * (4 * (s - 1) + 3 * (2 * t - s) + 2 * m - 2) : Nat) : Int) =
            si * (4 * (si - 1) + 3 * (Si - si) + 2 * mi - 2) := by
          rw [Int.natCast_mul, h4]
        rw [hmul] at hle
        have h6 : ((6 : Nat) : Int) = 6 := rfl
        rw [h6] at hle
        omega
    have hconc := concav_posI _ (ki * (3 * ki - 2 * mi + 12)) 1 Ms X hMs_pos hX0 hXMs (by omega)
      h0_scaled (by rw [hend2]; exact hg123.2.1)
    rw [← hbr2] at hconc
    have hnonpos : (ki * ki) * (6 * (Si * (ki - 1)) -
        6 * ((Si - si) * (mi + 1) - ((ki + 1) * (mi - 2) - si)) -
        si * (4 * (si - 1) + 3 * (Si - si) + 2 * mi - 2)) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hC2_int
    dsimp only [Si, ki] at hnonpos
    omega
  · have hC3_int : 6 * (Si * (ki - 1)) - 6 * ((Si - si) * (mi + 1) - ((ki + 1) * (mi - 2) - si)) -
        2 * si * ((si - 1) + (Si - si) + 2 * mi) ≤ 0 := by
      have hle := Int.ofNat_le.mpr hC3_nat
      rw [Int.natCast_add, Int.natCast_mul 6 _, Int.natCast_mul 6 _, htot_cast, hdb_cast] at hle
      by_cases hs0 : s = 0
      · have hsi0 : si = 0 := by simp [si, hs0]
        rw [hsi0] at hle ⊢
        simp only [hs0, Nat.mul_zero, Nat.zero_mul, Int.natCast_zero, Int.zero_add] at hle
        simp only [Int.mul_zero, Int.zero_mul, Int.sub_zero] at hle ⊢
        have h6 : ((6 : Nat) : Int) = 6 := rfl
        rw [h6] at hle
        omega
      · have hs1 : ((s - 1 : Nat) : Int) = si - 1 := by omega
        have hd_cast : ((2 * t - s : Nat) : Int) = Si - si := by dsimp only [Si, si]; omega
        have h4 : (((s - 1) + (2 * t - s) + 2 * m : Nat) : Int) = (si - 1) + (Si - si) + 2 * mi := by
          simp only [Int.natCast_add, Int.natCast_mul, hs1, hd_cast]
          omega
        have hmul : ((2 * s * ((s - 1) + (2 * t - s) + 2 * m) : Nat) : Int) =
            2 * si * ((si - 1) + (Si - si) + 2 * mi) := by
          rw [Nat.mul_assoc, Int.natCast_mul 2 _, Int.natCast_mul s _, h4]
          have h2 : ((2 : Nat) : Int) = 2 := rfl
          rw [h2, Int.mul_assoc 2 si _]
        rw [hmul] at hle
        have h6 : ((6 : Nat) : Int) = 6 := rfl
        rw [h6] at hle
        omega
    have h0_ki : 0 < ki * (6 * (-ki * ki + 4 * ki * mi - 2 * ki - 2 * mi * mi - mi + 2)) :=
      Int.mul_pos hki_pos hg0
    have hconc := concav_posI _ (2 * (ki - mi + 3)) 0 Ms X hMs_pos hX0 hXMs (by omega)
      h0_ki (by rw [hend3]; exact hg123.2.2)
    rw [← hbr3] at hconc
    have hnonpos : ki * (6 * (Si * (ki - 1)) -
        6 * ((Si - si) * (mi + 1) - ((ki + 1) * (mi - 2) - si)) -
        2 * si * ((si - 1) + (Si - si) + 2 * mi)) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hC3_int
    dsimp only [Si, ki] at hnonpos
    omega

private theorem g0_of_100 (k m : Int)
    (h : 0 < -6 * ((100 * k) * (100 * k)) + 24 * ((100 * k) * (100 * m)) - 1200 * (100 * k) -
        12 * ((100 * m) * (100 * m)) - 600 * (100 * m) + 120000) :
    0 < 6 * (-k * k + 4 * k * m - 2 * k - 2 * m * m - m + 2) := by
  have hs := poly_scale_100 (100 * k) (100 * m) k m rfl rfl
  have h1 : 10000 * (6 * (-k * k + 4 * k * m - 2 * k - 2 * m * m - m + 2)) =
      -6 * ((100 * k) * (100 * k)) + 24 * ((100 * k) * (100 * m)) - 1200 * (100 * k) -
        12 * ((100 * m) * (100 * m)) - 600 * (100 * m) + 120000 := by
    rw [hs.1, hs.2.1, hs.2.2.1]
    have ha : (-k) * k = -(k * k) := Int.neg_mul k k
    have hb : 4 * k * m = 4 * (k * m) := Int.mul_assoc 4 k m
    have hc : 2 * m * m = 2 * (m * m) := Int.mul_assoc 2 m m
    rw [ha, hb, hc]; omega
  omega

private theorem g1_of_100 (k m : Int)
    (h : 0 < -12 * ((100 * k) * (100 * k) * (100 * k) * (100 * k)) +
        30 * ((100 * k) * (100 * k) * (100 * k) * (100 * m)) -
        3000 * ((100 * k) * (100 * k) * (100 * k)) -
        12 * ((100 * k) * (100 * k) * (100 * m) * (100 * m)) +
        1800 * ((100 * k) * (100 * k) * (100 * m)) -
        600 * ((100 * k) * (100 * m) * (100 * m)) +
        180000 * ((100 * k) * (100 * m)) - 60000 * ((100 * m) * (100 * m))) :
    0 < -12 * (k * k * k * k) + 30 * (k * k * k * m) - 30 * (k * k * k) -
        12 * (k * k * m * m) + 18 * (k * k * m) - 6 * (k * m * m) +
        18 * (k * m) - 6 * (m * m) := by
  have hs := poly_scale_100 (100 * k) (100 * m) k m rfl rfl
  have h1 : 100000000 * (-12 * (k * k * k * k) + 30 * (k * k * k * m) - 30 * (k * k * k) -
        12 * (k * k * m * m) + 18 * (k * k * m) - 6 * (k * m * m) + 18 * (k * m) - 6 * (m * m)) =
      -12 * ((100 * k) * (100 * k) * (100 * k) * (100 * k)) +
        30 * ((100 * k) * (100 * k) * (100 * k) * (100 * m)) -
        3000 * ((100 * k) * (100 * k) * (100 * k)) -
        12 * ((100 * k) * (100 * k) * (100 * m) * (100 * m)) +
        1800 * ((100 * k) * (100 * k) * (100 * m)) -
        600 * ((100 * k) * (100 * m) * (100 * m)) +
        180000 * ((100 * k) * (100 * m)) - 60000 * ((100 * m) * (100 * m)) := by
    rw [hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2.2.2,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.1, hs.2.2.1]
    omega
  omega

private theorem g2_of_100 (k m : Int)
    (h : 0 < -10 * ((100 * k) * (100 * k) * (100 * k) * (100 * k)) +
        31 * ((100 * k) * (100 * k) * (100 * k) * (100 * m)) -
        2900 * ((100 * k) * (100 * k) * (100 * k)) -
        15 * ((100 * k) * (100 * k) * (100 * m) * (100 * m)) +
        1500 * ((100 * k) * (100 * k) * (100 * m)) -
        10000 * ((100 * k) * (100 * k)) -
        400 * ((100 * k) * (100 * m) * (100 * m)) +
        140000 * ((100 * k) * (100 * m)) - 10000 * ((100 * m) * (100 * m))) :
    0 < -10 * (k * k * k * k) + 31 * (k * k * k * m) - 29 * (k * k * k) -
        15 * (k * k * m * m) + 15 * (k * k * m) - k * k -
        4 * (k * m * m) + 14 * (k * m) - m * m := by
  have hs := poly_scale_100 (100 * k) (100 * m) k m rfl rfl
  have h1 : 100000000 * (-10 * (k * k * k * k) + 31 * (k * k * k * m) - 29 * (k * k * k) -
        15 * (k * k * m * m) + 15 * (k * k * m) - k * k - 4 * (k * m * m) + 14 * (k * m) - m * m) =
      -10 * ((100 * k) * (100 * k) * (100 * k) * (100 * k)) +
        31 * ((100 * k) * (100 * k) * (100 * k) * (100 * m)) -
        2900 * ((100 * k) * (100 * k) * (100 * k)) -
        15 * ((100 * k) * (100 * k) * (100 * m) * (100 * m)) +
        1500 * ((100 * k) * (100 * k) * (100 * m)) -
        10000 * ((100 * k) * (100 * k)) -
        400 * ((100 * k) * (100 * m) * (100 * m)) +
        140000 * ((100 * k) * (100 * m)) - 10000 * ((100 * m) * (100 * m)) := by
    rw [hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2.2.2,
      hs.2.2.2.2.1, hs.1, hs.2.2.2.2.2.1, hs.2.1, hs.2.2.1]
    omega
  omega

private theorem g3_of_100 (k m : Int)
    (h : 0 < -8 * ((100 * k) * (100 * k) * (100 * k)) +
        28 * ((100 * k) * (100 * k) * (100 * m)) -
        2000 * ((100 * k) * (100 * k)) -
        14 * ((100 * k) * (100 * m) * (100 * m)) +
        400 * ((100 * k) * (100 * m)) +
        60000 * (100 * k) - 200 * ((100 * m) * (100 * m)) + 60000 * (100 * m)) :
    0 < -8 * (k * k * k) + 28 * (k * k * m) - 20 * (k * k) - 14 * (k * m * m) +
        4 * (k * m) + 6 * k - 2 * (m * m) + 6 * m := by
  have hs := poly_scale_100 (100 * k) (100 * m) k m rfl rfl
  have h1 : 1000000 * (-8 * (k * k * k) + 28 * (k * k * m) - 20 * (k * k) - 14 * (k * m * m) +
        4 * (k * m) + 6 * k - 2 * (m * m) + 6 * m) =
      -8 * ((100 * k) * (100 * k) * (100 * k)) +
        28 * ((100 * k) * (100 * k) * (100 * m)) -
        2000 * ((100 * k) * (100 * k)) -
        14 * ((100 * k) * (100 * m) * (100 * m)) +
        400 * ((100 * k) * (100 * m)) +
        60000 * (100 * k) - 200 * ((100 * m) * (100 * m)) + 60000 * (100 * m) := by
    rw [hs.2.2.2.1, hs.2.2.2.2.1, hs.1, hs.2.2.2.2.2.1, hs.2.1, hs.2.2.1]
    omega
  omega

/-- **Unconditional Linear Closure past `1.37m` (`even_ultra_ib_linear_137_200`)**:
    In Ultra-Rigid Case Ib (`96 ≤ m`, `200 * t ≤ 137 * m`, `t ≤ m - 2`),
    every profile `P'` admits an `(m - 1)`-stable matching. -/
theorem even_ultra_ib_linear_137_200 {m t : Nat} (hm96 : 96 ≤ m) (h137 : 200 * t ≤ 137 * m)
    (ht : t ≤ m - 2) (P' : PrefProfile (2 * m))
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
  by_cases h13 : 20 * t ≤ 13 * m
  · exact even_ultra_ib_linear_13_20 (by omega) h13 ht P' hM1 hUH hpiv hCaseIb
  · have ht13 : 13 * m < 20 * t := by omega
    apply Classical.byContradiction
    intro hno
    obtain ⟨s, k1, p1, p2, hs, hk1, _, hp, _, hdN_U0, hpoly⟩ :=
      even_ultra_ib_r3_zeroAsym_poly (by omega) ht P' hno hM1 hUH hpiv hCaseIb
    let mi : Int := m
    let ki : Int := 2 * mi - 2 * (t : Int) - 2
    let u : Int := (m - 96 : Nat)
    let c : Int := 100 * ki - (5848 + 63 * u)
    have hu : 0 ≤ u := by omega
    have h100k : 100 * ki = 5848 + 63 * u + c := by omega
    have hc : 0 ≤ c := by dsimp only [c, ki, u, mi]; omega
    have hc_ub : c ≤ 7 * (96 + u) := by dsimp only [c, ki, u, mi]; omega
    have h100m : 100 * mi = 9600 + 100 * u := by dsimp only [u, mi]; omega
    have hp012 := eval_KM_poly_137 u c hu hc hc_ub
    dsimp only at hp012
    rw [← h100k, ← h100m] at hp012
    rcases hp012 with ⟨h0_sc, h1_sc, h2_sc⟩
    have hg0 : 0 < 6 * (-ki * ki + 4 * ki * mi - 2 * ki - 2 * mi * mi - mi + 2) :=
      g0_of_100 ki mi h0_sc
    have hg1 : 0 < -12 * (ki * ki * ki * ki) + 30 * (ki * ki * ki * mi) - 30 * (ki * ki * ki) -
        12 * (ki * ki * mi * mi) + 18 * (ki * ki * mi) - 6 * (ki * mi * mi) +
        18 * (ki * mi) - 6 * (mi * mi) :=
      g1_of_100 ki mi h1_sc
    have hg2 : 0 < -10 * (ki * ki * ki * ki) + 31 * (ki * ki * ki * mi) - 29 * (ki * ki * ki) -
        15 * (ki * ki * mi * mi) + 15 * (ki * ki * mi) - ki * ki -
        4 * (ki * mi * mi) + 14 * (ki * mi) - mi * mi :=
      g2_of_100 ki mi h2_sc
    have hg3 : 0 < -8 * (ki * ki * ki) + 28 * (ki * ki * mi) - 20 * (ki * ki) - 14 * (ki * mi * mi) +
        4 * (ki * mi) + 6 * ki - 2 * (mi * mi) + 6 * mi := by
      by_cases hm115 : m ≤ 114
      · exact checkG3_extract checkG3_137_ok hm96 hm115 (by omega) ht13 h137
      · let u3 : Int := (m - 115 : Nat)
        let c3 : Int := 100 * ki - (7045 + 63 * u3)
        have hu3 : 0 ≤ u3 := by omega
        have h100k3 : 100 * ki = 7045 + 63 * u3 + c3 := by omega
        have hc3 : 0 ≤ c3 := by dsimp only [c3, ki, u3, mi]; omega
        have hc3_ub : c3 ≤ 7 * (115 + u3) := by dsimp only [c3, ki, u3, mi]; omega
        have h100m3 : 100 * mi = 11500 + 100 * u3 := by dsimp only [u3, mi]; omega
        have hp3 := eval_g3_poly_137 u3 c3 hu3 hc3 hc3_ub
        dsimp only at hp3
        rw [← h100k3, ← h100m3] at hp3
        exact g3_of_100 ki mi hp3
    exact r3_contradiction_from_pos (by omega) ht ht13 hs hk1 hp hdN_U0 hpoly hg0 ⟨hg1, hg2, hg3⟩

/-- **Unconditional Linear Closure past `1.38m` (`even_ultra_ib_linear_138_200`)**:
    In Ultra-Rigid Case Ib (`159 ≤ m`, `200 * t ≤ 138 * m`, `t ≤ m - 2`),
    every profile `P'` admits an `(m - 1)`-stable matching. -/
theorem even_ultra_ib_linear_138_200 {m t : Nat} (hm159 : 159 ≤ m) (h138 : 200 * t ≤ 138 * m)
    (ht : t ≤ m - 2) (P' : PrefProfile (2 * m))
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
  by_cases h13 : 20 * t ≤ 13 * m
  · exact even_ultra_ib_linear_13_20 (by omega) h13 ht P' hM1 hUH hpiv hCaseIb
  · have ht13 : 13 * m < 20 * t := by omega
    apply Classical.byContradiction
    intro hno
    obtain ⟨s, k1, p1, p2, hs, hk1, _, hp, _, hdN_U0, hpoly⟩ :=
      even_ultra_ib_r3_zeroAsym_poly (by omega) ht P' hno hM1 hUH hpiv hCaseIb
    let mi : Int := m
    let ki : Int := 2 * mi - 2 * (t : Int) - 2
    let u : Int := (m - 159 : Nat)
    let c : Int := 100 * ki - (9658 + 62 * u)
    have hu : 0 ≤ u := by omega
    have h100k : 100 * ki = 9658 + 62 * u + c := by omega
    have hc : 0 ≤ c := by dsimp only [c, ki, u, mi]; omega
    have hc_ub : c ≤ 8 * (159 + u) := by dsimp only [c, ki, u, mi]; omega
    have h100m : 100 * mi = 15900 + 100 * u := by dsimp only [u, mi]; omega
    have hp012 := eval_KM_poly_138 u c hu hc hc_ub
    dsimp only at hp012
    rw [← h100k, ← h100m] at hp012
    rcases hp012 with ⟨h0_sc, h1_sc, h2_sc⟩
    have hg0 : 0 < 6 * (-ki * ki + 4 * ki * mi - 2 * ki - 2 * mi * mi - mi + 2) :=
      g0_of_100 ki mi h0_sc
    have hg1 : 0 < -12 * (ki * ki * ki * ki) + 30 * (ki * ki * ki * mi) - 30 * (ki * ki * ki) -
        12 * (ki * ki * mi * mi) + 18 * (ki * ki * mi) - 6 * (ki * mi * mi) +
        18 * (ki * mi) - 6 * (mi * mi) :=
      g1_of_100 ki mi h1_sc
    have hg2 : 0 < -10 * (ki * ki * ki * ki) + 31 * (ki * ki * ki * mi) - 29 * (ki * ki * ki) -
        15 * (ki * ki * mi * mi) + 15 * (ki * ki * mi) - ki * ki -
        4 * (ki * mi * mi) + 14 * (ki * mi) - mi * mi :=
      g2_of_100 ki mi h2_sc
    have hg3 : 0 < -8 * (ki * ki * ki) + 28 * (ki * ki * mi) - 20 * (ki * ki) - 14 * (ki * mi * mi) +
        4 * (ki * mi) + 6 * ki - 2 * (mi * mi) + 6 * mi := by
      by_cases hm185 : m ≤ 184
      · exact checkG3_extract checkG3_138_ok hm159 hm185 (by omega) ht13 h138
      · let u3 : Int := (m - 185 : Nat)
        let c3 : Int := 100 * ki - (11270 + 62 * u3)
        have hu3 : 0 ≤ u3 := by omega
        have h100k3 : 100 * ki = 11270 + 62 * u3 + c3 := by omega
        have hc3 : 0 ≤ c3 := by dsimp only [c3, ki, u3, mi]; omega
        have hc3_ub : c3 ≤ 8 * (185 + u3) := by dsimp only [c3, ki, u3, mi]; omega
        have h100m3 : 100 * mi = 18500 + 100 * u3 := by dsimp only [u3, mi]; omega
        have hp3 := eval_g3_poly_138 u3 c3 hu3 hc3 hc3_ub
        dsimp only at hp3
        rw [← h100k3, ← h100m3] at hp3
        exact g3_of_100 ki mi hp3
    exact r3_contradiction_from_pos (by omega) ht ht13 hs hk1 hp hdN_U0 hpoly hg0 ⟨hg1, hg2, hg3⟩

end StableRoommates

