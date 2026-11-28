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
# Problem 2 Round 6 — Breakthrough 6A: `H_m`-Bridge Forcing, Complete `A_u` Isolation,
# and Tightened Global / `t = m - 2` `e_H` Lower Bounds

Formalizes in Lean 4 core (`Init` only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`):
1. **`even_Hm_bridge_forcing`**:
   In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
   whenever `v₁ ∈ V₁` (`v₁.val < 2 * t`) and `u₀ ∈ U₀` (`2 * t ≤ u₀.val < 2 * m - 1`) satisfy
   `P'.rank u₀ v₁ ≤ m - 1` AND `P'.rank v₁ u₀ = m`, for `w₁ := m1Partner v₁`:
   - `P'.rank v₁ w₁ = 1`,
   - `w₁` has NO `H_{m-1}`-neighbors in `V₁` other than `v₁` (`deg_{H_{m-1}[V₁]}(w₁) = 1`).
2. **`even_Hm_bridge_forcing_deg_ge2`**:
   Contrapositive: if `deg_{H_{m-1}[V₁]}(m1Partner v₁) ≥ 2`, then for every `u₀ ∈ U₀` with
   `P'.rank u₀ v₁ ≤ m - 1`, we have `m + 1 ≤ P'.rank v₁ u₀`.
3. **`even_Au_isolated_in_H`**:
   Combining `even_gout_forcing` with `even_Hm_bridge_forcing`: for every `a ∈ V₁`, `u ∈ U₀`,
   if `P'.rank a u ≤ m - 1` (`a ∈ A_u`), then `P'.rank (m1Partner a) a = 1` AND
   `deg_{H_{m-1}[V₁]}(a) = 1` (hence `e_H[A, V₁ \ M₁] = 0` and `e_H[A_u, B_u] = 0`).
4. **`even_Bu_choose2_bound_tight` & `even_Bu_sum_bound_tight`**:
   Eliminates `e_H[A_u, B_u]` from Breakthrough B:
   - `k_u * (k_u - 1) ≤ 2 * (k_u + e_0[B_u])` for every `u ∈ U₀`,
   - `∑_{u ∈ U₀} k_u * (k_u - 1) ≤ 2 * (K + e_0)`.
5. **`even_K_sq_global_tight`, `even_eH_global_linear_tight`, & `even_t_m_sub_2_eH_linear_13`**:
   - Global Cauchy–Schwarz bound for all `3 ≤ m`, `t ≤ m - 2`:
     `K * K + 4 * (2 * m - 2 * t - 1) * t * (m - t - 1) ≤ (2 * m - 2 * t - 1) * (5 * K + 2 * e_H)`
     and `8 * t * (2 * m - 2 * t - 2) ≤ 8 * e_H + 25 * (2 * m - 2 * t - 1)`.
   - At `t = m - 2` (`3 ≤ m`):
     `K * K + 12 * (m - 2) ≤ 15 * K + 6 * e_H` and **`2 * m - 13 ≤ e_H`** unconditionally.
-/

@[expose] public section

namespace StableRoommates

/-! ### 1. List & Sum Helpers -/

private theorem m1Partner_ne_self6 {m : Nat} (x : Fin (2 * m)) : m1Partner x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  by_cases he : x.val % 2 = 0 <;> simp [m1Partner, he] at hv <;> omega

private theorem nodup_map_on6 {α β : Type} {f : α → β} {L : List α}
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

private theorem nodup_v1List6 {m t : Nat} (ht : 2 * t ≤ 2 * m) : (v1List5 t ht).Nodup := by
  dsimp only [v1List5]
  refine nodup_map_on6 (List.nodup_finRange (2 * t)) ?_
  intro a _ b _ h
  exact Fin.ext (by have := congrArg Fin.val h; simpa using this)

private theorem nodup_u0List6 {m t : Nat} : (u0List5 (m := m) t).Nodup :=
  (List.nodup_finRange (2 * m)).filter _

private theorem mem_v1List6 {m t : Nat} (ht : 2 * t ≤ 2 * m) (x : Fin (2 * m)) :
    x ∈ v1List5 t ht ↔ x.val < 2 * t := by
  dsimp only [v1List5]
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact i.isLt
  · intro hx
    exact List.mem_map.mpr ⟨⟨x.val, hx⟩, List.mem_finRange _, Fin.ext rfl⟩

private theorem mem_u0List6 {m t : Nat} (u : Fin (2 * m)) :
    u ∈ u0List5 (m := m) t ↔ 2 * t ≤ u.val ∧ u.val < 2 * m - 1 := by
  simp [u0List5, List.mem_finRange]

private theorem nodup_length_eq_of_mem_iff6 {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length :=
  Nat.le_antisymm
    (list_nodup_length_le h₁ (fun x hx => (hiff x).mp hx))
    (list_nodup_length_le h₂ (fun x hx => (hiff x).mpr hx))

private theorem length_u0List6 {m t : Nat} (_hm : 1 ≤ m) (_ht : 2 * t ≤ 2 * m - 1) :
    (u0List5 (m := m) t).length = 2 * m - 2 * t - 1 := by
  have heq : (u0List5 (m := m) t).length = ((List.finRange (2 * m - 2 * t - 1)).map
      (fun i => (⟨2 * t + i.val, by omega⟩ : Fin (2 * m)))).length := by
    apply nodup_length_eq_of_mem_iff6 nodup_u0List6
    · apply nodup_map_on6 (List.nodup_finRange _)
      intro a _ b _ hab
      have hval := congrArg Fin.val hab
      simp at hval
      exact Fin.ext (by omega)
    · intro x
      rw [mem_u0List6, List.mem_map]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨⟨x.val - 2 * t, by omega⟩, List.mem_finRange _, Fin.ext (by simp; omega)⟩
      · rintro ⟨i, _, rfl⟩
        simp; omega
  simpa using heq

private theorem m1Partner_pair_ranks6 {m t : Nat} (ht : 2 * t ≤ 2 * m) (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    {a : Fin (2 * m)} (ha : a.val < 2 * t) :
    P'.rank a (m1Partner a) ≤ m - 1 ∧ P'.rank (m1Partner a) a ≤ m - 1 := by
  let idx : Nat := a.val / 2
  have hidx : idx < t := by omega
  have hm1 := hM1 idx hidx
  by_cases hev : a.val % 2 = 0
  · have hae : (⟨2 * idx, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by simp [idx]; omega)
    have hme : (⟨2 * idx + 1, by omega⟩ : Fin (2 * m)) = m1Partner a :=
      Fin.ext (by simp [m1Partner, hev, idx]; omega)
    rwa [hae, hme] at hm1
  · have hae : (⟨2 * idx + 1, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by simp [idx]; omega)
    have hme : (⟨2 * idx, by omega⟩ : Fin (2 * m)) = m1Partner a :=
      Fin.ext (by simp [m1Partner, hev, idx]; omega)
    rw [hae, hme] at hm1
    exact ⟨hm1.2, hm1.1⟩

private theorem sum_map_add6 {α : Type} (L : List α) (g h : α → Nat) :
    (L.map (fun a => g a + h a)).sum = (L.map g).sum + (L.map h).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_const6 {α : Type} (L : List α) (c : Nat) :
    (L.map (fun _ => c)).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega

private theorem sum_map_le_of_le6 {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have has := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem sum_filter_map_eq6 {α : Type} (L : List α) (p : α → Bool) (g : α → Nat) :
    ((L.filter p).map g).sum = (L.map (fun x => if p x then g x else 0)).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    by_cases hp : p a = true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, List.sum_cons, ih]
    · have hf : p a = false := by cases h : p a <;> simp_all
      simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons, ih, Nat.zero_add]

private theorem sum_ind6 {α : Type} (L : List α) (p : α → Bool) :
    (L.map (fun x => if p x then 1 else 0)).sum = (L.filter p).length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    by_cases hp : p a = true
    · simp [hp, ih]; omega
    · have hf : p a = false := by cases h : p a <;> simp_all
      simp [hf, ih]

private theorem sum_map_countP_swap6 {α β : Type} (L1 : List α) (L2 : List β) (p : α → β → Bool) :
    (L1.map (fun a => (L2.filter (fun b => p a b)).length)).sum =
      (L2.map (fun b => (L1.filter (fun a => p a b)).length)).sum := by
  induction L1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
    symm
    have : (L2.map (fun _ => (0 : Nat))).sum = 0 := by rw [sum_map_const6]; omega
    exact this
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hsplit : (L2.map (fun b => (List.filter (fun x => p x b) (a :: as)).length)).sum =
        (L2.map (fun b => (if p a b then 1 else 0) + (as.filter (fun x => p x b)).length)).sum := by
      congr 1; apply List.map_congr_left; intro b _
      by_cases hp : p a b = true
      · simp [hp]; omega
      · have hf : p a b = false := by cases h : p a b <;> simp_all
        simp [hf]
    rw [hsplit, sum_map_add6, sum_ind6]

private theorem triple_sum_swap_le6 {α β : Type} (L1 : List α) (L2 : List β)
    (p : α → β → β → Bool) (f : β → β → Nat)
    (hbd : ∀ b1 ∈ L2, ∀ b2 ∈ L2, (L1.map (fun u => if p u b1 b2 then 1 else 0)).sum ≤ f b1 b2) :
    (L1.map (fun u => (L2.map (fun b1 => (L2.filter (fun b2 => p u b1 b2)).length)).sum)).sum ≤
      (L2.map (fun b1 => (L2.map (fun b2 => f b1 b2)).sum)).sum := by
  have h1 : ∀ l1 : List α,
      (l1.map (fun u => (L2.map (fun b1 => (L2.filter (fun b2 => p u b1 b2)).length)).sum)).sum =
        (L2.map (fun b1 => (l1.map (fun u => (L2.filter (fun b2 => p u b1 b2)).length)).sum)).sum := by
    intro l1
    induction l1 with
    | nil => simp [sum_map_const6]
    | cons u us ih =>
      rw [List.map_cons, List.sum_cons, ih, ← sum_map_add6]
      congr 1
  rw [h1 L1]
  apply sum_map_le_of_le6 L2 _ _
  intro b1 hb1
  rw [sum_map_countP_swap6 L1 L2 (fun u b2 => p u b1 b2)]
  apply sum_map_le_of_le6 L2 _ _
  intro b2 hb2
  rw [← sum_ind6 L1 (fun u => p u b1 b2)]
  exact hbd b1 hb1 b2 hb2

private theorem two_mul_le_sq_add_sq6 (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · obtain ⟨d, rfl⟩ : ∃ d : Nat, b = a + d := ⟨b - a, by omega⟩
    have hda : d * a = a * d := Nat.mul_comm d a
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  · obtain ⟨d, rfl⟩ : ∃ d : Nat, a = b + d := ⟨a - b, by omega⟩
    have hdb : d * b = b * d := Nat.mul_comm d b
    simp only [Nat.mul_add, Nat.add_mul]
    omega

private theorem sum_two_mul_le6 {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    2 * c * (L.map f).sum ≤ L.length * (c * c) + (L.map (fun x => f x * f x)).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hpair := two_mul_le_sq_add_sq6 c (f a)
    have hmul : 2 * c * (f a + (as.map f).sum) = 2 * (c * f a) + 2 * c * (as.map f).sum := by
      rw [Nat.mul_add, Nat.mul_assoc]
    have hlen : (as.length + 1) * (c * c) = c * c + as.length * (c * c) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega

private theorem list_cauchy_schwarz6 {α : Type} (L : List α) (f : α → Nat) :
    (L.map f).sum * (L.map f).sum ≤ L.length * (L.map (fun x => f x * f x)).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hcross := sum_two_mul_le6 as (f a) f
    have hsq : (f a + (as.map f).sum) * (f a + (as.map f).sum) =
        f a * f a + 2 * f a * (as.map f).sum + (as.map f).sum * (as.map f).sum := by
      have hcomm : (as.map f).sum * f a = f a * (as.map f).sum := Nat.mul_comm _ _
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      omega
    have hrhs : (as.length + 1) * (f a * f a + (as.map (fun x => f x * f x)).sum) =
        f a * f a + as.length * (f a * f a) + (as.map (fun x => f x * f x)).sum +
        as.length * (as.map (fun x => f x * f x)).sum := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega
    omega

/-! ### 2. Breakthrough 6A1 & 6A2: `H_m`-Bridge Forcing & Complete `A_u` Isolation -/

/-- **Breakthrough 6A1 (`even_Hm_bridge_forcing`)**:
    In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    whenever `v₁ ∈ V₁` and `u₀ ∈ U₀` satisfy `P'.rank u₀ v₁ ≤ m - 1` AND `P'.rank v₁ u₀ = m`,
    letting `w₁ := m1Partner v₁`:
    1. `P'.rank v₁ w₁ = 1`,
    2. `∀ y : Fin (2 * m), y.val < 2 * t → y ≠ v₁ → y ≠ w₁ → ¬ (P'.rank w₁ y ≤ m - 1 ∧ P'.rank y w₁ ≤ m - 1)`,
    3. `deg_{H_{m-1}[V₁]}(w₁) = 1`. -/
theorem even_Hm_bridge_forcing {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (v1 u0 : Fin (2 * m)) (hv1 : v1.val < 2 * t) (hu0_1 : 2 * t ≤ u0.val) (hu0_2 : u0.val < 2 * m - 1)
    (hu0_v1 : P'.rank u0 v1 ≤ m - 1) (hv1_u0 : P'.rank v1 u0 = m) :
    let w1 := m1Partner v1
    let htV : 2 * t ≤ 2 * m := by omega
    let V1 := v1List5 t htV
    P'.rank v1 w1 = 1 ∧
    (∀ y : Fin (2 * m), y.val < 2 * t → y ≠ v1 → y ≠ w1 →
      ¬ (P'.rank w1 y ≤ m - 1 ∧ P'.rank y w1 ≤ m - 1)) ∧
    (V1.filter (fun y => decide (y ≠ w1 ∧ P'.rank w1 y ≤ m - 1 ∧ P'.rank y w1 ≤ m - 1))).length = 1 := by
  intro w1 htV V1
  obtain ⟨f, hf_prop, hf_inj, hf_surj⟩ :=
    caseIb_rank1_bijection5 hm ht P' hno hM1 hUH hpiv hCaseIb
  have hw1_lt : w1.val < 2 * t := m1Partner_lt hv1
  have hv1_w1 : v1 ≠ w1 := (m1Partner_ne_self6 v1).symm
  have hv1_bd : P'.rank v1 u0 ≤ 2 * m - 2 := by omega
  have hno_z : m ≤ P'.rank v1 ⟨2 * m - 1, by omega⟩ :=
    even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb v1 hv1
  have hr1 : P'.rank v1 w1 = 1 := by
    have hle1 : P'.rank v1 w1 ≤ 1 := by
      apply Classical.byContradiction
      intro hgt1
      apply hno
      refine admitsKStable_of_zeroAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb f hf_prop
        hf_inj hf_surj u0 hu0_1 hu0_2 (v1, w1) []
        (fun p hp => by rw [List.mem_singleton.mp hp]; exact ⟨hv1, rfl⟩)
        (by simp [pairsVerts, hv1_w1])
        (fun ab hab => by simp [internalBridges] at hab)
        hv1_bd ?_ ?_ ?_
      · rintro ⟨h1, _⟩
        change P'.rank u0 w1 + (m - 1) ≤ P'.rank u0 v1 at h1
        have hne : w1 ≠ u0 := fun h => by rw [h] at hw1_lt; omega
        have hpos := (P'.valid.2.1 u0 w1 hne).1
        omega
      · rintro ⟨h1, _⟩
        change P'.rank v1 ⟨2 * m - 1, by omega⟩ + (m - 1) ≤ P'.rank v1 u0 at h1
        omega
      · rintro ⟨h1, _⟩
        change P'.rank v1 w1 + (m - 1) ≤ P'.rank v1 u0 at h1
        omega
    have hpos := (P'.valid.2.1 v1 w1 hv1_w1.symm).1
    omega
  have hno_other : ∀ y : Fin (2 * m), y.val < 2 * t → y ≠ v1 → y ≠ w1 →
      ¬ (P'.rank w1 y ≤ m - 1 ∧ P'.rank y w1 ≤ m - 1) := by
    intro y hy hy_nv1 hy_nw1 ⟨hw1_y, hy_w1⟩
    let w2 := m1Partner y
    have hw2_lt : w2.val < 2 * t := m1Partner_lt hy
    have hy_w2 : y ≠ w2 := (m1Partner_ne_self6 y).symm
    have hw2_nv1 : w2 ≠ v1 := fun h => hy_nw1 (by
      have := congrArg m1Partner h; dsimp only [w1, w2] at this
      rwa [m1Partner_involution y] at this)
    have hw2_nw1 : w2 ≠ w1 := fun h => hy_nv1 (by
      have := congrArg m1Partner h; dsimp only [w1, w2] at this
      rwa [m1Partner_involution y, m1Partner_involution v1] at this)
    have hr_w2 : P'.rank v1 w2 ≠ 1 := fun h => hw2_nw1 (P'.valid.2.2 v1 w2 w1 (h.trans hr1.symm))
    have hpos_w2 := (P'.valid.2.1 v1 w2 hw2_nv1).1
    apply hno
    refine admitsKStable_of_zeroAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb f hf_prop
      hf_inj hf_surj u0 hu0_1 hu0_2 (v1, w1) [(y, w2)]
      (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hv1, rfl⟩
        · rw [List.mem_singleton.mp hp']; exact ⟨hy, rfl⟩)
      (by
        simp only [pairsVerts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, not_false_eq_true, and_true, List.nodup_nil]
        exact ⟨⟨hv1_w1, hy_nv1.symm, hw2_nv1.symm⟩, ⟨hy_nw1.symm, hw2_nw1.symm⟩, hy_w2⟩)
      (fun ab hab => by
        simp only [internalBridges, List.mem_singleton] at hab
        subst hab; exact ⟨hw1_y, hy_w1⟩)
      hv1_bd ?_ ?_ ?_
    · rintro ⟨h1, _⟩
      change P'.rank u0 w2 + (m - 1) ≤ P'.rank u0 v1 at h1
      have hne : w2 ≠ u0 := fun h => by rw [h] at hw2_lt; omega
      have hpos := (P'.valid.2.1 u0 w2 hne).1
      omega
    · rintro ⟨h1, _⟩
      change P'.rank v1 ⟨2 * m - 1, by omega⟩ + (m - 1) ≤ P'.rank v1 u0 at h1
      omega
    · rintro ⟨h1, _⟩
      change P'.rank v1 w2 + (m - 1) ≤ P'.rank v1 u0 at h1
      omega
  have hdeg1 : (V1.filter (fun y => decide (y ≠ w1 ∧ P'.rank w1 y ≤ m - 1 ∧ P'.rank y w1 ≤ m - 1))).length = 1 := by
    have hm1_v1 := m1Partner_pair_ranks6 htV P' hM1 hv1
    have heq : (V1.filter (fun y => decide (y ≠ w1 ∧ P'.rank w1 y ≤ m - 1 ∧ P'.rank y w1 ≤ m - 1))).length =
        ([v1] : List (Fin (2 * m))).length := by
      apply nodup_length_eq_of_mem_iff6 ((nodup_v1List6 htV).filter _) (by simp)
      intro y
      simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
      constructor
      · rintro ⟨hy_V1, hy_nw1, hwy, hyw⟩
        have hy_lt := (mem_v1List6 htV y).mp hy_V1
        apply Classical.byContradiction
        intro hy_nv1
        exact hno_other y hy_lt hy_nv1 hy_nw1 ⟨hwy, hyw⟩
      · rintro hy_eq
        rw [hy_eq]
        exact ⟨(mem_v1List6 htV v1).mpr hv1, hv1_w1, hm1_v1.2, hm1_v1.1⟩
    simpa using heq
  exact ⟨hr1, hno_other, hdeg1⟩

/-- **Contrapositive 6A4 (`even_Hm_bridge_forcing_deg_ge2`)**:
    In any Ultra-Rigid Case Ib counterexample, if `deg_{H_{m-1}[V₁]}(m1Partner v₁) ≥ 2`,
    then for every `u₀ ∈ U₀` with `P'.rank u₀ v₁ ≤ m - 1`, we have `m + 1 ≤ P'.rank v₁ u₀`. -/
theorem even_Hm_bridge_forcing_deg_ge2 {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (v1 u0 : Fin (2 * m)) (hv1 : v1.val < 2 * t) (hu0_1 : 2 * t ≤ u0.val) (hu0_2 : u0.val < 2 * m - 1)
    (hdeg : 2 ≤ ((v1List5 t (by omega : 2 * t ≤ 2 * m)).filter (fun y =>
      decide (y ≠ m1Partner v1 ∧ P'.rank (m1Partner v1) y ≤ m - 1 ∧ P'.rank y (m1Partner v1) ≤ m - 1))).length)
    (hu0_v1 : P'.rank u0 v1 ≤ m - 1) :
    m + 1 ≤ P'.rank v1 u0 := by
  have hge_m : m ≤ P'.rank v1 u0 := by
    apply Classical.byContradiction
    intro hlt
    exact hpiv u0 v1 hu0_1 hv1 ⟨hu0_v1, by omega⟩
  have hne_m : P'.rank v1 u0 ≠ m := by
    intro heq
    have h6a := even_Hm_bridge_forcing hm ht P' hno hM1 hUH hpiv hCaseIb v1 u0 hv1 hu0_1 hu0_2 hu0_v1 heq
    have hdeg1 := h6a.2.2
    omega
  omega

/-- **Breakthrough 6A2 (`even_Au_isolated_in_H`)**:
    In any Ultra-Rigid Case Ib counterexample, for every `a ∈ V₁` and `u ∈ U₀`,
    if `P'.rank a u ≤ m - 1` (`a ∈ A_u`), then:
    1. `P'.rank (m1Partner a) a = 1`,
    2. `a` has NO `H_{m-1}`-neighbors in `V₁` other than `m1Partner a` (`deg_{H_{m-1}[V₁]}(a) = 1`),
       hence `e_H[A, V₁ \ M₁] = 0` and `e_H[A_u, B_u] = 0`. -/
theorem even_Au_isolated_in_H {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    let htV : 2 * t ≤ 2 * m := by omega
    let V1 := v1List5 t htV
    P'.rank b a = 1 ∧
    (∀ y : Fin (2 * m), y.val < 2 * t → y ≠ b → y ≠ a →
      ¬ (P'.rank a y ≤ m - 1 ∧ P'.rank y a ≤ m - 1)) ∧
    (V1.filter (fun y => decide (y ≠ a ∧ P'.rank a y ≤ m - 1 ∧ P'.rank y a ≤ m - 1))).length = 1 := by
  intro b htV V1
  have hg := even_gout_forcing hm ht P' hno hM1 hUH hpiv hCaseIb a u ha hu1 hu2 hau
  have hb_lt : b.val < 2 * t := m1Partner_lt ha
  have hm1_b : m1Partner b = a := m1Partner_involution a
  have h6a := even_Hm_bridge_forcing hm ht P' hno hM1 hUH hpiv hCaseIb b u hb_lt hu1 hu2 hg.1 hg.2.1
  dsimp only at h6a
  rw [hm1_b] at h6a
  exact h6a

/-! ### 3. Breakthrough 6A3: Tightened `B_u` `C(k_u, 2)` Bound & Global/`t = m - 2` `e_H` Lower Bounds -/

/-- **Breakthrough 6A3 Per-`u` Tightened Bound (`even_Bu_choose2_bound_tight`)**:
    For every `u ∈ U₀`, `e_H[A_u, B_u] = 0` by `even_Au_isolated_in_H`, tightening
    `even_Bu_choose2_bound` to **`k_u * (k_u - 1) ≤ 2 * (k_u + e_0[B_u])`**. -/
theorem even_Bu_choose2_bound_tight {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    let V1 := v1List5 t htV
    let Bu := V1.filter (fun b => decide (P'.rank (m1Partner b) u ≤ m - 1))
    let e0_B := (Bu.map (fun b1 => (Bu.filter (fun b2 =>
      decide (b1.val < b2.val ∧ m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1))).length)).sum
    Bu.length * (Bu.length - 1) ≤ 2 * (Bu.length + e0_B) := by
  intro htV V1 Bu e0_B
  have hB := even_Bu_choose2_bound hm ht P' hno hM1 hUH hpiv hCaseIb u hu1 hu2
  dsimp only at hB
  let Au := V1.filter (fun a => decide (P'.rank a u ≤ m - 1))
  let eH_AB := (Au.map (fun a2 => (Bu.filter (fun b1 =>
    decide (b1 ≠ m1Partner a2 ∧ P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1))).length)).sum
  have heH_zero : eH_AB = 0 := by
    have hall : ∀ a2 ∈ Au, (Bu.filter (fun b1 =>
        decide (b1 ≠ m1Partner a2 ∧ P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1))).length = 0 := by
      intro a2 ha2
      have ha2_f := List.mem_filter.mp ha2
      have ha2_lt := (mem_v1List6 htV a2).mp ha2_f.1
      have ha2_u := decide_eq_true_eq.mp ha2_f.2
      have hiso := (even_Au_isolated_in_H hm ht P' hno hM1 hUH hpiv hCaseIb a2 u ha2_lt hu1 hu2 ha2_u).2.1
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro b1 hb1 hdec
      have hb1_lt := (mem_v1List6 htV b1).mp (List.mem_filter.mp hb1).1
      have hd := decide_eq_true_eq.mp hdec
      by_cases hba : b1 = a2
      · subst hba
        have ha2_not_B := even_Au_Bu_disjoint hm ht P' hno hM1 hUH hpiv hCaseIb u b1 hu1 hu2 ha2_lt ha2_u
        have hb1_B := decide_eq_true_eq.mp (List.mem_filter.mp hb1).2
        omega
      · exact hiso b1 hb1_lt hd.1 hba hd.2
    change (Au.map (fun a2 => (Bu.filter (fun b1 =>
      decide (b1 ≠ m1Partner a2 ∧ P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1))).length)).sum = 0
    rw [List.map_congr_left hall, sum_map_const6, Nat.mul_zero]
  change Bu.length * (Bu.length - 1) ≤ 2 * (Bu.length + eH_AB + e0_B) at hB
  rw [heH_zero, Nat.add_zero] at hB
  exact hB

/-- **Breakthrough 6A3 Sum Bound (`even_Bu_sum_bound_tight`)**:
    Summing `even_Bu_choose2_bound_tight` across `U₀` (with disjointness of `B_u` from `|U_a| ≤ 1`):
    **`∑_{u ∈ U₀} k_u * (k_u - 1) ≤ 2 * (∑_{u ∈ U₀} k_u + e_0)`**. -/
theorem even_Bu_sum_bound_tight {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    let V1 := v1List5 t htV
    let U0 := u0List5 (m := m) t
    let ku (u : Fin (2 * m)) := (V1.filter (fun b => decide (P'.rank (m1Partner b) u ≤ m - 1))).length
    let e0 := (V1.map (fun a => (V1.filter (fun b =>
      decide (a.val < b.val) &&
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ m ≤ P'.rank a b ∧ m ≤ P'.rank b a))).length)).sum
    (U0.map (fun u => ku u * (ku u - 1))).sum ≤ 2 * ((U0.map ku).sum + e0) := by
  intro htV V1 U0 ku e0
  let Bu (u : Fin (2 * m)) := V1.filter (fun b => decide (P'.rank (m1Partner b) u ≤ m - 1))
  let e0_B (u : Fin (2 * m)) := ((Bu u).map (fun b1 => ((Bu u).filter (fun b2 =>
    decide (b1.val < b2.val ∧ m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1))).length)).sum
  have hper_u : ∀ u ∈ U0, ku u * (ku u - 1) ≤ 2 * (ku u + e0_B u) := by
    intro u hu
    have hu_i := (mem_u0List6 u).mp hu
    exact even_Bu_choose2_bound_tight hm ht P' hno hM1 hUH hpiv hCaseIb u hu_i.1 hu_i.2
  have hsum_per := sum_map_le_of_le6 U0 (fun u => ku u * (ku u - 1))
    (fun u => 2 * (ku u + e0_B u)) hper_u
  have hUa_le1 : ∀ a ∈ V1, (U0.filter (fun u => decide (P'.rank a u ≤ m - 1))).length ≤ 1 := by
    intro a ha
    have ha_lt := (mem_v1List6 htV a).mp ha
    have h1 := even_Ua_card_le_one hm ht P' hno hM1 hUH hpiv hCaseIb a ha_lt
    have hle : (U0.filter (fun u => decide (P'.rank a u ≤ m - 1))).length ≤
        ((List.finRange (2 * m)).filter (fun u => decide (2 * t ≤ u.val ∧ P'.rank a u ≤ m - 1))).length := by
      apply list_nodup_length_le (nodup_u0List6.filter _)
      intro u hu
      have hu' := List.mem_filter.mp hu
      have hu_i := (mem_u0List6 u).mp hu'.1
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨List.mem_finRange u, hu_i.1, decide_eq_true_eq.mp hu'.2⟩
    omega
  have he0_B_le : (U0.map e0_B).sum ≤ e0 := by
    have hrew : ∀ u, e0_B u = (V1.map (fun b1 => (V1.filter (fun b2 =>
        decide (P'.rank (m1Partner b1) u ≤ m - 1 ∧ P'.rank (m1Partner b2) u ≤ m - 1 ∧
          b1.val < b2.val ∧ m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1))).length)).sum := by
      intro u
      dsimp only [e0_B, Bu]
      rw [sum_filter_map_eq6]
      congr 1; apply List.map_congr_left; intro b1 _
      by_cases hpa : decide (P'.rank (m1Partner b1) u ≤ m - 1) = true
      · simp only [hpa, ↓reduceIte]
        apply nodup_length_eq_of_mem_iff6 (((nodup_v1List6 htV).filter _).filter _) ((nodup_v1List6 htV).filter _)
        intro b2
        simp only [List.mem_filter, decide_eq_true_eq] at hpa ⊢
        exact ⟨fun ⟨⟨hb1, hm1⟩, h3, h4, h5⟩ => ⟨hb1, hpa, hm1, h3, h4, h5⟩,
          fun ⟨hb1, _, hm1, h3, h4, h5⟩ => ⟨⟨hb1, hm1⟩, h3, h4, h5⟩⟩
      · have hf : decide (P'.rank (m1Partner b1) u ≤ m - 1) = false :=
          by cases h : decide (P'.rank (m1Partner b1) u ≤ m - 1) <;> simp_all
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        symm; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro b2 _ hdec
        simp only [decide_eq_true_eq] at hdec
        simp [hdec.1] at hf
    have h_eq : (U0.map e0_B).sum = (U0.map (fun u => (V1.map (fun b1 => (V1.filter (fun b2 =>
        decide (P'.rank (m1Partner b1) u ≤ m - 1 ∧ P'.rank (m1Partner b2) u ≤ m - 1 ∧
          b1.val < b2.val ∧ m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1))).length)).sum)).sum := by
      congr 1; exact List.map_congr_left (fun u _ => hrew u)
    rw [h_eq]
    let f0 (b1 b2 : Fin (2 * m)) : Nat :=
      if decide (b1.val < b2.val ∧ b2 ≠ b1 ∧ b2 ≠ m1Partner b1 ∧ m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1)
      then 1 else 0
    have hswap := triple_sum_swap_le6 U0 V1
      (fun u b1 b2 => decide (P'.rank (m1Partner b1) u ≤ m - 1 ∧ P'.rank (m1Partner b2) u ≤ m - 1 ∧
        b1.val < b2.val ∧ m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1))
      f0 (fun b1 hb1 b2 _ => by
        have hb1_lt := (mem_v1List6 htV b1).mp hb1
        have hm1_V1 : m1Partner b1 ∈ V1 := (mem_v1List6 htV _).mpr (m1Partner_lt hb1_lt)
        by_cases hcond : b1.val < b2.val ∧ b2 ≠ b1 ∧ b2 ≠ m1Partner b1 ∧ m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1
        · have hf1 : f0 b1 b2 = 1 := by simp [f0, hcond]
          rw [hf1]
          have hle1 : (U0.map (fun u => if decide (P'.rank (m1Partner b1) u ≤ m - 1 ∧
              P'.rank (m1Partner b2) u ≤ m - 1 ∧ b1.val < b2.val ∧ m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1)
              then 1 else 0)).sum ≤
              (U0.filter (fun u => decide (P'.rank (m1Partner b1) u ≤ m - 1))).length := by
            rw [sum_ind6]
            apply list_nodup_length_le (nodup_u0List6.filter _)
            intro u hu
            rw [List.mem_filter, decide_eq_true_eq] at hu ⊢
            exact ⟨hu.1, hu.2.1⟩
          exact Nat.le_trans hle1 (hUa_le1 (m1Partner b1) hm1_V1)
        · have hf0 : f0 b1 b2 = 0 := by simp [f0, hcond]
          rw [hf0]
          have hzero : (U0.map (fun u => if decide (P'.rank (m1Partner b1) u ≤ m - 1 ∧
              P'.rank (m1Partner b2) u ≤ m - 1 ∧ b1.val < b2.val ∧ m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1)
              then 1 else 0)).sum = 0 := by
            have hall : ∀ u ∈ U0, (if decide (P'.rank (m1Partner b1) u ≤ m - 1 ∧
                P'.rank (m1Partner b2) u ≤ m - 1 ∧ b1.val < b2.val ∧ m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1)
                then 1 else 0) = 0 := by
              intro u _
              split
              · next ht' =>
                exfalso
                have ht'' := decide_eq_true_eq.mp ht'
                have hne : b2 ≠ b1 := fun heq => by rw [heq] at ht''; omega
                have hne_m : b2 ≠ m1Partner b1 := fun heq => by
                  have hm1p := m1Partner_pair_ranks6 htV P' hM1 hb1_lt
                  rw [heq] at ht''
                  omega
                exact hcond ⟨ht''.2.2.1, hne, hne_m, ht''.2.2.2⟩
              · rfl
            rw [List.map_congr_left hall, sum_map_const6, Nat.mul_zero]
          omega)
    have he0_eq : (V1.map (fun b1 => (V1.map (fun b2 => f0 b1 b2)).sum)).sum = e0 := by
      congr 1; apply List.map_congr_left; intro b1 _
      have hev := sum_ind6 V1 (fun b2 => decide (b1.val < b2.val ∧ b2 ≠ b1 ∧ b2 ≠ m1Partner b1 ∧
        m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1))
      dsimp only [f0]
      rw [hev]
      apply nodup_length_eq_of_mem_iff6 ((nodup_v1List6 htV).filter _) ((nodup_v1List6 htV).filter _)
      intro b2
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    exact Nat.le_trans hswap (Nat.le_of_eq he0_eq)
  have h2sum : (U0.map (fun u => 2 * (ku u + e0_B u))).sum =
      2 * ((U0.map ku).sum + (U0.map e0_B).sum) := by
    have hm2 : ∀ (l : List (Fin (2 * m))) (g : Fin (2 * m) → Nat),
        (l.map (fun u => 2 * g u)).sum = 2 * (l.map g).sum := by
      intro l g
      induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
    rw [hm2 U0 (fun u => ku u + e0_B u), sum_map_add6]
  dsimp only [e0_B, ku] at hsum_per he0_B_le h2sum ⊢
  omega

/-- **Global Tightened `K²` Bound (`even_K_sq_global_tight`)**:
    In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`), letting `K := ∑_{u ∈ U₀} k_u`
    and `e_H` be the number of `H_{m-1}`-edges in `V₁ \ M₁`:
    **`K * K + 4 * (2 * m - 2 * t - 1) * t * (m - t - 1) ≤ (2 * m - 2 * t - 1) * (5 * K + 2 * e_H)`**. -/
theorem even_K_sq_global_tight {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    let V1 := v1List5 t htV
    let U0 := u0List5 (m := m) t
    let ku (u : Fin (2 * m)) := (V1.filter (fun b => decide (P'.rank (m1Partner b) u ≤ m - 1))).length
    let K := (U0.map ku).sum
    let eH := (V1.map (fun a => (V1.filter (fun b =>
      decide (a.val < b.val) &&
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length)).sum
    K * K + 4 * (2 * m - 2 * t - 1) * t * (m - t - 1) ≤
      (2 * m - 2 * t - 1) * (5 * K + 2 * eH) := by
  intro htV V1 U0 ku K eH
  have hsum := even_Bu_sum_bound_tight hm ht P' hno hM1 hUH hpiv hCaseIb
  dsimp only at hsum
  let e0 := (V1.map (fun a => (V1.filter (fun b =>
    decide (a.val < b.val) &&
    decide (b ≠ a ∧ b ≠ m1Partner a ∧ m ≤ P'.rank a b ∧ m ≤ P'.rank b a))).length)).sum
  have hid := even_master_edge_identity hm ht P' hM1
  dsimp only at hid
  let Ua (a : Fin (2 * m)) :=
    (List.finRange (2 * m)).filter (fun u => decide (2 * t ≤ u.val ∧ P'.rank a u ≤ m - 1))
  have hK_eq_Ua : K = (V1.map (fun a => (Ua a).length)).sum := by
    have hUa_U0 : ∀ a ∈ V1, (Ua a).length = (U0.filter (fun u => decide (P'.rank a u ≤ m - 1))).length := by
      intro a ha
      have ha_lt := (mem_v1List6 htV a).mp ha
      have hnz := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb a ha_lt
      apply nodup_length_eq_of_mem_iff6 ((List.nodup_finRange _).filter _) (nodup_u0List6.filter _)
      intro u
      simp only [List.mem_filter, List.mem_finRange, true_and, mem_u0List6, decide_eq_true_eq]
      constructor
      · rintro ⟨hu1, hu2⟩
        have hne_z : u.val ≠ 2 * m - 1 := fun h => by
          have hue : u = ⟨2 * m - 1, by omega⟩ := Fin.ext h
          rw [hue] at hu2; omega
        exact ⟨⟨hu1, by omega⟩, hu2⟩
      · rintro ⟨⟨hu1, _⟩, hu2⟩
        exact ⟨hu1, hu2⟩
    have hbij : K = (U0.map (fun u => (V1.filter (fun a => decide (P'.rank a u ≤ m - 1))).length)).sum := by
      dsimp only [K, ku]
      congr 1; apply List.map_congr_left; intro u _
      have h1 : (V1.filter (fun b => decide (P'.rank (m1Partner b) u ≤ m - 1))).length =
          ((V1.filter (fun a => decide (P'.rank a u ≤ m - 1))).map m1Partner).length := by
        apply nodup_length_eq_of_mem_iff6 ((nodup_v1List6 htV).filter _)
        · exact nodup_map_on6 ((nodup_v1List6 htV).filter _) (fun a _ b _ hab => by
            have := congrArg m1Partner hab; rwa [m1Partner_involution a, m1Partner_involution b] at this)
        · intro x
          rw [List.mem_filter, List.mem_map, decide_eq_true_eq]
          constructor
          · rintro ⟨hx, hr⟩
            have hx_lt := (mem_v1List6 htV x).mp hx
            refine ⟨m1Partner x, ?_, m1Partner_involution x⟩
            rw [List.mem_filter, decide_eq_true_eq]
            exact ⟨(mem_v1List6 htV _).mpr (m1Partner_lt hx_lt), hr⟩
          · rintro ⟨a, ha, rfl⟩
            rw [List.mem_filter, decide_eq_true_eq] at ha
            have ha_lt := (mem_v1List6 htV a).mp ha.1
            exact ⟨(mem_v1List6 htV _).mpr (m1Partner_lt ha_lt), by rw [m1Partner_involution a]; exact ha.2⟩
      rw [h1, List.length_map]
    rw [hbij, sum_map_countP_swap6 U0 V1 (fun u a => decide (P'.rank a u ≤ m - 1))]
    rw [List.map_congr_left hUa_U0]
  have hid_K : eH + K = e0 + 2 * t * (m - t - 1) := by
    have heq : eH + (V1.map (fun a => (Ua a).length)).sum = e0 + 2 * t * (m - t - 1) := hid
    omega
  have hcs := list_cauchy_schwarz6 U0 ku
  have hU0_len : U0.length = 2 * m - 2 * t - 1 := length_u0List6 (by omega) (by omega)
  have hsq_eq : (U0.map (fun u => ku u * ku u)).sum =
      (U0.map (fun u => ku u * (ku u - 1))).sum + K := by
    have h1 : (U0.map (fun u => ku u * ku u)).sum =
        (U0.map (fun u => ku u * (ku u - 1) + ku u)).sum := by
      congr 1; apply List.map_congr_left; intro u _
      cases h : ku u with | zero => simp | succ n => simp [Nat.mul_succ]
    rw [h1, sum_map_add6]
  let P := (U0.map (fun u => ku u * ku u)).sum
  let A := t * (m - t - 1)
  have hsum_bd : P + 4 * A ≤ 5 * K + 2 * eH := by
    change (U0.map (fun u => ku u * (ku u - 1))).sum ≤ 2 * (K + e0) at hsum
    have h2t : 2 * t * (m - t - 1) = 2 * A := Nat.mul_assoc 2 t (m - t - 1)
    change P = (U0.map (fun u => ku u * (ku u - 1))).sum + K at hsq_eq
    omega
  have hmul := Nat.mul_le_mul_left (2 * m - 2 * t - 1) hsum_bd
  rw [hU0_len] at hcs
  change K * K ≤ (2 * m - 2 * t - 1) * P at hcs
  have hassoc1 : (2 * m - 2 * t - 1) * (P + 4 * A) =
      (2 * m - 2 * t - 1) * P + 4 * (2 * m - 2 * t - 1) * t * (m - t - 1) := by
    rw [Nat.mul_add]
    congr 1
    calc
      (2 * m - 2 * t - 1) * (4 * (t * (m - t - 1)))
          = 4 * ((2 * m - 2 * t - 1) * (t * (m - t - 1))) :=
        Nat.mul_left_comm (2 * m - 2 * t - 1) 4 _
      _ = 4 * (2 * m - 2 * t - 1) * (t * (m - t - 1)) :=
        (Nat.mul_assoc 4 (2 * m - 2 * t - 1) _).symm
      _ = 4 * (2 * m - 2 * t - 1) * t * (m - t - 1) := (Nat.mul_assoc _ t _).symm
  rw [hassoc1] at hmul
  omega

private theorem nat_cs_elim6 (K u0 eH A : Nat) (hu0 : 1 ≤ u0)
    (hK : K * K + 4 * u0 * A ≤ u0 * (5 * K + 2 * eH)) :
    16 * A ≤ 8 * eH + 25 * u0 := by
  have h2 := two_mul_le_sq_add_sq6 (2 * K) (5 * u0)
  have hL : 2 * (2 * K * (5 * u0)) = 20 * (u0 * K) := by
    calc
      2 * (2 * K * (5 * u0)) = 2 * (2 * (K * (5 * u0))) := by rw [Nat.mul_assoc 2 K _]
      _ = 2 * (2 * (5 * (u0 * K))) := by rw [Nat.mul_comm K (5 * u0), Nat.mul_assoc 5 u0 K]
      _ = 20 * (u0 * K) := by
        rw [← Nat.mul_assoc 2 5 (u0 * K), ← Nat.mul_assoc 2 (2 * 5) (u0 * K)]
  have hR : (2 * K) * (2 * K) + (5 * u0) * (5 * u0) = 4 * (K * K) + 25 * (u0 * u0) := by
    have h1 : (2 * K) * (2 * K) = 4 * (K * K) := by
      calc
        2 * K * (2 * K) = 2 * (K * (2 * K)) := Nat.mul_assoc 2 K (2 * K)
        _ = 2 * (2 * (K * K)) := by rw [Nat.mul_left_comm K 2 K]
        _ = 4 * (K * K) := (Nat.mul_assoc 2 2 (K * K)).symm
    have h2' : (5 * u0) * (5 * u0) = 25 * (u0 * u0) := by
      calc
        5 * u0 * (5 * u0) = 5 * (u0 * (5 * u0)) := Nat.mul_assoc 5 u0 (5 * u0)
        _ = 5 * (5 * (u0 * u0)) := by rw [Nat.mul_left_comm u0 5 u0]
        _ = 25 * (u0 * u0) := (Nat.mul_assoc 5 5 (u0 * u0)).symm
    rw [h1, h2']
  rw [hL, hR] at h2
  have h4 := Nat.mul_le_mul_left 4 hK
  have h4L : 4 * (K * K + 4 * u0 * A) = 4 * (K * K) + 16 * (u0 * A) := by
    rw [Nat.mul_add]
    congr 1
    calc
      4 * (4 * u0 * A) = 4 * (4 * (u0 * A)) := by rw [Nat.mul_assoc 4 u0 A]
      _ = 16 * (u0 * A) := (Nat.mul_assoc 4 4 (u0 * A)).symm
  have h4R : 4 * (u0 * (5 * K + 2 * eH)) = 20 * (u0 * K) + 8 * (u0 * eH) := by
    rw [Nat.mul_add, Nat.mul_add]
    have ha : 4 * (u0 * (5 * K)) = 20 * (u0 * K) := by
      rw [Nat.mul_left_comm u0 5 K, ← Nat.mul_assoc 4 5 (u0 * K)]
    have hb : 4 * (u0 * (2 * eH)) = 8 * (u0 * eH) := by
      rw [Nat.mul_left_comm u0 2 eH, ← Nat.mul_assoc 4 2 (u0 * eH)]
    rw [ha, hb]
  rw [h4L, h4R] at h4
  have hprod : u0 * (16 * A) ≤ u0 * (8 * eH + 25 * u0) := by
    have hL' : u0 * (16 * A) = 16 * (u0 * A) := Nat.mul_left_comm u0 16 A
    have hR' : u0 * (8 * eH + 25 * u0) = 8 * (u0 * eH) + 25 * (u0 * u0) := by
      rw [Nat.mul_add, Nat.mul_left_comm u0 8 eH, Nat.mul_left_comm u0 25 u0]
    omega
  exact Nat.le_of_mul_le_mul_left hprod hu0

/-- **Global Tightened Linear `e_H` Lower Bound (`even_eH_global_linear_tight`)**:
    For all `3 ≤ m` and `t ≤ m - 2` in any Ultra-Rigid Case Ib counterexample:
    **`8 * t * (2 * m - 2 * t - 2) ≤ 8 * e_H + 25 * (2 * m - 2 * t - 1)`**. -/
theorem even_eH_global_linear_tight {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    let V1 := v1List5 t htV
    let eH := (V1.map (fun a => (V1.filter (fun b =>
      decide (a.val < b.val) &&
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length)).sum
    8 * t * (2 * m - 2 * t - 2) ≤ 8 * eH + 25 * (2 * m - 2 * t - 1) := by
  intro htV V1 eH
  have hK := even_K_sq_global_tight hm ht P' hno hM1 hUH hpiv hCaseIb
  dsimp only at hK
  let u0 := 2 * m - 2 * t - 1
  let K := ((u0List5 (m := m) t).map (fun u =>
    (V1.filter (fun b => decide (P'.rank (m1Partner b) u ≤ m - 1))).length)).sum
  let A := t * (m - t - 1)
  have hK' : K * K + 4 * u0 * A ≤ u0 * (5 * K + 2 * eH) := by
    change K * K + 4 * u0 * t * (m - t - 1) ≤ u0 * (5 * K + 2 * eH) at hK
    rwa [Nat.mul_assoc (4 * u0) t (m - t - 1)] at hK
  have helim := nat_cs_elim6 K u0 eH A (by dsimp only [u0]; omega) hK'
  have h2m : 8 * t * (2 * m - 2 * t - 2) = 16 * A := by
    have hsub : 2 * m - 2 * t - 2 = 2 * (m - t - 1) := by omega
    rw [hsub]
    calc
      8 * t * (2 * (m - t - 1)) = 8 * (t * (2 * (m - t - 1))) := Nat.mul_assoc 8 t _
      _ = 8 * (2 * (t * (m - t - 1))) := by rw [Nat.mul_left_comm t 2 (m - t - 1)]
      _ = 16 * A := (Nat.mul_assoc 8 2 A).symm
  omega

/-- **Tightened Theorem D1 (`even_t_m_sub_2_eH_linear_13`)**:
    At `t = m - 2` (`3 ≤ m`) in any Ultra-Rigid Case Ib counterexample (`¬ admitsKStable P' (m - 1)`):
    1. `K * K + 12 * (m - 2) ≤ 15 * K + 6 * e_H`,
    2. **`2 * m - 13 ≤ e_H`** unconditionally for ALL `3 ≤ m` (improving Round 4's
       `2m - 4 - √(24(m - 2))` to a constant-additive bound within `9` of `2m - 4`). -/
theorem even_t_m_sub_2_eH_linear_13 {m t : Nat} (hm : 3 ≤ m) (ht_eq : t = m - 2)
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
    let V1 := v1List5 t htV
    let U0 := u0List5 (m := m) t
    let ku (u : Fin (2 * m)) := (V1.filter (fun b => decide (P'.rank (m1Partner b) u ≤ m - 1))).length
    let K := (U0.map ku).sum
    let eH := (V1.map (fun a => (V1.filter (fun b =>
      decide (a.val < b.val) &&
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length)).sum
    K * K + 12 * (m - 2) ≤ 15 * K + 6 * eH ∧ 2 * m - 13 ≤ eH := by
  intro htV V1 U0 ku K eH
  have ht : t ≤ m - 2 := by omega
  have hK := even_K_sq_global_tight hm ht P' hno hM1 hUH hpiv hCaseIb
  have hlin := even_eH_global_linear_tight hm ht P' hno hM1 hUH hpiv hCaseIb
  dsimp only at hK hlin
  have hu0 : 2 * m - 2 * t - 1 = 3 := by omega
  have hmt1 : m - t - 1 = 1 := by omega
  have h2m2 : 2 * m - 2 * t - 2 = 2 := by omega
  change K * K + 4 * (2 * m - 2 * t - 1) * t * (m - t - 1) ≤
    (2 * m - 2 * t - 1) * (5 * K + 2 * eH) at hK
  rw [hu0, hmt1, ht_eq] at hK
  change 8 * t * (2 * m - 2 * t - 2) ≤ 8 * eH + 25 * (2 * m - 2 * t - 1) at hlin
  rw [hu0, h2m2, ht_eq] at hlin
  refine ⟨by omega, by omega⟩

end StableRoommates
