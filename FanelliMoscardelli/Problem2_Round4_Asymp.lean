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

/-!
# Problem 2 Round 4: Upgraded `r ≤ 2` `0-Asym` + `No-z_in` Asymptotic Closure & `t = m - 2` `e_H` Lower Bound

Formalizes in Lean 4 core (`Init` only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`):
1. **Lemma C1a (`even_r2_zeroAsym_of_deg_dN`)**:
   In Ultra-Rigid Case Ib (`3 ≤ m`, `t ≤ m - 2`), if some `v₁ ∈ V₁` satisfies
   `2 ≤ d_N(v₁)` and `m + 2 ≤ deg_{H_{m-1}[V₁]}(m1Partner v₁) + d_N(v₁)` (where `deg_H`
   includes `m1Partner x`), then `P'` admits an `(m - 1)`-stable matching via a `0-Asym`
   alternating path of length `r ≤ 2` (`admitsKStable_of_zeroAsym_altPath_multicycle`) and
   `even_no_zin` (Theorem A0).
2. **Theorem C1 (`even_ultra_ib_r2_zeroAsym_poly` + Corollaries)**:
   Combining `even_master_edge_lower_bound`, the exact `N`-degree sum
   `∑_{v ∈ V₁} d_N(v) = (2 * m - 2 * t - 1) * (m - 2)`, and the negation of Lemma C1a yields
   an explicit polynomial criterion closing:
   - `even_ultra_ib_odd_ge5_2t_eq_m_minus_1`: **ALL odd `m ≥ 5`** at `2 * t = m - 1` (down from `m ≥ 23`),
   - `even_ultra_ib_even_ge8_2t_eq_m`: **ALL even `m ≥ 8`** at `2 * t = m` (down from `m ≥ 42`),
   - `even_ultra_ib_linear_4_3`: **ALL `3 * t ≤ 2 * m`** (`2t ≤ (4/3)m`) for **`m ≥ 73`**,
   - `even_ultra_ib_linear_13_20`: **ALL `20 * t ≤ 13 * m`** (`2t ≤ 1.30m`) for **`m ≥ 32`**.
3. **Theorem D1 (`t = m - 2` `B_u`-Sum & `e_H` Lower Bound)**:
   - `even_Bu_sum_bound`: For all `3 ≤ m`, `t ≤ m - 2` in any UR-Ib counterexample,
     `∑_{u ∈ U₀} k_u * (k_u - 1) ≤ 2 * (∑_{u ∈ U₀} k_u + 2 * e_H + e_0)`.
   - `even_t_m_sub_2_K_sq_bound`: At `t = m - 2`, `K² + 12 * (m - 2) ≤ 15 * K + 18 * e_H`
     (where `K := ∑_{u ∈ U₀} k_u`).
   - `even_t_m_sub_2_eH_pos`: At `t = m - 2`, **`1 ≤ e_H` for ALL `m ≥ 7`** (eliminating `e_H = 0`),
     plus `even_t_m_sub_2_eH_ge2` (`m ≥ 8`), `even_t_m_sub_2_eH_ge3` (`m ≥ 9`), `even_t_m_sub_2_eH_ge4` (`m ≥ 10`).
   - `even_t_m_sub_2_eH_sqrt_bound`: At `t = m - 2`, `m ≥ 7`, `e_H ≤ 2 * m - 4 → (2 * m - 3 - e_H)^2 ≤ 24 * (m - 2)`.
-/

@[expose] public section

namespace StableRoommates

/-! ### 1. List, Pigeonhole & Sum Helpers -/

def v1ListA {m : Nat} (t : Nat) (ht : 2 * t ≤ 2 * m) : List (Fin (2 * m)) :=
  (List.finRange (2 * t)).map (fun i => ⟨i.val, by omega⟩)

def u0ListA {m : Nat} (t : Nat) : List (Fin (2 * m)) :=
  (List.finRange (2 * m)).filter (fun u => decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1))

private theorem nodup_map_onA {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have hnd' := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hnd'.2 (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    obtain ⟨b, hb, hfab⟩ := List.mem_map.mp hm
    exact hnd'.1 ((hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfab) ▸ hb)

private theorem nodup_v1ListA {m t : Nat} (ht : 2 * t ≤ 2 * m) : (v1ListA t ht).Nodup := by
  dsimp only [v1ListA]
  refine nodup_map_onA (List.nodup_finRange (2 * t)) ?_
  intro a _ b _ h
  exact Fin.ext (by have := congrArg Fin.val h; simpa using this)

private theorem nodup_u0ListA {m t : Nat} : (u0ListA (m := m) t).Nodup :=
  (List.nodup_finRange (2 * m)).filter _

private theorem length_v1ListA {m t : Nat} (ht : 2 * t ≤ 2 * m) : (v1ListA t ht).length = 2 * t := by
  simp [v1ListA]

private theorem mem_v1ListA {m t : Nat} (ht : 2 * t ≤ 2 * m) (x : Fin (2 * m)) :
    x ∈ v1ListA t ht ↔ x.val < 2 * t := by
  dsimp only [v1ListA]
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact i.isLt
  · intro hx
    exact List.mem_map.mpr ⟨⟨x.val, hx⟩, List.mem_finRange _, Fin.ext rfl⟩

private theorem mem_u0ListA {m t : Nat} (u : Fin (2 * m)) :
    u ∈ u0ListA (m := m) t ↔ 2 * t ≤ u.val ∧ u.val < 2 * m - 1 := by
  simp [u0ListA, List.mem_finRange]

private theorem nodup_length_eq_of_mem_iffA {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length :=
  Nat.le_antisymm
    (list_nodup_length_le h₁ (fun x hx => (hiff x).mp hx))
    (list_nodup_length_le h₂ (fun x hx => (hiff x).mpr hx))

private theorem length_u0ListA {m t : Nat} (_hm : 1 ≤ m) (_ht : 2 * t ≤ 2 * m - 1) :
    (u0ListA (m := m) t).length = 2 * m - 2 * t - 1 := by
  have heq : (u0ListA (m := m) t).length = ((List.finRange (2 * m - 2 * t - 1)).map
      (fun i => (⟨2 * t + i.val, by omega⟩ : Fin (2 * m)))).length := by
    apply nodup_length_eq_of_mem_iffA nodup_u0ListA
    · apply nodup_map_onA (List.nodup_finRange _)
      intro a _ b _ hab
      have hval := congrArg Fin.val hab
      simp at hval
      exact Fin.ext (by omega)
    · intro x
      rw [mem_u0ListA, List.mem_map]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨⟨x.val - 2 * t, by omega⟩, List.mem_finRange _, Fin.ext (by simp; omega)⟩
      · rintro ⟨i, _, rfl⟩
        simp; omega
  simpa using heq

private theorem m1Partner_ne_selfA {m : Nat} (x : Fin (2 * m)) : m1Partner x ≠ x := by
  dsimp only [m1Partner]
  split <;> intro h <;> have := congrArg Fin.val h <;> simp at this <;> omega

private theorem filter_length_partitionA {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a _ ih =>
    simp only [List.filter_cons]
    cases h : p a <;> simp <;> omega

private theorem sum_map_addA {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_constA {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega

private theorem sum_map_le_of_leA {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have has := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem sum_map_countP_swapA {α β : Type} (L1 : List α) (L2 : List β) (p : α → β → Bool) :
    (L1.map (fun a => (L2.filter (fun b => p a b)).length)).sum =
    (L2.map (fun b => (L1.filter (fun a => p a b)).length)).sum := by
  induction L1 with
  | nil => simp [sum_map_constA]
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

private theorem sum_map_eq_of_nodup_mem_iffA {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ (a b : List α), a.Nodup → b.Nodup → (∀ x, x ∈ a ↔ x ∈ b) →
      (a.map f).sum = (b.map f).sum
  | [], b, _, _, hab => by
    cases b with
    | nil => simp
    | cons y _ => exact absurd ((hab y).mpr List.mem_cons_self) (by simp)
  | x :: xs, b, ha_nd, hb_nd, hab => by
    have hnd_x := List.nodup_cons.mp ha_nd
    have hx_b : x ∈ b := (hab x).mp List.mem_cons_self
    obtain ⟨b1, b2, rfl⟩ := List.append_of_mem hx_b
    have hb_nd' : (b1 ++ b2).Nodup := by
      rw [List.nodup_append] at hb_nd ⊢
      have h2 := List.nodup_cons.mp hb_nd.2.1
      exact ⟨hb_nd.1, h2.2, fun u hu v hv => hb_nd.2.2 u hu v (List.mem_cons_of_mem _ hv)⟩
    have hiff_sub : ∀ y, y ∈ xs ↔ y ∈ b1 ++ b2 := by
      intro y
      rw [List.mem_append]
      constructor
      · intro hy
        have hne : y ≠ x := fun heq => hnd_x.1 (heq ▸ hy)
        have hm := (hab y).mp (List.mem_cons_of_mem _ hy)
        rcases List.mem_append.mp hm with h1 | h2
        · exact Or.inl h1
        · rcases List.mem_cons.mp h2 with heq | h2'
          · exact absurd heq hne
          · exact Or.inr h2'
      · intro hy
        have hne : y ≠ x := fun heq => by
          rw [heq] at hy
          rw [List.nodup_append] at hb_nd
          rcases hy with hy1 | hy2
          · exact hb_nd.2.2 x hy1 x List.mem_cons_self rfl
          · exact (List.nodup_cons.mp hb_nd.2.1).1 hy2
        have hm : y ∈ b1 ++ x :: b2 := List.mem_append.mpr (hy.imp id (List.mem_cons_of_mem _))
        rcases List.mem_cons.mp ((hab y).mpr hm) with heq | hxs
        · exact absurd heq hne
        · exact hxs
    have ih := sum_map_eq_of_nodup_mem_iffA f xs (b1 ++ b2) hnd_x.2 hb_nd' hiff_sub
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih ⊢
    omega

private theorem sum_map_bijA {α : Type} [DecidableEq α] (l : List α) (f : α → Nat) (g : α → α)
    (hnd : l.Nodup) (hclosed : ∀ x ∈ l, g x ∈ l) (hinv : ∀ x ∈ l, g (g x) = x) :
    (l.map (fun x => f (g x))).sum = (l.map f).sum := by
  have hperm : (l.map g).Nodup := by
    apply nodup_map_onA hnd
    intro a ha b hb hab
    have := congrArg g hab
    rwa [hinv a ha, hinv b hb] at this
  have hiff : ∀ x, x ∈ l.map g ↔ x ∈ l := by
    intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hclosed y hy
    · intro hx; exact ⟨g x, hclosed x hx, hinv x hx⟩
  have hcomp : l.map (fun x => f (g x)) = (l.map g).map f := by
    simp [List.map_map, Function.comp]
  rw [hcomp]
  exact sum_map_eq_of_nodup_mem_iffA f (l.map g) l hperm hnd hiff

private theorem m1Partner_pair_ranksA {m t : Nat} (ht : t ≤ m) (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    {x : Fin (2 * m)} (hx : x.val < 2 * t) :
    P'.rank x (m1Partner x) ≤ m - 1 ∧ P'.rank (m1Partner x) x ≤ m - 1 := by
  have hi : x.val / 2 < t := by omega
  have h := hM1 (x.val / 2) hi
  have hfin : ∀ {a b : Fin (2 * m)}, a = x → b = m1Partner x →
      P'.rank a b ≤ m - 1 → P'.rank b a ≤ m - 1 →
      P'.rank x (m1Partner x) ≤ m - 1 ∧ P'.rank (m1Partner x) x ≤ m - 1 := by
    rintro a b rfl rfl h1 h2; exact ⟨h1, h2⟩
  by_cases hev : x.val % 2 = 0
  · have hx_eq : x = ⟨2 * (x.val / 2), by omega⟩ := Fin.ext (by simp; omega)
    have hm_eq : m1Partner x = ⟨2 * (x.val / 2) + 1, by omega⟩ := by
      simp only [m1Partner, hev, ↓reduceDIte]; exact Fin.ext (by simp; omega)
    exact hfin hx_eq.symm hm_eq.symm h.1 h.2
  · have hx_eq : x = ⟨2 * (x.val / 2) + 1, by omega⟩ := Fin.ext (by simp; omega)
    have hm_eq : m1Partner x = ⟨2 * (x.val / 2), by omega⟩ := by
      simp only [m1Partner, hev, ↓reduceDIte]; exact Fin.ext (by simp; omega)
    exact hfin hx_eq.symm hm_eq.symm h.2 h.1

private theorem inj_list_len_le_rangeA {α : Type} (L : List α) (hnd : L.Nodup)
    (f : α → Nat) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b)
    (lo len : Nat) (hbd : ∀ a ∈ L, lo ≤ f a ∧ f a < lo + len) :
    L.length ≤ len := by
  have hfnd : (L.map f).Nodup := nodup_map_onA hnd hinj
  have hsub : ∀ x ∈ L.map f, x ∈ List.range' lo len := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have h := hbd a ha
    exact List.mem_range'.mpr ⟨f a - lo, by omega, by omega⟩
  have hle := list_nodup_length_le hfnd hsub
  simp only [List.length_map, List.length_range'] at hle
  exact hle

private theorem list_min_byA {α : Type} (l : List α) (hl : l ≠ []) (score : α → Nat) :
    ∃ x0 ∈ l, ∀ x ∈ l, score x0 ≤ score x := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a as ih =>
    cases as with
    | nil => exact ⟨a, List.mem_cons_self, fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact Nat.le_refl _⟩
    | cons b bs =>
      obtain ⟨x0, hx0, hmin⟩ := ih (by simp)
      by_cases h : score a ≤ score x0
      · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Nat.le_refl _
        · exact Nat.le_trans h (hmin x hx')
      · refine ⟨x0, List.mem_cons_of_mem _ hx0, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hmin x hx'

private theorem list_max_byA {α : Type} (l : List α) (hl : l ≠ []) (score : α → Nat) :
    ∃ x0 ∈ l, ∀ x ∈ l, score x ≤ score x0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a as ih =>
    cases as with
    | nil => exact ⟨a, List.mem_cons_self, fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact Nat.le_refl _⟩
    | cons b bs =>
      obtain ⟨x0, hx0, hmax⟩ := ih (by simp)
      by_cases h : score x0 ≤ score a
      · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax x hx') h
      · refine ⟨x0, List.mem_cons_of_mem _ hx0, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hmax x hx'

private theorem double_sum_lt_of_symmA {m : Nat} (L : List (Fin (2 * m))) (hnd : L.Nodup)
    (p : Fin (2 * m) → Fin (2 * m) → Bool)
    (hsymm : ∀ a ∈ L, ∀ b ∈ L, p a b = p b a)
    (hirrefl : ∀ a ∈ L, p a a = false) :
    2 * (L.map (fun a => (L.filter (fun b => decide (a.val < b.val) && p a b)).length)).sum =
    (L.map (fun a => (L.filter (fun b => p a b)).length)).sum := by
  have h1 : (L.map (fun a => (L.filter (fun b => decide (a.val < b.val) && p a b)).length)).sum =
      (L.map (fun a => (L.filter (fun b => decide (b.val < a.val) && p a b)).length)).sum := by
    rw [sum_map_countP_swapA L L (fun a b => decide (a.val < b.val) && p a b)]
    congr 1
    apply List.map_congr_left
    intro a ha
    apply nodup_length_eq_of_mem_iffA (hnd.filter _) (hnd.filter _)
    intro b
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hb, hlt, hp⟩; exact ⟨hb, hlt, by rw [hsymm a ha b hb]; exact hp⟩
    · rintro ⟨hb, hlt, hp⟩; exact ⟨hb, hlt, by rw [hsymm b hb a ha]; exact hp⟩
  have hpart : ∀ a ∈ L,
      (L.filter (fun b => decide (a.val < b.val) && p a b)).length +
      (L.filter (fun b => decide (b.val < a.val) && p a b)).length =
      (L.filter (fun b => p a b)).length := by
    intro a ha
    have hp := filter_length_partitionA (L.filter (fun b => p a b)) (fun b => decide (a.val < b.val))
    have heq1 : ((L.filter (fun b => p a b)).filter (fun b => decide (a.val < b.val))).length =
        (L.filter (fun b => decide (a.val < b.val) && p a b)).length := by
      apply nodup_length_eq_of_mem_iffA ((hnd.filter _).filter _) (hnd.filter _)
      intro b
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨⟨hb, hp⟩, hlt⟩ => ⟨hb, hlt, hp⟩, fun ⟨hb, hlt, hp⟩ => ⟨⟨hb, hp⟩, hlt⟩⟩
    have heq2 : ((L.filter (fun b => p a b)).filter (fun b => !decide (a.val < b.val))).length =
        (L.filter (fun b => decide (b.val < a.val) && p a b)).length := by
      apply nodup_length_eq_of_mem_iffA ((hnd.filter _).filter _) (hnd.filter _)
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
    rw [← sum_map_addA]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact hpart a ha
  omega

private theorem rank_filter_le_lenA {n : Nat} (P : PrefProfile n) (x : Fin n) (k : Nat)
    (hk : k ≤ n - 1) :
    ((List.finRange n).filter (fun y => decide (y ≠ x ∧ P.rank x y ≤ k))).length = k := by
  let S := (List.finRange n).filter (fun y => decide (y ≠ x))
  have hS_nd : S.Nodup := (List.nodup_finRange n).filter _
  have hS_len : S.length = n - 1 := by
    have hp := filter_length_partitionA (List.finRange n) (fun y => decide (y ≠ x))
    have hx_only : ((List.finRange n).filter (fun y => !decide (y ≠ x))).length = 1 := by
      have heq : ((List.finRange n).filter (fun y => !decide (y ≠ x))).length = ([x] : List (Fin n)).length := by
        apply nodup_length_eq_of_mem_iffA ((List.nodup_finRange n).filter _) (by simp)
        intro y
        simp only [List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
          decide_eq_false_iff_not, Classical.not_not, List.mem_singleton]
      simpa using heq
    have hfr : (List.finRange n).length = n := List.length_finRange
    have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
    dsimp only [S]
    omega
  let p : Fin n → Bool := fun y => decide (P.rank x y ≤ k)
  have hpart := filter_length_partitionA S p
  have hA_eq : S.filter p = (List.finRange n).filter (fun y => decide (y ≠ x ∧ P.rank x y ≤ k)) := by
    dsimp only [S, p]
    rw [List.filter_filter]
    congr 1; funext y
    cases h1 : decide (y ≠ x) <;> cases h2 : decide (P.rank x y ≤ k) <;> simp_all
  have hA_le : (S.filter p).length ≤ k := by
    apply inj_list_len_le_rangeA (S.filter p) (hS_nd.filter p) (P.rank x)
      (fun a _ b _ => P.valid.2.2 x a b) 1 k
    intro a ha
    have ha' := List.mem_filter.mp ha
    have hax : a ≠ x := by simpa [S] using (List.mem_filter.mp ha'.1).2
    have hle : P.rank x a ≤ k := by simpa [p] using ha'.2
    have hpos := (P.valid.2.1 x a hax).1
    omega
  have hB_le : (S.filter (fun y => !p y)).length ≤ n - 1 - k := by
    apply inj_list_len_le_rangeA (S.filter (fun y => !p y)) (hS_nd.filter _) (P.rank x)
      (fun a _ b _ => P.valid.2.2 x a b) (k + 1) (n - 1 - k)
    intro a ha
    have ha' := List.mem_filter.mp ha
    have hax : a ≠ x := by simpa [S] using (List.mem_filter.mp ha'.1).2
    have hgt : ¬ P.rank x a ≤ k := by simpa [p] using ha'.2
    have hbd := (P.valid.2.1 x a hax).2
    omega
  rw [← hA_eq]
  omega

private theorem caseIb_rank1_bijectionA {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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

/-! ### 2. Lemma C1a (`r ≤ 2` `0-Asym` + Theorem A0) & Theorem C1 Polynomial Closure -/

/-- **Lemma C1a (`even_r2_zeroAsym_of_deg_dN`)**:
    In Ultra-Rigid Case Ib (`3 ≤ m`, `t ≤ m - 2`), if there exists `v₁ ∈ V₁` with
    `2 ≤ d_N(v₁)` and `m + 2 ≤ deg_{H_{m-1}[V₁]}(m1Partner v₁) + d_N(v₁)`
    (where `deg_H` counts all `y ∈ V₁ \ {x}` forming an `(m - 1)`-mutual edge with `x`,
    including `m1Partner x`), then `P'` admits an `(m - 1)`-stable matching. -/
theorem even_r2_zeroAsym_of_deg_dN {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (v1 : Fin (2 * m)) (hv1 : v1.val < 2 * t)
    (hdN : 2 ≤ ((u0ListA (m := m) t).filter (fun u => decide (P'.rank u v1 ≤ m - 1))).length)
    (hsum : m + 2 ≤
      ((v1ListA t (by omega)).filter (fun y =>
        decide (y ≠ m1Partner v1 ∧ P'.rank (m1Partner v1) y ≤ m - 1 ∧ P'.rank y (m1Partner v1) ≤ m - 1))).length +
      ((u0ListA (m := m) t).filter (fun u => decide (P'.rank u v1 ≤ m - 1))).length) :
    admitsKStable P' (m - 1) := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨f, hf_prop, hf_inj, hf_surj⟩ :=
    caseIb_rank1_bijectionA hm ht P' hno hM1 hUH hpiv hCaseIb
  let w1 := m1Partner v1
  let htV : 2 * t ≤ 2 * m := by omega
  let V1 := v1ListA t htV
  let U0 := u0ListA (m := m) t
  let Nv1 := U0.filter (fun u => decide (P'.rank u v1 ≤ m - 1))
  change 2 ≤ Nv1.length at hdN
  have hNv1_nd : Nv1.Nodup := nodup_u0ListA.filter _
  have hNv1_ne : Nv1 ≠ [] := by
    intro h
    rw [h, List.length_nil] at hdN
    omega
  obtain ⟨u0, hu0_mem, hu0_min⟩ := list_min_byA Nv1 hNv1_ne (fun u => P'.rank v1 u)
  have hu0_f := List.mem_filter.mp hu0_mem
  have hu0_i := (mem_u0ListA u0).mp hu0_f.1
  have hu0_v1 : P'.rank u0 v1 ≤ m - 1 := decide_eq_true_eq.mp hu0_f.2
  have hv1_u0_bd : P'.rank v1 u0 + Nv1.length ≤ 2 * m := by
    have hle : Nv1.length ≤ 2 * m - P'.rank v1 u0 := by
      apply inj_list_len_le_rangeA Nv1 hNv1_nd (fun u => P'.rank v1 u)
        (fun a _ b _ => P'.valid.2.2 v1 a b) (P'.rank v1 u0) (2 * m - P'.rank v1 u0)
      intro u hu
      have hu_i := (mem_u0ListA u).mp (List.mem_filter.mp hu).1
      have huv : u ≠ v1 := fun h => by subst h; omega
      have hbd := (P'.valid.2.1 v1 u huv).2
      have hmin := hu0_min u hu
      omega
    have huv0 : u0 ≠ v1 := fun h => by subst h; omega
    have hbd0 := (P'.valid.2.1 v1 u0 huv0).2
    omega
  have hv1_u0_2m2 : P'.rank v1 u0 ≤ 2 * m - 2 := by omega
  let R2_src := V1.filter (fun y =>
    decide (y ≠ w1 ∧ P'.rank w1 y ≤ m - 1 ∧ P'.rank y w1 ≤ m - 1))
  change m + 2 ≤ R2_src.length + Nv1.length at hsum
  let R2 := R2_src.map m1Partner
  have hR2_src_nd : R2_src.Nodup := (nodup_v1ListA htV).filter _
  have hR2_nd : R2.Nodup := by
    apply nodup_map_onA hR2_src_nd
    intro a _ b _ hab
    have := congrArg m1Partner hab
    rwa [m1Partner_involution a, m1Partner_involution b] at this
  have hv1_in_src : v1 ∈ R2_src := by
    rw [List.mem_filter, mem_v1ListA htV, decide_eq_true_eq]
    have hw1_ne : v1 ≠ w1 := (m1Partner_ne_selfA v1).symm
    have hm1p := m1Partner_pair_ranksA (by omega) P' hM1 hv1
    exact ⟨hv1, hw1_ne, hm1p.2, hm1p.1⟩
  have hR2_ne : R2 ≠ [] := by
    intro h
    have hm : w1 ∈ R2 := List.mem_map.mpr ⟨v1, hv1_in_src, rfl⟩
    rw [h] at hm
    simp at hm
  obtain ⟨wr, hwr_mem, hwr_max⟩ := list_max_byA R2 hR2_ne (fun w => P'.rank v1 w)
  have hR2_len : R2.length ≤ P'.rank v1 wr := by
    apply inj_list_len_le_rangeA R2 hR2_nd (fun w => P'.rank v1 w)
      (fun a _ b _ => P'.valid.2.2 v1 a b) 1 (P'.rank v1 wr)
    intro w hw
    obtain ⟨y, hy_mem, rfl⟩ := List.mem_map.mp hw
    have hy_f := List.mem_filter.mp hy_mem
    have hy_ne_w1 : y ≠ w1 := (decide_eq_true_eq.mp hy_f.2).1
    have hw_ne_v1 : m1Partner y ≠ v1 := fun h => by
      have := congrArg m1Partner h
      rw [m1Partner_involution y] at this
      exact hy_ne_w1 this
    have hpos := (P'.valid.2.1 v1 (m1Partner y) hw_ne_v1).1
    have hmx := hwr_max (m1Partner y) hw
    exact ⟨hpos, by omega⟩
  have hdeg_le_wr : R2_src.length ≤ P'.rank v1 wr := by
    simpa [R2, List.length_map] using hR2_len
  obtain ⟨y, hy_src, hy_wr⟩ := List.mem_map.mp hwr_mem
  have hy_f := List.mem_filter.mp hy_src
  have hy_lt : y.val < 2 * t := (mem_v1ListA htV y).mp hy_f.1
  have hy_prop := decide_eq_true_eq.mp hy_f.2
  have hno_z : P'.rank v1 ⟨2 * m - 1, by omega⟩ + (m - 1) > P'.rank v1 u0 := by
    have hz := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb v1 hv1
    omega
  have hwr_bd_v1 : P'.rank v1 u0 < P'.rank v1 wr + (m - 1) := by omega
  by_cases hyv : y = v1
  · have hwr_eq : wr = w1 := by rw [← hy_wr, hyv]
    have hpath_m1_1 : ∀ p ∈ (v1, w1) :: ([] : List (Fin (2 * m) × Fin (2 * m))),
        p.1.val < 2 * t ∧ p.2 = m1Partner p.1 := by
      intro p hp
      rw [List.mem_singleton] at hp; subst hp
      exact ⟨hv1, rfl⟩
    have hpath_nd_1 : (pairsVerts [(v1, w1)]).Nodup := by
      simp only [pairsVerts, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true]
      exact (m1Partner_ne_selfA v1).symm
    have hbridges_1 : ∀ ab ∈ internalBridges (v1, w1) [],
        P'.rank ab.1 ab.2 ≤ m - 1 ∧ P'.rank ab.2 ab.1 ≤ m - 1 := by
      intro ab hab; simp [internalBridges] at hab
    have hno_u0_1 : ¬ (P'.rank u0 (lastW (v1, w1) []) + (m - 1) ≤ P'.rank u0 (v1, w1).1 ∧
        P'.rank (lastW (v1, w1) []) u0 + (m - 1) ≤ P'.rank (lastW (v1, w1) []) ⟨2 * m - 1, by omega⟩) := by
      rintro ⟨h1, _⟩
      simp only [lastW] at h1
      have hu0_ne : w1 ≠ u0 := fun h => by
        have hlt : w1.val < 2 * t := m1Partner_lt hv1
        rw [h] at hlt
        omega
      have hpos := (P'.valid.2.1 u0 w1 hu0_ne).1
      omega
    have hno_v1_z_1 : ¬ (P'.rank (v1, w1).1 ⟨2 * m - 1, by omega⟩ + (m - 1) ≤ P'.rank (v1, w1).1 u0 ∧
        P'.rank ⟨2 * m - 1, by omega⟩ (v1, w1).1 + (m - 1) ≤ P'.rank ⟨2 * m - 1, by omega⟩ (lastW (v1, w1) [])) := by
      rintro ⟨h1, _⟩
      dsimp only at h1
      omega
    have hno_v1_wr_1 : ¬ (P'.rank (v1, w1).1 (lastW (v1, w1) []) + (m - 1) ≤ P'.rank (v1, w1).1 u0 ∧
        P'.rank (lastW (v1, w1) []) (v1, w1).1 + (m - 1) ≤ P'.rank (lastW (v1, w1) []) ⟨2 * m - 1, by omega⟩) := by
      rintro ⟨h1, _⟩
      simp only [lastW] at h1
      rw [hwr_eq] at hwr_bd_v1
      omega
    exact hno (admitsKStable_of_zeroAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb
      f hf_prop hf_inj hf_surj u0 hu0_i.1 hu0_i.2 (v1, w1) []
      hpath_m1_1 hpath_nd_1 hbridges_1 hv1_u0_2m2 hno_u0_1 hno_v1_z_1 hno_v1_wr_1)
  · have hpath_m1_2 : ∀ p ∈ (v1, w1) :: [(y, wr)],
        p.1.val < 2 * t ∧ p.2 = m1Partner p.1 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hv1, rfl⟩
      · rw [List.mem_singleton] at hp'; subst hp'
        exact ⟨hy_lt, hy_wr.symm⟩
    have hpath_nd_2 : (pairsVerts [(v1, w1), (y, wr)]).Nodup := by
      have hw1_ne_v1 : w1 ≠ v1 := m1Partner_ne_selfA v1
      have hwr_ne_y : wr ≠ y := by rw [← hy_wr]; exact m1Partner_ne_selfA y
      have hwr_ne_v1 : wr ≠ v1 := fun h => by
        have := congrArg m1Partner (hy_wr.trans h)
        rw [m1Partner_involution y] at this
        exact hy_prop.1 this
      have hwr_ne_w1 : wr ≠ w1 := fun h => by
        have := congrArg m1Partner (hy_wr.trans h)
        rw [m1Partner_involution y, m1Partner_involution v1] at this
        exact hyv this
      simp only [pairsVerts, List.nodup_cons, List.mem_cons, List.nodup_nil,
        not_or, List.not_mem_nil, not_false_eq_true, and_true]
      refine ⟨⟨hw1_ne_v1.symm, fun h => hyv h.symm, hwr_ne_v1.symm⟩,
        ⟨fun h => hy_prop.1 h.symm, hwr_ne_w1.symm⟩, hwr_ne_y.symm⟩
    have hbridges_2 : ∀ ab ∈ internalBridges (v1, w1) [(y, wr)],
        P'.rank ab.1 ab.2 ≤ m - 1 ∧ P'.rank ab.2 ab.1 ≤ m - 1 := by
      intro ab hab
      simp only [internalBridges, List.mem_singleton] at hab
      subst hab
      exact hy_prop.2
    have hno_u0_2 : ¬ (P'.rank u0 (lastW (v1, w1) [(y, wr)]) + (m - 1) ≤ P'.rank u0 (v1, w1).1 ∧
        P'.rank (lastW (v1, w1) [(y, wr)]) u0 + (m - 1) ≤ P'.rank (lastW (v1, w1) [(y, wr)]) ⟨2 * m - 1, by omega⟩) := by
      rintro ⟨h1, _⟩
      simp only [lastW] at h1
      have hwr_lt : wr.val < 2 * t := by rw [← hy_wr]; exact m1Partner_lt hy_lt
      have hne : wr ≠ u0 := fun h => by rw [h] at hwr_lt; omega
      have hpos := (P'.valid.2.1 u0 wr hne).1
      omega
    have hno_v1_z_2 : ¬ (P'.rank (v1, w1).1 ⟨2 * m - 1, by omega⟩ + (m - 1) ≤ P'.rank (v1, w1).1 u0 ∧
        P'.rank ⟨2 * m - 1, by omega⟩ (v1, w1).1 + (m - 1) ≤ P'.rank ⟨2 * m - 1, by omega⟩ (lastW (v1, w1) [(y, wr)])) := by
      rintro ⟨h1, _⟩
      dsimp only at h1
      omega
    have hno_v1_wr_2 : ¬ (P'.rank (v1, w1).1 (lastW (v1, w1) [(y, wr)]) + (m - 1) ≤ P'.rank (v1, w1).1 u0 ∧
        P'.rank (lastW (v1, w1) [(y, wr)]) (v1, w1).1 + (m - 1) ≤ P'.rank (lastW (v1, w1) [(y, wr)]) ⟨2 * m - 1, by omega⟩) := by
      rintro ⟨h1, _⟩
      simp only [lastW] at h1
      omega
    exact hno (admitsKStable_of_zeroAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb
      f hf_prop hf_inj hf_surj u0 hu0_i.1 hu0_i.2 (v1, w1) [(y, wr)]
      hpath_m1_2 hpath_nd_2 hbridges_2 hv1_u0_2m2 hno_u0_2 hno_v1_z_2 hno_v1_wr_2)

private theorem sum_dN_eqA {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    let V1 := v1ListA t htV
    let U0 := u0ListA (m := m) t
    (V1.map (fun v => (U0.filter (fun u => decide (P'.rank u v ≤ m - 1))).length)).sum =
      (2 * m - 2 * t - 1) * (m - 2) := by
  intro htV V1 U0
  obtain ⟨f, hf_prop, _, hf_surj⟩ :=
    caseIb_rank1_bijectionA hm ht P' hno hM1 hUH hpiv hCaseIb
  rw [sum_map_countP_swapA V1 U0 (fun v u => decide (P'.rank u v ≤ m - 1))]
  have hper_u : ∀ u ∈ U0, (V1.filter (fun v => decide (P'.rank u v ≤ m - 1))).length = m - 2 := by
    intro u hu
    have hu_i := (mem_u0ListA u).mp hu
    obtain ⟨u_pre, hup1, hup2, hup_f⟩ := hf_surj u hu_i.1 hu_i.2
    have hup_prop := hf_prop u_pre hup1 hup2
    rw [hup_f] at hup_prop
    have hall := rank_filter_le_lenA P' u (m - 1) (by omega)
    let all := (List.finRange (2 * m)).filter (fun x => decide (x ≠ u ∧ P'.rank u x ≤ m - 1))
    let A_v1 := V1.filter (fun v => decide (P'.rank u v ≤ m - 1))
    have heq : all.length = (u_pre :: A_v1).length := by
      apply nodup_length_eq_of_mem_iffA ((List.nodup_finRange _).filter _)
      · refine List.nodup_cons.mpr ⟨fun hm => ?_, (nodup_v1ListA htV).filter _⟩
        have hm' := (mem_v1ListA htV u_pre).mp (List.mem_filter.mp hm).1
        omega
      · intro x
        rw [List.mem_cons]
        simp only [A_v1, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        constructor
        · rintro ⟨hx_ne, hx_rk⟩
          by_cases hx_lt : x.val < 2 * t
          · exact Or.inr ⟨(mem_v1ListA htV x).mpr hx_lt, hx_rk⟩
          · by_cases hxz : x.val = 2 * m - 1
            · exfalso
              have hxe : x = ⟨2 * m - 1, by omega⟩ := Fin.ext hxz
              rw [hxe, hCaseIb u hu_i.1 hu_i.2] at hx_rk
              omega
            · left
              apply Classical.byContradiction
              intro hne
              have hge := hup_prop.2.2.2.2.2.2 x (by omega) (by omega) hne hx_ne
              omega
        · rintro (rfl | ⟨hx_v1, hx_rk⟩)
          · exact ⟨hup_prop.2.2.1.symm, by rw [hup_prop.2.2.2.2.2.1]; omega⟩
          · have hx_lt := (mem_v1ListA htV x).mp hx_v1
            exact ⟨fun h => by subst h; omega, hx_rk⟩
    rw [List.length_cons] at heq
    dsimp only [all, A_v1] at heq
    rw [hall] at heq
    omega
  have hsum : (U0.map (fun u => (V1.filter (fun v => decide (P'.rank u v ≤ m - 1))).length)).sum =
      (U0.map (fun _ => m - 2)).sum := by
    congr 1
    exact List.map_congr_left hper_u
  rw [hsum, sum_map_constA, length_u0ListA (by omega) (by omega)]

private theorem sum_degH_geA {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    let V1 := v1ListA t htV
    let degH (x : Fin (2 * m)) :=
      (V1.filter (fun y => decide (y ≠ x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length
    2 * t * (2 * m - 2 * t - 3) ≤ (V1.map (fun v => degH (m1Partner v))).sum := by
  intro htV V1 degH
  have hbij : (V1.map (fun v => degH (m1Partner v))).sum = (V1.map degH).sum := by
    apply sum_map_bijA V1 degH m1Partner (nodup_v1ListA htV)
    · intro x hx
      rw [mem_v1ListA htV] at hx ⊢
      exact m1Partner_lt hx
    · intro x _
      exact m1Partner_involution x
  rw [hbij]
  have hsplit : ∀ x ∈ V1, degH x = 1 +
      (V1.filter (fun y => decide (y ≠ x ∧ y ≠ m1Partner x ∧
        P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length := by
    intro x hx
    have hx_lt := (mem_v1ListA htV x).mp hx
    let S_noM1 := V1.filter (fun y => decide (y ≠ x ∧ y ≠ m1Partner x ∧
      P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))
    have heq : (V1.filter (fun y => decide (y ≠ x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length =
        (m1Partner x :: S_noM1).length := by
      apply nodup_length_eq_of_mem_iffA ((nodup_v1ListA htV).filter _)
      · refine List.nodup_cons.mpr ⟨fun hm => ?_, (nodup_v1ListA htV).filter _⟩
        have hm' := (decide_eq_true_eq.mp (List.mem_filter.mp hm).2).2.1
        exact hm' rfl
      · intro y
        rw [List.mem_cons]
        simp only [S_noM1, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨hy, h1, h2, h3⟩
          by_cases hym : y = m1Partner x
          · exact Or.inl hym
          · exact Or.inr ⟨hy, h1, hym, h2, h3⟩
        · rintro (rfl | ⟨hy, h1, _, h2, h3⟩)
          · have hm_lt := m1Partner_lt hx_lt
            have hm_p := m1Partner_pair_ranksA (by omega) P' hM1 hx_lt
            exact ⟨(mem_v1ListA htV _).mpr hm_lt, m1Partner_ne_selfA x, hm_p.1, hm_p.2⟩
          · exact ⟨hy, h1, h2, h3⟩
    rw [List.length_cons] at heq
    dsimp only [S_noM1, degH] at heq ⊢
    omega
  have hsum_split : (V1.map degH).sum = 2 * t +
      (V1.map (fun x => (V1.filter (fun y => decide (y ≠ x ∧ y ≠ m1Partner x ∧
        P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length)).sum := by
    have h1 := List.map_congr_left hsplit
    change (V1.map degH).sum = _
    rw [h1, sum_map_addA, sum_map_constA, length_v1ListA htV, Nat.mul_one]
  have h2eH : (V1.map (fun x => (V1.filter (fun y => decide (y ≠ x ∧ y ≠ m1Partner x ∧
      P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length)).sum =
      2 * (V1.map (fun a => (V1.filter (fun b =>
        decide (a.val < b.val) &&
        decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length)).sum := by
    symm
    apply double_sum_lt_of_symmA V1 (nodup_v1ListA htV)
      (fun a b => decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))
    · intro a _ b _
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h1.symm, fun h => h2 (by rw [h, m1Partner_involution]), h4, h3⟩
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h1.symm, fun h => h2 (by rw [h, m1Partner_involution]), h4, h3⟩
    · intro a _
      simp
  have hlb := even_master_edge_lower_bound hm ht P' hno hM1 hUH hpiv hCaseIb
  dsimp only at hlb
  have hmul_id : 2 * t + 2 * (2 * t * (m - t - 2)) = 2 * t * (2 * m - 2 * t - 3) := by
    have h2m : 2 * m - 2 * t - 3 = 1 + 2 * (m - t - 2) := by omega
    rw [h2m, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    have h22 : 2 * (2 * t) * (m - t - 2) = 2 * t * (2 * (m - t - 2)) := by
      rw [Nat.mul_comm 2 (2 * t), Nat.mul_assoc (2 * t) 2 (m - t - 2)]
    omega
  have hsum_lb : 2 * (2 * t * (m - t - 2)) ≤
      (V1.map (fun x => (V1.filter (fun y => decide (y ≠ x ∧ y ≠ m1Partner x ∧
        P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length)).sum := by
    rw [h2eH]
    have hle_eH : 2 * t * (m - t - 2) ≤ (V1.map (fun a => (V1.filter (fun b =>
        decide (a.val < b.val) &&
        decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length)).sum := by
      change 2 * t * (m - t - 2) ≤ _
      exact Nat.le_trans (Nat.le_add_left _ _) hlb
    omega
  dsimp only [degH] at hsum_split ⊢
  omega

/-- **Theorem C1 (`even_ultra_ib_r2_zeroAsym_poly`)**:
    Explicit integer-polynomial closure criterion from Lemma C1a + `even_master_edge_lower_bound`:
    if `3 ≤ m`, `t ≤ m - 2`, and `(m, t)` satisfies the `r ≤ 2` `0-Asym + No-z_in` polynomial
    inequality, then every Ultra-Rigid Case Ib profile `P'` admits an `(m - 1)`-stable matching. -/
theorem even_ultra_ib_r2_zeroAsym_poly {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (hpoly :
      if 2 * t ≤ m + 1 then
        2 * t * (m + 1) < 2 * t * (2 * m - 2 * t - 3) + (2 * m - 2 * t - 1) * (m - 2)
      else
        (2 * t - m + 2) * (2 * m - 2 * t - 1) * (2 * t - m - 1) +
          2 * t * (m + 1) * (2 * m - 2 * t - 2) <
        (2 * t * (2 * m - 2 * t - 3) + (2 * m - 2 * t - 1) * (m - 2)) *
          (2 * m - 2 * t - 2))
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
  apply Classical.byContradiction
  intro hno
  let htV : 2 * t ≤ 2 * m := by omega
  let V1 := v1ListA t htV
  let U0 := u0ListA (m := m) t
  let degH (x : Fin (2 * m)) :=
    (V1.filter (fun y => decide (y ≠ x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length
  let dN (v : Fin (2 * m)) :=
    (U0.filter (fun u => decide (P'.rank u v ≤ m - 1))).length
  have hdeg_bd_V1 : ∀ v ∈ V1, degH (m1Partner v) ≤ 2 * t - 1 := by
    intro v hv
    have hm_lt := m1Partner_lt ((mem_v1ListA htV v).mp hv)
    have hm_V1 : m1Partner v ∈ V1 := (mem_v1ListA htV _).mpr hm_lt
    have hp := filter_length_partitionA V1
      (fun y => decide (y ≠ m1Partner v ∧ P'.rank (m1Partner v) y ≤ m - 1 ∧ P'.rank y (m1Partner v) ≤ m - 1))
    have hpos : 1 ≤ (V1.filter (fun y => !decide (y ≠ m1Partner v ∧ P'.rank (m1Partner v) y ≤ m - 1 ∧ P'.rank y (m1Partner v) ≤ m - 1))).length := by
      apply List.length_pos_of_mem
      rw [List.mem_filter]; exact ⟨hm_V1, by simp⟩
    rw [length_v1ListA htV] at hp
    dsimp only [degH]
    omega
  have hc1a : ∀ v ∈ V1, 2 ≤ dN v → degH (m1Partner v) + dN v ≤ m + 1 := by
    intro v hv hdN2
    apply Classical.byContradiction
    intro hgt
    dsimp only [degH, dN, V1, U0] at hgt hdN2
    exact hno (even_r2_zeroAsym_of_deg_dN hm ht P' hM1 hUH hpiv hCaseIb v
      ((mem_v1ListA htV v).mp hv) hdN2 (by omega))
  have hdN_bd : ∀ v, dN v ≤ 2 * m - 2 * t - 1 := by
    intro v
    have hle := List.length_filter_le (fun u => decide (P'.rank u v ≤ m - 1)) U0
    dsimp only [U0] at hle
    rw [length_u0ListA (by omega) (by omega)] at hle
    exact hle
  have hsum_deg := sum_degH_geA hm ht P' hno hM1 hUH hpiv hCaseIb
  have hsum_dN := sum_dN_eqA hm ht P' hno hM1 hUH hpiv hCaseIb
  dsimp only at hsum_deg hsum_dN
  have htot_lb : 2 * t * (2 * m - 2 * t - 3) + (2 * m - 2 * t - 1) * (m - 2) ≤
      (V1.map (fun v => degH (m1Partner v) + dN v)).sum := by
    rw [sum_map_addA]
    change 2 * t * (2 * m - 2 * t - 3) ≤ (V1.map (fun v => degH (m1Partner v))).sum at hsum_deg
    change (V1.map dN).sum = (2 * m - 2 * t - 1) * (m - 2) at hsum_dN
    omega
  by_cases hcase : 2 * t ≤ m + 1
  · simp only [hcase, ↓reduceIte] at hpoly
    have hper : ∀ v ∈ V1, degH (m1Partner v) + dN v ≤ m + 1 := by
      intro v hv
      by_cases hd : 2 ≤ dN v
      · exact hc1a v hv hd
      · have hd1 := hdeg_bd_V1 v hv
        omega
    have hsum_ub := sum_map_le_of_leA V1 (fun v => degH (m1Partner v) + dN v) (fun _ => m + 1) hper
    rw [sum_map_constA, length_v1ListA htV] at hsum_ub
    omega
  · simp only [hcase, ↓reduceIte] at hpoly
    let pS1 : Fin (2 * m) → Bool := fun v => decide (dN v ≤ 1)
    let S1 := V1.filter pS1
    let S2 := V1.filter (fun v => !pS1 v)
    have hpart_len : S1.length + S2.length = 2 * t := by
      have hp := filter_length_partitionA V1 pS1
      rw [length_v1ListA htV] at hp
      exact hp
    have hpart_sum : ∀ (g : Fin (2 * m) → Nat),
        (V1.map g).sum = (S1.map g).sum + (S2.map g).sum := by
      intro g
      have hgen : ∀ (L : List (Fin (2 * m))),
          (L.map g).sum = ((L.filter pS1).map g).sum + ((L.filter (fun v => !pS1 v)).map g).sum := by
        intro L
        induction L with
        | nil => simp
        | cons a as ih =>
          cases hp : pS1 a <;> simp [hp, ih] <;> omega
      exact hgen V1
    have hdN_S1 : (S1.map dN).sum ≤ S1.length := by
      have h := sum_map_le_of_leA S1 dN (fun _ => 1) (fun v hv => by
        exact decide_eq_true_eq.mp (List.mem_filter.mp hv).2)
      rwa [sum_map_constA, Nat.mul_one] at h
    have hdN_S2 : (S2.map dN).sum ≤ S2.length * (2 * m - 2 * t - 1) := by
      have h := sum_map_le_of_leA S2 dN (fun _ => 2 * m - 2 * t - 1) (fun v _ => hdN_bd v)
      rwa [sum_map_constA] at h
    have hs_bound : S1.length * (2 * m - 2 * t - 2) ≤
        (2 * t - m + 2) * (2 * m - 2 * t - 1) := by
      change (V1.map dN).sum = (2 * m - 2 * t - 1) * (m - 2) at hsum_dN
      have hsum_ub : (2 * m - 2 * t - 1) * (m - 2) ≤
          S1.length + (2 * t - S1.length) * (2 * m - 2 * t - 1) := by
        rw [hpart_sum dN] at hsum_dN
        have hS2 : S2.length = 2 * t - S1.length := by omega
        rw [← hS2]
        omega
      have hs_le : S1.length ≤ 2 * t := by omega
      let U := 2 * m - 2 * t - 1
      have hU : 2 ≤ U := by omega
      have hid1 : S1.length * (U - 1) + S1.length + (2 * t - S1.length) * U = 2 * t * U := by
        calc
          S1.length * (U - 1) + S1.length + (2 * t - S1.length) * U
            = S1.length * ((U - 1) + 1) + (2 * t - S1.length) * U := by
                rw [Nat.mul_add, Nat.mul_one]
          _ = S1.length * U + (2 * t - S1.length) * U := by
                rw [show (U - 1) + 1 = U by omega]
          _ = (S1.length + (2 * t - S1.length)) * U := by rw [← Nat.add_mul]
          _ = 2 * t * U := by rw [show S1.length + (2 * t - S1.length) = 2 * t by omega]
      have hid2 : U * (m - 2) + (2 * t - m + 2) * U = 2 * t * U := by
        rw [Nat.mul_comm U (m - 2), ← Nat.add_mul]
        rw [show (m - 2) + (2 * t - m + 2) = 2 * t by omega]
      change U * (m - 2) ≤ S1.length + (2 * t - S1.length) * U at hsum_ub
      have hstep := Nat.add_le_add_left hsum_ub (S1.length * (U - 1))
      rw [← Nat.add_assoc, hid1, ← hid2] at hstep
      have hgoal : S1.length * (U - 1) ≤ (2 * t - m + 2) * U := by omega
      simpa [U, show 2 * m - 2 * t - 1 - 1 = 2 * m - 2 * t - 2 by omega] using hgoal
    have htot_S1 : (S1.map (fun v => degH (m1Partner v) + dN v)).sum ≤ S1.length * (2 * t) := by
      have h := sum_map_le_of_leA S1 (fun v => degH (m1Partner v) + dN v) (fun _ => 2 * t)
        (fun v hv => by
          have hv' := List.mem_filter.mp hv
          have hd1 := hdeg_bd_V1 v hv'.1
          have hd2 : dN v ≤ 1 := decide_eq_true_eq.mp hv'.2
          omega)
      rwa [sum_map_constA] at h
    have htot_S2 : (S2.map (fun v => degH (m1Partner v) + dN v)).sum ≤ S2.length * (m + 1) := by
      have h := sum_map_le_of_leA S2 (fun v => degH (m1Partner v) + dN v) (fun _ => m + 1)
        (fun v hv => by
          have hv' := List.mem_filter.mp hv
          have hv1 : v ∈ V1 := hv'.1
          have hd2 : 2 ≤ dN v := by
            have hnp : ¬ dN v ≤ 1 := by simpa [pS1] using hv'.2
            omega
          exact hc1a v hv1 hd2)
      rwa [sum_map_constA] at h
    have htot_ub : 2 * t * (2 * m - 2 * t - 3) + (2 * m - 2 * t - 1) * (m - 2) ≤
        S1.length * (2 * t - m - 1) + 2 * t * (m + 1) := by
      rw [hpart_sum (fun v => degH (m1Partner v) + dN v)] at htot_lb
      have hS2 : S2.length = 2 * t - S1.length := by omega
      have hid3 : S1.length * (2 * t) + S2.length * (m + 1) =
          S1.length * (2 * t - m - 1) + 2 * t * (m + 1) := by
        rw [hS2]
        have hlt_m : m + 1 ≤ 2 * t := by omega
        have hlt_s : S1.length ≤ 2 * t := by omega
        calc
          S1.length * (2 * t) + (2 * t - S1.length) * (m + 1)
            = S1.length * ((2 * t - m - 1) + (m + 1)) + (2 * t - S1.length) * (m + 1) := by
                rw [show (2 * t - m - 1) + (m + 1) = 2 * t by omega]
          _ = S1.length * (2 * t - m - 1) + (S1.length + (2 * t - S1.length)) * (m + 1) := by
                rw [Nat.mul_add, Nat.add_assoc, ← Nat.add_mul]
          _ = S1.length * (2 * t - m - 1) + 2 * t * (m + 1) := by
                rw [show S1.length + (2 * t - S1.length) = 2 * t by omega]
      omega
    let denom := 2 * m - 2 * t - 2
    have h1 := Nat.mul_le_mul_right denom htot_ub
    have h2 := Nat.mul_le_mul_right (2 * t - m - 1) hs_bound
    have h_assoc1 : (S1.length * (2 * t - m - 1) + 2 * t * (m + 1)) * denom =
        (S1.length * denom) * (2 * t - m - 1) + 2 * t * (m + 1) * denom := by
      rw [Nat.add_mul, Nat.mul_right_comm S1.length (2 * t - m - 1) denom]
    have h_assoc2 : (2 * t - m + 2) * (2 * m - 2 * t - 1) * (2 * t - m - 1) +
        2 * t * (m + 1) * denom ≥
        (S1.length * denom) * (2 * t - m - 1) + 2 * t * (m + 1) * denom := by
      exact Nat.add_le_add_right h2 _
    rw [h_assoc1] at h1
    have h3 := Nat.le_trans h1 h_assoc2
    exact absurd hpoly (Nat.not_lt.mpr h3)

/-- **Corollary C1b (`even_ultra_ib_odd_ge5_2t_eq_m_minus_1`)**:
    In Ultra-Rigid Case Ib with odd `m ≥ 5` and `2 * t = m - 1` (`|V₁| = m - 1`, `|U₀| = m`),
    `P'` always admits an `(m - 1)`-stable matching (improving Round 3's `m ≥ 23`). -/
theorem even_ultra_ib_odd_ge5_2t_eq_m_minus_1 {m t : Nat} (hm_odd : m % 2 = 1) (hm5 : 5 ≤ m)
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
    admitsKStable P' (m - 1) := by
  have ht2 : 2 ≤ t := by omega
  apply even_ultra_ib_r2_zeroAsym_poly (by omega) (by omega) _ P' hM1 hUH hpiv hCaseIb
  have hle : 2 * t ≤ m + 1 := by omega
  simp only [hle, ↓reduceIte]
  have hm_plus1 : m + 1 = 2 * t + 2 := by omega
  have h2m1 : 2 * m - 2 * t - 3 = 2 * t - 1 := by omega
  have h2m2 : 2 * m - 2 * t - 1 = 2 * t + 1 := by omega
  have hm2 : m - 2 = 2 * t - 1 := by omega
  rw [hm_plus1, h2m1, h2m2, hm2]
  have h2t2 : 2 * t * (2 * t) = 4 * (t * t) := by
    rw [Nat.mul_assoc 2 t (2 * t), Nat.mul_left_comm t 2 t, ← Nat.mul_assoc 2 2 (t * t)]
  have hlhs : 2 * t * (2 * t + 2) = 4 * (t * t) + 4 * t := by
    rw [Nat.mul_add, h2t2]
    have : 2 * t * 2 = 4 * t := by omega
    rw [this]
  have hrhs : 2 * t * (2 * t - 1) + (2 * t + 1) * (2 * t - 1) = (4 * t + 1) * (2 * t - 1) := by
    rw [← Nat.add_mul]
    have : 2 * t + (2 * t + 1) = 4 * t + 1 := by omega
    rw [this]
  rw [hlhs, hrhs]
  have hmul : (4 * t + 1) * (2 * t - 1) = 4 * t * (2 * t - 1) + (2 * t - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  have h4t_sq : 4 * t * (2 * t - 1) + 4 * t = 8 * (t * t) := by
    have h1 : 2 * t = (2 * t - 1) + 1 := by omega
    calc
      4 * t * (2 * t - 1) + 4 * t = 4 * t * ((2 * t - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 4 * t * (2 * t) := by rw [← h1]
      _ = 2 * (2 * t * (2 * t)) := by
        rw [← Nat.mul_assoc, show 4 = 2 * 2 from rfl, Nat.mul_assoc 2 2 t,
          Nat.mul_assoc (2 * (2 * t)) 2 t, Nat.mul_assoc 2 (2 * t) (2 * t)]
      _ = 8 * (t * t) := by rw [h2t2, ← Nat.mul_assoc]
  have h4 : 8 * t ≤ 4 * (t * t) := by
    calc
      8 * t = 4 * (2 * t) := by omega
      _ ≤ 4 * (t * t) := Nat.mul_le_mul_left 4 (by
        calc 2 * t ≤ t * t := Nat.mul_le_mul_right t ht2)
  omega

/-- **Corollary C1c (`even_ultra_ib_even_ge8_2t_eq_m`)**:
    In Ultra-Rigid Case Ib with even `m ≥ 8` and `2 * t = m` (`|V₁| = m`, `|U₀| = m - 1`),
    `P'` always admits an `(m - 1)`-stable matching (improving Round 3's `m ≥ 42`). -/
theorem even_ultra_ib_even_ge8_2t_eq_m {m t : Nat} (hm_even : m % 2 = 0) (hm8 : 8 ≤ m)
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
    admitsKStable P' (m - 1) := by
  have ht4 : 4 ≤ t := by omega
  apply even_ultra_ib_r2_zeroAsym_poly (by omega) (by omega) _ P' hM1 hUH hpiv hCaseIb
  have hle : 2 * t ≤ m + 1 := by omega
  simp only [hle, ↓reduceIte]
  have hm_plus1 : m + 1 = 2 * t + 1 := by omega
  have h1 : 2 * m - 2 * t - 3 = 2 * t - 3 := by omega
  have h2 : 2 * m - 2 * t - 1 = 2 * t - 1 := by omega
  have h3 : m - 2 = 2 * t - 2 := by omega
  rw [hm_plus1, h1, h2, h3]
  have h2t2 : 2 * t * (2 * t) = 4 * (t * t) := by
    rw [Nat.mul_assoc 2 t (2 * t), Nat.mul_left_comm t 2 t, ← Nat.mul_assoc 2 2 (t * t)]
  have hlhs : 2 * t * (2 * t + 1) = 4 * (t * t) + 2 * t := by
    rw [Nat.mul_add, Nat.mul_one, h2t2]
  have ha1 : 2 * t * (2 * t - 3) + 6 * t = 4 * (t * t) := by
    have he : (2 * t - 3) + 3 = 2 * t := by omega
    calc
      2 * t * (2 * t - 3) + 6 * t = 2 * t * ((2 * t - 3) + 3) := by rw [Nat.mul_add]; omega
      _ = 2 * t * (2 * t) := by rw [he]
      _ = 4 * (t * t) := h2t2
  have ha2 : (2 * t - 1) * (2 * t - 2) + 6 * t = 4 * (t * t) + 2 := by
    have he1 : 2 * t = (2 * t - 1) + 1 := by omega
    have he2 : 2 * t = (2 * t - 2) + 2 := by omega
    calc
      (2 * t - 1) * (2 * t - 2) + 6 * t
        = (2 * t - 1) * (2 * t - 2) + 2 * (2 * t - 1) + (2 * t - 2) + 4 := by omega
      _ = (2 * t - 1) * ((2 * t - 2) + 2) + (2 * t - 2) + 4 := by rw [Nat.mul_add]; omega
      _ = (2 * t - 1) * (2 * t) + (2 * t) + 2 := by rw [← he2]; omega
      _ = ((2 * t - 1) + 1) * (2 * t) + 2 := by rw [Nat.add_mul, Nat.one_mul]
      _ = 2 * t * (2 * t) + 2 := by rw [← he1]
      _ = 4 * (t * t) + 2 := by rw [h2t2]
  have h4t : 16 * t ≤ 4 * (t * t) := by
    calc
      16 * t = 4 * (4 * t) := by omega
      _ ≤ 4 * (t * t) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right t ht4)
  omega

private theorem lin2_mulA (a0 a1 a2 b0 b1 b2 x u : Nat) :
    (a0 + a1 * x + a2 * u) * (b0 + b1 * x + b2 * u) =
      a0 * b0 + (a0 * b1 + a1 * b0) * x + (a0 * b2 + a2 * b0) * u +
      (a1 * b1) * (x * x) + (a1 * b2 + a2 * b1) * (x * u) + (a2 * b2) * (u * u) := by
  have h1 : ∀ p q y : Nat, p * (q * y) = (p * q) * y := fun p q y => (Nat.mul_assoc p q y).symm
  have h2 : ∀ p q y : Nat, (p * y) * q = (p * q) * y := fun p q y => Nat.mul_right_comm p y q
  simp only [Nat.add_mul, Nat.mul_add, h1, h2]
  have hxu : u * x = x * u := Nat.mul_comm u x
  have hm1 : (a1 * b2) * x * u = (a1 * b2) * (x * u) := Nat.mul_assoc (a1 * b2) x u
  have hm2 : (a2 * b1) * u * x = (a2 * b1) * (x * u) := by
    rw [Nat.mul_assoc (a2 * b1) u x, hxu]
  omega

private theorem quad2_mul_lin2A (c0 c1 c2 c3 c4 c5 b0 b1 b2 x u : Nat) :
    (c0 + c1 * x + c2 * u + c3 * (x * x) + c4 * (x * u) + c5 * (u * u)) *
      (b0 + b1 * x + b2 * u) =
      c0 * b0 + (c0 * b1 + c1 * b0) * x + (c0 * b2 + c2 * b0) * u +
      (c1 * b1 + c3 * b0) * (x * x) + (c1 * b2 + c2 * b1 + c4 * b0) * (x * u) +
      (c2 * b2 + c5 * b0) * (u * u) +
      (c3 * b1) * (x * x * x) + (c3 * b2 + c4 * b1) * (x * x * u) +
      (c4 * b2 + c5 * b1) * (x * u * u) + (c5 * b2) * (u * u * u) := by
  have h1 : ∀ p q y : Nat, p * (q * y) = (p * q) * y := fun p q y => (Nat.mul_assoc p q y).symm
  have h2 : ∀ p q y : Nat, (p * y) * q = (p * q) * y := fun p q y => Nat.mul_right_comm p y q
  simp only [Nat.add_mul, Nat.mul_add, h1, h2]
  have hxu : u * x = x * u := Nat.mul_comm u x
  have ha1 : (c1 * b2) * x * u = (c1 * b2) * (x * u) := Nat.mul_assoc (c1 * b2) x u
  have ha2 : (c2 * b1) * u * x = (c2 * b1) * (x * u) := by
    rw [Nat.mul_assoc (c2 * b1) u x, hxu]
  have ha3 : (c4 * b1) * (x * u) * x = (c4 * b1) * (x * x * u) := by
    rw [Nat.mul_assoc (c4 * b1) (x * u) x, Nat.mul_right_comm x u x]
  have ha4 : (c4 * b2) * (x * u) * u = (c4 * b2) * (x * u * u) := by
    rw [Nat.mul_assoc (c4 * b2) (x * u) u, Nat.mul_assoc x u u]
  have ha5 : (c5 * b1) * (u * u) * x = (c5 * b1) * (x * u * u) := by
    rw [Nat.mul_assoc (c5 * b1) (u * u) x, Nat.mul_comm (u * u) x, ← Nat.mul_assoc x u u]
  omega

private theorem mul_const_quad2A (k c0 c1 c2 c3 c4 c5 x u : Nat) :
    k * (c0 + c1 * x + c2 * u + c3 * (x * x) + c4 * (x * u) + c5 * (u * u)) =
      k * c0 + (k * c1) * x + (k * c2) * u +
      (k * c3) * (x * x) + (k * c4) * (x * u) + (k * c5) * (u * u) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
    ← Nat.mul_assoc k c1 x, ← Nat.mul_assoc k c2 u,
    ← Nat.mul_assoc k c3 (x * x), ← Nat.mul_assoc k c4 (x * u), ← Nat.mul_assoc k c5 (u * u)]

private theorem mul_const_cub2A (k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 x u : Nat) :
    k * (c0 + c1 * x + c2 * u + c3 * (x * x) + c4 * (x * u) + c5 * (u * u) +
        c6 * (x * x * x) + c7 * (x * x * u) + c8 * (x * u * u) + c9 * (u * u * u)) =
      k * c0 + (k * c1) * x + (k * c2) * u +
      (k * c3) * (x * x) + (k * c4) * (x * u) + (k * c5) * (u * u) +
      (k * c6) * (x * x * x) + (k * c7) * (x * x * u) +
      (k * c8) * (x * u * u) + (k * c9) * (u * u * u) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
    Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
    ← Nat.mul_assoc k c1 x, ← Nat.mul_assoc k c2 u,
    ← Nat.mul_assoc k c3 (x * x), ← Nat.mul_assoc k c4 (x * u), ← Nat.mul_assoc k c5 (u * u),
    ← Nat.mul_assoc k c6 (x * x * x), ← Nat.mul_assoc k c7 (x * x * u),
    ← Nat.mul_assoc k c8 (x * u * u), ← Nat.mul_assoc k c9 (u * u * u)]

private theorem poly_diff_identityA (m t k : Nat) (hk : k = 2 * m - 2 * t - 2)
    (hm2 : m + 2 ≤ 2 * t) (ht : t ≤ m - 2) :
    (2 * t - m + 2) * (2 * m - 2 * t - 1) * (2 * t - m - 1) +
      2 * t * (m + 1) * (2 * m - 2 * t - 2) +
      (6 * k * k * m + 4 * k * m + 3 * m) =
    (2 * t * (2 * m - 2 * t - 3) + (2 * m - 2 * t - 1) * (m - 2)) *
      (2 * m - 2 * t - 2) +
      (2 * k * k * k + 6 * k * k + 3 * k * m * m + k + m * m) := by
  have hk_ge : 2 ≤ k := by omega
  have hk_le : k + 4 ≤ m := by omega
  obtain ⟨j, hj⟩ : ∃ j : Nat, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d : Nat, m = k + 4 + d := ⟨m - k - 4, by omega⟩
  have h1 : 2 * t - m + 2 = 4 + 0 * j + 1 * d := by omega
  have h2 : 2 * m - 2 * t - 1 = 3 + 1 * j + 0 * d := by omega
  have h3 : 2 * t - m - 1 = 1 + 0 * j + 1 * d := by omega
  have h5 : 2 * m - 2 * t - 2 = 2 + 1 * j + 0 * d := by omega
  have h6 : 2 * m - 2 * t - 3 = 1 + 1 * j + 0 * d := by omega
  have h4 : 2 * t = 8 + 1 * j + 2 * d := by omega
  have h7 : m - 2 = 4 + 1 * j + 1 * d := by omega
  have hm_eq : m = 6 + 1 * j + 1 * d := by omega
  have hm1_eq : m + 1 = 7 + 1 * j + 1 * d := by omega
  have hk_eq : k = 2 + 1 * j + 0 * d := by omega
  have hk_cub : 2 * k * k * k = 2 * ((2 + 1 * j + 0 * d) * (2 + 1 * j + 0 * d) * (2 + 1 * j + 0 * d)) := by
    rw [hk_eq, Nat.mul_assoc 2, Nat.mul_assoc 2]
  have hkm2 : 3 * k * m * m = 3 * (((6 + 1 * j + 1 * d) * (6 + 1 * j + 1 * d)) * (2 + 1 * j + 0 * d)) := by
    rw [hk_eq, hm_eq]
    simp only [Nat.mul_assoc]
    rw [Nat.mul_comm (2 + 1 * j + 0 * d) ((6 + 1 * j + 1 * d) * (6 + 1 * j + 1 * d)),
      Nat.mul_assoc (6 + 1 * j + 1 * d) (6 + 1 * j + 1 * d) (2 + 1 * j + 0 * d)]
  have hk2m : 6 * k * k * m = 6 * (((2 + 1 * j + 0 * d) * (2 + 1 * j + 0 * d)) * (6 + 1 * j + 1 * d)) := by
    rw [hk_eq, hm_eq, Nat.mul_assoc 6, Nat.mul_assoc]
  have hk_sq : 6 * k * k = 6 * ((2 + 1 * j + 0 * d) * (2 + 1 * j + 0 * d)) := by
    rw [hk_eq, Nat.mul_assoc 6]
  have hm_sq : m * m = (6 + 1 * j + 1 * d) * (6 + 1 * j + 1 * d) := by rw [hm_eq]
  have hkm : 4 * k * m = 4 * ((2 + 1 * j + 0 * d) * (6 + 1 * j + 1 * d)) := by
    rw [hk_eq, hm_eq, Nat.mul_assoc 4]
  rw [hk_cub, hkm2, hk2m, hk_sq, hm_sq, hkm, hm1_eq, h1, h2, h3, h5, h6, h4, h7, hk_eq, hm_eq]
  rw [Nat.add_mul ((8 + 1 * j + 2 * d) * (1 + 1 * j + 0 * d))]
  simp only [lin2_mulA, quad2_mul_lin2A, mul_const_quad2A, mul_const_cub2A]
  omega

def polyDenseCheck (m t : Nat) : Bool :=
  decide (
    (2 * t - m + 2) * (2 * m - 2 * t - 1) * (2 * t - m - 1) +
      2 * t * (m + 1) * (2 * m - 2 * t - 2) <
    (2 * t * (2 * m - 2 * t - 3) + (2 * m - 2 * t - 1) * (m - 2)) *
      (2 * m - 2 * t - 2))

private theorem poly_dense_of_range_check (m t bnd : Nat) (ht : t < bnd)
    (hall : (List.range bnd).all (fun s => !decide (m + 2 ≤ 2 * s ∧ s ≤ m - 2) || polyDenseCheck m s) = true)
    (hle : ¬ 2 * t ≤ m + 1) (ht2 : t ≤ m - 2) :
    (2 * t - m + 2) * (2 * m - 2 * t - 1) * (2 * t - m - 1) +
      2 * t * (m + 1) * (2 * m - 2 * t - 2) <
    (2 * t * (2 * m - 2 * t - 3) + (2 * m - 2 * t - 1) * (m - 2)) *
      (2 * m - 2 * t - 2) := by
  have hmem := List.all_eq_true.mp hall t (List.mem_range.mpr ht)
  have hcond : decide (m + 2 ≤ 2 * t ∧ t ≤ m - 2) = true := decide_eq_true ⟨by omega, ht2⟩
  simp only [hcond, Bool.not_true, Bool.false_or, polyDenseCheck, decide_eq_true_eq] at hmem
  exact hmem

private theorem nat_mul_scale_3 (n x : Nat) : (n * n * n) * (x * x * x) = (n * x) * (n * x) * (n * x) := by
  have h2 : ∀ a : Nat, a * x * n = a * n * x := fun a => Nat.mul_right_comm a x n
  simp only [Nat.mul_assoc]; simp only [← Nat.mul_assoc]; simp only [h2]

private theorem scale2_sqA (n k : Nat) : (n * n) * (k * k) = (n * k) * (n * k) := by
  rw [Nat.mul_assoc n n (k * k), Nat.mul_left_comm n k k, ← Nat.mul_assoc n k (n * k)]

private theorem scale3_cubA (c n k : Nat) :
    (n * n * n) * (c * k * k * k) = c * ((n * k) * (n * k) * (n * k)) := by
  calc
    (n * n * n) * (c * k * k * k) = (n * n * n) * (c * (k * k * k)) := by simp only [Nat.mul_assoc]
    _ = c * ((n * n * n) * (k * k * k)) := Nat.mul_left_comm (n * n * n) c (k * k * k)
    _ = c * ((n * k) * (n * k) * (n * k)) := by rw [nat_mul_scale_3]

private theorem scale3_sqA (c n k : Nat) :
    (n * n * n) * (c * k * k) = (c * n) * ((n * k) * (n * k)) := by
  calc
    (n * n * n) * (c * k * k) = n * ((n * n) * (c * (k * k))) := by simp only [Nat.mul_assoc]
    _ = n * (c * ((n * n) * (k * k))) := by rw [Nat.mul_left_comm (n * n) c (k * k)]
    _ = (c * n) * ((n * k) * (n * k)) := by
      rw [scale2_sqA, ← Nat.mul_assoc n c ((n * k) * (n * k)), Nat.mul_comm n c]

private theorem scale3_kkmA (n k m : Nat) :
    (n * n * n) * (6 * k * k * m) = (6 * n) * (((n * k) * (n * k)) * m) := by
  calc
    (n * n * n) * (6 * k * k * m) = ((n * n * n) * (6 * k * k)) * m := by
      rw [← Nat.mul_assoc (n * n * n) (6 * k * k) m]
    _ = ((6 * n) * ((n * k) * (n * k))) * m := by rw [scale3_sqA 6 n k]
    _ = (6 * n) * (((n * k) * (n * k)) * m) := Nat.mul_assoc (6 * n) ((n * k) * (n * k)) m

private theorem scale3_kmmA (n k m : Nat) :
    (n * n * n) * (3 * k * m * m) = (3 * n * n) * ((m * m) * (n * k)) := by
  simp only [Nat.mul_assoc]
  rw [Nat.mul_left_comm n 3, Nat.mul_left_comm n 3,
    ← Nat.mul_assoc n 3, Nat.mul_comm n 3, Nat.mul_assoc 3 n,
    Nat.mul_comm k (m * m), Nat.mul_left_comm n (m * m) k, Nat.mul_assoc m m (n * k)]

private theorem scale3_kmA (c n k m : Nat) :
    (n * n * n) * (c * k * m) = (c * n * n) * (m * (n * k)) := by
  simp only [Nat.mul_assoc]
  rw [Nat.mul_left_comm n c, Nat.mul_left_comm n c,
    ← Nat.mul_assoc n c, Nat.mul_comm n c, Nat.mul_assoc c n,
    Nat.mul_comm k m, Nat.mul_left_comm n m k]

private theorem poly_positive_4_3_dense (m t : Nat) (hm73 : 73 ≤ m) (h3t : 3 * t ≤ 2 * m)
    (hle : ¬ 2 * t ≤ m + 1) (ht : t ≤ m - 2) :
    (2 * t - m + 2) * (2 * m - 2 * t - 1) * (2 * t - m - 1) +
      2 * t * (m + 1) * (2 * m - 2 * t - 2) <
    (2 * t * (2 * m - 2 * t - 3) + (2 * m - 2 * t - 1) * (m - 2)) *
      (2 * m - 2 * t - 2) := by
  by_cases hm73e : m = 73
  · subst hm73e
    exact poly_dense_of_range_check 73 t 49 (by omega) (by decide) hle ht
  · by_cases hm74e : m = 74
    · subst hm74e
      exact poly_dense_of_range_check 74 t 50 (by omega) (by decide) hle ht
    · have hm75 : 75 ≤ m := by omega
      let k := 2 * m - 2 * t - 2
      have hk_def : k = 2 * m - 2 * t - 2 := rfl
      have hid := poly_diff_identityA m t k hk_def (by omega) ht
      change (2 * t - m + 2) * (2 * m - 2 * t - 1) * (2 * t - m - 1) +
          2 * t * (m + 1) * k +
          (6 * k * k * m + 4 * k * m + 3 * m) =
          (2 * t * (2 * m - 2 * t - 3) + (2 * m - 2 * t - 1) * (m - 2)) * k +
          (2 * k * k * k + 6 * k * k + 3 * k * m * m + k + m * m) at hid
      suffices hgoal : 2 * k * k * k + 6 * k * k + 3 * k * m * m + k + m * m <
          6 * k * k * m + 4 * k * m + 3 * m by
        change _ < _; rw [← hk_def]; omega
      let u := 3 * k + 6 - 2 * m
      obtain ⟨x, hx⟩ : ∃ x : Nat, m = 75 + x := ⟨m - 75, by omega⟩
      have h3k : 3 * k = 144 + 2 * x + 1 * u := by omega
      have hx' : m = 75 + 1 * x + 0 * u := by omega
      suffices h27 : 27 * (2 * k * k * k + 6 * k * k + 3 * k * m * m + k + m * m) <
          27 * (6 * k * k * m + 4 * k * m + 3 * m) by omega
      have hc27 : 27 * (2 * k * k * k + 6 * k * k + 3 * k * m * m + k + m * m) =
          2 * ((3 * k) * (3 * k) * (3 * k)) + 18 * ((3 * k) * (3 * k)) +
          27 * ((m * m) * (3 * k)) + 9 * (3 * k) + 27 * (m * m) := by
        have a1 : 27 * (2 * k * k * k) = 2 * ((3 * k) * (3 * k) * (3 * k)) := scale3_cubA 2 3 k
        have a2 : 27 * (6 * k * k) = 18 * ((3 * k) * (3 * k)) := scale3_sqA 6 3 k
        have a3 : 27 * (3 * k * m * m) = 27 * ((m * m) * (3 * k)) := scale3_kmmA 3 k m
        omega
      have hr27 : 27 * (6 * k * k * m + 4 * k * m + 3 * m) =
          18 * (((3 * k) * (3 * k)) * m) + 36 * (m * (3 * k)) + 81 * m := by
        have b1 : 27 * (6 * k * k * m) = 18 * (((3 * k) * (3 * k)) * m) := scale3_kkmA 3 k m
        have b2 : 27 * (4 * k * m) = 36 * (m * (3 * k)) := scale3_kmA 4 3 k m
        omega
      rw [hc27, hr27, h3k, hx']
      simp only [lin2_mulA, quad2_mul_lin2A, mul_const_quad2A, mul_const_cub2A]
      have hud : 2 * (u * u * u) ≤ 2 * (3 * (x * u * u) + 234 * (u * u)) := by
        have hud1 : u * u * u ≤ u * u * (3 * x + 234) := Nat.mul_le_mul_left (u * u) (by omega)
        have hud2 : u * u * (3 * x + 234) = 3 * (x * u * u) + 234 * (u * u) := by
          rw [Nat.mul_add]
          have ha : u * u * (3 * x) = 3 * (x * u * u) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (u * u) 3, Nat.mul_assoc 3 (u * u) x,
              Nat.mul_comm (u * u) x, ← Nat.mul_assoc x u u]
          have hb : u * u * 234 = 234 * (u * u) := Nat.mul_comm (u * u) 234
          omega
        omega
      omega

private theorem poly_positive_20_13_dense (m t : Nat) (hm32 : 32 ≤ m) (h13 : 20 * t ≤ 13 * m)
    (hle : ¬ 2 * t ≤ m + 1) (ht : t ≤ m - 2) :
    (2 * t - m + 2) * (2 * m - 2 * t - 1) * (2 * t - m - 1) +
      2 * t * (m + 1) * (2 * m - 2 * t - 2) <
    (2 * t * (2 * m - 2 * t - 3) + (2 * m - 2 * t - 1) * (m - 2)) *
      (2 * m - 2 * t - 2) := by
  by_cases hm32e : m = 32
  · subst hm32e; exact poly_dense_of_range_check 32 t 21 (by omega) (by decide) hle ht
  · by_cases hm33e : m = 33
    · subst hm33e; exact poly_dense_of_range_check 33 t 22 (by omega) (by decide) hle ht
    · by_cases hm34e : m = 34
      · subst hm34e; exact poly_dense_of_range_check 34 t 23 (by omega) (by decide) hle ht
      · by_cases hm35e : m = 35
        · subst hm35e; exact poly_dense_of_range_check 35 t 23 (by omega) (by decide) hle ht
        · by_cases hm36e : m = 36
          · subst hm36e; exact poly_dense_of_range_check 36 t 24 (by omega) (by decide) hle ht
          · by_cases hm37e : m = 37
            · subst hm37e; exact poly_dense_of_range_check 37 t 25 (by omega) (by decide) hle ht
            · by_cases hm38e : m = 38
              · subst hm38e; exact poly_dense_of_range_check 38 t 25 (by omega) (by decide) hle ht
              · by_cases hm39e : m = 39
                · subst hm39e; exact poly_dense_of_range_check 39 t 26 (by omega) (by decide) hle ht
                · have hm40 : 40 ≤ m := by omega
                  let k := 2 * m - 2 * t - 2
                  have hk_def : k = 2 * m - 2 * t - 2 := rfl
                  have hid := poly_diff_identityA m t k hk_def (by omega) ht
                  change (2 * t - m + 2) * (2 * m - 2 * t - 1) * (2 * t - m - 1) +
                      2 * t * (m + 1) * k +
                      (6 * k * k * m + 4 * k * m + 3 * m) =
                      (2 * t * (2 * m - 2 * t - 3) + (2 * m - 2 * t - 1) * (m - 2)) * k +
                      (2 * k * k * k + 6 * k * k + 3 * k * m * m + k + m * m) at hid
                  suffices hgoal : 2 * k * k * k + 6 * k * k + 3 * k * m * m + k + m * m <
                      6 * k * k * m + 4 * k * m + 3 * m by
                    change _ < _; rw [← hk_def]; omega
                  let u := 10 * k + 20 - 7 * m
                  obtain ⟨x, hx⟩ : ∃ x : Nat, m = 40 + x := ⟨m - 40, by omega⟩
                  have h10k : 10 * k = 260 + 7 * x + 1 * u := by omega
                  have hx' : m = 40 + 1 * x + 0 * u := by omega
                  suffices h1000 : 1000 * (2 * k * k * k + 6 * k * k + 3 * k * m * m + k + m * m) <
                      1000 * (6 * k * k * m + 4 * k * m + 3 * m) by omega
                  have hc1000 : 1000 * (2 * k * k * k + 6 * k * k + 3 * k * m * m + k + m * m) =
                      2 * ((10 * k) * (10 * k) * (10 * k)) + 60 * ((10 * k) * (10 * k)) +
                      300 * ((m * m) * (10 * k)) + 100 * (10 * k) + 1000 * (m * m) := by
                    have a1 : 1000 * (2 * k * k * k) = 2 * ((10 * k) * (10 * k) * (10 * k)) := scale3_cubA 2 10 k
                    have a2 : 1000 * (6 * k * k) = 60 * ((10 * k) * (10 * k)) := scale3_sqA 6 10 k
                    have a3 : 1000 * (3 * k * m * m) = 300 * ((m * m) * (10 * k)) := scale3_kmmA 10 k m
                    omega
                  have hr1000 : 1000 * (6 * k * k * m + 4 * k * m + 3 * m) =
                      60 * (((10 * k) * (10 * k)) * m) + 400 * (m * (10 * k)) + 3000 * m := by
                    have b1 : 1000 * (6 * k * k * m) = 60 * (((10 * k) * (10 * k)) * m) := scale3_kkmA 10 k m
                    have b2 : 1000 * (4 * k * m) = 400 * (m * (10 * k)) := scale3_kmA 4 10 k m
                    omega
                  rw [hc1000, hr1000, h10k, hx']
                  simp only [lin2_mulA, quad2_mul_lin2A, mul_const_quad2A, mul_const_cub2A]
                  have hud : 2 * (u * u * u) ≤ 2 * (9 * (x * u * u) + 390 * (u * u)) := by
                    have hud1 : u * u * u ≤ u * u * (9 * x + 390) := Nat.mul_le_mul_left (u * u) (by omega)
                    have hud2 : u * u * (9 * x + 390) = 9 * (x * u * u) + 390 * (u * u) := by
                      rw [Nat.mul_add]
                      have ha : u * u * (9 * x) = 9 * (x * u * u) := by
                        rw [← Nat.mul_assoc, Nat.mul_comm (u * u) 9, Nat.mul_assoc 9 (u * u) x,
                          Nat.mul_comm (u * u) x, ← Nat.mul_assoc x u u]
                      have hb : u * u * 390 = 390 * (u * u) := Nat.mul_comm (u * u) 390
                      omega
                    omega
                  omega

private theorem poly_sparse_ge10 (m t : Nat) (hm10 : 10 ≤ m) (hle : 2 * t ≤ m + 1) :
    2 * t * (m + 1) < 2 * t * (2 * m - 2 * t - 3) + (2 * m - 2 * t - 1) * (m - 2) := by
  have h1 : 2 * t * (m - 4) ≤ 2 * t * (2 * m - 2 * t - 3) :=
    Nat.mul_le_mul_left (2 * t) (by omega)
  have h2 : (m - 2) * (m - 2) ≤ (2 * m - 2 * t - 1) * (m - 2) :=
    Nat.mul_le_mul_right (m - 2) (by omega)
  have h3 : 2 * t * (m + 1) = 2 * t * (m - 4) + 10 * t := by
    have hm1 : m + 1 = (m - 4) + 5 := by omega
    rw [hm1, Nat.mul_add]
    omega
  have h4 : 10 * t ≤ 5 * (m + 1) := by omega
  have h5 : 5 * (m + 1) < (m - 2) * (m - 2) := by
    have hm2 : m - 2 ≥ 8 := by omega
    have hsq : 8 * (m - 2) ≤ (m - 2) * (m - 2) := Nat.mul_le_mul_right (m - 2) hm2
    omega
  omega

/-- **Corollary C1d (`even_ultra_ib_linear_4_3`)**:
    In Ultra-Rigid Case Ib with `73 ≤ m` and `3 * t ≤ 2 * m` (`2 * t ≤ (4/3) * m`) and `t ≤ m - 2`,
    `P'` always admits an `(m - 1)`-stable matching. -/
theorem even_ultra_ib_linear_4_3 {m t : Nat} (hm73 : 73 ≤ m) (h3t : 3 * t ≤ 2 * m)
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
  apply even_ultra_ib_r2_zeroAsym_poly (by omega) ht _ P' hM1 hUH hpiv hCaseIb
  by_cases hle : 2 * t ≤ m + 1
  · simp only [hle, ↓reduceIte]
    exact poly_sparse_ge10 m t (by omega) hle
  · simp only [hle, ↓reduceIte]
    exact poly_positive_4_3_dense m t hm73 h3t hle ht

/-- **Corollary C1e (`even_ultra_ib_linear_13_20`)**:
    In Ultra-Rigid Case Ib with `32 ≤ m` and `20 * t ≤ 13 * m` (`2 * t ≤ 1.30 * m`) and `t ≤ m - 2`,
    `P'` always admits an `(m - 1)`-stable matching. -/
theorem even_ultra_ib_linear_13_20 {m t : Nat} (hm32 : 32 ≤ m) (h13 : 20 * t ≤ 13 * m)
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
  apply even_ultra_ib_r2_zeroAsym_poly (by omega) ht _ P' hM1 hUH hpiv hCaseIb
  by_cases hle : 2 * t ≤ m + 1
  · simp only [hle, ↓reduceIte]
    exact poly_sparse_ge10 m t (by omega) hle
  · simp only [hle, ↓reduceIte]
    exact poly_positive_20_13_dense m t hm32 h13 hle ht

/-! ### 3. Theorem D1: `B_u`-Sum & `t = m - 2` `e_H` Lower Bounds -/

private theorem sum_filter_map_eqA {α : Type} (l : List α) (p : α → Bool) (g : α → Nat) :
    ((l.filter p).map g).sum = (l.map (fun x => if p x then g x else 0)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    by_cases hp : p a = true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, List.sum_cons, ih]
    · have hf : p a = false := by cases h : p a <;> simp_all
      simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
      omega

private theorem sum_indA {α : Type} (l : List α) (p : α → Bool) :
    (l.map (fun x => if p x then 1 else 0)).sum = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x <;> simp [hx, ih] <;> omega

private theorem triple_sum_swap_leA {α β : Type} (L : List β) (A : List α)
    (q : β → α → α → Bool) (f : α → α → Nat)
    (hbound : ∀ a₁ ∈ A, ∀ a₂ ∈ A,
      (L.map (fun u => if q u a₁ a₂ then 1 else 0)).sum ≤ f a₁ a₂) :
    (L.map (fun u => (A.map (fun a₁ => (A.filter (fun a₂ => q u a₁ a₂)).length)).sum)).sum ≤
      (A.map (fun a₁ => (A.map (fun a₂ => f a₁ a₂)).sum)).sum := by
  have hL : (L.map (fun u => (A.map (fun a₁ => (A.filter (fun a₂ => q u a₁ a₂)).length)).sum)).sum =
      (A.map (fun a₁ => (A.map (fun a₂ =>
        (L.map (fun u => if q u a₁ a₂ then 1 else 0)).sum)).sum)).sum := by
    clear hbound
    induction L with
    | nil => simp [sum_map_constA]
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      have hu : (A.map (fun a₁ => (A.filter (fun a₂ => q u a₁ a₂)).length)).sum =
          (A.map (fun a₁ => (A.map (fun a₂ => if q u a₁ a₂ then 1 else 0)).sum)).sum := by
        congr 1; apply List.map_congr_left; intro a₁ _
        exact (sum_indA A (fun a₂ => q u a₁ a₂)).symm
      rw [hu, ← sum_map_addA]
      congr 1; apply List.map_congr_left; intro a₁ _
      rw [← sum_map_addA]
  rw [hL]
  apply sum_map_le_of_leA
  intro a₁ ha₁
  apply sum_map_le_of_leA
  intro a₂ ha₂
  exact hbound a₁ ha₁ a₂ ha₂

/-- **Theorem D1a (`even_Bu_sum_bound`)**:
    In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    summing Breakthrough B (`even_Bu_choose2_bound`) across all `u ∈ U₀` using pairwise disjointness
    of `A_u` and `B_u` (`even_Ua_card_le_one`) gives:
    **`∑_{u ∈ U₀} k_u * (k_u - 1) ≤ 2 * (∑_{u ∈ U₀} k_u + 2 * e_H + e_0)`**. -/
theorem even_Bu_sum_bound {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    let V1 := v1ListA t htV
    let U0 := u0ListA (m := m) t
    let ku (u : Fin (2 * m)) := (V1.filter (fun b => decide (P'.rank (m1Partner b) u ≤ m - 1))).length
    let eH := (V1.map (fun a => (V1.filter (fun b =>
      decide (a.val < b.val) &&
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length)).sum
    let e0 := (V1.map (fun a => (V1.filter (fun b =>
      decide (a.val < b.val) &&
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ m ≤ P'.rank a b ∧ m ≤ P'.rank b a))).length)).sum
    (U0.map (fun u => ku u * (ku u - 1))).sum ≤ 2 * ((U0.map ku).sum + 2 * eH + e0) := by
  intro htV V1 U0 ku eH e0
  let Au (u : Fin (2 * m)) := V1.filter (fun a => decide (P'.rank a u ≤ m - 1))
  let Bu (u : Fin (2 * m)) := V1.filter (fun b => decide (P'.rank (m1Partner b) u ≤ m - 1))
  let eH_AB (u : Fin (2 * m)) := ((Au u).map (fun a2 => ((Bu u).filter (fun b1 =>
    decide (b1 ≠ m1Partner a2 ∧ P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1))).length)).sum
  let e0_B (u : Fin (2 * m)) := ((Bu u).map (fun b1 => ((Bu u).filter (fun b2 =>
    decide (b1.val < b2.val ∧ m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1))).length)).sum
  have hper_u : ∀ u ∈ U0, ku u * (ku u - 1) ≤ 2 * (ku u + eH_AB u + e0_B u) := by
    intro u hu
    have hu_i := (mem_u0ListA u).mp hu
    exact even_Bu_choose2_bound hm ht P' hno hM1 hUH hpiv hCaseIb u hu_i.1 hu_i.2
  have hsum_per := sum_map_le_of_leA U0 (fun u => ku u * (ku u - 1))
    (fun u => 2 * (ku u + eH_AB u + e0_B u)) hper_u
  have hUa_le1 : ∀ a ∈ V1, (U0.filter (fun u => decide (P'.rank a u ≤ m - 1))).length ≤ 1 := by
    intro a ha
    have ha_lt := (mem_v1ListA htV a).mp ha
    have h1 := even_Ua_card_le_one hm ht P' hno hM1 hUH hpiv hCaseIb a ha_lt
    have hle : (U0.filter (fun u => decide (P'.rank a u ≤ m - 1))).length ≤
        ((List.finRange (2 * m)).filter (fun u => decide (2 * t ≤ u.val ∧ P'.rank a u ≤ m - 1))).length := by
      apply list_nodup_length_le (nodup_u0ListA.filter _)
      intro u hu
      have hu' := List.mem_filter.mp hu
      have hu_i := (mem_u0ListA u).mp hu'.1
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨List.mem_finRange u, hu_i.1, decide_eq_true_eq.mp hu'.2⟩
    omega
  have hsum_ind : ∀ (l : List (Fin (2 * m))) (p : Fin (2 * m) → Bool),
      (l.map (fun x => if p x then 1 else 0)).sum = (l.filter p).length :=
    fun l p => sum_indA l p
  have heH_AB_le : (U0.map eH_AB).sum ≤ 2 * eH := by
    have hrew : ∀ u, eH_AB u = (V1.map (fun a2 => (V1.filter (fun b1 =>
        decide (P'.rank a2 u ≤ m - 1 ∧ P'.rank (m1Partner b1) u ≤ m - 1 ∧
          b1 ≠ m1Partner a2 ∧ P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1))).length)).sum := by
      intro u
      dsimp only [eH_AB, Au, Bu]
      rw [sum_filter_map_eqA]
      congr 1; apply List.map_congr_left; intro a2 _
      by_cases hpa : decide (P'.rank a2 u ≤ m - 1) = true
      · simp only [hpa, ↓reduceIte]
        apply nodup_length_eq_of_mem_iffA (((nodup_v1ListA htV).filter _).filter _) ((nodup_v1ListA htV).filter _)
        intro b1
        simp only [List.mem_filter, decide_eq_true_eq] at hpa ⊢
        exact ⟨fun ⟨⟨hb1, hm1⟩, h3, h4, h5⟩ => ⟨hb1, hpa, hm1, h3, h4, h5⟩,
          fun ⟨hb1, _, hm1, h3, h4, h5⟩ => ⟨⟨hb1, hm1⟩, h3, h4, h5⟩⟩
      · have hf : decide (P'.rank a2 u ≤ m - 1) = false := by cases h : decide (P'.rank a2 u ≤ m - 1) <;> simp_all
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        symm; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro b1 _ hdec
        simp only [decide_eq_true_eq] at hdec
        simp [hdec.1] at hf
    have h_eq : (U0.map eH_AB).sum = (U0.map (fun u => (V1.map (fun a2 => (V1.filter (fun b1 =>
        decide (P'.rank a2 u ≤ m - 1 ∧ P'.rank (m1Partner b1) u ≤ m - 1 ∧
          b1 ≠ m1Partner a2 ∧ P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1))).length)).sum)).sum := by
      congr 1; exact List.map_congr_left (fun u _ => hrew u)
    rw [h_eq]
    let fH (a2 b1 : Fin (2 * m)) : Nat :=
      if decide (b1 ≠ a2 ∧ b1 ≠ m1Partner a2 ∧ P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1)
      then 1 else 0
    have hswap := triple_sum_swap_leA U0 V1
      (fun u a2 b1 => decide (P'.rank a2 u ≤ m - 1 ∧ P'.rank (m1Partner b1) u ≤ m - 1 ∧
        b1 ≠ m1Partner a2 ∧ P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1))
      fH (fun a2 ha2 b1 _ => by
        by_cases hcond : b1 ≠ a2 ∧ b1 ≠ m1Partner a2 ∧ P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1
        · have hf1 : fH a2 b1 = 1 := by simp [fH, hcond]
          rw [hf1]
          have hle1 : (U0.map (fun u => if decide (P'.rank a2 u ≤ m - 1 ∧ P'.rank (m1Partner b1) u ≤ m - 1 ∧
              b1 ≠ m1Partner a2 ∧ P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1) then 1 else 0)).sum ≤
              (U0.filter (fun u => decide (P'.rank a2 u ≤ m - 1))).length := by
            rw [hsum_ind]
            apply list_nodup_length_le (nodup_u0ListA.filter _)
            intro u hu
            rw [List.mem_filter, decide_eq_true_eq] at hu ⊢
            exact ⟨hu.1, hu.2.1⟩
          exact Nat.le_trans hle1 (hUa_le1 a2 ha2)
        · have hf0 : fH a2 b1 = 0 := by simp [fH, hcond]
          rw [hf0]
          have hzero : (U0.map (fun u => if decide (P'.rank a2 u ≤ m - 1 ∧ P'.rank (m1Partner b1) u ≤ m - 1 ∧
              b1 ≠ m1Partner a2 ∧ P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1) then 1 else 0)).sum = 0 := by
            have hall : ∀ u ∈ U0, (if decide (P'.rank a2 u ≤ m - 1 ∧ P'.rank (m1Partner b1) u ≤ m - 1 ∧
                b1 ≠ m1Partner a2 ∧ P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1) then 1 else 0) = 0 := by
              intro u _
              split
              · next ht' =>
                exfalso
                have ht'' := decide_eq_true_eq.mp ht'
                have hne : b1 ≠ a2 := fun heq => by
                  have hbad := ht''.2.2.2.1
                  rw [heq, P'.valid.1] at hbad
                  omega
                exact hcond ⟨hne, ht''.2.2⟩
              · rfl
            rw [List.map_congr_left hall, sum_map_constA, Nat.mul_zero]
          omega)
    have h2eH : (V1.map (fun a2 => (V1.map (fun b1 => fH a2 b1)).sum)).sum = 2 * eH := by
      have hmap : (V1.map (fun a2 => (V1.map (fun b1 => fH a2 b1)).sum)).sum =
          (V1.map (fun a2 => (V1.filter (fun b1 =>
            decide (b1 ≠ a2 ∧ b1 ≠ m1Partner a2 ∧ P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1))).length)).sum := by
        congr 1; apply List.map_congr_left; intro a2 _
        exact hsum_ind V1 (fun b1 => decide (b1 ≠ a2 ∧ b1 ≠ m1Partner a2 ∧ P'.rank a2 b1 ≤ m - 1 ∧ P'.rank b1 a2 ≤ m - 1))
      rw [hmap]
      symm
      apply double_sum_lt_of_symmA V1 (nodup_v1ListA htV)
        (fun a b => decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))
      · intro a _ b _
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1.symm, fun h => h2 (by rw [h, m1Partner_involution]), h4, h3⟩
        · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1.symm, fun h => h2 (by rw [h, m1Partner_involution]), h4, h3⟩
      · intro a _; simp
    exact Nat.le_trans hswap (Nat.le_of_eq h2eH)
  have he0_B_le : (U0.map e0_B).sum ≤ e0 := by
    have hrew : ∀ u, e0_B u = (V1.map (fun b1 => (V1.filter (fun b2 =>
        decide (P'.rank (m1Partner b1) u ≤ m - 1 ∧ P'.rank (m1Partner b2) u ≤ m - 1 ∧
          b1.val < b2.val ∧ m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1))).length)).sum := by
      intro u
      dsimp only [e0_B, Bu]
      rw [sum_filter_map_eqA]
      congr 1; apply List.map_congr_left; intro b1 _
      by_cases hpa : decide (P'.rank (m1Partner b1) u ≤ m - 1) = true
      · simp only [hpa, ↓reduceIte]
        apply nodup_length_eq_of_mem_iffA (((nodup_v1ListA htV).filter _).filter _) ((nodup_v1ListA htV).filter _)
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
    have hswap := triple_sum_swap_leA U0 V1
      (fun u b1 b2 => decide (P'.rank (m1Partner b1) u ≤ m - 1 ∧ P'.rank (m1Partner b2) u ≤ m - 1 ∧
        b1.val < b2.val ∧ m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1))
      f0 (fun b1 hb1 b2 _ => by
        have hb1_lt := (mem_v1ListA htV b1).mp hb1
        have hm1_V1 : m1Partner b1 ∈ V1 := (mem_v1ListA htV _).mpr (m1Partner_lt hb1_lt)
        by_cases hcond : b1.val < b2.val ∧ b2 ≠ b1 ∧ b2 ≠ m1Partner b1 ∧ m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1
        · have hf1 : f0 b1 b2 = 1 := by simp [f0, hcond]
          rw [hf1]
          have hle1 : (U0.map (fun u => if decide (P'.rank (m1Partner b1) u ≤ m - 1 ∧
              P'.rank (m1Partner b2) u ≤ m - 1 ∧ b1.val < b2.val ∧ m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1)
              then 1 else 0)).sum ≤
              (U0.filter (fun u => decide (P'.rank (m1Partner b1) u ≤ m - 1))).length := by
            rw [hsum_ind]
            apply list_nodup_length_le (nodup_u0ListA.filter _)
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
                  have hm1p := m1Partner_pair_ranksA (by omega) P' hM1 hb1_lt
                  rw [heq] at ht''
                  omega
                exact hcond ⟨ht''.2.2.1, hne, hne_m, ht''.2.2.2⟩
              · rfl
            rw [List.map_congr_left hall, sum_map_constA, Nat.mul_zero]
          omega)
    have he0_eq : (V1.map (fun b1 => (V1.map (fun b2 => f0 b1 b2)).sum)).sum = e0 := by
      congr 1; apply List.map_congr_left; intro b1 _
      have hev := hsum_ind V1 (fun b2 => decide (b1.val < b2.val ∧ b2 ≠ b1 ∧ b2 ≠ m1Partner b1 ∧
        m ≤ P'.rank b1 b2 ∧ m ≤ P'.rank b2 b1))
      dsimp only [f0]
      rw [hev]
      apply nodup_length_eq_of_mem_iffA ((nodup_v1ListA htV).filter _) ((nodup_v1ListA htV).filter _)
      intro b2
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    exact Nat.le_trans hswap (Nat.le_of_eq he0_eq)
  have h2sum : (U0.map (fun u => 2 * (ku u + eH_AB u + e0_B u))).sum =
      2 * ((U0.map ku).sum + (U0.map eH_AB).sum + (U0.map e0_B).sum) := by
    have hm2 : ∀ (l : List (Fin (2 * m))) (g : Fin (2 * m) → Nat),
        (l.map (fun u => 2 * g u)).sum = 2 * (l.map g).sum := by
      intro l g
      induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
    rw [hm2 U0 (fun u => ku u + eH_AB u + e0_B u), sum_map_addA, sum_map_addA]
  dsimp only [eH_AB, e0_B, ku] at hsum_per heH_AB_le he0_B_le h2sum ⊢
  omega

private theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · obtain ⟨d, rfl⟩ : ∃ d : Nat, b = a + d := ⟨b - a, by omega⟩
    have hda : d * a = a * d := Nat.mul_comm d a
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  · obtain ⟨d, rfl⟩ : ∃ d : Nat, a = b + d := ⟨a - b, by omega⟩
    have hdb : d * b = b * d := Nat.mul_comm d b
    simp only [Nat.mul_add, Nat.add_mul]
    omega

private theorem cauchy_schwarz_3 (k0 k1 k2 : Nat) :
    (k0 + k1 + k2) * (k0 + k1 + k2) ≤
      3 * (k0 * (k0 - 1) + k1 * (k1 - 1) + k2 * (k2 - 1)) + 3 * (k0 + k1 + k2) := by
  have hkk : ∀ x : Nat, x * x = x * (x - 1) + x := by
    intro x
    cases x with | zero => simp | succ n => simp [Nat.mul_succ]
  have h01 := two_mul_le_sq_add_sq k0 k1
  have h12 := two_mul_le_sq_add_sq k1 k2
  have h20 := two_mul_le_sq_add_sq k2 k0
  have hsq : (k0 + k1 + k2) * (k0 + k1 + k2) =
      k0 * k0 + k1 * k1 + k2 * k2 + 2 * (k0 * k1) + 2 * (k1 * k2) + 2 * (k2 * k0) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm k1 k0, Nat.mul_comm k2 k1, Nat.mul_comm k0 k2]
    omega
  have hk0 := hkk k0
  have hk1 := hkk k1
  have hk2 := hkk k2
  omega

/-- **Theorem D1b (`even_t_m_sub_2_K_sq_bound`)**:
    At `t = m - 2` (`3 ≤ m`), in any Ultra-Rigid Case Ib counterexample (`¬ admitsKStable P' (m - 1)`),
    letting `K := ∑_{u ∈ U₀} k_u` and `e_H` be the number of `H_{m-1}`-edges in `V₁ \ M₁`:
    **`K * K + 12 * (m - 2) ≤ 15 * K + 18 * e_H`**. -/
theorem even_t_m_sub_2_K_sq_bound {m t : Nat} (hm : 3 ≤ m) (ht_eq : t = m - 2)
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
    let V1 := v1ListA t htV
    let U0 := u0ListA (m := m) t
    let ku (u : Fin (2 * m)) := (V1.filter (fun b => decide (P'.rank (m1Partner b) u ≤ m - 1))).length
    let K := (U0.map ku).sum
    let eH := (V1.map (fun a => (V1.filter (fun b =>
      decide (a.val < b.val) &&
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length)).sum
    K * K + 12 * (m - 2) ≤ 15 * K + 18 * eH := by
  intro htV V1 U0 ku K eH
  have ht : t ≤ m - 2 := by omega
  have hsum := even_Bu_sum_bound hm ht P' hno hM1 hUH hpiv hCaseIb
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
      have ha_lt := (mem_v1ListA htV a).mp ha
      have hnz := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb a ha_lt
      apply nodup_length_eq_of_mem_iffA ((List.nodup_finRange _).filter _) (nodup_u0ListA.filter _)
      intro u
      simp only [List.mem_filter, List.mem_finRange, true_and, mem_u0ListA, decide_eq_true_eq]
      constructor
      · rintro ⟨hu1, hu2⟩
        have hne_z : u.val ≠ 2 * m - 1 := fun h => by
          have hue : u = ⟨2 * m - 1, by omega⟩ := Fin.ext h
          rw [hue] at hu2
          omega
        exact ⟨⟨hu1, by omega⟩, hu2⟩
      · rintro ⟨⟨hu1, _⟩, hu2⟩
        exact ⟨hu1, hu2⟩
    have hbij : K = (U0.map (fun u => (V1.filter (fun a => decide (P'.rank a u ≤ m - 1))).length)).sum := by
      dsimp only [K, ku]
      congr 1; apply List.map_congr_left; intro u _
      have h1 : (V1.filter (fun b => decide (P'.rank (m1Partner b) u ≤ m - 1))).length =
          ((V1.filter (fun a => decide (P'.rank a u ≤ m - 1))).map m1Partner).length := by
        apply nodup_length_eq_of_mem_iffA ((nodup_v1ListA htV).filter _)
        · exact nodup_map_onA ((nodup_v1ListA htV).filter _) (fun a _ b _ hab => by
            have := congrArg m1Partner hab; rwa [m1Partner_involution a, m1Partner_involution b] at this)
        · intro x
          rw [List.mem_filter, List.mem_map, decide_eq_true_eq]
          constructor
          · rintro ⟨hx, hr⟩
            have hx_lt := (mem_v1ListA htV x).mp hx
            refine ⟨m1Partner x, ?_, m1Partner_involution x⟩
            rw [List.mem_filter, decide_eq_true_eq]
            exact ⟨(mem_v1ListA htV _).mpr (m1Partner_lt hx_lt), hr⟩
          · rintro ⟨a, ha, rfl⟩
            rw [List.mem_filter, decide_eq_true_eq] at ha
            have ha_lt := (mem_v1ListA htV a).mp ha.1
            exact ⟨(mem_v1ListA htV _).mpr (m1Partner_lt ha_lt), by rw [m1Partner_involution a]; exact ha.2⟩
      rw [h1, List.length_map]
    rw [hbij, sum_map_countP_swapA U0 V1 (fun u a => decide (P'.rank a u ≤ m - 1))]
    rw [List.map_congr_left hUa_U0]
  have hid_K : eH + K = e0 + 2 * (m - 2) := by
    have hm1 : 2 * t * (m - t - 1) = 2 * (m - 2) := by
      have : m - t - 1 = 1 := by omega
      rw [this, Nat.mul_one, ht_eq]
    have heq : eH + (V1.map (fun a => (Ua a).length)).sum = e0 + 2 * t * (m - t - 1) := hid
    omega
  have hU0_len : U0.length = 3 := by
    dsimp only [U0]; rw [length_u0ListA (by omega) (by omega)]; omega
  have hcs : K * K ≤ 3 * (U0.map (fun u => ku u * (ku u - 1))).sum + 3 * K := by
    have hmatch : ∃ u0 u1 u2, U0 = [u0, u1, u2] := by
      match hU : U0 with
      | [u0, u1, u2] => exact ⟨u0, u1, u2, rfl⟩
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hU0_len
    obtain ⟨u0, u1, u2, hU_eq⟩ := hmatch
    have hK3 : K = ku u0 + ku u1 + ku u2 := by
      dsimp only [K]; rw [hU_eq]; simp; omega
    have hS3 : (U0.map (fun u => ku u * (ku u - 1))).sum =
        ku u0 * (ku u0 - 1) + ku u1 * (ku u1 - 1) + ku u2 * (ku u2 - 1) := by
      rw [hU_eq]; simp; omega
    rw [hK3, hS3]
    exact cauchy_schwarz_3 (ku u0) (ku u1) (ku u2)
  change (U0.map (fun u => ku u * (ku u - 1))).sum ≤ 2 * (K + 2 * eH + e0) at hsum
  omega

private theorem t_m_sub_2_quadratic_aux (m eH e0 K : Nat) (_hm : 7 ≤ m)
    (hid : eH + K = e0 + 2 * (m - 2)) (hK_sq : K * K + 12 * (m - 2) ≤ 15 * K + 18 * eH)
    (hx8 : 8 ≤ 2 * m - 4 - eH) :
    (2 * m - 4 - eH) * (2 * m - 4 - eH) + 3 * (2 * m - 4 - eH) ≤ 24 * (m - 2) := by
  let x := 2 * m - 4 - eH
  change x * x + 3 * x ≤ 24 * (m - 2)
  have heH_le : eH ≤ 2 * m - 4 := by omega
  have hx_le_K : x ≤ K := by omega
  obtain ⟨d, hd⟩ : ∃ d : Nat, K = x + d := ⟨K - x, by omega⟩
  have h2x : 15 ≤ 2 * x := by omega
  have h15d : 15 * d ≤ 2 * x * d := Nat.mul_le_mul_right d h2x
  have hKx : x * x + 15 * d ≤ K * K := by
    rw [hd]
    simp only [Nat.mul_add, Nat.add_mul]
    have hx_d : d * x = x * d := Nat.mul_comm d x
    have h2xd : 2 * x * d = x * d + x * d := by rw [Nat.mul_assoc, Nat.two_mul]
    omega
  have h18 : 18 * eH + 18 * x = 36 * (m - 2) := by
    have : eH + x = 2 * (m - 2) := by omega
    omega
  have hK15 : x * x + 15 * K ≤ K * K + 15 * x := by
    calc
      x * x + 15 * K = (x * x + 15 * d) + 15 * x := by rw [hd, Nat.mul_add]; omega
      _ ≤ K * K + 15 * x := Nat.add_le_add_right hKx (15 * x)
  omega

/-- **Theorem D1c (`even_t_m_sub_2_eH_sqrt_bound`)**:
    At `t = m - 2` (`7 ≤ m`), in any Ultra-Rigid Case Ib counterexample (`¬ admitsKStable P' (m - 1)`),
    `x := 2 * m - 4 - e_H` satisfies:
    1. `8 ≤ x → x * x + 3 * x ≤ 24 * (m - 2)`
    2. `(2 * m - 3 - e_H) * (2 * m - 3 - e_H) ≤ 24 * (m - 2)` (hence `e_H > 2m - 4 - √(24(m-2))`). -/
theorem even_t_m_sub_2_eH_sqrt_bound {m t : Nat} (hm : 7 ≤ m) (ht_eq : t = m - 2)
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
    let V1 := v1ListA t htV
    let eH := (V1.map (fun a => (V1.filter (fun b =>
      decide (a.val < b.val) &&
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length)).sum
    (8 ≤ 2 * m - 4 - eH →
      (2 * m - 4 - eH) * (2 * m - 4 - eH) + 3 * (2 * m - 4 - eH) ≤ 24 * (m - 2)) ∧
    (2 * m - 3 - eH) * (2 * m - 3 - eH) ≤ 24 * (m - 2) := by
  intro htV V1 eH
  have ht : t ≤ m - 2 := by omega
  let U0 := u0ListA (m := m) t
  let ku (u : Fin (2 * m)) := (V1.filter (fun b => decide (P'.rank (m1Partner b) u ≤ m - 1))).length
  let K := (U0.map ku).sum
  let e0 := (V1.map (fun a => (V1.filter (fun b =>
    decide (a.val < b.val) &&
    decide (b ≠ a ∧ b ≠ m1Partner a ∧ m ≤ P'.rank a b ∧ m ≤ P'.rank b a))).length)).sum
  have hK_sq := even_t_m_sub_2_K_sq_bound (by omega) ht_eq P' hno hM1 hUH hpiv hCaseIb
  dsimp only at hK_sq
  have hid := even_master_edge_identity (by omega : 3 ≤ m) ht P' hM1
  dsimp only at hid
  let Ua (a : Fin (2 * m)) :=
    (List.finRange (2 * m)).filter (fun u => decide (2 * t ≤ u.val ∧ P'.rank a u ≤ m - 1))
  have hK_eq_Ua : K = (V1.map (fun a => (Ua a).length)).sum := by
    have hUa_U0 : ∀ a ∈ V1, (Ua a).length = (U0.filter (fun u => decide (P'.rank a u ≤ m - 1))).length := by
      intro a ha
      have ha_lt := (mem_v1ListA htV a).mp ha
      have hnz := even_no_zin (by omega) ht P' hno hM1 hUH hpiv hCaseIb a ha_lt
      apply nodup_length_eq_of_mem_iffA ((List.nodup_finRange _).filter _) (nodup_u0ListA.filter _)
      intro u
      simp only [List.mem_filter, List.mem_finRange, true_and, mem_u0ListA, decide_eq_true_eq]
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
        apply nodup_length_eq_of_mem_iffA ((nodup_v1ListA htV).filter _)
        · exact nodup_map_onA ((nodup_v1ListA htV).filter _) (fun a _ b _ hab => by
            have := congrArg m1Partner hab; rwa [m1Partner_involution a, m1Partner_involution b] at this)
        · intro x
          rw [List.mem_filter, List.mem_map, decide_eq_true_eq]
          constructor
          · rintro ⟨hx, hr⟩
            have hx_lt := (mem_v1ListA htV x).mp hx
            refine ⟨m1Partner x, ?_, m1Partner_involution x⟩
            rw [List.mem_filter, decide_eq_true_eq]
            exact ⟨(mem_v1ListA htV _).mpr (m1Partner_lt hx_lt), hr⟩
          · rintro ⟨a, ha, rfl⟩
            rw [List.mem_filter, decide_eq_true_eq] at ha
            have ha_lt := (mem_v1ListA htV a).mp ha.1
            exact ⟨(mem_v1ListA htV _).mpr (m1Partner_lt ha_lt), by rw [m1Partner_involution a]; exact ha.2⟩
      rw [h1, List.length_map]
    rw [hbij, sum_map_countP_swapA U0 V1 (fun u a => decide (P'.rank a u ≤ m - 1))]
    rw [List.map_congr_left hUa_U0]
  have hid_K : eH + K = e0 + 2 * (m - 2) := by
    have hm1 : 2 * t * (m - t - 1) = 2 * (m - 2) := by
      have : m - t - 1 = 1 := by omega
      rw [this, Nat.mul_one, ht_eq]
    have heq : eH + (V1.map (fun a => (Ua a).length)).sum = e0 + 2 * t * (m - t - 1) := hid
    omega
  refine ⟨fun hx8 => t_m_sub_2_quadratic_aux m eH e0 K hm hid_K hK_sq hx8, ?_⟩
  by_cases heH_ge : 2 * m - 4 ≤ eH
  · have h3 : 2 * m - 3 - eH ≤ 1 := by omega
    have hsq : (2 * m - 3 - eH) * (2 * m - 3 - eH) ≤ 1 := Nat.mul_le_mul h3 h3
    omega
  · by_cases hx8 : 8 ≤ 2 * m - 4 - eH
    · have hq := t_m_sub_2_quadratic_aux m eH e0 K hm hid_K hK_sq hx8
      have he : 2 * m - 3 - eH = (2 * m - 4 - eH) + 1 := by omega
      rw [he]
      have h1 : ((2 * m - 4 - eH) + 1) * ((2 * m - 4 - eH) + 1) =
          (2 * m - 4 - eH) * (2 * m - 4 - eH) + 2 * (2 * m - 4 - eH) + 1 := by
        simp only [Nat.mul_add, Nat.add_mul]; omega
      omega
    · have hle8 : 2 * m - 3 - eH ≤ 8 := by omega
      have hsq : (2 * m - 3 - eH) * (2 * m - 3 - eH) ≤ 64 := Nat.mul_le_mul hle8 hle8
      omega

/-- **Corollary D1d (`even_t_m_sub_2_eH_pos`)**:
    At `t = m - 2` (`7 ≤ m`), in any Ultra-Rigid Case Ib counterexample (`¬ admitsKStable P' (m - 1)`),
    **`1 ≤ e_H`** (completely eliminating the `e_H = 0` regime for all `N ≥ 14`, `t = m - 2`). -/
theorem even_t_m_sub_2_eH_pos {m t : Nat} (hm : 7 ≤ m) (ht_eq : t = m - 2)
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
    let V1 := v1ListA t htV
    1 ≤ (V1.map (fun a => (V1.filter (fun b =>
      decide (a.val < b.val) &&
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length)).sum := by
  intro htV V1
  have hbd := (even_t_m_sub_2_eH_sqrt_bound hm ht_eq P' hno hM1 hUH hpiv hCaseIb).1
  apply Classical.byContradiction
  intro hlt
  let eH := (V1.map (fun a => (V1.filter (fun b =>
      decide (a.val < b.val) &&
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length)).sum
  change ¬ (1 ≤ eH) at hlt
  have he0 : eH = 0 := by omega
  change (8 ≤ 2 * m - 4 - eH →
      (2 * m - 4 - eH) * (2 * m - 4 - eH) + 3 * (2 * m - 4 - eH) ≤ 24 * (m - 2)) at hbd
  rw [he0] at hbd
  have h1 := hbd (by omega)
  obtain ⟨u, rfl⟩ : ∃ u : Nat, m = 7 + u := ⟨m - 7, by omega⟩
  have hsq : 2 * (7 + u) - 4 - 0 = 10 + 2 * u := by omega
  rw [hsq] at h1
  simp only [Nat.mul_add, Nat.add_mul] at h1
  omega

/-- **Corollary D1e (`even_t_m_sub_2_eH_ge_of_small`)**:
    Explicit small-`m` sharpenings at `t = m - 2`: `2 ≤ e_H` for `m ≥ 8`, `3 ≤ e_H` for `m ≥ 9`,
    and `4 ≤ e_H` for `m ≥ 10`. -/
theorem even_t_m_sub_2_eH_ge_of_small {m t b : Nat} (hm : 7 ≤ m) (ht_eq : t = m - 2)
    (hb : (b = 1 ∧ 7 ≤ m) ∨ (b = 2 ∧ 8 ≤ m) ∨ (b = 3 ∧ 9 ≤ m) ∨ (b = 4 ∧ 10 ≤ m))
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
    let V1 := v1ListA t htV
    b ≤ (V1.map (fun a => (V1.filter (fun b' =>
      decide (a.val < b'.val) &&
      decide (b' ≠ a ∧ b' ≠ m1Partner a ∧ P'.rank a b' ≤ m - 1 ∧ P'.rank b' a ≤ m - 1))).length)).sum := by
  intro htV V1
  have hbd := (even_t_m_sub_2_eH_sqrt_bound hm ht_eq P' hno hM1 hUH hpiv hCaseIb).1
  let eH := (V1.map (fun a => (V1.filter (fun b' =>
      decide (a.val < b'.val) &&
      decide (b' ≠ a ∧ b' ≠ m1Partner a ∧ P'.rank a b' ≤ m - 1 ∧ P'.rank b' a ≤ m - 1))).length)).sum
  change (8 ≤ 2 * m - 4 - eH →
      (2 * m - 4 - eH) * (2 * m - 4 - eH) + 3 * (2 * m - 4 - eH) ≤ 24 * (m - 2)) at hbd
  change b ≤ eH
  apply Classical.byContradiction
  intro hlt
  have hq : (2 * m - 4 - eH) * (2 * m - 4 - eH) + 3 * (2 * m - 4 - eH) ≤ 24 * (m - 2) :=
    hbd (by omega)
  have hge_x : 2 * m - 3 - b ≤ 2 * m - 4 - eH := by omega
  have hsq : (2 * m - 3 - b) * (2 * m - 3 - b) + 3 * (2 * m - 3 - b) ≤ 24 * (m - 2) := by
    have hm1 := Nat.mul_le_mul hge_x hge_x
    omega
  have hm_bd : b + 6 ≤ m := by
    rcases hb with ⟨rfl, hm7⟩ | ⟨rfl, hm8⟩ | ⟨rfl, hm9⟩ | ⟨rfl, hm10⟩ <;> omega
  obtain ⟨u, rfl⟩ : ∃ u : Nat, m = (b + 6) + u := ⟨m - (b + 6), by omega⟩
  rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
  · simp only [show ∀ k : Nat, 2 * ((k + 6) + u) - 3 - k = (k + 9) + 2 * u from fun _ => by omega,
      show ∀ k : Nat, (k + 6) + u - 2 = (k + 4) + u from fun _ => by omega] at hsq
    simp only [Nat.mul_add, Nat.add_mul] at hsq
    omega

end StableRoommates



