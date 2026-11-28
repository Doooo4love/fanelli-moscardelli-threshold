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

/-!
# Problem 2 Round 5 Bridge: Dual-Sided Rank-Slot, Arbitrary-`r` `0-Asym` Shattering,
# `r ≤ 3` `S₁₁` Degree Bound, Tail-Slot Conservation, and Cross-Component `1-Asym`

Formalizes in Lean 4 core (`Init` only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`):
1. **`even_dual_sided_rank_slot`**:
   For every `v ∈ V₁` with `d_N(v) ≥ 1`, `d_N(v) ≤ m - 1` and there exists `u₀ ∈ U₀(v)` such that
   `P'.rank v u₀ ≤ 2 * m - d_N(v)`, and the closer of `{z, u₀}` to the front of `v`'s list satisfies
   `≤ 2 * m - 1 - d_N(v)`.
2. **`even_zeroAsym_reach_bound` & `even_zeroAsym_reach_closed_H`**:
   - Any `Nodup` list `R` of `0-Asym` alternating-path targets from `v₁` (`d_N(v₁) ≥ 2`) satisfies
     `R.length ≤ m + 1 - d_N(v₁)`.
   - If neither `v'` nor `m1Partner v'` is `0-Asym`-reachable from `v₁`, then `v'` has no `H_{m-1}` edge
     to any `0-Asym`-reachable vertex `w`.
3. **`even_cross_1asym_oriA_5pair_kill` & `even_cross_1asym_oriB_4pair_kill`**:
   On any `M₁`-closed, `H_{m-1}`-disconnected split `S₁ ⊔ S₂ = V₁`, concatenating a `0-Asym` path
   `v₁ ⋯ w*` in `S₁` with a `0-Asym` path `x ⋯ w_r` in `S₂` via `admitsKStable_of_oneAsym_altPath_multicycle`:
   - **Orientation A (`q* = x, p* = w*`)** auto-kills all 5 pairs `{u₀, w_r}, {u₀, x}, {v₁, z}, {x, z}, {v₁, x}`,
     leaving only `{v₁, w_r}` or `{x, w_r}`;
   - **Orientation B (`q* = w*, p* = x`)** auto-kills all 4 pairs `{u₀, w_r}, {u₀, w*}, {v₁, z}, {w*, z}`,
     leaving only `{v₁, w*}`, `{v₁, w_r}`, or `{w*, w_r}`.
4. **`even_r3_S11_bound` (`r ≤ 3` `0-Asym` `S₁₁` Degree Bound)**:
   For `v ∈ D` (`d_N(v) ≥ 2`, `b = m1Partner v`), `a ∈ S₁₁` (`d_N(a) ≤ 1 ∧ d_N(m1Partner a) ≤ 1`),
   if `{a, b} ∈ H_{m-1}`, then `deg_H(m1Partner a) ≤ m + 2 - d_N(v)` (and `≤ m + 1 - d_N(v)` when
   `{m1Partner a, b} ∉ H_{m-1}`, e.g. when `m1Partner a` has no `H_{m-1}` edges to `B`).
5. **`even_dual_u0_nonH_slot` & `even_tail_slot_identity`**:
   - Per-vertex `U₀(x) ∪ N⁻_{nonH}(x)` slot bound (`≤ 2 * m - d_N(x) - d_in(x)`),
   - Exact global tail-slot conservation `∑_{x ∈ V₁} (d_N(x) + d_in(x) + deg_H(x)) + K = 2t(m-1) + (2m-2t-1)(m-2)`.
6. **`even_cross_bridge_pigeonhole` & `even_cross_bridge_pigeonhole_ge2`**:
   Cross-component `D_{m-1}` bridge lower bound `|R| * (m - 1 - |S₁|) ≤ ∑_{x ∈ S₂} |W_in(R, x)|`.
-/

@[expose] public section

namespace StableRoommates

/-! ### 1. List, Extremum, and Path Concatenation Helpers -/

private theorem nodup_map_on5 {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have hnd' := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hnd'.2 (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    obtain ⟨b, hb, hfab⟩ := List.mem_map.mp hm
    exact hnd'.1 ((hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfab) ▸ hb)

private theorem inj_list_len_le_range5 {α : Type} (L : List α) (hnd : L.Nodup)
    (f : α → Nat) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b)
    (lo len : Nat) (hbd : ∀ a ∈ L, lo ≤ f a ∧ f a < lo + len) :
    L.length ≤ len := by
  have hfnd : (L.map f).Nodup := nodup_map_on5 hnd hinj
  have hsub : ∀ x ∈ L.map f, x ∈ List.range' lo len := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have h := hbd a ha
    exact List.mem_range'.mpr ⟨f a - lo, by omega, by omega⟩
  have hle := list_nodup_length_le hfnd hsub
  simp only [List.length_map, List.length_range'] at hle
  exact hle

private theorem list_min_by5 {α : Type} (l : List α) (hl : l ≠ []) (score : α → Nat) :
    ∃ x0 ∈ l, ∀ x ∈ l, score x0 ≤ score x := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a as ih =>
    cases as with
    | nil => exact ⟨a, List.mem_cons_self, fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact Nat.le_refl _⟩
    | cons _ _ =>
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

private theorem list_max_by5 {α : Type} (l : List α) (hl : l ≠ []) (score : α → Nat) :
    ∃ x0 ∈ l, ∀ x ∈ l, score x ≤ score x0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a as ih =>
    cases as with
    | nil => exact ⟨a, List.mem_cons_self, fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact Nat.le_refl _⟩
    | cons _ _ =>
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

theorem caseIb_rank1_bijection5 {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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

private theorem m1Partner_ne_self5 {m : Nat} (x : Fin (2 * m)) : m1Partner x ≠ x := by
  dsimp only [m1Partner]
  split <;> intro h <;> have := congrArg Fin.val h <;> simp at this <;> omega

private theorem mem_pairsVerts5 {n : Nat} :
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
      · obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts5 rest x).mp h
        exact ⟨p, Or.inr hp, hpx⟩
    · rintro ⟨p, hp, hpx⟩
      rcases hp with rfl | hp
      · rcases hpx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((mem_pairsVerts5 rest x).mpr ⟨p, hp, hpx⟩))

private theorem pairsVerts_append5 {n : Nat} :
    ∀ (A B : List (Fin n × Fin n)), pairsVerts (A ++ B) = pairsVerts A ++ pairsVerts B
  | [], _ => rfl
  | _ :: as, B => by simp only [List.cons_append, pairsVerts, pairsVerts_append5 as B]

private theorem lastW_append5 {n : Nat} :
    ∀ (ps qs : List (Fin n × Fin n)) (p0 q0 : Fin n × Fin n),
      lastW p0 (ps ++ q0 :: qs) = lastW q0 qs
  | [], _, _, _ => rfl
  | p1 :: ps', qs, _, q0 => lastW_append5 ps' qs p1 q0

private theorem internalBridges_append5 {n : Nat} :
    ∀ (ps qs : List (Fin n × Fin n)) (p0 q0 : Fin n × Fin n),
      internalBridges p0 (ps ++ q0 :: qs) =
        internalBridges p0 ps ++ (lastW p0 ps, q0.1) :: internalBridges q0 qs
  | [], _, _, _ => rfl
  | p1 :: ps', qs, p0, q0 => by
    simp only [List.cons_append, internalBridges, lastW, internalBridges_append5 ps' qs p1 q0]

private theorem not_pos_add_le_pred5 {a b m : Nat}
    (ha : 1 ≤ a) (hb : b ≤ m - 1) (h : a + (m - 1) ≤ b) : False := by omega

private theorem not_m_add_le_2m2_5 {a b m : Nat}
    (hm : 1 ≤ m) (ha : m ≤ a) (hb : b ≤ 2 * m - 2) (h : a + (m - 1) ≤ b) : False := by omega

private theorem le_pred_of_add_le_2m2_5 {a b m : Nat}
    (hb : b ≤ 2 * m - 2) (h : a + (m - 1) ≤ b) : a ≤ m - 1 := by omega

private theorem lastW_mem_pairsVerts5 {n : Nat} :
    ∀ (ps : List (Fin n × Fin n)) (p0 : Fin n × Fin n),
      lastW p0 ps ∈ pairsVerts (p0 :: ps)
  | [], p0 => by simp [lastW, pairsVerts]
  | p1 :: ps', _ => by
    simp only [lastW, pairsVerts]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (lastW_mem_pairsVerts5 ps' p1))

private theorem first_ne_lastW_of_nodup5 {n : Nat} :
    ∀ (ps : List (Fin n × Fin n)) (p0 : Fin n × Fin n),
      (pairsVerts (p0 :: ps)).Nodup → p0.1 ≠ lastW p0 ps
  | [], p0, hnd => by
    simp only [pairsVerts, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    exact hnd
  | p1 :: ps', p0, hnd => by
    simp only [pairsVerts, List.nodup_cons] at hnd
    have hlast_mem : lastW p1 ps' ∈ pairsVerts (p1 :: ps') := by
      clear hnd
      induction ps' generalizing p1 with
      | nil => simp [lastW, pairsVerts]
      | cons q qs ih =>
        simp only [lastW, pairsVerts]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih q))
    intro heq
    change p0.1 = lastW p1 ps' at heq
    rw [← heq] at hlast_mem
    exact hnd.1 (List.mem_cons_of_mem _ hlast_mem)

/-- Helper: given a `Nodup` list `L` of length `≥ 1` of agents distinct from `a`,
    some element `y₀ ∈ L` minimizes `P'.rank a` and satisfies `P'.rank a y₀ ≤ 2 * m - L.length`. -/
theorem even_exists_min_rank_le {m : Nat} (P' : PrefProfile (2 * m)) (a : Fin (2 * m))
    (L : List (Fin (2 * m))) (hnd : L.Nodup) (hlen : 1 ≤ L.length)
    (hne : ∀ y ∈ L, y ≠ a) :
    ∃ y0 ∈ L, P'.rank a y0 ≤ 2 * m - L.length ∧ ∀ y ∈ L, P'.rank a y0 ≤ P'.rank a y := by
  have hL_ne : L ≠ [] := fun h => by rw [h, List.length_nil] at hlen; omega
  obtain ⟨y0, hy0, hmin⟩ := list_min_by5 L hL_ne (fun y => P'.rank a y)
  have hle : L.length ≤ 2 * m - P'.rank a y0 := by
    apply inj_list_len_le_range5 L hnd (fun y => P'.rank a y)
      (fun x _ y _ => P'.valid.2.2 a x y) (P'.rank a y0) (2 * m - P'.rank a y0)
    intro y hy
    have hbd := P'.valid.2.1 a y (hne y hy)
    have hm := hmin y hy
    omega
  have hbd0 := P'.valid.2.1 a y0 (hne y0 hy0)
  exact ⟨y0, hy0, by omega, hmin⟩

/-! ### 2. Hypothesis 5A Theorem 1: Dual-Sided `z / u₀*` Rank-Slot Bound -/

/-- **Dual-Sided Rank-Slot Bound (`even_dual_sided_rank_slot`)**:
    In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    for every `v ∈ V₁` (`v.val < 2 * t`) with `1 ≤ |N_v|` (where `N_v := {u ∈ U₀ : P'.rank u v ≤ m - 1}`),
    since `z` (`even_no_zin`) and all `u ∈ N_v` (`hpiv`) lie in `[m, 2 * m - 1]` disjointly:
    1. `Nv.length ≤ m - 1`,
    2. There exists `u₀ ∈ Nv` with `P'.rank v u₀ ≤ 2 * m - Nv.length`, and the closer of `z` and `u₀`
       to the front of `v`'s list satisfies `≤ 2 * m - 1 - Nv.length`. -/
theorem even_dual_sided_rank_slot {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (v : Fin (2 * m)) (hv : v.val < 2 * t)
    (hdN : 1 ≤ ((List.finRange (2 * m)).filter (fun u =>
      decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u v ≤ m - 1))).length) :
    let Nv := (List.finRange (2 * m)).filter (fun u =>
      decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u v ≤ m - 1))
    let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    Nv.length ≤ m - 1 ∧
    ∃ u0 ∈ Nv,
      P'.rank v u0 ≤ 2 * m - Nv.length ∧
      (P'.rank v z < P'.rank v u0 → P'.rank v z ≤ 2 * m - 1 - Nv.length) ∧
      (P'.rank v u0 < P'.rank v z → P'.rank v u0 ≤ 2 * m - 1 - Nv.length) := by
  intro Nv z
  have hNv_nd : Nv.Nodup := (List.nodup_finRange (2 * m)).filter _
  have hznm : z ∉ Nv := by
    intro hm_z
    have hz_i := decide_eq_true_eq.mp (List.mem_filter.mp hm_z).2
    simp [z] at hz_i
  have hzNv_nd : (z :: Nv).Nodup := List.nodup_cons.mpr ⟨hznm, hNv_nd⟩
  have hge_m : ∀ x ∈ z :: Nv, m ≤ P'.rank v x ∧ P'.rank v x < m + m := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx_nv
    · have hnz := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb v hv
      have hne_zv : z ≠ v := fun h => by
        have := congrArg Fin.val h; dsimp only [z] at this; omega
      have hbd := (P'.valid.2.1 v z hne_zv).2
      change m ≤ P'.rank v z at hnz
      omega
    · have hx_i := decide_eq_true_eq.mp (List.mem_filter.mp hx_nv).2
      have hvx : m ≤ P'.rank v x := by
        apply Classical.byContradiction
        intro hlt
        exact hpiv x v hx_i.1 hv ⟨hx_i.2.2, by omega⟩
      have hne_xv : x ≠ v := fun h => by subst h; omega
      have hbd := (P'.valid.2.1 v x hne_xv).2
      omega
  have hzNv_len : (z :: Nv).length ≤ m :=
    inj_list_len_le_range5 (z :: Nv) hzNv_nd (fun x => P'.rank v x)
      (fun a _ b _ => P'.valid.2.2 v a b) m m hge_m
  rw [List.length_cons] at hzNv_len
  obtain ⟨u0, hu0_mem, hu0_le, hu0_min⟩ := even_exists_min_rank_le P' v Nv hNv_nd hdN (fun y hy => by
    have hy_i := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
    intro h; subst h; omega)
  refine ⟨by omega, u0, hu0_mem, hu0_le, ?_, ?_⟩
  · intro hzu0
    have hlen_bd : (z :: Nv).length ≤ 2 * m - P'.rank v z := by
      apply inj_list_len_le_range5 (z :: Nv) hzNv_nd (fun x => P'.rank v x)
        (fun a _ b _ => P'.valid.2.2 v a b) (P'.rank v z) (2 * m - P'.rank v z)
      intro x hx
      have hbd := (hge_m x hx).2
      rcases List.mem_cons.mp hx with rfl | hx_nv
      · exact ⟨Nat.le_refl _, by omega⟩
      · have hmin := hu0_min x hx_nv
        omega
    rw [List.length_cons] at hlen_bd
    have hzv_bd := (hge_m z List.mem_cons_self).2
    omega
  · intro hu0z
    have hlen_bd : (z :: Nv).length ≤ 2 * m - P'.rank v u0 := by
      apply inj_list_len_le_range5 (z :: Nv) hzNv_nd (fun x => P'.rank v x)
        (fun a _ b _ => P'.valid.2.2 v a b) (P'.rank v u0) (2 * m - P'.rank v u0)
      intro x hx
      have hbd := (hge_m x hx).2
      rcases List.mem_cons.mp hx with rfl | hx_nv
      · omega
      · have hmin := hu0_min x hx_nv
        omega
    rw [List.length_cons] at hlen_bd
    have hu0v_bd := (hge_m u0 (List.mem_cons_of_mem _ hu0_mem)).2
    omega

/-! ### 3. Hypothesis 5A Theorem 2: Arbitrary-`r` `0-Asym` Component Shattering -/

/-- Predicate asserting that `p0 :: ps` is a valid `0-Asym` `M₁`-alternating path from `v₁` to `w`
    in `V₁` (`p0.1 = v₁`, `lastW p0 ps = w`, all pairs in `M₁` on `V₁`, vertices `Nodup`,
    and every internal bridge in `H_{m-1}[V₁]`). -/
def IsZeroAsymAltPath {m : Nat} (P' : PrefProfile (2 * m)) (t : Nat)
    (v1 w : Fin (2 * m)) (p0 : Fin (2 * m) × Fin (2 * m)) (ps : List (Fin (2 * m) × Fin (2 * m))) : Prop :=
  p0.1 = v1 ∧
  lastW p0 ps = w ∧
  (∀ p ∈ p0 :: ps, p.1.val < 2 * t ∧ p.2 = m1Partner p.1) ∧
  (pairsVerts (p0 :: ps)).Nodup ∧
  (∀ ab ∈ internalBridges p0 ps, P'.rank ab.1 ab.2 ≤ m - 1 ∧ P'.rank ab.2 ab.1 ≤ m - 1)

/-- **Arbitrary-`r` `0-Asym` Reachability Bound (`even_zeroAsym_reach_bound`)**:
    In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    if `v₁ ∈ V₁` has `d_N(v₁) ≥ 2`, then any `Nodup` list `R` of `0-Asym`-reachable endpoints from `v₁`
    satisfies **`R.length ≤ m + 1 - d_N(v₁)`**. -/
theorem even_zeroAsym_reach_bound {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (v1 : Fin (2 * m)) (hv1 : v1.val < 2 * t)
    (hdN : 2 ≤ ((List.finRange (2 * m)).filter (fun u =>
      decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u v1 ≤ m - 1))).length)
    (R : List (Fin (2 * m))) (hR_nd : R.Nodup)
    (hR_reach : ∀ w ∈ R, ∃ p0 ps, IsZeroAsymAltPath P' t v1 w p0 ps) :
    R.length ≤ m + 1 - ((List.finRange (2 * m)).filter (fun u =>
      decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u v1 ≤ m - 1))).length := by
  let Nv1 := (List.finRange (2 * m)).filter (fun u =>
    decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u v1 ≤ m - 1))
  have hdN' : 1 ≤ Nv1.length := by dsimp only [Nv1]; omega
  obtain ⟨hNv1_le, u0, hu0_mem, hu0_le, _⟩ :=
    even_dual_sided_rank_slot hm ht P' hno hM1 hUH hpiv hCaseIb v1 hv1 hdN'
  have hNv1_le' : Nv1.length ≤ m - 1 := hNv1_le
  have hu0_le' : P'.rank v1 u0 ≤ 2 * m - Nv1.length := hu0_le
  have hdN2 : 2 ≤ Nv1.length := hdN
  by_cases hR_empty : R = []
  · subst hR_empty; simp
  · have hR_ne : R ≠ [] := hR_empty
    have hne_v1 : ∀ w ∈ R, w ≠ v1 := by
      intro w hw
      obtain ⟨p0, ps, hp0_v1, hlast, _, hnd_p, _⟩ := hR_reach w hw
      rw [← hp0_v1, ← hlast]
      exact (first_ne_lastW_of_nodup5 ps p0 hnd_p).symm
    obtain ⟨wr, hwr_mem, hwr_max⟩ := list_max_by5 R hR_ne (fun w => P'.rank v1 w)
    have hR_len : R.length ≤ P'.rank v1 wr := by
      apply inj_list_len_le_range5 R hR_nd (fun w => P'.rank v1 w)
        (fun a _ b _ => P'.valid.2.2 v1 a b) 1 (P'.rank v1 wr)
      intro w hw
      have hpos := (P'.valid.2.1 v1 w (hne_v1 w hw)).1
      have hmx := hwr_max w hw
      exact ⟨hpos, by omega⟩
    apply Classical.byContradiction
    intro hgt
    change ¬ R.length ≤ m + 1 - Nv1.length at hgt
    have hwr_ge : m + 2 - Nv1.length ≤ P'.rank v1 wr := by omega
    obtain ⟨p0, ps, hp0_v1, hlast, hm1_p, hnd_p, hbr_p⟩ := hR_reach wr hwr_mem
    obtain ⟨f, hf_prop, hf_inj, hf_surj⟩ :=
      caseIb_rank1_bijection5 hm ht P' hno hM1 hUH hpiv hCaseIb
    have hu0_i := decide_eq_true_eq.mp (List.mem_filter.mp hu0_mem).2
    have hno_z := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb v1 hv1
    apply hno
    refine admitsKStable_of_zeroAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb
      f hf_prop hf_inj hf_surj u0 hu0_i.1 hu0_i.2.1 p0 ps hm1_p hnd_p hbr_p ?_ ?_ ?_ ?_
    · simp only [hp0_v1]; omega
    · rintro ⟨h1, _⟩
      simp only [hp0_v1, hlast] at h1
      have hwr_lt : wr.val < 2 * t := by
        have hmem_wr : wr ∈ pairsVerts (p0 :: ps) := by
          rw [← hlast]; exact lastW_mem_pairsVerts5 ps p0
        obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts5 (p0 :: ps) wr).mp hmem_wr
        have hpm := hm1_p p hp
        rcases hpx with rfl | rfl
        · exact hpm.1
        · rw [hpm.2]; exact m1Partner_lt hpm.1
      have hne : wr ≠ u0 := fun h => by rw [h] at hwr_lt; omega
      have hpos := (P'.valid.2.1 u0 wr hne).1
      omega
    · rintro ⟨h1, _⟩
      simp only [hp0_v1] at h1
      omega
    · rintro ⟨h1, _⟩
      simp only [hp0_v1, hlast] at h1
      omega

private theorem zeroAsym_prefix_reach_aux {m : Nat} {P' : PrefProfile (2 * m)} {t : Nat}
    {v1 : Fin (2 * m)} (ps : List (Fin (2 * m) × Fin (2 * m))) (p0 : Fin (2 * m) × Fin (2 * m))
    (x : Fin (2 * m)) (hp0 : p0.1 = v1)
    (hm1 : ∀ p ∈ p0 :: ps, p.1.val < 2 * t ∧ p.2 = m1Partner p.1)
    (hnd : (pairsVerts (p0 :: ps)).Nodup)
    (hbr : ∀ ab ∈ internalBridges p0 ps, P'.rank ab.1 ab.2 ≤ m - 1 ∧ P'.rank ab.2 ab.1 ≤ m - 1)
    (hx : x ∈ pairsVerts (p0 :: ps)) :
    (∃ p0' ps', IsZeroAsymAltPath P' t v1 x p0' ps') ∨
    (∃ p0' ps', IsZeroAsymAltPath P' t v1 (m1Partner x) p0' ps') := by
  obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts5 (p0 :: ps) x).mp hx
  have hpm := hm1 p hp
  rcases List.mem_cons.mp hp with rfl | hp_ps
  · have hnd0 : (pairsVerts [p]).Nodup := by
      simp only [pairsVerts, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true]
      rw [hpm.2]; exact (m1Partner_ne_self5 p.1).symm
    have hm1_0 : ∀ q ∈ [p], q.1.val < 2 * t ∧ q.2 = m1Partner q.1 := by
      intro q hq; rw [List.mem_singleton.mp hq]; exact hpm
    rcases hpx with rfl | rfl
    · right; exact ⟨p, [], hp0, by simp [lastW, hpm.2], hm1_0, hnd0, fun ab hab => by cases hab⟩
    · left; exact ⟨p, [], hp0, by simp [lastW], hm1_0, hnd0, fun ab hab => by cases hab⟩
  · obtain ⟨pref, suff, rfl⟩ := List.append_of_mem hp_ps
    have hp_pref : ∀ q ∈ p0 :: (pref ++ [p]), q ∈ p0 :: (pref ++ p :: suff) := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        rcases List.mem_append.mp hq' with h1 | h2
        · exact List.mem_append_left _ h1
        · rw [List.mem_singleton.mp h2]; exact List.mem_append_right _ List.mem_cons_self
    have hm1' : ∀ q ∈ p0 :: (pref ++ [p]), q.1.val < 2 * t ∧ q.2 = m1Partner q.1 :=
      fun q hq => hm1 q (hp_pref q hq)
    have hnd' : (pairsVerts (p0 :: (pref ++ [p]))).Nodup := by
      have heq_all : pairsVerts (p0 :: (pref ++ p :: suff)) =
          pairsVerts (p0 :: (pref ++ [p])) ++ pairsVerts suff := by
        simp only [pairsVerts_append5, pairsVerts, List.append_assoc,
          List.cons_append, List.nil_append]
      rw [heq_all, List.nodup_append] at hnd
      exact hnd.1
    have hbr' : ∀ ab ∈ internalBridges p0 (pref ++ [p]),
        P'.rank ab.1 ab.2 ≤ m - 1 ∧ P'.rank ab.2 ab.1 ≤ m - 1 := by
      intro ab hab
      apply hbr ab
      have h1 : internalBridges p0 (pref ++ [p]) =
          internalBridges p0 pref ++ [(lastW p0 pref, p.1)] := by
        have := internalBridges_append5 pref [] p0 p
        simpa [internalBridges] using this
      have h2 : internalBridges p0 (pref ++ p :: suff) =
          internalBridges p0 pref ++ (lastW p0 pref, p.1) :: internalBridges p suff :=
        internalBridges_append5 pref suff p0 p
      rw [h1, List.mem_append, List.mem_singleton] at hab
      rw [h2, List.mem_append, List.mem_cons]
      rcases hab with ha | hb
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
    have hlast_eq : lastW p0 (pref ++ [p]) = p.2 := by
      rw [lastW_append5]; simp [lastW]
    rcases hpx with rfl | rfl
    · right
      exact ⟨p0, pref ++ [p], hp0, by rw [hlast_eq, hpm.2], hm1', hnd', hbr'⟩
    · left
      exact ⟨p0, pref ++ [p], hp0, hlast_eq, hm1', hnd', hbr'⟩

/-- **`even_zeroAsym_reach_closed_H`**:
    If `w` is `0-Asym`-reachable from `v₁` (`IsZeroAsymAltPath`) and neither `v'` nor `m1Partner v'`
    (`v'.val < 2 * t`) is `0-Asym`-reachable from `v₁`, then `{w, v'} ∉ H_{m-1}`. -/
theorem even_zeroAsym_reach_closed_H {m t : Nat} (P' : PrefProfile (2 * m))
    (v1 w v' : Fin (2 * m)) (hv' : v'.val < 2 * t)
    (p0 : Fin (2 * m) × Fin (2 * m)) (ps : List (Fin (2 * m) × Fin (2 * m)))
    (hw : IsZeroAsymAltPath P' t v1 w p0 ps)
    (hno1 : ¬ ∃ p0' ps', IsZeroAsymAltPath P' t v1 v' p0' ps')
    (hno2 : ¬ ∃ p0' ps', IsZeroAsymAltPath P' t v1 (m1Partner v') p0' ps') :
    ¬ (P'.rank w v' ≤ m - 1 ∧ P'.rank v' w ≤ m - 1) := by
  intro hH
  have hv'_nmem : v' ∉ pairsVerts (p0 :: ps) := by
    intro hmem
    rcases zeroAsym_prefix_reach_aux ps p0 v' hw.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 hmem with h1 | h2
    · exact hno1 h1
    · exact hno2 h2
  have hm1v'_nmem : m1Partner v' ∉ pairsVerts (p0 :: ps) := by
    intro hmem
    rcases zeroAsym_prefix_reach_aux ps p0 (m1Partner v') hw.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 hmem with h1 | h2
    · exact hno2 h1
    · rw [m1Partner_involution] at h2; exact hno1 h2
  apply hno2
  refine ⟨p0, ps ++ [(v', m1Partner v')], hw.1, ?_, ?_, ?_, ?_⟩
  · rw [lastW_append5]; simp [lastW]
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hw.2.2.1 p List.mem_cons_self
    · rcases List.mem_append.mp hp' with h1 | h2
      · exact hw.2.2.1 p (List.mem_cons_of_mem _ h1)
      · rw [List.mem_singleton.mp h2]; exact ⟨hv', rfl⟩
  · rw [← List.cons_append, pairsVerts_append5, List.nodup_append]
    refine ⟨hw.2.2.2.1, ?_, fun a ha b hb heq => ?_⟩
    · simp only [pairsVerts, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true]
      exact (m1Partner_ne_self5 v').symm
    · simp only [pairsVerts, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hv'_nmem (heq ▸ ha)
      · exact hm1v'_nmem (heq ▸ ha)
  · intro ab hab
    rw [internalBridges_append5, List.mem_append, List.mem_cons] at hab
    rcases hab with h1 | h2 | h3
    · exact hw.2.2.2.2 ab h1
    · rw [h2, hw.2.1]; exact hH
    · cases h3

/-! ### 4. Hypothesis 5A Theorem 3: Cross-Component `1-Asym` Pair-Kill Lemmas -/

private theorem zeroAsym_path_preserves_S1 {m : Nat} {P' : PrefProfile (2 * m)} {t : Nat}
    (S1 : Fin (2 * m) → Bool)
    (hS1_m1 : ∀ a : Fin (2 * m), a.val < 2 * t → S1 (m1Partner a) = S1 a)
    (hS1_H : ∀ a b : Fin (2 * m), a.val < 2 * t → b.val < 2 * t →
      S1 a = true → S1 b = false → ¬ (P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1)) :
    ∀ (ps : List (Fin (2 * m) × Fin (2 * m))) (p0 : Fin (2 * m) × Fin (2 * m)) (c : Bool),
      S1 p0.1 = c →
      (∀ p ∈ p0 :: ps, p.1.val < 2 * t ∧ p.2 = m1Partner p.1) →
      (∀ ab ∈ internalBridges p0 ps, P'.rank ab.1 ab.2 ≤ m - 1 ∧ P'.rank ab.2 ab.1 ≤ m - 1) →
      ∀ y ∈ pairsVerts (p0 :: ps), S1 y = c
  | [], p0, c, hp0_c, hm1, _, y, hy => by
    have hp0_m1 := hm1 p0 List.mem_cons_self
    simp only [pairsVerts, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hp0_c
    · rw [hp0_m1.2, hS1_m1 p0.1 hp0_m1.1, hp0_c]
  | p1 :: ps', p0, c, hp0_c, hm1, hbr, y, hy => by
    have hp0_m1 := hm1 p0 List.mem_cons_self
    have hp1_m1 := hm1 p1 (List.mem_cons_of_mem _ List.mem_cons_self)
    have hbr0 := hbr (p0.2, p1.1) (by simp [internalBridges])
    have hp02_c : S1 p0.2 = c := by rw [hp0_m1.2, hS1_m1 p0.1 hp0_m1.1, hp0_c]
    have hp02_lt : p0.2.val < 2 * t := by rw [hp0_m1.2]; exact m1Partner_lt hp0_m1.1
    have hp1_c : S1 p1.1 = c := by
      cases hc : c with
      | true =>
        apply Classical.byContradiction
        intro hne
        have hfalse : S1 p1.1 = false := Bool.eq_false_iff.mpr hne
        exact hS1_H p0.2 p1.1 hp02_lt hp1_m1.1 (hc ▸ hp02_c) hfalse hbr0
      | false =>
        apply Classical.byContradiction
        intro hne
        have htrue : S1 p1.1 = true := by
          cases hS : S1 p1.1
          · exact absurd hS hne
          · rfl
        exact hS1_H p1.1 p0.2 hp1_m1.1 hp02_lt htrue (hc ▸ hp02_c) ⟨hbr0.2, hbr0.1⟩
    simp only [pairsVerts, List.mem_cons] at hy
    rcases hy with rfl | rfl | hy'
    · exact hp0_c
    · exact hp02_c
    · have hy_p1 : y ∈ pairsVerts (p1 :: ps') := by simpa [pairsVerts] using hy'
      exact zeroAsym_path_preserves_S1 S1 hS1_m1 hS1_H ps' p1 c hp1_c
        (fun p hp => hm1 p (List.mem_cons_of_mem _ hp))
        (fun ab hab => hbr ab (by simp only [internalBridges]; exact List.mem_cons_of_mem _ hab))
        y hy_p1

/-- **Cross-Component `1-Asym` Orientation A 5-Pair Kill (`even_cross_1asym_oriA_5pair_kill`)**:
    Under an `M₁`-closed, `H_{m-1}`-disconnected cut `S₁ ⊔ S₂ = V₁`, concatenating a `0-Asym` path
    `v₁ ⋯ w*` in `S₁` (`d_N(v₁) ≥ 2`, `P'.rank v₁ u₀ ≤ 2 * m - 2`) with a `0-Asym` path `x ⋯ w_r`
    in `S₂` using the `1-Asym` bridge `(w*, x)` (`P'.rank w* x ≤ m - 1`, `P'.rank x w* ≤ 2 * m - 2`,
    so `q* = x, p* = w*`) auto-kills `{u₀, w_r}, {u₀, x}, {v₁, z}, {x, z}, {v₁, x}`, leaving only
    `{v₁, w_r}` or `{x, w_r}`. -/
theorem even_cross_1asym_oriA_5pair_kill {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (S1 : Fin (2 * m) → Bool)
    (hS1_m1 : ∀ a : Fin (2 * m), a.val < 2 * t → S1 (m1Partner a) = S1 a)
    (hS1_H : ∀ a b : Fin (2 * m), a.val < 2 * t → b.val < 2 * t →
      S1 a = true → S1 b = false → ¬ (P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))
    (v1 u0 x wStar wr : Fin (2 * m))
    (hv1_lt : v1.val < 2 * t) (hv1_S1 : S1 v1 = true)
    (hu0_ge : 2 * t ≤ u0.val) (hu0_lt : u0.val < 2 * m - 1)
    (hu0_v1 : P'.rank u0 v1 ≤ m - 1) (hv1_u0_bd : P'.rank v1 u0 ≤ 2 * m - 2)
    (hx_lt : x.val < 2 * t) (hx_S2 : S1 x = false)
    (p0 : Fin (2 * m) × Fin (2 * m)) (ps : List (Fin (2 * m) × Fin (2 * m)))
    (hpath1 : IsZeroAsymAltPath P' t v1 wStar p0 ps)
    (hwx_rank : P'.rank wStar x ≤ m - 1) (hxw_bd : P'.rank x wStar ≤ 2 * m - 2)
    (q0 : Fin (2 * m) × Fin (2 * m)) (qs : List (Fin (2 * m) × Fin (2 * m)))
    (hpath2 : IsZeroAsymAltPath P' t x wr q0 qs) :
    let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    (P'.rank v1 wr + (m - 1) ≤ P'.rank v1 u0 ∧ P'.rank wr v1 = m ∧ P'.rank wr z = 2 * m - 1) ∨
    (P'.rank x wr + (m - 1) ≤ P'.rank x wStar ∧ P'.rank wr x + (m - 1) ≤ P'.rank wr z) := by
  intro z
  have hp0_v1 : p0.1 = v1 := hpath1.1
  have hS1_p : ∀ y ∈ pairsVerts (p0 :: ps), S1 y = true :=
    zeroAsym_path_preserves_S1 S1 hS1_m1 hS1_H ps p0 true (hp0_v1 ▸ hv1_S1) hpath1.2.2.1 hpath1.2.2.2.2
  have hS2_q : ∀ y ∈ pairsVerts (q0 :: qs), S1 y = false :=
    zeroAsym_path_preserves_S1 S1 hS1_m1 hS1_H qs q0 false (hpath2.1 ▸ hx_S2) hpath2.2.2.1 hpath2.2.2.2.2
  have hwr_S2 : S1 wr = false := hS2_q wr (hpath2.2.1 ▸ lastW_mem_pairsVerts5 qs q0)
  have hwr_lt : wr.val < 2 * t := by
    have hmem : wr ∈ pairsVerts (q0 :: qs) := hpath2.2.1 ▸ lastW_mem_pairsVerts5 qs q0
    obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts5 (q0 :: qs) wr).mp hmem
    have hpm := hpath2.2.2.1 p hp
    rcases hpx with rfl | rfl
    · exact hpm.1
    · rw [hpm.2]; exact m1Partner_lt hpm.1
  have hcomb_m1 : ∀ p ∈ p0 :: (ps ++ q0 :: qs), p.1.val < 2 * t ∧ p.2 = m1Partner p.1 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hpath1.2.2.1 p List.mem_cons_self
    · rcases List.mem_append.mp hp' with hp1 | hp2
      · exact hpath1.2.2.1 p (List.mem_cons_of_mem _ hp1)
      · exact hpath2.2.2.1 p hp2
  have hcomb_nd : (pairsVerts (p0 :: (ps ++ q0 :: qs))).Nodup := by
    rw [← List.cons_append, pairsVerts_append5, List.nodup_append]
    refine ⟨hpath1.2.2.2.1, hpath2.2.2.2.1, fun a ha b hb heq => ?_⟩
    subst heq
    have h1 := hS1_p a ha
    have h2 := hS2_q a hb
    rw [h1] at h2
    cases h2
  have hlast_comb : lastW p0 (ps ++ q0 :: qs) = wr := by
    rw [lastW_append5]; exact hpath2.2.1
  have hno_z_v1 := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb v1 hv1_lt
  have hno_z_x := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb x hx_lt
  have hv1_ne_x : v1 ≠ x := fun h => by rw [h, hx_S2] at hv1_S1; cases hv1_S1
  have hv1_ne_wr : v1 ≠ wr := fun h => by rw [h, hwr_S2] at hv1_S1; cases hv1_S1
  have hwr_ne_z : z ≠ wr := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
  have hwr_z_bd : P'.rank wr z ≤ 2 * m - 1 := (P'.valid.2.1 wr z hwr_ne_z).2
  apply Classical.byContradiction
  intro hnot
  have hno_v1_wr : ¬ (P'.rank v1 wr + (m - 1) ≤ P'.rank v1 u0 ∧
      P'.rank wr v1 + (m - 1) ≤ P'.rank wr z) := by
    rintro ⟨h1, h2⟩
    apply hnot; left
    have hv1_wr_le : P'.rank v1 wr ≤ m - 1 := by omega
    have hwr_v1_ge : m ≤ P'.rank wr v1 := by
      apply Classical.byContradiction; intro hlt
      exact hS1_H v1 wr hv1_lt hwr_lt hv1_S1 hwr_S2 ⟨hv1_wr_le, by omega⟩
    exact ⟨h1, by omega, by omega⟩
  have hno_x_wr : ¬ (P'.rank x wr + (m - 1) ≤ P'.rank x wStar ∧
      P'.rank wr x + (m - 1) ≤ P'.rank wr z) := fun h => hnot (Or.inr h)
  obtain ⟨f, hf_prop, hf_inj, hf_surj⟩ :=
    caseIb_rank1_bijection5 hm ht P' hno hM1 hUH hpiv hCaseIb
  apply hno
  refine admitsKStable_of_oneAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb
    f hf_prop hf_inj hf_surj u0 hu0_ge hu0_lt p0 (ps ++ q0 :: qs) hcomb_m1 hcomb_nd
    (some (x, wStar)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro q p hqp
    have hqp' := Option.some.inj hqp
    have hq : q = x := (congrArg Prod.fst hqp').symm
    have hp : p = wStar := (congrArg Prod.snd hqp').symm
    rw [hq, hp]; right
    rw [internalBridges_append5, List.mem_append, List.mem_cons]
    right; left
    rw [hpath1.2.1, hpath2.1]
  · intro q p hqp
    have hqp' := Option.some.inj hqp
    have hq : q = x := (congrArg Prod.fst hqp').symm
    have hp : p = wStar := (congrArg Prod.snd hqp').symm
    rw [hq, hp]; exact hxw_bd
  · intro ab hab
    rw [internalBridges_append5, List.mem_append, List.mem_cons] at hab
    rcases hab with h1 | h2 | h3
    · exact Or.inl (hpath1.2.2.2.2 ab h1)
    · right; refine ⟨x, wStar, rfl, Or.inr ?_⟩
      rw [h2, hpath1.2.1, hpath2.1]
      exact ⟨rfl, rfl, hwx_rank⟩
    · exact Or.inl (hpath2.2.2.2.2 ab h3)
  · simpa only [hp0_v1] using hv1_u0_bd
  · rintro ⟨h1, _⟩
    simp only [hp0_v1, hlast_comb] at h1
    have hne : wr ≠ u0 := fun h => by rw [h] at hwr_lt; omega
    exact not_pos_add_le_pred5 (P'.valid.2.1 u0 wr hne).1 hu0_v1 h1
  · rintro ⟨h1, _⟩
    simp only [hp0_v1] at h1
    exact not_m_add_le_2m2_5 (by omega) hno_z_v1 hv1_u0_bd h1
  · simpa only [hp0_v1, hlast_comb] using hno_v1_wr
  · intro q p hqp
    have hqp' := Option.some.inj hqp
    have hq : q = x := (congrArg Prod.fst hqp').symm
    have hp : p = wStar := (congrArg Prod.snd hqp').symm
    simp only [hq, hp, hp0_v1, hlast_comb]
    refine ⟨?_, ?_, hno_x_wr, ?_⟩
    · rintro ⟨h1, _⟩
      have hne : x ≠ u0 := fun h => by rw [h] at hx_lt; omega
      exact not_pos_add_le_pred5 (P'.valid.2.1 u0 x hne).1 hu0_v1 h1
    · rintro ⟨h1, h2⟩
      exact hS1_H v1 x hv1_lt hx_lt hv1_S1 hx_S2
        ⟨le_pred_of_add_le_2m2_5 hv1_u0_bd h1, le_pred_of_add_le_2m2_5 hxw_bd h2⟩
    · rintro ⟨h1, _⟩
      exact not_m_add_le_2m2_5 (by omega) hno_z_x hxw_bd h1

/-- **Cross-Component `1-Asym` Orientation B 4-Pair Kill (`even_cross_1asym_oriB_4pair_kill`)**:
    Under an `M₁`-closed, `H_{m-1}`-disconnected cut `S₁ ⊔ S₂ = V₁`, concatenating a `0-Asym` path
    `v₁ ⋯ w*` in `S₁` (`P'.rank v₁ u₀ ≤ 2 * m - 2`) with a `0-Asym` path `x ⋯ w_r` in `S₂` using
    the `1-Asym` bridge `(w*, x)` in Orientation B (`q* = w*, p* = x`, so `P'.rank x w* ≤ m - 1`
    and `P'.rank w* x ≤ 2 * m - 2`) auto-kills `{u₀, w_r}, {u₀, w*}, {v₁, z}, {w*, z}`, leaving only
    `{v₁, w*}`, `{v₁, w_r}`, or `{w*, w_r}`. -/
theorem even_cross_1asym_oriB_4pair_kill {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (S1 : Fin (2 * m) → Bool)
    (hS1_m1 : ∀ a : Fin (2 * m), a.val < 2 * t → S1 (m1Partner a) = S1 a)
    (hS1_H : ∀ a b : Fin (2 * m), a.val < 2 * t → b.val < 2 * t →
      S1 a = true → S1 b = false → ¬ (P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))
    (v1 u0 wStar x wr : Fin (2 * m))
    (hv1_lt : v1.val < 2 * t) (hv1_S1 : S1 v1 = true)
    (hu0_ge : 2 * t ≤ u0.val) (hu0_lt : u0.val < 2 * m - 1)
    (hu0_v1 : P'.rank u0 v1 ≤ m - 1) (hv1_u0_bd : P'.rank v1 u0 ≤ 2 * m - 2)
    (_hx_lt : x.val < 2 * t) (hx_S2 : S1 x = false)
    (p0 : Fin (2 * m) × Fin (2 * m)) (ps : List (Fin (2 * m) × Fin (2 * m)))
    (hpath1 : IsZeroAsymAltPath P' t v1 wStar p0 ps)
    (hxw_rank : P'.rank x wStar ≤ m - 1) (hwx_bd : P'.rank wStar x ≤ 2 * m - 2)
    (q0 : Fin (2 * m) × Fin (2 * m)) (qs : List (Fin (2 * m) × Fin (2 * m)))
    (hpath2 : IsZeroAsymAltPath P' t x wr q0 qs) :
    let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    (P'.rank v1 wStar + (m - 1) ≤ P'.rank v1 u0 ∧ P'.rank wStar v1 + (m - 1) ≤ P'.rank wStar x) ∨
    (P'.rank v1 wr + (m - 1) ≤ P'.rank v1 u0 ∧ P'.rank wr v1 = m ∧ P'.rank wr z = 2 * m - 1) ∨
    (P'.rank wStar wr + (m - 1) ≤ P'.rank wStar x ∧ P'.rank wr wStar = m ∧ P'.rank wr z = 2 * m - 1) := by
  intro z
  have hp0_v1 : p0.1 = v1 := hpath1.1
  have hS1_p : ∀ y ∈ pairsVerts (p0 :: ps), S1 y = true :=
    zeroAsym_path_preserves_S1 S1 hS1_m1 hS1_H ps p0 true (hp0_v1 ▸ hv1_S1) hpath1.2.2.1 hpath1.2.2.2.2
  have hS2_q : ∀ y ∈ pairsVerts (q0 :: qs), S1 y = false :=
    zeroAsym_path_preserves_S1 S1 hS1_m1 hS1_H qs q0 false (hpath2.1 ▸ hx_S2) hpath2.2.2.1 hpath2.2.2.2.2
  have hw_S1 : S1 wStar = true := hS1_p wStar (hpath1.2.1 ▸ lastW_mem_pairsVerts5 ps p0)
  have hw_lt : wStar.val < 2 * t := by
    have hmem : wStar ∈ pairsVerts (p0 :: ps) := hpath1.2.1 ▸ lastW_mem_pairsVerts5 ps p0
    obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts5 (p0 :: ps) wStar).mp hmem
    have hpm := hpath1.2.2.1 p hp
    rcases hpx with rfl | rfl
    · exact hpm.1
    · rw [hpm.2]; exact m1Partner_lt hpm.1
  have hwr_S2 : S1 wr = false := hS2_q wr (hpath2.2.1 ▸ lastW_mem_pairsVerts5 qs q0)
  have hwr_lt : wr.val < 2 * t := by
    have hmem : wr ∈ pairsVerts (q0 :: qs) := hpath2.2.1 ▸ lastW_mem_pairsVerts5 qs q0
    obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts5 (q0 :: qs) wr).mp hmem
    have hpm := hpath2.2.2.1 p hp
    rcases hpx with rfl | rfl
    · exact hpm.1
    · rw [hpm.2]; exact m1Partner_lt hpm.1
  have hcomb_m1 : ∀ p ∈ p0 :: (ps ++ q0 :: qs), p.1.val < 2 * t ∧ p.2 = m1Partner p.1 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hpath1.2.2.1 p List.mem_cons_self
    · rcases List.mem_append.mp hp' with hp1 | hp2
      · exact hpath1.2.2.1 p (List.mem_cons_of_mem _ hp1)
      · exact hpath2.2.2.1 p hp2
  have hcomb_nd : (pairsVerts (p0 :: (ps ++ q0 :: qs))).Nodup := by
    rw [← List.cons_append, pairsVerts_append5, List.nodup_append]
    refine ⟨hpath1.2.2.2.1, hpath2.2.2.2.1, fun a ha b hb heq => ?_⟩
    subst heq
    have h1 := hS1_p a ha
    have h2 := hS2_q a hb
    rw [h1] at h2
    cases h2
  have hlast_comb : lastW p0 (ps ++ q0 :: qs) = wr := by
    rw [lastW_append5]; exact hpath2.2.1
  have hno_z_v1 := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb v1 hv1_lt
  have hno_z_w := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb wStar hw_lt
  have hwr_ne_z : z ≠ wr := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
  have hwr_z_bd : P'.rank wr z ≤ 2 * m - 1 := (P'.valid.2.1 wr z hwr_ne_z).2
  apply Classical.byContradiction
  intro hnot
  have hno_v1_w : ¬ (P'.rank v1 wStar + (m - 1) ≤ P'.rank v1 u0 ∧
      P'.rank wStar v1 + (m - 1) ≤ P'.rank wStar x) := fun h => hnot (Or.inl h)
  have hno_v1_wr : ¬ (P'.rank v1 wr + (m - 1) ≤ P'.rank v1 u0 ∧
      P'.rank wr v1 + (m - 1) ≤ P'.rank wr z) := by
    rintro ⟨h1, h2⟩
    apply hnot; right; left
    have hv1_wr_le : P'.rank v1 wr ≤ m - 1 := by omega
    have hwr_v1_ge : m ≤ P'.rank wr v1 := by
      apply Classical.byContradiction; intro hlt
      exact hS1_H v1 wr hv1_lt hwr_lt hv1_S1 hwr_S2 ⟨hv1_wr_le, by omega⟩
    exact ⟨h1, by omega, by omega⟩
  have hno_w_wr : ¬ (P'.rank wStar wr + (m - 1) ≤ P'.rank wStar x ∧
      P'.rank wr wStar + (m - 1) ≤ P'.rank wr z) := by
    rintro ⟨h1, h2⟩
    apply hnot; right; right
    have hw_wr_le : P'.rank wStar wr ≤ m - 1 := by omega
    have hwr_w_ge : m ≤ P'.rank wr wStar := by
      apply Classical.byContradiction; intro hlt
      exact hS1_H wStar wr hw_lt hwr_lt hw_S1 hwr_S2 ⟨hw_wr_le, by omega⟩
    exact ⟨h1, by omega, by omega⟩
  obtain ⟨f, hf_prop, hf_inj, hf_surj⟩ :=
    caseIb_rank1_bijection5 hm ht P' hno hM1 hUH hpiv hCaseIb
  apply hno
  refine admitsKStable_of_oneAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb
    f hf_prop hf_inj hf_surj u0 hu0_ge hu0_lt p0 (ps ++ q0 :: qs) hcomb_m1 hcomb_nd
    (some (wStar, x)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro q p hqp
    have hqp' := Option.some.inj hqp
    have hq : q = wStar := (congrArg Prod.fst hqp').symm
    have hp : p = x := (congrArg Prod.snd hqp').symm
    rw [hq, hp]; left
    rw [internalBridges_append5, List.mem_append, List.mem_cons]
    right; left
    rw [hpath1.2.1, hpath2.1]
  · intro q p hqp
    have hqp' := Option.some.inj hqp
    have hq : q = wStar := (congrArg Prod.fst hqp').symm
    have hp : p = x := (congrArg Prod.snd hqp').symm
    rw [hq, hp]; exact hwx_bd
  · intro ab hab
    rw [internalBridges_append5, List.mem_append, List.mem_cons] at hab
    rcases hab with h1 | h2 | h3
    · exact Or.inl (hpath1.2.2.2.2 ab h1)
    · right; refine ⟨wStar, x, rfl, Or.inl ?_⟩
      rw [h2, hpath1.2.1, hpath2.1]
      exact ⟨rfl, rfl, hxw_rank⟩
    · exact Or.inl (hpath2.2.2.2.2 ab h3)
  · simpa only [hp0_v1] using hv1_u0_bd
  · rintro ⟨h1, _⟩
    simp only [hp0_v1, hlast_comb] at h1
    have hne : wr ≠ u0 := fun h => by rw [h] at hwr_lt; omega
    exact not_pos_add_le_pred5 (P'.valid.2.1 u0 wr hne).1 hu0_v1 h1
  · rintro ⟨h1, _⟩
    simp only [hp0_v1] at h1
    exact not_m_add_le_2m2_5 (by omega) hno_z_v1 hv1_u0_bd h1
  · simpa only [hp0_v1, hlast_comb] using hno_v1_wr
  · intro q p hqp
    have hqp' := Option.some.inj hqp
    have hq : q = wStar := (congrArg Prod.fst hqp').symm
    have hp : p = x := (congrArg Prod.snd hqp').symm
    simp only [hq, hp, hp0_v1, hlast_comb]
    refine ⟨?_, hno_v1_w, hno_w_wr, ?_⟩
    · rintro ⟨h1, _⟩
      have hne : wStar ≠ u0 := fun h => by rw [h] at hw_lt; omega
      exact not_pos_add_le_pred5 (P'.valid.2.1 u0 wStar hne).1 hu0_v1 h1
    · rintro ⟨h1, _⟩
      exact not_m_add_le_2m2_5 (by omega) hno_z_w hwx_bd h1

/-! ### 5. Gate-2 Cleared `#118` Theorems: `r ≤ 3` `S₁₁` Bound, Tail-Slot Identity, & Bridge Pigeonhole -/

def v1List5 {m : Nat} (t : Nat) (ht : 2 * t ≤ 2 * m) : List (Fin (2 * m)) :=
  (List.finRange (2 * t)).map (fun i => ⟨i.val, by omega⟩)

def u0List5 {m : Nat} (t : Nat) : List (Fin (2 * m)) :=
  (List.finRange (2 * m)).filter (fun u => decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1))

private theorem nodup_v1List5 {m t : Nat} (ht : 2 * t ≤ 2 * m) : (v1List5 t ht).Nodup := by
  dsimp only [v1List5]
  refine nodup_map_on5 (List.nodup_finRange (2 * t)) ?_
  intro a _ b _ h
  exact Fin.ext (by have := congrArg Fin.val h; simpa using this)

private theorem nodup_u0List5 {m t : Nat} : (u0List5 (m := m) t).Nodup :=
  (List.nodup_finRange (2 * m)).filter _

private theorem length_v1List5 {m t : Nat} (ht : 2 * t ≤ 2 * m) : (v1List5 t ht).length = 2 * t := by
  simp [v1List5]

private theorem mem_v1List5 {m t : Nat} (ht : 2 * t ≤ 2 * m) (x : Fin (2 * m)) :
    x ∈ v1List5 t ht ↔ x.val < 2 * t := by
  dsimp only [v1List5]
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact i.isLt
  · intro hx
    exact List.mem_map.mpr ⟨⟨x.val, hx⟩, List.mem_finRange _, Fin.ext rfl⟩

private theorem mem_u0List5 {m t : Nat} (u : Fin (2 * m)) :
    u ∈ u0List5 (m := m) t ↔ 2 * t ≤ u.val ∧ u.val < 2 * m - 1 := by
  simp [u0List5, List.mem_finRange]

private theorem nodup_length_eq_of_mem_iff5 {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length :=
  Nat.le_antisymm
    (list_nodup_length_le h₁ (fun x hx => (hiff x).mp hx))
    (list_nodup_length_le h₂ (fun x hx => (hiff x).mpr hx))

private theorem length_u0List5 {m t : Nat} (_hm : 1 ≤ m) (_ht : 2 * t ≤ 2 * m - 1) :
    (u0List5 (m := m) t).length = 2 * m - 2 * t - 1 := by
  have heq : (u0List5 (m := m) t).length = ((List.finRange (2 * m - 2 * t - 1)).map
      (fun i => (⟨2 * t + i.val, by omega⟩ : Fin (2 * m)))).length := by
    apply nodup_length_eq_of_mem_iff5 nodup_u0List5
    · apply nodup_map_on5 (List.nodup_finRange _)
      intro a _ b _ hab
      have hval := congrArg Fin.val hab
      simp at hval
      exact Fin.ext (by omega)
    · intro x
      rw [mem_u0List5, List.mem_map]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨⟨x.val - 2 * t, by omega⟩, List.mem_finRange _, Fin.ext (by simp; omega)⟩
      · rintro ⟨i, _, rfl⟩
        simp; omega
  simpa using heq

private theorem filter_length_partition5 {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a _ ih =>
    simp only [List.filter_cons]
    cases h : p a <;> simp <;> omega

private theorem sum_map_add5 {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_const5 {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega

private theorem sum_map_le_of_le5 {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have has := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem sum_map_countP_swap5 {α β : Type} (L1 : List α) (L2 : List β) (p : α → β → Bool) :
    (L1.map (fun a => (L2.filter (fun b => p a b)).length)).sum =
    (L2.map (fun b => (L1.filter (fun a => p a b)).length)).sum := by
  induction L1 with
  | nil => simp [sum_map_const5]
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

private theorem rank_filter_le_len5 {n : Nat} (P : PrefProfile n) (x : Fin n) (k : Nat)
    (hk : k ≤ n - 1) :
    ((List.finRange n).filter (fun y => decide (y ≠ x ∧ P.rank x y ≤ k))).length = k := by
  let S := (List.finRange n).filter (fun y => decide (y ≠ x))
  have hS_nd : S.Nodup := (List.nodup_finRange n).filter _
  have hS_len : S.length = n - 1 := by
    have hp := filter_length_partition5 (List.finRange n) (fun y => decide (y ≠ x))
    have hx_only : ((List.finRange n).filter (fun y => !decide (y ≠ x))).length = 1 := by
      have heq : ((List.finRange n).filter (fun y => !decide (y ≠ x))).length = ([x] : List (Fin n)).length := by
        apply nodup_length_eq_of_mem_iff5 ((List.nodup_finRange n).filter _) (by simp)
        intro y
        simp only [List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
          decide_eq_false_iff_not, Classical.not_not, List.mem_singleton]
      simpa using heq
    have hfr : (List.finRange n).length = n := List.length_finRange
    have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
    dsimp only [S]
    omega
  let p : Fin n → Bool := fun y => decide (P.rank x y ≤ k)
  have hpart := filter_length_partition5 S p
  have hA_eq : S.filter p = (List.finRange n).filter (fun y => decide (y ≠ x ∧ P.rank x y ≤ k)) := by
    dsimp only [S, p]
    rw [List.filter_filter]
    congr 1; funext y
    cases h1 : decide (y ≠ x) <;> cases h2 : decide (P.rank x y ≤ k) <;> simp_all
  have hA_le : (S.filter p).length ≤ k := by
    apply inj_list_len_le_range5 (S.filter p) (hS_nd.filter p) (P.rank x)
      (fun a _ b _ => P.valid.2.2 x a b) 1 k
    intro a ha
    have ha' := List.mem_filter.mp ha
    have hax : a ≠ x := by simpa [S] using (List.mem_filter.mp ha'.1).2
    have hle : P.rank x a ≤ k := by simpa [p] using ha'.2
    have hpos := (P.valid.2.1 x a hax).1
    omega
  have hB_le : (S.filter (fun y => !p y)).length ≤ n - 1 - k := by
    apply inj_list_len_le_range5 (S.filter (fun y => !p y)) (hS_nd.filter _) (P.rank x)
      (fun a _ b _ => P.valid.2.2 x a b) (k + 1) (n - 1 - k)
    intro a ha
    have ha' := List.mem_filter.mp ha
    have hax : a ≠ x := by simpa [S] using (List.mem_filter.mp ha'.1).2
    have hgt : ¬ P.rank x a ≤ k := by simpa [p] using ha'.2
    have hbd := (P.valid.2.1 x a hax).2
    omega
  rw [← hA_eq]
  omega

/-- **`r ≤ 3` `0-Asym` `S₁₁` Degree Bound (`even_r3_S11_bound`)**:
    In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    if `v ∈ V₁` has `d_N(v) ≥ 2` (`b := m1Partner v`), `a ∈ V₁` satisfies `d_N(a) ≤ 1 ∧ d_N(m1Partner a) ≤ 1`
    (`a ∈ S₁₁`, `ma := m1Partner a`), and `{a, b} ∈ H_{m-1}`:
    1. In general, `deg_H(ma) ≤ m + 2 - d_N(v)` (where `deg_H` counts `y ∈ V₁ \ {ma}` with `{ma, y} ∈ H_{m-1}`,
       including `a = m1Partner ma`);
    2. If `¬ (P'.rank ma b ≤ m - 1 ∧ P'.rank b ma ≤ m - 1)` (in particular, if `ma` has no `H_{m-1}` edges to `B`),
       then `deg_H(ma) ≤ m + 1 - d_N(v)`. -/
theorem even_r3_S11_bound {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (v a : Fin (2 * m)) (hv : v.val < 2 * t) (ha : a.val < 2 * t)
    (hdNv : 2 ≤ ((List.finRange (2 * m)).filter (fun u =>
      decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u v ≤ m - 1))).length)
    (ha_S11_1 : ((List.finRange (2 * m)).filter (fun u =>
      decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u a ≤ m - 1))).length ≤ 1)
    (ha_S11_2 : ((List.finRange (2 * m)).filter (fun u =>
      decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u (m1Partner a) ≤ m - 1))).length ≤ 1)
    (hab_H : P'.rank a (m1Partner v) ≤ m - 1 ∧ P'.rank (m1Partner v) a ≤ m - 1) :
    let htV : 2 * t ≤ 2 * m := by omega
    let V1 := v1List5 t htV
    let b := m1Partner v
    let ma := m1Partner a
    let dNv := ((List.finRange (2 * m)).filter (fun u =>
      decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u v ≤ m - 1))).length
    let degH_ma := (V1.filter (fun y =>
      decide (y ≠ ma ∧ P'.rank ma y ≤ m - 1 ∧ P'.rank y ma ≤ m - 1))).length
    degH_ma ≤ m + 2 - dNv ∧
    (¬ (P'.rank ma b ≤ m - 1 ∧ P'.rank b ma ≤ m - 1) → degH_ma ≤ m + 1 - dNv) := by
  intro htV V1 b ma dNv degH_ma
  have ha_ne_v : a ≠ v := fun h => by rw [h] at ha_S11_1; omega
  have hma_ne_v : ma ≠ v := fun h => by
    dsimp only [ma] at h; rw [h] at ha_S11_2; omega
  have ha_ne_b : a ≠ b := fun h => hma_ne_v (by
    have := congrArg m1Partner h; dsimp only [ma, b] at this; rwa [m1Partner_involution] at this)
  have hma_ne_b : ma ≠ b := fun h => ha_ne_v (by
    have := congrArg m1Partner h; dsimp only [ma, b] at this
    rwa [m1Partner_involution, m1Partner_involution] at this)
  have hv_ne_b : v ≠ b := (m1Partner_ne_self5 v).symm
  have ha_ne_ma : a ≠ ma := (m1Partner_ne_self5 a).symm
  let H_ma := V1.filter (fun y => decide (y ≠ ma ∧ P'.rank ma y ≤ m - 1 ∧ P'.rank y ma ≤ m - 1))
  have hH_nd : H_ma.Nodup := (nodup_v1List5 htV).filter _
  let H_sub := H_ma.filter (fun y => decide (y ≠ b))
  have hsub_nd : H_sub.Nodup := hH_nd.filter _
  let R := H_sub.map m1Partner
  have hR_nd : R.Nodup := by
    apply nodup_map_on5 hsub_nd
    intro x _ y _ hxy
    have := congrArg m1Partner hxy
    rwa [m1Partner_involution x, m1Partner_involution y] at this
  have hR_reach : ∀ w ∈ R, ∃ p0 ps, IsZeroAsymAltPath P' t v w p0 ps := by
    intro w hw
    obtain ⟨y, hy_mem, rfl⟩ := List.mem_map.mp hw
    have hy_f1 := List.mem_filter.mp hy_mem
    have hy_nb : y ≠ b := decide_eq_true_eq.mp hy_f1.2
    have hy_f2 := List.mem_filter.mp hy_f1.1
    have hy_lt : y.val < 2 * t := (mem_v1List5 htV y).mp hy_f2.1
    have hy_prop := decide_eq_true_eq.mp hy_f2.2
    have hy_nma : y ≠ ma := hy_prop.1
    by_cases hya : y = a
    · rw [hya]
      refine ⟨(v, b), [(a, ma)], rfl, by simp [lastW, ma], ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hv, rfl⟩
        · rw [List.mem_singleton.mp hp']; exact ⟨ha, rfl⟩
      · simp only [pairsVerts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hv_ne_b, ha_ne_v.symm, hma_ne_v.symm⟩, ⟨ha_ne_b.symm, hma_ne_b.symm⟩, ha_ne_ma⟩
      · intro ab hab
        simp only [internalBridges, List.mem_singleton] at hab
        subst hab; exact ⟨hab_H.2, hab_H.1⟩
    · by_cases hyv : y = v
      · rw [hyv]
        refine ⟨(v, b), [], rfl, by simp [lastW, b], ?_, ?_, fun ab hab => by cases hab⟩
        · intro p hp; rw [List.mem_singleton.mp hp]; exact ⟨hv, rfl⟩
        · simp only [pairsVerts, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
            not_false_eq_true, List.nodup_nil, and_true]
          exact hv_ne_b
      · have hmy_nv : m1Partner y ≠ v := fun h => hy_nb (by
          have := congrArg m1Partner h; dsimp only [b]; rwa [m1Partner_involution] at this)
        have hmy_nb : m1Partner y ≠ b := fun h => hyv (by
          have := congrArg m1Partner h; dsimp only [b] at this
          rwa [m1Partner_involution, m1Partner_involution] at this)
        have hmy_na : m1Partner y ≠ a := fun h => hy_nma (by
          have := congrArg m1Partner h; dsimp only [ma]; rwa [m1Partner_involution] at this)
        have hmy_nma : m1Partner y ≠ ma := fun h => hya (by
          have := congrArg m1Partner h; dsimp only [ma] at this
          rwa [m1Partner_involution, m1Partner_involution] at this)
        have hy_nmy : y ≠ m1Partner y := (m1Partner_ne_self5 y).symm
        refine ⟨(v, b), [(a, ma), (y, m1Partner y)], rfl, by simp [lastW], ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp1
          · exact ⟨hv, rfl⟩
          · rcases List.mem_cons.mp hp1 with rfl | hp2
            · exact ⟨ha, rfl⟩
            · rw [List.mem_singleton.mp hp2]; exact ⟨hy_lt, rfl⟩
        · simp only [pairsVerts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_or, List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨hv_ne_b, ha_ne_v.symm, hma_ne_v.symm, Ne.symm hyv, hmy_nv.symm⟩,
            ⟨ha_ne_b.symm, hma_ne_b.symm, hy_nb.symm, hmy_nb.symm⟩,
            ⟨ha_ne_ma, Ne.symm hya, hmy_na.symm⟩,
            ⟨hy_nma.symm, hmy_nma.symm⟩, hy_nmy⟩
        · intro ab hab
          simp only [internalBridges, List.mem_cons, List.not_mem_nil, or_false] at hab
          rcases hab with rfl | rfl
          · exact ⟨hab_H.2, hab_H.1⟩
          · exact hy_prop.2
  have hdNv_le : dNv ≤ m - 1 :=
    (even_dual_sided_rank_slot hm ht P' hno hM1 hUH hpiv hCaseIb v hv (by change 1 ≤ dNv; omega)).1
  have hR_bd' : R.length ≤ m + 1 - dNv :=
    even_zeroAsym_reach_bound hm ht P' hno hM1 hUH hpiv hCaseIb v hv hdNv R hR_nd hR_reach
  have hpart := filter_length_partition5 H_ma (fun y => decide (y ≠ b))
  have hnot_b_le : (H_ma.filter (fun y => !decide (y ≠ b))).length ≤ 1 := by
    change (H_ma.filter (fun y => !decide (y ≠ b))).length ≤ ([b] : List (Fin (2 * m))).length
    apply list_nodup_length_le (hH_nd.filter _)
    intro y hy
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not,
      List.mem_singleton] at hy ⊢
    exact hy.2
  have hR_len : R.length = H_sub.length := List.length_map _
  have hsub_part : H_sub.length + (H_ma.filter (fun y => !decide (y ≠ b))).length = H_ma.length := hpart
  have hdeg_eq : degH_ma = H_ma.length := rfl
  rw [hdeg_eq]
  refine ⟨by omega, fun hno_mb => ?_⟩
  have hsub_eq : H_sub.length = H_ma.length := by
    apply nodup_length_eq_of_mem_iff5 hsub_nd hH_nd
    intro y
    simp only [H_sub, H_ma, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun ⟨hy, _⟩ => hy
    · intro hy
      refine ⟨hy, fun heq => hno_mb ?_⟩
      rw [← heq]
      exact hy.2.2
  omega

/-- **Per-Vertex `U₀(x) ∪ N⁻_{nonH}(x)` Dual-Slot Bound (`even_dual_u0_nonH_slot`)**:
    In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    for every `x ∈ V₁`, letting `N_x := {u ∈ U₀ : P'.rank u x ≤ m - 1}` and
    `N⁻_{nonH}(x) := {w ∈ V₁ \ {x} : P'.rank w x ≤ m - 1 ∧ m ≤ P'.rank x w}`,
    whenever `1 ≤ N_x.length + N⁻_{nonH}(x).length`:
    1. `N_x.length + N⁻_{nonH}(x).length ≤ m - 1`,
    2. `∃ y₀ ∈ N_x ++ N⁻_{nonH}(x), P'.rank x y₀ ≤ 2 * m - N_x.length - N⁻_{nonH}(x).length`. -/
theorem even_dual_u0_nonH_slot {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (x : Fin (2 * m)) (hx : x.val < 2 * t)
    (hpos : 1 ≤
      ((List.finRange (2 * m)).filter (fun u =>
        decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u x ≤ m - 1))).length +
      ((v1List5 t (by omega)).filter (fun w =>
        decide (w ≠ x ∧ P'.rank w x ≤ m - 1 ∧ m ≤ P'.rank x w))).length) :
    let htV : 2 * t ≤ 2 * m := by omega
    let Nx := (List.finRange (2 * m)).filter (fun u =>
      decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u x ≤ m - 1))
    let Nnh := (v1List5 t htV).filter (fun w =>
      decide (w ≠ x ∧ P'.rank w x ≤ m - 1 ∧ m ≤ P'.rank x w))
    Nx.length + Nnh.length ≤ m - 1 ∧
    ∃ y0 ∈ Nx ++ Nnh, P'.rank x y0 ≤ 2 * m - Nx.length - Nnh.length := by
  intro htV Nx Nnh
  let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have hNx_nd : Nx.Nodup := (List.nodup_finRange (2 * m)).filter _
  have hNnh_nd : Nnh.Nodup := (nodup_v1List5 htV).filter _
  have hall_nd : (Nx ++ Nnh).Nodup := by
    rw [List.nodup_append]
    refine ⟨hNx_nd, hNnh_nd, fun a ha b hb heq => ?_⟩
    subst heq
    have ha_i := decide_eq_true_eq.mp (List.mem_filter.mp ha).2
    have hb_i := (mem_v1List5 htV a).mp (List.mem_filter.mp hb).1
    omega
  have hz_nmem : z ∉ Nx ++ Nnh := by
    intro hm_z
    rcases List.mem_append.mp hm_z with h1 | h2
    · have h1_i := decide_eq_true_eq.mp (List.mem_filter.mp h1).2
      simp [z] at h1_i
    · have h2_i := (mem_v1List5 htV z).mp (List.mem_filter.mp h2).1
      simp [z] at h2_i; omega
  have hz_all_nd : (z :: (Nx ++ Nnh)).Nodup := List.nodup_cons.mpr ⟨hz_nmem, hall_nd⟩
  have hne_x : ∀ y ∈ Nx ++ Nnh, y ≠ x := by
    intro y hy
    rcases List.mem_append.mp hy with h1 | h2
    · have h1_i := decide_eq_true_eq.mp (List.mem_filter.mp h1).2
      intro heq; subst heq; omega
    · exact (decide_eq_true_eq.mp (List.mem_filter.mp h2).2).1
  have hge_m : ∀ y ∈ z :: (Nx ++ Nnh), m ≤ P'.rank x y ∧ P'.rank x y < m + m := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · have hnz := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb x hx
      have hne : z ≠ x := fun h => by have := congrArg Fin.val h; dsimp only [z] at this; omega
      have hbd := (P'.valid.2.1 x z hne).2
      change m ≤ P'.rank x z at hnz
      omega
    · have hbd := (P'.valid.2.1 x y (hne_x y hy')).2
      rcases List.mem_append.mp hy' with h1 | h2
      · have h1_i := decide_eq_true_eq.mp (List.mem_filter.mp h1).2
        have hge : m ≤ P'.rank x y := by
          apply Classical.byContradiction; intro hlt
          exact hpiv y x h1_i.1 hx ⟨h1_i.2.2, by omega⟩
        omega
      · have h2_i := decide_eq_true_eq.mp (List.mem_filter.mp h2).2
        omega
  have hlen_bd : (z :: (Nx ++ Nnh)).length ≤ m :=
    inj_list_len_le_range5 (z :: (Nx ++ Nnh)) hz_all_nd (fun y => P'.rank x y)
      (fun a _ b _ => P'.valid.2.2 x a b) m m hge_m
  simp only [List.length_cons, List.length_append] at hlen_bd
  have hlen_pos : 1 ≤ (Nx ++ Nnh).length := by rw [List.length_append]; exact hpos
  obtain ⟨y0, hy0, hy0_le, _⟩ := even_exists_min_rank_le P' x (Nx ++ Nnh) hall_nd hlen_pos hne_x
  rw [List.length_append] at hy0_le
  exact ⟨by omega, y0, hy0, by omega⟩

/-- **Global Tail-Slot Identity (`even_tail_slot_identity`)**:
    In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    with `degH(x)` counting `y ∈ V₁ \ {x}` forming an `H_{m-1}` edge with `x` (including `m1Partner x`),
    `d_in(x) = |{w ∈ V₁ \ {x} : P'.rank w x ≤ m - 1 ∧ m ≤ P'.rank x w}|`,
    `d_N(x) = |{u ∈ U₀ : P'.rank u x ≤ m - 1}|`, and `K = ∑_{a ∈ V₁} |U_a|`:
    **`∑_{x ∈ V₁} (d_N(x) + d_in(x) + degH(x)) + K = 2 * t * (m - 1) + (2 * m - 2 * t - 1) * (m - 2)`**. -/
theorem even_tail_slot_identity {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    let dN (x : Fin (2 * m)) := (U0.filter (fun u => decide (P'.rank u x ≤ m - 1))).length
    let d_in (x : Fin (2 * m)) :=
      (V1.filter (fun w => decide (w ≠ x ∧ P'.rank w x ≤ m - 1 ∧ m ≤ P'.rank x w))).length
    let degH (x : Fin (2 * m)) :=
      (V1.filter (fun y => decide (y ≠ x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length
    let K := (V1.map (fun a => (U0.filter (fun u => decide (P'.rank a u ≤ m - 1))).length)).sum
    (V1.map (fun x => dN x + d_in x + degH x)).sum + K =
      2 * t * (m - 1) + (2 * m - 2 * t - 1) * (m - 2) := by
  intro htV V1 U0 dN d_in degH K
  let d_out (x : Fin (2 * m)) :=
    (V1.filter (fun y => decide (y ≠ x ∧ P'.rank x y ≤ m - 1 ∧ m ≤ P'.rank y x))).length
  let Ua (x : Fin (2 * m)) := (U0.filter (fun u => decide (P'.rank x u ≤ m - 1))).length
  have hper_x : ∀ x ∈ V1, degH x + d_out x + Ua x = m - 1 := by
    intro x hx
    have hx_lt := (mem_v1List5 htV x).mp hx
    have hnz := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb x hx_lt
    let topX := (List.finRange (2 * m)).filter (fun y => decide (y ≠ x ∧ P'.rank x y ≤ m - 1))
    have htop_len : topX.length = m - 1 := rank_filter_le_len5 P' x (m - 1) (by omega)
    have htop_nd : topX.Nodup := (List.nodup_finRange (2 * m)).filter _
    have hp1 := filter_length_partition5 topX (fun y => decide (y.val < 2 * t))
    have hU_eq : (topX.filter (fun y => !decide (y.val < 2 * t))).length = Ua x := by
      apply nodup_length_eq_of_mem_iff5 (htop_nd.filter _) (nodup_u0List5.filter _)
      intro u
      simp only [topX, List.mem_filter, List.mem_finRange, true_and, mem_u0List5,
        decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
      constructor
      · rintro ⟨⟨_, hr⟩, hge⟩
        have hne_z : u.val ≠ 2 * m - 1 := fun h => by
          have hue : u = ⟨2 * m - 1, by omega⟩ := Fin.ext h
          rw [hue] at hr; omega
        exact ⟨⟨hge, by omega⟩, hr⟩
      · rintro ⟨⟨hge, _⟩, hr⟩
        exact ⟨⟨fun h => by subst h; omega, hr⟩, hge⟩
    have hp2 := filter_length_partition5 (topX.filter (fun y => decide (y.val < 2 * t)))
      (fun y => decide (P'.rank y x ≤ m - 1))
    have hH_eq : ((topX.filter (fun y => decide (y.val < 2 * t))).filter
        (fun y => decide (P'.rank y x ≤ m - 1))).length = degH x := by
      apply nodup_length_eq_of_mem_iff5 ((htop_nd.filter _).filter _) ((nodup_v1List5 htV).filter _)
      intro y
      simp only [topX, List.mem_filter, List.mem_finRange, true_and, mem_v1List5,
        decide_eq_true_eq]
      exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h3, h1, h2, h4⟩,
        fun ⟨h3, h1, h2, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
    have hO_eq : ((topX.filter (fun y => decide (y.val < 2 * t))).filter
        (fun y => !decide (P'.rank y x ≤ m - 1))).length = d_out x := by
      apply nodup_length_eq_of_mem_iff5 ((htop_nd.filter _).filter _) ((nodup_v1List5 htV).filter _)
      intro y
      simp only [topX, List.mem_filter, List.mem_finRange, true_and, mem_v1List5,
        decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h3, h1, h2, by omega⟩,
        fun ⟨h3, h1, h2, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, by omega⟩⟩
    omega
  have hsum_row : (V1.map degH).sum + (V1.map d_out).sum + K = 2 * t * (m - 1) := by
    have h1 : (V1.map (fun x => degH x + d_out x + Ua x)).sum = (V1.map (fun _ => m - 1)).sum := by
      congr 1; exact List.map_congr_left hper_x
    rw [sum_map_add5, sum_map_add5, sum_map_const5, length_v1List5 htV] at h1
    exact h1
  have hd_swap : (V1.map d_in).sum = (V1.map d_out).sum := by
    let p_in : Fin (2 * m) → Fin (2 * m) → Bool := fun x w =>
      decide (w ≠ x ∧ P'.rank w x ≤ m - 1 ∧ m ≤ P'.rank x w)
    have hL : (V1.map d_in).sum = (V1.map (fun x => (V1.filter (fun w => p_in x w)).length)).sum := rfl
    have hR : (V1.map d_out).sum = (V1.map (fun w => (V1.filter (fun x => p_in x w)).length)).sum := by
      congr 1; apply List.map_congr_left; intro w _
      apply nodup_length_eq_of_mem_iff5 ((nodup_v1List5 htV).filter _) ((nodup_v1List5 htV).filter _)
      intro x
      simp only [p_in, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨hx, h1, h2, h3⟩ => ⟨hx, h1.symm, h2, h3⟩,
        fun ⟨hx, h1, h2, h3⟩ => ⟨hx, h1.symm, h2, h3⟩⟩
    rw [hL, hR, sum_map_countP_swap5]
  have hdN_sum : (V1.map dN).sum = (2 * m - 2 * t - 1) * (m - 2) := by
    obtain ⟨f, hf_prop, _, hf_surj⟩ :=
      caseIb_rank1_bijection5 hm ht P' hno hM1 hUH hpiv hCaseIb
    rw [sum_map_countP_swap5 V1 U0 (fun x u => decide (P'.rank u x ≤ m - 1))]
    have hper_u : ∀ u ∈ U0, (V1.filter (fun x => decide (P'.rank u x ≤ m - 1))).length = m - 2 := by
      intro u hu
      have hu_i := (mem_u0List5 u).mp hu
      obtain ⟨u_pre, hup1, hup2, hup_f⟩ := hf_surj u hu_i.1 hu_i.2
      have hup_prop := hf_prop u_pre hup1 hup2
      rw [hup_f] at hup_prop
      have hall := rank_filter_le_len5 P' u (m - 1) (by omega)
      let all := (List.finRange (2 * m)).filter (fun x => decide (x ≠ u ∧ P'.rank u x ≤ m - 1))
      let Av1 := V1.filter (fun x => decide (P'.rank u x ≤ m - 1))
      have heq : all.length = (u_pre :: Av1).length := by
        apply nodup_length_eq_of_mem_iff5 ((List.nodup_finRange _).filter _)
        · refine List.nodup_cons.mpr ⟨fun hm => ?_, (nodup_v1List5 htV).filter _⟩
          have hm' := (mem_v1List5 htV u_pre).mp (List.mem_filter.mp hm).1
          omega
        · intro x
          rw [List.mem_cons]
          simp only [Av1, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          constructor
          · rintro ⟨hx_ne, hx_rk⟩
            by_cases hx_lt : x.val < 2 * t
            · exact Or.inr ⟨(mem_v1List5 htV x).mpr hx_lt, hx_rk⟩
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
            · have hx_lt := (mem_v1List5 htV x).mp hx_v1
              exact ⟨fun h => by subst h; omega, hx_rk⟩
      rw [List.length_cons] at heq
      dsimp only [all, Av1] at heq
      rw [hall] at heq
      omega
    have hsum : (U0.map (fun u => (V1.filter (fun x => decide (P'.rank u x ≤ m - 1))).length)).sum =
        (U0.map (fun _ => m - 2)).sum := by
      congr 1; exact List.map_congr_left hper_u
    rw [hsum, sum_map_const5, length_u0List5 (by omega) (by omega)]
  rw [sum_map_add5, sum_map_add5]
  omega

/-- **Cross-Component `D_{m-1}` Bridge Pigeonhole (`even_cross_bridge_pigeonhole`)**:
    In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    for any bipartition `S₁ : Fin (2 * m) → Bool` and any list `R` of vertices `w ∈ V₁` with `S₁ w = true`:
    `R.length * (m - 1 - S₁L.length) ≤ ∑_{x ∈ S₂L} |{w ∈ R : P'.rank w x ≤ m - 1}|`,
    where `S₁L = V₁.filter S₁` and `S₂L = V₁.filter (fun x => !S₁ x)`. -/
theorem even_cross_bridge_pigeonhole {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (S1 : Fin (2 * m) → Bool)
    (R : List (Fin (2 * m)))
    (hR_S1 : ∀ w ∈ R, w.val < 2 * t ∧ S1 w = true) :
    let htV : 2 * t ≤ 2 * m := by omega
    let V1 := v1List5 t htV
    let S1L := V1.filter S1
    let S2L := V1.filter (fun x => !S1 x)
    R.length * (m - 1 - S1L.length) ≤
      (S2L.map (fun x => (R.filter (fun w => decide (P'.rank w x ≤ m - 1))).length)).sum := by
  intro htV V1 S1L S2L
  have hS1L_nd : S1L.Nodup := (nodup_v1List5 htV).filter _
  have hS2L_nd : S2L.Nodup := (nodup_v1List5 htV).filter _
  have hper_w : ∀ w ∈ R,
      m - 1 - S1L.length ≤ (S2L.filter (fun x => decide (P'.rank w x ≤ m - 1))).length := by
    intro w hw
    have hw_i := hR_S1 w hw
    have hnz := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb w hw_i.1
    have hUa := even_Ua_card_le_one hm ht P' hno hM1 hUH hpiv hCaseIb w hw_i.1
    let topW := (List.finRange (2 * m)).filter (fun y => decide (y ≠ w ∧ P'.rank w y ≤ m - 1))
    have htop_len : topW.length = m - 1 := rank_filter_le_len5 P' w (m - 1) (by omega)
    have htop_nd : topW.Nodup := (List.nodup_finRange (2 * m)).filter _
    have hp1 := filter_length_partition5 topW (fun y => decide (y.val < 2 * t))
    have hU_le : (topW.filter (fun y => !decide (y.val < 2 * t))).length ≤ 1 := by
      have hle : (topW.filter (fun y => !decide (y.val < 2 * t))).length ≤
          ((List.finRange (2 * m)).filter (fun u => decide (2 * t ≤ u.val ∧ P'.rank w u ≤ m - 1))).length := by
        apply list_nodup_length_le (htop_nd.filter _)
        intro u hu
        simp only [topW, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hu ⊢
        exact ⟨hu.2, hu.1.2⟩
      omega
    have hp2 := filter_length_partition5 (topW.filter (fun y => decide (y.val < 2 * t))) S1
    have hS1_le : ((topW.filter (fun y => decide (y.val < 2 * t))).filter S1).length ≤ S1L.length - 1 := by
      have hw_in_S1L : w ∈ S1L := by
        rw [List.mem_filter, mem_v1List5 htV]
        exact hw_i
      have hle : ((topW.filter (fun y => decide (y.val < 2 * t))).filter S1).length ≤
          (S1L.erase w).length := by
        apply list_nodup_length_le ((htop_nd.filter _).filter _)
        intro y hy
        simp only [topW, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hy
        exact (List.Nodup.mem_erase_iff hS1L_nd).mpr
          ⟨hy.1.1.1, List.mem_filter.mpr ⟨(mem_v1List5 htV y).mpr hy.1.2, hy.2⟩⟩
      rw [List.length_erase_of_mem hw_in_S1L] at hle
      exact hle
    have hS2_eq : ((topW.filter (fun y => decide (y.val < 2 * t))).filter (fun y => !S1 y)).length =
        (S2L.filter (fun x => decide (P'.rank w x ≤ m - 1))).length := by
      apply nodup_length_eq_of_mem_iff5 ((htop_nd.filter _).filter _) (hS2L_nd.filter _)
      intro x
      simp only [topW, S2L, V1, List.mem_filter, List.mem_finRange, true_and, mem_v1List5,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨_, hr⟩, hx_lt⟩, hx_s2⟩
        exact ⟨⟨hx_lt, hx_s2⟩, hr⟩
      · rintro ⟨⟨hx_lt, hx_s2⟩, hr⟩
        have hxw : x ≠ w := fun h => by
          rw [h, hw_i.2] at hx_s2
          cases hx_s2
        exact ⟨⟨⟨hxw, hr⟩, hx_lt⟩, hx_s2⟩
    have hw_pos : 1 ≤ S1L.length := List.length_pos_of_mem (List.mem_filter.mpr ⟨(mem_v1List5 htV w).mpr hw_i.1, hw_i.2⟩)
    omega
  have hsum_lb := sum_map_le_of_le5 R (fun _ => m - 1 - S1L.length)
    (fun w => (S2L.filter (fun x => decide (P'.rank w x ≤ m - 1))).length) hper_w
  rw [sum_map_const5, sum_map_countP_swap5 R S2L (fun w x => decide (P'.rank w x ≤ m - 1))] at hsum_lb
  exact hsum_lb

/-- **Corollary (`even_cross_bridge_pigeonhole_ge2`)**:
    If `S₂L.length < R.length * (m - 1 - S₁L.length)` under the hypotheses of
    `even_cross_bridge_pigeonhole`, then there exists `x ∈ S₂L` receiving `≥ 2` incoming bridges from `R`. -/
theorem even_cross_bridge_pigeonhole_ge2 {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (S1 : Fin (2 * m) → Bool)
    (R : List (Fin (2 * m)))
    (hR_S1 : ∀ w ∈ R, w.val < 2 * t ∧ S1 w = true)
    (hlt : (v1List5 t (by omega) |>.filter (fun x => !S1 x)).length <
      R.length * (m - 1 - (v1List5 t (by omega) |>.filter S1).length)) :
    ∃ x ∈ (v1List5 t (by omega) |>.filter (fun x => !S1 x)),
      2 ≤ (R.filter (fun w => decide (P'.rank w x ≤ m - 1))).length := by
  have hpig := even_cross_bridge_pigeonhole hm ht P' hno hM1 hUH hpiv hCaseIb S1 R hR_S1
  dsimp only at hpig
  let S2L := (v1List5 t (by omega)).filter (fun x => !S1 x)
  have hpig' : R.length * (m - 1 - ((v1List5 t (by omega)).filter S1).length) ≤
      (S2L.map (fun x => (R.filter (fun w => decide (P'.rank w x ≤ m - 1))).length)).sum := hpig
  apply Classical.byContradiction
  intro hnone
  have hle1 : ∀ x ∈ S2L, (R.filter (fun w => decide (P'.rank w x ≤ m - 1))).length ≤ 1 := by
    intro x hx
    apply Classical.byContradiction
    intro hgt
    exact hnone ⟨x, hx, by omega⟩
  have hsum_ub := sum_map_le_of_le5 S2L
    (fun x => (R.filter (fun w => decide (P'.rank w x ≤ m - 1))).length) (fun _ => 1) hle1
  rw [sum_map_const5, Nat.mul_one] at hsum_ub
  change S2L.length < _ at hlt
  omega

end StableRoommates
