module

public import FanelliMoscardelli.Problem2_Defs
public import FanelliMoscardelli.Problem2_Bounds
public import FanelliMoscardelli.Problem2_Upper_Tutte
public import FanelliMoscardelli.Problem2_Upper
public import FanelliMoscardelli.Problem2_Upper_CaseIb
public import FanelliMoscardelli.Problem2_Upper_UltraIb
public import FanelliMoscardelli.Problem2_Upper_Bridge
public import FanelliMoscardelli.Problem2_Round4_Forcing
public import FanelliMoscardelli.Problem2_Round6_HmForcing
public import FanelliMoscardelli.Problem2_Round7_Dichotomy

/-!
# Problem 2 Round 7 — Breakthrough 7B: Full Closure of `t = m - 2` (`m ≥ 7`) & Disproof of `#7848`

Formalizes in pure Lean 4 core (`Init` only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`):
1. **`even_ultra_ib_t_m_sub_2`**: Closes `t = m - 2, s = 3` in Ultra-Rigid Case Ib for ALL `m ≥ 7`
   via the two-case 1-step contradiction (`w_y ∈ A` vs `w_y ∈ C_j ≅ K_{q_j, q_j}`).
2. **`even_allProfiles_m_ge_7`**: Every strict profile on `2 * m` agents (`7 ≤ m`) admits an
   `(m - 1)`-stable matching (`allProfilesAdmitKStable (2 * m) (m - 1)`).
3. **`allProfiles_ge_13` & `exact_threshold_ge_13`**: Closes ALL `N ≥ 13` (even and odd) at exact
   threshold `isMinThreshold N (ceilHalf N - 1)`.
4. **`disprove_fanelli_moscardelli` & `disprove_upstream_stability_threshold`**:
   Complete machine-verified refutation `¬ FanelliMoscardelliConjecture` and
   `¬ UpstreamMirror.StabilityThresholdTight` (Issue #7848).
-/

@[expose] public section

namespace StableRoommates

private theorem m1Partner_ne_self_disproof {m : Nat} (x : Fin (2 * m)) : m1Partner x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  by_cases he : x.val % 2 = 0 <;> simp [m1Partner, he] at hv <;> omega

private theorem m1Partner_ranks_disproof {m t : Nat} (ht : 2 * t ≤ 2 * m) (P' : PrefProfile (2 * m))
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

private theorem stdM1_cl_disproof {m t : Nat} (ht : 2 * t ≤ 2 * m) :
    ∀ x : Fin (2 * m), x.val < 2 * t →
      ((stdM1Matching m t ht).partner x).val < 2 * t ∧ (stdM1Matching m t ht).partner x ≠ x := by
  intro x hx
  simp only [stdM1Matching, hx, ↓reduceIte]
  exact ⟨m1Partner_lt hx, m1Partner_ne_self_disproof x⟩

private theorem stdM1_H_disproof {m t : Nat} (ht : 2 * t ≤ 2 * m) (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1) :
    ∀ x : Fin (2 * m), x.val < 2 * t →
      P'.rank x ((stdM1Matching m t ht).partner x) ≤ m - 1 ∧
      P'.rank ((stdM1Matching m t ht).partner x) x ≤ m - 1 := by
  intro x hx
  simp only [stdM1Matching, hx, ↓reduceIte]
  exact m1Partner_ranks_disproof ht P' hM1 hx

private theorem exists_u0_rank_le_2m2_disproof {m t : Nat} (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (x : Fin (2 * m)) (hx : x.val < 2 * t) :
    ∃ u0 : Fin (2 * m), 2 * t ≤ u0.val ∧ u0.val < 2 * m - 1 ∧ P'.rank x u0 ≤ 2 * m - 2 := by
  let u1 : Fin (2 * m) := ⟨2 * t, by omega⟩
  let u2 : Fin (2 * m) := ⟨2 * t + 1, by omega⟩
  have h12 : u1 ≠ u2 := fun h => by
    have := congrArg Fin.val h; simp [u1, u2] at this
  by_cases h1 : P'.rank x u1 ≤ 2 * m - 2
  · exact ⟨u1, by simp [u1], by simp [u1]; omega, h1⟩
  · have hne_ux1 : u1 ≠ x := fun h => by have hv := congrArg Fin.val h; simp [u1] at hv; omega
    have hbd1 := (P'.valid.2.1 x u1 hne_ux1).2
    have hr1 : P'.rank x u1 = 2 * m - 1 := by omega
    have hne_ux2 : u2 ≠ x := fun h => by have hv := congrArg Fin.val h; simp [u2] at hv; omega
    have hbd2 := (P'.valid.2.1 x u2 hne_ux2).2
    have hneq : P'.rank x u2 ≠ P'.rank x u1 := fun h => h12 (P'.valid.2.2 x u2 u1 h).symm
    exact ⟨u2, by simp [u2], by simp [u2]; omega, by omega⟩

private theorem not_adj_outside_comp {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (L R : List (Fin (2 * m)))
    (hL_lt : ∀ v ∈ L, v.val < 2 * t) (hR_lt : ∀ v ∈ R, v.val < 2 * t)
    (hL_m1 : ∀ v ∈ L, m1Partner v ∈ R) (hR_m1 : ∀ v ∈ R, m1Partner v ∈ L)
    (hLR : ∀ u ∈ L, ∀ v ∈ R, adjH7 P' u v)
    {y b v : Fin (2 * m)}
    (hCR : ∀ z : Fin (2 * m), z ∈ reachList7 (by omega : 2 * t ≤ 2 * m) P' y ↔ z ∈ L ∨ z ∈ R)
    (hyL : y ∈ L) (hbR : b ∈ R)
    (hv : v.val < 2 * t) (hvnL : v ∉ L) (hvnR : v ∉ R) :
    ¬ adjH7 P' b v := by
  intro hbv
  have htV : 2 * t ≤ 2 * m := by omega
  have hy_lt := hL_lt y hyL
  have hb_lt := hR_lt b hbR
  have hyb := hLR y hyL b hbR
  have hvy : v ≠ y := fun h => hvnL (h ▸ hyL)
  have hvm : v ≠ m1Partner y := fun h => hvnR (h ▸ hL_m1 y hyL)
  let stdM := stdM1Matching m t htV
  have h2 := two_step_closure_of_matching hm ht P' hno hUH hpiv hCaseIb stdM
    (stdM1_cl_disproof htV) (stdM1_H_disproof htV P' hM1)
    y b v hy_lt hb_lt hv hyb.1 hbv.1 hvy (by simpa [stdM, stdM1Matching, hy_lt] using hvm)
    ⟨hyb.2.1, hyb.2.2⟩ ⟨hbv.2.1, hbv.2.2⟩
  simp only [stdM, stdM1Matching, hv, ↓reduceIte] at h2
  have hmv_ne_y : m1Partner v ≠ y := fun h => hvm (by
    have := congrArg m1Partner h; rwa [m1Partner_involution v] at this)
  have hmv_inC : m1Partner v ∈ reachList7 htV P' y := by
    simp only [reachList7, List.mem_filter, decide_eq_true_eq]
    refine ⟨?_, Or.inr (Or.inl ⟨hmv_ne_y.symm, h2.1⟩)⟩
    dsimp [v1List5]
    exact List.mem_map.mpr ⟨⟨(m1Partner v).val, m1Partner_lt hv⟩, List.mem_finRange _, Fin.ext rfl⟩
  rcases (hCR (m1Partner v)).mp hmv_inC with hmL | hmR
  · exact hvnR (by simpa [m1Partner_involution] using hL_m1 _ hmL)
  · exact hvnL (by simpa [m1Partner_involution] using hR_m1 _ hmR)

private theorem lt_2m_sub1_dp {m : Nat} (hm : 3 ≤ m) : 2 * m - 1 < 2 * m := by
  omega

private theorem lt2t_ne_last_dp {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    {x : Fin (2 * m)} (hx : x.val < 2 * t) :
    x ≠ ⟨2 * m - 1, lt_2m_sub1_dp hm⟩ := fun h => by
  have := congrArg Fin.val h; simp at this; omega

private theorem common_kill_disproof {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (L R : List (Fin (2 * m)))
    (hLR : ∀ u ∈ L, ∀ v ∈ R, adjH7 P' u v)
    {y a b w_y : Fin (2 * m)}
    (hCR : ∀ z : Fin (2 * m), z ∈ reachList7 (by omega : 2 * t ≤ 2 * m) P' y ↔ z ∈ L ∨ z ∈ R)
    (hyL : y ∈ L) (haR : a ∈ R) (hbR : b ∈ R) (hab_ne : a ≠ b)
    (hy_lt : y.val < 2 * t) (ha_lt : a.val < 2 * t) (hb_lt : b.val < 2 * t) (hw_y_lt : w_y.val < 2 * t)
    (hw_y_ne : w_y ≠ y) (hw_y_nb : w_y ≠ b)
    (hr_wy_y : P'.rank w_y y ≤ m - 1) (_hr_y_wy_ge : m ≤ P'.rank y w_y)
    (_hr_y_wy_lt_b : P'.rank y w_y < P'.rank y b + (m - 1))
    (hr_y_wy_bd2 : P'.rank y w_y ≤ 2 * m - 2)
    (_hr_wy_ge : P'.rank b ⟨2 * m - 1, lt_2m_sub1_dp hm⟩ = 2 * m - 1)
    (M1' : Matching (2 * m))
    (hcl : ∀ x : Fin (2 * m), x.val < 2 * t → (M1'.partner x).val < 2 * t ∧ M1'.partner x ≠ x)
    (hMH : ∀ x : Fin (2 * m), x.val < 2 * t →
      P'.rank x (M1'.partner x) ≤ m - 1 ∧ P'.rank (M1'.partner x) x ≤ m - 1)
    (hyb' : M1'.partner y = b)
    (hmw_nL : M1'.partner w_y ∉ L) (hmw_nR : M1'.partner w_y ∉ R)
    (u0 : Fin (2 * m)) (hu0_1 : 2 * t ≤ u0.val) (hu0_2 : u0.val < 2 * m - 1)
    (hmw_u0 : P'.rank (M1'.partner w_y) u0 ≤ 2 * m - 2)
    (hno_mw_b : ¬ (P'.rank (M1'.partner w_y) b + (m - 1) ≤ P'.rank (M1'.partner w_y) u0 ∧
                   P'.rank b (M1'.partner w_y) + (m - 1) ≤ P'.rank b ⟨2 * m - 1, lt_2m_sub1_dp hm⟩)) :
    False := by
  have htV : 2 * t ≤ 2 * m := by omega
  have hyb := hLR y hyL b hbR
  have hya := hLR y hyL a haR
  have hay_ne : a ≠ y := hya.1.symm
  let mw := M1'.partner w_y
  have hmw_lt : mw.val < 2 * t := (hcl w_y hw_y_lt).1
  have hby' : M1'.partner b = y := by rw [← hyb', M1'.involution y]
  have hno_z_mw := even_no_zin_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hcl hMH mw hmw_lt
  have hyz := even_z_tail_forcing hm ht P' hno hM1 hUH hpiv hCaseIb hy_lt hb_lt hyb.1 ⟨hyb.2.1, hyb.2.2⟩
  have hw_y_nB' : w_y ≠ M1'.partner y := by rw [hyb']; exact hw_y_nb
  have hno_mw_b' : ¬ (P'.rank (M1'.partner w_y) (M1'.partner y) + (m - 1) ≤ P'.rank (M1'.partner w_y) u0 ∧
      P'.rank (M1'.partner y) (M1'.partner w_y) + (m - 1) ≤ P'.rank (M1'.partner y) ⟨2 * m - 1, by omega⟩) := by
    rw [hyb']; exact hno_mw_b
  apply even_r2_1asym_kill_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hcl hMH
    u0 y w_y hu0_1 hu0_2 hy_lt hw_y_lt hw_y_ne hw_y_nB' hr_wy_y hr_y_wy_bd2 hmw_u0
    ?_ ?_ hno_mw_b' ?_ ?_ ?_ ?_
  · rintro ⟨h1, h2⟩
    simp only [hyb'] at h1 h2
    have hbz_ne := lt2t_ne_last_dp hm ht hb_lt
    have hu0b_ne : P'.rank u0 b ≠ P'.rank u0 ⟨2 * m - 1, lt_2m_sub1_dp hm⟩ := fun h =>
      hbz_ne (P'.valid.2.2 u0 b _ h)
    have hmw_z_ne := lt2t_ne_last_dp hm ht hmw_lt
    have hu0mw_ne : P'.rank u0 mw ≠ P'.rank u0 ⟨2 * m - 1, lt_2m_sub1_dp hm⟩ := fun h =>
      hmw_z_ne (P'.valid.2.2 u0 mw _ h)
    have hmw_u0_ne : mw ≠ u0 := fun h => by rw [h] at hmw_lt; omega
    have hbd_umw := (P'.valid.2.1 u0 mw hmw_u0_ne).2
    have hrz := hCaseIb u0 hu0_1 hu0_2
    dsimp only [mw] at hu0mw_ne hbd_umw
    have hub_le : P'.rank u0 b ≤ m - 1 := by omega
    have hbu_ge : m ≤ P'.rank b u0 := by
      apply Classical.byContradiction
      intro hlt
      exact hpiv u0 b hu0_1 hb_lt ⟨hub_le, by omega⟩
    have hbz_bd := (P'.valid.2.1 b ⟨2 * m - 1, lt_2m_sub1_dp hm⟩ hbz_ne.symm).2
    have hbu_eq : P'.rank b u0 = m := by omega
    have h6a := even_Hm_bridge_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hcl hMH
      b u0 hb_lt hu0_1 hu0_2 hub_le hbu_eq
    rw [hby'] at h6a
    exact h6a.2 a ha_lt hab_ne hay_ne ⟨hya.2.1, hya.2.2⟩
  · rintro ⟨h1, _⟩
    dsimp only [mw] at hno_z_mw
    omega
  · rintro ⟨h1, h2⟩
    have hmw_z_ne := lt2t_ne_last_dp hm ht hmw_lt
    have hu0mw_ne : P'.rank u0 mw ≠ P'.rank u0 ⟨2 * m - 1, lt_2m_sub1_dp hm⟩ := fun h =>
      hmw_z_ne (P'.valid.2.2 u0 mw _ h)
    have hmw_u0_ne : mw ≠ u0 := fun h => by rw [h] at hmw_lt; omega
    have hbd_umw := (P'.valid.2.1 u0 mw hmw_u0_ne).2
    have hrz := hCaseIb u0 hu0_1 hu0_2
    dsimp only [mw] at hu0mw_ne hbd_umw
    have huy_le : P'.rank u0 y ≤ m - 1 := by omega
    have hyu_le : P'.rank y u0 ≤ m - 1 := by omega
    exact hpiv u0 y hu0_1 hy_lt ⟨huy_le, hyu_le⟩
  · rintro ⟨h1, h2⟩
    have hnot_ymw : ¬ adjH7 P' y mw := fun h => by
      have hmw_in : mw ∈ reachList7 htV P' y := by
        simp only [reachList7, List.mem_filter, decide_eq_true_eq]
        refine ⟨?_, Or.inr (Or.inl h)⟩
        dsimp [v1List5]
        exact List.mem_map.mpr ⟨⟨mw.val, hmw_lt⟩, List.mem_finRange _, Fin.ext rfl⟩
      rcases (hCR mw).mp hmw_in with hmL | hmR
      · exact hmw_nL hmL
      · exact hmw_nR hmR
    have hmw_ne_y : mw ≠ y := fun h => hmw_nL (by dsimp only [mw] at h; rw [h]; exact hyL)
    dsimp only [mw] at hnot_ymw hmw_ne_y
    have hymw_ge : m ≤ P'.rank y (M1'.partner w_y) := by
      apply Classical.byContradiction
      intro hlt
      exact hnot_ymw ⟨hmw_ne_y.symm, by omega, by omega⟩
    omega
  · rintro ⟨h1, _⟩
    rw [hyb'] at h1
    omega
  · rintro ⟨h1, _⟩
    omega

private theorem rank_le_sub1_of_add_dp {m r ru0 : Nat} (hm : 3 ≤ m)
    (h1 : r + (m - 1) ≤ ru0) (h2 : ru0 ≤ 2 * m - 2) : r ≤ m - 1 := by
  omega

private theorem rank_bv'_kill_dp {m r2 r2_z : Nat} (hm : 3 ≤ m)
    (h2 : r2 + (m - 1) ≤ r2_z) (hz : r2_z = 2 * m - 1)
    (hge : m ≤ r2) (hne : r2 ≠ m) : False := by
  omega

/-- **Breakthrough 7B (`even_ultra_ib_t_m_sub_2`)**:
    In Ultra-Rigid Case Ib at **`t = m - 2`** (`s = 3`), for **every `7 ≤ m`**,
    `P'` unconditionally admits an `(m - 1)`-stable matching (`admitsKStable P' (m - 1)`). -/
theorem even_ultra_ib_t_m_sub_2 {m t : Nat} (hm : 7 ≤ m) (ht_eq : t = m - 2)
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
  have hm3 : 3 ≤ m := by omega
  have ht : t ≤ m - 2 := by omega
  have htV : 2 * t ≤ 2 * m := by omega
  obtain ⟨hglobal, L, R, y, a, b, w_y, _, _, _, _, _,
      hyL, haR, hbR, hab_ne, hL_lt, hR_lt, hdisj, hL_m1, hR_m1,
      hLR, _, _, hCR, _, hra_lt_rb, _, _,
      hw_y_lt, hw_y_nL, hw_y_nR, hr_wy_y, hr_y_wy_ge, hr_y_wy_lt, hr_y_wy_bd,
      hr_mw_b, hr_b_mw, hr_bz⟩ :=
    even_t_m_sub_2_rigidity hm ht_eq P' hno hM1 hUH hpiv hCaseIb
  let v0 := m1Partner w_y
  have hy_lt := hL_lt y hyL
  have hb_lt := hR_lt b hbR
  have ha_lt := hR_lt a haR
  have hv0_lt : v0.val < 2 * t := m1Partner_lt hw_y_lt
  have hv0_nL : v0 ∉ L := fun h => hw_y_nR (by simpa [v0, m1Partner_involution] using hL_m1 _ h)
  have hv0_nR : v0 ∉ R := fun h => hw_y_nL (by simpa [v0, m1Partner_involution] using hR_m1 _ h)
  have hyb := hLR y hyL b hbR
  have hya := hLR y hyL a haR
  have hw_y_ne : w_y ≠ y := fun h => hw_y_nL (h ▸ hyL)
  have hw_y_nb : w_y ≠ b := fun h => hw_y_nR (h ▸ hbR)
  have hwy_nmy : w_y ≠ m1Partner y := fun h => hw_y_nR (h ▸ hL_m1 y hyL)
  have hwy_nmb : w_y ≠ m1Partner b := fun h => hw_y_nL (h ▸ hR_m1 b hbR)
  have hay_ne : a ≠ y := hya.1.symm
  have hr_y_wy_lt_b : P'.rank y w_y < P'.rank y b + (m - 1) := by omega
  have hr_y_wy_bd2 : P'.rank y w_y ≤ 2 * m - 2 := by omega
  have h_common_kill := common_kill_disproof hm3 ht P' hno hM1 hUH hpiv hCaseIb
    L R hLR hCR hyL haR hbR hab_ne hy_lt ha_lt hb_lt hw_y_lt hw_y_ne hw_y_nb
    hr_wy_y hr_y_wy_ge hr_y_wy_lt_b hr_y_wy_bd2 hr_bz
  rcases hglobal w_y hw_y_lt with ⟨_, huy1⟩ | ⟨hw_y_h2, _, _⟩
  · -- **Case (i): `w_y ∈ A` (`h(w_y) = 0, |U_{w_y}| = 1`)**
    have huy_ne : uyList7 (t := t) P' w_y ≠ [] := List.length_pos_iff.mp (by omega)
    obtain ⟨u_star, hu_mem⟩ := List.exists_mem_of_ne_nil _ huy_ne
    simp only [uyList7, u0List5, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hu_mem
    rcases hu_mem with ⟨⟨hu1, hu2⟩, hwy_u⟩
    have hgout := even_gout_forcing hm3 ht P' hno hM1 hUH hpiv hCaseIb w_y u_star hw_y_lt hu1 hu2 hwy_u
    have hau := even_Au_isolated_in_H hm3 ht P' hno hM1 hUH hpiv hCaseIb w_y u_star hw_y_lt hu1 hu2 hwy_u
    dsimp only at hgout hau
    have hv0_u : P'.rank v0 u_star = m := hgout.2.1
    have hv0_wy : P'.rank v0 w_y = 1 := hau.1
    have hv0_b_ne1 : P'.rank v0 b ≠ 1 := fun h =>
      hw_y_nb (P'.valid.2.2 v0 w_y b (hv0_wy.trans h.symm))
    have hv0_b_pos : 1 ≤ P'.rank v0 b := (P'.valid.2.1 v0 b (fun h => hv0_nR (h ▸ hbR))).1
    have hv0_b_ge2 : 2 ≤ P'.rank v0 b := by omega
    obtain ⟨M1', hcl, hMH, hyb', hout⟩ :=
      exists_H_matching_pair hm3 ht P' hno hM1 hUH hpiv hCaseIb hy_lt hb_lt hyb.1 ⟨hyb.2.1, hyb.2.2⟩
    have hM1w : M1'.partner w_y = v0 := by
      have he := hout w_y hw_y_ne hw_y_nb hwy_nmy hwy_nmb
      simpa [stdM1Matching, hw_y_lt, v0] using he
    apply h_common_kill M1' hcl hMH hyb' (hM1w ▸ hv0_nL) (hM1w ▸ hv0_nR) u_star hu1 hu2
      (by rw [hM1w, hv0_u]; omega)
    rw [hM1w]
    rintro ⟨h1, _⟩
    omega
  · -- **Case (ii): `w_y ∈ C_j ≅ K_{q_j, q_j}` (`q_j ≥ 3, j ≠ i`)**
    have hnh_ne : nhNonM1List7 htV P' w_y ≠ [] := List.length_pos_iff.mp (by omega)
    obtain ⟨v', hv'_mem⟩ := List.exists_mem_of_ne_nil _ hnh_ne
    have hv'_spec := hv'_mem
    simp only [nhNonM1List7, List.mem_filter, decide_eq_true_eq] at hv'_spec
    dsimp only [adjH7] at hv'_spec
    have hv'_lt : v'.val < 2 * t := by
      have h1 := hv'_spec.1
      dsimp [v1List5] at h1
      obtain ⟨k, _, hk⟩ := List.mem_map.mp h1
      rw [← hk]; exact k.isLt
    rcases hv'_spec with ⟨_, hv'_nm1, hwy_v'_ne, hwy_v'⟩
    have hsq_wy := even_H_square_forcing hm3 ht P' hno hM1 hUH hpiv hCaseIb w_y v'
      hw_y_lt hv'_lt hwy_v'_ne hv'_nm1 hwy_v'
    have hmv'_lt : (m1Partner v').val < 2 * t := m1Partner_lt hv'_lt
    have hv'_nR : v' ∉ R := fun hv'R =>
      not_adj_outside_comp hm3 ht P' hno hM1 hUH hpiv hCaseIb L R
        hL_lt hR_lt hL_m1 hR_m1 hLR hCR hyL hv'R hw_y_lt hw_y_nL hw_y_nR
        ⟨hwy_v'_ne.symm, hwy_v'.2, hwy_v'.1⟩
    have hv'_nL : v' ∉ L := fun hv'L =>
      not_adj_outside_comp hm3 ht P' hno hM1 hUH hpiv hCaseIb L R
        hL_lt hR_lt hL_m1 hR_m1 hLR hCR hyL (hL_m1 v' hv'L) hv0_lt hv0_nL hv0_nR
        ⟨fun h => hwy_v'_ne (by
          dsimp only [v0] at h
          have := congrArg m1Partner h
          rw [m1Partner_involution v', m1Partner_involution w_y] at this
          exact this.symm), hsq_wy.2, hsq_wy.1⟩
    have hmv'_nL : m1Partner v' ∉ L := fun h => hv'_nR (by simpa [m1Partner_involution] using hL_m1 _ h)
    have hmv'_nR : m1Partner v' ∉ R := fun h => hv'_nL (by simpa [m1Partner_involution] using hR_m1 _ h)
    obtain ⟨M1', hcl1, hMH1, hyb', hout1⟩ :=
      exists_H_matching_pair hm3 ht P' hno hM1 hUH hpiv hCaseIb hy_lt hb_lt hyb.1 ⟨hyb.2.1, hyb.2.2⟩
    have hM1'_wy : M1'.partner w_y = v0 := by
      have he := hout1 w_y hw_y_ne hw_y_nb hwy_nmy hwy_nmb
      simpa [stdM1Matching, hw_y_lt, v0] using he
    have hv'_ny : v' ≠ y := fun h => hv'_nL (h ▸ hyL)
    have hv'_nb : v' ≠ b := fun h => hv'_nR (h ▸ hbR)
    have hv'_nmy : v' ≠ m1Partner y := fun h => hv'_nR (h ▸ hL_m1 y hyL)
    have hv'_nmb : v' ≠ m1Partner b := fun h => hv'_nL (h ▸ hR_m1 b hbR)
    have hM1'_v' : M1'.partner v' = m1Partner v' := by
      have he := hout1 v' hv'_ny hv'_nb hv'_nmy hv'_nmb
      simpa [stdM1Matching, hv'_lt] using he
    obtain ⟨M1'', hcl2, hMH2, hwy_v'_m, hout2, _⟩ :=
      exists_H_matching_swap hm3 ht P' hno hUH hpiv hCaseIb M1' hcl1 hMH1 hw_y_lt hv'_lt
        hwy_v'_ne hwy_v'
    have hy_nw : y ≠ w_y := hw_y_ne.symm
    have hy_nv' : y ≠ v' := hv'_ny.symm
    have hy_nmw : y ≠ M1'.partner w_y := by rw [hM1'_wy]; exact fun h => hv0_nL (h ▸ hyL)
    have hy_nmv' : y ≠ M1'.partner v' := by rw [hM1'_v']; exact fun h => hmv'_nL (h ▸ hyL)
    have hyb'' : M1''.partner y = b := by
      rw [hout2 y hy_nw hy_nv' hy_nmw hy_nmv', hyb']
    obtain ⟨u0, hu0_1, hu0_2, hv'_u0⟩ := exists_u0_rank_le_2m2_disproof ht P' v' hv'_lt
    apply h_common_kill M1'' hcl2 hMH2 hyb'' (hwy_v'_m ▸ hv'_nL) (hwy_v'_m ▸ hv'_nR)
      u0 hu0_1 hu0_2 (by rwa [hwy_v'_m])
    rw [hwy_v'_m]
    rintro ⟨h1, h2⟩
    have hv'b_le : P'.rank v' b ≤ m - 1 := rank_le_sub1_of_add_dp hm3 h1 hv'_u0
    have hnot_bv' := not_adj_outside_comp hm3 ht P' hno hM1 hUH hpiv hCaseIb L R
      hL_lt hR_lt hL_m1 hR_m1 hLR hCR hyL hbR hv'_lt hv'_nL hv'_nR
    have hbv'_ge : m ≤ P'.rank b v' := by
      have hlt := Nat.lt_of_not_ge (fun hlt => hnot_bv' ⟨fun h => hv'_nR (h ▸ hbR), hlt, hv'b_le⟩)
      have hsub1 : m ≤ (m - 1) + 1 := by
        cases m with
        | zero => cases hm3
        | succ k => simp
      exact Nat.le_trans hsub1 hlt
    have hv'_ne_v0 : v' ≠ v0 := hv'_nm1
    have hbv'_ne_m : P'.rank b v' ≠ m := fun heq =>
      hv'_ne_v0 (P'.valid.2.2 b v' v0 (heq.trans hr_b_mw.symm))
    exact rank_bv'_kill_dp hm3 h2 hr_bz hbv'_ge hbv'_ne_m

/-- **Global Even Upper Bound (`even_allProfiles_m_ge_7`)**:
    For every `m ≥ 7`, every strict preference profile on `2 * m` agents admits
    an `(m - 1)`-stable matching (`allProfilesAdmitKStable (2 * m) (m - 1)`). -/
theorem even_allProfiles_m_ge_7 :
    ∀ m : Nat, 7 ≤ m → allProfilesAdmitKStable (2 * m) (m - 1) := by
  intro m hm P
  apply Classical.byContradiction
  intro hno
  obtain ⟨t, _, ht2, e, hM1, hUH, hpiv, hCaseIb, _, _, _⟩ :=
    even_ultra_ib_normal_form (by omega) P hno
  have hno' : ¬ admitsKStable (P.reindex e) (m - 1) := fun had =>
    hno ((admitsKStable_reindex P e (m - 1)).mp had)
  by_cases ht_eq : t = m - 2
  · exact hno' (even_ultra_ib_t_m_sub_2 hm ht_eq (P.reindex e) hM1 hUH hpiv hCaseIb)
  · exact hno' (even_ultra_ib_all_s_ge_5 (by omega) (by omega) (P.reindex e) hM1 hUH hpiv hCaseIb)

/-- **Global Parity Closure (`allProfiles_ge_13`)**:
    For every `N ≥ 13` (even and odd), `K(N) ≤ ⌈N / 2⌉ - 1`. -/
theorem allProfiles_ge_13 :
    ∀ N : Nat, 13 ≤ N → allProfilesAdmitKStable N (ceilHalf N - 1) := by
  intro N hN
  by_cases heven : N % 2 = 0
  · let m := N / 2
    have hm : 7 ≤ m := by omega
    have hNeq : N = 2 * m := by omega
    have hc : ceilHalf (2 * m) - 1 = m - 1 := by unfold ceilHalf; omega
    rw [hNeq, hc]
    exact even_allProfiles_m_ge_7 m hm
  · let m := (N + 1) / 2
    have hm : 7 ≤ m := by omega
    have hNeq : N = 2 * m - 1 := by omega
    have hc : ceilHalf (2 * m - 1) - 1 = m - 1 := by unfold ceilHalf; omega
    rw [hNeq, hc]
    exact even_upper_implies_odd_upper (by omega) (even_allProfiles_m_ge_7 m hm)

/-- **Exact Asymptotic Threshold (`exact_threshold_ge_13`)**:
    For every `N ≥ 13`, the minimum stability threshold is `K(N) = ⌈N / 2⌉ - 1`
    (strictly below the conjectured `⌈N / 2⌉`). -/
theorem exact_threshold_ge_13 :
    ∀ N : Nat, 13 ≤ N → isMinThreshold N (ceilHalf N - 1) := by
  intro N hN
  refine ⟨by unfold ceilHalf; omega, allProfiles_ge_13 N hN, fun k' hk' hall => ?_⟩
  apply Classical.byContradiction
  intro hlt
  have hle : k' ≤ ceilHalf N - 2 := by omega
  have hmono : allProfilesAdmitKStable N (ceilHalf N - 2) := fun P =>
    admitsKStable_mono hle (hall P)
  exact fanelli_moscardelli_lower_bound_all_ge7 N (by omega) hmono

/-- **Machine-Verified Disproof of `FanelliMoscardelliConjecture` (`#7848`)**. -/
theorem disprove_fanelli_moscardelli : ¬ FanelliMoscardelliConjecture :=
  disprove_conjecture_of_infinite_strict (fun N0 => ⟨max N0 13, by omega, allProfiles_ge_13 _ (by omega)⟩)

/-- **Machine-Verified Disproof of Upstream Mirror (`UpstreamMirror.StabilityThresholdTight`)**. -/
theorem disprove_upstream_stability_threshold : ¬ UpstreamMirror.StabilityThresholdTight := by
  intro hup
  exact disprove_fanelli_moscardelli (fanelliMoscardelliConjecture_iff_upstream.mpr hup)

end StableRoommates
