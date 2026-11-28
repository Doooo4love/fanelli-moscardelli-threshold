/-
  Problem2_Upper.lean
  Formalizes in Lean 4 core (`Init`, zero external libraries, zero `sorry`, zero `native_decide`):
  1. Proposition 0 (`allProfilesAdmitKStable_ceilHalf`): `K(N) ≤ ⌈N / 2⌉` for all `N ≥ 1`,
     completing the unconditional infinite two-sided pinch `⌈N / 2⌉ - 1 ≤ K(N) ≤ ⌈N / 2⌉`
     for all `N ≥ 7` purely in Lean 4.
  2. Master Parity Bridge (`even_upper_implies_odd_upper`, `disprove_conjecture_of_infinite_strict`).
  3. Relabeling equivalences (`FinEquiv`, `PrefProfile.reindex`, `admitsKStable_reindex`).
  4. Even-N Enemy-Avoidance Dichotomy & Case-II Kill (`even_enemy_avoidance_dichotomy`)
     and 1-to-1 SAT Symmetry-Breaking Normal Form (`even_case1_normal_form`).
-/
module

public import FanelliMoscardelli.Problem2_Defs
public import FanelliMoscardelli.Problem2_Bounds
public import FanelliMoscardelli.Problem2_Upper_Tutte

@[expose] public section

namespace StableRoommates

/-! ### 1. Helpers for `Matching` Construction and Counting -/

/-- Number of non-single (matched) agents in `M`. -/
def matchedCount {N : Nat} (M : Matching N) : Nat :=
  ((List.finRange N).filter (fun i => !(M.partner i == i))).length

theorem matchedCount_le {N : Nat} (M : Matching N) : matchedCount M ≤ N := by
  unfold matchedCount
  calc
    ((List.finRange N).filter (fun i => !(M.partner i == i))).length
        ≤ (List.finRange N).length := List.length_filter_le _ _
    _ = N := List.length_finRange

theorem matchedCount_addEdge_lt {N : Nat} (M : Matching N) (a b : Fin N) (hab : a ≠ b)
    (ha : M.partner a = a) (hb : M.partner b = b) :
    matchedCount M < matchedCount (addEdgeMatching M a b hab ha hb) := by
  unfold matchedCount
  apply list_filter_length_lt
  · intro i _ hpi
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hpi ⊢
    dsimp only [addEdgeMatching]
    by_cases hia : i = a
    · subst hia; exact absurd ha hpi
    · by_cases hib : i = b
      · subst hib; exact absurd hb hpi
      · simp [hia, hib, hpi]
  · refine ⟨a, List.mem_finRange a, ?_, ?_⟩
    · simp [ha]
    · simp [addEdgeMatching, hab.symm]

/-- `M` only matches pairs within `H_k(P)` (each matched vertex gets rank `≤ k`). -/
def IsPartialHMatching {N : Nat} (P : PrefProfile N) (k : Nat) (M : Matching N) : Prop :=
  ∀ i : Fin N, M.partner i ≠ i → P.rank i (M.partner i) ≤ k

/-! ### 2. Proposition 0: `allProfilesAdmitKStable_ceilHalf` -/

private theorem ceilHalf_double_ge (N : Nat) : N ≤ 2 * ceilHalf N := by
  unfold ceilHalf
  omega

private theorem kStable_of_partialHMatching_ind {N : Nat} (P : PrefProfile N) (_hN : 1 ≤ N) :
    ∀ (c : Nat) (M : Matching N),
      IsPartialHMatching P (ceilHalf N) M →
      N - matchedCount M ≤ c →
      admitsKStable P (ceilHalf N) := by
  intro c
  induction c with
  | zero =>
    intro M hpart hle
    by_cases hst : isKStable P M (ceilHalf N)
    · exact ⟨M, hst⟩
    · exfalso
      have hex : ∃ i j : Fin N, isKBlockingPair P M (ceilHalf N) i j := by
        apply Classical.byContradiction
        intro hnone
        apply hst
        intro i j hbp
        exact hnone ⟨i, j, hbp⟩
      obtain ⟨i, j, hij, _, h1, h2⟩ := hex
      have hi_fix : M.partner i = i := by
        apply Classical.byContradiction
        intro hne
        have hpk := hpart i hne
        have hpos := (P.valid.2.1 i j hij.symm).1
        omega
      have hj_fix : M.partner j = j := by
        apply Classical.byContradiction
        intro hne
        have hpk := hpart j hne
        have hpos := (P.valid.2.1 j i hij).1
        omega
      let M' := addEdgeMatching M i j hij hi_fix hj_fix
      have hlt : matchedCount M < matchedCount M' := matchedCount_addEdge_lt M i j hij hi_fix hj_fix
      have hle' := matchedCount_le M'
      omega
  | succ c ih =>
    intro M hpart hle
    by_cases hst : isKStable P M (ceilHalf N)
    · exact ⟨M, hst⟩
    · have hex : ∃ i j : Fin N, isKBlockingPair P M (ceilHalf N) i j := by
        apply Classical.byContradiction
        intro hnone
        apply hst
        intro i j hbp
        exact hnone ⟨i, j, hbp⟩
      obtain ⟨i, j, hij, _, h1, h2⟩ := hex
      have hi_fix : M.partner i = i := by
        apply Classical.byContradiction
        intro hne
        have hpk := hpart i hne
        have hpos := (P.valid.2.1 i j hij.symm).1
        omega
      have hj_fix : M.partner j = j := by
        apply Classical.byContradiction
        intro hne
        have hpk := hpart j hne
        have hpos := (P.valid.2.1 j i hij).1
        omega
      rw [hi_fix, P.valid.1 i] at h1
      rw [hj_fix, P.valid.1 j] at h2
      have h2m := ceilHalf_double_ge N
      have hrij : P.rank i j ≤ ceilHalf N := by omega
      have hrji : P.rank j i ≤ ceilHalf N := by omega
      let M' := addEdgeMatching M i j hij hi_fix hj_fix
      have hpart' : IsPartialHMatching P (ceilHalf N) M' := by
        intro u hu
        dsimp only [M', addEdgeMatching] at hu ⊢
        by_cases hui : u = i
        · subst hui; simp; exact hrij
        · by_cases huj : u = j
          · subst huj; simp [hij.symm]; exact hrji
          · simp only [hui, huj, ite_false] at hu ⊢
            exact hpart u hu
      have hlt : matchedCount M < matchedCount M' := matchedCount_addEdge_lt M i j hij hi_fix hj_fix
      have hle' := matchedCount_le M'
      exact ih M' hpart' (by omega)

/-- **Proposition 0 (`allProfilesAdmitKStable_ceilHalf`)**:
    For every `N ≥ 1`, every valid strict preference profile on `N` agents admits a
    `⌈N / 2⌉`-stable matching. Thus `K(N) ≤ ⌈N / 2⌉`. -/
theorem allProfilesAdmitKStable_ceilHalf (N : Nat) (hN : 1 ≤ N) :
    allProfilesAdmitKStable N (ceilHalf N) := by
  intro P
  apply kStable_of_partialHMatching_ind P hN N (idMatching N)
  · intro i hi
    exact absurd rfl hi
  · omega

/-- **Corollary (Infinite Two-Sided Pinch for All `N ≥ 7`)**:
    For every `N ≥ 7`, `⌈N / 2⌉ - 1 ≤ K(N) ≤ ⌈N / 2⌉`. -/
theorem fanelli_moscardelli_pinch_all_ge7 :
    ∀ N : Nat, 7 ≤ N →
      allProfilesAdmitKStable N (ceilHalf N) ∧
      ¬ allProfilesAdmitKStable N (ceilHalf N - 2) :=
  fun N hN =>
    ⟨allProfilesAdmitKStable_ceilHalf N (by omega),
     fanelli_moscardelli_lower_bound_all_ge7 N hN⟩

/-! ### 3. Master Parity Bridge & Conjecture Refutation Schema -/

/-- **Master Parity Reduction (`K(2m) ≤ m - 1 → K(2m - 1) ≤ m - 1`)**:
    Derived directly from Theorem 1 (`not_allProfiles_mono`). -/
theorem even_upper_implies_odd_upper {m : Nat} (hm : 1 ≤ m)
    (heven : allProfilesAdmitKStable (2 * m) (m - 1)) :
    allProfilesAdmitKStable (2 * m - 1) (m - 1) := by
  apply Classical.byContradiction
  intro hnot
  have hnot_even := not_allProfiles_mono hnot
  rw [show (2 * m - 1) + 1 = 2 * m by omega] at hnot_even
  exact hnot_even heven

/-- **Infinite Refutation Schema for Issue #7848**:
    If `K(N) ≤ ⌈N / 2⌉ - 1` holds for arbitrarily large `N`, then `FanelliMoscardelliConjecture` is false. -/
theorem disprove_conjecture_of_infinite_strict
    (hinf : ∀ N0 : Nat, ∃ N : Nat, N0 ≤ N ∧ allProfilesAdmitKStable N (ceilHalf N - 1)) :
    ¬ FanelliMoscardelliConjecture := by
  intro ⟨N0, _, hmin⟩
  obtain ⟨N, hN, hall⟩ := hinf (max N0 3)
  have hN0 : N0 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  have hthresh := hmin N hN0
  have hiff := (isMinThreshold_ceilHalf_iff hN3 (allProfilesAdmitKStable_ceilHalf N (by omega))).mp hthresh
  obtain ⟨P, hno⟩ := hiff
  exact hno (hall P)

/-! ### 4. Relabeling Equivalence (`FinEquiv` & `PrefProfile.reindex`) -/

/-- Bijection on `Fin N` with explicit two-sided inverse. -/
structure FinEquiv (N : Nat) where
  toFun : Fin N → Fin N
  invFun : Fin N → Fin N
  left_inv : ∀ x : Fin N, invFun (toFun x) = x
  right_inv : ∀ y : Fin N, toFun (invFun y) = y

namespace FinEquiv

def refl (N : Nat) : FinEquiv N where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

def symm {N : Nat} (e : FinEquiv N) : FinEquiv N where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def trans {N : Nat} (e1 e2 : FinEquiv N) : FinEquiv N where
  toFun x := e2.toFun (e1.toFun x)
  invFun y := e1.invFun (e2.invFun y)
  left_inv x := by simp [e2.left_inv, e1.left_inv]
  right_inv y := by simp [e1.right_inv, e2.right_inv]

theorem injective {N : Nat} (e : FinEquiv N) {x y : Fin N}
    (h : e.toFun x = e.toFun y) : x = y := by
  have := congrArg e.invFun h
  simpa [e.left_inv] using this

def swap {N : Nat} (a b : Fin N) : FinEquiv N where
  toFun x := if x = a then b else if x = b then a else x
  invFun x := if x = a then b else if x = b then a else x
  left_inv x := by
    by_cases hxa : x = a
    · subst hxa
      by_cases hab : x = b <;> simp
    · by_cases hxb : x = b
      · subst hxb
        simp [hxa]
      · simp [hxa, hxb]
  right_inv x := by
    by_cases hxa : x = a
    · subst hxa
      by_cases hab : x = b <;> simp
    · by_cases hxb : x = b
      · subst hxb
        simp [hxa]
      · simp [hxa, hxb]

end FinEquiv

/-- Relabeling a preference profile by `e : FinEquiv N` (new agent `i` represents old agent `e.toFun i`). -/
def PrefProfile.reindex {N : Nat} (P : PrefProfile N) (e : FinEquiv N) : PrefProfile N where
  rank i j := P.rank (e.toFun i) (e.toFun j)
  valid := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact P.valid.1 (e.toFun i)
    · intro i j hij
      apply P.valid.2.1
      intro heq
      exact hij (e.injective heq)
    · intro i j1 j2 heq
      exact e.injective (P.valid.2.2 (e.toFun i) (e.toFun j1) (e.toFun j2) heq)

/-- Relabeling a matching by `e : FinEquiv N`. -/
def Matching.reindex {N : Nat} (M : Matching N) (e : FinEquiv N) : Matching N where
  partner i := e.invFun (M.partner (e.toFun i))
  involution i := by
    dsimp only
    rw [e.right_inv, M.involution, e.left_inv]

theorem isKBlockingPair_reindex {N : Nat} (P : PrefProfile N) (M : Matching N)
    (e : FinEquiv N) (k : Nat) (i j : Fin N) :
    isKBlockingPair (P.reindex e) (M.reindex e) k i j ↔
      isKBlockingPair P M k (e.toFun i) (e.toFun j) := by
  unfold isKBlockingPair PrefProfile.reindex Matching.reindex
  dsimp only
  rw [e.right_inv, e.right_inv]
  constructor
  · intro ⟨hij, hM, h1, h2⟩
    refine ⟨fun h => hij (e.injective h), ?_, h1, h2⟩
    intro h
    apply hM
    rw [h, e.left_inv]
  · intro ⟨hij, hM, h1, h2⟩
    refine ⟨fun h => hij (congrArg e.toFun h), ?_, h1, h2⟩
    intro h
    apply hM
    have := congrArg e.toFun h
    rw [e.right_inv] at this
    exact this

theorem isKStable_reindex {N : Nat} (P : PrefProfile N) (M : Matching N)
    (e : FinEquiv N) (k : Nat) :
    isKStable (P.reindex e) (M.reindex e) k ↔ isKStable P M k := by
  unfold isKStable
  constructor
  · intro h i j hbp
    have hbp' : isKBlockingPair (P.reindex e) (M.reindex e) k (e.invFun i) (e.invFun j) := by
      rw [isKBlockingPair_reindex, e.right_inv, e.right_inv]
      exact hbp
    exact h (e.invFun i) (e.invFun j) hbp'
  · intro h i j hbp
    rw [isKBlockingPair_reindex] at hbp
    exact h (e.toFun i) (e.toFun j) hbp

theorem admitsKStable_reindex {N : Nat} (P : PrefProfile N) (e : FinEquiv N) (k : Nat) :
    admitsKStable (P.reindex e) k ↔ admitsKStable P k := by
  constructor
  · intro ⟨M, hM⟩
    refine ⟨M.reindex e.symm, ?_⟩
    have h1 : isKStable (P.reindex e) ((M.reindex e.symm).reindex e) k := by
      have heq : (M.reindex e.symm).reindex e = M := by
        cases M with
        | mk p inv =>
          unfold Matching.reindex FinEquiv.symm
          simp only
          have hfun : (fun i => e.invFun (e.toFun (p (e.invFun (e.toFun i))))) = p := by
            funext i
            simp [e.left_inv]
          congr
      rw [heq]
      exact hM
    exact (isKStable_reindex P (M.reindex e.symm) e k).mp h1
  · intro ⟨M, hM⟩
    exact ⟨M.reindex e, (isKStable_reindex P M e k).mpr hM⟩

/-! ### 5. Fact A, Maximal `H_{m-1}`-Matching & Fact B -/

/-- **Fact A**: For `N = 2 * m` (`m ≥ 2`), if `M` is an `H_{m-1}`-matching covering at least
    `2 * m - 2` vertices (`≤ 2` vertices left single), then `P` admits an `(m - 1)`-stable matching. -/
theorem admitsKStable_of_large_H_matching {m : Nat} (_hm : 2 ≤ m) (P : PrefProfile (2 * m))
    (M : Matching (2 * m)) (hpart : IsPartialHMatching P (m - 1) M)
    (hcnt : 2 * m - 2 ≤ matchedCount M) :
    admitsKStable P (m - 1) := by
  by_cases htwo : ∃ a b : Fin (2 * m), a ≠ b ∧ M.partner a = a ∧ M.partner b = b
  · obtain ⟨a, b, hab, ha, hb⟩ := htwo
    let M' := addEdgeMatching M a b hab ha hb
    have hall_immune : ∀ x : Fin (2 * m), x ≠ a → x ≠ b → M.partner x ≠ x := by
      intro x hxa hxb hfix
      have hle3 : matchedCount M ≤ 2 * m - 3 := by
        have hcomp : ((List.finRange (2 * m)).filter (fun i => !(M.partner i == i))).length +
            ((List.finRange (2 * m)).filter (fun i => M.partner i == i)).length =
            (List.finRange (2 * m)).length := by
          clear hcnt hpart
          induction List.finRange (2 * m) with
          | nil => simp
          | cons z zs ih =>
            cases h : (M.partner z == z) <;> simp [h] <;> omega
        have hmem3 : 3 ≤ ((List.finRange (2 * m)).filter (fun i => M.partner i == i)).length := by
          have hnodup : [a, b, x].Nodup := by
            simp [hab, hxa.symm, hxb.symm]
          have hsub3 : ∀ z ∈ [a, b, x], z ∈ (List.finRange (2 * m)).filter (fun i => M.partner i == i) := by
            intro z hz
            rw [List.mem_filter]
            refine ⟨List.mem_finRange z, ?_⟩
            simp only [beq_iff_eq]
            rcases List.mem_cons.mp hz with rfl | hz
            · exact ha
            · rcases List.mem_cons.mp hz with rfl | hz
              · exact hb
              · rcases List.mem_cons.mp hz with rfl | hz
                · exact hfix
                · cases hz
          exact list_nodup_length_le hnodup hsub3
        rw [List.length_finRange] at hcomp
        unfold matchedCount
        omega
      omega
    refine ⟨M', ?_⟩
    intro i j ⟨hij, hM'ij, h1, h2⟩
    have him : i = a ∨ i = b := by
      apply Classical.byContradiction
      intro hnot
      have hia : i ≠ a := fun h => hnot (Or.inl h)
      have hib : i ≠ b := fun h => hnot (Or.inr h)
      have hfix := hall_immune i hia hib
      have hpk := hpart i hfix
      have heq : M'.partner i = M.partner i := by simp [M', addEdgeMatching, hia, hib]
      rw [heq] at h1
      have hpos := (P.valid.2.1 i j hij.symm).1
      omega
    have hjm : j = a ∨ j = b := by
      apply Classical.byContradiction
      intro hnot
      have hja : j ≠ a := fun h => hnot (Or.inl h)
      have hjb : j ≠ b := fun h => hnot (Or.inr h)
      have hfix := hall_immune j hja hjb
      have hpk := hpart j hfix
      have heq : M'.partner j = M.partner j := by simp [M', addEdgeMatching, hja, hjb]
      rw [heq] at h2
      have hpos := (P.valid.2.1 j i hij).1
      omega
    rcases him with rfl | rfl <;> rcases hjm with rfl | rfl
    · exact hij rfl
    · apply hM'ij; simp [M', addEdgeMatching]
    · apply hM'ij; simp [M', addEdgeMatching, hab.symm]
    · exact hij rfl
  · refine ⟨M, ?_⟩
    intro i j ⟨hij, _, h1, h2⟩
    by_cases hi : M.partner i = i
    · by_cases hj : M.partner j = j
      · exact htwo ⟨i, j, hij, hi, hj⟩
      · have hpk := hpart j hj
        have hpos := (P.valid.2.1 j i hij).1
        omega
    · have hpk := hpart i hi
      have hpos := (P.valid.2.1 i j hij.symm).1
      omega

/-- Maximal `H_{m-1}`-matching decomposition on `2 * m` agents: `pairs` (disjoint `H_{m-1}` edges)
    and uncovered set `U` with `H_{m-1}[U] = ∅`. -/
structure MaxHDecomp {m : Nat} (P : PrefProfile (2 * m)) where
  pairs : List (Fin (2 * m) × Fin (2 * m))
  U : List (Fin (2 * m))
  pairs_H : ∀ p ∈ pairs, p.1 ≠ p.2 ∧ P.rank p.1 p.2 ≤ m - 1 ∧ P.rank p.2 p.1 ≤ m - 1
  U_nodup : U.Nodup
  verts_nodup : (pairsVerts pairs).Nodup
  disjoint_UV : ∀ x ∈ U, x ∉ pairsVerts pairs
  cover_all : ∀ x : Fin (2 * m), x ∈ U ∨ x ∈ pairsVerts pairs
  U_H_empty : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ (P.rank u v ≤ m - 1 ∧ P.rank v u ≤ m - 1)

theorem pairsVerts_length {n : Nat} :
    ∀ ps : List (Fin n × Fin n), (pairsVerts ps).length = 2 * ps.length
  | [] => rfl
  | _ :: rest => by simp [pairsVerts, pairsVerts_length rest]; omega

theorem maxHDecomp_extend_rec {m : Nat} (P : PrefProfile (2 * m)) :
    ∀ (c : Nat) (pairs : List (Fin (2 * m) × Fin (2 * m))) (U : List (Fin (2 * m))),
      U.length ≤ c →
      (∀ p ∈ pairs, p.1 ≠ p.2 ∧ P.rank p.1 p.2 ≤ m - 1 ∧ P.rank p.2 p.1 ≤ m - 1) →
      U.Nodup →
      (pairsVerts pairs).Nodup →
      (∀ x ∈ U, x ∉ pairsVerts pairs) →
      (∀ x : Fin (2 * m), x ∈ U ∨ x ∈ pairsVerts pairs) →
      ∃ D : MaxHDecomp P, D.U.length ≤ U.length := by
  intro c
  induction c with
  | zero =>
    intro pairs U hlen hp hUnd hVnd hdisj hcov
    have hnil : U = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨⟨pairs, [], hp, hUnd, hVnd, hdisj, hcov, fun _ h => by cases h⟩, by simp⟩
  | succ c ih =>
    intro pairs U hlen hp hUnd hVnd hdisj hcov
    by_cases hex : ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ P.rank u v ≤ m - 1 ∧ P.rank v u ≤ m - 1
    · obtain ⟨u, hu, v, hv, huv, hr1, hr2⟩ := hex
      let U' := (U.erase u).erase v
      have hu_nmem : u ∉ pairsVerts pairs := hdisj u hu
      have hv_nmem : v ∉ pairsVerts pairs := hdisj v hv
      have hUnd1 : (U.erase u).Nodup := hUnd.erase u
      have hUnd2 : U'.Nodup := hUnd1.erase v
      have hVnd' : (pairsVerts ((u, v) :: pairs)).Nodup := by
        simp only [pairsVerts, List.nodup_cons]
        refine ⟨fun hm => ?_, hv_nmem, hVnd⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · exact huv rfl
        · exact hu_nmem hm
      have hv_in_erase : v ∈ U.erase u := (List.mem_erase_of_ne huv.symm).mpr hv
      have hlen1 : (U.erase u).length + 1 = U.length := by
        rw [List.length_erase_of_mem hu]
        have := List.length_pos_of_mem hu; omega
      have hlen2 : U'.length + 1 = (U.erase u).length := by
        rw [List.length_erase_of_mem hv_in_erase]
        have := List.length_pos_of_mem hv_in_erase; omega
      obtain ⟨D, hDlen⟩ := ih ((u, v) :: pairs) U' (by omega)
        (fun p hp' => by
          rcases List.mem_cons.mp hp' with rfl | hp'
          · exact ⟨huv, hr1, hr2⟩
          · exact hp p hp')
        hUnd2 hVnd'
        (fun x hxU' => by
          have hx1 : x ∈ U.erase u := List.mem_of_mem_erase hxU'
          have hxv : x ≠ v := (List.Nodup.mem_erase_iff hUnd1).mp hxU' |>.1
          have hxu : x ≠ u := (List.Nodup.mem_erase_iff hUnd).mp hx1 |>.1
          have hxU : x ∈ U := List.mem_of_mem_erase hx1
          simp only [pairsVerts, List.mem_cons, not_or]
          exact ⟨hxu, hxv, hdisj x hxU⟩)
        (fun x => by
          rcases hcov x with hxU | hxV
          · by_cases hxu : x = u
            · right; simp [pairsVerts, hxu]
            · by_cases hxv : x = v
              · right; simp [pairsVerts, hxv]
              · left
                exact (List.mem_erase_of_ne hxv).mpr ((List.mem_erase_of_ne hxu).mpr hxU)
          · right; simp [pairsVerts, hxV])
      exact ⟨D, by omega⟩
    · refine ⟨⟨pairs, U, hp, hUnd, hVnd, hdisj, hcov, ?_⟩, Nat.le_refl _⟩
      intro u hu v hv huv hH
      exact hex ⟨u, hu, v, hv, huv, hH⟩

private theorem minUMaxHDecomp_aux {m : Nat} (P : PrefProfile (2 * m)) :
    ∀ n : Nat, (∃ D : MaxHDecomp P, D.U.length ≤ n) →
      ∃ D : MaxHDecomp P, ∀ D' : MaxHDecomp P, D.U.length ≤ D'.U.length
  | 0, ⟨D, h0⟩ => ⟨D, fun _ => by omega⟩
  | n + 1, ⟨D, hle⟩ => by
    by_cases hex : ∃ D' : MaxHDecomp P, D'.U.length ≤ n
    · exact minUMaxHDecomp_aux P n hex
    · refine ⟨D, fun D' => ?_⟩
      by_cases h' : D'.U.length ≤ n
      · exact absurd ⟨D', h'⟩ hex
      · omega

theorem minUMaxHDecomp_exists {m : Nat} (P : PrefProfile (2 * m)) :
    ∃ D : MaxHDecomp P, ∀ D' : MaxHDecomp P, D.U.length ≤ D'.U.length := by
  obtain ⟨D, _⟩ := maxHDecomp_extend_rec P (2 * m) [] (List.finRange (2 * m))
    (by simp) (fun _ h => by cases h) (List.nodup_finRange _) List.nodup_nil
    (fun _ _ h => by cases h) (fun x => Or.inl (List.mem_finRange x))
  exact minUMaxHDecomp_aux P D.U.length ⟨D, Nat.le_refl _⟩

theorem maxHDecomp_counts {m : Nat} {P : PrefProfile (2 * m)} (D : MaxHDecomp P) :
    D.U.length + 2 * D.pairs.length = 2 * m := by
  have hnd : (D.U ++ pairsVerts D.pairs).Nodup := by
    rw [List.nodup_append]
    exact ⟨D.U_nodup, D.verts_nodup, fun a ha b hb hab => D.disjoint_UV a ha (hab ▸ hb)⟩
  have hle1 := list_nodup_length_le hnd (fun z _ => List.mem_finRange z)
  have hle2 := list_nodup_length_le (List.nodup_finRange (2 * m)) (fun z _ => by
    rw [List.mem_append]; exact D.cover_all z)
  simp only [List.length_append, List.length_finRange, pairsVerts_length] at hle1 hle2
  omega

private def completeBoolGraph (n : Nat) : BoolGraph n := {
  adj := fun a b => !(a == b)
  symm := fun a b => by
    by_cases h : a = b
    · subst h; simp
    · have hba : b ≠ a := Ne.symm h
      have h1 : (a == b) = false := Bool.eq_false_iff.mpr (fun heq => h (beq_iff_eq.mp heq))
      have h2 : (b == a) = false := Bool.eq_false_iff.mpr (fun heq => hba (beq_iff_eq.mp heq))
      rw [h1, h2]
  irrefl := fun a => by simp
}

/-- Building a `Matching (2 * m)` from `D.pairs` alone (leaving `D.U` single). -/
private def pairsMatching {m : Nat} {P : PrefProfile (2 * m)} (D : MaxHDecomp P) :
    Matching (2 * m) where
  partner := pairPartner D.pairs
  involution x := by
    by_cases hx : x ∈ pairsVerts D.pairs
    · have hadj : ∀ p ∈ D.pairs, (completeBoolGraph (2 * m)).adj p.1 p.2 = true := fun p hp => by
        simp [completeBoolGraph, (D.pairs_H p hp).1]
      exact (pairPartner_mem_spec (completeBoolGraph (2 * m)) D.pairs D.verts_nodup hadj x hx).1
    · rw [pairPartner_not_mem D.pairs x hx, pairPartner_not_mem D.pairs x hx]

private theorem pairsMatching_rank_aux {m : Nat} (P : PrefProfile (2 * m))
    (ps : List (Fin (2 * m) × Fin (2 * m)))
    (hps : ∀ q ∈ ps, q.1 ≠ q.2 ∧ P.rank q.1 q.2 ≤ m - 1 ∧ P.rank q.2 q.1 ≤ m - 1)
    (hnd : (pairsVerts ps).Nodup) :
    ∀ x ∈ pairsVerts ps, P.rank x (pairPartner ps x) ≤ m - 1 := by
  induction ps with
  | nil => intro x hx; cases hx
  | cons p rest ih =>
    intro x hx
    simp only [pairsVerts] at hx
    have hnd_a := List.nodup_cons.mp hnd
    have hnd_b := List.nodup_cons.mp hnd_a.2
    have hrest_H : ∀ q ∈ rest, q.1 ≠ q.2 ∧ P.rank q.1 q.2 ≤ m - 1 ∧ P.rank q.2 q.1 ≤ m - 1 :=
      fun q hq => hps q (List.mem_cons_of_mem _ hq)
    have hp_H := hps p List.mem_cons_self
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [pairPartner, hp_H.2.1]
    · rcases List.mem_cons.mp hx with rfl | hx
      · simp [pairPartner, hp_H.1.symm, hp_H.2.2]
      · have hxa : x ≠ p.1 := fun h => hnd_a.1 (List.mem_cons_of_mem _ (h ▸ hx))
        have hxb : x ≠ p.2 := fun h => hnd_b.1 (h ▸ hx)
        simp only [pairPartner, hxa, hxb, ite_false]
        exact ih hrest_H hnd_b.2 x hx

private theorem pairsMatching_spec {m : Nat} {P : PrefProfile (2 * m)} (D : MaxHDecomp P) :
    IsPartialHMatching P (m - 1) (pairsMatching D) ∧
    2 * D.pairs.length ≤ matchedCount (pairsMatching D) := by
  have hadj : ∀ p ∈ D.pairs, (completeBoolGraph (2 * m)).adj p.1 p.2 = true := fun p hp => by
    simp [completeBoolGraph, (D.pairs_H p hp).1]
  have hmem_imm : ∀ x ∈ pairsVerts D.pairs,
      pairPartner D.pairs x ≠ x ∧ P.rank x (pairPartner D.pairs x) ≤ m - 1 := fun x hx =>
    ⟨(pairPartner_mem_spec (completeBoolGraph (2 * m)) D.pairs D.verts_nodup hadj x hx).2.1,
      pairsMatching_rank_aux P D.pairs D.pairs_H D.verts_nodup x hx⟩
  constructor
  · intro i hi
    by_cases him : i ∈ pairsVerts D.pairs
    · exact (hmem_imm i him).2
    · exact absurd (pairPartner_not_mem D.pairs i him) hi
  · have hsub : ∀ x ∈ pairsVerts D.pairs,
        x ∈ (List.finRange (2 * m)).filter (fun i => !((pairsMatching D).partner i == i)) := by
      intro x hx
      rw [List.mem_filter]
      refine ⟨List.mem_finRange x, ?_⟩
      simp [pairsMatching, (hmem_imm x hx).1]
    have hle := list_nodup_length_le D.verts_nodup hsub
    rw [pairsVerts_length] at hle
    exact hle

/-! ### 6. Even-N Enemy-Avoidance Dichotomy & Case-II Kill -/

private def findPos {α : Type} [DecidableEq α] : (l : List α) → (x : α) → x ∈ l → Nat
  | [], _, h => absurd h (by simp)
  | y :: ys, x, h =>
    if hxy : x = y then 0
    else findPos ys x (by
      cases List.mem_cons.mp h with
      | inl heq => exact absurd heq hxy
      | inr hy => exact hy) + 1

private theorem findPos_lt {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α) (hx : x ∈ l), findPos l x hx < l.length
  | [], _, h => absurd h (by simp)
  | y :: ys, x, h => by
    dsimp only [findPos]
    split
    · simp
    · simp only [List.length_cons]
      have hys := findPos_lt ys x (by
        cases List.mem_cons.mp h with
        | inl heq => exact absurd heq (by assumption)
        | inr hy => exact hy)
      omega

private theorem getElem_findPos {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α) (hx : x ∈ l),
      l[findPos l x hx]'(findPos_lt l x hx) = x
  | [], _, h => absurd h (by simp)
  | y :: ys, x, h => by
    dsimp only [findPos]
    split
    · next hxy => subst hxy; simp
    · exact getElem_findPos ys x _

private theorem findPos_getElem {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (i : Nat) (hi : i < l.length) (hm : l[i] ∈ l),
      findPos l l[i] hm = i
  | [], _, i, hi, _ => by simp at hi
  | y :: ys, hnd, i, hi, hm => by
    have hnd' := List.nodup_cons.mp hnd
    cases i with
    | zero => simp [findPos]
    | succ i' =>
      have hi' : i' < ys.length := by simp at hi; omega
      have hne : ys[i'] ≠ y := fun h => hnd'.1 (h ▸ List.getElem_mem hi')
      simp only [List.getElem_cons_succ, findPos]
      split
      · next heq => exact absurd heq hne
      · have := findPos_getElem ys hnd'.2 i' hi' (List.getElem_mem hi')
        omega

private theorem nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ i j : Nat, (hi : i < l.length) → (hj : j < l.length) →
      l[i] = l[j] → i = j
  | [], _, i, _, hi, _, _ => by simp at hi
  | u :: us, hnd, i, j, hi, hj, heq => by
    have hnd' := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (by simp at hj; omega)) hnd'.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by simp at hi; omega)) hnd'.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        congr 1
        exact nodup_getElem_inj hnd'.2 i' j' (by simp at hi; omega) (by simp at hj; omega) heq

private def flattenComps {α : Type} : List (List α) → List α
  | [] => []
  | C :: Cs => C ++ flattenComps Cs

private theorem mem_flattenComps {α : Type} :
    ∀ (Cs : List (List α)) (x : α), x ∈ flattenComps Cs ↔ ∃ C ∈ Cs, x ∈ C
  | [], x => by simp [flattenComps]
  | C :: Cs, x => by
    simp only [flattenComps, List.mem_append, mem_flattenComps Cs x]
    constructor
    · rintro (hx | ⟨C', hC', hx⟩)
      · exact ⟨C, List.mem_cons_self, hx⟩
      · exact ⟨C', List.mem_cons_of_mem _ hC', hx⟩
    · rintro ⟨C', hC', hx⟩
      rcases List.mem_cons.mp hC' with rfl | hC'
      · left; exact hx
      · right; exact ⟨C', hC', hx⟩

private theorem flattenComps_length {α : Type} :
    ∀ Cs : List (List α), (flattenComps Cs).length = (Cs.map List.length).sum
  | [] => rfl
  | C :: Cs => by simp [flattenComps, flattenComps_length Cs]

private theorem flattenComps_nodup {α : Type} :
    ∀ (Cs : List (List α)),
      (∀ C ∈ Cs, C.Nodup) →
      (∀ i j : Nat, (hi : i < Cs.length) → (hj : j < Cs.length) → i ≠ j →
        ∀ x ∈ Cs[i], x ∉ Cs[j]) →
      (flattenComps Cs).Nodup
  | [], _, _ => List.nodup_nil
  | C :: Cs, hnd, hdisj => by
    simp only [flattenComps, List.nodup_append]
    refine ⟨hnd C List.mem_cons_self, ?_, ?_⟩
    · apply flattenComps_nodup Cs (fun C' h => hnd C' (List.mem_cons_of_mem _ h))
      intro i j hi hj hij x hx
      exact hdisj (i + 1) (j + 1) (by simp; exact hi) (by simp; exact hj) (by omega) x hx
    · intro a ha b hb hab
      subst hab
      obtain ⟨C', hC', haC'⟩ := (mem_flattenComps Cs a).mp hb
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hC'
      exact hdisj 0 (j + 1) (by simp) (by simp; exact hj) (by omega) a ha haC'

private theorem sum_length_mod2 {α : Type} :
    ∀ Cs : List (List α),
      (Cs.map List.length).sum % 2 = (Cs.filter (fun C => C.length % 2 == 1)).length % 2
  | [] => rfl
  | C :: Cs => by
    have ih := sum_length_mod2 Cs
    dsimp only [List.filter]
    by_cases hodd : C.length % 2 = 1
    · have htrue : (C.length % 2 == 1) = true := by simp [hodd]
      simp only [List.map_cons, List.sum_cons, htrue, List.length_cons]
      omega
    · have hfalse : (C.length % 2 == 1) = false := by simp; omega
      simp only [List.map_cons, List.sum_cons, hfalse]
      omega

private def pairsBetween {α : Type} (l1 l2 : List α) : List (α × α) :=
  l1.flatMap (fun a => l2.map (fun b => (a, b)))

private theorem pairsBetween_length {α : Type} (l1 l2 : List α) :
    (pairsBetween l1 l2).length = l1.length * l2.length := by
  unfold pairsBetween
  induction l1 with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      Nat.succ_mul, ih]
    omega

private theorem mem_pairsBetween {α : Type} (l1 l2 : List α) (a b : α) :
    (a, b) ∈ pairsBetween l1 l2 ↔ a ∈ l1 ∧ b ∈ l2 := by
  unfold pairsBetween
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', hb', rfl, rfl⟩; exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩; exact ⟨a, ha, b, hb, rfl, rfl⟩

private theorem pairsBetween_nodup {α : Type} :
    ∀ (l1 l2 : List α), l1.Nodup → l2.Nodup → (pairsBetween l1 l2).Nodup
  | [], _, _, _ => by simp [pairsBetween]
  | a :: as, l2, h1, h2 => by
    simp only [pairsBetween, List.flatMap_cons, List.nodup_append]
    have hnd_as := List.nodup_cons.mp h1
    have hmap_nd : (l2.map (fun b => (a, b))).Nodup := by
      clear hnd_as h1
      induction l2 with
      | nil => simp
      | cons b bs ihb =>
        have hfl_b := List.nodup_cons.mp h2
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, ihb hfl_b.2⟩
        rintro ⟨y, hy, heq⟩
        exact hfl_b.1 ((Prod.mk.inj heq).2 ▸ hy)
    refine ⟨hmap_nd, pairsBetween_nodup as l2 hnd_as.2 h2, ?_⟩
    intro p hp q hq hpq
    subst hpq
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨a', ha', hq'⟩ := List.mem_flatMap.mp hq
    obtain ⟨b', _, heq⟩ := List.mem_map.mp hq'
    exact hnd_as.1 ((Prod.mk.inj heq).1 ▸ ha')

private def crossPairs {α : Type} : List (List α) → List (α × α)
  | [] => []
  | C :: Cs => pairsBetween C (flattenComps Cs) ++ crossPairs Cs

private theorem crossPairs_nodup {α : Type} :
    ∀ (Cs : List (List α)),
      (∀ C ∈ Cs, C.Nodup) →
      (∀ i j : Nat, (hi : i < Cs.length) → (hj : j < Cs.length) → i ≠ j →
        ∀ x ∈ Cs[i], x ∉ Cs[j]) →
      (crossPairs Cs).Nodup
  | [], _, _ => List.nodup_nil
  | C :: Cs, hnd, hdisj => by
    have hCnd := hnd C List.mem_cons_self
    have hCs_nd : ∀ C' ∈ Cs, C'.Nodup := fun C' h => hnd C' (List.mem_cons_of_mem _ h)
    have hCs_disj : ∀ i j : Nat, (hi : i < Cs.length) → (hj : j < Cs.length) → i ≠ j →
        ∀ x ∈ Cs[i], x ∉ Cs[j] := fun i j hi hj hij =>
      hdisj (i + 1) (j + 1) (by simp; exact hi) (by simp; exact hj) (by omega)
    have hfl_nd := flattenComps_nodup Cs hCs_nd hCs_disj
    have hpb_nd : (pairsBetween C (flattenComps Cs)).Nodup :=
      pairsBetween_nodup C (flattenComps Cs) hCnd hfl_nd
    have hmem_cp : ∀ Cs' : List (List α), ∀ a b, (a, b) ∈ crossPairs Cs' →
        ∃ C' ∈ Cs', a ∈ C' := by
      intro Cs' a b hmem
      induction Cs' with
      | nil => cases hmem
      | cons C' rest ihr =>
        rcases List.mem_append.mp hmem with h1 | h2
        · exact ⟨C', List.mem_cons_self, ((mem_pairsBetween C' _ a b).mp h1).1⟩
        · obtain ⟨C'', hC'', ha''⟩ := ihr h2
          exact ⟨C'', List.mem_cons_of_mem _ hC'', ha''⟩
    simp only [crossPairs, List.nodup_append]
    refine ⟨hpb_nd, crossPairs_nodup Cs hCs_nd hCs_disj, ?_⟩
    intro p hp q hq hpq
    subst hpq
    have haC : p.1 ∈ C := ((mem_pairsBetween C _ p.1 p.2).mp hp).1
    obtain ⟨C', hC', haC'⟩ := hmem_cp Cs p.1 p.2 hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hC'
    exact hdisj 0 (j + 1) (by simp) (by simp; exact hj) (by omega) p.1 haC haC'

private theorem crossPairs_lower_bound {α : Type} :
    ∀ (Cs : List (List α)),
      (∀ C ∈ Cs, 1 ≤ C.length) →
      (Cs.length - 1) * (flattenComps Cs).length ≤ 2 * (crossPairs Cs).length
  | [], _ => by simp [flattenComps, crossPairs]
  | C :: Cs, hlen => by
    cases Cs with
    | nil => simp [flattenComps, crossPairs]
    | cons C2 rest =>
      have hlen_tail : ∀ C' ∈ C2 :: rest, 1 ≤ C'.length :=
        fun C' h => hlen C' (List.mem_cons_of_mem _ h)
      have ih := crossPairs_lower_bound (C2 :: rest) hlen_tail
      have hC1 : 1 ≤ C.length := hlen C List.mem_cons_self
      have hfl_ge : (C2 :: rest).length ≤ (flattenComps (C2 :: rest)).length := by
        have haux : ∀ L : List (List α), (∀ C' ∈ L, 1 ≤ C'.length) →
            L.length ≤ (flattenComps L).length := by
          intro L hL
          induction L with
          | nil => simp [flattenComps]
          | cons X Xs ihx =>
            have hX := hL X List.mem_cons_self
            have := ihx (fun Y hY => hL Y (List.mem_cons_of_mem _ hY))
            simp only [flattenComps, List.length_append, List.length_cons]
            omega
        exact haux (C2 :: rest) hlen_tail
      simp only [crossPairs, flattenComps, List.length_append, pairsBetween_length, List.length_cons] at ih ⊢
      have hmul1 : C.length * (C2 :: rest).length ≤ C.length * (flattenComps (C2 :: rest)).length :=
        Nat.mul_le_mul_left C.length hfl_ge
      have hmul2 : (flattenComps (C2 :: rest)).length ≤ C.length * (flattenComps (C2 :: rest)).length := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right (flattenComps (C2 :: rest)).length hC1
      simp only [flattenComps, List.length_append, List.length_cons] at hmul1 hmul2 ih
      calc (rest.length + 1 + 1 - 1) * (C.length + (C2.length + (flattenComps rest).length))
          = (rest.length + 1) * C.length + (rest.length + 1) * (C2.length + (flattenComps rest).length) := by
              rw [show rest.length + 1 + 1 - 1 = rest.length + 1 by omega, Nat.mul_add]
        _ = C.length * (rest.length + 1) +
              (rest.length * (C2.length + (flattenComps rest).length) + (C2.length + (flattenComps rest).length)) := by
              rw [Nat.mul_comm (rest.length + 1) C.length, Nat.add_mul, Nat.one_mul]
        _ ≤ C.length * (C2.length + (flattenComps rest).length) +
              (((rest.length + 1 - 1) * (C2.length + (flattenComps rest).length)) +
                C.length * (C2.length + (flattenComps rest).length)) := by
              rw [show rest.length + 1 - 1 = rest.length by omega]
              exact Nat.add_le_add hmul1 (Nat.add_le_add (Nat.le_refl _) hmul2)
        _ ≤ C.length * (C2.length + (flattenComps rest).length) +
              (2 * (C2.length * (flattenComps rest).length + (crossPairs rest).length) +
                C.length * (C2.length + (flattenComps rest).length)) := by
              exact Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add ih (Nat.le_refl _))
        _ = 2 * (C.length * (C2.length + (flattenComps rest).length) +
              (C2.length * (flattenComps rest).length + (crossPairs rest).length)) := by
              omega

private theorem crossPairs_mem_diff_comps {α : Type} :
    ∀ (Cs : List (List α)) (a b : α),
      (a, b) ∈ crossPairs Cs →
      ∃ i j : Nat, ∃ hi : i < Cs.length, ∃ hj : j < Cs.length, i < j ∧ a ∈ Cs[i] ∧ b ∈ Cs[j]
  | [], _, _, h => by cases h
  | C :: Cs, a, b, h => by
    rcases List.mem_append.mp h with h1 | h2
    · obtain ⟨ha, hb⟩ := (mem_pairsBetween C (flattenComps Cs) a b).mp h1
      obtain ⟨C', hC', hb'⟩ := (mem_flattenComps Cs b).mp hb
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hC'
      exact ⟨0, j + 1, by simp, by simp; exact hj, by omega, ha, hb'⟩
    · obtain ⟨i, j, hi, hj, hij, ha, hb⟩ := crossPairs_mem_diff_comps Cs a b h2
      exact ⟨i + 1, j + 1, by simp; exact hi, by simp; exact hj, by omega, ha, hb⟩

/-- **Even-N Enemy-Avoidance Dichotomy for any maximal `H_{m-1}`-matching decomposition `D`**. -/
theorem even_enemy_avoidance_dichotomy_of_decomp {m : Nat} (hm : 2 ≤ m) (P : PrefProfile (2 * m))
    (hno : ¬ admitsKStable P (m - 1)) (D : MaxHDecomp P) :
    4 ≤ D.U.length ∧
      ∃ z ∈ D.U, ∀ u ∈ D.U, u ≠ z →
        P.rank u z = 2 * m - 1 ∨ P.rank z u = 2 * m - 1 := by
  have hcnt := maxHDecomp_counts D
  have hpm := pairsMatching_spec D
  have hU_ge4 : 4 ≤ D.U.length := by
    apply Classical.byContradiction
    intro hlt
    have hcnt' : 2 * m - 2 ≤ matchedCount (pairsMatching D) := by omega
    exact hno (admitsKStable_of_large_H_matching hm P (pairsMatching D) hpm.1 hcnt')
  let n := D.U.length
  have hn_even : n % 2 = 0 := by dsimp [n]; omega
  let uAt : Fin n → Fin (2 * m) := fun i => D.U[i.val]
  have huAt_inj : ∀ i j : Fin n, uAt i = uAt j → i = j := fun i j heq =>
    Fin.ext (nodup_getElem_inj D.U_nodup i.val j.val i.isLt j.isLt heq)
  let E : BoolGraph n := {
    adj := fun i j => !(i == j) && decide (P.rank (uAt i) (uAt j) ≤ 2 * m - 2) &&
      decide (P.rank (uAt j) (uAt i) ≤ 2 * m - 2)
    symm := fun i j => by
      have hbeq : (i == j) = (j == i) := by
        by_cases h : i = j
        · subst h; simp
        · have hji : j ≠ i := Ne.symm h
          have h1 : (i == j) = false := Bool.eq_false_iff.mpr (fun heq => h (beq_iff_eq.mp heq))
          have h2 : (j == i) = false := Bool.eq_false_iff.mpr (fun heq => hji (beq_iff_eq.mp heq))
          rw [h1, h2]
      rw [hbeq]
      rw [Bool.and_assoc, Bool.and_assoc]
      congr 1
      exact Bool.and_comm _ _
    irrefl := fun i => by simp
  }
  have hnoPM : ¬ ∃ M2 : Matching n, IsPM E M2 := by
    rintro ⟨M2, hM2⟩
    apply hno
    -- Combine D.pairs (on V \ D.U) with M2 (on D.U)
    let M : Matching (2 * m) := {
      partner := fun x =>
        if hx : x ∈ D.U then
          let idx : Fin n := ⟨findPos D.U x hx, findPos_lt D.U x hx⟩
          uAt (M2.partner idx)
        else
          pairPartner D.pairs x
      involution := fun x => by
        dsimp only
        by_cases hx : x ∈ D.U
        · rw [dif_pos hx]
          let idx : Fin n := ⟨findPos D.U x hx, findPos_lt D.U x hx⟩
          have hym : uAt (M2.partner idx) ∈ D.U := List.getElem_mem (M2.partner idx).isLt
          rw [dif_pos hym]
          have hfp : findPos D.U (uAt (M2.partner idx)) hym = (M2.partner idx).val :=
            findPos_getElem D.U D.U_nodup (M2.partner idx).val (M2.partner idx).isLt hym
          have hidx' : (⟨findPos D.U (uAt (M2.partner idx)) hym, findPos_lt D.U _ hym⟩ : Fin n) =
              M2.partner idx := Fin.ext hfp
          rw [hidx', M2.involution]
          exact getElem_findPos D.U x hx
        · rw [dif_neg hx]
          have hxV : x ∈ pairsVerts D.pairs := by
            cases D.cover_all x with
            | inl h => exact absurd h hx
            | inr h => exact h
          have hpx : pairPartner D.pairs x ∈ pairsVerts D.pairs := by
            have hadj : ∀ p ∈ D.pairs, (completeBoolGraph (2 * m)).adj p.1 p.2 = true := fun p hp => by
              simp [completeBoolGraph, (D.pairs_H p hp).1]
            have hspec := pairPartner_mem_spec (completeBoolGraph (2 * m)) D.pairs D.verts_nodup hadj x hxV
            apply Classical.byContradiction
            intro hnot
            have h3 := pairPartner_not_mem D.pairs (pairPartner D.pairs x) hnot
            exact hspec.2.1 (hspec.1.symm.trans h3).symm
          have hpnU : pairPartner D.pairs x ∉ D.U := fun hm' => D.disjoint_UV _ hm' hpx
          rw [dif_neg hpnU]
          exact (pairsMatching D).involution x
    }
    refine ⟨M, fun x y ⟨hxy, hMxy, h1, h2⟩ => ?_⟩
    have hxU : x ∈ D.U := by
      apply Classical.byContradiction
      intro hxn
      have hMeq : M.partner x = (pairsMatching D).partner x := by
        dsimp only [M, pairsMatching]
        exact dif_neg hxn
      have hfix : (pairsMatching D).partner x ≠ x := by
        intro hfix
        have hxV : x ∈ pairsVerts D.pairs := by
          cases D.cover_all x with
          | inl h => exact absurd h hxn
          | inr h => exact h
        have hadj : ∀ p ∈ D.pairs, (completeBoolGraph (2 * m)).adj p.1 p.2 = true := fun p hp => by
          simp [completeBoolGraph, (D.pairs_H p hp).1]
        exact (pairPartner_mem_spec (completeBoolGraph (2 * m)) D.pairs D.verts_nodup hadj x hxV).2.1 hfix
      have hpk := hpm.1 x hfix
      have hpos := (P.valid.2.1 x y hxy.symm).1
      rw [hMeq] at h1
      omega
    have hyU : y ∈ D.U := by
      apply Classical.byContradiction
      intro hyn
      have hMeq : M.partner y = (pairsMatching D).partner y := by
        dsimp only [M, pairsMatching]
        exact dif_neg hyn
      have hfix : (pairsMatching D).partner y ≠ y := by
        intro hfix
        have hyV : y ∈ pairsVerts D.pairs := by
          cases D.cover_all y with
          | inl h => exact absurd h hyn
          | inr h => exact h
        have hadj : ∀ p ∈ D.pairs, (completeBoolGraph (2 * m)).adj p.1 p.2 = true := fun p hp => by
          simp [completeBoolGraph, (D.pairs_H p hp).1]
        exact (pairPartner_mem_spec (completeBoolGraph (2 * m)) D.pairs D.verts_nodup hadj y hyV).2.1 hfix
      have hpk := hpm.1 y hfix
      have hpos := (P.valid.2.1 y x hxy).1
      rw [hMeq] at h2
      omega
    let ix : Fin n := ⟨findPos D.U x hxU, findPos_lt D.U x hxU⟩
    let iy : Fin n := ⟨findPos D.U y hyU, findPos_lt D.U y hyU⟩
    have hx_eq : uAt ix = x := getElem_findPos D.U x hxU
    have hy_eq : uAt iy = y := getElem_findPos D.U y hyU
    have hMx : M.partner x = uAt (M2.partner ix) := by
      dsimp only [M]; split; rfl; next h => exact absurd hxU h
    have hMy : M.partner y = uAt (M2.partner iy) := by
      dsimp only [M]; split; rfl; next h => exact absurd hyU h
    have hEx := (hM2 ix).2
    have hEy := (hM2 iy).2
    simp only [E, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq] at hEx hEy
    rw [hx_eq, ← hMx] at hEx
    rw [hy_eq, ← hMy] at hEy
    have hr_x : P.rank x y ≤ m - 1 := by omega
    have hr_y : P.rank y x ≤ m - 1 := by omega
    exact D.U_H_empty x hxU y hyU hxy ⟨hr_x, hr_y⟩
  obtain ⟨W⟩ := tutte_factor E hn_even hnoPM
  -- Parity: oddComps.length % 2 = W.S.length % 2
  let oddComps := W.comps.filter (fun C => C.length % 2 == 1)
  have hfl_nd := flattenComps_nodup W.comps (fun C hC => (W.comps_nonempty_nodup C hC).2) W.comps_pairwise_disjoint
  have hS_fl_nd : (W.S ++ flattenComps W.comps).Nodup := by
    rw [List.nodup_append]
    refine ⟨W.S_nodup, hfl_nd, fun a ha b hb hab => ?_⟩
    subst hab
    obtain ⟨C, hC, haC⟩ := (mem_flattenComps W.comps a).mp hb
    exact W.comps_disjoint_S C hC a haC ha
  have hS_fl_cov : ∀ i : Fin n, i ∈ W.S ++ flattenComps W.comps := by
    intro i
    rw [List.mem_append]
    by_cases hiS : i ∈ W.S
    · left; exact hiS
    · right; exact (mem_flattenComps W.comps i).mpr (W.comps_cover i hiS)
  have hlen1 := list_nodup_length_le hS_fl_nd (fun z _ => List.mem_finRange z)
  have hlen2 := list_nodup_length_le (List.nodup_finRange n) (fun z _ => hS_fl_cov z)
  have hsum_eq : W.S.length + (W.comps.map List.length).sum = n := by
    simp only [List.length_append, List.length_finRange, flattenComps_length] at hlen1 hlen2
    omega
  have hodd_mod : oddComps.length % 2 = W.S.length % 2 := by
    have hm2 := sum_length_mod2 W.comps
    dsimp only [oddComps]
    omega
  have hodd_ge : W.S.length + 2 ≤ oddComps.length := by
    have hgt := W.odd_gt
    dsimp only [oddComps] at hodd_mod ⊢
    omega
  -- Enemy double-counting on oddComps
  have hE_false_enemy : ∀ a b : Fin n, a ≠ b → E.adj a b = false →
      P.rank (uAt a) (uAt b) = 2 * m - 1 ∨ P.rank (uAt b) (uAt a) = 2 * m - 1 := by
    intro a b hab hfalse
    have huab : uAt a ≠ uAt b := fun h => hab (huAt_inj a b h)
    have hb1 := (P.valid.2.1 (uAt a) (uAt b) huab.symm).2
    have hb2 := (P.valid.2.1 (uAt b) (uAt a) huab).2
    simp only [E, Bool.and_eq_false_iff, Bool.not_eq_false', beq_iff_eq, decide_eq_false_iff_not] at hfalse
    rcases hfalse with (h1 | h1) | h2
    · exact absurd h1 hab
    · left; omega
    · right; omega
  let enemy (a : Fin n) : Option (Fin n) :=
    (List.finRange n).find? (fun b => P.rank (uAt a) (uAt b) == 2 * m - 1)
  have enemy_spec : ∀ a b : Fin n, P.rank (uAt a) (uAt b) = 2 * m - 1 → enemy a = some b := by
    intro a b hrank
    have hex : ∃ x ∈ List.finRange n,
        (List.finRange n).find? (fun y => P.rank (uAt a) (uAt y) == 2 * m - 1) = some x ∧
        (P.rank (uAt a) (uAt x) == 2 * m - 1) = true := by
      have hfind : ∀ (l : List (Fin n)), b ∈ l →
          (fun y => P.rank (uAt a) (uAt y) == 2 * m - 1) b = true →
          ∃ x ∈ l, l.find? (fun y => P.rank (uAt a) (uAt y) == 2 * m - 1) = some x ∧
            (P.rank (uAt a) (uAt x) == 2 * m - 1) = true := by
        intro l hbl hp
        induction l with
        | nil => cases hbl
        | cons z zs ih =>
          dsimp only [List.find?]
          by_cases hpz : (P.rank (uAt a) (uAt z) == 2 * m - 1) = true
          · exact ⟨z, List.mem_cons_self, by simp [hpz], hpz⟩
          · have hpf : (P.rank (uAt a) (uAt z) == 2 * m - 1) = false := Bool.eq_false_iff.mpr hpz
            rcases List.mem_cons.mp hbl with rfl | hbzs
            · exact absurd hp hpz
            · obtain ⟨x, hx, hf, hpx⟩ := ih hbzs
              exact ⟨x, List.mem_cons_of_mem _ hx, by simp [hpf, hf], hpx⟩
      exact hfind (List.finRange n) (List.mem_finRange b) (by simp [hrank])
    obtain ⟨x, _, hx, hx_prop⟩ := hex
    simp only [beq_iff_eq] at hx_prop
    have hx_eq : x = b := huAt_inj x b (P.valid.2.2 (uAt a) (uAt x) (uAt b) (hx_prop.trans hrank.symm))
    rwa [hx_eq] at hx
  -- Any list of disjoint pairs (a, b) with a ≠ b and E.adj a b = false maps injectively into vertices
  have hpairs_le_verts : ∀ (ps : List (Fin n × Fin n)) (vs : List (Fin n)),
      ps.Nodup → vs.Nodup →
      (∀ p ∈ ps, p.1 ∈ vs ∧ p.2 ∈ vs ∧ p.1 ≠ p.2 ∧ E.adj p.1 p.2 = false) →
      (∀ p ∈ ps, (p.2, p.1) ∉ ps) →
      ps.length ≤ vs.length := by
    intro ps vs hps_nd hvs_nd hps_ok hno_rev
    let charge (p : Fin n × Fin n) : Fin n :=
      if enemy p.1 = some p.2 then p.1 else p.2
    have hcharge_mem : ∀ p ∈ ps, charge p ∈ vs := fun p hp => by
      dsimp only [charge]
      split
      · exact (hps_ok p hp).1
      · exact (hps_ok p hp).2.1
    have hcharge_inj : ∀ p1 ∈ ps, ∀ p2 ∈ ps, charge p1 = charge p2 → p1 = p2 := by
      intro p1 hp1 p2 hp2 heq
      have h1 := hps_ok p1 hp1
      have h2 := hps_ok p2 hp2
      have hdis1 := hE_false_enemy p1.1 p1.2 h1.2.2.1 h1.2.2.2
      have hdis2 := hE_false_enemy p2.1 p2.2 h2.2.2.1 h2.2.2.2
      dsimp only [charge] at heq
      by_cases he1 : enemy p1.1 = some p1.2 <;> by_cases he2 : enemy p2.1 = some p2.2
      · simp only [he1, he2, ite_true] at heq
        rw [heq] at he1
        rw [he1] at he2
        have hb : p1.2 = p2.2 := Option.some.inj he2
        exact Prod.ext heq hb
      · simp only [he1, he2, ite_true, ite_false] at heq
        have he2' : enemy p2.2 = some p2.1 := by
          rcases hdis2 with h21 | h22
          · exact absurd (enemy_spec p2.1 p2.2 h21) he2
          · exact enemy_spec p2.2 p2.1 h22
        rw [← heq] at he2'
        rw [he1] at he2'
        have hb : p1.2 = p2.1 := Option.some.inj he2'
        have hrev : (p2.2, p2.1) = p1 := Prod.ext heq.symm hb.symm
        exact absurd (hrev ▸ hp1) (hno_rev p2 hp2)
      · simp only [he1, he2, ite_true, ite_false] at heq
        have he1' : enemy p1.2 = some p1.1 := by
          rcases hdis1 with h11 | h12
          · exact absurd (enemy_spec p1.1 p1.2 h11) he1
          · exact enemy_spec p1.2 p1.1 h12
        rw [heq] at he1'
        rw [he2] at he1'
        have hb : p1.1 = p2.2 := Option.some.inj he1'.symm
        have hrev : (p1.2, p1.1) = p2 := Prod.ext heq hb
        exact absurd (hrev ▸ hp2) (hno_rev p1 hp1)
      · simp only [he1, he2, ite_false] at heq
        have he1' : enemy p1.2 = some p1.1 := by
          rcases hdis1 with h11 | h12
          · exact absurd (enemy_spec p1.1 p1.2 h11) he1
          · exact enemy_spec p1.2 p1.1 h12
        have he2' : enemy p2.2 = some p2.1 := by
          rcases hdis2 with h21 | h22
          · exact absurd (enemy_spec p2.1 p2.2 h21) he2
          · exact enemy_spec p2.2 p2.1 h22
        rw [heq] at he1'
        rw [he1'] at he2'
        have ha : p1.1 = p2.1 := Option.some.inj he2'
        exact Prod.ext ha heq
    have hmap_nd : (ps.map charge).Nodup := by
      clear hvs_nd hcharge_mem hps_ok hno_rev
      induction ps with
      | nil => exact List.nodup_nil
      | cons q qs ih =>
        rw [List.map_cons, List.nodup_cons]
        have hndq := List.nodup_cons.mp hps_nd
        refine ⟨?_, ih hndq.2 (fun p1 hp1 p2 hp2 => hcharge_inj p1 (List.mem_cons_of_mem _ hp1) p2 (List.mem_cons_of_mem _ hp2))⟩
        intro hm
        obtain ⟨r, hr, hqr⟩ := List.mem_map.mp hm
        have heq := hcharge_inj r (List.mem_cons_of_mem _ hr) q List.mem_cons_self hqr
        exact hndq.1 (heq ▸ hr)
    have hle := list_nodup_length_le hmap_nd (fun v hv => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact hcharge_mem p hp)
    simpa using hle
  -- Apply hpairs_le_verts to crossPairs oddComps and flattenComps oddComps
  have hodd_nd : ∀ C ∈ oddComps, C.Nodup := fun C hC =>
    (W.comps_nonempty_nodup C (List.mem_filter.mp hC).1).2
  have hodd_ge1 : ∀ C ∈ oddComps, 1 ≤ C.length := fun C hC => by
    have hf := (List.mem_filter.mp hC).2
    simp only [beq_iff_eq] at hf
    omega
  -- Index correspondence from oddComps into W.comps
  have hfilter_inj : ∀ (L : List (List (Fin n))) (p : List (Fin n) → Bool)
      (i : Nat) (hi : i < (L.filter p).length),
      ∃ ci : Nat, ∃ _ : ci < L.length, (L.filter p)[i] = L[ci] ∧
        ∀ j : Nat, (hj : j < (L.filter p).length) → i ≠ j →
          ∃ cj : Nat, ∃ _ : cj < L.length, (L.filter p)[j] = L[cj] ∧ ci ≠ cj := by
    intro L p
    induction L with
    | nil => intro i hi; simp at hi
    | cons X Xs ih =>
      intro i hi
      by_cases hpx : p X = true
      · simp only [List.filter_cons, hpx, ite_true] at hi ⊢
        cases i with
        | zero =>
          refine ⟨0, by simp, rfl, fun j hj hne => ?_⟩
          cases j with
          | zero => exact absurd rfl hne
          | succ j' =>
            obtain ⟨cj', hcj', hX', _⟩ := ih j' (by simp at hj; omega)
            exact ⟨cj' + 1, by simp; exact hcj', hX', by omega⟩
        | succ i' =>
          obtain ⟨ci', hci', hX', hrest⟩ := ih i' (by simp at hi; omega)
          refine ⟨ci' + 1, by simp; exact hci', hX', fun j hj hne => ?_⟩
          cases j with
          | zero => exact ⟨0, by simp, rfl, by omega⟩
          | succ j' =>
            obtain ⟨cj', hcj', hX'', hne'⟩ := hrest j' (by simp at hj; omega) (by omega)
            exact ⟨cj' + 1, by simp; exact hcj', hX'', by omega⟩
      · have hpf : p X = false := Bool.eq_false_iff.mpr hpx
        simp only [List.filter_cons, hpf, ite_false] at hi ⊢
        obtain ⟨ci', hci', hX', hrest⟩ := ih i hi
        refine ⟨ci' + 1, by simp; exact hci', hX', fun j hj hne => ?_⟩
        obtain ⟨cj', hcj', hX'', hne'⟩ := hrest j hj hne
        exact ⟨cj' + 1, by simp; exact hcj', hX'', by omega⟩
  have hodd_comp_diff : ∀ i j : Nat, (hi : i < oddComps.length) → (hj : j < oddComps.length) →
      i ≠ j → ∃ ci cj : Nat, ∃ _ : ci < W.comps.length, ∃ _ : cj < W.comps.length,
        ci ≠ cj ∧ oddComps[i] = W.comps[ci] ∧ oddComps[j] = W.comps[cj] := by
    intro i j hi hj hij
    obtain ⟨ci, hci, h1, hrest⟩ := hfilter_inj W.comps (fun C => C.length % 2 == 1) i hi
    obtain ⟨cj, hcj, h2, hne⟩ := hrest j hj hij
    exact ⟨ci, cj, hci, hcj, hne, h1, h2⟩
  have hodd_disj : ∀ i j : Nat, (hi : i < oddComps.length) → (hj : j < oddComps.length) →
      i ≠ j → ∀ x ∈ oddComps[i], x ∉ oddComps[j] := by
    intro i j hi hj hij x hx
    obtain ⟨ci, cj, hci, hcj, hne, h1, h2⟩ := hodd_comp_diff i j hi hj hij
    rw [h1] at hx; rw [h2]
    exact W.comps_pairwise_disjoint ci cj hci hcj hne x hx
  have hodd_no_cross : ∀ i j : Nat, (hi : i < oddComps.length) → (hj : j < oddComps.length) →
      i ≠ j → ∀ x ∈ oddComps[i], ∀ y ∈ oddComps[j], E.adj x y = false := by
    intro i j hi hj hij x hx y hy
    obtain ⟨ci, cj, hci, hcj, hne, h1, h2⟩ := hodd_comp_diff i j hi hj hij
    rw [h1] at hx; rw [h2] at hy
    exact W.comps_no_cross_edge ci cj hci hcj hne x hx y hy
  have hcp_nd := crossPairs_nodup oddComps hodd_nd hodd_disj
  have hfl_odd_nd := flattenComps_nodup oddComps hodd_nd hodd_disj
  have hcp_le : (crossPairs oddComps).length ≤ (flattenComps oddComps).length := by
    apply hpairs_le_verts (crossPairs oddComps) (flattenComps oddComps) hcp_nd hfl_odd_nd
    · intro p hp
      obtain ⟨i, j, hi, hj, hij, ha, hb⟩ := crossPairs_mem_diff_comps oddComps p.1 p.2 hp
      refine ⟨(mem_flattenComps oddComps p.1).mpr ⟨oddComps[i], List.getElem_mem hi, ha⟩,
              (mem_flattenComps oddComps p.2).mpr ⟨oddComps[j], List.getElem_mem hj, hb⟩, ?_,
              hodd_no_cross i j hi hj (by omega) p.1 ha p.2 hb⟩
      intro heq
      exact hodd_disj i j hi hj (by omega) p.1 ha (heq ▸ hb)
    · intro p hp hrev
      obtain ⟨i1, j1, hi1, hj1, hij1, ha1, hb1⟩ := crossPairs_mem_diff_comps oddComps p.1 p.2 hp
      obtain ⟨i2, j2, hi2, hj2, hij2, hb2, ha2⟩ := crossPairs_mem_diff_comps oddComps p.2 p.1 hrev
      have hi12 : i1 = j2 := by
        apply Classical.byContradiction
        intro hne
        exact hodd_disj i1 j2 hi1 hj2 hne p.1 ha1 ha2
      have hj12 : j1 = i2 := by
        apply Classical.byContradiction
        intro hne
        exact hodd_disj j1 i2 hj1 hi2 hne p.2 hb1 hb2
      omega
  have hcp_lb := crossPairs_lower_bound oddComps hodd_ge1
  have hfl_ge2 : 2 ≤ (flattenComps oddComps).length := by
    have hge_o : oddComps.length ≤ (flattenComps oddComps).length := by
      suffices h : ∀ L : List (List (Fin n)), (∀ C ∈ L, 1 ≤ C.length) →
          L.length ≤ (flattenComps L).length from h oddComps hodd_ge1
      intro L hL
      induction L with
      | nil => simp [flattenComps]
      | cons C Cs ih =>
        have hC1 := hL C List.mem_cons_self
        have := ih (fun C' h' => hL C' (List.mem_cons_of_mem _ h'))
        simp [flattenComps]
        omega
    omega
  have hodd_le3 : oddComps.length ≤ 3 := by
    apply Classical.byContradiction
    intro hgt3
    have h4 : 3 ≤ oddComps.length - 1 := by omega
    have hm1 := Nat.mul_le_mul_right (flattenComps oddComps).length h4
    omega
  -- Helper: if z : Fin n has E.adj z u = false for all u ≠ z, we get Case I!
  have caseI_of_isolated : ∀ z : Fin n, (∀ u : Fin n, u ≠ z → E.adj z u = false) →
      ∃ z' ∈ D.U, ∀ u' ∈ D.U, u' ≠ z' → P.rank u' z' = 2 * m - 1 ∨ P.rank z' u' = 2 * m - 1 := by
    intro z hiz
    refine ⟨uAt z, List.getElem_mem z.isLt, fun u' hu' hne => ?_⟩
    let u : Fin n := ⟨findPos D.U u' hu', findPos_lt D.U u' hu'⟩
    have hu_eq : uAt u = u' := getElem_findPos D.U u' hu'
    have huz : u ≠ z := fun h => hne (by rw [← hu_eq, h])
    have hdisj := hE_false_enemy z u huz.symm (hiz u huz)
    rw [hu_eq] at hdisj
    exact Or.symm hdisj
  have hodd_mod1 : ∀ C ∈ oddComps, C.length % 2 = 1 := fun C hC => by
    have hf := (List.mem_filter.mp hC).2
    simp only [beq_iff_eq] at hf
    exact hf
  by_cases hS0 : W.S.length = 0
  · -- Case A: S = [], oddComps = [C1, C2]
    have hodd2 : oddComps.length = 2 := by omega
    cases hodd_eq : oddComps with
    | nil => simp [hodd_eq] at hodd2
    | cons C1 rest =>
      cases rest with
      | nil => simp [hodd_eq] at hodd2
      | cons C2 rest2 =>
        cases rest2 with
        | cons _ _ => simp [hodd_eq] at hodd2
        | nil =>
          rw [hodd_eq] at hcp_le hodd_ge1 hodd_mod1 hodd_comp_diff
          simp only [crossPairs, flattenComps, List.append_nil, List.length_append,
            pairsBetween_length, List.length_nil, Nat.mul_zero, Nat.add_zero] at hcp_le
          have hC1_pos : 1 ≤ C1.length := hodd_ge1 C1 List.mem_cons_self
          have hC2_pos : 1 ≤ C2.length := hodd_ge1 C2 (List.mem_cons_of_mem _ List.mem_cons_self)
          have hC1_odd : C1.length % 2 = 1 := hodd_mod1 C1 List.mem_cons_self
          have hC2_odd : C2.length % 2 = 1 := hodd_mod1 C2 (List.mem_cons_of_mem _ List.mem_cons_self)
          have h1_or : C1.length = 1 ∨ C2.length = 1 := by
            apply Classical.byContradiction
            intro hnot
            have h13 : 3 ≤ C1.length := by omega
            have h23 : 3 ≤ C2.length := by omega
            have hm1 : 3 * C2.length ≤ C1.length * C2.length := Nat.mul_le_mul_right C2.length h13
            have hm2 : C1.length * 3 ≤ C1.length * C2.length :=
              Nat.mul_le_mul_left C1.length h23
            omega
          have hS_nil : W.S = [] := List.eq_nil_of_length_eq_zero hS0
          have hsolo_caseI : ∀ ci : Nat, (hci : ci < W.comps.length) → W.comps[ci].length = 1 →
              ∃ z' ∈ D.U, ∀ u' ∈ D.U, u' ≠ z' →
                P.rank u' z' = 2 * m - 1 ∨ P.rank z' u' = 2 * m - 1 := by
            intro ci hci hlen1
            have hne_nil : W.comps[ci] ≠ [] := (W.comps_nonempty_nodup _ (List.getElem_mem hci)).1
            cases hC_eq : W.comps[ci] with
            | nil => exact absurd hC_eq hne_nil
            | cons z tl =>
              have htl : tl = [] := by rw [hC_eq] at hlen1; simpa using hlen1
              subst htl
              apply caseI_of_isolated z
              intro u huz
              have hu_nS : u ∉ W.S := by rw [hS_nil]; simp
              obtain ⟨Cu, hCu, huCu⟩ := W.comps_cover u hu_nS
              obtain ⟨cj, hcj, rfl⟩ := List.mem_iff_getElem.mp hCu
              have hne_c : ci ≠ cj := by
                intro heq; subst heq
                rw [hC_eq] at huCu
                simp at huCu
                exact huz huCu
              exact W.comps_no_cross_edge ci cj hci hcj hne_c z (by rw [hC_eq]; simp) u huCu
          rcases h1_or with h1 | h2
          · obtain ⟨ci, _, hci, _, _, hc_eq, _⟩ := hodd_comp_diff 0 1 (by simp) (by simp) (by omega)
            simp only [List.getElem_cons_zero] at hc_eq
            exact ⟨hU_ge4, hsolo_caseI ci hci (hc_eq ▸ h1)⟩
          · obtain ⟨_, cj, _, hcj, _, _, hc_eq⟩ := hodd_comp_diff 0 1 (by simp) (by simp) (by omega)
            simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hc_eq
            exact ⟨hU_ge4, hsolo_caseI cj hcj (hc_eq ▸ h2)⟩
  · -- Case B: W.S.length = 1, oddComps = [C1, C2, C3] -> Case-II Kill!
    have hS1 : W.S.length = 1 := by omega
    have hodd3 : oddComps.length = 3 := by omega
    cases hodd_eq : oddComps with
    | nil => simp [hodd_eq] at hodd3
    | cons C1 rest =>
      cases rest with
      | nil => simp [hodd_eq] at hodd3
      | cons C2 rest2 =>
        cases rest2 with
        | nil => simp [hodd_eq] at hodd3
        | cons C3 rest3 =>
          cases rest3 with
          | cons _ _ => simp [hodd_eq] at hodd3
          | nil =>
            rw [hodd_eq] at hcp_le hodd_ge1 hodd_comp_diff
            simp only [crossPairs, flattenComps, List.append_nil, List.length_append,
              pairsBetween_length] at hcp_le
            have hC1_pos : 1 ≤ C1.length := hodd_ge1 C1 List.mem_cons_self
            have hC2_pos : 1 ≤ C2.length := hodd_ge1 C2 (List.mem_cons_of_mem _ List.mem_cons_self)
            have hC3_pos : 1 ≤ C3.length := hodd_ge1 C3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hC1_1 : C1.length = 1 := by
              apply Classical.byContradiction
              intro h2
              have hC1_ge2 : 2 ≤ C1.length := by omega
              have hm1 : 2 * (C2.length + C3.length) ≤ C1.length * (C2.length + C3.length) :=
                Nat.mul_le_mul_right _ hC1_ge2
              have hm2 : C1.length * 2 ≤ C1.length * (C2.length + C3.length) :=
                Nat.mul_le_mul_left C1.length (by omega)
              have hm3 : C2.length ≤ C2.length * C3.length := Nat.le_mul_of_pos_right C2.length hC3_pos
              omega
            rw [hC1_1, Nat.one_mul] at hcp_le
            have hC23 : C2.length * C3.length ≤ 1 := by omega
            have hC2_1 : C2.length = 1 := by
              apply Classical.byContradiction
              intro h2
              have : 2 ≤ C2.length * C3.length := by
                calc 2 = 2 * 1 := by omega
                  _ ≤ C2.length * C3.length := Nat.mul_le_mul (by omega) hC3_pos
              omega
            have hC3_1 : C3.length = 1 := by rw [hC2_1, Nat.one_mul] at hC23; omega
            cases hS_eq : W.S with
            | nil => rw [hS_eq] at hS1; simp at hS1
            | cons v sv =>
              have hsv : sv = [] := by rw [hS_eq] at hS1; simpa using hS1
              subst hsv
              -- Extract the 3 singleton vertices a, b, c
              obtain ⟨c1, c2, hc1, hc2, hne12, hC1_eq, hC2_eq⟩ := hodd_comp_diff 0 1 (by simp) (by simp) (by omega)
              obtain ⟨c1', c3, hc1', hc3, hne13, hC1_eq', hC3_eq⟩ := hodd_comp_diff 0 2 (by simp) (by simp) (by omega)
              obtain ⟨c2', c3', hc2', hc3', hne23, hC2_eq', hC3_eq'⟩ := hodd_comp_diff 1 2 (by simp) (by simp) (by omega)
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hC1_eq hC2_eq hC1_eq' hC3_eq hC2_eq' hC3_eq'
              have hc1_eq : c1 = c1' := by
                apply Classical.byContradiction
                intro hne
                have hne_emp := (W.comps_nonempty_nodup _ (List.getElem_mem hc1)).1
                cases h1 : W.comps[c1] with
                | nil => exact hne_emp h1
                | cons z _ =>
                  have hz : z ∈ W.comps[c1'] := by rw [← hC1_eq', hC1_eq, h1]; simp
                  exact W.comps_pairwise_disjoint c1 c1' hc1 hc1' hne z (by rw [h1]; simp) hz
              subst hc1_eq
              have hc2_eq : c2 = c2' := by
                apply Classical.byContradiction
                intro hne
                have hne_emp := (W.comps_nonempty_nodup _ (List.getElem_mem hc2)).1
                cases h1 : W.comps[c2] with
                | nil => exact hne_emp h1
                | cons z _ =>
                  have hz : z ∈ W.comps[c2'] := by rw [← hC2_eq', hC2_eq, h1]; simp
                  exact W.comps_pairwise_disjoint c2 c2' hc2 hc2' hne z (by rw [h1]; simp) hz
              subst hc2_eq
              have hc3_eq : c3 = c3' := by
                apply Classical.byContradiction
                intro hne
                have hne_emp := (W.comps_nonempty_nodup _ (List.getElem_mem hc3)).1
                cases h1 : W.comps[c3] with
                | nil => exact hne_emp h1
                | cons z _ =>
                  have hz : z ∈ W.comps[c3'] := by rw [← hC3_eq', hC3_eq, h1]; simp
                  exact W.comps_pairwise_disjoint c3 c3' hc3 hc3' hne z (by rw [h1]; simp) hz
              subst hc3_eq
              cases C1 with
              | nil => simp at hC1_pos
              | cons a ta =>
                have hta : ta = [] := by simpa using hC1_1
                subst hta
                cases C2 with
                | nil => simp at hC2_pos
                | cons b tb =>
                  have htb : tb = [] := by simpa using hC2_1
                  subst htb
                  cases C3 with
                  | nil => simp at hC3_pos
                  | cons c tc =>
                    have htc : tc = [] := by simpa using hC3_1
                    subst htc
                    have ha_nS : a ∉ [v] := by rw [← hS_eq]; exact W.comps_disjoint_S [a] (hC1_eq ▸ List.getElem_mem hc1) a (by simp)
                    have hb_nS : b ∉ [v] := by rw [← hS_eq]; exact W.comps_disjoint_S [b] (hC2_eq ▸ List.getElem_mem hc2) b (by simp)
                    have hc_nS : c ∉ [v] := by rw [← hS_eq]; exact W.comps_disjoint_S [c] (hC3_eq ▸ List.getElem_mem hc3) c (by simp)
                    have hva : v ≠ a := fun h => ha_nS (by simp [h])
                    have hvb : v ≠ b := fun h => hb_nS (by simp [h])
                    have hvc : v ≠ c := fun h => hc_nS (by simp [h])
                    have hab : a ≠ b := fun h =>
                      W.comps_pairwise_disjoint c1 c2 hc1 hc2 hne12 a (by rw [← hC1_eq]; simp) (by rw [← hC2_eq, h]; simp)
                    have hac : a ≠ c := fun h =>
                      W.comps_pairwise_disjoint c1 c3 hc1 hc3 hne13 a (by rw [← hC1_eq]; simp) (by rw [← hC3_eq, h]; simp)
                    have hbc : b ≠ c := fun h =>
                      W.comps_pairwise_disjoint c2 c3 hc2 hc3 hne23 b (by rw [← hC2_eq]; simp) (by rw [← hC3_eq, h]; simp)
                    have hEab : E.adj a b = false :=
                      W.comps_no_cross_edge c1 c2 hc1 hc2 hne12 a (by rw [← hC1_eq]; simp) b (by rw [← hC2_eq]; simp)
                    have hEac : E.adj a c = false :=
                      W.comps_no_cross_edge c1 c3 hc1 hc3 hne13 a (by rw [← hC1_eq]; simp) c (by rw [← hC3_eq]; simp)
                    have hEbc : E.adj b c = false :=
                      W.comps_no_cross_edge c2 c3 hc2 hc3 hne23 b (by rw [← hC2_eq]; simp) c (by rw [← hC3_eq]; simp)
                    -- Check n = 4 (no extra vertex w ∉ [v, a, b, c])
                    have hcov4 : ∀ w : Fin n, w ∈ [v, a, b, c] := by
                      intro w
                      apply Classical.byContradiction
                      intro hwn
                      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hwn
                      have hw_nS : w ∉ W.S := by rw [hS_eq]; simp [hwn.1]
                      obtain ⟨Cw, hCw, hwCw⟩ := W.comps_cover w hw_nS
                      obtain ⟨cw, hcw, rfl⟩ := List.mem_iff_getElem.mp hCw
                      have hcw1 : cw ≠ c1 := fun h => by subst h; rw [← hC1_eq] at hwCw; exact hwn.2.1 (by simpa using hwCw)
                      have hcw2 : cw ≠ c2 := fun h => by subst h; rw [← hC2_eq] at hwCw; exact hwn.2.2.1 (by simpa using hwCw)
                      have hcw3 : cw ≠ c3 := fun h => by subst h; rw [← hC3_eq] at hwCw; exact hwn.2.2.2 (by simpa using hwCw)
                      have hEwa : E.adj w a = false := W.comps_no_cross_edge cw c1 hcw hc1 hcw1 w hwCw a (by rw [← hC1_eq]; simp)
                      have hEwb : E.adj w b = false := W.comps_no_cross_edge cw c2 hcw hc2 hcw2 w hwCw b (by rw [← hC2_eq]; simp)
                      have hEwc : E.adj w c = false := W.comps_no_cross_edge cw c3 hcw hc3 hcw3 w hwCw c (by rw [← hC3_eq]; simp)
                      have h6_nd : [(w, a), (w, b), (w, c), (a, b), (a, c), (b, c)].Nodup := by
                        simp [hwn.1, hwn.2.1, hwn.2.2.1, hwn.2.2.2, hab, hac, hbc]
                      have h4_nd : [w, a, b, c].Nodup := by
                        simp [hwn.2.1, hwn.2.2.1, hwn.2.2.2, hab, hac, hbc]
                      have h6_le := hpairs_le_verts [(w, a), (w, b), (w, c), (a, b), (a, c), (b, c)]
                        [w, a, b, c] h6_nd h4_nd
                        (fun p hp => by
                          rcases List.mem_cons.mp hp with rfl | hp
                          · exact ⟨by simp, by simp, hwn.2.1, hEwa⟩
                          · rcases List.mem_cons.mp hp with rfl | hp
                            · exact ⟨by simp, by simp, hwn.2.2.1, hEwb⟩
                            · rcases List.mem_cons.mp hp with rfl | hp
                              · exact ⟨by simp, by simp, hwn.2.2.2, hEwc⟩
                              · rcases List.mem_cons.mp hp with rfl | hp
                                · exact ⟨by simp, by simp, hab, hEab⟩
                                · rcases List.mem_cons.mp hp with rfl | hp
                                  · exact ⟨by simp, by simp, hac, hEac⟩
                                  · rcases List.mem_cons.mp hp with rfl | hp
                                    · exact ⟨by simp, by simp, hbc, hEbc⟩
                                    · cases hp)
                        (fun p hp => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
                          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
                            rintro (h | h | h | h | h | h) <;>
                            have h1 := (Prod.mk.inj h).1 <;>
                            have h2 := (Prod.mk.inj h).2 <;>
                            first
                            | exact hwn.2.1 h1 | exact hwn.2.1 h2 | exact hwn.2.1 h1.symm | exact hwn.2.1 h2.symm
                            | exact hwn.2.2.1 h1 | exact hwn.2.2.1 h2 | exact hwn.2.2.1 h1.symm | exact hwn.2.2.1 h2.symm
                            | exact hwn.2.2.2 h1 | exact hwn.2.2.2 h2 | exact hwn.2.2.2 h1.symm | exact hwn.2.2.2 h2.symm
                            | exact hab h1 | exact hab h2 | exact hab h1.symm | exact hab h2.symm
                            | exact hac h1 | exact hac h2 | exact hac h1.symm | exact hac h2.symm
                            | exact hbc h1 | exact hbc h2 | exact hbc h1.symm | exact hbc h2.symm)
                      simp at h6_le
                    -- If any of E v a, E v b, E v c is false, that vertex is isolated -> Case I!
                    by_cases hEva : E.adj v a = true
                    · by_cases hEvb : E.adj v b = true
                      · by_cases hEvc : E.adj v c = true
                        · -- Case-II Kill! Choose x* ∈ {a, b, c} minimizing P.rank (uAt v) (uAt x)
                          exfalso
                          have caseII_kill : ∀ xs ys zs : Fin n,
                              (∀ w : Fin n, w ∈ [v, xs, ys, zs]) →
                              xs ≠ v → ys ≠ v → zs ≠ v →
                              xs ≠ ys → xs ≠ zs → ys ≠ zs →
                              E.adj v xs = true →
                              E.adj xs ys = false → E.adj xs zs = false →
                              P.rank (uAt v) (uAt xs) < P.rank (uAt v) (uAt ys) →
                              P.rank (uAt v) (uAt xs) < P.rank (uAt v) (uAt zs) →
                              False := by
                            intro xs ys zs hcov_s hxv hyv hzv hxy hxz hyz hEvx hExy hExz hr_xy hr_xz
                            apply hno
                            let ux := uAt xs; let uy := uAt ys; let uz := uAt zs; let uv := uAt v
                            have huv_ne : uv ≠ ux := fun h => hxv (huAt_inj _ _ h).symm
                            have huyz_ne : uy ≠ uz := fun h => hyz (huAt_inj _ _ h)
                            have hu_vy : uv ≠ uy := fun h => hyv (huAt_inj _ _ h).symm
                            have hu_vz : uv ≠ uz := fun h => hzv (huAt_inj _ _ h).symm
                            have hu_xy : ux ≠ uy := fun h => hxy (huAt_inj _ _ h)
                            have hu_xz : ux ≠ uz := fun h => hxz (huAt_inj _ _ h)
                            have hvU : uv ∈ D.U := List.getElem_mem v.isLt
                            have hxU : ux ∈ D.U := List.getElem_mem xs.isLt
                            have hyU : uy ∈ D.U := List.getElem_mem ys.isLt
                            have hzU : uz ∈ D.U := List.getElem_mem zs.isLt
                            have hK : ∀ w : Fin (2 * m), w ∉ D.U →
                                pairPartner D.pairs w ≠ w ∧
                                P.rank w (pairPartner D.pairs w) ≤ m - 1 ∧
                                pairPartner D.pairs w ∉ D.U := by
                              intro w hw
                              have hwV : w ∈ pairsVerts D.pairs := by
                                cases D.cover_all w with
                                | inl h => exact absurd h hw
                                | inr h => exact h
                              have hadj : ∀ p ∈ D.pairs, (completeBoolGraph (2 * m)).adj p.1 p.2 = true := fun p hp => by
                                simp [completeBoolGraph, (D.pairs_H p hp).1]
                              have hspec := pairPartner_mem_spec (completeBoolGraph (2 * m)) D.pairs D.verts_nodup hadj w hwV
                              have hp_mem : pairPartner D.pairs w ∈ pairsVerts D.pairs := by
                                apply Classical.byContradiction
                                intro hnot
                                have h3 := pairPartner_not_mem D.pairs (pairPartner D.pairs w) hnot
                                exact hspec.2.1 (hspec.1.symm.trans h3).symm
                              exact ⟨hspec.2.1, hpm.1 w hspec.2.1, fun hm' => D.disjoint_UV _ hm' hp_mem⟩
                            let M : Matching (2 * m) := {
                              partner := fun w =>
                                if w = uv then ux
                                else if w = ux then uv
                                else if w = uy then uz
                                else if w = uz then uy
                                else pairPartner D.pairs w
                              involution := fun w => by
                                dsimp only
                                by_cases hw1 : w = uv
                                · subst hw1; simp only [huv_ne.symm, ite_true, ite_false]
                                · by_cases hw2 : w = ux
                                  · subst hw2; simp only [huv_ne.symm, ite_true, ite_false]
                                  · by_cases hw3 : w = uy
                                    · subst hw3
                                      simp only [hu_vy.symm, hu_xy.symm, hu_vz.symm, hu_xz.symm,
                                        huyz_ne.symm, ite_true, ite_false]
                                    · by_cases hw4 : w = uz
                                      · subst hw4
                                        simp only [hu_vz.symm, hu_xz.symm, huyz_ne.symm,
                                          hu_vy.symm, hu_xy.symm, ite_true, ite_false]
                                      · simp only [hw1, hw2, hw3, hw4, ite_false]
                                        have hw_nU : w ∉ D.U := by
                                          intro hwU
                                          let iw : Fin n := ⟨findPos D.U w hwU, findPos_lt D.U w hwU⟩
                                          have hiw : uAt iw = w := getElem_findPos D.U w hwU
                                          have hwmem := hcov_s iw
                                          simp only [List.mem_cons] at hwmem
                                          rcases hwmem with h | h | h | h | h
                                          · exact hw1 (by rw [← hiw]; exact congrArg uAt h)
                                          · exact hw2 (by rw [← hiw]; exact congrArg uAt h)
                                          · exact hw3 (by rw [← hiw]; exact congrArg uAt h)
                                          · exact hw4 (by rw [← hiw]; exact congrArg uAt h)
                                          · cases h
                                        obtain ⟨_, _, hpnU⟩ := hK w hw_nU
                                        have hp1 : pairPartner D.pairs w ≠ uv := fun h => hpnU (h ▸ hvU)
                                        have hp2 : pairPartner D.pairs w ≠ ux := fun h => hpnU (h ▸ hxU)
                                        have hp3 : pairPartner D.pairs w ≠ uy := fun h => hpnU (h ▸ hyU)
                                        have hp4 : pairPartner D.pairs w ≠ uz := fun h => hpnU (h ▸ hzU)
                                        simp only [hp1, hp2, hp3, hp4, ite_false]
                                        exact (pairsMatching D).involution w
                            }
                            refine ⟨M, fun i j ⟨hij, hMij, h1, h2⟩ => ?_⟩
                            have hi_U4 : i = uv ∨ i = ux ∨ i = uy ∨ i = uz := by
                              apply Classical.byContradiction
                              intro hnot
                              simp only [not_or] at hnot
                              have hi_nU : i ∉ D.U := by
                                intro hiU
                                let ii : Fin n := ⟨findPos D.U i hiU, findPos_lt D.U i hiU⟩
                                have hii : uAt ii = i := getElem_findPos D.U i hiU
                                have himem := hcov_s ii
                                simp only [List.mem_cons] at himem
                                rcases himem with h | h | h | h | h
                                · exact hnot.1 (by rw [← hii]; exact congrArg uAt h)
                                · exact hnot.2.1 (by rw [← hii]; exact congrArg uAt h)
                                · exact hnot.2.2.1 (by rw [← hii]; exact congrArg uAt h)
                                · exact hnot.2.2.2 (by rw [← hii]; exact congrArg uAt h)
                                · cases h
                              have hMi : M.partner i = pairPartner D.pairs i := by
                                simp [M, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]
                              rw [hMi] at h1
                              have hpk := (hK i hi_nU).2.1
                              have hpos := (P.valid.2.1 i j hij.symm).1
                              omega
                            have hj_U4 : j = uv ∨ j = ux ∨ j = uy ∨ j = uz := by
                              apply Classical.byContradiction
                              intro hnot
                              simp only [not_or] at hnot
                              have hj_nU : j ∉ D.U := by
                                intro hjU
                                let ij : Fin n := ⟨findPos D.U j hjU, findPos_lt D.U j hjU⟩
                                have hij' : uAt ij = j := getElem_findPos D.U j hjU
                                have hjmem := hcov_s ij
                                simp only [List.mem_cons] at hjmem
                                rcases hjmem with h | h | h | h | h
                                · exact hnot.1 (by rw [← hij']; exact congrArg uAt h)
                                · exact hnot.2.1 (by rw [← hij']; exact congrArg uAt h)
                                · exact hnot.2.2.1 (by rw [← hij']; exact congrArg uAt h)
                                · exact hnot.2.2.2 (by rw [← hij']; exact congrArg uAt h)
                                · cases h
                              have hMj : M.partner j = pairPartner D.pairs j := by
                                simp [M, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]
                              rw [hMj] at h2
                              have hpk := (hK j hj_nU).2.1
                              have hpos := (P.valid.2.1 j i hij).1
                              omega
                            simp only [E, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq] at hEvx
                            have hMv : M.partner uv = ux := by simp [M]
                            have hMx : M.partner ux = uv := by simp [M, huv_ne.symm]
                            have hMy : M.partner uy = uz := by simp [M, hu_vy.symm, hu_xy.symm]
                            have hMz : M.partner uz = uy := by simp [M, hu_vz.symm, hu_xz.symm, huyz_ne.symm]
                            have hrank_x_v : P.rank ux uv ≤ 2 * m - 2 := hEvx.2
                            have hrank_y_z : P.rank uy uz ≤ 2 * m - 1 := (P.valid.2.1 uy uz huyz_ne.symm).2
                            have hrank_z_y : P.rank uz uy ≤ 2 * m - 1 := (P.valid.2.1 uz uy huyz_ne).2
                            have hxy_d := hE_false_enemy xs ys hxy hExy
                            have hxz_d := hE_false_enemy xs zs hxz hExz
                            rcases hi_U4 with rfl | rfl | rfl | rfl <;> rcases hj_U4 with rfl | rfl | rfl | rfl
                            · exact hij rfl
                            · exact hMij hMv
                            · rw [hMv] at h1; dsimp only [uv, ux, uy, uz] at h1 hr_xy; omega
                            · rw [hMv] at h1; dsimp only [uv, ux, uy, uz] at h1 hr_xz; omega
                            · exact hMij hMx
                            · exact hij rfl
                            · rw [hMx] at h1; rw [hMy] at h2
                              dsimp only [uv, ux, uy, uz] at h1 h2 hrank_x_v hrank_y_z
                              rcases hxy_d with hr | hr <;> omega
                            · rw [hMx] at h1; rw [hMz] at h2
                              dsimp only [uv, ux, uy, uz] at h1 h2 hrank_x_v hrank_z_y
                              rcases hxz_d with hr | hr <;> omega
                            · rw [hMy] at h1; rw [hMv] at h2
                              dsimp only [uv, ux, uy, uz] at h2 hr_xy; omega
                            · rw [hMy] at h1; rw [hMx] at h2
                              dsimp only [uv, ux, uy, uz] at h1 h2 hrank_x_v hrank_y_z
                              rcases hxy_d with hr | hr <;> omega
                            · exact hij rfl
                            · exact hMij hMy
                            · rw [hMz] at h1; rw [hMv] at h2
                              dsimp only [uv, ux, uy, uz] at h2 hr_xz; omega
                            · rw [hMz] at h1; rw [hMx] at h2
                              dsimp only [uv, ux, uy, uz] at h1 h2 hrank_x_v hrank_z_y
                              rcases hxz_d with hr | hr <;> omega
                            · exact hMij hMz
                            · exact hij rfl
                          -- Pick minimum of {a, b, c} under P.rank (uAt v)
                          have hr_ab_ne : P.rank (uAt v) (uAt a) ≠ P.rank (uAt v) (uAt b) := fun h =>
                            hab (huAt_inj _ _ (P.valid.2.2 _ _ _ h))
                          have hr_ac_ne : P.rank (uAt v) (uAt a) ≠ P.rank (uAt v) (uAt c) := fun h =>
                            hac (huAt_inj _ _ (P.valid.2.2 _ _ _ h))
                          have hr_bc_ne : P.rank (uAt v) (uAt b) ≠ P.rank (uAt v) (uAt c) := fun h =>
                            hbc (huAt_inj _ _ (P.valid.2.2 _ _ _ h))
                          by_cases h1 : P.rank (uAt v) (uAt a) ≤ P.rank (uAt v) (uAt b) ∧
                              P.rank (uAt v) (uAt a) ≤ P.rank (uAt v) (uAt c)
                          · exact caseII_kill a b c hcov4 hva.symm hvb.symm hvc.symm hab hac hbc
                              hEva hEab hEac (by omega) (by omega)
                          · by_cases h2 : P.rank (uAt v) (uAt b) ≤ P.rank (uAt v) (uAt a) ∧
                                P.rank (uAt v) (uAt b) ≤ P.rank (uAt v) (uAt c)
                            · exact caseII_kill b a c (fun w => by
                                have hw := hcov4 w
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
                                rcases hw with h | h | h | h <;> simp [h])
                                hvb.symm hva.symm hvc.symm hab.symm hbc hac
                                hEvb (by rw [E.symm]; exact hEab) hEbc (by omega) (by omega)
                            · exact caseII_kill c a b (fun w => by
                                have hw := hcov4 w
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
                                rcases hw with h | h | h | h <;> simp [h])
                                hvc.symm hva.symm hvb.symm hac.symm hbc.symm hab
                                hEvc (by rw [E.symm]; exact hEac) (by rw [E.symm]; exact hEbc)
                                (by omega) (by omega)
                        · refine ⟨hU_ge4, caseI_of_isolated c fun u huc => ?_⟩
                          have hu := hcov4 u
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                          rcases hu with heq | heq | heq | heq
                          · rw [heq, E.symm]; exact Bool.eq_false_iff.mpr hEvc
                          · rw [heq, E.symm]; exact hEac
                          · rw [heq, E.symm]; exact hEbc
                          · exact absurd heq huc
                      · refine ⟨hU_ge4, caseI_of_isolated b fun u hub => ?_⟩
                        have hu := hcov4 u
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                        rcases hu with heq | heq | heq | heq
                        · rw [heq, E.symm]; exact Bool.eq_false_iff.mpr hEvb
                        · rw [heq, E.symm]; exact hEab
                        · exact absurd heq hub
                        · rw [heq]; exact hEbc
                    · refine ⟨hU_ge4, caseI_of_isolated a fun u hua => ?_⟩
                      have hu := hcov4 u
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                      rcases hu with heq | heq | heq | heq
                      · rw [heq, E.symm]; exact Bool.eq_false_iff.mpr hEva
                      · exact absurd heq hua
                      · rw [heq]; exact hEab
                      · rw [heq]; exact hEac

/-- **Even-N Enemy-Avoidance Dichotomy & Case-II Kill**:
    For `N = 2 * m ≥ 4` and `k = m - 1`, if `P` admits NO `(m - 1)`-stable matching,
    then there exists a maximal `H_{m-1}`-matching decomposition `D` with `D.U.length ≥ 4`
    and an agent `z ∈ D.U` that is **isolated in `E_{≤ 2m-2}[D.U]`** (Case I). -/
theorem even_enemy_avoidance_dichotomy {m : Nat} (hm : 2 ≤ m) (P : PrefProfile (2 * m))
    (hno : ¬ admitsKStable P (m - 1)) :
    ∃ D : MaxHDecomp P, 4 ≤ D.U.length ∧
      ∃ z ∈ D.U, ∀ u ∈ D.U, u ≠ z →
        P.rank u z = 2 * m - 1 ∨ P.rank z u = 2 * m - 1 := by
  obtain ⟨D, _⟩ := minUMaxHDecomp_exists P
  have hres := even_enemy_avoidance_dichotomy_of_decomp hm P hno D
  exact ⟨D, hres.1, hres.2⟩

/-! ### 7. Exact 1-to-1 SAT Symmetry-Breaking Normal Form -/

private def insBy {α : Type} (key : α → Nat) (a : α) : List α → List α
  | [] => [a]
  | x :: xs => if key a ≤ key x then a :: x :: xs else x :: insBy key a xs

private def sortBy {α : Type} (key : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insBy key x (sortBy key xs)

private theorem mem_insBy {α : Type} (key : α → Nat) (a : α) :
    ∀ (l : List α) (y : α), y ∈ insBy key a l ↔ y = a ∨ y ∈ l
  | [], y => by simp [insBy]
  | x :: xs, y => by
    dsimp only [insBy]
    by_cases h : key a ≤ key x
    · simp [h, List.mem_cons]
    · simp only [h, ite_false, List.mem_cons, mem_insBy key a xs y]
      constructor
      · rintro (rfl | rfl | hy)
        · right; left; rfl
        · left; rfl
        · right; right; exact hy
      · rintro (rfl | rfl | hy)
        · right; left; rfl
        · left; rfl
        · right; right; exact hy

private theorem mem_sortBy {α : Type} (key : α → Nat) :
    ∀ (l : List α) (y : α), y ∈ sortBy key l ↔ y ∈ l
  | [], y => by simp [sortBy]
  | x :: xs, y => by
    simp only [sortBy, mem_insBy, List.mem_cons, mem_sortBy key xs y]

private theorem length_insBy {α : Type} (key : α → Nat) (a : α) :
    ∀ l : List α, (insBy key a l).length = l.length + 1
  | [] => rfl
  | x :: xs => by
    dsimp only [insBy]
    by_cases h : key a ≤ key x
    · simp [h]
    · simp [h, length_insBy key a xs]

private theorem length_sortBy {α : Type} (key : α → Nat) :
    ∀ l : List α, (sortBy key l).length = l.length
  | [] => rfl
  | x :: xs => by simp [sortBy, length_insBy, length_sortBy key xs]

private theorem nodup_insBy {α : Type} (key : α → Nat) (a : α) :
    ∀ {l : List α}, a ∉ l → l.Nodup → (insBy key a l).Nodup
  | [], _, _ => by simp [insBy]
  | x :: xs, ha, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.mem_cons, not_or] at ha
    dsimp only [insBy]
    by_cases h : key a ≤ key x
    · simp only [h, ite_true, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨ha.1, ha.2⟩, hnd'.1, hnd'.2⟩
    · simp only [h, ite_false, List.nodup_cons, mem_insBy]
      refine ⟨?_, nodup_insBy key a ha.2 hnd'.2⟩
      rintro (rfl | hx)
      · exact ha.1 rfl
      · exact hnd'.1 hx

private theorem nodup_sortBy {α : Type} (key : α → Nat) :
    ∀ {l : List α}, l.Nodup → (sortBy key l).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    apply nodup_insBy key x
    · rw [mem_sortBy]; exact hnd'.1
    · exact nodup_sortBy key hnd'.2

private theorem sorted_insBy {α : Type} (key : α → Nat) (a : α) :
    ∀ {l : List α},
      (∀ i j : Nat, (hi : i < l.length) → (hj : j < l.length) → i ≤ j → key l[i] ≤ key l[j]) →
      ∀ i j : Nat, (hi : i < (insBy key a l).length) → (hj : j < (insBy key a l).length) →
        i ≤ j → key (insBy key a l)[i] ≤ key (insBy key a l)[j]
  | [], _, i, j, hi, hj, hij => by
    simp only [insBy, List.length_singleton] at hi hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0
    subst hj0
    exact Nat.le_refl _
  | x :: xs, hsort, i, j, hi, hj, hij => by
    dsimp only [insBy] at hi hj ⊢
    by_cases hax : key a ≤ key x
    · simp only [hax, ite_true] at hi hj ⊢
      cases i with
      | zero =>
        cases j with
        | zero => exact Nat.le_refl _
        | succ j' =>
          cases j' with
          | zero => exact hax
          | succ j'' =>
            have h0j : key x ≤ key (xs[j'']'(by simp only [List.length_cons] at hj; omega)) := by
              have h := hsort 0 (j'' + 1) (by simp) (by simp only [List.length_cons] at hj ⊢; omega) (by omega)
              simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using h
            exact Nat.le_trans hax h0j
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact hsort i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)
    · simp only [hax, ite_false] at hi hj ⊢
      have hxs_sort : ∀ p q : Nat, (hp : p < xs.length) → (hq : q < xs.length) →
          p ≤ q → key xs[p] ≤ key xs[q] := fun p q hp hq hpq =>
        hsort (p + 1) (q + 1) (by simp; exact hp) (by simp; exact hq) (by omega)
      have ih := sorted_insBy key a hxs_sort
      cases i with
      | zero =>
        cases j with
        | zero => exact Nat.le_refl _
        | succ j' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have hmem : (insBy key a xs)[j']'(by simp at hj; omega) ∈ insBy key a xs :=
            List.getElem_mem _
          rcases (mem_insBy key a xs _).mp hmem with haeq | hxs_mem
          · rw [haeq]; omega
          · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxs_mem
            rw [← hkeq]
            have := hsort 0 (k + 1) (by simp) (by simp; exact hk) (by omega)
            simpa using this
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ih i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)

private theorem sorted_sortBy {α : Type} (key : α → Nat) :
    ∀ l : List α,
      ∀ i j : Nat, (hi : i < (sortBy key l).length) → (hj : j < (sortBy key l).length) →
        i ≤ j → key (sortBy key l)[i] ≤ key (sortBy key l)[j]
  | [], i, _, hi, _, _ => by simp [sortBy] at hi
  | x :: xs, i, j, hi, hj, hij => by
    simp only [sortBy] at hi hj ⊢
    exact sorted_insBy key x (sorted_sortBy key xs) i j hi hj hij

private theorem pairsVerts_map_swap_mem {n : Nat} (f : (Fin n × Fin n) → Fin n × Fin n)
    (hf : ∀ p : Fin n × Fin n, (f p).1 = p.1 ∧ (f p).2 = p.2 ∨ (f p).1 = p.2 ∧ (f p).2 = p.1) :
    ∀ (ps : List (Fin n × Fin n)) (x : Fin n),
      x ∈ pairsVerts (ps.map f) ↔ x ∈ pairsVerts ps
  | [], _ => by simp [pairsVerts]
  | p :: rest, x => by
    simp only [List.map_cons, pairsVerts, List.mem_cons, pairsVerts_map_swap_mem f hf rest x]
    rcases hf p with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]
      constructor
      · rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)

private theorem pairsVerts_map_swap_nodup {n : Nat} (f : (Fin n × Fin n) → Fin n × Fin n)
    (hf : ∀ p : Fin n × Fin n, (f p).1 = p.1 ∧ (f p).2 = p.2 ∨ (f p).1 = p.2 ∧ (f p).2 = p.1) :
    ∀ (ps : List (Fin n × Fin n)),
      (pairsVerts ps).Nodup → (pairsVerts (ps.map f)).Nodup
  | [], _ => List.nodup_nil
  | p :: rest, hnd => by
    simp only [pairsVerts, List.nodup_cons, List.mem_cons] at hnd
    have hp_ne : p.1 ≠ p.2 := fun h => hnd.1 (Or.inl h)
    have hp1_rest : p.1 ∉ pairsVerts rest := fun h => hnd.1 (Or.inr h)
    have hp2_rest : p.2 ∉ pairsVerts rest := hnd.2.1
    have ih := pairsVerts_map_swap_nodup f hf rest hnd.2.2
    simp only [List.map_cons, pairsVerts, List.nodup_cons, List.mem_cons,
      pairsVerts_map_swap_mem f hf rest]
    rcases hf p with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      refine ⟨fun hm => ?_, hp2_rest, ih⟩
      rcases hm with heq | hm
      · exact hp_ne heq
      · exact hp1_rest hm
    · rw [h1, h2]
      refine ⟨fun hm => ?_, hp1_rest, ih⟩
      rcases hm with heq | hm
      · exact hp_ne heq.symm
      · exact hp2_rest hm

/-- **1-to-1 SAT Symmetry-Breaking Normal Form (`even_case1_normal_form`)**:
    For `N = 2 * m ≥ 4`, if `P` admits NO `(m - 1)`-stable matching, then there exist `t ≤ m - 2`
    and a vertex relabeling `e : FinEquiv (2 * m)` (`P' := P.reindex e`) such that:
    1. `M₁ = {(0,1), ..., (2t-2, 2t-1)} ⊆ H_{m-1}(P')`;
    2. `H_{m-1}(P')[U] = ∅` for `U = {2t, ..., 2m - 1}`;
    3. `z = 2m - 1` is isolated in `E_{≤ 2m-2}[U]`: `P'.rank u z = 2m - 1 ∨ P'.rank z u = 2m - 1`;
    4. Exact stabilizer tie-breakers using injectivity of `P'.rank z`:
       - Within pairs: `P'.rank z (2i) < P'.rank z (2i + 1)` for `i < t`;
       - Across pairs: `P'.rank z (2i) < P'.rank z (2i + 2)` for `i + 1 < t`;
       - On `U \ {z}`: `P'.rank z u < P'.rank z (u + 1)` for `2t ≤ u < 2m - 2`. -/
theorem even_case1_normal_form_of_decomp {m : Nat} (hm : 2 ≤ m) (P : PrefProfile (2 * m))
    (D : MaxHDecomp P) (hU_ge4 : 4 ≤ D.U.length)
    (ht_le : D.pairs.length ≤ m - 2)
    (z0 : Fin (2 * m)) (hz0_U : z0 ∈ D.U)
    (hz0_iso : ∀ u ∈ D.U, u ≠ z0 → P.rank u z0 = 2 * m - 1 ∨ P.rank z0 u = 2 * m - 1) :
    ∃ (e : FinEquiv (2 * m)),
      let t := D.pairs.length
      let P' := P.reindex e
      let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
      (∀ i : Nat, (hi : i < t) →
        P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
        P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1) ∧
      (∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
        ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1)) ∧
      (∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
        P'.rank u z = 2 * m - 1 ∨ P'.rank z u = 2 * m - 1) ∧
      (∀ i : Nat, (hi : i < t) →
        P'.rank z ⟨2 * i, by omega⟩ < P'.rank z ⟨2 * i + 1, by omega⟩) ∧
      (∀ i : Nat, (hi : i + 1 < t) →
        P'.rank z ⟨2 * i, by omega⟩ < P'.rank z ⟨2 * i + 2, by omega⟩) ∧
      (∀ u : Nat, 2 * t ≤ u → (hu : u + 1 < 2 * m - 1) →
        P'.rank z ⟨u, by omega⟩ < P'.rank z ⟨u + 1, by omega⟩) := by
  have hcnt := maxHDecomp_counts D
  let t := D.pairs.length
  let orientPair (p : Fin (2 * m) × Fin (2 * m)) : Fin (2 * m) × Fin (2 * m) :=
    if P.rank z0 p.1 ≤ P.rank z0 p.2 then p else (p.2, p.1)
  have horient_swap : ∀ p : Fin (2 * m) × Fin (2 * m),
      (orientPair p).1 = p.1 ∧ (orientPair p).2 = p.2 ∨
      (orientPair p).1 = p.2 ∧ (orientPair p).2 = p.1 := fun p => by
    dsimp only [orientPair]
    split
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  let oriented := D.pairs.map orientPair
  let sortedPairs := sortBy (fun p => P.rank z0 p.1) oriented
  let flatPairs := pairsVerts sortedPairs
  let uRest := sortBy (fun u => P.rank z0 u) (D.U.erase z0)
  let order := flatPairs ++ (uRest ++ [z0])
  have h_orient_nd : (pairsVerts oriented).Nodup :=
    pairsVerts_map_swap_nodup orientPair horient_swap D.pairs D.verts_nodup
  have h_orient_mem : ∀ x : Fin (2 * m), x ∈ pairsVerts oriented ↔ x ∈ pairsVerts D.pairs :=
    pairsVerts_map_swap_mem orientPair horient_swap D.pairs
  have h_orient_spec : ∀ p ∈ oriented, p.1 ≠ p.2 ∧ P.rank p.1 p.2 ≤ m - 1 ∧
      P.rank p.2 p.1 ≤ m - 1 ∧ P.rank z0 p.1 < P.rank z0 p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hqH := D.pairs_H q hq
    dsimp only [orientPair]
    by_cases h : P.rank z0 q.1 ≤ P.rank z0 q.2
    · simp only [h, ite_true]
      have hne_r : P.rank z0 q.1 ≠ P.rank z0 q.2 := fun heq =>
        hqH.1 (P.valid.2.2 z0 q.1 q.2 heq)
      exact ⟨hqH.1, hqH.2.1, hqH.2.2, by omega⟩
    · simp only [h, ite_false]
      exact ⟨hqH.1.symm, hqH.2.2, hqH.2.1, by omega⟩
  have h_pv_mem_ins : ∀ (key : (Fin (2 * m) × Fin (2 * m)) → Nat) (a : Fin (2 * m) × Fin (2 * m))
      (l : List (Fin (2 * m) × Fin (2 * m))) (x : Fin (2 * m)),
      x ∈ pairsVerts (insBy key a l) ↔ x = a.1 ∨ x = a.2 ∨ x ∈ pairsVerts l := by
    intro key a l x
    induction l with
    | nil => simp [insBy, pairsVerts, List.mem_cons]
    | cons p rest ih =>
      dsimp only [insBy]
      by_cases h : key a ≤ key p
      · simp [h, pairsVerts, List.mem_cons]
      · simp only [h, ite_false, pairsVerts, List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | rfl | rfl | hr)
          · right; right; left; rfl
          · right; right; right; left; rfl
          · left; rfl
          · right; left; rfl
          · right; right; right; right; exact hr
        · rintro (rfl | rfl | rfl | rfl | hr)
          · right; right; left; rfl
          · right; right; right; left; rfl
          · left; rfl
          · right; left; rfl
          · right; right; right; right; exact hr
  have h_pv_nd_ins : ∀ (key : (Fin (2 * m) × Fin (2 * m)) → Nat) (a : Fin (2 * m) × Fin (2 * m))
      (l : List (Fin (2 * m) × Fin (2 * m))),
      a.1 ≠ a.2 → a.1 ∉ pairsVerts l → a.2 ∉ pairsVerts l → (pairsVerts l).Nodup →
      (pairsVerts (insBy key a l)).Nodup := by
    intro key a l ha h1 h2 hnd
    induction l with
    | nil =>
      simp [insBy, pairsVerts, ha]
    | cons p rest ih =>
      simp only [pairsVerts, List.nodup_cons, List.mem_cons] at hnd h1 h2
      have h1a : a.1 ≠ p.1 := fun heq => h1 (Or.inl heq)
      have h1b : a.1 ≠ p.2 := fun heq => h1 (Or.inr (Or.inl heq))
      have h1r : a.1 ∉ pairsVerts rest := fun hm => h1 (Or.inr (Or.inr hm))
      have h2a : a.2 ≠ p.1 := fun heq => h2 (Or.inl heq)
      have h2b : a.2 ≠ p.2 := fun heq => h2 (Or.inr (Or.inl heq))
      have h2r : a.2 ∉ pairsVerts rest := fun hm => h2 (Or.inr (Or.inr hm))
      have hp_ne : p.1 ≠ p.2 := fun heq => hnd.1 (Or.inl heq)
      have hp1_r : p.1 ∉ pairsVerts rest := fun hm => hnd.1 (Or.inr hm)
      have hp2_r : p.2 ∉ pairsVerts rest := hnd.2.1
      dsimp only [insBy]
      by_cases h : key a ≤ key p
      · simp only [h, ite_true, pairsVerts, List.nodup_cons, List.mem_cons]
        refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, hp2_r, hnd.2.2⟩
        · rcases hm with heq | heq | heq | hm
          · exact ha heq
          · exact h1a heq
          · exact h1b heq
          · exact h1r hm
        · rcases hm with heq | heq | hm
          · exact h2a heq
          · exact h2b heq
          · exact h2r hm
        · rcases hm with heq | hm
          · exact hp_ne heq
          · exact hp1_r hm
      · simp only [h, ite_false, pairsVerts, List.nodup_cons, List.mem_cons, h_pv_mem_ins]
        refine ⟨fun hm => ?_, fun hm => ?_, ih h1r h2r hnd.2.2⟩
        · rcases hm with heq | hm
          · exact hp_ne heq
          · rcases hm with heq | heq | hm
            · exact h1a heq.symm
            · exact h2a heq.symm
            · exact hp1_r hm
        · rcases hm with heq | heq | hm
          · exact h1b heq.symm
          · exact h2b heq.symm
          · exact hp2_r hm
  have h_pv_mem_sort : ∀ (key : (Fin (2 * m) × Fin (2 * m)) → Nat)
      (l : List (Fin (2 * m) × Fin (2 * m))) (x : Fin (2 * m)),
      x ∈ pairsVerts (sortBy key l) ↔ x ∈ pairsVerts l := by
    intro key l x
    induction l with
    | nil => simp [sortBy, pairsVerts]
    | cons p rest ih =>
      simp only [sortBy, h_pv_mem_ins, pairsVerts, List.mem_cons, ih]
  have h_pv_nd_sort : ∀ (key : (Fin (2 * m) × Fin (2 * m)) → Nat)
      (l : List (Fin (2 * m) × Fin (2 * m))),
      (pairsVerts l).Nodup → (pairsVerts (sortBy key l)).Nodup := by
    intro key l hnd
    induction l with
    | nil => exact List.nodup_nil
    | cons p rest ih =>
      simp only [pairsVerts, List.nodup_cons, List.mem_cons] at hnd
      have hp_ne : p.1 ≠ p.2 := fun h => hnd.1 (Or.inl h)
      have hp1_rest : p.1 ∉ pairsVerts rest := fun h => hnd.1 (Or.inr h)
      have hp2_rest : p.2 ∉ pairsVerts rest := hnd.2.1
      apply h_pv_nd_ins key p (sortBy key rest)
      · exact hp_ne
      · rw [h_pv_mem_sort]; exact hp1_rest
      · rw [h_pv_mem_sort]; exact hp2_rest
      · exact ih hnd.2.2
  have h_flat_nd : flatPairs.Nodup := h_pv_nd_sort _ _ h_orient_nd
  have h_flat_mem : ∀ x, x ∈ flatPairs ↔ x ∈ pairsVerts D.pairs := fun x => by
    dsimp only [flatPairs]
    rw [h_pv_mem_sort, h_orient_mem]
  have h_uRest_nd : uRest.Nodup := nodup_sortBy _ (D.U_nodup.erase z0)
  have h_uRest_mem : ∀ x, x ∈ uRest ↔ x ∈ D.U ∧ x ≠ z0 := fun x => by
    dsimp only [uRest]
    rw [mem_sortBy, List.Nodup.mem_erase_iff D.U_nodup]
    exact and_comm
  have h_order_nd : order.Nodup := by
    dsimp only [order]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨h_flat_nd, ⟨h_uRest_nd, by simp, fun a ha b hb hab => by
      rw [hab] at ha
      simp only [List.mem_singleton] at hb
      rw [hb] at ha
      exact ((h_uRest_mem z0).mp ha).2 rfl⟩, fun a ha b hb hab => ?_⟩
    rw [hab] at ha
    rw [h_flat_mem] at ha
    rw [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | hbz
    · exact D.disjoint_UV b ((h_uRest_mem b).mp hb).1 ha
    · rw [hbz] at ha
      exact D.disjoint_UV z0 hz0_U ha
  have h_order_cov : ∀ x : Fin (2 * m), x ∈ order := by
    intro x
    dsimp only [order]
    rw [List.mem_append, List.mem_append, List.mem_singleton, h_flat_mem, h_uRest_mem]
    cases D.cover_all x with
    | inl hxU =>
      by_cases hxz : x = z0
      · right; right; exact hxz
      · right; left; exact ⟨hxU, hxz⟩
    | inr hxV => left; exact hxV
  have h_sortedPairs_len : sortedPairs.length = t := by
    dsimp only [sortedPairs, oriented, t]
    rw [length_sortBy, List.length_map]
  have h_flat_len : flatPairs.length = 2 * t := by
    dsimp only [flatPairs]
    rw [pairsVerts_length, h_sortedPairs_len]
  have h_uRest_len : uRest.length = D.U.length - 1 := by
    dsimp only [uRest]
    rw [length_sortBy, List.length_erase_of_mem hz0_U]
  have h_order_len : order.length = 2 * m := by
    dsimp only [order]
    simp only [List.length_append, List.length_singleton, h_flat_len, h_uRest_len]
    omega
  let e : FinEquiv (2 * m) := {
    toFun := fun i => order[i.val]'(by rw [h_order_len]; exact i.isLt)
    invFun := fun x => ⟨findPos order x (h_order_cov x), by
      have hlt := findPos_lt order x (h_order_cov x)
      omega⟩
    left_inv := fun i => Fin.ext (findPos_getElem order h_order_nd i.val (by rw [h_order_len]; exact i.isLt) _)
    right_inv := fun x => getElem_findPos order x (h_order_cov x)
  }
  have h_pv_get : ∀ (ps : List (Fin (2 * m) × Fin (2 * m))) (i : Nat) (hi : i < ps.length),
      (pairsVerts ps)[2 * i]'(by rw [pairsVerts_length]; omega) = ps[i].1 ∧
      (pairsVerts ps)[2 * i + 1]'(by rw [pairsVerts_length]; omega) = ps[i].2 := by
    intro ps
    induction ps with
    | nil => intro i hi; simp at hi
    | cons p rest ih =>
      intro i hi
      cases i with
      | zero => simp [pairsVerts]
      | succ i' =>
        have hi' : i' < rest.length := by simp at hi; omega
        have hrec := ih i' hi'
        simp only [pairsVerts, show 2 * (i' + 1) = (2 * i') + 2 by omega,
          show 2 * (i' + 1) + 1 = (2 * i' + 1) + 2 by omega, List.getElem_cons_succ]
        exact hrec
  have h_e_z : e.toFun ⟨2 * m - 1, by omega⟩ = z0 := by
    dsimp only [e, order]
    rw [List.getElem_append_right (by rw [h_flat_len]; omega)]
    rw [List.getElem_append_right (by rw [h_flat_len, h_uRest_len]; omega)]
    have hidx : 2 * m - 1 - flatPairs.length - uRest.length = 0 := by
      rw [h_flat_len, h_uRest_len]; omega
    simp [hidx]
  have h_e_pair : ∀ (i : Nat) (hi : i < t),
      e.toFun ⟨2 * i, by omega⟩ = (sortedPairs[i]'(by rw [h_sortedPairs_len]; exact hi)).1 ∧
      e.toFun ⟨2 * i + 1, by omega⟩ = (sortedPairs[i]'(by rw [h_sortedPairs_len]; exact hi)).2 := by
    intro i hi
    dsimp only [e, order]
    have h1 : 2 * i < flatPairs.length := by rw [h_flat_len]; omega
    have h2 : 2 * i + 1 < flatPairs.length := by rw [h_flat_len]; omega
    rw [List.getElem_append_left h1, List.getElem_append_left h2]
    exact h_pv_get sortedPairs i (by rw [h_sortedPairs_len]; exact hi)
  have h_e_U : ∀ (u : Fin (2 * m)), 2 * t ≤ u.val → e.toFun u ∈ D.U := by
    intro u hu
    dsimp only [e, order]
    rw [List.getElem_append_right (by rw [h_flat_len]; exact hu)]
    by_cases hlast : u.val - flatPairs.length < uRest.length
    · rw [List.getElem_append_left hlast]
      exact ((h_uRest_mem _).mp (List.getElem_mem hlast)).1
    · rw [List.getElem_append_right (by omega)]
      have hidx : u.val - flatPairs.length - uRest.length = 0 := by
        rw [h_flat_len, h_uRest_len] at hlast ⊢; omega
      simp [hidx, hz0_U]
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hep := h_e_pair i hi
    have hmem : sortedPairs[i]'(by rw [h_sortedPairs_len]; exact hi) ∈ sortedPairs := List.getElem_mem _
    have hmem_o : sortedPairs[i]'(by rw [h_sortedPairs_len]; exact hi) ∈ oriented :=
      (mem_sortBy _ _ _).mp hmem
    have hsp := h_orient_spec _ hmem_o
    dsimp only [PrefProfile.reindex]
    rw [hep.1, hep.2]
    exact ⟨hsp.2.1, hsp.2.2.1⟩
  · intro u v hu huv hH
    have huU := h_e_U u hu
    have hvU := h_e_U v (by omega)
    have hne : e.toFun u ≠ e.toFun v := fun h => by
      have := e.injective h
      omega
    exact D.U_H_empty (e.toFun u) huU (e.toFun v) hvU hne hH
  · intro u hu hult
    have huU := h_e_U u hu
    have hne : e.toFun u ≠ z0 := fun h => by
      rw [← h_e_z] at h
      have hval := congrArg Fin.val (e.injective h)
      simp only at hval
      omega
    dsimp only [PrefProfile.reindex]
    rw [h_e_z]
    exact hz0_iso (e.toFun u) huU hne
  · intro i hi
    have hep := h_e_pair i hi
    have hmem : sortedPairs[i]'(by rw [h_sortedPairs_len]; exact hi) ∈ sortedPairs := List.getElem_mem _
    have hmem_o : sortedPairs[i]'(by rw [h_sortedPairs_len]; exact hi) ∈ oriented :=
      (mem_sortBy _ _ _).mp hmem
    have hsp := h_orient_spec _ hmem_o
    dsimp only [PrefProfile.reindex]
    rw [h_e_z, hep.1, hep.2]
    exact hsp.2.2.2
  · intro i hi
    have hep1 := h_e_pair i (by omega)
    have hep2 := h_e_pair (i + 1) hi
    have hsort := sorted_sortBy (fun p => P.rank z0 p.1) oriented i (i + 1)
      (by rw [length_sortBy, List.length_map]; omega)
      (by rw [length_sortBy, List.length_map]; exact hi) (by omega)
    have hne : (sortedPairs[i]'(by rw [h_sortedPairs_len]; omega)).1 ≠
        (sortedPairs[i + 1]'(by rw [h_sortedPairs_len]; exact hi)).1 := by
      intro heq
      rw [← hep1.1, ← hep2.1] at heq
      have hval := congrArg Fin.val (e.injective heq)
      simp only at hval
      omega
    have hne_r : P.rank z0 (sortedPairs[i]'(by rw [h_sortedPairs_len]; omega)).1 ≠
        P.rank z0 (sortedPairs[i + 1]'(by rw [h_sortedPairs_len]; exact hi)).1 :=
      fun heq => hne (P.valid.2.2 z0 _ _ heq)
    have hfin : (⟨2 * i + 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (i + 1), by omega⟩ :=
      Fin.ext (by simp only; omega)
    dsimp only [PrefProfile.reindex]
    rw [h_e_z, hep1.1, hfin, hep2.1]
    dsimp only [sortedPairs] at hne_r
    exact Nat.lt_of_le_of_ne hsort hne_r
  · intro u hu hult
    have he1 : e.toFun ⟨u, by omega⟩ = uRest[u - 2 * t]'(by rw [h_uRest_len]; omega) := by
      dsimp only [e, order]
      rw [List.getElem_append_right (by rw [h_flat_len]; exact hu)]
      rw [List.getElem_append_left (by rw [h_flat_len, h_uRest_len]; omega)]
      simp [h_flat_len]
    have he2 : e.toFun ⟨u + 1, by omega⟩ = uRest[u + 1 - 2 * t]'(by rw [h_uRest_len]; omega) := by
      dsimp only [e, order]
      rw [List.getElem_append_right (by rw [h_flat_len]; omega)]
      rw [List.getElem_append_left (by rw [h_flat_len, h_uRest_len]; omega)]
      simp [h_flat_len]
    have hsort := sorted_sortBy (fun x => P.rank z0 x) (D.U.erase z0)
      (u - 2 * t) (u + 1 - 2 * t)
      (by rw [length_sortBy, List.length_erase_of_mem hz0_U]; omega)
      (by rw [length_sortBy, List.length_erase_of_mem hz0_U]; omega) (by omega)
    have hne : uRest[u - 2 * t]'(by rw [h_uRest_len]; omega) ≠
        uRest[u + 1 - 2 * t]'(by rw [h_uRest_len]; omega) := by
      intro heq
      rw [← he1, ← he2] at heq
      have hval := congrArg Fin.val (e.injective heq)
      simp only at hval
      omega
    have hne_r : P.rank z0 (uRest[u - 2 * t]'(by rw [h_uRest_len]; omega)) ≠
        P.rank z0 (uRest[u + 1 - 2 * t]'(by rw [h_uRest_len]; omega)) :=
      fun heq => hne (P.valid.2.2 z0 _ _ heq)
    dsimp only [PrefProfile.reindex]
    rw [h_e_z, he1, he2]
    exact Nat.lt_of_le_of_ne hsort hne_r

/-- **1-to-1 SAT Symmetry-Breaking Normal Form (`even_case1_normal_form`)**:
    For `N = 2 * m ≥ 4`, if `P` admits NO `(m - 1)`-stable matching, then there exist `t ≤ m - 2`
    and a vertex relabeling `e : FinEquiv (2 * m)` (`P' := P.reindex e`) satisfying all Case-I
    normal form conditions and exact stabilizer tie-breakers. -/
theorem even_case1_normal_form {m : Nat} (hm : 2 ≤ m) (P : PrefProfile (2 * m))
    (hno : ¬ admitsKStable P (m - 1)) :
    ∃ (t : Nat) (_ht : t ≤ m - 2) (e : FinEquiv (2 * m)),
      let P' := P.reindex e
      let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
      (∀ i : Nat, (hi : i < t) →
        P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
        P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1) ∧
      (∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
        ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1)) ∧
      (∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
        P'.rank u z = 2 * m - 1 ∨ P'.rank z u = 2 * m - 1) ∧
      (∀ i : Nat, (hi : i < t) →
        P'.rank z ⟨2 * i, by omega⟩ < P'.rank z ⟨2 * i + 1, by omega⟩) ∧
      (∀ i : Nat, (hi : i + 1 < t) →
        P'.rank z ⟨2 * i, by omega⟩ < P'.rank z ⟨2 * i + 2, by omega⟩) ∧
      (∀ u : Nat, 2 * t ≤ u → (hu : u + 1 < 2 * m - 1) →
        P'.rank z ⟨u, by omega⟩ < P'.rank z ⟨u + 1, by omega⟩) := by
  obtain ⟨D, hU_ge4, z0, hz0_U, hz0_iso⟩ := even_enemy_avoidance_dichotomy hm P hno
  have hcnt := maxHDecomp_counts D
  have ht_le : D.pairs.length ≤ m - 2 := by omega
  obtain ⟨e, hrest⟩ := even_case1_normal_form_of_decomp hm P D hU_ge4 ht_le z0 hz0_U hz0_iso
  exact ⟨D.pairs.length, ht_le, e, hrest⟩

end StableRoommates
