/-
  Problem2_Defs.lean
  Standalone Lean 4 definitions for the Fanelli-Moscardelli k-Stable Roommates
  Tight Threshold Conjecture (DeepMind formal-conjectures Issue #7848).
  Uses only Lean 4 core (`Init`), no external libraries required.
-/

module

@[expose] public section

namespace StableRoommates

/-- Predicate checking that `rank : Fin N → Fin N → Nat` is a valid complete strict
    preference profile (1-indexed):
    - `rank i i = N` (being single has worst rank `N`),
    - `1 ≤ rank i j ≤ N - 1` for `j ≠ i` (smaller = strictly preferred),
    - `rank i` is injective on `Fin N`. -/
def IsValidPref {N : Nat} (rank : Fin N → Fin N → Nat) : Prop :=
  (∀ i : Fin N, rank i i = N) ∧
  (∀ i j : Fin N, j ≠ i → 1 ≤ rank i j ∧ rank i j ≤ N - 1) ∧
  (∀ i j1 j2 : Fin N, rank i j1 = rank i j2 → j1 = j2)

/-- Executable boolean checker for `IsValidPref`. -/
def isValidPrefBool {N : Nat} (rank : Fin N → Fin N → Nat) : Bool :=
  (List.finRange N).all (fun i => rank i i == N) &&
  (List.finRange N).all (fun i =>
    (List.finRange N).all (fun j =>
      (j == i) || (decide (1 ≤ rank i j) && decide (rank i j ≤ N - 1)))) &&
  (List.finRange N).all (fun i =>
    (List.finRange N).all (fun j1 =>
      (List.finRange N).all (fun j2 =>
        !(rank i j1 == rank i j2) || (j1 == j2))))

theorem isValidPrefBool_eq_true_iff {N : Nat} (rank : Fin N → Fin N → Nat) :
    isValidPrefBool rank = true ↔ IsValidPref rank := by
  unfold isValidPrefBool IsValidPref
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq]
  constructor
  · intro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · intro i j hne
      cases h2 i j with
      | inl heq => exact absurd heq hne
      | inr hb => exact hb
    · intro i j1 j2 heq
      cases h3 i j1 j2 with
      | inl hne => exact absurd heq hne
      | inr hjeq => exact hjeq
  · intro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · intro i j
      by_cases hne : j = i
      · exact Or.inl hne
      · exact Or.inr (h2 i j hne)
    · intro i j1 j2
      by_cases heq : rank i j1 = rank i j2
      · exact Or.inr (h3 i j1 j2 heq)
      · exact Or.inl heq

instance {N : Nat} (rank : Fin N → Fin N → Nat) : Decidable (IsValidPref rank) :=
  decidable_of_iff (isValidPrefBool rank = true) (isValidPrefBool_eq_true_iff rank)

/-- Complete strict preference profile on `N` agents (`1`-indexed ranks). -/
structure PrefProfile (N : Nat) where
  rank : Fin N → Fin N → Nat
  valid : IsValidPref rank

/-- Equivalent 0-indexed complete strict preference profile (`0..N-2` for others, `N-1` for self). -/
def IsValidPref0 {N : Nat} (rank0 : Fin N → Fin N → Nat) : Prop :=
  (∀ i : Fin N, rank0 i i = N - 1) ∧
  (∀ i j : Fin N, j ≠ i → rank0 i j + 1 ≤ N - 1) ∧
  (∀ i j1 j2 : Fin N, rank0 i j1 = rank0 i j2 → j1 = j2)

/-- Lifting a 0-indexed profile (`0..N-1`) to a 1-indexed `PrefProfile` when `1 ≤ N`. -/
def ofZeroIndexed {N : Nat} (hN : 1 ≤ N) (rank0 : Fin N → Fin N → Nat)
    (h0 : IsValidPref0 rank0) : PrefProfile N where
  rank i j := rank0 i j + 1
  valid := by
    rcases h0 with ⟨hs, ho, hi⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have h := hs i
      dsimp only
      omega
    · intro i j hne
      have h := ho i j hne
      dsimp only
      omega
    · intro i j1 j2 heq
      apply hi i j1 j2
      dsimp only at heq
      omega

/-- Involution predicate for a roommates matching (`M (M i) = i`; fixed points are single). -/
def IsInvolution {N : Nat} (partner : Fin N → Fin N) : Prop :=
  ∀ i : Fin N, partner (partner i) = i

def isInvolutionBool {N : Nat} (partner : Fin N → Fin N) : Bool :=
  (List.finRange N).all (fun i => partner (partner i) == i)

theorem isInvolutionBool_eq_true_iff {N : Nat} (partner : Fin N → Fin N) :
    isInvolutionBool partner = true ↔ IsInvolution partner := by
  unfold isInvolutionBool IsInvolution
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]

instance {N : Nat} (partner : Fin N → Fin N) : Decidable (IsInvolution partner) :=
  decidable_of_iff (isInvolutionBool partner = true) (isInvolutionBool_eq_true_iff partner)

/-- A roommates matching on `N` agents (`Fin N`), represented as an involution. -/
structure Matching (N : Nat) where
  partner : Fin N → Fin N
  involution : IsInvolution partner

/-- Distinct unmatched agents `i ≠ j` (`M i ≠ j`) form a `k`-blocking pair under `P` iff
    both improve their rank by at least `k`:
    `rank i j + k ≤ rank i (M i)` and `rank j i + k ≤ rank j (M j)`. -/
def isKBlockingPair {N : Nat} (P : PrefProfile N) (M : Matching N) (k : Nat) (i j : Fin N) : Prop :=
  i ≠ j ∧ M.partner i ≠ j ∧
  P.rank i j + k ≤ P.rank i (M.partner i) ∧
  P.rank j i + k ≤ P.rank j (M.partner j)

def isKBlockingPairBool {N : Nat} (P : PrefProfile N) (M : Matching N) (k : Nat) (i j : Fin N) : Bool :=
  !(i == j) && !(M.partner i == j) &&
  decide (P.rank i j + k ≤ P.rank i (M.partner i)) &&
  decide (P.rank j i + k ≤ P.rank j (M.partner j))

theorem isKBlockingPairBool_eq_true_iff {N : Nat} (P : PrefProfile N) (M : Matching N)
    (k : Nat) (i j : Fin N) :
    isKBlockingPairBool P M k i j = true ↔ isKBlockingPair P M k i j := by
  unfold isKBlockingPairBool isKBlockingPair
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq, and_assoc]

instance {N : Nat} (P : PrefProfile N) (M : Matching N) (k : Nat) (i j : Fin N) :
    Decidable (isKBlockingPair P M k i j) :=
  decidable_of_iff (isKBlockingPairBool P M k i j = true) (isKBlockingPairBool_eq_true_iff P M k i j)

/-- Matching `M` is `k`-stable for profile `P` iff no pair `(i, j)` is a `k`-blocking pair. -/
def isKStable {N : Nat} (P : PrefProfile N) (M : Matching N) (k : Nat) : Prop :=
  ∀ i j : Fin N, ¬ isKBlockingPair P M k i j

def isKStableBool {N : Nat} (P : PrefProfile N) (M : Matching N) (k : Nat) : Bool :=
  (List.finRange N).all (fun i =>
    (List.finRange N).all (fun j => !isKBlockingPairBool P M k i j))

theorem isKStableBool_eq_true_iff {N : Nat} (P : PrefProfile N) (M : Matching N) (k : Nat) :
    isKStableBool P M k = true ↔ isKStable P M k := by
  unfold isKStableBool isKStable
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true']
  constructor
  · intro h i j hbp
    have hf := h i j
    rw [← isKBlockingPairBool_eq_true_iff] at hbp
    simp [hf] at hbp
  · intro h i j
    cases hb : isKBlockingPairBool P M k i j
    · rfl
    · exact absurd ((isKBlockingPairBool_eq_true_iff P M k i j).mp hb) (h i j)

instance {N : Nat} (P : PrefProfile N) (M : Matching N) (k : Nat) :
    Decidable (isKStable P M k) :=
  decidable_of_iff (isKStableBool P M k = true) (isKStableBool_eq_true_iff P M k)

/-- Profile `P` admits at least one `k`-stable matching. -/
def admitsKStable {N : Nat} (P : PrefProfile N) (k : Nat) : Prop :=
  ∃ M : Matching N, isKStable P M k

/-- Every complete strict preference profile on `N` agents admits a `k`-stable matching. -/
def allProfilesAdmitKStable (N k : Nat) : Prop :=
  ∀ P : PrefProfile N, admitsKStable P k

/-- Ceiling of `N / 2`. -/
def ceilHalf (N : Nat) : Nat := (N + 1) / 2

/-- `k` is the exact Fanelli-Moscardelli threshold `K(N)`: the minimum `k ≥ 1` such that
    every strict preference profile on `N` agents admits a `k`-stable matching. -/
def isMinThreshold (N k : Nat) : Prop :=
  1 ≤ k ∧ allProfilesAdmitKStable N k ∧
  ∀ k' : Nat, 1 ≤ k' → allProfilesAdmitKStable N k' → k ≤ k'

/-- Fanelli-Moscardelli Tight Threshold Conjecture (DeepMind formal-conjectures Issue #7848):
    There exists `N₀ ≥ 3` such that for all `N ≥ N₀`, `K(N) = ⌈N / 2⌉`. -/
def FanelliMoscardelliConjecture : Prop :=
  ∃ N0 : Nat, 3 ≤ N0 ∧ ∀ N : Nat, N0 ≤ N → isMinThreshold N (ceilHalf N)

/-! ### Basic Structural Lemmas -/

/-- `k`-stability is monotone increasing in `k`: if `M` is `k`-stable and `k ≤ k'`, then `M` is `k'`-stable. -/
theorem isKStable_mono {N : Nat} {P : PrefProfile N} {M : Matching N} {k k' : Nat}
    (hk : k ≤ k') (h : isKStable P M k) : isKStable P M k' := by
  intro i j ⟨hij, hM, h1, h2⟩
  exact h i j ⟨hij, hM, Nat.le_trans (Nat.add_le_add_left hk _) h1, Nat.le_trans (Nat.add_le_add_left hk _) h2⟩

theorem admitsKStable_mono {N : Nat} {P : PrefProfile N} {k k' : Nat}
    (hk : k ≤ k') (h : admitsKStable P k) : admitsKStable P k' :=
  let ⟨M, hM⟩ := h
  ⟨M, isKStable_mono hk hM⟩

theorem allProfilesAdmitKStable_mono {N k k' : Nat}
    (hk : k ≤ k') (h : allProfilesAdmitKStable N k) : allProfilesAdmitKStable N k' :=
  fun P => admitsKStable_mono hk (h P)

/-- Equivalence of `k`-blocking between a 0-indexed preference array and its 1-indexed lift. -/
theorem isKBlockingPair_ofZeroIndexed {N : Nat} (hN : 1 ≤ N) (rank0 : Fin N → Fin N → Nat)
    (h0 : IsValidPref0 rank0) (M : Matching N) (k : Nat) (i j : Fin N) :
    isKBlockingPair (ofZeroIndexed hN rank0 h0) M k i j ↔
      (i ≠ j ∧ M.partner i ≠ j ∧
        rank0 i j + k ≤ rank0 i (M.partner i) ∧
        rank0 j i + k ≤ rank0 j (M.partner j)) := by
  unfold isKBlockingPair ofZeroIndexed
  dsimp only
  omega

/-- If `K(N) ≤ ⌈N/2⌉` holds for `N ≥ 3`, then `K(N) = ⌈N/2⌉` iff some profile has NO `(⌈N/2⌉ - 1)`-stable matching. -/
theorem isMinThreshold_ceilHalf_iff {N : Nat} (hN : 3 ≤ N)
    (hUpper : allProfilesAdmitKStable N (ceilHalf N)) :
    isMinThreshold N (ceilHalf N) ↔ ∃ P : PrefProfile N, ¬ admitsKStable P (ceilHalf N - 1) := by
  have hge2 : 2 ≤ ceilHalf N := by
    unfold ceilHalf
    omega
  constructor
  · intro ⟨_, _, hmin⟩
    apply Classical.byContradiction
    intro hnone
    have hall : allProfilesAdmitKStable N (ceilHalf N - 1) := by
      intro P
      apply Classical.byContradiction
      intro hnot
      exact hnone ⟨P, hnot⟩
    have hle := hmin (ceilHalf N - 1) (by omega) hall
    omega
  · intro ⟨P, hno⟩
    refine ⟨by omega, hUpper, ?_⟩
    intro k' hk' hall'
    apply Classical.byContradiction
    intro hlt
    have hk'le : k' ≤ ceilHalf N - 1 := by omega
    have hsub := allProfilesAdmitKStable_mono hk'le hall'
    exact hno (hsub P)

end StableRoommates
