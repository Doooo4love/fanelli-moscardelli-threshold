module

public import FanelliMoscardelli.Problem2_Defs
public import FanelliMoscardelli.Problem2_Upper

/-!
# Problem 2 Upstream Equivalence Bridge (`google-deepmind/formal-conjectures` #7848)

Formalizes in Lean 4 core (`Init` only, zero `sorry`) the 1-to-1 equivalence between the
standalone definitions in `Problem2_Defs.lean` (`PrefProfile`, `Matching`, `isKBlockingPair`,
`isKStable`, `isMinThreshold`, `FanelliMoscardelliConjecture`) and the exact mathematical
definitions from `google-deepmind/formal-conjectures`:
- `FormalConjecturesForMathlib/Combinatorics/Roommates.lean`:
  - `Roommates.CompleteProfile n`: `rank : Fin n → Equiv.Perm (Fin n)`, `self_last : ∀ i, (rank i i).val + 1 = n`,
    `partnerRank p i j := (p.rank i j).val + 1`;
  - `Roommates.Matching (Fin n)`: `{μ : Equiv.Perm (Fin n) // Function.Involutive μ}`;
  - `Roommates.IsKBlockingPair ⊤ p.partnerRank k μ i j`:
    `i ≠ j ∧ μ i ≠ j ∧ partnerRank i j + k ≤ partnerRank i (μ i) ∧ partnerRank j i + k ≤ partnerRank j (μ j)`;
  - `Roommates.IsKStable ⊤ p.partnerRank k μ`: `IsAcceptable ⊤ μ ∧ ∀ i j, ¬ IsKBlockingPair ⊤ p.partnerRank k μ i j`;
  - `Roommates.stabilityThreshold n`: least `k > 0` such that `∀ p, ∃ μ, IsKStable ⊤ p.partnerRank k μ`.
- `FormalConjectures/Paper/ApproximatelyStableMatching.lean`:
  - `FanelliMoscardelli.stability_threshold_tight`:
    `∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀, Roommates.stabilityThreshold N = (N + 1) / 2`.

Since this project uses pure Lean 4 core (`Init`, no Mathlib `Equiv.Perm` / `SimpleGraph` / `Nat.find`),
we mirror those exact definitions using `FinEquiv n` (isomorphic to `Equiv.Perm (Fin n)`),
`i ≠ j` (for `(⊤ : SimpleGraph (Fin n)).Adj i j`), and the least-element specification
`IsLeastPositiveUniversal`, proving exact 1-to-1 logical equivalence.
-/

@[expose] public section

namespace StableRoommates

namespace UpstreamMirror

/-- Exact `Init`-only mirror of `Roommates.CompleteProfile n` (`Equiv.Perm (Fin n)` ≃ `FinEquiv n`). -/
structure CompleteProfile (n : Nat) where
  rank : Fin n → FinEquiv n
  self_last : ∀ i : Fin n, ((rank i).toFun i).val + 1 = n

def CompleteProfile.partnerRank {n : Nat} (p : CompleteProfile n) (i j : Fin n) : Nat :=
  ((p.rank i).toFun j).val + 1

/-- Exact mirror of `Roommates.Matching (Fin n)`. -/
structure UpstreamMatching (n : Nat) where
  perm : FinEquiv n
  involutive : ∀ i : Fin n, perm.toFun (perm.toFun i) = i

/-- Exact mirror of `Roommates.IsAcceptable ⊤ μ`. -/
def IsAcceptableTop {n : Nat} (μ : UpstreamMatching n) : Prop :=
  ∀ i : Fin n, μ.perm.toFun i = i ∨ i ≠ μ.perm.toFun i

theorem isAcceptableTop_all {n : Nat} (μ : UpstreamMatching n) : IsAcceptableTop μ := by
  intro i
  by_cases h : μ.perm.toFun i = i
  · exact Or.inl h
  · exact Or.inr (fun heq => h heq.symm)

/-- Exact mirror of `Roommates.IsKBlockingPair ⊤ p.partnerRank k μ i j`. -/
def IsKBlockingPairTop {n : Nat} (p : CompleteProfile n) (k : Nat)
    (μ : UpstreamMatching n) (i j : Fin n) : Prop :=
  i ≠ j ∧ μ.perm.toFun i ≠ j ∧
  p.partnerRank i j + k ≤ p.partnerRank i (μ.perm.toFun i) ∧
  p.partnerRank j i + k ≤ p.partnerRank j (μ.perm.toFun j)

/-- Exact mirror of `Roommates.IsKStable ⊤ p.partnerRank k μ`. -/
def IsKStableTop {n : Nat} (p : CompleteProfile n) (k : Nat) (μ : UpstreamMatching n) : Prop :=
  IsAcceptableTop μ ∧ ∀ i j : Fin n, ¬ IsKBlockingPairTop p k μ i j

/-- Universal existence bound at size `n` and threshold `k`. -/
def UniversalKStable (n k : Nat) : Prop :=
  ∀ p : CompleteProfile n, ∃ μ : UpstreamMatching n, IsKStableTop p k μ

/-- Least-element characterization matching `Nat.find` in `Roommates.stabilityThreshold n`. -/
def IsStabilityThreshold (n k : Nat) : Prop :=
  0 < k ∧ UniversalKStable n k ∧ ∀ k' : Nat, 0 < k' → UniversalKStable n k' → k ≤ k'

/-- Exact mirror of `FanelliMoscardelli.stability_threshold_tight`. -/
def StabilityThresholdTight : Prop :=
  ∃ N0 : Nat, 3 ≤ N0 ∧ ∀ N : Nat, N0 ≤ N → IsStabilityThreshold N ((N + 1) / 2)

end UpstreamMirror

open UpstreamMirror

/-- Map any `UpstreamMirror.CompleteProfile N` (`1 ≤ N`) to `PrefProfile N`. -/
def prefProfileOfComplete {N : Nat} (hN : 1 ≤ N) (p : CompleteProfile N) : PrefProfile N :=
  ofZeroIndexed hN (fun i j => ((p.rank i).toFun j).val)
    ⟨fun i => by dsimp only; have := p.self_last i; omega,
     fun i j hne => by
       dsimp only
       have hlt : ((p.rank i).toFun j).val < N := ((p.rank i).toFun j).isLt
       have hne_val : ((p.rank i).toFun j).val ≠ N - 1 := by
         intro heq
         have hself : ((p.rank i).toFun i).val = N - 1 := by
           have := p.self_last i; omega
         have heq_fin : (p.rank i).toFun j = (p.rank i).toFun i := Fin.ext (heq.trans hself.symm)
         exact hne ((p.rank i).injective heq_fin)
       omega,
     fun i j1 j2 heq => (p.rank i).injective (Fin.ext heq)⟩

theorem findValPreimageAux {N : Nat} (f : Fin N → Nat)
    (hf_bd : ∀ j : Fin N, f j < N) (hf_inj : ∀ j1 j2 : Fin N, f j1 = f j2 → j1 = j2)
    (y : Fin N) :
    ∀ k : Nat, k ≤ N →
      (∃ j : Fin N, j.val < k ∧ f j = y.val) ∨
      ∀ j : Fin N, j.val < k → f j ≠ y.val
  | 0, _ => Or.inr (fun _ hj => by omega)
  | k + 1, hk => by
    by_cases hcur : f ⟨k, by omega⟩ = y.val
    · exact Or.inl ⟨⟨k, by omega⟩, by simp, hcur⟩
    · rcases findValPreimageAux f hf_bd hf_inj y k (by omega) with ⟨j, hj, hfj⟩ | hno
      · exact Or.inl ⟨j, by omega, hfj⟩
      · refine Or.inr (fun j hj => ?_)
        by_cases hjk : j.val = k
        · have : j = ⟨k, by omega⟩ := Fin.ext hjk
          rw [this]; exact hcur
        · exact hno j (by omega)

theorem exists_fin_of_inj_nat_lt {N : Nat} (f : Fin N → Nat)
    (hf_bd : ∀ j : Fin N, f j < N) (hf_inj : ∀ j1 j2 : Fin N, f j1 = f j2 → j1 = j2) :
    ∀ y : Fin N, ∃ j : Fin N, f j = y.val := by
  intro y
  rcases findValPreimageAux f hf_bd hf_inj y N (Nat.le_refl N) with ⟨j, _, hj⟩ | hnone
  · exact ⟨j, hj⟩
  · exfalso
    let imgs := ((List.finRange N).map (fun j => (⟨f j, hf_bd j⟩ : Fin N)))
    have hind_nd : imgs.Nodup := by
      clear hnone
      have hsub : ∀ {l : List (Fin N)}, l.Nodup →
          (l.map (fun j => (⟨f j, hf_bd j⟩ : Fin N))).Nodup := by
        intro l hnd
        induction l with
        | nil => exact List.nodup_nil
        | cons a as ih =>
          have hnd' := List.nodup_cons.mp hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hnd'.2⟩
          obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
          have hval : f b = f a := congrArg Fin.val hba
          exact hnd'.1 ((hf_inj b a hval) ▸ hb)
      exact hsub (List.nodup_finRange N)
    have hsub_er : ∀ x ∈ imgs, x ∈ (List.finRange N).erase y := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      refine (List.Nodup.mem_erase_iff (List.nodup_finRange N)).mpr ⟨?_, List.mem_finRange _⟩
      intro heq
      exact hnone j j.isLt (congrArg Fin.val heq)
    have hle := list_nodup_length_le hind_nd hsub_er
    simp only [imgs, List.length_map, List.length_erase_of_mem (List.mem_finRange y),
      List.length_finRange] at hle
    have := y.isLt
    omega

/-- Map any `PrefProfile N` (`1 ≤ N`) back to `UpstreamMirror.CompleteProfile N`. -/
noncomputable def completeOfPrefProfile {N : Nat} (_hN : 1 ≤ N) (P : PrefProfile N) : CompleteProfile N where
  rank i :=
    let f : Fin N → Nat := fun j => P.rank i j - 1
    have hf_bd : ∀ j : Fin N, f j < N := fun j => by
      dsimp only [f]
      by_cases hji : j = i
      · rw [hji, P.valid.1 i]; omega
      · have := P.valid.2.1 i j hji; omega
    have hf_inj : ∀ j1 j2 : Fin N, f j1 = f j2 → j1 = j2 := fun j1 j2 heq => by
      dsimp only [f] at heq
      have hpos1 : 1 ≤ P.rank i j1 := by
        by_cases h : j1 = i
        · rw [h, P.valid.1 i]; omega
        · exact (P.valid.2.1 i j1 h).1
      have hpos2 : 1 ≤ P.rank i j2 := by
        by_cases h : j2 = i
        · rw [h, P.valid.1 i]; omega
        · exact (P.valid.2.1 i j2 h).1
      exact P.valid.2.2 i j1 j2 (by omega)
    { toFun := fun j => ⟨f j, hf_bd j⟩
      invFun := fun y => (exists_fin_of_inj_nat_lt f hf_bd hf_inj y).choose
      left_inv := fun j => hf_inj _ j (by
        have hspec := (exists_fin_of_inj_nat_lt f hf_bd hf_inj ⟨f j, hf_bd j⟩).choose_spec
        simpa using hspec)
      right_inv := fun y => Fin.ext (by
        exact (exists_fin_of_inj_nat_lt f hf_bd hf_inj y).choose_spec) }
  self_last i := by
    simp only [P.valid.1 i]
    omega

theorem completeOfPrefProfile_partnerRank {N : Nat} (hN : 1 ≤ N) (P : PrefProfile N) (i j : Fin N) :
    (completeOfPrefProfile hN P).partnerRank i j = P.rank i j := by
  dsimp only [CompleteProfile.partnerRank, completeOfPrefProfile]
  by_cases hji : j = i
  · rw [hji, P.valid.1 i]; omega
  · have := (P.valid.2.1 i j hji).1
    omega

/-- `UpstreamMatching N` ↔ `Matching N`. -/
def matchingOfUpstream {N : Nat} (μ : UpstreamMatching N) : Matching N where
  partner := μ.perm.toFun
  involution := μ.involutive

def upstreamOfMatching {N : Nat} (M : Matching N) : UpstreamMatching N where
  perm := {
    toFun := M.partner
    invFun := M.partner
    left_inv := M.involution
    right_inv := M.involution
  }
  involutive := M.involution

theorem isKBlockingPair_upstream_iff {N : Nat} (hN : 1 ≤ N) (p : CompleteProfile N)
    (μ : UpstreamMatching N) (k : Nat) (i j : Fin N) :
    IsKBlockingPairTop p k μ i j ↔
      isKBlockingPair (prefProfileOfComplete hN p) (matchingOfUpstream μ) k i j := by
  unfold IsKBlockingPairTop CompleteProfile.partnerRank isKBlockingPair
    prefProfileOfComplete ofZeroIndexed matchingOfUpstream
  dsimp only
  rfl

theorem isKStable_upstream_iff {N : Nat} (hN : 1 ≤ N) (p : CompleteProfile N)
    (μ : UpstreamMatching N) (k : Nat) :
    IsKStableTop p k μ ↔
      isKStable (prefProfileOfComplete hN p) (matchingOfUpstream μ) k := by
  unfold IsKStableTop isKStable
  constructor
  · intro ⟨_, hno⟩ i j hbp
    exact hno i j ((isKBlockingPair_upstream_iff hN p μ k i j).mpr hbp)
  · intro hno
    refine ⟨isAcceptableTop_all μ, fun i j hbp => ?_⟩
    exact hno i j ((isKBlockingPair_upstream_iff hN p μ k i j).mp hbp)

theorem allProfilesAdmitKStable_iff_upstream {N : Nat} (hN : 1 ≤ N) (k : Nat) :
    allProfilesAdmitKStable N k ↔ UniversalKStable N k := by
  constructor
  · intro hall p
    obtain ⟨M, hM⟩ := hall (prefProfileOfComplete hN p)
    refine ⟨upstreamOfMatching M, ?_⟩
    refine ⟨isAcceptableTop_all _, fun i j hbp => ?_⟩
    have hbp' := (isKBlockingPair_upstream_iff hN p (upstreamOfMatching M) k i j).mp hbp
    exact hM i j hbp'
  · intro huniv P
    obtain ⟨μ, hμ⟩ := huniv (completeOfPrefProfile hN P)
    refine ⟨matchingOfUpstream μ, fun i j hbp => ?_⟩
    apply hμ.2 i j
    unfold IsKBlockingPairTop
    unfold isKBlockingPair matchingOfUpstream at hbp
    dsimp only at hbp
    rw [completeOfPrefProfile_partnerRank hN P i j,
        completeOfPrefProfile_partnerRank hN P i (μ.perm.toFun i),
        completeOfPrefProfile_partnerRank hN P j i,
        completeOfPrefProfile_partnerRank hN P j (μ.perm.toFun j)]
    exact hbp

/-- Exact 1-to-1 equivalence between `isMinThreshold` and `UpstreamMirror.IsStabilityThreshold`. -/
theorem isMinThreshold_iff_upstream {N k : Nat} (hN : 1 ≤ N) :
    isMinThreshold N k ↔ IsStabilityThreshold N k := by
  unfold isMinThreshold IsStabilityThreshold
  constructor
  · intro ⟨hk, hall, hmin⟩
    refine ⟨by omega, (allProfilesAdmitKStable_iff_upstream hN k).mp hall, fun k' hk' huniv => ?_⟩
    exact hmin k' hk' ((allProfilesAdmitKStable_iff_upstream hN k').mpr huniv)
  · intro ⟨hk, huniv, hmin⟩
    refine ⟨hk, (allProfilesAdmitKStable_iff_upstream hN k).mpr huniv, fun k' hk' hall => ?_⟩
    exact hmin k' hk' ((allProfilesAdmitKStable_iff_upstream hN k').mp hall)

/-- Exact 1-to-1 equivalence between `FanelliMoscardelliConjecture` (`Problem2_Defs.lean`)
    and `UpstreamMirror.StabilityThresholdTight` (`ApproximatelyStableMatching.lean`). -/
theorem fanelliMoscardelliConjecture_iff_upstream :
    FanelliMoscardelliConjecture ↔ StabilityThresholdTight := by
  unfold FanelliMoscardelliConjecture StabilityThresholdTight
  constructor
  · rintro ⟨N0, hN0, hfor⟩
    refine ⟨N0, hN0, fun N hN => (isMinThreshold_iff_upstream (by omega)).mp (hfor N hN)⟩
  · rintro ⟨N0, hN0, hfor⟩
    refine ⟨N0, hN0, fun N hN => (isMinThreshold_iff_upstream (by omega)).mpr (hfor N hN)⟩

end StableRoommates
