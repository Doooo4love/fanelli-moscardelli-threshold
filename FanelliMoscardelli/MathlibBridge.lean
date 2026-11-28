/-
Copyright 2026 The Fanelli-Moscardelli Formalization Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Find
public import FanelliMoscardelli.Problem2_Defs
public import FanelliMoscardelli.Problem2_Bounds
public import FanelliMoscardelli.Problem2_Upper_Bridge
public import FanelliMoscardelli.Problem2_Round7_Disproof

/-!
# Mathlib Bridge for Fanelli-Moscardelli Approximate Roommates Stability

Bridges the pure-`Init` definitions in `StableRoommates` (`Problem2_Defs.lean`,
`Problem2_Upper_Bridge.lean`, `Problem2_Round7_Disproof.lean`) to the Mathlib-based
formulation (`Equiv.Perm (Fin n)`, `SimpleGraph (Fin n)`, `Function.Involutive`, `Nat.find`)
used in `google-deepmind/formal-conjectures` (`Roommates`).

All bridge theorems are stated purely in terms of standard Mathlib primitives (`Equiv.Perm`,
`SimpleGraph`, `Function.Involutive`) without declaring colliding `Roommates` constants,
so this module can be imported simultaneously by `Solution.lean` and by `formal-conjectures`.
-/

@[expose] public section

namespace FanelliMoscardelliBridge

open StableRoommates

/-- Convert `Equiv.Perm (Fin n)` to `StableRoommates.FinEquiv n`. -/
def permToFinEquiv {n : ℕ} (e : Equiv.Perm (Fin n)) : FinEquiv n where
  toFun := e.toFun
  invFun := e.invFun
  left_inv := e.left_inv
  right_inv := e.right_inv

/-- Convert `StableRoommates.FinEquiv n` to `Equiv.Perm (Fin n)`. -/
def finEquivToPerm {n : ℕ} (e : FinEquiv n) : Equiv.Perm (Fin n) where
  toFun := e.toFun
  invFun := e.invFun
  left_inv := e.left_inv
  right_inv := e.right_inv

/-- Convert Mathlib complete strict preference data into `UpstreamMirror.CompleteProfile n`. -/
def completeDataToMirror {n : ℕ} (rank : Fin n → Equiv.Perm (Fin n))
    (self_last : ∀ i, (rank i i).val + 1 = n) : UpstreamMirror.CompleteProfile n where
  rank i := permToFinEquiv (rank i)
  self_last i := self_last i

/-- Convert `UpstreamMirror.CompleteProfile n` back to Mathlib preference data. -/
def mirrorToCompleteData {n : ℕ} (p : UpstreamMirror.CompleteProfile n) :
    { rank : Fin n → Equiv.Perm (Fin n) // ∀ i, (rank i i).val + 1 = n } :=
  ⟨fun i ↦ finEquivToPerm (p.rank i), fun i ↦ p.self_last i⟩

/-- Convert a Mathlib involutive permutation matching to `UpstreamMirror.UpstreamMatching n`. -/
def matchingToMirror {n : ℕ} (μ : {μ : Equiv.Perm (Fin n) // Function.Involutive μ}) :
    UpstreamMirror.UpstreamMatching n where
  perm := permToFinEquiv μ.val
  involutive := μ.property

/-- Convert `UpstreamMirror.UpstreamMatching n` back to a Mathlib involutive permutation matching. -/
def mirrorToMatching {n : ℕ} (μ : UpstreamMirror.UpstreamMatching n) :
    {μ : Equiv.Perm (Fin n) // Function.Involutive μ} :=
  ⟨finEquivToPerm μ.perm, μ.involutive⟩

/-- Mathlib-level `k`-stability condition on the complete graph `⊤ : SimpleGraph (Fin n)`. -/
def MathlibKStable {n : ℕ} (rank : Fin n → Equiv.Perm (Fin n)) (k : ℕ)
    (μ : {μ : Equiv.Perm (Fin n) // Function.Involutive μ}) : Prop :=
  (∀ i, μ.val i = i ∨ (⊤ : SimpleGraph (Fin n)).Adj i (μ.val i)) ∧
  ∀ i j, ¬ ((⊤ : SimpleGraph (Fin n)).Adj i j ∧ μ.val i ≠ j ∧
    ((rank i j).val + 1) + k ≤ (rank i (μ.val i)).val + 1 ∧
    ((rank j i).val + 1) + k ≤ (rank j (μ.val j)).val + 1)

theorem mathlibKStable_iff_mirror {n : ℕ} (rank : Fin n → Equiv.Perm (Fin n))
    (self_last : ∀ i, (rank i i).val + 1 = n) (k : ℕ)
    (μ : {μ : Equiv.Perm (Fin n) // Function.Involutive μ}) :
    MathlibKStable rank k μ ↔
      UpstreamMirror.IsKStableTop (completeDataToMirror rank self_last) k (matchingToMirror μ) := by
  unfold MathlibKStable UpstreamMirror.IsKStableTop UpstreamMirror.IsAcceptableTop
    UpstreamMirror.IsKBlockingPairTop UpstreamMirror.CompleteProfile.partnerRank
    completeDataToMirror matchingToMirror permToFinEquiv
  constructor
  · rintro ⟨hacc, hno⟩
    refine ⟨fun i ↦ ?_, fun i j ⟨hij, hM, h1, h2⟩ ↦ hno i j ⟨(SimpleGraph.top_adj i j).2 hij, hM, h1, h2⟩⟩
    rcases hacc i with hfix | hadj
    · exact Or.inl hfix
    · exact Or.inr ((SimpleGraph.top_adj i (μ.val i)).1 hadj)
  · rintro ⟨hacc, hno⟩
    refine ⟨fun i ↦ ?_, fun i j ⟨hadj, hM, h1, h2⟩ ↦ hno i j ⟨(SimpleGraph.top_adj i j).1 hadj, hM, h1, h2⟩⟩
    rcases hacc i with hfix | hne
    · exact Or.inl hfix
    · exact Or.inr ((SimpleGraph.top_adj i (μ.val i)).2 hne)

theorem mathlibKStable_of_mirror {n : ℕ} (p : UpstreamMirror.CompleteProfile n) (k : ℕ)
    (μ : UpstreamMirror.UpstreamMatching n)
    (hμ : UpstreamMirror.IsKStableTop p k μ) :
    MathlibKStable (mirrorToCompleteData p).1 k (mirrorToMatching μ) := by
  unfold MathlibKStable mirrorToCompleteData mirrorToMatching finEquivToPerm
  rcases hμ with ⟨hacc, hno⟩
  refine ⟨fun i ↦ ?_, fun i j ⟨hadj, hM, h1, h2⟩ ↦ ?_⟩
  · rcases hacc i with hfix | hne
    · exact Or.inl hfix
    · exact Or.inr ((SimpleGraph.top_adj i (μ.perm.toFun i)).2 hne)
  · exact hno i j ⟨(SimpleGraph.top_adj i j).1 hadj, hM, h1, h2⟩

/-- Universal Mathlib `k`-stability at market size `n` is equivalent to
`StableRoommates.allProfilesAdmitKStable n k` (`1 ≤ n`). -/
theorem mathlib_universal_kStable_iff_allProfiles {n k : ℕ} (hn : 1 ≤ n) :
    (∀ (rank : Fin n → Equiv.Perm (Fin n)), (∀ i, (rank i i).val + 1 = n) →
      ∃ μ : {μ : Equiv.Perm (Fin n) // Function.Involutive μ}, MathlibKStable rank k μ) ↔
      allProfilesAdmitKStable n k := by
  rw [allProfilesAdmitKStable_iff_upstream hn]
  constructor
  · intro huniv p
    obtain ⟨μ, hμ⟩ := huniv (mirrorToCompleteData p).1 (mirrorToCompleteData p).2
    refine ⟨matchingToMirror μ, ?_⟩
    unfold UpstreamMirror.IsKStableTop UpstreamMirror.IsAcceptableTop
      UpstreamMirror.IsKBlockingPairTop UpstreamMirror.CompleteProfile.partnerRank
      matchingToMirror permToFinEquiv
    refine ⟨fun i ↦ ?_, fun i j ⟨hij, hM, h1, h2⟩ ↦ hμ.2 i j ⟨(SimpleGraph.top_adj i j).2 hij, hM, h1, h2⟩⟩
    rcases hμ.1 i with hfix | hadj
    · exact Or.inl hfix
    · exact Or.inr ((SimpleGraph.top_adj i (μ.val i)).1 hadj)
  · intro huniv rank self_last
    obtain ⟨μ, hμ⟩ := huniv (completeDataToMirror rank self_last)
    refine ⟨mirrorToMatching μ, ?_⟩
    unfold MathlibKStable mirrorToMatching finEquivToPerm
    refine ⟨fun i ↦ ?_, fun i j ⟨hadj, hM, h1, h2⟩ ↦ ?_⟩
    · rcases hμ.1 i with hfix | hne
      · exact Or.inl hfix
      · exact Or.inr ((SimpleGraph.top_adj i (μ.perm.toFun i)).2 hne)
    · exact hμ.2 i j ⟨(SimpleGraph.top_adj i j).1 hadj, hM, h1, h2⟩

/-- Even-market upper bound for all `m ≥ 7` directly in Mathlib types. -/
theorem mathlib_even_allProfiles_admit_k_stable_ge_7 {m : ℕ} (hm : 7 ≤ m)
    (rank : Fin (2 * m) → Equiv.Perm (Fin (2 * m)))
    (self_last : ∀ i, (rank i i).val + 1 = 2 * m) :
    ∃ μ : {μ : Equiv.Perm (Fin (2 * m)) // Function.Involutive μ},
      MathlibKStable rank (m - 1) μ := by
  have hall : allProfilesAdmitKStable (2 * m) (m - 1) := even_allProfiles_m_ge_7 m hm
  exact ((mathlib_universal_kStable_iff_allProfiles (by omega : 1 ≤ 2 * m)).mpr hall) rank self_last

/-- Exact threshold characterization for any `N ≥ 13`: any `thr` satisfying the `Nat.find`
minimality specification equals `(N + 1) / 2 - 1`. -/
theorem mathlib_threshold_eq_of_spec {N thr : ℕ} (hN : 13 ≤ N)
    (hspec : 0 < thr ∧ ∀ (rank : Fin N → Equiv.Perm (Fin N)), (∀ i, (rank i i).val + 1 = N) →
      ∃ μ : {μ : Equiv.Perm (Fin N) // Function.Involutive μ}, MathlibKStable rank thr μ)
    (hmin : ∀ k' : ℕ, 0 < k' →
      (∀ (rank : Fin N → Equiv.Perm (Fin N)), (∀ i, (rank i i).val + 1 = N) →
        ∃ μ : {μ : Equiv.Perm (Fin N) // Function.Involutive μ}, MathlibKStable rank k' μ) →
      thr ≤ k') :
    thr = (N + 1) / 2 - 1 := by
  have h1 : 1 ≤ N := by omega
  have hexact : isMinThreshold N (ceilHalf N - 1) := exact_threshold_ge_13 N hN
  have hup := (isMinThreshold_iff_upstream h1).mp hexact
  have hthr_up : UpstreamMirror.IsStabilityThreshold N thr := by
    refine ⟨hspec.1, ?_, fun k' hk' huniv' ↦ hmin k' hk' ?_⟩
    · exact (allProfilesAdmitKStable_iff_upstream h1 thr).mp
        ((mathlib_universal_kStable_iff_allProfiles h1).mp hspec.2)
    · exact (mathlib_universal_kStable_iff_allProfiles h1).mpr
        ((allProfilesAdmitKStable_iff_upstream h1 k').mpr huniv')
  have hle1 : thr ≤ ceilHalf N - 1 := hthr_up.2.2 (ceilHalf N - 1) hup.1 hup.2.1
  have hle2 : ceilHalf N - 1 ≤ thr := hup.2.2 thr hthr_up.1 hthr_up.2.1
  unfold ceilHalf at hle1 hle2
  omega

/-- Refutation of the asymptotic `⌈N / 2⌉` tight-threshold formula for any threshold function
agreeing with `(N + 1) / 2 - 1` for `N ≥ 13`. -/
theorem mathlib_disprove_stability_threshold (thr : ℕ → ℕ)
    (hge13 : ∀ N, 13 ≤ N → thr N = (N + 1) / 2 - 1) :
    ¬ (∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀, thr N = (N + 1) / 2) := by
  rintro ⟨N₀, _, hfor⟩
  have h1 := hfor (max N₀ 13) (le_max_left _ _)
  have h2 := hge13 (max N₀ 13) (le_max_right _ _)
  omega

end FanelliMoscardelliBridge
