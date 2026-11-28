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
public import FanelliMoscardelli.MathlibBridge

/-!
# Verified Solution for `Challenge.lean`

Discharges all three headline theorems in `Challenge.lean` without `sorry`, `admit`,
`axiom`, `native_decide`, `unsafe`, `implemented_by`, or `extern`, using only
standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace Roommates

/-- A possibly partial matching, with fixed points representing single agents. -/
abbrev Matching (α : Type*) := {μ : Equiv.Perm α // Function.Involutive μ}

/-- The matching in which every agent is single. -/
def emptyMatching (α : Type*) : Matching α := ⟨Equiv.refl α, fun _ ↦ rfl⟩

/-- Every matched pair must be an edge of the acceptability graph. -/
def IsAcceptable {α : Type*} (G : SimpleGraph α) (μ : Matching α) : Prop :=
  ∀ i, μ.val i = i ∨ G.Adj i (μ.val i)

/-- The matching with all agents single is acceptable. -/
theorem isAcceptable_emptyMatching {α : Type*} (G : SimpleGraph α) :
    IsAcceptable G (emptyMatching α) := fun _ ↦ Or.inl rfl

/-- An acceptable pair $k$-blocks if both agents gain at least $k$ rank positions. -/
def IsKBlockingPair {α : Type*} (G : SimpleGraph α) (rank : α → α → ℕ)
    (k : ℕ) (μ : Matching α) (i j : α) : Prop :=
  G.Adj i j ∧ μ.val i ≠ j ∧
    rank i j + k ≤ rank i (μ.val i) ∧ rank j i + k ≤ rank j (μ.val j)

/-- A $k$-stable matching is acceptable and has no $k$-blocking pair. -/
def IsKStable {α : Type*} (G : SimpleGraph α) (rank : α → α → ℕ)
    (k : ℕ) (μ : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∀ i j, ¬ IsKBlockingPair G rank k μ i j

/-- Complete strict preferences, with the agent's own name ranked last. -/
structure CompleteProfile (n : ℕ) where
  /-- Permutations map candidate labels to zero-based ranks. -/
  rank : Fin n → Equiv.Perm (Fin n)
  /-- Being single is worse than every other assignment. -/
  self_last : ∀ i, (rank i i).val + 1 = n

/-- One-based ranks, assigning rank $n$ to being single. -/
def CompleteProfile.partnerRank {n : ℕ} (p : CompleteProfile n) (i j : Fin n) : ℕ :=
  (p.rank i j).val + 1

/-- All assigned ranks are at most the number of agents. -/
theorem CompleteProfile.partnerRank_le {n : ℕ} (p : CompleteProfile n) (i j : Fin n) :
    p.partnerRank i j ≤ n := (p.rank i j).isLt

/-- Every complete preference profile admits a positive stability threshold. -/
theorem exists_stabilityThreshold (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ p : CompleteProfile n,
      ∃ μ : Matching (Fin n), IsKStable ⊤ p.partnerRank k μ :=
  ⟨n + 1, Nat.zero_lt_succ n, fun p ↦ ⟨emptyMatching (Fin n),
    ⟨isAcceptable_emptyMatching (⊤ : SimpleGraph (Fin n)), fun i j h ↦
      Nat.not_lt_of_ge (Nat.le_trans h.2.2.1 (p.partnerRank_le i ((emptyMatching (Fin n)).val i)))
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_left (n + 1) (p.partnerRank i j)))⟩⟩⟩

open scoped Classical in
/-- The least positive $k$ for which every complete profile has a $k$-stable matching. -/
noncomputable def stabilityThreshold (n : ℕ) : ℕ :=
  Nat.find (exists_stabilityThreshold n)

end Roommates

namespace FanelliMoscardelliProof

/-- Even-market upper bound for all `m ≥ 7`:
every complete strict roommates profile on `2 * m` agents admits an `(m - 1)`-stable matching. -/
theorem even_allProfiles_admit_k_stable_ge_7 :
    ∀ m : ℕ, 7 ≤ m → ∀ p : Roommates.CompleteProfile (2 * m),
      ∃ μ : Roommates.Matching (Fin (2 * m)), Roommates.IsKStable ⊤ p.partnerRank (m - 1) μ := by
  intro m hm p
  exact FanelliMoscardelliBridge.mathlib_even_allProfiles_admit_k_stable_ge_7 hm p.rank p.self_last

/-- Exact full-parity stability threshold for all `N ≥ 13`:
every complete strict roommates profile on `N` agents admits a `(⌈N / 2⌉ - 1)`-stable matching,
and this threshold is best possible (`K(N) = ⌈N / 2⌉ - 1`). -/
theorem stability_threshold_exact_ge_13 :
    ∀ N : ℕ, 13 ≤ N → Roommates.stabilityThreshold N = (N + 1) / 2 - 1 := by
  intro N hN
  classical
  have hspec := Nat.find_spec (Roommates.exists_stabilityThreshold N)
  refine FanelliMoscardelliBridge.mathlib_threshold_eq_of_spec hN
    ⟨hspec.1, fun rank self_last ↦ hspec.2 ⟨rank, self_last⟩⟩
    (fun k' hk' huniv ↦ ?_)
  exact Nat.find_min' (Roommates.exists_stabilityThreshold N)
    ⟨hk', fun p ↦ huniv p.rank p.self_last⟩

/-- Disproof of the Fanelli-Moscardelli tight threshold conjecture (`formal-conjectures` #7848):
it is false that `K(N) = ⌈N / 2⌉` holds for all sufficiently large `N`. -/
theorem fanelli_moscardelli_disproved :
    ¬ (∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀, Roommates.stabilityThreshold N = (N + 1) / 2) :=
  FanelliMoscardelliBridge.mathlib_disprove_stability_threshold Roommates.stabilityThreshold
    stability_threshold_exact_ge_13

end FanelliMoscardelliProof
