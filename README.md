# Fanelli-Moscardelli Approximate Stable Roommates Threshold: Disproof & Exact Threshold (`N ≥ 13`)

Machine-checked Lean 4 (`v4.33.1`) formalization disproving the **Fanelli–Moscardelli tight threshold conjecture** (`google-deepmind/formal-conjectures` Issue `#7848`) and establishing the exact full-parity rank-improvement stability threshold for all sufficiently large markets:

$$K(N) = \lceil N / 2 \rceil - 1 \quad \text{for all } N \ge 13$$

(covering both even $N = 2m \ge 14$ and odd $N = 2m - 1 \ge 13$).

## Main Theorems

Declared in [`Challenge.lean`](Challenge.lean) and proved without `sorry` in [`Solution.lean`](Solution.lean) (registered in [`comparator.json`](comparator.json)):

1. **`FanelliMoscardelliProof.fanelli_moscardelli_disproved`**:
   $$\neg \left(\exists N_0 \ge 3,\ \forall N \ge N_0,\ \text{Roommates.stabilityThreshold}\ N = (N + 1) / 2\right).$$
2. **`FanelliMoscardelliProof.stability_threshold_exact_ge_13`**:
   $$\forall N \ge 13,\quad \text{Roommates.stabilityThreshold}\ N = (N + 1) / 2 - 1.$$
3. **`FanelliMoscardelliProof.even_allProfiles_admit_k_stable_ge_7`**:
   $$\forall m \ge 7,\ \forall p : \text{Roommates.CompleteProfile}\ (2m),\ \exists \mu,\ \text{Roommates.IsKStable}\ \top\ p.\text{partnerRank}\ (m - 1)\ \mu.$$

## Repository Structure

- [`Challenge.lean`](Challenge.lean): Minimal audited statement surface (`≤ 150` lines) inlining the exact `Roommates` definitions from `FormalConjecturesForMathlib.Combinatorics.Roommates` with Mathlib `v4.33.1` imports only.
- [`Solution.lean`](Solution.lean): Zero-`sorry` proofs of the three headline theorems via `FanelliMoscardelliBridge`.
- [`FanelliMoscardelli/`](FanelliMoscardelli/):
  - `Problem2_Defs.lean` .. `Problem2_Round7_Disproof.lean`: Pure Lean 4 core (`Init`-only) formalization of the $\mathbb{Z}_{2k} \sqcup C_3$ lower-bound family ($N \ge 7$), parity bridge, Lovász/Tutte 1-factor theorem, enemy-avoidance dichotomy, multi-cycle alternating-path surgery, and $t = m - 2$ ($m \ge 7$) closure.
  - `MathlibBridge.lean`: Equivalence layer bridging `StableRoommates` to Mathlib `Equiv.Perm (Fin n)` / `SimpleGraph (Fin n)` / `Nat.find`.
- [`comparator.json`](comparator.json) & [`formalization.yaml`](formalization.yaml): Palomar verification configuration and `v0.4` metadata.

## Verification

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build FanelliMoscardelli Challenge Solution
```

To submit to the Palomar registry, register the final commit at <https://submit.palomar-registry.org/>.
