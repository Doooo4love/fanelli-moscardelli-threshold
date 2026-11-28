/-
  Problem2_Bounds.lean
  Formalizes in Lean 4 core (`Init`, zero external libraries, zero `sorry`, zero `native_decide`):
  1. Theorem 1 (`kStable_mono`): Global-Loser Monotonicity — adding a universally least-preferred
     dummy agent to any `N`-agent profile without a `k`-stable matching yields an `(N+1)`-agent
     profile without a `k`-stable matching (`K(N+1) ≥ K(N)`).
  2. Theorem 2 (`z2k_c3_lower_bound`): Explicit algebraic family `ℤ_{2k} ⊔ C_3` on `N = 2k + 3`
     agents (for ALL `k ≥ 2`) admitting NO `k`-stable matching (`K(2k+3) ≥ k + 1`).
-/
module

public import FanelliMoscardelli.Problem2_Defs

@[expose] public section

namespace StableRoommates

/-! ### 1. Finite Pigeonhole & Basic Helpers -/

private theorem not_mem_of_nodup_cons {γ : Type} {a : γ} {l : List γ}
    (h : (a :: l).Nodup) : a ∉ l :=
  (List.nodup_cons.mp h).1

private theorem p2_ite_pos {γ : Type} {P : Prop} [Decidable P] (h : P) (x y : γ) :
    (if P then x else y) = x := by
  split <;> simp_all

private theorem p2_ite_neg {γ : Type} {P : Prop} [Decidable P] (h : ¬P) (x y : γ) :
    (if P then x else y) = y := by
  split <;> simp_all

private theorem p2_dite_pos {γ : Type} {P : Prop} [Decidable P] (h : P) (x : P → γ) (y : ¬P → γ) :
    (if hP : P then x hP else y hP) = x h := by
  split
  · rfl
  · contradiction

private theorem p2_dite_neg {γ : Type} {P : Prop} [Decidable P] (h : ¬P) (x : P → γ) (y : ¬P → γ) :
    (if hP : P then x hP else y hP) = y h := by
  split
  · contradiction
  · rfl

private theorem list_nodup_map {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h => by
    rw [List.map_cons, List.nodup_cons]
    rw [List.nodup_cons] at h
    constructor
    · simp only [List.mem_map]
      rintro ⟨b, hb, heq⟩
      exact h.1 (hinj b a heq ▸ hb)
    · exact list_nodup_map hinj h.2

private theorem list_sublist_length_eq {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l2.length ≤ l1.length →
      ∀ x ∈ l2, x ∈ l1
  | [], l2, _, _, hlen, x, hx => by
    have : l2 = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_nil] at hlen; omega)
    subst this; contradiction
  | a :: xs, l2, hnodup, hsub, hlen, x, hx => by
    by_cases hax : x = a
    · subst hax; exact List.mem_cons_self
    · have ha_mem : a ∈ l2 := hsub a List.mem_cons_self
      let l2' := l2.erase a
      have hlen_erase : l2'.length + 1 = l2.length := by
        rw [List.length_erase_of_mem ha_mem]
        have := List.length_pos_of_mem ha_mem
        omega
      have hlen' : l2'.length ≤ xs.length := by
        rw [List.length_cons] at hlen
        omega
      have hsub' : ∀ y ∈ xs, y ∈ l2' := fun y hy => by
        have hne : y ≠ a := fun heq => (List.nodup_cons.mp hnodup).1 (heq ▸ hy)
        exact List.mem_erase_of_ne hne |>.mpr (hsub y (List.mem_cons_of_mem _ hy))
      have hx' : x ∈ l2' := List.mem_erase_of_ne hax |>.mpr hx
      have hres := list_sublist_length_eq (List.nodup_cons.mp hnodup).2 hsub' hlen' x hx'
      exact List.mem_cons_of_mem _ hres

private theorem fin_inj_surj {n : Nat} (f : Fin n → Fin n)
    (hinj : ∀ a b : Fin n, f a = f b → a = b) (y : Fin n) : ∃ x : Fin n, f x = y := by
  let imgs := (List.finRange n).map f
  have hnodup : imgs.Nodup := list_nodup_map hinj (List.nodup_finRange n)
  have hsub : ∀ z ∈ imgs, z ∈ List.finRange n := fun z _ => List.mem_finRange z
  have hlen : (List.finRange n).length ≤ imgs.length := by simp [imgs]
  have hym : y ∈ imgs := list_sublist_length_eq hnodup hsub hlen y (List.mem_finRange y)
  obtain ⟨x, _, hx⟩ := List.mem_map.mp hym
  exact ⟨x, hx⟩

/-! ### 2. Theorem 1: Global-Loser Monotonicity (`kStable_mono`) -/

/-- Extend an `N`-agent strict preference profile `P` by adding agent `N` as a
    universally least-preferred global loser (`rank i N = N` for all `i < N`). -/
def addGlobalLoser {N : Nat} (P : PrefProfile N) : PrefProfile (N + 1) where
  rank i j :=
    if hi : i.val < N then
      if hj : j.val < N then
        if i.val = j.val then N + 1 else P.rank ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else N
    else
      if hj : j.val < N then j.val + 1 else N + 1
  valid := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hi : i.val < N
      · simp [hi]
      · simp [hi]
    · intro i j hne
      have hval : i.val ≠ j.val := fun heq => hne (Fin.ext heq).symm
      by_cases hi : i.val < N
      · by_cases hj : j.val < N
        · have hne' : (⟨j.val, hj⟩ : Fin N) ≠ ⟨i.val, hi⟩ := fun h =>
            hval (congrArg Fin.val h).symm
          have hP := P.valid.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne'
          simp only [hi, hj, dite_true, hval, ite_false]
          omega
        · simp only [hi, hj, dite_true, dite_false]
          omega
      · have hiN : i.val = N := by omega
        have hj : j.val < N := by omega
        simp only [hi, hj, dite_false, dite_true]
        omega
    · intro i j1 j2 heq
      dsimp only at heq
      by_cases hi : i.val < N
      · simp only [hi, dite_true] at heq
        by_cases hj1 : j1.val < N <;> by_cases hj2 : j2.val < N
        · simp only [hj1, hj2, dite_true] at heq
          by_cases h1 : i.val = j1.val <;> by_cases h2 : i.val = j2.val
          · exact Fin.ext (by omega)
          · have hne2 : (⟨j2.val, hj2⟩ : Fin N) ≠ ⟨i.val, hi⟩ := fun h => h2 (congrArg (Fin.val : Fin N → Nat) h).symm
            have hbd := P.valid.2.1 ⟨i.val, hi⟩ ⟨j2.val, hj2⟩ hne2
            rw [p2_ite_pos h1, p2_ite_neg h2] at heq
            omega
          · have hne1 : (⟨j1.val, hj1⟩ : Fin N) ≠ ⟨i.val, hi⟩ := fun h => h1 (congrArg (Fin.val : Fin N → Nat) h).symm
            have hbd := P.valid.2.1 ⟨i.val, hi⟩ ⟨j1.val, hj1⟩ hne1
            rw [p2_ite_neg h1, p2_ite_pos h2] at heq
            omega
          · rw [p2_ite_neg h1, p2_ite_neg h2] at heq
            have hfin := P.valid.2.2 ⟨i.val, hi⟩ ⟨j1.val, hj1⟩ ⟨j2.val, hj2⟩ heq
            exact Fin.ext (congrArg (Fin.val : Fin N → Nat) hfin)
        · simp only [hj1, hj2, dite_true, dite_false] at heq
          by_cases h1 : i.val = j1.val
          · rw [p2_ite_pos h1] at heq; omega
          · have hne1 : (⟨j1.val, hj1⟩ : Fin N) ≠ ⟨i.val, hi⟩ := fun h => h1 (congrArg (Fin.val : Fin N → Nat) h).symm
            have hbd := P.valid.2.1 ⟨i.val, hi⟩ ⟨j1.val, hj1⟩ hne1
            have : 2 ≤ N := by omega
            rw [p2_ite_neg h1] at heq; omega
        · simp only [hj1, hj2, dite_true, dite_false] at heq
          by_cases h2 : i.val = j2.val
          · rw [p2_ite_pos h2] at heq; omega
          · have hne2 : (⟨j2.val, hj2⟩ : Fin N) ≠ ⟨i.val, hi⟩ := fun h => h2 (congrArg (Fin.val : Fin N → Nat) h).symm
            have hbd := P.valid.2.1 ⟨i.val, hi⟩ ⟨j2.val, hj2⟩ hne2
            have : 2 ≤ N := by omega
            rw [p2_ite_neg h2] at heq; omega
        · exact Fin.ext (by omega)
      · simp only [hi, dite_false] at heq
        by_cases hj1 : j1.val < N <;> by_cases hj2 : j2.val < N
        · simp only [hj1, hj2, dite_true] at heq
          exact Fin.ext (by omega)
        · simp only [hj1, hj2, dite_true, dite_false] at heq; omega
        · simp only [hj1, hj2, dite_true, dite_false] at heq; omega
        · exact Fin.ext (by omega)

/-- **Theorem 1 (`kStable_mono`)**:
    If `P` on `N` agents admits no `k`-stable matching, then `addGlobalLoser P` on `N + 1` agents
    admits no `k`-stable matching either. -/
theorem kStable_mono {N k : Nat} (P : PrefProfile N) (hno : ¬ admitsKStable P k) :
    ¬ admitsKStable (addGlobalLoser P) k := by
  intro ⟨M, hM⟩
  let M' : Matching N := {
    partner := fun i =>
      let x := M.partner ⟨i.val, by omega⟩
      if hx : x.val < N then ⟨x.val, hx⟩ else i
    involution := fun i => by
      dsimp only
      have hinv := M.involution ⟨i.val, by omega⟩
      by_cases hx : (M.partner ⟨i.val, by omega⟩).val < N
      · rw [p2_dite_pos hx]
        have heq : (⟨(M.partner ⟨i.val, by omega⟩).val, by omega⟩ : Fin (N + 1)) = M.partner ⟨i.val, by omega⟩ :=
          Fin.ext rfl
        rw [heq, hinv, p2_dite_pos i.isLt]
      · rw [p2_dite_neg hx, p2_dite_neg hx]
  }
  have hnot : ¬ isKStable P M' k := fun h => hno ⟨M', h⟩
  apply Classical.byContradiction
  intro _
  have hex : ∃ i j : Fin N, isKBlockingPair P M' k i j := by
    apply Classical.byContradiction
    intro hnone
    apply hnot
    intro i j hbp
    exact hnone ⟨i, j, hbp⟩
  obtain ⟨i, j, hij, hM'ij, hrank1, hrank2⟩ := hex
  let iL : Fin (N + 1) := ⟨i.val, by omega⟩
  let jL : Fin (N + 1) := ⟨j.val, by omega⟩
  have hijL : iL ≠ jL := fun h => hij (Fin.ext (congrArg (Fin.val : Fin (N + 1) → Nat) h))
  have hMijL : M.partner iL ≠ jL := fun h => by
    apply hM'ij
    dsimp only [M', iL] at h ⊢
    have hval : (M.partner ⟨i.val, by omega⟩).val = j.val :=
      congrArg (Fin.val : Fin (N + 1) → Nat) h
    have hjN : (M.partner ⟨i.val, by omega⟩).val < N := by omega
    rw [p2_dite_pos hjN]
    exact Fin.ext hval
  have hrank_eq : ∀ u v : Fin N, u ≠ v →
      (addGlobalLoser P).rank ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ = P.rank u v := fun u v huv => by
    have hu : u.val ≠ v.val := fun h => huv (Fin.ext h)
    simp [addGlobalLoser, u.isLt, v.isLt, hu]
  have hpartner_le : ∀ u : Fin N,
      P.rank u (M'.partner u) ≤ (addGlobalLoser P).rank ⟨u.val, by omega⟩ (M.partner ⟨u.val, by omega⟩) := by
    intro u
    dsimp only [M', addGlobalLoser]
    rw [p2_dite_pos u.isLt]
    split
    · split
      · rename_i hx hu
        have heq : (⟨(M.partner ⟨u.val, by omega⟩).val, hx⟩ : Fin N) = u := Fin.ext hu.symm
        rw [heq, P.valid.1 u]
        omega
      · exact Nat.le_refl _
    · rw [P.valid.1 u]
      exact Nat.le_refl _
  have hbp1 : (addGlobalLoser P).rank iL jL + k ≤ (addGlobalLoser P).rank iL (M.partner iL) := by
    rw [hrank_eq i j hij]
    exact Nat.le_trans hrank1 (hpartner_le i)
  have hbp2 : (addGlobalLoser P).rank jL iL + k ≤ (addGlobalLoser P).rank jL (M.partner jL) := by
    rw [hrank_eq j i hij.symm]
    exact Nat.le_trans hrank2 (hpartner_le j)
  exact hM iL jL ⟨hijL, hMijL, hbp1, hbp2⟩

/-- Corollary of Theorem 1: if some profile on `N` agents fails `k`-stability,
    then not all profiles on `N + 1` agents admit `k`-stable matchings. -/
theorem not_allProfiles_mono {N k : Nat} (hno : ¬ allProfilesAdmitKStable N k) :
    ¬ allProfilesAdmitKStable (N + 1) k := by
  intro hall
  apply hno
  intro P
  apply Classical.byContradiction
  intro hp
  exact kStable_mono P hp (hall (addGlobalLoser P))

/-! ### 3. Theorem 2: Explicit `ℤ_{2k} ⊔ C_3` Lower-Bound Family (`N = 2k + 3`, `k ≥ 2`) -/

private theorem mod_diff_nz {m a b : Nat} (ha : a < m) (hb : b < m) (hne : a ≠ b) :
    (b + m - a) % m ≠ 0 ∧ (b + m - a) % m < m := by
  have hm : 0 < m := by omega
  refine ⟨?_, Nat.mod_lt _ hm⟩
  by_cases hle : a ≤ b
  · have heq : b + m - a = (b - a) + 1 * m := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlt : b < a := by omega
    have heq : (b + m - a) % m = b + m - a := Nat.mod_eq_of_lt (by omega)
    rw [heq]
    omega

private theorem mod_diff_inj {m a b1 b2 : Nat} (ha : a < m) (hb1 : b1 < m) (hb2 : b2 < m)
    (heq : (b1 + m - a) % m = (b2 + m - a) % m) : b1 = b2 := by
  have hm : 0 < m := by omega
  have hnorm : ∀ b, b < m → (b + m - a) % m = if a ≤ b then b - a else b + m - a := fun b hb => by
    by_cases h : a ≤ b
    · simp only [h, ite_true]
      have : b + m - a = (b - a) + 1 * m := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [h, ite_false]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hnorm b1 hb1, hnorm b2 hb2] at heq
  by_cases h1 : a ≤ b1 <;> by_cases h2 : a ≤ b2 <;> simp [h1, h2] at heq <;> omega

private theorem mod_diff_symm {k u v d : Nat} (hu : u < 2 * k) (hv : v < 2 * k)
    (hd : (v + 2 * k - u) % (2 * k) = d) (hd0 : 1 ≤ d) :
    (u + 2 * k - v) % (2 * k) = 2 * k - d := by
  by_cases huv : u ≤ v
  · have hd_eq : d = v - u := by
      have : v + 2 * k - u = (v - u) + 1 * (2 * k) := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hd
      exact hd.symm
    have heq : u + 2 * k - v = 2 * k - d := by omega
    rw [heq, Nat.mod_eq_of_lt (by omega)]
  · have hd_eq : d = v + 2 * k - u := by
      rw [Nat.mod_eq_of_lt (by omega)] at hd
      exact hd.symm
    have hlt : v < u := by omega
    have h1 : u + 2 * k - v = (u - v) + 1 * (2 * k) := by omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Explicit `1`-indexed strict rank function for the `ℤ_{2k} ⊔ C_3` family on `N = 2k + 3` agents. -/
def z2kC3Rank (k : Nat) (i j : Fin (2 * k + 3)) : Nat :=
  if i.val = j.val then 2 * k + 3
  else if i.val < 2 * k then
    if j.val < 2 * k then
      let d := (j.val + 2 * k - i.val) % (2 * k)
      if d = k then 1
      else if d < k then d + 1
      else d + 3
    else
      j.val - k + 1
  else
    if 2 * k ≤ j.val then
      let ri := i.val - 2 * k
      let rj := j.val - 2 * k
      if rj = (ri + 1) % 3 then 1 else k + 1
    else
      if j.val < k - 1 then j.val + 2 else j.val + 3

theorem z2kC3Rank_valid (k : Nat) (hk : 2 ≤ k) : IsValidPref (z2kC3Rank k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; simp [z2kC3Rank]
  · intro i j hne
    have hval : i.val ≠ j.val := fun h => hne (Fin.ext h).symm
    unfold z2kC3Rank
    simp only [hval, ite_false]
    by_cases hi : i.val < 2 * k
    · simp only [hi, ite_true]
      by_cases hj : j.val < 2 * k
      · simp only [hj, ite_true]
        have hd := mod_diff_nz hi hj hval
        split
        · omega
        · split <;> omega
      · simp only [hj, ite_false]
        have hjlt := j.isLt
        omega
    · simp only [hi, ite_false]
      by_cases hj : 2 * k ≤ j.val
      · simp only [hj, ite_true]
        split <;> omega
      · simp only [hj, ite_false]
        split <;> omega
  · intro i j1 j2 heq
    unfold z2kC3Rank at heq
    have hrange_lt : ∀ x y : Fin (2 * k + 3), x.val ≠ y.val → z2kC3Rank k x y ≤ 2 * k + 2 := fun x y hxy => by
      unfold z2kC3Rank
      rw [p2_ite_neg hxy]
      by_cases hx : x.val < 2 * k <;> by_cases hy : y.val < 2 * k
      · rw [p2_ite_pos hx, p2_ite_pos hy]; have hd := mod_diff_nz hx hy hxy; dsimp only
        split <;> first | omega | (split <;> omega)
      · rw [p2_ite_pos hx, p2_ite_neg hy]; have := y.isLt; omega
      · rw [p2_ite_neg hx, p2_ite_neg (show ¬ 2 * k ≤ y.val by omega)]; split <;> omega
      · rw [p2_ite_neg hx, p2_ite_pos (show 2 * k ≤ y.val by omega)]; dsimp only; split <;> omega
    by_cases h1 : i.val = j1.val <;> by_cases h2 : i.val = j2.val
    · exact Fin.ext (by omega)
    · exfalso
      have hb2 := hrange_lt i j2 h2
      unfold z2kC3Rank at hb2
      rw [p2_ite_pos h1, p2_ite_neg h2] at heq
      rw [p2_ite_neg h2] at hb2
      omega
    · exfalso
      have hb1 := hrange_lt i j1 h1
      unfold z2kC3Rank at hb1
      rw [p2_ite_neg h1, p2_ite_pos h2] at heq
      rw [p2_ite_neg h1] at hb1
      omega
    · rw [p2_ite_neg h1, p2_ite_neg h2] at heq
      by_cases hi : i.val < 2 * k
      · rw [p2_ite_pos hi, p2_ite_pos hi] at heq
        by_cases hj1 : j1.val < 2 * k <;> by_cases hj2 : j2.val < 2 * k
        · rw [p2_ite_pos hj1, p2_ite_pos hj2] at heq
          have hd1 := mod_diff_nz hi hj1 h1
          have hd2 := mod_diff_nz hi hj2 h2
          dsimp only at heq
          have hd_eq : (j1.val + 2 * k - i.val) % (2 * k) = (j2.val + 2 * k - i.val) % (2 * k) := by
            by_cases ha1 : (j1.val + 2 * k - i.val) % (2 * k) = k <;>
            by_cases ha2 : (j2.val + 2 * k - i.val) % (2 * k) = k
            · omega
            · rw [p2_ite_pos ha1, p2_ite_neg ha2] at heq; split at heq <;> omega
            · rw [p2_ite_neg ha1, p2_ite_pos ha2] at heq; split at heq <;> omega
            · rw [p2_ite_neg ha1, p2_ite_neg ha2] at heq
              split at heq <;> split at heq <;> omega
          exact Fin.ext (mod_diff_inj hi hj1 hj2 hd_eq)
        · rw [p2_ite_pos hj1, p2_ite_neg hj2] at heq
          have hd1 := mod_diff_nz hi hj1 h1
          have := j2.isLt
          dsimp only at heq
          split at heq
          · omega
          · split at heq <;> omega
        · rw [p2_ite_neg hj1, p2_ite_pos hj2] at heq
          have hd2 := mod_diff_nz hi hj2 h2
          have := j1.isLt
          dsimp only at heq
          split at heq
          · omega
          · split at heq <;> omega
        · rw [p2_ite_neg hj1, p2_ite_neg hj2] at heq
          exact Fin.ext (by omega)
      · rw [p2_ite_neg hi, p2_ite_neg hi] at heq
        have hi_lt := i.isLt
        by_cases hj1 : 2 * k ≤ j1.val <;> by_cases hj2 : 2 * k ≤ j2.val
        · rw [p2_ite_pos hj1, p2_ite_pos hj2] at heq
          have hj1_lt := j1.isLt
          have hj2_lt := j2.isLt
          dsimp only at heq
          have hi3 : i.val - 2 * k = 0 ∨ i.val - 2 * k = 1 ∨ i.val - 2 * k = 2 := by omega
          have h13 : j1.val - 2 * k = 0 ∨ j1.val - 2 * k = 1 ∨ j1.val - 2 * k = 2 := by omega
          have h23 : j2.val - 2 * k = 0 ∨ j2.val - 2 * k = 1 ∨ j2.val - 2 * k = 2 := by omega
          rcases hi3 with hri | hri | hri <;>
          rcases h13 with hr1 | hr1 | hr1 <;>
          rcases h23 with hr2 | hr2 | hr2 <;>
          simp [hri, hr1, hr2] at heq <;>
          exact Fin.ext (by omega)
        · rw [p2_ite_pos hj1, p2_ite_neg hj2] at heq
          dsimp only at heq
          split at heq <;> split at heq <;> omega
        · rw [p2_ite_neg hj1, p2_ite_pos hj2] at heq
          dsimp only at heq
          split at heq <;> split at heq <;> omega
        · rw [p2_ite_neg hj1, p2_ite_neg hj2] at heq
          split at heq <;> split at heq <;> exact Fin.ext (by omega)

/-- The explicit `(2k+3)`-agent strict preference profile `ℤ_{2k} ⊔ C_3` for `k ≥ 2`. -/
def z2kC3Profile (k : Nat) (hk : 2 ≤ k) : PrefProfile (2 * k + 3) where
  rank := z2kC3Rank k
  valid := z2kC3Rank_valid k hk

private theorem z2kC3_antipodal_rank {k : Nat} (hk : 2 ≤ k) (u : Nat) (hu : u < k) :
    z2kC3Rank k ⟨u, by omega⟩ ⟨u + k, by omega⟩ = 1 ∧
    z2kC3Rank k ⟨u + k, by omega⟩ ⟨u, by omega⟩ = 1 := by
  have hne1 : u ≠ u + k := by omega
  have hne2 : u + k ≠ u := by omega
  have hm1 : (u + k + 2 * k - u) % (2 * k) = k := by
    have : u + k + 2 * k - u = k + 1 * (2 * k) := by omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hm2 : (u + 2 * k - (u + k)) % (2 * k) = k := by
    have : u + 2 * k - (u + k) = k := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  constructor
  · unfold z2kC3Rank; dsimp only
    rw [p2_ite_neg hne1, p2_ite_pos (show u < 2 * k by omega), p2_ite_pos (show u + k < 2 * k by omega)]
    rw [p2_ite_pos hm1]
  · unfold z2kC3Rank; dsimp only
    rw [p2_ite_neg hne2, p2_ite_pos (show u + k < 2 * k by omega), p2_ite_pos (show u < 2 * k by omega)]
    rw [p2_ite_pos hm2]

private theorem z2kC3_happy_in_A {k : Nat} (_hk : 2 ≤ k) {x y : Fin (2 * k + 3)}
    (hx : x.val < 2 * k) (hle : z2kC3Rank k x y ≤ k) :
    y.val < 2 * k ∧ x ≠ y ∧
    1 ≤ (y.val + 2 * k - x.val) % (2 * k) ∧
    (y.val + 2 * k - x.val) % (2 * k) ≤ k := by
  have hne : x.val ≠ y.val := fun heq => by
    have : z2kC3Rank k x y = 2 * k + 3 := by unfold z2kC3Rank; simp [heq]
    omega
  have hy : y.val < 2 * k := by
    apply Classical.byContradiction
    intro hnot
    have hge : z2kC3Rank k x y = y.val - k + 1 := by
      unfold z2kC3Rank; simp [hne, hx, hnot]
    omega
  have hne' : x ≠ y := fun h => hne (congrArg Fin.val h)
  have hnz := mod_diff_nz hx hy hne
  have hr : z2kC3Rank k x y =
      let d := (y.val + 2 * k - x.val) % (2 * k)
      if d = k then 1 else if d < k then d + 1 else d + 3 := by
    unfold z2kC3Rank; simp [hne, hx, hy]
  rw [hr] at hle
  dsimp only at hle
  refine ⟨hy, hne', by omega, ?_⟩
  split at hle
  · omega
  · split at hle <;> omega

private theorem z2kC3_mutual_happy_antipodal {k : Nat} (hk : 2 ≤ k) {x y : Fin (2 * k + 3)}
    (hx : x.val < 2 * k) (h1 : z2kC3Rank k x y ≤ k) (h2 : z2kC3Rank k y x ≤ k) :
    (y.val + 2 * k - x.val) % (2 * k) = k ∧ y.val % k = x.val % k := by
  obtain ⟨hy, _, hdpos, hdle⟩ := z2kC3_happy_in_A hk hx h1
  obtain ⟨_, hne', _, _⟩ := z2kC3_happy_in_A hk hy h2
  have hxy : x.val ≠ y.val := fun h => hne' (Fin.ext h).symm
  have hd_eq : (y.val + 2 * k - x.val) % (2 * k) = k := by
    by_cases hdk : (y.val + 2 * k - x.val) % (2 * k) = k
    · exact hdk
    · exfalso
      have hs := mod_diff_symm hx hy rfl hdpos
      have hy_r : z2kC3Rank k y x =
          let d2 := (x.val + 2 * k - y.val) % (2 * k)
          if d2 = k then 1 else if d2 < k then d2 + 1 else d2 + 3 := by
        unfold z2kC3Rank; simp [hxy.symm, hy, hx]
      rw [hy_r] at h2
      dsimp only at h2
      rw [hs] at h2
      split at h2
      · omega
      · split at h2 <;> omega
  refine ⟨hd_eq, ?_⟩
  by_cases hle_xy : x.val ≤ y.val
  · have : y.val + 2 * k - x.val = (y.val - x.val) + 1 * (2 * k) := by omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hd_eq
    have hyx : y.val = x.val + k := by omega
    rw [hyx, Nat.add_mod_right]
  · have : y.val + 2 * k - x.val < 2 * k := by omega
    rw [Nat.mod_eq_of_lt this] at hd_eq
    have hxy' : x.val = y.val + k := by omega
    rw [hxy', Nat.add_mod_right]

/-- **Theorem 2 (`z2k_c3_lower_bound`)**:
    For every `k ≥ 2`, the explicit `(2k+3)`-agent strict preference profile `z2kC3Profile k hk`
    admits NO `k`-stable matching. Consequently, `K(2k + 3) ≥ k + 1`. -/
theorem z2k_c3_lower_bound (k : Nat) (hk : 2 ≤ k) :
    ¬ admitsKStable (z2kC3Profile k hk) k := by
  intro ⟨M, hM⟩
  let N := 2 * k + 3
  -- 1. Every antipodal pair {u, u+k} has at least one endpoint with partner rank ≤ k
  have hpair_happy : ∀ u : Fin k,
      ∃ z : Fin (2 * k), z.val % k = u.val ∧
        (z2kC3Profile k hk).rank ⟨z.val, by omega⟩ (M.partner ⟨z.val, by omega⟩) ≤ k := by
    intro u
    let xu : Fin N := ⟨u.val, by omega⟩
    let yu : Fin N := ⟨u.val + k, by omega⟩
    have hanti := z2kC3_antipodal_rank hk u.val u.isLt
    have hne_xy : xu ≠ yu := fun h => by
      have := congrArg Fin.val h; dsimp [xu, yu] at this; omega
    by_cases hMxy : M.partner xu = yu
    · refine ⟨⟨u.val, by omega⟩, Nat.mod_eq_of_lt u.isLt, ?_⟩
      change z2kC3Rank k xu (M.partner xu) ≤ k
      rw [hMxy]
      dsimp only [xu, yu]
      rw [hanti.1]
      omega
    · have hnbp := hM xu yu
      by_cases hx_le : (z2kC3Profile k hk).rank xu (M.partner xu) ≤ k
      · exact ⟨⟨u.val, by omega⟩, Nat.mod_eq_of_lt u.isLt, hx_le⟩
      · have hy_le : (z2kC3Profile k hk).rank yu (M.partner yu) ≤ k := by
          apply Classical.byContradiction
          intro hnot
          apply hnbp
          refine ⟨hne_xy, hMxy, ?_, ?_⟩
          · change z2kC3Rank k xu yu + k ≤ z2kC3Rank k xu (M.partner xu)
            have hx_gt : k < z2kC3Rank k xu (M.partner xu) := Nat.lt_of_not_le hx_le
            rw [hanti.1]; omega
          · change z2kC3Rank k yu xu + k ≤ z2kC3Rank k yu (M.partner yu)
            have hy_gt : k < z2kC3Rank k yu (M.partner yu) := Nat.lt_of_not_le hnot
            rw [hanti.2]; omega
        refine ⟨⟨u.val + k, by omega⟩, ?_, hy_le⟩
        dsimp only
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
  -- Choose one happy vertex h u for each u : Fin k
  let h : Fin k → Fin (2 * k) := fun u => Classical.choose (hpair_happy u)
  have hh_spec : ∀ u : Fin k, (h u).val % k = u.val ∧
      z2kC3Rank k ⟨(h u).val, by omega⟩ (M.partner ⟨(h u).val, by omega⟩) ≤ k :=
    fun u => Classical.choose_spec (hpair_happy u)
  have hh_mate : ∀ u : Fin k, (M.partner ⟨(h u).val, by omega⟩).val < 2 * k := fun u =>
    (z2kC3_happy_in_A hk (h u).isLt (hh_spec u).2).1
  -- Build injection φ : Fin (2 * k) → Fin (2 * k)
  let φ : Fin (2 * k) → Fin (2 * k) := fun i =>
    if hi : i.val < k then h ⟨i.val, hi⟩
    else ⟨(M.partner ⟨(h ⟨i.val - k, by omega⟩).val, by omega⟩).val, hh_mate ⟨i.val - k, by omega⟩⟩
  have hφ_inj : ∀ a b : Fin (2 * k), φ a = φ b → a = b := by
    intro a b heq
    dsimp only [φ] at heq
    by_cases ha : a.val < k <;> by_cases hb : b.val < k
    · simp only [ha, hb, dite_true] at heq
      have hm1 := (hh_spec ⟨a.val, ha⟩).1
      have hm2 := (hh_spec ⟨b.val, hb⟩).1
      have hval : (h ⟨a.val, ha⟩).val = (h ⟨b.val, hb⟩).val :=
        congrArg (Fin.val : Fin (2 * k) → Nat) heq
      dsimp only at hm1 hm2
      rw [hval, hm2] at hm1
      exact Fin.ext hm1.symm
    · exfalso
      simp only [ha, hb, dite_true, dite_false] at heq
      let u : Fin k := ⟨a.val, ha⟩
      let v : Fin k := ⟨b.val - k, by omega⟩
      have hval : (h u).val = (M.partner ⟨(h v).val, by omega⟩).val :=
        congrArg (Fin.val : Fin (2 * k) → Nat) heq
      have hfin : (⟨(h u).val, by omega⟩ : Fin N) = M.partner ⟨(h v).val, by omega⟩ := Fin.ext hval
      have hu_happy := (hh_spec u).2
      have hv_happy := (hh_spec v).2
      have hinv_v : M.partner ⟨(h u).val, by omega⟩ = ⟨(h v).val, by omega⟩ := by
        rw [hfin, M.involution]
      have hm_u : z2kC3Rank k (M.partner ⟨(h v).val, by omega⟩) ⟨(h v).val, by omega⟩ ≤ k := by
        rw [← hfin, ← hinv_v]; exact hu_happy
      obtain ⟨_, hmod⟩ := z2kC3_mutual_happy_antipodal hk (h v).isLt hv_happy hm_u
      have hmod1 := (hh_spec u).1
      have hmod2 := (hh_spec v).1
      dsimp only at hmod hmod1 hmod2
      rw [← hval, hmod1, hmod2] at hmod
      have huv : u = v := Fin.ext hmod
      have hveq : (h u).val = (h v).val := congrArg (Fin.val : Fin (2 * k) → Nat) (congrArg h huv)
      have hval' : (h v).val = (M.partner ⟨(h v).val, by omega⟩).val := hveq.symm.trans hval
      have hne := (z2kC3_happy_in_A hk (h v).isLt hv_happy).2.1
      exact hne (Fin.ext hval')
    · exfalso
      simp only [ha, hb, dite_true, dite_false] at heq
      let v : Fin k := ⟨a.val - k, by omega⟩
      let u : Fin k := ⟨b.val, hb⟩
      have hval : (M.partner ⟨(h v).val, by omega⟩).val = (h u).val :=
        congrArg (Fin.val : Fin (2 * k) → Nat) heq
      have hfin : (⟨(h u).val, by omega⟩ : Fin N) = M.partner ⟨(h v).val, by omega⟩ := Fin.ext hval.symm
      have hu_happy := (hh_spec u).2
      have hv_happy := (hh_spec v).2
      have hinv_v : M.partner ⟨(h u).val, by omega⟩ = ⟨(h v).val, by omega⟩ := by
        rw [hfin, M.involution]
      have hm_u : z2kC3Rank k (M.partner ⟨(h v).val, by omega⟩) ⟨(h v).val, by omega⟩ ≤ k := by
        rw [← hfin, ← hinv_v]; exact hu_happy
      obtain ⟨_, hmod⟩ := z2kC3_mutual_happy_antipodal hk (h v).isLt hv_happy hm_u
      have hmod1 := (hh_spec u).1
      have hmod2 := (hh_spec v).1
      dsimp only at hmod hmod1 hmod2
      rw [hval, hmod1, hmod2] at hmod
      have huv : u = v := Fin.ext hmod
      have hveq : (h u).val = (h v).val := congrArg (Fin.val : Fin (2 * k) → Nat) (congrArg h huv)
      have hval' : (h v).val = (M.partner ⟨(h v).val, by omega⟩).val := hveq.symm.trans hval.symm
      have hne := (z2kC3_happy_in_A hk (h v).isLt hv_happy).2.1
      exact hne (Fin.ext hval')
    · simp only [ha, hb, dite_false] at heq
      have hfin : M.partner ⟨(h ⟨a.val - k, by omega⟩).val, by omega⟩ =
          M.partner ⟨(h ⟨b.val - k, by omega⟩).val, by omega⟩ :=
        Fin.ext (congrArg (Fin.val : Fin (2 * k) → Nat) heq)
      have hinv := congrArg M.partner hfin
      rw [M.involution, M.involution] at hinv
      have hval : (h ⟨a.val - k, by omega⟩).val = (h ⟨b.val - k, by omega⟩).val :=
        congrArg (Fin.val : Fin N → Nat) hinv
      have hm1 := (hh_spec ⟨a.val - k, by omega⟩).1
      have hm2 := (hh_spec ⟨b.val - k, by omega⟩).1
      dsimp only at hm1 hm2
      rw [hval, hm2] at hm1
      exact Fin.ext (by omega)
  -- Surjectivity of φ forces every A-vertex to be matched inside A
  have hA_closed : ∀ z : Fin N, z.val < 2 * k → (M.partner z).val < 2 * k := fun z hz => by
    obtain ⟨a, ha⟩ := fin_inj_surj φ hφ_inj ⟨z.val, hz⟩
    dsimp only [φ] at ha
    by_cases hak : a.val < k
    · simp only [hak, dite_true] at ha
      have heqz : z = ⟨(h ⟨a.val, hak⟩).val, by omega⟩ := Fin.ext (congrArg Fin.val ha).symm
      rw [heqz]
      exact hh_mate ⟨a.val, hak⟩
    · simp only [hak, dite_false] at ha
      have heqz : z = M.partner ⟨(h ⟨a.val - k, by omega⟩).val, by omega⟩ :=
        Fin.ext (congrArg Fin.val ha).symm
      rw [heqz, M.involution]
      exact (h ⟨a.val - k, by omega⟩).isLt
  -- Hence every C-vertex maps into C
  have hC_closed : ∀ c : Fin N, 2 * k ≤ c.val → 2 * k ≤ (M.partner c).val := fun c hc => by
    apply Classical.byContradiction
    intro hnot
    have hlt : (M.partner c).val < 2 * k := by omega
    have h1 := hA_closed (M.partner c) hlt
    rw [M.involution] at h1
    omega
  -- Check the 4 involutions on C = {2k, 2k+1, 2k+2}
  let c0 : Fin N := ⟨2 * k, by omega⟩
  let c1 : Fin N := ⟨2 * k + 1, by omega⟩
  let c2 : Fin N := ⟨2 * k + 2, by omega⟩
  have hC_cases : ∀ c : Fin N, 2 * k ≤ c.val → c = c0 ∨ c = c1 ∨ c = c2 := fun c hc => by
    have hclt := c.isLt
    have hcases : c.val = 2 * k ∨ c.val = 2 * k + 1 ∨ c.val = 2 * k + 2 := by omega
    rcases hcases with h0 | h1 | h2
    · left; exact Fin.ext h0
    · right; left; exact Fin.ext h1
    · right; right; exact Fin.ext h2
  have hr01 : z2kC3Rank k c0 c1 = 1 := by
    unfold z2kC3Rank; dsimp only [c0, c1]
    rw [p2_ite_neg (by omega), p2_ite_neg (by omega), p2_ite_pos (by omega), p2_ite_pos (by omega)]
  have hr10 : z2kC3Rank k c1 c0 = k + 1 := by
    unfold z2kC3Rank; dsimp only [c0, c1]
    rw [p2_ite_neg (by omega), p2_ite_neg (by omega), p2_ite_pos (by omega), p2_ite_neg (by omega)]
  have hr12 : z2kC3Rank k c1 c2 = 1 := by
    unfold z2kC3Rank; dsimp only [c1, c2]
    rw [p2_ite_neg (by omega), p2_ite_neg (by omega), p2_ite_pos (by omega), p2_ite_pos (by omega)]
  have hr21 : z2kC3Rank k c2 c1 = k + 1 := by
    unfold z2kC3Rank; dsimp only [c1, c2]
    rw [p2_ite_neg (by omega), p2_ite_neg (by omega), p2_ite_pos (by omega), p2_ite_neg (by omega)]
  have hr20 : z2kC3Rank k c2 c0 = 1 := by
    unfold z2kC3Rank; dsimp only [c0, c2]
    rw [p2_ite_neg (by omega), p2_ite_neg (by omega), p2_ite_pos (by omega), p2_ite_pos (by omega)]
  have hr02 : z2kC3Rank k c0 c2 = k + 1 := by
    unfold z2kC3Rank; dsimp only [c0, c2]
    rw [p2_ite_neg (by omega), p2_ite_neg (by omega), p2_ite_pos (by omega), p2_ite_neg (by omega)]
  have h00 : z2kC3Rank k c0 c0 = 2 * k + 3 := by unfold z2kC3Rank; simp [c0]
  have h11 : z2kC3Rank k c1 c1 = 2 * k + 3 := by unfold z2kC3Rank; simp [c1]
  have h22 : z2kC3Rank k c2 c2 = 2 * k + 3 := by unfold z2kC3Rank; simp [c2]
  have hne01 : c0 ≠ c1 := fun h => by have := congrArg (Fin.val : Fin N → Nat) h; dsimp [c0, c1] at this; omega
  have hne12 : c1 ≠ c2 := fun h => by have := congrArg (Fin.val : Fin N → Nat) h; dsimp [c1, c2] at this; omega
  have hne20 : c2 ≠ c0 := fun h => by have := congrArg (Fin.val : Fin N → Nat) h; dsimp [c2, c0] at this; omega
  rcases hC_cases (M.partner c0) (hC_closed c0 (by dsimp [c0]; omega)) with hm0 | hm0 | hm0
  · rcases hC_cases (M.partner c1) (hC_closed c1 (by dsimp [c1]; omega)) with hm1 | hm1 | hm1
    · have := congrArg M.partner hm1; rw [M.involution, hm0] at this; exact hne01 this.symm
    · -- c0 single, c1 single -> (c0, c1) k-blocks
      apply hM c0 c1
      refine ⟨hne01, by rw [hm0]; exact hne01, ?_, ?_⟩
      · change z2kC3Rank k c0 c1 + k ≤ z2kC3Rank k c0 (M.partner c0)
        rw [hm0, hr01, h00]; omega
      · change z2kC3Rank k c1 c0 + k ≤ z2kC3Rank k c1 (M.partner c1)
        rw [hm1, hr10, h11]; omega
    · -- c0 single, M c1 = c2 -> (c2, c0) k-blocks
      have hm2 : M.partner c2 = c1 := by rw [← hm1, M.involution]
      apply hM c2 c0
      refine ⟨hne20, by rw [hm2]; exact hne01.symm, ?_, ?_⟩
      · change z2kC3Rank k c2 c0 + k ≤ z2kC3Rank k c2 (M.partner c2)
        rw [hm2, hr20, hr21]; omega
      · change z2kC3Rank k c0 c2 + k ≤ z2kC3Rank k c0 (M.partner c0)
        rw [hm0, hr02, h00]; omega
  · -- M c0 = c1 -> M c1 = c0, c2 single -> (c1, c2) k-blocks
    have hm1 : M.partner c1 = c0 := by rw [← hm0, M.involution]
    rcases hC_cases (M.partner c2) (hC_closed c2 (by dsimp [c2]; omega)) with hm2 | hm2 | hm2
    · have := congrArg M.partner hm2; rw [M.involution, hm0] at this; exact hne12 this.symm
    · have := congrArg M.partner hm2; rw [M.involution, hm1] at this; exact hne20 this
    · apply hM c1 c2
      refine ⟨hne12, by rw [hm1]; exact hne20.symm, ?_, ?_⟩
      · change z2kC3Rank k c1 c2 + k ≤ z2kC3Rank k c1 (M.partner c1)
        rw [hm1, hr12, hr10]; omega
      · change z2kC3Rank k c2 c1 + k ≤ z2kC3Rank k c2 (M.partner c2)
        rw [hm2, hr21, h22]; omega
  · -- M c0 = c2 -> M c2 = c0, c1 single -> (c0, c1) k-blocks
    have hm2 : M.partner c2 = c0 := by rw [← hm0, M.involution]
    rcases hC_cases (M.partner c1) (hC_closed c1 (by dsimp [c1]; omega)) with hm1 | hm1 | hm1
    · have := congrArg M.partner hm1; rw [M.involution, hm0] at this; exact hne12 this
    · apply hM c0 c1
      refine ⟨hne01, by rw [hm0]; exact hne12.symm, ?_, ?_⟩
      · change z2kC3Rank k c0 c1 + k ≤ z2kC3Rank k c0 (M.partner c0)
        rw [hm0, hr01, hr02]; omega
      · change z2kC3Rank k c1 c0 + k ≤ z2kC3Rank k c1 (M.partner c1)
        rw [hm1, hr10, h11]; omega
    · have := congrArg M.partner hm1; rw [M.involution, hm2] at this; exact hne01.symm this

/-- Corollary combining Theorems 1 & 2:
    For EVERY `N ≥ 7`, no profile threshold below `⌈N / 2⌉ - 1` works (`K(N) ≥ ⌈N / 2⌉ - 1`). -/
theorem fanelli_moscardelli_lower_bound_all_ge7 :
    ∀ N : Nat, 7 ≤ N → ¬ allProfilesAdmitKStable N (ceilHalf N - 2) := by
  intro N hN
  by_cases hodd : N % 2 = 1
  · let k := (N - 3) / 2
    have hk : 2 ≤ k := by omega
    have hNeq : N = 2 * k + 3 := by omega
    rw [hNeq, show ceilHalf (2 * k + 3) - 2 = k from by unfold ceilHalf; omega]
    intro hall
    exact z2k_c3_lower_bound k hk (hall (z2kC3Profile k hk))
  · let k := (N - 4) / 2
    have hk : 2 ≤ k := by omega
    have hNeq : N = (2 * k + 3) + 1 := by omega
    rw [hNeq, show ceilHalf ((2 * k + 3) + 1) - 2 = k from by unfold ceilHalf; omega]
    apply not_allProfiles_mono
    intro hall
    exact z2k_c3_lower_bound k hk (hall (z2kC3Profile k hk))

end StableRoommates
