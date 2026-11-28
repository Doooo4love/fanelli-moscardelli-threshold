module

public import FanelliMoscardelli.Problem2_Defs
public import FanelliMoscardelli.Problem2_Bounds
public import FanelliMoscardelli.Problem2_Upper_Tutte
public import FanelliMoscardelli.Problem2_Upper

/-!
# Problem 2 Even-N Analytical Case Ia Kill & Case Ib `2t ≥ m - 2` Reduction

Formalizes in Lean 4 core (`Init` only, zero `sorry`, zero `native_decide`) the analytical
Case Ia & Case Ib theorems from `@tan-kernel` (`round2_attack/tan_kernel/PROOF_EVEN_N.md`)
on top of `even_case1_normal_form`:
1. **`even_caseIa_kill`**: Any Case-I normal-form profile with `3 ≤ m` and `u* ∈ U \ {z}`
   satisfying `r_{u*}(z) ≤ 2m - 2` admits an `(m - 1)`-stable matching.
2. **`even_caseIb_2t_ge_m_minus_2`**: In Case Ib normal form (`¬ admitsKStable P' (m - 1)`,
   `3 ≤ m`), every `u0 ∈ U \ {z}` has a unique partner `x0 ∈ U \ {u0, z}` with `r_{u0}(x0) = m`,
   `r_{x0}(u0) ≤ m - 1`, and `Top_{m-1}(x0) ∩ U = {u0}`, unconditionally forcing `m - 2 ≤ 2 * t`
   (closing `t = 0` for all `m ≥ 3` and `t = 1` for all `m ≥ 5`).
3. **`even_case1_ib_normal_form`**: Strengthens `even_case1_normal_form` for all `3 ≤ m` to
   include `m - 2 ≤ 2 * t` and `∀ u ∈ U \ {z}, P'.rank u z = 2 * m - 1`.
-/

@[expose] public section

namespace StableRoommates

theorem isKBlockingPair_symm {N : Nat} (P : PrefProfile N) (M : Matching N)
    (k : Nat) {a b : Fin N} (h : isKBlockingPair P M k a b) :
    isKBlockingPair P M k b a := by
  refine ⟨h.1.symm, fun heq => h.2.1 ?_, h.2.2.2, h.2.2.1⟩
  rw [← heq, M.involution]

theorem nodup_map_inj_on {α β : Type} (f : α → β) :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    have hnd' := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj_on f hnd'.2 (fun a ha b hb =>
      hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    intro hm
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    have heq := hinj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hfy
    exact hnd'.1 (heq ▸ hy)

/-- Pair consecutive elements of an even-length `List α`: `[a, b, c, d] ↦ [(a, b), (c, d)]`. -/
def adjPairs {α : Type} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: adjPairs rest

theorem pairsVerts_adjPairs {n : Nat} :
    ∀ l : List (Fin n), l.length % 2 = 0 → pairsVerts (adjPairs l) = l
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: rest, h => by
    have hrest : rest.length % 2 = 0 := by simp at h; omega
    simp [adjPairs, pairsVerts, pairsVerts_adjPairs rest hrest]

theorem pairPartner_cons_mem {n : Nat} :
    ∀ (ps : List (Fin n × Fin n)) (x : Fin n),
      (pairsVerts ps).Nodup → x ∈ pairsVerts ps →
      pairPartner ps x ∈ pairsVerts ps ∧
      pairPartner ps (pairPartner ps x) = x ∧
      pairPartner ps x ≠ x ∧
      ((x, pairPartner ps x) ∈ ps ∨ (pairPartner ps x, x) ∈ ps)
  | [], x, _, hx => by cases hx
  | p :: rest, x, hnd, hx => by
    simp only [pairsVerts, List.nodup_cons, List.mem_cons] at hnd hx
    have hp_ne : p.1 ≠ p.2 := fun h => hnd.1 (Or.inl h)
    have hp1_rest : p.1 ∉ pairsVerts rest := fun h => hnd.1 (Or.inr h)
    have hp2_rest : p.2 ∉ pairsVerts rest := hnd.2.1
    rcases hx with heq | heq | hx
    · rw [heq]
      simp only [pairPartner, ite_true]
      exact ⟨by simp [pairsVerts], by simp [hp_ne.symm], hp_ne.symm, Or.inl List.mem_cons_self⟩
    · rw [heq]
      simp only [pairPartner, hp_ne.symm, ite_true, ite_false]
      exact ⟨by simp [pairsVerts], by simp, hp_ne, Or.inr List.mem_cons_self⟩
    · have hxa : x ≠ p.1 := fun h => hp1_rest (h ▸ hx)
      have hxb : x ≠ p.2 := fun h => hp2_rest (h ▸ hx)
      have ih := pairPartner_cons_mem rest x hnd.2.2 hx
      have hpx_rest : pairPartner rest x ∈ pairsVerts rest := ih.1
      have hpxa : pairPartner rest x ≠ p.1 := fun h => hp1_rest (h ▸ hpx_rest)
      have hpxb : pairPartner rest x ≠ p.2 := fun h => hp2_rest (h ▸ hpx_rest)
      simp only [pairPartner, hxa, hxb, ite_false]
      refine ⟨?_, ?_, ih.2.2.1, ?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpx_rest)
      · simp only [hpxa, hpxb, ite_false]
        exact ih.2.1
      · rcases ih.2.2.2 with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr (List.mem_cons_of_mem _ h2)

/-- Build a `Matching N` from an even-length `Nodup` list of vertices `l` by pairing
    consecutive elements via `adjPairs l` (leaving elements outside `l` fixed). -/
def matchingOfList {N : Nat} (l : List (Fin N)) (hnd : l.Nodup)
    (heven : l.length % 2 = 0) : Matching N where
  partner := pairPartner (adjPairs l)
  involution x := by
    have hpnd : (pairsVerts (adjPairs l)).Nodup := by
      rw [pairsVerts_adjPairs l heven]; exact hnd
    by_cases hx : x ∈ l
    · have hx' : x ∈ pairsVerts (adjPairs l) := by rw [pairsVerts_adjPairs l heven]; exact hx
      exact (pairPartner_cons_mem (adjPairs l) x hpnd hx').2.1
    · have hx' : x ∉ pairsVerts (adjPairs l) := by rw [pairsVerts_adjPairs l heven]; exact hx
      rw [pairPartner_not_mem (adjPairs l) x hx', pairPartner_not_mem (adjPairs l) x hx']

theorem matchingOfList_spec {N : Nat} (l : List (Fin N)) (hnd : l.Nodup)
    (heven : l.length % 2 = 0) (x : Fin N) :
    (x ∈ l → (matchingOfList l hnd heven).partner x ∈ l ∧
      (matchingOfList l hnd heven).partner x ≠ x) ∧
    (x ∉ l → (matchingOfList l hnd heven).partner x = x) := by
  have hpnd : (pairsVerts (adjPairs l)).Nodup := by
    rw [pairsVerts_adjPairs l heven]; exact hnd
  constructor
  · intro hx
    have hx' : x ∈ pairsVerts (adjPairs l) := by rw [pairsVerts_adjPairs l heven]; exact hx
    have hspec := pairPartner_cons_mem (adjPairs l) x hpnd hx'
    have hmem : pairPartner (adjPairs l) x ∈ l := by
      have h1 := hspec.1
      rw [pairsVerts_adjPairs l heven] at h1
      exact h1
    exact ⟨hmem, hspec.2.2.1⟩
  · intro hx
    have hx' : x ∉ pairsVerts (adjPairs l) := by rw [pairsVerts_adjPairs l heven]; exact hx
    exact pairPartner_not_mem (adjPairs l) x hx'

theorem matchingOfList_head_pair {N : Nat} (a b : Fin N) (rest : List (Fin N))
    (hnd : (a :: b :: rest).Nodup) (heven : (a :: b :: rest).length % 2 = 0) :
    (matchingOfList (a :: b :: rest) hnd heven).partner a = b ∧
    (matchingOfList (a :: b :: rest) hnd heven).partner b = a := by
  have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (by rw [h]; exact List.mem_cons_self)
  dsimp only [matchingOfList, adjPairs, pairPartner]
  constructor
  · simp
  · simp [hab.symm]

theorem matchingOfList_pair2 {N : Nat} (a b c d : Fin N) (rest : List (Fin N))
    (hnd : (a :: b :: c :: d :: rest).Nodup) (heven : (a :: b :: c :: d :: rest).length % 2 = 0) :
    (matchingOfList (a :: b :: c :: d :: rest) hnd heven).partner c = d ∧
    (matchingOfList (a :: b :: c :: d :: rest) hnd heven).partner d = c := by
  have hnd1 := List.nodup_cons.mp hnd
  have hnd2 := List.nodup_cons.mp hnd1.2
  have hca : c ≠ a := fun h => hnd1.1 (by rw [h]; simp)
  have hcb : c ≠ b := fun h => hnd2.1 (by rw [h]; simp)
  have hda : d ≠ a := fun h => hnd1.1 (by rw [h]; simp)
  have hdb : d ≠ b := fun h => hnd2.1 (by rw [h]; simp)
  have hnd3 := List.nodup_cons.mp hnd2.2
  have hcd : c ≠ d := fun h => hnd3.1 (List.mem_cons.mpr (Or.inl h))
  dsimp only [matchingOfList, adjPairs, pairPartner]
  constructor
  · simp [hca, hcb]
  · simp [hda, hdb, hcd.symm]

def pfxFn {m t : Nat} (_ht : t ≤ m - 1) (rem : List (Fin (2 * m)))
    (hrem_nd : rem.Nodup) (hrem_even : rem.length % 2 = 0)
    (x : Fin (2 * m)) : Fin (2 * m) :=
  if hx : x.val < 2 * t then
    if x.val % 2 = 0 then ⟨x.val + 1, by omega⟩ else ⟨x.val - 1, by omega⟩
  else
    (matchingOfList rem hrem_nd hrem_even).partner x

/-- Combine `M_1 = {(0,1), ..., (2t-2, 2t-1)}` with a list pairing `M_rem` on `rem ⊆ [2t, 2m)`. -/
def combineWithPrefix {m t : Nat} (ht : t ≤ m - 1) (rem : List (Fin (2 * m)))
    (hrem_nd : rem.Nodup) (hrem_even : rem.length % 2 = 0)
    (hrem_ge : ∀ x ∈ rem, 2 * t ≤ x.val) : Matching (2 * m) where
  partner := pfxFn ht rem hrem_nd hrem_even
  involution := fun x => by
    by_cases hx : x.val < 2 * t
    · by_cases hev : x.val % 2 = 0
      · have h1 : pfxFn ht rem hrem_nd hrem_even x = ⟨x.val + 1, by omega⟩ := by
          simp [pfxFn, hx, hev]
        have hlt : (⟨x.val + 1, by omega⟩ : Fin (2 * m)).val < 2 * t := by simp; omega
        have hodd : ¬ (⟨x.val + 1, by omega⟩ : Fin (2 * m)).val % 2 = 0 := by simp; omega
        have h2 : pfxFn ht rem hrem_nd hrem_even ⟨x.val + 1, by omega⟩ = x := by
          simp [pfxFn, hlt, hodd, Fin.ext_iff]
        change pfxFn ht rem hrem_nd hrem_even (pfxFn ht rem hrem_nd hrem_even x) = x
        rw [h1, h2]
      · have h1 : pfxFn ht rem hrem_nd hrem_even x = ⟨x.val - 1, by omega⟩ := by
          simp [pfxFn, hx, hev]
        have hlt : (⟨x.val - 1, by omega⟩ : Fin (2 * m)).val < 2 * t := by simp; omega
        have hev' : (⟨x.val - 1, by omega⟩ : Fin (2 * m)).val % 2 = 0 := by simp; omega
        have h2 : pfxFn ht rem hrem_nd hrem_even ⟨x.val - 1, by omega⟩ = x := by
          simp [pfxFn, hlt, hev', Fin.ext_iff]
          omega
        change pfxFn ht rem hrem_nd hrem_even (pfxFn ht rem hrem_nd hrem_even x) = x
        rw [h1, h2]
    · have h1 : pfxFn ht rem hrem_nd hrem_even x = (matchingOfList rem hrem_nd hrem_even).partner x := by
        simp [pfxFn, hx]
      have hge : ¬ ((matchingOfList rem hrem_nd hrem_even).partner x).val < 2 * t := by
        by_cases hxr : x ∈ rem
        · have hm := ((matchingOfList_spec rem hrem_nd hrem_even x).1 hxr).1
          have := hrem_ge _ hm
          omega
        · have heq := (matchingOfList_spec rem hrem_nd hrem_even x).2 hxr
          rw [heq]
          exact hx
      have h2 : pfxFn ht rem hrem_nd hrem_even ((matchingOfList rem hrem_nd hrem_even).partner x) =
          (matchingOfList rem hrem_nd hrem_even).partner ((matchingOfList rem hrem_nd hrem_even).partner x) := by
        simp [pfxFn, hge]
      change pfxFn ht rem hrem_nd hrem_even (pfxFn ht rem hrem_nd hrem_even x) = x
      rw [h1, h2]
      exact (matchingOfList rem hrem_nd hrem_even).involution x

theorem combineWithPrefix_ge {m t : Nat} (ht : t ≤ m - 1) (rem : List (Fin (2 * m)))
    (hrem_nd : rem.Nodup) (hrem_even : rem.length % 2 = 0)
    (hrem_ge : ∀ x ∈ rem, 2 * t ≤ x.val) (x : Fin (2 * m)) (hx : 2 * t ≤ x.val) :
    (combineWithPrefix ht rem hrem_nd hrem_even hrem_ge).partner x =
      (matchingOfList rem hrem_nd hrem_even).partner x := by
  dsimp only [combineWithPrefix, pfxFn]
  split
  · next hlt => omega
  · rfl

theorem matchingOfList_cons2_eq {N : Nat} (a b : Fin N) (rest : List (Fin N))
    (hnd : (a :: b :: rest).Nodup) (heven : (a :: b :: rest).length % 2 = 0)
    (hnd_rest : rest.Nodup) (heven_rest : rest.length % 2 = 0)
    (v : Fin N) (hv : v ∈ rest) :
    (matchingOfList (a :: b :: rest) hnd heven).partner v =
      (matchingOfList rest hnd_rest heven_rest).partner v := by
  have hnd1 := List.nodup_cons.mp hnd
  have hnd2 := List.nodup_cons.mp hnd1.2
  have hva : v ≠ a := fun h => hnd1.1 (List.mem_cons_of_mem _ (h ▸ hv))
  have hvb : v ≠ b := fun h => hnd2.1 (h ▸ hv)
  dsimp only [matchingOfList, adjPairs, pairPartner]
  simp [hva, hvb]

theorem combineWithPrefix_no_bp_internal {m t : Nat} (_hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P.rank u v ≤ m - 1 ∧ P.rank v u ≤ m - 1))
    (rem : List (Fin (2 * m))) (hrem_nd : rem.Nodup) (hrem_even : rem.length % 2 = 0)
    (hrem_ge : ∀ x ∈ rem, 2 * t ≤ x.val) :
    let M := combineWithPrefix (by omega : t ≤ m - 1) rem hrem_nd hrem_even hrem_ge
    (∀ x y : Fin (2 * m), x.val < 2 * t → ¬ isKBlockingPair P M (m - 1) x y) ∧
    (∀ x y : Fin (2 * m), x ∈ rem → y ∈ rem → x ≠ y →
      P.rank x (M.partner x) ≤ 2 * m - 2 → P.rank y (M.partner y) ≤ 2 * m - 2 →
      ¬ isKBlockingPair P M (m - 1) x y) := by
  intro M
  have hM1_imm : ∀ x : Fin (2 * m), x.val < 2 * t → P.rank x (M.partner x) ≤ m - 1 := by
    intro x hx
    dsimp only [M, combineWithPrefix, pfxFn]
    split
    · split
      · next hev =>
        have hi : x.val / 2 < t := by omega
        have hpair := (hM1 (x.val / 2) hi).1
        have hx_eq : (⟨2 * (x.val / 2), by omega⟩ : Fin (2 * m)) = x := Fin.ext (by simp; omega)
        have hy_eq : (⟨2 * (x.val / 2) + 1, by omega⟩ : Fin (2 * m)) = ⟨x.val + 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rwa [hx_eq, hy_eq] at hpair
      · next hev =>
        have hi : x.val / 2 < t := by omega
        have hpair := (hM1 (x.val / 2) hi).2
        have hx_eq : (⟨2 * (x.val / 2) + 1, by omega⟩ : Fin (2 * m)) = x := Fin.ext (by simp; omega)
        have hy_eq : (⟨2 * (x.val / 2), by omega⟩ : Fin (2 * m)) = ⟨x.val - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rwa [hx_eq, hy_eq] at hpair
    · next hnot => exact absurd hx hnot
  constructor
  · intro x y hx ⟨hxy, _, h1, _⟩
    have himm := hM1_imm x hx
    have hpos := (P.valid.2.1 x y hxy.symm).1
    omega
  · intro x y hx hy hxy hrx hry ⟨_, _, h1, h2⟩
    have hr_x : P.rank x y ≤ m - 1 := by omega
    have hr_y : P.rank y x ≤ m - 1 := by omega
    have hx_ge := hrem_ge x hx
    have hy_ge := hrem_ge y hy
    by_cases hlt : x.val < y.val
    · exact hUH x y hx_ge hlt ⟨hr_x, hr_y⟩
    · have hgt : y.val < x.val := by
        have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
        omega
      exact hUH y x hy_ge hgt ⟨hr_y, hr_x⟩

def uBaseList (m t : Nat) (ht : t ≤ m - 1) : List (Fin (2 * m)) :=
  (List.finRange (2 * m - 1 - 2 * t)).map (fun j => ⟨2 * t + j.val, by omega⟩)

theorem uBaseList_length (m t : Nat) (ht : t ≤ m - 1) :
    (uBaseList m t ht).length = 2 * m - 1 - 2 * t := by
  simp [uBaseList]

theorem nodup_uBaseList (m t : Nat) (ht : t ≤ m - 1) :
    (uBaseList m t ht).Nodup := by
  apply nodup_map_inj_on _ (List.nodup_finRange _)
  intro a _ b _ heq
  have := congrArg Fin.val heq
  simp only at this
  exact Fin.ext (by omega)

theorem mem_uBaseList (m t : Nat) (ht : t ≤ m - 1) (x : Fin (2 * m)) :
    x ∈ uBaseList m t ht ↔ 2 * t ≤ x.val ∧ x.val < 2 * m - 1 := by
  dsimp only [uBaseList]
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨by simp, by simp; omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨x.val - 2 * t, by omega⟩, Fin.ext (by simp; omega)⟩

/-- **Theorem 2 (`even_caseIa_kill`)**:
    In Case I normal form with `3 ≤ m`, if there exists `u* ∈ {2t, ..., 2m - 2}` with
    `P'.rank u* (2m - 1) ≤ 2 * m - 2`, then `P'` admits an `(m - 1)`-stable matching. -/
theorem even_caseIa_kill {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2) (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hIso : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1 ∨
      P'.rank ⟨2 * m - 1, by omega⟩ u = 2 * m - 1)
    (uStar : Fin (2 * m)) (hu_ge : 2 * t ≤ uStar.val) (hu_lt : uStar.val < 2 * m - 1)
    (hu_nemy : P'.rank uStar ⟨2 * m - 1, by omega⟩ ≤ 2 * m - 2) :
    admitsKStable P' (m - 1) := by
  let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have hzu : P'.rank z uStar = 2 * m - 1 := by
    rcases hIso uStar hu_ge hu_lt with h1 | h2
    · exfalso; omega
    · exact h2
  have hu_base : uStar ∈ uBaseList m t (by omega) := (mem_uBaseList m t (by omega) uStar).mpr ⟨hu_ge, hu_lt⟩
  let uRest := (uBaseList m t (by omega)).erase uStar
  have huRest_nd : uRest.Nodup := (nodup_uBaseList m t (by omega)).erase uStar
  have huRest_mem : ∀ x, x ∈ uRest ↔ 2 * t ≤ x.val ∧ x.val < 2 * m - 1 ∧ x ≠ uStar := fun x => by
    dsimp only [uRest]
    rw [List.Nodup.mem_erase_iff (nodup_uBaseList m t (by omega)), mem_uBaseList]
    exact ⟨fun ⟨hne, h1, h2⟩ => ⟨h1, h2, hne⟩, fun ⟨h1, h2, hne⟩ => ⟨hne, h1, h2⟩⟩
  have hu_nmem : uStar ∉ uRest := fun h => ((huRest_mem uStar).mp h).2.2 rfl
  have hz_nmem : z ∉ uRest := fun h => by
    have := ((huRest_mem z).mp h).2.1
    simp [z] at this
  have huz_ne : uStar ≠ z := fun h => by
    have : uStar.val = z.val := congrArg Fin.val h
    simp [z] at this; omega
  let rem := uStar :: z :: uRest
  have hrem_nd : rem.Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    exact ⟨fun hm' => by rcases List.mem_cons.mp hm' with heq | h; exact huz_ne heq; exact hu_nmem h,
      hz_nmem, huRest_nd⟩
  have hrem_len : rem.length = 2 * m - 2 * t := by
    have hlen_er := List.length_erase_of_mem hu_base
    have hlen_b := uBaseList_length m t (by omega)
    dsimp only [rem, uRest]
    simp only [List.length_cons]
    omega
  have hrem_even : rem.length % 2 = 0 := by rw [hrem_len]; omega
  have hrem_ge : ∀ x ∈ rem, 2 * t ≤ x.val := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu_ge
    · rcases List.mem_cons.mp hx with rfl | hx
      · simp [z]; omega
      · exact ((huRest_mem x).mp hx).1
  let M := combineWithPrefix (by omega : t ≤ m - 1) rem hrem_nd hrem_even hrem_ge
  have hcov_rem : ∀ x : Fin (2 * m), 2 * t ≤ x.val → x ∈ rem := fun x hx => by
    by_cases hxz : x = z
    · rw [hxz]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · by_cases hxu : x = uStar
      · rw [hxu]; exact List.mem_cons_self
      · have hxlt : x.val < 2 * m - 1 := by
          have : x.val ≠ 2 * m - 1 := fun h => hxz (Fin.ext (by simp [z]; exact h))
          omega
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((huRest_mem x).mpr ⟨hx, hxlt, hxu⟩))
  have hMz_eq : M.partner z = uStar ∧ M.partner uStar = z := by
    have hM := matchingOfList_head_pair uStar z uRest hrem_nd hrem_even
    rw [combineWithPrefix_ge (by omega) rem hrem_nd hrem_even hrem_ge uStar hu_ge,
      combineWithPrefix_ge (by omega) rem hrem_nd hrem_even hrem_ge z (by simp [z]; omega)]
    exact ⟨hM.2, hM.1⟩
  have hrest_no_z : ∀ x ∈ uRest, P'.rank x (M.partner x) ≤ 2 * m - 2 ∧ P'.rank x z = 2 * m - 1 := by
    intro x hx
    have hx_info := (huRest_mem x).mp hx
    have hxz : x ≠ z := fun h => by subst h; simp [z] at hx_info
    have hxz_r : P'.rank z x ≠ 2 * m - 1 := fun heq =>
      hx_info.2.2 (P'.valid.2.2 z x uStar (heq.trans hzu.symm))
    have hrxz : P'.rank x z = 2 * m - 1 := by
      rcases hIso x hx_info.1 hx_info.2.1 with h1 | h2
      · exact h1
      · exact absurd h2 hxz_r
    have hMx_mem : M.partner x ∈ rem := by
      rw [combineWithPrefix_ge (by omega) rem hrem_nd hrem_even hrem_ge x hx_info.1]
      exact ((matchingOfList_spec rem hrem_nd hrem_even x).1
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))).1
    have hMx_nz : M.partner x ≠ z := fun h => by
      have hxz' : x = uStar := by rw [← M.involution x, h, hMz_eq.1]
      exact hx_info.2.2 hxz'
    have hne_r : P'.rank x (M.partner x) ≠ P'.rank x z := fun heq =>
      hMx_nz (P'.valid.2.2 x (M.partner x) z heq)
    have hMx_ne_x : M.partner x ≠ x := by
      rw [combineWithPrefix_ge (by omega) rem hrem_nd hrem_even hrem_ge x hx_info.1]
      exact ((matchingOfList_spec rem hrem_nd hrem_even x).1
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))).2
    have hle := (P'.valid.2.1 x (M.partner x) hMx_ne_x).2
    exact ⟨by omega, hrxz⟩
  have ⟨hno1, hno2⟩ := combineWithPrefix_no_bp_internal hm ht P' hM1 hUH rem hrem_nd hrem_even hrem_ge
  refine ⟨M, fun x y hbp => ?_⟩
  have hx_ge : 2 * t ≤ x.val := by
    apply Classical.byContradiction; intro hlt
    exact hno1 x y (by omega) hbp
  have hy_ge : 2 * t ≤ y.val := by
    apply Classical.byContradiction; intro hlt
    exact hno1 y x (by omega) (isKBlockingPair_symm P' M (m - 1) hbp)
  have hx_rem := hcov_rem x hx_ge
  have hy_rem := hcov_rem y hy_ge
  rcases List.mem_cons.mp hx_rem with hxu | hx_rem <;>
    rcases List.mem_cons.mp hy_rem with hyu | hy_rem
  · exact hbp.1 (hxu.trans hyu.symm)
  · rcases List.mem_cons.mp hy_rem with hyz | hy_rest
    · exact hbp.2.1 (by rw [hxu, hyz, hMz_eq.2])
    · exact hno2 x y hx_rem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy_rest))
        hbp.1 (by rw [hxu, hMz_eq.2]; exact hu_nemy) (hrest_no_z y hy_rest).1 hbp
  · rcases List.mem_cons.mp hx_rem with hxz | hx_rest
    · exact hbp.2.1 (by rw [hxz, hyu, hMz_eq.1])
    · exact hno2 x y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx_rest)) hy_rem
        hbp.1 (hrest_no_z x hx_rest).1 (by rw [hyu, hMz_eq.2]; exact hu_nemy) hbp
  · rcases List.mem_cons.mp hx_rem with hxz | hx_rest <;>
      rcases List.mem_cons.mp hy_rem with hyz | hy_rest
    · exact hbp.1 (hxz.trans hyz.symm)
    · have hrz : P'.rank y z = 2 * m - 1 := (hrest_no_z y hy_rest).2
      have hMy : P'.rank y (M.partner y) ≤ 2 * m - 2 := (hrest_no_z y hy_rest).1
      have h2 := hbp.2.2.2
      rw [hxz, hrz] at h2
      omega
    · have hrz : P'.rank x z = 2 * m - 1 := (hrest_no_z x hx_rest).2
      have hMx : P'.rank x (M.partner x) ≤ 2 * m - 2 := (hrest_no_z x hx_rest).1
      have h1 := hbp.2.2.1
      rw [hyz, hrz] at h1
      omega
    · exact hno2 x y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx_rest))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy_rest))
        hbp.1 (hrest_no_z x hx_rest).1 (hrest_no_z y hy_rest).1 hbp

/-- Helper: Any injective map on `Fin (2 * m) \ {x0}` into `{1, ..., 2 * m - 1}` is surjective,
    so there are at least `m - 1` agents `v ≠ x0` with `P.rank x0 v ≤ m - 1`. -/
theorem topKm1_filter_length {m : Nat} (_hm : 3 ≤ m) (P : PrefProfile (2 * m))
    (x0 : Fin (2 * m)) :
    m - 1 ≤ ((List.finRange (2 * m)).filter (fun v => decide (v ≠ x0 ∧ P.rank x0 v ≤ m - 1))).length := by
  let dom := (List.finRange (2 * m)).erase x0
  let img := (List.range (2 * m - 1)).map (· + 1)
  have hdom_nd : dom.Nodup := (List.nodup_finRange (2 * m)).erase x0
  have himg_nd : img.Nodup := by
    apply nodup_map_inj_on _ List.nodup_range
    intro a _ b _ heq; omega
  have hdom_len : dom.length = 2 * m - 1 := by
    simp [dom, List.length_erase_of_mem (List.mem_finRange x0)]
  have himg_len : img.length = 2 * m - 1 := by simp [img]
  have hf_nd : (dom.map (P.rank x0)).Nodup := by
    apply nodup_map_inj_on _ hdom_nd
    intro a _ b _ heq
    exact P.valid.2.2 x0 a b heq
  have hf_sub : ∀ r ∈ dom.map (P.rank x0), r ∈ img := by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    have hv_ne : v ≠ x0 := ((List.Nodup.mem_erase_iff (List.nodup_finRange (2 * m))).mp hv).1
    have hbd := P.valid.2.1 x0 v hv_ne
    simp only [img, List.mem_map, List.mem_range]
    exact ⟨P.rank x0 v - 1, by omega, by omega⟩
  have hsurj : ∀ r ∈ img, r ∈ dom.map (P.rank x0) := by
    intro r hr
    apply Classical.byContradiction
    intro hr_nmem
    have hsub' : ∀ s ∈ dom.map (P.rank x0), s ∈ img.erase r := fun s hs =>
      (List.Nodup.mem_erase_iff himg_nd).mpr ⟨fun heq => hr_nmem (heq ▸ hs), hf_sub s hs⟩
    have hle := list_nodup_length_le hf_nd hsub'
    rw [List.length_map, hdom_len, List.length_erase_of_mem hr, himg_len] at hle
    omega
  let topRanks := (List.range (m - 1)).map (· + 1)
  let topAgents := (List.finRange (2 * m)).filter (fun v => decide (v ≠ x0 ∧ P.rank x0 v ≤ m - 1))
  have htr_nd : topRanks.Nodup := by
    apply nodup_map_inj_on _ List.nodup_range
    intro a _ b _ heq; omega
  have htr_sub : ∀ r ∈ topRanks, r ∈ topAgents.map (P.rank x0) := by
    intro r hr
    simp only [topRanks, List.mem_map, List.mem_range] at hr
    obtain ⟨j, hj, rfl⟩ := hr
    have hr_img : j + 1 ∈ img := by
      simp only [img, List.mem_map, List.mem_range]
      exact ⟨j, by omega, rfl⟩
    obtain ⟨v, hv, hrv⟩ := List.mem_map.mp (hsurj (j + 1) hr_img)
    have hv_ne : v ≠ x0 := ((List.Nodup.mem_erase_iff (List.nodup_finRange (2 * m))).mp hv).1
    refine List.mem_map.mpr ⟨v, ?_, hrv⟩
    simp only [topAgents, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨hv_ne, by omega⟩
  have hle := list_nodup_length_le htr_nd htr_sub
  simp only [topRanks, List.length_map, List.length_range] at hle
  exact hle

/-- Helper: Given Case Ib (`∀ u ∈ U \ {z}, P'.rank u z = 2m - 1`) and `¬ admitsKStable P' (m - 1)`,
    any `u0 ∈ U \ {z}` has a unique rank-`m` partner `x0 ∈ U \ {u0, z}` with
    `Top_{m-1}(x0) ∩ U = {u0}`, and `m - 2 ≤ 2 * t`. -/
theorem caseIb_partner_of_agent {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (u0 : Fin (2 * m)) (hu0_ge : 2 * t ≤ u0.val) (hu0_lt : u0.val < 2 * m - 1) :
    ∃ x0 : Fin (2 * m), 2 * t ≤ x0.val ∧ x0.val < 2 * m - 1 ∧ x0 ≠ u0 ∧
      P'.rank u0 x0 = m ∧ P'.rank x0 u0 ≤ m - 1 ∧
      (∀ y : Fin (2 * m), 2 * t ≤ y.val → y.val < 2 * m - 1 → y ≠ u0 → y ≠ x0 →
        m ≤ P'.rank x0 y) ∧
      m - 2 ≤ 2 * t := by
  let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have hu0_base : u0 ∈ uBaseList m t (by omega) := (mem_uBaseList m t (by omega) u0).mpr ⟨hu0_ge, hu0_lt⟩
  let uRest := (uBaseList m t (by omega)).erase u0
  have huRest_nd : uRest.Nodup := (nodup_uBaseList m t (by omega)).erase u0
  have huRest_mem : ∀ x, x ∈ uRest ↔ 2 * t ≤ x.val ∧ x.val < 2 * m - 1 ∧ x ≠ u0 := fun x => by
    dsimp only [uRest]
    rw [List.Nodup.mem_erase_iff (nodup_uBaseList m t (by omega)), mem_uBaseList]
    exact ⟨fun ⟨hne, h1, h2⟩ => ⟨h1, h2, hne⟩, fun ⟨h1, h2, hne⟩ => ⟨hne, h1, h2⟩⟩
  have hu0_nmem : u0 ∉ uRest := fun h => ((huRest_mem u0).mp h).2.2 rfl
  have hz_nmem : z ∉ uRest := fun h => by
    have := ((huRest_mem z).mp h).2.1
    simp [z] at this
  have hu0z_ne : u0 ≠ z := fun h => by
    have := congrArg Fin.val h; simp [z] at this; omega
  have analyze_rem : ∀ (rest : List (Fin (2 * m))),
      rest.Nodup → (∀ x, x ∈ rest ↔ x ∈ uRest) →
      ∃ x0 ∈ uRest,
        P'.rank u0 x0 = m ∧ P'.rank x0 u0 ≤ m - 1 ∧
        let rem := u0 :: z :: rest
        ∀ (hnd : rem.Nodup) (hev : rem.length % 2 = 0) (hge : ∀ x ∈ rem, 2 * t ≤ x.val),
          let M := combineWithPrefix (by omega : t ≤ m - 1) rem hnd hev hge
          m ≤ P'.rank x0 (M.partner x0) := by
    intro rest hrest_nd hrest_mem
    let rem := u0 :: z :: rest
    have hrem_nd : rem.Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      exact ⟨fun hm' => by rcases List.mem_cons.mp hm' with heq | h; exact hu0z_ne heq; exact hu0_nmem ((hrest_mem u0).mp h),
        fun h => hz_nmem ((hrest_mem z).mp h), hrest_nd⟩
    have hrest_len : rest.length = uRest.length := by
      have h1 := list_nodup_length_le hrest_nd (fun x hx => (hrest_mem x).mp hx)
      have h2 := list_nodup_length_le huRest_nd (fun x hx => (hrest_mem x).mpr hx)
      omega
    have hrem_even : rem.length % 2 = 0 := by
      have hlen_er := List.length_erase_of_mem hu0_base
      have hlen_b := uBaseList_length m t (by omega)
      dsimp only [rem]
      simp only [List.length_cons, hrest_len]
      dsimp only [uRest]
      omega
    have hrem_ge : ∀ x ∈ rem, 2 * t ≤ x.val := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hu0_ge
      · rcases List.mem_cons.mp hx with rfl | hx
        · simp [z]; omega
        · exact ((huRest_mem x).mp ((hrest_mem x).mp hx)).1
    let M := combineWithPrefix (by omega : t ≤ m - 1) rem hrem_nd hrem_even hrem_ge
    have hMz : M.partner z = u0 ∧ M.partner u0 = z := by
      have hM := matchingOfList_head_pair u0 z rest hrem_nd hrem_even
      rw [combineWithPrefix_ge (by omega) rem hrem_nd hrem_even hrem_ge u0 hu0_ge,
        combineWithPrefix_ge (by omega) rem hrem_nd hrem_even hrem_ge z (by simp [z]; omega)]
      exact ⟨hM.2, hM.1⟩
    have hcov_rem : ∀ x : Fin (2 * m), 2 * t ≤ x.val → x ∈ rem := fun x hx => by
      by_cases hxz : x = z
      · rw [hxz]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · by_cases hxu : x = u0
        · rw [hxu]; exact List.mem_cons_self
        · have hxlt : x.val < 2 * m - 1 := by
            have : x.val ≠ 2 * m - 1 := fun h => hxz (Fin.ext (by simp [z]; exact h))
            omega
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((hrest_mem x).mpr ((huRest_mem x).mpr ⟨hx, hxlt, hxu⟩)))
    have hrest_prop : ∀ x ∈ uRest, P'.rank x (M.partner x) ≤ 2 * m - 2 ∧ P'.rank x z = 2 * m - 1 := by
      intro x hx
      have hx_info := (huRest_mem x).mp hx
      have hrxz : P'.rank x z = 2 * m - 1 := hCaseIb x hx_info.1 hx_info.2.1
      have hMx_nz : M.partner x ≠ z := fun h => by
        have hxu' : x = u0 := by rw [← M.involution x, h, hMz.1]
        exact hx_info.2.2 hxu'
      have hMx_ne_x : M.partner x ≠ x := by
        rw [combineWithPrefix_ge (by omega) rem hrem_nd hrem_even hrem_ge x hx_info.1]
        exact ((matchingOfList_spec rem hrem_nd hrem_even x).1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((hrest_mem x).mpr hx)))).2
      have hne_r : P'.rank x (M.partner x) ≠ P'.rank x z := fun heq =>
        hMx_nz (P'.valid.2.2 x (M.partner x) z heq)
      have hle := (P'.valid.2.1 x (M.partner x) hMx_ne_x).2
      exact ⟨by omega, hrxz⟩
    have hnot_st : ¬ isKStable P' M (m - 1) := fun hst => hno ⟨M, hst⟩
    have hex_bp : ∃ a b : Fin (2 * m), isKBlockingPair P' M (m - 1) a b := by
      apply Classical.byContradiction
      intro hnb
      apply hnot_st
      intro a b hab
      exact hnb ⟨a, b, hab⟩
    obtain ⟨a, b, hbp⟩ := hex_bp
    have ⟨hno1, hno2⟩ := combineWithPrefix_no_bp_internal hm ht P' hM1 hUH rem hrem_nd hrem_even hrem_ge
    have ha_ge : 2 * t ≤ a.val := by
      apply Classical.byContradiction; intro hlt
      exact hno1 a b (by omega) hbp
    have hb_ge : 2 * t ≤ b.val := by
      apply Classical.byContradiction; intro hlt
      exact hno1 b a (by omega) (isKBlockingPair_symm P' M (m - 1) hbp)
    have ha_rem := hcov_rem a ha_ge
    have hb_rem := hcov_rem b hb_ge
    have extract_x0 : ∀ x0 ∈ uRest, isKBlockingPair P' M (m - 1) u0 x0 →
        ∃ x0' ∈ uRest, P'.rank u0 x0' = m ∧ P'.rank x0' u0 ≤ m - 1 ∧
          ∀ (hnd' : rem.Nodup) (hev' : rem.length % 2 = 0) (hge' : ∀ x ∈ rem, 2 * t ≤ x.val),
            m ≤ P'.rank x0' ((combineWithPrefix (by omega : t ≤ m - 1) rem hnd' hev' hge').partner x0') := by
      intro x0 hx0 hbp0
      have hx0_info := (huRest_mem x0).mp hx0
      have hrx0 := hrest_prop x0 hx0
      have h1 := hbp0.2.2.1
      have h2 := hbp0.2.2.2
      rw [hMz.2] at h1
      have hru0_z : P'.rank u0 z = 2 * m - 1 := hCaseIb u0 hu0_ge hu0_lt
      rw [hru0_z] at h1
      have hr_u0x : P'.rank u0 x0 ≤ m := by omega
      have hr_xu0 : P'.rank x0 u0 ≤ m - 1 := by omega
      have hnot_lt : ¬ P'.rank u0 x0 ≤ m - 1 := fun hlt => by
        by_cases hltv : u0.val < x0.val
        · exact hUH u0 x0 hu0_ge hltv ⟨hlt, hr_xu0⟩
        · have hgtv : x0.val < u0.val := by
            have hne : x0 ≠ u0 := hx0_info.2.2
            omega
          exact hUH x0 u0 hx0_info.1 hgtv ⟨hr_xu0, hlt⟩
      have heq_m : P'.rank u0 x0 = m := by omega
      refine ⟨x0, hx0, heq_m, hr_xu0, fun hnd' hev' hge' => ?_⟩
      have hpos := (P'.valid.2.1 x0 u0 hx0_info.2.2.symm).1
      have hpartner_eq : (combineWithPrefix (by omega : t ≤ m - 1) rem hnd' hev' hge').partner x0 = M.partner x0 := rfl
      rw [hpartner_eq]
      omega
    rcases List.mem_cons.mp ha_rem with hau | ha_rem <;>
      rcases List.mem_cons.mp hb_rem with hbu | hb_rem
    · exact absurd (hau.trans hbu.symm) hbp.1
    · rcases List.mem_cons.mp hb_rem with hbz | hb_rest
      · exact absurd (by rw [hau, hbz, hMz.2]) hbp.2.1
      · exact extract_x0 b ((hrest_mem b).mp hb_rest) (by rw [← hau]; exact hbp)
    · rcases List.mem_cons.mp ha_rem with haz | ha_rest
      · exact absurd (by rw [haz, hbu, hMz.1]) hbp.2.1
      · exact extract_x0 a ((hrest_mem a).mp ha_rest) (by rw [← hbu]; exact isKBlockingPair_symm P' M (m - 1) hbp)
    · rcases List.mem_cons.mp ha_rem with haz | ha_rest <;>
        rcases List.mem_cons.mp hb_rem with hbz | hb_rest
      · exact absurd (haz.trans hbz.symm) hbp.1
      · have hrz := (hrest_prop b ((hrest_mem b).mp hb_rest)).2
        have hMb := (hrest_prop b ((hrest_mem b).mp hb_rest)).1
        have h2 := hbp.2.2.2
        rw [haz, hrz] at h2
        omega
      · have hrz := (hrest_prop a ((hrest_mem a).mp ha_rest)).2
        have hMa := (hrest_prop a ((hrest_mem a).mp ha_rest)).1
        have h1 := hbp.2.2.1
        rw [hbz, hrz] at h1
        omega
      · exact absurd hbp (hno2 a b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha_rest))
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb_rest))
          hbp.1 (hrest_prop a ((hrest_mem a).mp ha_rest)).1 (hrest_prop b ((hrest_mem b).mp hb_rest)).1)
  obtain ⟨x0, hx0_mem, hx0_rm, hx0_le, _⟩ := analyze_rem uRest huRest_nd (fun _ => Iff.rfl)
  have hx0_excl : ∀ y ∈ uRest, y ≠ x0 → m ≤ P'.rank x0 y := by
    intro y hy hne
    apply Classical.byContradiction
    intro hnot
    let rest' := x0 :: y :: ((uRest.erase x0).erase y)
    have hrest'_nd : rest'.Nodup := by
      have h1 : x0 ∉ (uRest.erase x0).erase y := fun h =>
        ((List.Nodup.mem_erase_iff (huRest_nd.erase x0)).mp h).2 |> fun h' =>
          ((List.Nodup.mem_erase_iff huRest_nd).mp h').1 rfl
      have h2 : y ∉ (uRest.erase x0).erase y := fun h =>
        ((List.Nodup.mem_erase_iff (huRest_nd.erase x0)).mp h).1 rfl
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨fun hm' => by rcases List.mem_cons.mp hm' with heq | h; exact hne heq.symm; exact h1 h,
        h2, (huRest_nd.erase x0).erase y⟩
    have hrest'_mem : ∀ w, w ∈ rest' ↔ w ∈ uRest := fun w => by
      dsimp only [rest']
      simp only [List.mem_cons, List.Nodup.mem_erase_iff (huRest_nd.erase x0),
        List.Nodup.mem_erase_iff huRest_nd]
      constructor
      · rintro (rfl | rfl | ⟨_, _, hw⟩); exact hx0_mem; exact hy; exact hw
      · intro hw
        by_cases hwx : w = x0
        · left; exact hwx
        · by_cases hwy : w = y
          · right; left; exact hwy
          · right; right; exact ⟨hwy, hwx, hw⟩
    obtain ⟨x1, _, hx1_rm, _, hx1_lb⟩ := analyze_rem rest' hrest'_nd hrest'_mem
    have hx1_eq : x1 = x0 := P'.valid.2.2 u0 x1 x0 (hx1_rm.trans hx0_rm.symm)
    rw [hx1_eq] at hx1_lb
    have hlen_rem : (u0 :: z :: rest').length % 2 = 0 := by
      have h1 := list_nodup_length_le hrest'_nd (fun x hx => (hrest'_mem x).mp hx)
      have h2 := list_nodup_length_le huRest_nd (fun x hx => (hrest'_mem x).mpr hx)
      have hlen_er := List.length_erase_of_mem hu0_base
      have hlen_b := uBaseList_length m t (by omega)
      simp only [List.length_cons]
      have : rest'.length = uRest.length := by omega
      dsimp only [uRest] at this
      omega
    have hnd_rem : (u0 :: z :: rest').Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      exact ⟨fun hm' => by rcases List.mem_cons.mp hm' with heq | h; exact hu0z_ne heq; exact hu0_nmem ((hrest'_mem u0).mp h),
        fun h => hz_nmem ((hrest'_mem z).mp h), hrest'_nd⟩
    have hge_rem : ∀ x ∈ u0 :: z :: rest', 2 * t ≤ x.val := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hu0_ge
      · rcases List.mem_cons.mp hx with rfl | hx
        · simp [z]; omega
        · exact ((huRest_mem x).mp ((hrest'_mem x).mp hx)).1
    have hlb := hx1_lb hnd_rem hlen_rem hge_rem
    have hM_pair := matchingOfList_pair2 u0 z x0 y ((uRest.erase x0).erase y) hnd_rem hlen_rem
    have hx0_ge : 2 * t ≤ x0.val := ((huRest_mem x0).mp hx0_mem).1
    have hMx0 : (combineWithPrefix (by omega : t ≤ m - 1) (u0 :: z :: rest') hnd_rem hlen_rem hge_rem).partner x0 = y := by
      rw [combineWithPrefix_ge (by omega) _ hnd_rem hlen_rem hge_rem x0 hx0_ge]
      exact hM_pair.1
    dsimp only at hlb
    rw [hMx0] at hlb
    omega
  let topAgents := (List.finRange (2 * m)).filter (fun v => decide (v ≠ x0 ∧ P'.rank x0 v ≤ m - 1))
  have htop_ge : m - 1 ≤ topAgents.length := topKm1_filter_length hm P' x0
  have htop_nd : topAgents.Nodup := (List.nodup_finRange (2 * m)).filter _
  let allowed := u0 :: (List.finRange (2 * t)).map (fun j => (⟨j.val, by omega⟩ : Fin (2 * m)))
  have htop_sub : ∀ v ∈ topAgents, v ∈ allowed := by
    intro v hv
    simp only [topAgents, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hv
    by_cases hv_lt : v.val < 2 * t
    · apply List.mem_cons_of_mem
      simp only [List.mem_map, List.mem_finRange, true_and]
      exact ⟨⟨v.val, hv_lt⟩, Fin.ext rfl⟩
    · by_cases hvz : v = z
      · rw [hvz] at hv
        have hx0_info := (huRest_mem x0).mp hx0_mem
        have hrz := hCaseIb x0 hx0_info.1 hx0_info.2.1
        change P'.rank x0 z = 2 * m - 1 at hrz
        omega
      · by_cases hvu0 : v = u0
        · rw [hvu0]; exact List.mem_cons_self
        · have hv_lt' : v.val < 2 * m - 1 := by
            have : v.val ≠ 2 * m - 1 := fun h => hvz (Fin.ext (by simp [z]; exact h))
            omega
          have hv_uRest : v ∈ uRest := (huRest_mem v).mpr ⟨by omega, hv_lt', hvu0⟩
          have := hx0_excl v hv_uRest hv.1
          omega
  have hlen_le := list_nodup_length_le htop_nd htop_sub
  have hallow_len : allowed.length = 2 * t + 1 := by simp [allowed]
  refine ⟨x0, ((huRest_mem x0).mp hx0_mem).1, ((huRest_mem x0).mp hx0_mem).2.1,
    ((huRest_mem x0).mp hx0_mem).2.2, hx0_rm, hx0_le, fun y hy1 hy2 hyu hyx => ?_, by omega⟩
  exact hx0_excl y ((huRest_mem y).mpr ⟨hy1, hy2, hyu⟩) hyx

/-- **Theorem 3 (`even_caseIb_2t_ge_m_minus_2`)**:
    In Case Ib normal form with `3 ≤ m` and NO `(m - 1)`-stable matching,
    every `u0 ∈ {2t, ..., 2m - 2}` has a rank-`m` partner `x0 ∈ U \ {u0, z}` satisfying
    `Top_{m-1}(x0) ∩ U = {u0}`, unconditionally forcing **`m - 2 ≤ 2 * t`**
    (killing `t = 0` for all `m ≥ 3` and `t = 1` for all `m ≥ 5`). -/
theorem even_caseIb_2t_ge_m_minus_2 {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hIso : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1 ∨
      P'.rank ⟨2 * m - 1, by omega⟩ u = 2 * m - 1) :
    (∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1) ∧ m - 2 ≤ 2 * t := by
  let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u z = 2 * m - 1 := by
    intro u hu1 hu2
    apply Classical.byContradiction
    intro hne
    have hbd := (P'.valid.2.1 u z (fun heq => by
      have := congrArg Fin.val heq; simp [z] at this; omega)).2
    dsimp only [z] at hne hbd
    exact hno (even_caseIa_kill hm ht P' hM1 hUH hIso u hu1 hu2 (by omega))
  obtain ⟨_, _, _, _, _, _, _, hge⟩ :=
    caseIb_partner_of_agent hm ht P' hno hM1 hUH hCaseIb ⟨2 * t, by omega⟩ (by simp) (by simp; omega)
  exact ⟨hCaseIb, hge⟩

private theorem pairsVerts_append {n : Nat} :
    ∀ l1 l2 : List (Fin n × Fin n),
      pairsVerts (l1 ++ l2) = pairsVerts l1 ++ pairsVerts l2
  | [], l2 => rfl
  | p :: ps, l2 => by simp [pairsVerts, pairsVerts_append ps l2]

private theorem mem_pairsVerts_of_mem {n : Nat} :
    ∀ {ps : List (Fin n × Fin n)} {x y : Fin n},
      (x, y) ∈ ps → x ∈ pairsVerts ps ∧ y ∈ pairsVerts ps
  | [], _, _, h => by cases h
  | p :: ps, x, y, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · simp [pairsVerts]
    · have ih := mem_pairsVerts_of_mem h'
      simp [pairsVerts, ih.1, ih.2]

private theorem mem_pair_of_mem_pairsVerts {n : Nat} :
    ∀ {ps : List (Fin n × Fin n)} {x : Fin n},
      x ∈ pairsVerts ps → ∃ p ∈ ps, p.1 = x ∨ p.2 = x
  | [], _, h => by cases h
  | p :: ps, x, h => by
    simp only [pairsVerts, List.mem_cons] at h
    rcases h with rfl | rfl | h'
    · exact ⟨p, List.mem_cons_self, Or.inl rfl⟩
    · exact ⟨p, List.mem_cons_self, Or.inr rfl⟩
    · obtain ⟨q, hq, hor⟩ := mem_pair_of_mem_pairsVerts h'
      exact ⟨q, List.mem_cons_of_mem _ hq, hor⟩

private theorem nodup_getElem_inj_local {α : Type} :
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
        exact nodup_getElem_inj_local hnd'.2 i' j' (by simp at hi; omega) (by simp at hj; omega) heq

private theorem pairPartner_of_mem {n : Nat} :
    ∀ (ps : List (Fin n × Fin n)) (x y : Fin n),
      (pairsVerts ps).Nodup → (x, y) ∈ ps →
      pairPartner ps x = y ∧ pairPartner ps y = x
  | [], _, _, _, hm => by cases hm
  | p :: ps, x, y, hnd, hm => by
    simp only [pairsVerts, List.nodup_cons, List.mem_cons] at hnd
    have hp_ne : p.1 ≠ p.2 := fun h => hnd.1 (Or.inl h)
    have hp1_rest : p.1 ∉ pairsVerts ps := fun h => hnd.1 (Or.inr h)
    have hp2_rest : p.2 ∉ pairsVerts ps := hnd.2.1
    rcases List.mem_cons.mp hm with rfl | hm'
    · dsimp only [pairPartner]
      simp [hp_ne, hp_ne.symm]
    · have ih := pairPartner_of_mem ps x y hnd.2.2 hm'
      have ⟨hx_rest, hy_rest⟩ := mem_pairsVerts_of_mem hm'
      have hxp1 : x ≠ p.1 := fun h => hp1_rest (h ▸ hx_rest)
      have hxp2 : x ≠ p.2 := fun h => hp2_rest (h ▸ hx_rest)
      have hyp1 : y ≠ p.1 := fun h => hp1_rest (h ▸ hy_rest)
      have hyp2 : y ≠ p.2 := fun h => hp2_rest (h ▸ hy_rest)
      dsimp only [pairPartner]
      simp [hxp1, hxp2, hyp1, hyp2, ih.1, ih.2]

private def matchingOfPairs {N : Nat} (ps : List (Fin N × Fin N))
    (hnd : (pairsVerts ps).Nodup) : Matching N where
  partner := pairPartner ps
  involution x := by
    by_cases hx : x ∈ pairsVerts ps
    · exact (pairPartner_cons_mem ps x hnd hx).2.1
    · rw [pairPartner_not_mem ps x hx, pairPartner_not_mem ps x hx]

private def natPair (m : Nat) (hm : 1 ≤ m) (j : Nat) : Fin (2 * m) × Fin (2 * m) :=
  if hj : 2 * j + 1 < 2 * m then (⟨2 * j, by omega⟩, ⟨2 * j + 1, hj⟩)
  else (⟨0, by omega⟩, ⟨0, by omega⟩)

private theorem pairListNat_spec (m : Nat) (hm : 1 ≤ m) :
    ∀ (l : List Nat) (hl_nd : l.Nodup) (hl_bd : ∀ j ∈ l, 2 * j + 1 < 2 * m),
      let ps : List (Fin (2 * m) × Fin (2 * m)) := l.map (natPair m hm)
      (pairsVerts ps).Nodup ∧
      (∀ x : Fin (2 * m), x ∈ pairsVerts ps ↔ x.val / 2 ∈ l)
  | [], _, _ => by
    refine ⟨List.nodup_nil, fun x => by simp [pairsVerts]⟩
  | j :: js, hnd, hbd => by
    have hnd' := List.nodup_cons.mp hnd
    have hj_bd := hbd j List.mem_cons_self
    have ih := pairListNat_spec m hm js hnd'.2 (fun k hk => hbd k (List.mem_cons_of_mem _ hk))
    have hnp : natPair m hm j = (⟨2 * j, by omega⟩, ⟨2 * j + 1, hj_bd⟩) := by
      simp [natPair, hj_bd]
    have hne : (⟨2 * j, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * j + 1, hj_bd⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    have h1_nmem : (⟨2 * j, by omega⟩ : Fin (2 * m)) ∉
        pairsVerts (js.map (natPair m hm)) := by
      intro hmem
      have hdiv := (ih.2 ⟨2 * j, by omega⟩).mp hmem
      simp only at hdiv
      rw [show (2 * j) / 2 = j by omega] at hdiv
      exact hnd'.1 hdiv
    have h2_nmem : (⟨2 * j + 1, hj_bd⟩ : Fin (2 * m)) ∉
        pairsVerts (js.map (natPair m hm)) := by
      intro hmem
      have hdiv := (ih.2 ⟨2 * j + 1, hj_bd⟩).mp hmem
      simp only at hdiv
      rw [show (2 * j + 1) / 2 = j by omega] at hdiv
      exact hnd'.1 hdiv
    refine ⟨?_, fun x => ?_⟩
    · simp only [List.map_cons, hnp, pairsVerts, List.nodup_cons, List.mem_cons]
      exact ⟨fun hm' => by rcases hm' with heq | hm'; exact hne heq; exact h1_nmem hm',
        h2_nmem, ih.1⟩
    · simp only [List.map_cons, hnp, pairsVerts, List.mem_cons, ih.2 x]
      constructor
      · rintro (rfl | rfl | hx)
        · left; simp only; omega
        · left; simp only; omega
        · right; exact hx
      · rintro (hxeq | hx)
        · by_cases hev : x.val % 2 = 0
          · left; exact Fin.ext (by simp only; omega)
          · right; left; exact Fin.ext (by simp only; omega)
        · right; right; exact hx

private theorem pivot2_subcase2b_contradiction {m : Nat} (hm : 3 ≤ m)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (M : Matching (2 * m)) (y z u : Fin (2 * m)) (uRest2 : List (Fin (2 * m)))
    (b : Fin (2 * m))
    (hM_bp_rem : ∀ x y' : Fin (2 * m), isKBlockingPair P' M (m - 1) x y' →
      x ∈ y :: z :: b :: uRest2 ∧ y' ∈ y :: z :: b :: uRest2)
    (hM_yz : M.partner y = z ∧ M.partner z = y)
    (hyz_r : P'.rank y z = 2 * m - 1) (hyu_rm : P'.rank y u = m)
    (hbu_prop : ∀ x ∈ b :: uRest2, P'.rank x (M.partner x) ≤ 2 * m - 2 ∧ P'.rank x z = 2 * m - 1)
    (hrem_H : ∀ x y' : Fin (2 * m), x ∈ y :: z :: b :: uRest2 → y' ∈ y :: z :: b :: uRest2 →
      x ≠ y' → ¬ (P'.rank x y' ≤ m - 1 ∧ P'.rank y' x ≤ m - 1))
    (hu_nmem : u ∉ y :: z :: b :: uRest2) : False := by
  apply hno
  refine ⟨M, fun x y' hbp => ?_⟩
  obtain ⟨hx_r, hy_r⟩ := hM_bp_rem x y' hbp
  have hx_orig := hx_r
  have hy_orig := hy_r
  rcases List.mem_cons.mp hx_r with hxy' | hx_r <;> rcases List.mem_cons.mp hy_r with hyy' | hy_r
  · exact hbp.1 (hxy'.trans hyy'.symm)
  · rcases List.mem_cons.mp hy_r with rfl | hy_rest
    · exact hbp.2.1 (by rw [hxy', hM_yz.1])
    · have hry' := (hbu_prop y' hy_rest).1
      have h1 := hbp.2.2.1; have h2 := hbp.2.2.2
      rw [hxy', hM_yz.1, hyz_r] at h1
      rw [hxy'] at h2
      have hne_m : P'.rank y y' ≠ m := fun heq => by
        have : y' = u := P'.valid.2.2 y y' u (heq.trans hyu_rm.symm)
        exact hu_nmem (this ▸ hy_orig)
      have h_yy' : P'.rank y y' ≤ m - 1 := by omega
      have h_y'y : P'.rank y' y ≤ m - 1 := by omega
      exact hrem_H y y' (hxy' ▸ hx_orig) hy_orig (hxy' ▸ hbp.1) ⟨h_yy', h_y'y⟩
  · rcases List.mem_cons.mp hx_r with rfl | hx_rest
    · exact hbp.2.1 (by rw [hyy', hM_yz.2])
    · have hrx' := (hbu_prop x hx_rest).1
      have h1 := hbp.2.2.1; have h2 := hbp.2.2.2
      rw [hyy', hM_yz.1, hyz_r] at h2
      rw [hyy'] at h1
      have hne_m : P'.rank y x ≠ m := fun heq => by
        have : x = u := P'.valid.2.2 y x u (heq.trans hyu_rm.symm)
        exact hu_nmem (this ▸ hx_orig)
      have h_xy : P'.rank x y ≤ m - 1 := by omega
      have h_yx : P'.rank y x ≤ m - 1 := by omega
      exact hrem_H x y hx_orig (hyy' ▸ hy_orig) (hyy' ▸ hbp.1) ⟨h_xy, h_yx⟩
  · rcases List.mem_cons.mp hx_r with rfl | hx_rest <;> rcases List.mem_cons.mp hy_r with rfl | hy_rest
    · exact hbp.1 rfl
    · have hy_p := hbu_prop y' hy_rest
      have h2 := hbp.2.2.2; have hry := hy_p.1; rw [hy_p.2] at h2; omega
    · have hx_p := hbu_prop x hx_rest
      have h1 := hbp.2.2.1; have hrx := hx_p.1; rw [hx_p.2] at h1; omega
    · have hrx := (hbu_prop x hx_rest).1
      have hry := (hbu_prop y' hy_rest).1
      have h1 := hbp.2.2.1; have h2 := hbp.2.2.2
      have h_xy' : P'.rank x y' ≤ m - 1 := by omega
      have h_y'x : P'.rank y' x ≤ m - 1 := by omega
      exact hrem_H x y' hx_orig hy_orig hbp.1 ⟨h_xy', h_y'x⟩

/-- **Theorem 4 (`even_pivot_lemmas`)**:
    In Case Ib normal form (`3 ≤ m`, `¬ admitsKStable P' (m - 1)`), if `M₁` has maximum
    cardinality among `H_{m-1}`-matchings (`∀ D' : MaxHDecomp P', 2 * m - 2 * t ≤ D'.U.length`),
    then **zero `H_{m-1}`-edges cross `U` and `V(M₁)`** (Pivot 1 & Pivot 2). -/
theorem even_pivot_lemmas {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hmin : ∀ D' : MaxHDecomp P', 2 * m - 2 * t ≤ D'.U.length)
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1) :
    ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1) := by
  intro u a hu ha ⟨hua_r, hau_r⟩
  let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  let ia : Nat := a.val / 2
  have hia_lt : ia < t := by dsimp [ia]; omega
  let b : Fin (2 * m) :=
    if a.val % 2 = 0 then ⟨a.val + 1, by omega⟩ else ⟨a.val - 1, by omega⟩
  have hb_lt : b.val < 2 * t := by
    dsimp only [b]
    split <;> simp <;> omega
  have hba_ne : b ≠ a := by
    intro h
    have := congrArg Fin.val h
    dsimp only [b] at this
    split at this <;> simp at this <;> omega
  have hb_div : b.val / 2 = ia := by
    dsimp only [ia, b]
    split <;> simp <;> omega
  have hab_H : P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1 := by
    have hp := hM1 ia hia_lt
    dsimp only [b]
    split
    · next hev =>
      have ha_eq : (⟨2 * ia, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by simp [ia]; omega)
      have hb_eq : (⟨2 * ia + 1, by omega⟩ : Fin (2 * m)) = ⟨a.val + 1, by omega⟩ :=
        Fin.ext (by simp [ia]; omega)
      have hp1 := hp.1
      have hp2 := hp.2
      rw [ha_eq, hb_eq] at hp1 hp2
      exact ⟨hp1, hp2⟩
    · next hev =>
      have ha_eq : (⟨2 * ia + 1, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by simp [ia]; omega)
      have hb_eq : (⟨2 * ia, by omega⟩ : Fin (2 * m)) = ⟨a.val - 1, by omega⟩ :=
        Fin.ext (by simp [ia]; omega)
      have hp1 := hp.1
      have hp2 := hp.2
      rw [ha_eq, hb_eq] at hp1 hp2
      exact ⟨hp2, hp1⟩
  let otherIdx : List Nat := (List.range t).filter (· != ia)
  have hother_nd : otherIdx.Nodup := (List.nodup_range (n := t)).filter _
  have hother_bd : ∀ j ∈ otherIdx, 2 * j + 1 < 2 * m := fun j hj => by
    have hj' := (List.mem_range.mp (List.mem_filter.mp hj).1)
    omega
  have hother_mem : ∀ j : Nat, j ∈ otherIdx ↔ j < t ∧ j ≠ ia := fun j => by
    simp [otherIdx, List.mem_filter, List.mem_range, bne_iff_ne]
  let otherPairs : List (Fin (2 * m) × Fin (2 * m)) :=
    otherIdx.map (natPair m (by omega))
  have hother_spec := pairListNat_spec m (by omega) otherIdx hother_nd hother_bd
  have hother_H : ∀ p ∈ otherPairs, p.1 ≠ p.2 ∧ P'.rank p.1 p.2 ≤ m - 1 ∧ P'.rank p.2 p.1 ≤ m - 1 := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hj_lt := ((hother_mem j).mp hj).1
    have hj_bd := hother_bd j hj
    have hnp : natPair m (by omega) j = (⟨2 * j, by omega⟩, ⟨2 * j + 1, hj_bd⟩) := by
      simp [natPair, hj_bd]
    rw [hnp]
    have hpair := hM1 j hj_lt
    exact ⟨fun h => by have := congrArg Fin.val h; simp at this, hpair.1, hpair.2⟩
  have hother_verts : ∀ x : Fin (2 * m),
      x ∈ pairsVerts otherPairs ↔ x.val < 2 * t ∧ x.val / 2 ≠ ia := fun x => by
    rw [hother_spec.2 x, hother_mem]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  have hua_ne : u ≠ a := fun h => by
    have := congrArg Fin.val h; omega
  have hub_ne : u ≠ b := fun h => by
    have := congrArg Fin.val h; omega
  have ha_nmem_other : a ∉ pairsVerts otherPairs := fun h => ((hother_verts a).mp h).2 rfl
  have hb_nmem_other : b ∉ pairsVerts otherPairs := fun h => ((hother_verts b).mp h).2 hb_div
  have hu_nmem_other : u ∉ pairsVerts otherPairs := fun h => by
    have := ((hother_verts u).mp h).1; omega
  -- Step 1: b has no H_{m-1} edge to any w ∈ U \ {u} (by maximality of M₁).
  have hb_no_H : ∀ w : Fin (2 * m), 2 * t ≤ w.val → w ≠ u →
      ¬ (P'.rank b w ≤ m - 1 ∧ P'.rank w b ≤ m - 1) := by
    intro w hw hwu ⟨hbw_r, hwb_r⟩
    have hwb_ne : b ≠ w := fun h => by have := congrArg Fin.val h; omega
    have hwa_ne : a ≠ w := fun h => by have := congrArg Fin.val h; omega
    have hw_nmem_other : w ∉ pairsVerts otherPairs := fun h => by
      have := ((hother_verts w).mp h).1; omega
    let newPairs := (u, a) :: (b, w) :: otherPairs
    let newU := (List.finRange (2 * m)).filter (fun x => decide (2 * t ≤ x.val ∧ x ≠ u ∧ x ≠ w))
    have hnewU_nd : newU.Nodup := (List.nodup_finRange (2 * m)).filter _
    have hnewU_mem : ∀ x : Fin (2 * m), x ∈ newU ↔ 2 * t ≤ x.val ∧ x ≠ u ∧ x ≠ w := fun x => by
      simp [newU, List.mem_filter, List.mem_finRange]
    have hnewV_nd : (pairsVerts newPairs).Nodup := by
      simp only [newPairs, pairsVerts, List.nodup_cons]
      refine ⟨fun hm' => ?_, fun hm' => ?_, fun hm' => ?_, hw_nmem_other, hother_spec.1⟩
      · simp only [List.mem_cons] at hm'
        rcases hm' with heq | heq | heq | hm'
        · exact hua_ne heq
        · exact hub_ne heq
        · exact hwu heq.symm
        · exact hu_nmem_other hm'
      · simp only [List.mem_cons] at hm'
        rcases hm' with heq | heq | hm'
        · exact hba_ne heq.symm
        · exact hwa_ne heq
        · exact ha_nmem_other hm'
      · simp only [List.mem_cons] at hm'
        rcases hm' with heq | hm'
        · exact hwb_ne heq
        · exact hb_nmem_other hm'
    have hdisj : ∀ x ∈ newU, x ∉ pairsVerts newPairs := by
      intro x hx hm
      have hx_info := (hnewU_mem x).mp hx
      simp only [newPairs, pairsVerts, List.mem_cons] at hm
      rcases hm with rfl | rfl | rfl | rfl | hm
      · exact hx_info.2.1 rfl
      · omega
      · omega
      · exact hx_info.2.2 rfl
      · exact absurd ((hother_verts x).mp hm).1 (by omega)
    have hcov : ∀ x : Fin (2 * m), x ∈ newU ∨ x ∈ pairsVerts newPairs := by
      intro x
      by_cases hx_ge : 2 * t ≤ x.val
      · by_cases hxu : x = u
        · right; simp [newPairs, pairsVerts, hxu]
        · by_cases hxw : x = w
          · right; simp [newPairs, pairsVerts, hxw]
          · left; exact (hnewU_mem x).mpr ⟨hx_ge, hxu, hxw⟩
      · right
        by_cases hdiv : x.val / 2 = ia
        · have hxab : x = a ∨ x = b := by
            dsimp only [ia] at hdiv
            dsimp only [b]
            split
            · by_cases hxev : x.val % 2 = 0
              · left; exact Fin.ext (by omega)
              · right; exact Fin.ext (by simp; omega)
            · by_cases hxev : x.val % 2 = 0
              · right; exact Fin.ext (by simp; omega)
              · left; exact Fin.ext (by omega)
          rcases hxab with rfl | rfl
          · simp [newPairs, pairsVerts]
          · simp [newPairs, pairsVerts]
        · simp only [newPairs, pairsVerts, List.mem_cons]
          right; right; right; right
          exact (hother_verts x).mpr ⟨by omega, hdiv⟩
    have hnewP_H : ∀ p ∈ newPairs, p.1 ≠ p.2 ∧ P'.rank p.1 p.2 ≤ m - 1 ∧ P'.rank p.2 p.1 ≤ m - 1 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hua_ne, hua_r, hau_r⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hwb_ne, hbw_r, hwb_r⟩
        · exact hother_H p hp
    obtain ⟨D', hD'_len⟩ := maxHDecomp_extend_rec P' (2 * m) newPairs newU (by
      have := list_nodup_length_le hnewU_nd (fun z _ => List.mem_finRange z)
      rw [List.length_finRange] at this; exact this) hnewP_H hnewU_nd hnewV_nd hdisj hcov
    have hlt_len : newU.length < 2 * m - 2 * t := by
      let uBase := (List.finRange (2 * m)).filter (fun x => decide (2 * t ≤ x.val))
      have huBase_nd : uBase.Nodup := (List.nodup_finRange (2 * m)).filter _
      have huBase_len : uBase.length = 2 * m - 2 * t := by
        have hsub1 : ∀ x ∈ uBase, x ∈ (List.finRange (2 * m - 2 * t)).map (fun j => (⟨2 * t + j.val, by omega⟩ : Fin (2 * m))) := by
          intro x hx
          have hx' := (List.mem_filter.mp hx).2
          simp only [decide_eq_true_eq] at hx'
          simp only [List.mem_map, List.mem_finRange, true_and]
          exact ⟨⟨x.val - 2 * t, by omega⟩, Fin.ext (by simp; omega)⟩
        have hsub2 : ∀ x ∈ (List.finRange (2 * m - 2 * t)).map (fun j => (⟨2 * t + j.val, by omega⟩ : Fin (2 * m))), x ∈ uBase := by
          intro x hx
          simp only [List.mem_map, List.mem_finRange, true_and] at hx
          obtain ⟨j, rfl⟩ := hx
          simp [uBase, List.mem_filter, List.mem_finRange]
        have hmap_nd : ((List.finRange (2 * m - 2 * t)).map (fun j => (⟨2 * t + j.val, by omega⟩ : Fin (2 * m)))).Nodup := by
          apply nodup_map_inj_on _ (List.nodup_finRange _)
          intro p _ q _ hpq; exact Fin.ext (by have := congrArg Fin.val hpq; simp at this; omega)
        have h1 := list_nodup_length_le huBase_nd hsub1
        have h2 := list_nodup_length_le hmap_nd hsub2
        simp only [List.length_map, List.length_finRange] at h1 h2
        omega
      have hu_in : u ∈ uBase := by simp [uBase, List.mem_filter, List.mem_finRange, hu]
      have hsub_er : ∀ x ∈ newU, x ∈ uBase.erase u := fun x hx => by
        have hx' := (hnewU_mem x).mp hx
        exact (List.Nodup.mem_erase_iff huBase_nd).mpr ⟨hx'.2.1, by simp [uBase, List.mem_filter, List.mem_finRange, hx'.1]⟩
      have hle := list_nodup_length_le hnewU_nd hsub_er
      rw [List.length_erase_of_mem hu_in, huBase_len] at hle
      omega
    have := hmin D'
    omega
  -- Step 2: General checker for any Nodup even-length rem' covering U' = (U \ {u}) ∪ {b}.
  have u'_H_empty : ∀ x y : Fin (2 * m),
      (x = b ∨ (2 * t ≤ x.val ∧ x ≠ u)) →
      (y = b ∨ (2 * t ≤ y.val ∧ y ≠ u)) →
      x ≠ y → ¬ (P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1) := by
    intro x y hx hy hxy hH
    rcases hx with rfl | ⟨hx_ge, hxu⟩ <;> rcases hy with rfl | ⟨hy_ge, hyu⟩
    · exact hxy rfl
    · exact hb_no_H y hy_ge hyu hH
    · exact hb_no_H x hx_ge hxu ⟨hH.2, hH.1⟩
    · by_cases hlt : x.val < y.val
      · exact hUH x y hx_ge hlt hH
      · have hgt : y.val < x.val := by
          have : x.val ≠ y.val := fun h => hxy (Fin.ext h)
          omega
        exact hUH y x hy_ge hgt ⟨hH.2, hH.1⟩
  have build_M_and_check : ∀ (rem' : List (Fin (2 * m)))
      (hnd' : rem'.Nodup) (hev' : rem'.length % 2 = 0)
      (hsub' : ∀ x ∈ rem', x = b ∨ (2 * t ≤ x.val ∧ x ≠ u))
      (hcov' : ∀ x : Fin (2 * m), (x = b ∨ (2 * t ≤ x.val ∧ x ≠ u)) → x ∈ rem'),
      ∃ M : Matching (2 * m),
        (∀ x y : Fin (2 * m), (x, y) ∈ adjPairs rem' → M.partner x = y ∧ M.partner y = x) ∧
        (∀ x ∈ rem', M.partner x ∈ rem' ∧ M.partner x ≠ x) ∧
        (∀ x y : Fin (2 * m), x ∈ rem' → y ∈ rem' → isKBlockingPair P' M (m - 1) x y →
          False → False) ∧
        (∀ x y : Fin (2 * m), isKBlockingPair P' M (m - 1) x y → x ∈ rem' ∧ y ∈ rem') := by
    intro rem' hnd' hev' hsub' hcov'
    let ps := (u, a) :: (otherPairs ++ adjPairs rem')
    have hps_verts : pairsVerts ps = u :: a :: (pairsVerts otherPairs ++ rem') := by
      simp only [ps, pairsVerts, pairsVerts_append, pairsVerts_adjPairs rem' hev']
    have hps_nd : (pairsVerts ps).Nodup := by
      rw [hps_verts, List.nodup_cons, List.nodup_cons, List.nodup_append]
      have h_rem_disj : ∀ x ∈ pairsVerts otherPairs, x ∉ rem' := by
        intro x hx hxr
        have hx1 := ((hother_verts x).mp hx).1
        have hx2 := ((hother_verts x).mp hx).2
        rcases hsub' x hxr with rfl | ⟨hge, _⟩
        · exact hx2 hb_div
        · omega
      have hu_nmem_rem : u ∉ rem' := fun h => by
        rcases hsub' u h with heq | ⟨_, hne⟩
        · exact hub_ne heq
        · exact hne rfl
      have ha_nmem_rem : a ∉ rem' := fun h => by
        rcases hsub' a h with heq | ⟨hge, _⟩
        · exact hba_ne heq.symm
        · omega
      refine ⟨fun hm => ?_, fun hm => ?_, hother_spec.1, hnd', fun x hx y hy hxy => h_rem_disj x hx (hxy ▸ hy)⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hua_ne rfl
        · rcases List.mem_append.mp hm with hm | hm
          · exact hu_nmem_other hm
          · exact hu_nmem_rem hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact ha_nmem_other hm
        · exact ha_nmem_rem hm
    let M := matchingOfPairs ps hps_nd
    have hM_imm : ∀ x : Fin (2 * m), x ∉ rem' → P'.rank x (M.partner x) ≤ m - 1 := by
      intro x hx_nmem
      have hx_verts : x ∈ pairsVerts ((u, a) :: otherPairs) := by
        by_cases hxu : x = u
        · simp [pairsVerts, hxu]
        · by_cases hxa : x = a
          · simp [pairsVerts, hxa]
          · by_cases hxb : x = b
            · exact absurd (hcov' x (Or.inl hxb)) hx_nmem
            · by_cases hxge : 2 * t ≤ x.val
              · exact absurd (hcov' x (Or.inr ⟨hxge, hxu⟩)) hx_nmem
              · have hxdiv : x.val / 2 ≠ ia := fun hdiv => by
                  have hxab : x = a ∨ x = b := by
                    dsimp only [ia] at hdiv
                    dsimp only [b]
                    split
                    · by_cases hxev : x.val % 2 = 0
                      · left; exact Fin.ext (by omega)
                      · right; exact Fin.ext (by simp; omega)
                    · by_cases hxev : x.val % 2 = 0
                      · right; exact Fin.ext (by simp; omega)
                      · left; exact Fin.ext (by omega)
                  rcases hxab with rfl | rfl <;> contradiction
                simp only [pairsVerts, List.mem_cons]
                right; right
                exact (hother_verts x).mpr ⟨by omega, hxdiv⟩
      simp only [pairsVerts, List.mem_cons] at hx_verts
      rcases hx_verts with rfl | rfl | hx_other
      · have hpa := pairPartner_of_mem ps x a hps_nd (List.mem_cons_self)
        change P'.rank x (pairPartner ps x) ≤ m - 1
        rw [hpa.1]; exact hua_r
      · have hpa := pairPartner_of_mem ps u x hps_nd (List.mem_cons_self)
        change P'.rank x (pairPartner ps x) ≤ m - 1
        rw [hpa.2]; exact hau_r
      · obtain ⟨p, hp_mem, hpor⟩ := mem_pair_of_mem_pairsVerts hx_other
        rcases hpor with rfl | rfl
        · have hp_ps : (p.1, p.2) ∈ ps := List.mem_cons_of_mem _ (List.mem_append_left _ hp_mem)
          have hpa := pairPartner_of_mem ps p.1 p.2 hps_nd hp_ps
          change P'.rank p.1 (pairPartner ps p.1) ≤ m - 1
          rw [hpa.1]
          exact (hother_H p hp_mem).2.1
        · have hp_ps : (p.1, p.2) ∈ ps := List.mem_cons_of_mem _ (List.mem_append_left _ hp_mem)
          have hpa := pairPartner_of_mem ps p.1 p.2 hps_nd hp_ps
          change P'.rank p.2 (pairPartner ps p.2) ≤ m - 1
          rw [hpa.2]
          exact (hother_H p hp_mem).2.2
    refine ⟨M, ?_, ?_, fun _ _ _ _ _ h => h, ?_⟩
    · intro x y hxy
      exact pairPartner_of_mem ps x y hps_nd (List.mem_cons_of_mem _ (List.mem_append_right _ hxy))
    · intro x hx
      have hx_ps : x ∈ pairsVerts ps := by
        rw [hps_verts]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
      have hspec := pairPartner_cons_mem ps x hps_nd hx_ps
      have hmem_rem : M.partner x ∈ rem' := by
        rcases hspec.2.2.2 with hmem_p | hmem_p
        · have : (x, M.partner x) ∈ adjPairs rem' := by
            rcases List.mem_cons.mp hmem_p with heq | hm_t
            · have : x = u := congrArg Prod.fst heq
              subst this
              exfalso; have := hsub' x hx; omega
            · rcases List.mem_append.mp hm_t with hm1 | hm2
              · exfalso
                have hx_o := (mem_pairsVerts_of_mem hm1).1
                have := (hother_verts x).mp hx_o
                rcases hsub' x hx with rfl | ⟨hge, _⟩
                · exact this.2 hb_div
                · omega
              · exact hm2
          have hm_pv := (mem_pairsVerts_of_mem this).2
          rwa [pairsVerts_adjPairs rem' hev'] at hm_pv
        · rcases List.mem_cons.mp hmem_p with heq | hm_t
          · have : x = a := congrArg Prod.snd heq
            subst this
            exfalso; rcases hsub' x hx with heq' | ⟨hge, _⟩
            · exact hba_ne heq'.symm
            · omega
          · rcases List.mem_append.mp hm_t with hm1 | hm2
            · exfalso
              have hx_o := (mem_pairsVerts_of_mem hm1).2
              have := (hother_verts x).mp hx_o
              rcases hsub' x hx with rfl | ⟨hge, _⟩
              · exact this.2 hb_div
              · omega
            · have hm_pv := (mem_pairsVerts_of_mem hm2).1
              rwa [pairsVerts_adjPairs rem' hev'] at hm_pv
      exact ⟨hmem_rem, hspec.2.2.1⟩
    · intro x y ⟨hxy, _, h1, h2⟩
      constructor
      · apply Classical.byContradiction; intro hx
        have hmx := hM_imm x hx
        have hpos := (P'.valid.2.1 x y hxy.symm).1
        omega
      · apply Classical.byContradiction; intro hy
        have hmy := hM_imm y hy
        have hpos := (P'.valid.2.1 y x hxy).1
        omega
  -- Split on Pivot 1 (u = z) vs Pivot 2 (u ≠ z)
  have ht1 : t ≤ m - 1 := by omega
  let u0List := uBaseList m t ht1
  have hu0_nd : u0List.Nodup := nodup_uBaseList m t ht1
  have hu0_len : u0List.length = 2 * m - 2 * t - 1 := by
    have := uBaseList_length m t ht1
    dsimp [u0List]
    omega
  by_cases huz : u = z
  · -- Pivot 1: u = z
    have hu0_ge2 : 2 ≤ u0List.length := by rw [hu0_len]; omega
    let w0 := u0List[0]'(by omega)
    let w1 := u0List[1]'(by omega)
    have hw01_ne : w0 ≠ w1 := fun heq => by
      have := nodup_getElem_inj_local hu0_nd 0 1 (by omega) (by omega) heq
      omega
    obtain ⟨wStar, hwStar_mem, hwStar_ne⟩ :
        ∃ wStar ∈ u0List, P'.rank b wStar ≠ 2 * m - 1 := by
      by_cases h0 : P'.rank b w0 = 2 * m - 1
      · refine ⟨w1, List.getElem_mem _, fun h1 => ?_⟩
        exact hw01_ne (P'.valid.2.2 b w0 w1 (h0.trans h1.symm))
      · exact ⟨w0, List.getElem_mem _, h0⟩
    let uRest := u0List.erase wStar
    have huRest_nd : uRest.Nodup := hu0_nd.erase wStar
    have huRest_mem : ∀ x, x ∈ uRest ↔ 2 * t ≤ x.val ∧ x.val < 2 * m - 1 ∧ x ≠ wStar := fun x => by
      dsimp only [uRest]
      rw [List.Nodup.mem_erase_iff hu0_nd, mem_uBaseList]
      exact ⟨fun ⟨hne, h1, h2⟩ => ⟨h1, h2, hne⟩, fun ⟨h1, h2, hne⟩ => ⟨hne, h1, h2⟩⟩
    have hbw_ne : b ≠ wStar := fun heq => by
      have := ((mem_uBaseList m t ht1 wStar).mp hwStar_mem).1
      rw [← heq] at this; omega
    have hb_nmem_uRest : b ∉ uRest := fun h => by
      have := ((huRest_mem b).mp h).1; omega
    let rem' := b :: wStar :: uRest
    have hrem_nd : rem'.Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, fun h => ((huRest_mem wStar).mp h).2.2 rfl, huRest_nd⟩
      rcases List.mem_cons.mp hm with heq | hm
      · exact hbw_ne heq
      · exact hb_nmem_uRest hm
    have hrem_ev : rem'.length % 2 = 0 := by
      have hlen_er := List.length_erase_of_mem hwStar_mem
      dsimp only [rem', uRest]
      simp only [List.length_cons]
      omega
    have hrem_sub : ∀ x ∈ rem', x = b ∨ (2 * t ≤ x.val ∧ x ≠ u) := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl rfl
      · rcases List.mem_cons.mp hx with rfl | hx
        · have hx' := (mem_uBaseList m t ht1 x).mp hwStar_mem
          exact Or.inr ⟨hx'.1, fun h => by
            have := congrArg Fin.val (h.trans huz); simp only [z] at this; omega⟩
        · have hx' := (huRest_mem x).mp hx
          exact Or.inr ⟨hx'.1, fun h => by
            have := congrArg Fin.val (h.trans huz); simp only [z] at this; omega⟩
    have hrem_cov : ∀ x : Fin (2 * m), (x = b ∨ (2 * t ≤ x.val ∧ x ≠ u)) → x ∈ rem' := fun x hx => by
      rcases hx with rfl | ⟨hx_ge, hxu⟩
      · exact List.mem_cons_self
      · by_cases hxw : x = wStar
        · rw [hxw]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · have hxlt : x.val < 2 * m - 1 := by
            have : x.val ≠ 2 * m - 1 := fun h => hxu (huz ▸ Fin.ext (by simp [z]; exact h))
            omega
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((huRest_mem x).mpr ⟨hx_ge, hxlt, hxw⟩))
    obtain ⟨M, hM_adj, hM_rem, _, hM_bp_rem⟩ := build_M_and_check rem' hrem_nd hrem_ev hrem_sub hrem_cov
    have hM_bw : M.partner b = wStar ∧ M.partner wStar = b :=
      hM_adj b wStar List.mem_cons_self
    have hrem_le2m2 : ∀ x ∈ rem', P'.rank x (M.partner x) ≤ 2 * m - 2 := fun x hx => by
      have hM_x := hM_rem x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hM_bw.1]
        have := (P'.valid.2.1 b wStar hbw_ne.symm).2
        omega
      · have hx_lt : x.val < 2 * m - 1 := by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ((mem_uBaseList m t ht1 x).mp hwStar_mem).2
          · exact ((huRest_mem x).mp hx).2.1
        have hx_ge : 2 * t ≤ x.val := by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ((mem_uBaseList m t ht1 x).mp hwStar_mem).1
          · exact ((huRest_mem x).mp hx).1
        have hrxz : P'.rank x z = 2 * m - 1 := hCaseIb x hx_ge hx_lt
        have hMx_nz : M.partner x ≠ z := fun h => by
          rw [h] at hM_x
          rcases hrem_sub z hM_x.1 with heq | ⟨_, hne⟩
          · exact absurd (congrArg Fin.val heq) (by simp [z]; omega)
          · exact hne huz.symm
        have hne_r : P'.rank x (M.partner x) ≠ P'.rank x z := fun heq =>
          hMx_nz (P'.valid.2.2 x (M.partner x) z heq)
        have hle := (P'.valid.2.1 x (M.partner x) hM_x.2).2
        omega
    apply hno
    refine ⟨M, fun x y hbp => ?_⟩
    obtain ⟨hx_r, hy_r⟩ := hM_bp_rem x y hbp
    have hrx := hrem_le2m2 x hx_r
    have hry := hrem_le2m2 y hy_r
    have hrx' : P'.rank x y ≤ m - 1 := by have := hbp.2.2.1; omega
    have hry' : P'.rank y x ≤ m - 1 := by have := hbp.2.2.2; omega
    exact u'_H_empty x y (hrem_sub x hx_r) (hrem_sub y hy_r) hbp.1 ⟨hrx', hry'⟩
  · -- Pivot 2: u ∈ U \ {z}
    have hu_lt : u.val < 2 * m - 1 := by
      have : u.val ≠ 2 * m - 1 := fun h => huz (Fin.ext (by simp [z]; exact h))
      omega
    have hu_mem0 : u ∈ u0List := (mem_uBaseList m t ht1 u).mpr ⟨hu, hu_lt⟩
    by_cases hbz : P'.rank b z ≤ 2 * m - 2
    · -- Subcase 2a: r_b(z) ≤ 2m - 2 -> pair (b, z) + arbitrary PM on U \ {u, z}
      let uRest := u0List.erase u
      have huRest_nd : uRest.Nodup := hu0_nd.erase u
      have huRest_mem : ∀ x, x ∈ uRest ↔ 2 * t ≤ x.val ∧ x.val < 2 * m - 1 ∧ x ≠ u := fun x => by
        dsimp only [uRest]
        rw [List.Nodup.mem_erase_iff hu0_nd, mem_uBaseList]
        exact ⟨fun ⟨hne, h1, h2⟩ => ⟨h1, h2, hne⟩, fun ⟨h1, h2, hne⟩ => ⟨hne, h1, h2⟩⟩
      have hbz_ne : b ≠ z := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
      have hb_nmem : b ∉ uRest := fun h => by have := ((huRest_mem b).mp h).1; omega
      have hz_nmem : z ∉ uRest := fun h => by have := ((huRest_mem z).mp h).2.1; simp [z] at this
      let rem' := b :: z :: uRest
      have hrem_nd : rem'.Nodup := by
        rw [List.nodup_cons, List.nodup_cons]
        exact ⟨fun hm => by rcases List.mem_cons.mp hm with heq | h; exact hbz_ne heq; exact hb_nmem h,
          hz_nmem, huRest_nd⟩
      have hrem_ev : rem'.length % 2 = 0 := by
        have hlen_er := List.length_erase_of_mem hu_mem0
        dsimp only [rem', uRest]; simp only [List.length_cons]; omega
      have hrem_sub : ∀ x ∈ rem', x = b ∨ (2 * t ≤ x.val ∧ x ≠ u) := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl rfl
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨by simp [z]; omega, fun h => huz h.symm⟩
          · have hx' := (huRest_mem x).mp hx; exact Or.inr ⟨hx'.1, hx'.2.2⟩
      have hrem_cov : ∀ x : Fin (2 * m), (x = b ∨ (2 * t ≤ x.val ∧ x ≠ u)) → x ∈ rem' := fun x hx => by
        rcases hx with rfl | ⟨hx_ge, hxu⟩
        · exact List.mem_cons_self
        · by_cases hxz : x = z
          · rw [hxz]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · have hxlt : x.val < 2 * m - 1 := by
              have : x.val ≠ 2 * m - 1 := fun h => hxz (Fin.ext (by simp [z]; exact h))
              omega
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((huRest_mem x).mpr ⟨hx_ge, hxlt, hxu⟩))
      obtain ⟨M, hM_adj, hM_rem, _, hM_bp_rem⟩ := build_M_and_check rem' hrem_nd hrem_ev hrem_sub hrem_cov
      have hM_bz : M.partner b = z ∧ M.partner z = b := hM_adj b z List.mem_cons_self
      have hrest_prop : ∀ x ∈ uRest, P'.rank x (M.partner x) ≤ 2 * m - 2 ∧ P'.rank x z = 2 * m - 1 := by
        intro x hx
        have hx' := (huRest_mem x).mp hx
        have hrxz : P'.rank x z = 2 * m - 1 := hCaseIb x hx'.1 hx'.2.1
        have hM_x := hM_rem x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
        have hMx_nz : M.partner x ≠ z := fun h => by
          have : x = b := by rw [← M.involution x, h, hM_bz.2]
          rw [this] at hx'; omega
        have hne_r : P'.rank x (M.partner x) ≠ P'.rank x z := fun heq =>
          hMx_nz (P'.valid.2.2 x (M.partner x) z heq)
        have hle := (P'.valid.2.1 x (M.partner x) hM_x.2).2
        change P'.rank x (M.partner x) ≤ 2 * m - 2 ∧ P'.rank x z = 2 * m - 1
        exact ⟨by omega, hrxz⟩
      apply hno
      refine ⟨M, fun x y hbp => ?_⟩
      obtain ⟨hx_r, hy_r⟩ := hM_bp_rem x y hbp
      have hx_orig := hx_r
      have hy_orig := hy_r
      rcases List.mem_cons.mp hx_r with rfl | hx_r <;> rcases List.mem_cons.mp hy_r with rfl | hy_r
      · exact hbp.1 rfl
      · rcases List.mem_cons.mp hy_r with rfl | hy_rest
        · exact hbp.2.1 hM_bz.1
        · have hry := (hrest_prop y hy_rest).1
          have h1 := hbp.2.2.1; have h2 := hbp.2.2.2
          rw [hM_bz.1] at h1
          exact u'_H_empty b y (Or.inl rfl) (hrem_sub y hy_orig) hbp.1 ⟨by omega, by omega⟩
      · rcases List.mem_cons.mp hx_r with rfl | hx_rest
        · exact hbp.2.1 hM_bz.2
        · have hrx := (hrest_prop x hx_rest).1
          have h1 := hbp.2.2.1; have h2 := hbp.2.2.2
          rw [hM_bz.1] at h2
          exact u'_H_empty x b (hrem_sub x hx_orig) (Or.inl rfl) hbp.1 ⟨by omega, by omega⟩
      · rcases List.mem_cons.mp hx_r with rfl | hx_rest <;> rcases List.mem_cons.mp hy_r with rfl | hy_rest
        · exact hbp.1 rfl
        · have hry := (hrest_prop y hy_rest).1
          have hrz := (hrest_prop y hy_rest).2
          have h2 := hbp.2.2.2; rw [hrz] at h2; omega
        · have hrx := (hrest_prop x hx_rest).1
          have hrz := (hrest_prop x hx_rest).2
          have h1 := hbp.2.2.1; rw [hrz] at h1; omega
        · have hrx := (hrest_prop x hx_rest).1
          have hry := (hrest_prop y hy_rest).1
          have h1 := hbp.2.2.1; have h2 := hbp.2.2.2
          exact u'_H_empty x y (hrem_sub x hx_orig) (hrem_sub y hy_orig) hbp.1 ⟨by omega, by omega⟩
    · -- Subcase 2b: r_b(z) = 2m - 1 -> find y ∈ U0 \ {u} with r_y(u) = m, pair (y, z) + arbitrary PM on (U \ {u, y, z}) ∪ {b}
      have hbz_eq : P'.rank b z = 2 * m - 1 := by
        have hbd := (P'.valid.2.1 b z (fun h => by
          have := congrArg Fin.val h; simp [z] at this; omega)).2
        omega
      -- Pigeonhole to get preimage y ∈ u0List with y ≠ u and P'.rank y u = m
      let f : Fin (2 * m) → Fin (2 * m) := fun v =>
        if hv : 2 * t ≤ v.val ∧ v.val < 2 * m - 1 then
          (caseIb_partner_of_agent hm ht P' hno hM1 hUH hCaseIb v hv.1 hv.2).choose
        else v
      have hf_spec : ∀ v ∈ u0List, f v ∈ u0List ∧ f v ≠ v ∧ P'.rank v (f v) = m ∧
          P'.rank (f v) v ≤ m - 1 ∧
          (∀ w ∈ u0List, w ≠ v → w ≠ f v → m ≤ P'.rank (f v) w) := by
        intro v hv
        have hv' := (mem_uBaseList m t ht1 v).mp hv
        have hch := (caseIb_partner_of_agent hm ht P' hno hM1 hUH hCaseIb v hv'.1 hv'.2).choose_spec
        have hfeq : f v = (caseIb_partner_of_agent hm ht P' hno hM1 hUH hCaseIb v hv'.1 hv'.2).choose := by
          simp only [f, hv', and_self, dite_true]
        rw [hfeq]
        refine ⟨(mem_uBaseList m t ht1 _).mpr ⟨hch.1, hch.2.1⟩, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2.1, ?_⟩
        intro w hw hwv hwx
        have hw' := (mem_uBaseList m t ht1 w).mp hw
        exact hch.2.2.2.2.2.1 w hw'.1 hw'.2 hwv hwx
      have hf_inj : ∀ v1 ∈ u0List, ∀ v2 ∈ u0List, f v1 = f v2 → v1 = v2 := by
        intro v1 hv1 v2 hv2 heq
        have hs1 := hf_spec v1 hv1
        have hs2 := hf_spec v2 hv2
        apply Classical.byContradiction
        intro hne
        have hlt := hs2.2.2.2.2 v1 hv1 hne (heq ▸ hs1.2.1.symm)
        have hle := hs1.2.2.2.1
        rw [heq] at hle
        omega
      obtain ⟨y, hy_mem0, hy_fu⟩ : ∃ y ∈ u0List, f y = u := by
        apply Classical.byContradiction
        intro hnone
        have hsub_er : ∀ x ∈ u0List.map f, x ∈ u0List.erase u := by
          intro x hx
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
          have hne : f v ≠ u := fun h => hnone ⟨v, hv, h⟩
          exact (List.Nodup.mem_erase_iff hu0_nd).mpr ⟨hne, (hf_spec v hv).1⟩
        have hnd_map : (u0List.map f).Nodup := nodup_map_inj_on f hu0_nd hf_inj
        have hle := list_nodup_length_le hnd_map hsub_er
        rw [List.length_map, List.length_erase_of_mem hu_mem0] at hle
        omega
      have hy_spec := hf_spec y hy_mem0
      have hyu_ne : y ≠ u := by rw [← hy_fu]; exact hy_spec.2.1.symm
      have hyu_rm : P'.rank y u = m := by rw [← hy_fu]; exact hy_spec.2.2.1
      have hy_in_er : y ∈ u0List.erase u := (List.Nodup.mem_erase_iff hu0_nd).mpr ⟨hyu_ne, hy_mem0⟩
      let uRest2 := (u0List.erase u).erase y
      have huRest2_nd : uRest2.Nodup := (hu0_nd.erase u).erase y
      have huRest2_mem : ∀ x, x ∈ uRest2 ↔
          2 * t ≤ x.val ∧ x.val < 2 * m - 1 ∧ x ≠ u ∧ x ≠ y := fun x => by
        dsimp only [uRest2]
        rw [List.Nodup.mem_erase_iff (hu0_nd.erase u), List.Nodup.mem_erase_iff hu0_nd, mem_uBaseList]
        constructor
        · rintro ⟨hxy, hxu, h1, h2⟩; exact ⟨h1, h2, hxu, hxy⟩
        · rintro ⟨h1, h2, hxu, hxy⟩; exact ⟨hxy, hxu, h1, h2⟩
      have hy_info := (mem_uBaseList m t ht1 y).mp hy_mem0
      have hyz_ne : y ≠ z := fun h => by subst h; simp [z] at hy_info
      have hyb_ne : y ≠ b := fun h => by subst h; omega
      have hzb_ne : z ≠ b := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
      have hy_nmem : y ∉ uRest2 := fun h => ((huRest2_mem y).mp h).2.2.2 rfl
      have hz_nmem : z ∉ uRest2 := fun h => by have := ((huRest2_mem z).mp h).2.1; simp [z] at this
      have hb_nmem : b ∉ uRest2 := fun h => by have := ((huRest2_mem b).mp h).1; omega
      let rem' := y :: z :: b :: uRest2
      have hrem_nd : rem'.Nodup := by
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, fun hm => ?_, hb_nmem, huRest2_nd⟩
        · rcases List.mem_cons.mp hm with heq | hm
          · exact hyz_ne heq
          · rcases List.mem_cons.mp hm with heq | hm
            · exact hyb_ne heq
            · exact hy_nmem hm
        · rcases List.mem_cons.mp hm with heq | hm
          · exact hzb_ne heq
          · exact hz_nmem hm
      have hrem_ev : rem'.length % 2 = 0 := by
        have hlen1 := List.length_erase_of_mem hu_mem0
        have hlen2 := List.length_erase_of_mem hy_in_er
        dsimp only [rem', uRest2]; simp only [List.length_cons]; omega
      have hrem_sub : ∀ x ∈ rem', x = b ∨ (2 * t ≤ x.val ∧ x ≠ u) := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr ⟨hy_info.1, hyu_ne⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨by simp [z]; omega, fun h => huz h.symm⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inl rfl
            · have hx' := (huRest2_mem x).mp hx; exact Or.inr ⟨hx'.1, hx'.2.2.1⟩
      have hrem_cov : ∀ x : Fin (2 * m), (x = b ∨ (2 * t ≤ x.val ∧ x ≠ u)) → x ∈ rem' := fun x hx => by
        rcases hx with rfl | ⟨hx_ge, hxu⟩
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · by_cases hxy : x = y
          · rw [hxy]; exact List.mem_cons_self
          · by_cases hxz : x = z
            · rw [hxz]; exact List.mem_cons_of_mem _ List.mem_cons_self
            · have hxlt : x.val < 2 * m - 1 := by
                have : x.val ≠ 2 * m - 1 := fun h => hxz (Fin.ext (by simp [z]; exact h))
                omega
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                ((huRest2_mem x).mpr ⟨hx_ge, hxlt, hxu, hxy⟩)))
      obtain ⟨M, hM_adj, hM_rem, _, hM_bp_rem⟩ := build_M_and_check rem' hrem_nd hrem_ev hrem_sub hrem_cov
      have hM_yz : M.partner y = z ∧ M.partner z = y := hM_adj y z List.mem_cons_self
      have hbu_prop : ∀ x ∈ b :: uRest2, P'.rank x (M.partner x) ≤ 2 * m - 2 ∧ P'.rank x z = 2 * m - 1 := by
        intro x hx
        have hrxz : P'.rank x z = 2 * m - 1 := by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hbz_eq
          · have hx' := (huRest2_mem x).mp hx; exact hCaseIb x hx'.1 hx'.2.1
        have hM_x := hM_rem x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
        have hMx_nz : M.partner x ≠ z := fun h => by
          have heq_y : x = y := by rw [← M.involution x, h, hM_yz.2]
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hyb_ne heq_y.symm
          · exact ((huRest2_mem x).mp hx).2.2.2 heq_y
        have hne_r : P'.rank x (M.partner x) ≠ P'.rank x z := fun heq =>
          hMx_nz (P'.valid.2.2 x (M.partner x) z heq)
        have hle := (P'.valid.2.1 x (M.partner x) hM_x.2).2
        change P'.rank x (M.partner x) ≤ 2 * m - 2 ∧ P'.rank x z = 2 * m - 1
        exact ⟨by omega, hrxz⟩
      have hyz_r : P'.rank y z = 2 * m - 1 := hCaseIb y hy_info.1 hy_info.2
      have hrem_H : ∀ x y' : Fin (2 * m), x ∈ y :: z :: b :: uRest2 → y' ∈ y :: z :: b :: uRest2 →
          x ≠ y' → ¬ (P'.rank x y' ≤ m - 1 ∧ P'.rank y' x ≤ m - 1) :=
        fun x y' hx hy hne => u'_H_empty x y' (hrem_sub x hx) (hrem_sub y' hy) hne
      have hu_nmem : u ∉ y :: z :: b :: uRest2 := fun hum => by
        rcases hrem_sub u hum with heq | ⟨_, hne⟩
        · exact hub_ne heq
        · exact hne rfl
      exact pivot2_subcase2b_contradiction hm P' hno M y z u uRest2 b hM_bp_rem hM_yz
        hyz_r hyu_rm hbu_prop hrem_H hu_nmem

private theorem pairsVerts_map {n : Nat} (f : Fin n → Fin n) :
    ∀ ps : List (Fin n × Fin n), pairsVerts (ps.map (fun p => (f p.1, f p.2))) = (pairsVerts ps).map f
  | [] => rfl
  | p :: ps => by
    simp only [List.map_cons, pairsVerts, pairsVerts_map f ps]

/-- **Ultra-Rigid Case Ib Normal Form (`even_ultra_ib_normal_form`, Theorems 1–4)**:
    For every `m ≥ 3` and `P` admitting NO `(m - 1)`-stable matching, there exist
    `t` (`m - 2 ≤ 2 * t` and `t ≤ m - 2`) and a relabeling `e` (`P' := P.reindex e`)
    satisfying all `even_case1_ib_normal_form` conditions **plus** zero `H_{m-1}`-edges
    between `U = {2t, ..., 2m - 1}` and `V(M₁) = {0, ..., 2t - 1}`. -/
theorem even_ultra_ib_normal_form {m : Nat} (hm : 3 ≤ m) (P : PrefProfile (2 * m))
    (hno : ¬ admitsKStable P (m - 1)) :
    ∃ (t : Nat) (_ht_lb : m - 2 ≤ 2 * t) (_ht_ub : t ≤ m - 2) (e : FinEquiv (2 * m)),
      let P' := P.reindex e
      let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
      (∀ i : Nat, (hi : i < t) →
        P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
        P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1) ∧
      (∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
        ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1)) ∧
      (∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
        ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1)) ∧
      (∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
        P'.rank u z = 2 * m - 1) ∧
      (∀ i : Nat, (hi : i < t) →
        P'.rank z ⟨2 * i, by omega⟩ < P'.rank z ⟨2 * i + 1, by omega⟩) ∧
      (∀ i : Nat, (hi : i + 1 < t) →
        P'.rank z ⟨2 * i, by omega⟩ < P'.rank z ⟨2 * i + 2, by omega⟩) ∧
      (∀ u : Nat, 2 * t ≤ u → (hu : u + 1 < 2 * m - 1) →
        P'.rank z ⟨u, by omega⟩ < P'.rank z ⟨u + 1, by omega⟩) := by
  obtain ⟨D, hD_min⟩ := minUMaxHDecomp_exists P
  obtain ⟨hU_ge4, z0, hz0_U, hz0_iso⟩ := even_enemy_avoidance_dichotomy_of_decomp (by omega) P hno D
  have hcnt := maxHDecomp_counts D
  let t := D.pairs.length
  have ht_ub : t ≤ m - 2 := by dsimp [t]; omega
  obtain ⟨e, hM1, hUH, hIso, hsb1, hsb2, hsb3⟩ :=
    even_case1_normal_form_of_decomp (by omega) P D hU_ge4 ht_ub z0 hz0_U hz0_iso
  let P' := P.reindex e
  have hno' : ¬ admitsKStable P' (m - 1) := fun had =>
    hno ((admitsKStable_reindex P e (m - 1)).mp had)
  obtain ⟨hIb, ht_lb⟩ := even_caseIb_2t_ge_m_minus_2 hm ht_ub P' hno' hM1 hUH hIso
  have hmin' : ∀ D' : MaxHDecomp P', 2 * m - 2 * t ≤ D'.U.length := by
    intro D'
    let D_pull : MaxHDecomp P := {
      pairs := D'.pairs.map (fun p => (e.toFun p.1, e.toFun p.2))
      U := D'.U.map e.toFun
      pairs_H := fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have hqH := D'.pairs_H q hq
        exact ⟨fun h => hqH.1 (e.injective h), hqH.2.1, hqH.2.2⟩
      U_nodup := nodup_map_inj_on e.toFun D'.U_nodup (fun _ _ _ _ => e.injective)
      verts_nodup := by
        rw [pairsVerts_map]
        exact nodup_map_inj_on e.toFun D'.verts_nodup (fun _ _ _ _ => e.injective)
      disjoint_UV := fun x hx hxv => by
        obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
        rw [pairsVerts_map] at hxv
        obtain ⟨y', hy', hy_eq⟩ := List.mem_map.mp hxv
        have hxy : y' = x' := e.injective hy_eq
        exact D'.disjoint_UV x' hx' (hxy ▸ hy')
      cover_all := fun x => by
        have hx' := e.right_inv x
        rcases D'.cover_all (e.invFun x) with hU | hV
        · left; rw [← hx']; exact List.mem_map_of_mem hU
        · right; rw [← hx', pairsVerts_map]; exact List.mem_map_of_mem hV
      U_H_empty := fun u hu v hv huv => by
        obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
        obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
        exact D'.U_H_empty u' hu' v' hv' (fun h => huv (congrArg e.toFun h))
    }
    have hle := hD_min D_pull
    have hlen_pull : D_pull.U.length = D'.U.length := List.length_map _
    dsimp [t]
    omega
  have hpiv := even_pivot_lemmas hm ht_ub P' hno' hmin' hM1 hUH hIb
  exact ⟨t, ht_lb, ht_ub, e, hM1, hUH, hpiv, hIb, hsb1, hsb2, hsb3⟩

/-- **Strengthened Normal Form for `3 ≤ m` (`even_case1_ib_normal_form`)**:
    Combines `even_case1_normal_form`, `even_caseIa_kill`, and `even_caseIb_2t_ge_m_minus_2`:
    for every `m ≥ 3` and `P` admitting NO `(m - 1)`-stable matching, there exist
    **`t` with `m - 2 ≤ 2 * t` and `t ≤ m - 2`** and a relabeling `e` (`P' := P.reindex e`)
    satisfying Case Ib (`∀ u ∈ U \ {z}, P'.rank u z = 2 * m - 1`) and all exact SAT tie-breakers. -/
theorem even_case1_ib_normal_form {m : Nat} (hm : 3 ≤ m) (P : PrefProfile (2 * m))
    (hno : ¬ admitsKStable P (m - 1)) :
    ∃ (t : Nat) (_ht_lb : m - 2 ≤ 2 * t) (_ht_ub : t ≤ m - 2) (e : FinEquiv (2 * m)),
      let P' := P.reindex e
      let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
      (∀ i : Nat, (hi : i < t) →
        P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
        P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1) ∧
      (∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
        ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1)) ∧
      (∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
        P'.rank u z = 2 * m - 1) ∧
      (∀ i : Nat, (hi : i < t) →
        P'.rank z ⟨2 * i, by omega⟩ < P'.rank z ⟨2 * i + 1, by omega⟩) ∧
      (∀ i : Nat, (hi : i + 1 < t) →
        P'.rank z ⟨2 * i, by omega⟩ < P'.rank z ⟨2 * i + 2, by omega⟩) ∧
      (∀ u : Nat, 2 * t ≤ u → (hu : u + 1 < 2 * m - 1) →
        P'.rank z ⟨u, by omega⟩ < P'.rank z ⟨u + 1, by omega⟩) := by
  obtain ⟨t, ht_ub, e, hM1, hUH, hIso, hsb1, hsb2, hsb3⟩ :=
    even_case1_normal_form (by omega) P hno
  have hno' : ¬ admitsKStable (P.reindex e) (m - 1) := fun had =>
    hno ((admitsKStable_reindex P e (m - 1)).mp had)
  obtain ⟨hIb, ht_lb⟩ := even_caseIb_2t_ge_m_minus_2 hm ht_ub (P.reindex e) hno' hM1 hUH hIso
  exact ⟨t, ht_lb, ht_ub, e, hM1, hUH, hIb, hsb1, hsb2, hsb3⟩

end StableRoommates
