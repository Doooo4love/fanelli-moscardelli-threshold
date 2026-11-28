/-
  Problem2_Upper_Tutte.lean
  Formalizes Lovasz's (1975) constructive proof of Tutte's 1-Factor Theorem for finite
  graphs on `Fin n` (`n` even) in pure Lean 4 core (`Init`), zero external libraries,
  zero `sorry`, zero `native_decide`.
-/
module

public import FanelliMoscardelli.Problem2_Defs

@[expose] public section

namespace StableRoommates

theorem list_filter_length_le {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) →
      (l.filter p).length ≤ (l.filter q).length
  | [], _ => by simp
  | x :: xs, hsub => by
    have ih := list_filter_length_le (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
    by_cases hpx : p x = true
    · have hqx : q x = true := hsub x List.mem_cons_self hpx
      simp [hpx, hqx]
      omega
    · have hpf : p x = false := Bool.eq_false_iff.mpr hpx
      cases hqx : q x <;> simp [hpf, hqx] <;> omega

theorem list_filter_length_lt {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) →
      (∃ a ∈ l, p a = false ∧ q a = true) →
      (l.filter p).length < (l.filter q).length
  | [], _, ⟨_, hmem, _⟩ => by cases hmem
  | x :: xs, hsub, ⟨a, hmem, hpa, hqa⟩ => by
    have hsub_xs : ∀ y ∈ xs, p y = true → q y = true :=
      fun y hy => hsub y (List.mem_cons_of_mem _ hy)
    have hle_xs : (xs.filter p).length ≤ (xs.filter q).length :=
      list_filter_length_le hsub_xs
    cases List.mem_cons.mp hmem with
    | inl hxa =>
      subst hxa
      simp [hpa, hqa]
      omega
    | inr hxs =>
      have hlt_xs := list_filter_length_lt hsub_xs ⟨a, hxs, hpa, hqa⟩
      by_cases hpx : p x = true
      · have hqx : q x = true := hsub x List.mem_cons_self hpx
        simp [hpx, hqx]
        omega
      · have hpf : p x = false := Bool.eq_false_iff.mpr hpx
        cases hqx : q x <;> simp [hpf, hqx] <;> omega

theorem list_nodup_length_le {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => by simp
  | u :: us, l2, hnd, hs => by
    have hu : u ∈ l2 := hs u List.mem_cons_self
    have hnd_us := (List.nodup_cons.mp hnd).2
    have hnot_u := (List.nodup_cons.mp hnd).1
    have hs_us : ∀ z ∈ us, z ∈ l2.erase u := fun z hz => by
      have hzu : z ≠ u := fun h => hnot_u (h ▸ hz)
      exact List.mem_erase_of_ne hzu |>.mpr (hs z (List.mem_cons_of_mem _ hz))
    have hlen_us := list_nodup_length_le hnd_us hs_us
    have hler : (l2.erase u).length + 1 = l2.length := by
      rw [List.length_erase_of_mem hu]
      have := List.length_pos_of_mem hu
      omega
    simp only [List.length_cons]
    omega

/-- Empty (all-single) matching on `N` agents. -/
def idMatching (N : Nat) : Matching N where
  partner := id
  involution _ := rfl

/-- Add an edge `{a, b}` between two distinct fixed points `a ≠ b` of `M`. -/
def addEdgeMatching {N : Nat} (M : Matching N) (a b : Fin N) (hab : a ≠ b)
    (ha : M.partner a = a) (hb : M.partner b = b) : Matching N where
  partner i := if i = a then b else if i = b then a else M.partner i
  involution i := by
    dsimp only
    by_cases hia : i = a
    · subst hia
      simp
    · by_cases hib : i = b
      · subst hib
        simp [hab]
      · simp only [hia, hib, ite_false]
        have hMa : M.partner i ≠ a := fun h => by
          have := congrArg M.partner h
          rw [M.involution, ha] at this
          exact hia this
        have hMb : M.partner i ≠ b := fun h => by
          have := congrArg M.partner h
          rw [M.involution, hb] at this
          exact hib this
        simp [hMa, hMb, M.involution i]

private theorem t_ite_pos {γ : Type} {P : Prop} [Decidable P] (h : P) (x y : γ) :
    (if P then x else y) = x := by
  split <;> simp_all

private theorem t_ite_neg {γ : Type} {P : Prop} [Decidable P] (h : ¬P) (x y : γ) :
    (if P then x else y) = y := by
  split <;> simp_all

/-- Symmetric irreflexive graph on `Fin n`, represented by a boolean adjacency matrix. -/
structure BoolGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ x y : Fin n, adj x y = adj y x
  irrefl : ∀ x : Fin n, adj x x = false

/-- A matching `M : Matching n` is a perfect matching of `G` iff every vertex is matched
    along an edge of `G`. -/
def IsPM {n : Nat} (G : BoolGraph n) (M : Matching n) : Prop :=
  ∀ x : Fin n, M.partner x ≠ x ∧ G.adj x (M.partner x) = true

/-- A Tutte witness for `G` having no perfect matching: a barrier set `S` and a partition
    `comps` of `Fin n \ S` with no `G`-edges between distinct components and strictly more
    odd components than `|S|`. -/
structure TutteWitness {n : Nat} (G : BoolGraph n) where
  S : List (Fin n)
  comps : List (List (Fin n))
  S_nodup : S.Nodup
  comps_nonempty_nodup : ∀ C ∈ comps, C ≠ [] ∧ C.Nodup
  comps_disjoint_S : ∀ C ∈ comps, ∀ x ∈ C, x ∉ S
  comps_cover : ∀ x : Fin n, x ∉ S → ∃ C ∈ comps, x ∈ C
  comps_pairwise_disjoint :
    ∀ i j : Nat, (hi : i < comps.length) → (hj : j < comps.length) → i ≠ j →
      ∀ x ∈ comps[i], x ∉ comps[j]
  comps_no_cross_edge :
    ∀ i j : Nat, (hi : i < comps.length) → (hj : j < comps.length) → i ≠ j →
      ∀ x ∈ comps[i], ∀ y ∈ comps[j], G.adj x y = false
  odd_gt : S.length < (comps.filter (fun C => C.length % 2 == 1)).length

/-! ### 1. Building a `Matching n` from Disjoint Pairs -/

def pairPartner {n : Nat} (pairs : List (Fin n × Fin n)) (x : Fin n) : Fin n :=
  match pairs with
  | [] => x
  | (a, b) :: rest => if x = a then b else if x = b then a else pairPartner rest x

def pairsVerts {n : Nat} (pairs : List (Fin n × Fin n)) : List (Fin n) :=
  match pairs with
  | [] => []
  | (a, b) :: rest => a :: b :: pairsVerts rest

theorem pairPartner_not_mem {n : Nat} :
    ∀ (pairs : List (Fin n × Fin n)) (x : Fin n),
      x ∉ pairsVerts pairs → pairPartner pairs x = x
  | [], _, _ => rfl
  | (a, b) :: rest, x, hnot => by
    simp only [pairsVerts, List.mem_cons, not_or] at hnot
    simp only [pairPartner, hnot.1, hnot.2.1, ite_false]
    exact pairPartner_not_mem rest x hnot.2.2

theorem pairPartner_mem_spec {n : Nat} (G : BoolGraph n) :
    ∀ (pairs : List (Fin n × Fin n)),
      (pairsVerts pairs).Nodup →
      (∀ p ∈ pairs, G.adj p.1 p.2 = true) →
      ∀ x ∈ pairsVerts pairs,
        pairPartner pairs (pairPartner pairs x) = x ∧
        pairPartner pairs x ≠ x ∧
        G.adj x (pairPartner pairs x) = true
  | [], _, _, _, hx => by cases hx
  | (a, b) :: rest, hnd, hadj, x, hx => by
    simp only [pairsVerts] at hnd hx
    have hnd_a := List.nodup_cons.mp hnd
    have hnd_b := List.nodup_cons.mp hnd_a.2
    have hab : a ≠ b := fun h => hnd_a.1 (h ▸ List.mem_cons_self)
    have ha_rest : a ∉ pairsVerts rest := fun h => hnd_a.1 (List.mem_cons_of_mem _ h)
    have hb_rest : b ∉ pairsVerts rest := hnd_b.1
    have hadj_ab : G.adj a b = true := hadj (a, b) List.mem_cons_self
    have hadj_rest : ∀ p ∈ rest, G.adj p.1 p.2 = true :=
      fun p hp => hadj p (List.mem_cons_of_mem _ hp)
    have ih := pairPartner_mem_spec G rest hnd_b.2 hadj_rest
    rcases List.mem_cons.mp hx with hxa | hx
    · subst hxa
      simp only [pairPartner, ite_true]
      exact ⟨by simp [hab.symm], hab.symm, hadj_ab⟩
    · rcases List.mem_cons.mp hx with hxb | hx
      · subst hxb
        simp only [pairPartner, hab.symm, ite_false, ite_true]
        refine ⟨by simp, hab, ?_⟩
        rw [G.symm]; exact hadj_ab
      · have hxa : x ≠ a := fun h => ha_rest (h ▸ hx)
        have hxb : x ≠ b := fun h => hb_rest (h ▸ hx)
        have hx_ih := ih x hx
        have hpx_in : pairPartner rest x ∈ pairsVerts rest := by
          apply Classical.byContradiction
          intro hnot
          have hfp := pairPartner_not_mem rest (pairPartner rest x) hnot
          rw [hx_ih.1] at hfp
          exact hx_ih.2.1 hfp.symm
        have hpx_a : pairPartner rest x ≠ a := fun h => ha_rest (h ▸ hpx_in)
        have hpx_b : pairPartner rest x ≠ b := fun h => hb_rest (h ▸ hpx_in)
        simp only [pairPartner, hxa, hxb, hpx_a, hpx_b, ite_false]
        exact hx_ih

def pmOfPairs {n : Nat} (G : BoolGraph n) (pairs : List (Fin n × Fin n))
    (hnd : (pairsVerts pairs).Nodup)
    (hadj : ∀ p ∈ pairs, G.adj p.1 p.2 = true)
    (hcov : ∀ x : Fin n, x ∈ pairsVerts pairs) :
    { M : Matching n // IsPM G M } :=
  ⟨{ partner := pairPartner pairs
     involution := fun x => (pairPartner_mem_spec G pairs hnd hadj x (hcov x)).1 },
   fun x => (pairPartner_mem_spec G pairs hnd hadj x (hcov x)).2⟩

/-! ### 2. Complete Graph Base Case & Iteration Helpers -/

private theorem pm_of_complete {n : Nat} (G : BoolGraph n) (heven : n % 2 = 0)
    (hcomp : ∀ x y : Fin n, x ≠ y → G.adj x y = true) :
    ∃ M : Matching n, IsPM G M := by
  let pf : Fin n → Fin n := fun x =>
    ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by
      split <;> omega⟩
  have hinv : ∀ x : Fin n, pf (pf x) = x := fun x => by
    apply Fin.ext
    dsimp only [pf]
    split <;> split <;> omega
  have hne : ∀ x : Fin n, pf x ≠ x := fun x h => by
    have hv := congrArg Fin.val h
    dsimp only [pf] at hv
    split at hv <;> omega
  exact ⟨{ partner := pf, involution := hinv }, fun x => ⟨hne x, hcomp x (pf x) (hne x).symm⟩⟩

/-! ### 3. Lovász Alternating Walk Lemma (`lovasz_switch`) -/

private def addEdgeGraph {n : Nat} (G : BoolGraph n) (u v : Fin n) (huv : u ≠ v) : BoolGraph n where
  adj x y := G.adj x y || (x == u && y == v) || (x == v && y == u)
  symm x y := by
    rw [G.symm x y]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ((h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
      · left; left; exact h
      · right; exact ⟨rfl, rfl⟩
      · left; right; exact ⟨rfl, rfl⟩
    · rintro ((h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
      · left; left; exact h
      · right; exact ⟨rfl, rfl⟩
      · left; right; exact ⟨rfl, rfl⟩
  irrefl x := by
    rw [G.irrefl x, Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro h
    rcases Bool.or_eq_true _ _ |>.mp h with h1 | h1
    · rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨hxu, hxv⟩
      exact huv ((beq_iff_eq.mp hxu).symm.trans (beq_iff_eq.mp hxv))
    · rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨hxv, hxu⟩
      exact huv ((beq_iff_eq.mp hxu).symm.trans (beq_iff_eq.mp hxv))

private def edgeCount {n : Nat} (G : BoolGraph n) : Nat :=
  ((List.finRange n).map (fun x => ((List.finRange n).filter (fun y => G.adj x y)).length)).sum

private theorem list_sum_map_le {α : Type} (f : α → Nat) (c : Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => by simp
  | x :: xs, hle => by
    have h1 : f x ≤ c := hle x List.mem_cons_self
    have h2 : (xs.map f).sum ≤ xs.length * c :=
      list_sum_map_le f c xs (fun y hy => hle y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem list_sum_map_lt {α : Type} {f g : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) → (∃ a ∈ l, f a < g a) →
      (l.map f).sum < (l.map g).sum
  | [], _, ⟨_, hmem, _⟩ => by cases hmem
  | x :: xs, hle, ⟨a, hmem, hlt⟩ => by
    have hle_xs : ∀ y ∈ xs, f y ≤ g y := fun y hy => hle y (List.mem_cons_of_mem _ hy)
    have hsum_le : ∀ (l : List α), (∀ y ∈ l, f y ≤ g y) → (l.map f).sum ≤ (l.map g).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons z zs ih =>
        have h1 := hl z List.mem_cons_self
        have h2 := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        simp [List.map_cons, List.sum_cons]; omega
    rcases List.mem_cons.mp hmem with rfl | hmem
    · have h2 := hsum_le xs hle_xs
      simp only [List.map_cons, List.sum_cons]
      omega
    · have h1 := hle x List.mem_cons_self
      have h2 := list_sum_map_lt hle_xs ⟨a, hmem, hlt⟩
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem edgeCount_le {n : Nat} (G : BoolGraph n) : edgeCount G ≤ n * n := by
  unfold edgeCount
  calc
    ((List.finRange n).map (fun x => ((List.finRange n).filter (fun y => G.adj x y)).length)).sum
        ≤ (List.finRange n).length * n := by
          apply list_sum_map_le
          intro x _
          calc
            ((List.finRange n).filter (fun y => G.adj x y)).length
                ≤ (List.finRange n).length := List.length_filter_le _ _
            _ = n := List.length_finRange
    _ = n * n := by rw [List.length_finRange]

private theorem edgeCount_addEdge_lt {n : Nat} (G : BoolGraph n) (u v : Fin n)
    (huv : u ≠ v) (hno : G.adj u v = false) :
    edgeCount G < edgeCount (addEdgeGraph G u v huv) := by
  unfold edgeCount
  apply list_sum_map_lt
  · intro x _
    apply list_filter_length_le
    intro y _ hy
    simp [addEdgeGraph, hy]
  · refine ⟨u, List.mem_finRange u, ?_⟩
    apply list_filter_length_lt
    · intro y _ hy
      simp [addEdgeGraph, hy]
    · refine ⟨v, List.mem_finRange v, hno, ?_⟩
      simp [addEdgeGraph]

private def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

private theorem iter_succ_inner {α : Type} (f : α → α) :
    ∀ (k : Nat) (x : α), iter f (k + 1) x = iter f k (f x)
  | 0, _ => rfl
  | k + 1, x => by
    change f (iter f (k + 1) x) = f (iter f k (f x))
    rw [iter_succ_inner f k x]

private theorem iter_add {α : Type} (f : α → α) :
    ∀ (p q : Nat) (x : α), iter f (p + q) x = iter f p (iter f q x)
  | p, 0, x => rfl
  | p, q + 1, x => by
    rw [← Nat.add_assoc]
    change f (iter f (p + q) x) = iter f p (f (iter f q x))
    rw [iter_add f p q x, ← iter_succ_inner f p (iter f q x)]
    rfl

private theorem inv_iterate_cancel {n : Nat} (f g : Fin n → Fin n)
    (hfg : ∀ x, f (g x) = x) :
    ∀ (k : Nat) (x : Fin n), iter f k (iter g k x) = x
  | 0, _ => rfl
  | k + 1, x => by
    change iter f (k + 1) (g (iter g k x)) = x
    rw [iter_succ_inner f k (g (iter g k x)), hfg, inv_iterate_cancel f g hfg k x]

private theorem M1_iterate_T {n : Nat} (M1 M2 : Matching n) :
    ∀ (k : Nat) (x : Fin n),
      M1.partner (iter (fun z => M2.partner (M1.partner z)) k x) =
        iter (fun z => M1.partner (M2.partner z)) k (M1.partner x)
  | 0, _ => rfl
  | k + 1, x => by
    change M1.partner (M2.partner (M1.partner (iter (fun z => M2.partner (M1.partner z)) k x))) =
      M1.partner (M2.partner (iter (fun z => M1.partner (M2.partner z)) k (M1.partner x)))
    rw [M1_iterate_T M1 M2 k x]

private theorem fin_orbit_period {n : Nat} (f : Fin n → Fin n) (hinj : ∀ x y, f x = f y → x = y)
    (b : Fin n) :
    ∃ L : Nat, 1 ≤ L ∧ L ≤ n ∧ iter f L b = b ∧
      ∀ p q : Nat, p < q → q < L → iter f p b ≠ iter f q b := by
  have hnot_inj : ¬ ∀ i j : Fin (n + 1), iter f i.val b = iter f j.val b → i = j := by
    intro h
    let imgs := (List.finRange (n + 1)).map (fun i : Fin (n + 1) => iter f i.val b)
    have hnd : imgs.Nodup := by
      clear hinj
      have hfn : ∀ l : List (Fin (n + 1)), l.Nodup →
          (∀ i j : Fin (n + 1), iter f i.val b = iter f j.val b → i = j) →
          (l.map (fun i : Fin (n + 1) => iter f i.val b)).Nodup := by
        intro l hl heq
        induction l with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
          rw [List.map_cons, List.nodup_cons]
          rw [List.nodup_cons] at hl
          refine ⟨?_, ih hl.2⟩
          simp only [List.mem_map]
          rintro ⟨y, hy, hxy⟩
          exact hl.1 ((heq y x hxy).symm ▸ hy)
      exact hfn _ (List.nodup_finRange (n + 1)) h
    have hlen : (List.finRange n).length < imgs.length := by
      simp [imgs]
    have hle : ∀ {l1 l2 : List (Fin n)}, l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length := by
      intro l1
      induction l1 with
      | nil => intros; simp
      | cons u us ih =>
        intro l2 hnd1 hsub1
        have hu := hsub1 u List.mem_cons_self
        have hnd_u := List.nodup_cons.mp hnd1
        have hsub_u : ∀ z ∈ us, z ∈ l2.erase u := fun z hz =>
          List.mem_erase_of_ne (fun (h : z = u) => hnd_u.1 (h ▸ hz)) |>.mpr (hsub1 z (List.mem_cons_of_mem _ hz))
        have ih_len := ih hnd_u.2 hsub_u
        have hler : (l2.erase u).length + 1 = l2.length := by
          rw [List.length_erase_of_mem hu]
          have := List.length_pos_of_mem hu
          omega
        simp only [List.length_cons]
        omega
    have hsub : ∀ z ∈ imgs, z ∈ List.finRange n := fun z _ => List.mem_finRange z
    have hle' := hle hnd hsub
    rw [List.length_finRange] at hle'
    simp only [imgs, List.length_map, List.length_finRange] at hle'
    omega
  have hex : ∃ i j : Nat, i < j ∧ j ≤ n ∧ iter f i b = iter f j b := by
    apply Classical.byContradiction
    intro hno
    apply hnot_inj
    intro i j heq
    by_cases hlt : i.val < j.val
    · exact absurd ⟨i.val, j.val, hlt, by omega, heq⟩ hno
    · by_cases hgt : j.val < i.val
      · exact absurd ⟨j.val, i.val, hgt, by omega, heq.symm⟩ hno
      · exact Fin.ext (by omega)
  have iter_inj : ∀ (k : Nat) (x y : Fin n), iter f k x = iter f k y → x = y := by
    intro k
    induction k with
    | zero => intro x y h; exact h
    | succ k ih =>
      intro x y h
      exact ih x y (hinj _ _ h)
  have hex_pos : ∃ d : Nat, 1 ≤ d ∧ d ≤ n ∧ iter f d b = b := by
    obtain ⟨i, j, hij, hjn, heq⟩ := hex
    refine ⟨j - i, by omega, by omega, ?_⟩
    have heq' : iter f i (iter f (j - i) b) = iter f i b := by
      rw [← iter_add f i (j - i) b, show i + (j - i) = j by omega]
      exact heq.symm
    exact iter_inj i _ _ heq'
  have hmin : ∀ k : Nat, (∃ d, 1 ≤ d ∧ d ≤ k ∧ iter f d b = b) →
      ∃ L, 1 ≤ L ∧ L ≤ k ∧ iter f L b = b ∧ ∀ d, 1 ≤ d → d < L → iter f d b ≠ b := by
    intro k
    induction k with
    | zero => intro ⟨d, hd1, hd0, _⟩; omega
    | succ k ih =>
      intro ⟨d, hd1, hdk, hfd⟩
      by_cases hprev : ∃ d', 1 ≤ d' ∧ d' ≤ k ∧ iter f d' b = b
      · obtain ⟨L, hL1, hLk, hLb, hLmin⟩ := ih hprev
        exact ⟨L, hL1, by omega, hLb, hLmin⟩
      · have hdeq : d = k + 1 := by
          apply Classical.byContradiction
          intro hne
          exact hprev ⟨d, hd1, by omega, hfd⟩
        subst hdeq
        refine ⟨k + 1, by omega, Nat.le_refl _, hfd, ?_⟩
        intro d' hd'1 hd'lt hfd'
        exact hprev ⟨d', hd'1, by omega, hfd'⟩
  obtain ⟨L, hL1, hLn, hLb, hLmin⟩ := hmin n hex_pos
  refine ⟨L, hL1, hLn, hLb, ?_⟩
  intro p q hpq hqL heq
  have heq' : iter f p (iter f (q - p) b) = iter f p b := by
    rw [← iter_add f p (q - p) b, show p + (q - p) = q by omega]
    exact heq.symm
  exact hLmin (q - p) (by omega) (by omega) (iter_inj p _ _ heq')

private def altWalk {n : Nat} (M1 M2 : Matching n) (b : Fin n) : Nat → Fin n
  | 0 => b
  | k + 1 => if k % 2 = 0 then M1.partner (altWalk M1 M2 b k) else M2.partner (altWalk M1 M2 b k)

private theorem altWalk_even {n : Nat} (M1 M2 : Matching n) (b : Fin n) :
    ∀ i : Nat, altWalk M1 M2 b (2 * i) = iter (fun z => M2.partner (M1.partner z)) i b
  | 0 => rfl
  | i + 1 => by
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega]
    simp only [altWalk, show (2 * i + 1) % 2 = 1 by omega, show (2 * i) % 2 = 0 by omega,
      ite_true]
    rw [altWalk_even M1 M2 b i]
    rfl

private theorem altWalk_odd {n : Nat} (M1 M2 : Matching n) (b : Fin n) (i : Nat) :
    altWalk M1 M2 b (2 * i + 1) = M1.partner (altWalk M1 M2 b (2 * i)) := by
  simp [altWalk, show (2 * i) % 2 = 0 by omega]

private theorem altWalk_inj {n : Nat} (M1 M2 : Matching n)
    (hfp1 : ∀ x : Fin n, M1.partner x ≠ x)
    (hfp2 : ∀ x : Fin n, M2.partner x ≠ x)
    (b : Fin n) (L : Nat) (_hLb : iter (fun z => M2.partner (M1.partner z)) L b = b)
    (hTinj : ∀ p q : Nat, p < q → q < L →
      iter (fun z => M2.partner (M1.partner z)) p b ≠ iter (fun z => M2.partner (M1.partner z)) q b) :
    ∀ i j : Nat, i < j → j < 2 * L → altWalk M1 M2 b i ≠ altWalk M1 M2 b j := by
  let T : Fin n → Fin n := fun z => M2.partner (M1.partner z)
  let Tinv : Fin n → Fin n := fun z => M1.partner (M2.partner z)
  have hTTinv : ∀ x, T (Tinv x) = x := fun x => by
    dsimp only [T, Tinv]; rw [M1.involution, M2.involution]
  have hTinvT : ∀ x, Tinv (T x) = x := fun x => by
    dsimp only [T, Tinv]; rw [M2.involution, M1.involution]
  have hno_odd : ∀ p q : Nat, p < L → q < L → iter T p b ≠ M1.partner (iter T q b) := by
    intro p q hp hq heq
    have hM1b : iter T (p + q) b = M1.partner b := by
      rw [show p + q = q + p by omega, iter_add T q p b, heq, M1_iterate_T M1 M2 q b,
          inv_iterate_cancel T Tinv hTTinv q (M1.partner b)]
    let r := p + q
    by_cases hr : r % 2 = 0
    · let s := r / 2
      have hrs : r = 2 * s := by omega
      have hfix : M1.partner (iter T s b) = iter T s b := by
        rw [M1_iterate_T M1 M2 s b, ← hM1b]
        change iter Tinv s (iter T r b) = iter T s b
        rw [hrs, show 2 * s = s + s by omega, iter_add T s s b,
            inv_iterate_cancel Tinv T hTinvT s (iter T s b)]
      exact hfp1 (iter T s b) hfix
    · let s := r / 2
      have hrs : r = 2 * s + 1 := by omega
      have hM1s : M1.partner (iter T s b) = iter T (s + 1) b := by
        rw [M1_iterate_T M1 M2 s b, ← hM1b]
        change iter Tinv s (iter T r b) = iter T (s + 1) b
        rw [hrs, show 2 * s + 1 = s + (s + 1) by omega, iter_add T s (s + 1) b,
            inv_iterate_cancel Tinv T hTinvT s (iter T (s + 1) b)]
      have hfix : M2.partner (iter T (s + 1) b) = iter T (s + 1) b := by
        have hstep : M2.partner (M1.partner (iter T s b)) = iter T (s + 1) b := rfl
        rwa [hM1s] at hstep
      exact hfp2 (iter T (s + 1) b) hfix
  intro i j hij hjL heq
  have hi2 := Nat.div_add_mod i 2
  have hj2 := Nat.div_add_mod j 2
  let pi := i / 2
  let pj := j / 2
  have hpi : pi < L := by omega
  have hpj : pj < L := by omega
  by_cases him : i % 2 = 0 <;> by_cases hjm : j % 2 = 0
  · have hieq : i = 2 * pi := by omega
    have hjeq : j = 2 * pj := by omega
    rw [hieq, hjeq, altWalk_even, altWalk_even] at heq
    exact hTinj pi pj (by omega) hpj heq
  · have hieq : i = 2 * pi := by omega
    have hjeq : j = 2 * pj + 1 := by omega
    rw [hieq, hjeq, altWalk_odd, altWalk_even, altWalk_even] at heq
    exact hno_odd pi pj hpi hpj heq
  · have hieq : i = 2 * pi + 1 := by omega
    have hjeq : j = 2 * pj := by omega
    rw [hieq, hjeq, altWalk_odd, altWalk_even, altWalk_even] at heq
    exact hno_odd pj pi hpj hpi heq.symm
  · have hieq : i = 2 * pi + 1 := by omega
    have hjeq : j = 2 * pj + 1 := by omega
    rw [hieq, hjeq, altWalk_odd, altWalk_odd, altWalk_even, altWalk_even] at heq
    have hinv := congrArg M1.partner heq
    rw [M1.involution, M1.involution] at hinv
    exact hTinj pi pj (by omega) hpj hinv

private theorem lovasz_switch {n : Nat} (G : BoolGraph n)
    (a b c d : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hdb : d ≠ b) (hda : d ≠ a) (hdc : d ≠ c)
    (hGba : G.adj b a = true) (hGbc : G.adj b c = true)
    (hno_ac : G.adj a c = false) (hno_bd : G.adj b d = false)
    (M1 : Matching n) (hM1 : IsPM (addEdgeGraph G a c hac) M1)
    (M2 : Matching n) (hM2 : IsPM (addEdgeGraph G b d hdb.symm) M2) :
    ∃ M : Matching n, IsPM G M := by
  by_cases hM1ac : M1.partner a = c
  · by_cases hM2bd : M2.partner b = d
    · let T : Fin n → Fin n := fun z => M2.partner (M1.partner z)
      have hTinj : ∀ x y, T x = T y → x = y := fun x y hxy => by
        dsimp only [T] at hxy
        have h1 := congrArg M2.partner hxy
        rw [M2.involution, M2.involution] at h1
        have h2 := congrArg M1.partner h1
        rw [M1.involution, M1.involution] at h2
        exact h2
      obtain ⟨L, hL1, hLn, hLb, hTper⟩ := fin_orbit_period T hTinj b
      let w := altWalk M1 M2 b
      have hw_inj : ∀ i j : Nat, i < j → j < 2 * L → w i ≠ w j :=
        altWalk_inj M1 M2 (fun x => (hM1 x).1) (fun x => (hM2 x).1) b L hLb hTper
      have hw_2L : w (2 * L) = b := by
        dsimp only [w]; rw [altWalk_even]; exact hLb
      have hw_last : w (2 * L - 1) = d := by
        have h1 : M2.partner (w (2 * L - 1)) = b := by
          dsimp only [w]
          rw [show 2 * L - 1 = 2 * (L - 1) + 1 by omega, altWalk_odd]
          have h2 : M2.partner (M1.partner (altWalk M1 M2 b (2 * (L - 1)))) =
              iter T L b := by
            rw [altWalk_even, show L = (L - 1) + 1 by omega]
            rfl
          rw [h2, hLb]
        have h2 := congrArg M2.partner h1
        rw [M2.involution, hM2bd] at h2
        exact h2
      have hM1c : M1.partner c = a := by rw [← hM1ac, M1.involution]
      have hM2d : M2.partner d = b := by rw [← hM2bd, M2.involution]
      have hM1_edge_G : ∀ x : Fin n, x ≠ a → x ≠ c → G.adj x (M1.partner x) = true := by
        intro x hxa hxc
        have h := (hM1 x).2
        simp only [addEdgeGraph, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with (h | ⟨rfl, _⟩) | ⟨rfl, _⟩
        · exact h
        · exact absurd rfl hxa
        · exact absurd rfl hxc
      have hM2_edge_G : ∀ x : Fin n, x ≠ b → x ≠ d → G.adj x (M2.partner x) = true := by
        intro x hxb hxd
        have h := (hM2 x).2
        simp only [addEdgeGraph, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with (h | ⟨rfl, _⟩) | ⟨rfl, _⟩
        · exact h
        · exact absurd rfl hxb
        · exact absurd rfl hxd
      by_cases hhit : ∃ k : Nat, k < 2 * L ∧ (w k = a ∨ w k = c)
      · -- Case 2b: find smallest k0 < 2*L with w k0 ∈ {a, c}
        have hmin_hit : ∀ m : Nat, (∃ k, k ≤ m ∧ (w k = a ∨ w k = c)) →
            ∃ k0, k0 ≤ m ∧ (w k0 = a ∨ w k0 = c) ∧
              ∀ k, k < k0 → w k ≠ a ∧ w k ≠ c := by
          intro m
          induction m with
          | zero =>
            intro ⟨k, hk0, hwk⟩
            have : k = 0 := by omega
            subst this
            exact ⟨0, Nat.le_refl 0, hwk, fun k hk => by omega⟩
          | succ m ih =>
            intro ⟨k, hkm, hwk⟩
            by_cases hprev : ∃ k', k' ≤ m ∧ (w k' = a ∨ w k' = c)
            · obtain ⟨k0, hk0m, hwk0, hmin0⟩ := ih hprev
              exact ⟨k0, by omega, hwk0, hmin0⟩
            · have hkeq : k = m + 1 := by
                apply Classical.byContradiction
                intro hne
                exact hprev ⟨k, by omega, hwk⟩
              subst hkeq
              refine ⟨m + 1, Nat.le_refl _, hwk, ?_⟩
              intro k' hk'
              exact ⟨fun h => hprev ⟨k', by omega, Or.inl h⟩,
                     fun h => hprev ⟨k', by omega, Or.inr h⟩⟩
        obtain ⟨k, hkL, hwk⟩ := hhit
        obtain ⟨k0, hk0_le, hwk0, hk0_min⟩ := hmin_hit (2 * L - 1) ⟨k, by omega, hwk⟩
        have hk0_ne0 : k0 ≠ 0 := by
          intro h0; subst h0
          change b = a ∨ b = c at hwk0
          rcases hwk0 with hba | hbc'
          · exact hab hba.symm
          · exact hbc hbc'
        have hk0_even : k0 % 2 = 0 := by
          apply Classical.byContradiction
          intro hodd
          let i := k0 / 2
          have hk0_eq : k0 = 2 * i + 1 := by omega
          have hprev_ac : w (2 * i) = a ∨ w (2 * i) = c := by
            have hwodd : w k0 = M1.partner (w (2 * i)) := by
              rw [hk0_eq]; exact altWalk_odd M1 M2 b i
            have hinv := congrArg M1.partner hwodd
            rw [M1.involution] at hinv
            rcases hwk0 with ha | hc
            · right; rw [← hinv, ha, hM1ac]
            · left; rw [← hinv, hc, hM1c]
          have hlt : 2 * i < k0 := by omega
          rcases hprev_ac with ha | hc
          · exact (hk0_min (2 * i) hlt).1 ha
          · exact (hk0_min (2 * i) hlt).2 hc
        let t := k0 / 2
        have hk0_eq : k0 = 2 * t := by omega
        have ht1 : 1 ≤ t := by omega
        have htL : t < L := by omega
        let x := w (2 * t)
        let y := w (2 * t + 1)
        have hx_ac : x = a ∨ x = c := by dsimp [x]; rw [← hk0_eq]; exact hwk0
        have hy_eq : y = M1.partner x := by dsimp [x, y]; exact altWalk_odd M1 M2 b t
        have hy_ac : y = a ∨ y = c := by
          rw [hy_eq]
          rcases hx_ac with ha | hc
          · right; rw [ha, hM1ac]
          · left; rw [hc, hM1c]
        have hy_ne_d : y ≠ d := by
          rcases hy_ac with ha | hc
          · rw [ha]; exact hda.symm
          · rw [hc]; exact hdc.symm
        have h2t1_lt : 2 * t + 1 < 2 * L - 1 := by
          have hne : 2 * t + 1 ≠ 2 * L - 1 := by
            intro heq
            apply hy_ne_d
            dsimp [y]; rw [heq]; exact hw_last
          omega
        -- Build M: on {w 0..w (2t+1)}, (b, y) and M2 on {w 1..w (2t)}; outside, M1
        let inSeg (z : Fin n) : Bool :=
          (List.range (2 * t + 2)).any (fun idx => w idx == z)
        have inSeg_iff : ∀ z : Fin n, inSeg z = true ↔ ∃ idx, idx ≤ 2 * t + 1 ∧ w idx = z := by
          intro z
          simp only [inSeg, List.any_eq_true, List.mem_range, beq_iff_eq]
          constructor
          · rintro ⟨idx, hlt, rfl⟩; exact ⟨idx, by omega, rfl⟩
          · rintro ⟨idx, hle, rfl⟩; exact ⟨idx, by omega, rfl⟩
        let partnerF (z : Fin n) : Fin n :=
          if z = b then y
          else if z = y then b
          else if inSeg z then M2.partner z
          else M1.partner z
        have hb_ne_y : b ≠ y := by
          rcases hy_ac with ha | hc
          · rw [ha]; exact hab.symm
          · rw [hc]; exact hbc
        have hw_seg_M1 : ∀ idx ≤ 2 * t + 1, inSeg (M1.partner (w idx)) = true := by
          intro idx hidx
          rw [inSeg_iff]
          by_cases hev : idx % 2 = 0
          · refine ⟨idx + 1, by omega, ?_⟩
            dsimp only [w]
            rw [show idx = 2 * (idx / 2) by omega, altWalk_odd]
          · refine ⟨idx - 1, by omega, ?_⟩
            have h1 : w idx = M1.partner (w (idx - 1)) := by
              dsimp only [w]
              rw [show idx = 2 * (idx / 2) + 1 by omega, show 2 * (idx / 2) + 1 - 1 = 2 * (idx / 2) by omega]
              exact altWalk_odd M1 M2 b (idx / 2)
            rw [h1, M1.involution]
        have hw_mid_M2 : ∀ idx, 1 ≤ idx → idx ≤ 2 * t →
            ∃ idx', 1 ≤ idx' ∧ idx' ≤ 2 * t ∧ M2.partner (w idx) = w idx' := by
          intro idx h1 h2
          by_cases hev : idx % 2 = 0
          · refine ⟨idx - 1, by omega, by omega, ?_⟩
            have hstep : w idx = M2.partner (w (idx - 1)) := by
              let q := idx / 2
              have hq : idx = 2 * q := by omega
              have hq1 : 1 ≤ q := by omega
              dsimp only [w]
              rw [hq, show 2 * q - 1 = 2 * (q - 1) + 1 by omega, show q = (q - 1) + 1 by omega,
                  altWalk_even]
              change M2.partner (M1.partner (iter (fun z => M2.partner (M1.partner z)) (q - 1) b)) =
                M2.partner (altWalk M1 M2 b (2 * (q - 1) + 1))
              rw [← altWalk_even M1 M2 b (q - 1), ← altWalk_odd M1 M2 b (q - 1)]
            rw [hstep, M2.involution]
          · refine ⟨idx + 1, by omega, by omega, ?_⟩
            let q := idx / 2
            have hq : idx = 2 * q + 1 := by omega
            have hstep : w (idx + 1) = M2.partner (w idx) := by
              dsimp only [w]
              rw [hq, show (2 * q + 1) + 1 = 2 * (q + 1) by omega, altWalk_even]
              change M2.partner (M1.partner (iter (fun z => M2.partner (M1.partner z)) q b)) =
                M2.partner (altWalk M1 M2 b (2 * q + 1))
              rw [← altWalk_even M1 M2 b q, ← altWalk_odd M1 M2 b q]
            exact hstep.symm
        let M : Matching n := {
          partner := partnerF
          involution := fun z => by
            dsimp only [partnerF]
            by_cases hzb : z = b
            · subst hzb
              simp [hb_ne_y.symm]
            · by_cases hzy : z = y
              · subst hzy
                simp
              · rw [t_ite_neg hzb, t_ite_neg hzy]
                by_cases hseg : inSeg z = true
                · rw [t_ite_pos hseg]
                  obtain ⟨idx, hidx, hzw⟩ := (inSeg_iff z).mp hseg
                  have hidx1 : 1 ≤ idx := by
                    apply Classical.byContradiction
                    intro h0
                    have : idx = 0 := by omega
                    subst this; exact hzb hzw.symm
                  have hidx2t : idx ≤ 2 * t := by
                    apply Classical.byContradiction
                    intro hlast
                    have : idx = 2 * t + 1 := by omega
                    subst this; exact hzy hzw.symm
                  obtain ⟨idx', hidx'1, hidx'2t, hM2w⟩ := hw_mid_M2 idx hidx1 hidx2t
                  have hM2z_eq : M2.partner z = w idx' := by rw [← hzw, hM2w]
                  have hM2b : M2.partner z ≠ b := by
                    rw [hM2z_eq]
                    change w idx' ≠ w 0
                    intro heq
                    exact hw_inj 0 idx' (by omega) (by omega) heq.symm
                  have hM2y : M2.partner z ≠ y := by
                    rw [hM2z_eq]
                    change w idx' ≠ w (2 * t + 1)
                    intro heq
                    exact hw_inj idx' (2 * t + 1) (by omega) (by omega) heq
                  have hM2seg : inSeg (M2.partner z) = true := by
                    rw [inSeg_iff]
                    exact ⟨idx', by omega, hM2z_eq.symm⟩
                  rw [t_ite_neg hM2b, t_ite_neg hM2y, t_ite_pos hM2seg, M2.involution]
                · rw [t_ite_neg hseg]
                  have hM1_not_seg : inSeg (M1.partner z) = false := by
                    rw [Bool.eq_false_iff]
                    intro hmem
                    obtain ⟨idx, hidx, hzw⟩ := (inSeg_iff _).mp hmem
                    have hseg_z : inSeg z = true := by
                      have := hw_seg_M1 idx hidx
                      rw [hzw, M1.involution] at this
                      exact this
                    exact hseg hseg_z
                  have hM1b : M1.partner z ≠ b := by
                    intro h
                    apply hseg
                    have := hw_seg_M1 0 (by omega)
                    change inSeg (M1.partner b) = true at this
                    rwa [← h, M1.involution] at this
                  have hM1y : M1.partner z ≠ y := by
                    intro h
                    apply hseg
                    have := hw_seg_M1 (2 * t + 1) (by omega)
                    change inSeg (M1.partner y) = true at this
                    rwa [← h, M1.involution] at this
                  rw [t_ite_neg hM1b, t_ite_neg hM1y,
                      t_ite_neg (Bool.eq_false_iff.mp hM1_not_seg), M1.involution]
        }
        refine ⟨M, fun z => ?_⟩
        dsimp only [M, partnerF]
        by_cases hzb : z = b
        · subst hzb
          simp only [ite_true]
          refine ⟨hb_ne_y.symm, ?_⟩
          rcases hy_ac with ha | hc
          · rw [ha]; exact hGba
          · rw [hc]; exact hGbc
        · by_cases hzy : z = y
          · subst hzy
            rw [t_ite_neg hzb, t_ite_pos rfl]
            refine ⟨hb_ne_y, ?_⟩
            rw [G.symm]
            rcases hy_ac with ha | hc
            · rw [ha]; exact hGba
            · rw [hc]; exact hGbc
          · rw [t_ite_neg hzb, t_ite_neg hzy]
            by_cases hseg : inSeg z = true
            · rw [t_ite_pos hseg]
              refine ⟨(hM2 z).1, hM2_edge_G z hzb ?_⟩
              obtain ⟨idx, hidx, hzw⟩ := (inSeg_iff z).mp hseg
              intro hzd
              rw [hzd, ← hw_last] at hzw
              exact hw_inj idx (2 * L - 1) (by omega) (by omega) hzw
            · rw [t_ite_neg hseg]
              refine ⟨(hM1 z).1, hM1_edge_G z ?_ ?_⟩
              · intro hza
                apply hseg
                rw [inSeg_iff]
                rcases hx_ac with ha | hc
                · exact ⟨2 * t, by omega, by dsimp [x] at ha; rw [ha, hza]⟩
                · have hy_a : y = a := by
                    rcases hy_ac with hya | hyc
                    · exact hya
                    · exfalso; rw [hc, hyc] at hy_eq; exact (hM1 c).1 (by rw [← hy_eq])
                  exact ⟨2 * t + 1, by omega, by dsimp [y] at hy_a; rw [hy_a, hza]⟩
              · intro hzc
                apply hseg
                rw [inSeg_iff]
                rcases hx_ac with ha | hc
                · have hy_c : y = c := by
                    rcases hy_ac with hya | hyc
                    · exfalso; rw [ha, hya] at hy_eq; exact (hM1 a).1 (by rw [← hy_eq])
                    · exact hyc
                  exact ⟨2 * t + 1, by omega, by dsimp [y] at hy_c; rw [hy_c, hzc]⟩
                · exact ⟨2 * t, by omega, by dsimp [x] at hc; rw [hc, hzc]⟩
      · -- Case 2a: cycle of b misses a and c -> M1 on cycle, M2 outside
        let inCyc (z : Fin n) : Bool :=
          (List.range (2 * L)).any (fun idx => w idx == z)
        have inCyc_iff : ∀ z : Fin n, inCyc z = true ↔ ∃ idx, idx < 2 * L ∧ w idx = z := by
          intro z
          simp only [inCyc, List.any_eq_true, List.mem_range, beq_iff_eq]
        have hw_cyc_M1 : ∀ idx, idx < 2 * L → inCyc (M1.partner (w idx)) = true := by
          intro idx hidx
          rw [inCyc_iff]
          by_cases hev : idx % 2 = 0
          · refine ⟨idx + 1, by omega, ?_⟩
            dsimp only [w]
            rw [show idx = 2 * (idx / 2) by omega, altWalk_odd]
          · refine ⟨idx - 1, by omega, ?_⟩
            have h1 : w idx = M1.partner (w (idx - 1)) := by
              dsimp only [w]
              rw [show idx = 2 * (idx / 2) + 1 by omega, show 2 * (idx / 2) + 1 - 1 = 2 * (idx / 2) by omega]
              exact altWalk_odd M1 M2 b (idx / 2)
            rw [h1, M1.involution]
        have hw_cyc_M2 : ∀ idx, idx < 2 * L → inCyc (M2.partner (w idx)) = true := by
          intro idx hidx
          rw [inCyc_iff]
          by_cases hev : idx % 2 = 0
          · by_cases h0 : idx = 0
            · refine ⟨2 * L - 1, by omega, ?_⟩
              rw [h0]; change w (2 * L - 1) = M2.partner b
              rw [hw_last, hM2bd]
            · refine ⟨idx - 1, by omega, ?_⟩
              have hstep : w idx = M2.partner (w (idx - 1)) := by
                let q := idx / 2
                have hq : idx = 2 * q := by omega
                have hq1 : 1 ≤ q := by omega
                dsimp only [w]
                rw [hq, show 2 * q - 1 = 2 * (q - 1) + 1 by omega, show q = (q - 1) + 1 by omega,
                    altWalk_even]
                change M2.partner (M1.partner (iter (fun z => M2.partner (M1.partner z)) (q - 1) b)) =
                  M2.partner (altWalk M1 M2 b (2 * (q - 1) + 1))
                rw [← altWalk_even M1 M2 b (q - 1), ← altWalk_odd M1 M2 b (q - 1)]
              rw [hstep, M2.involution]
          · by_cases hlast : idx = 2 * L - 1
            · refine ⟨0, by omega, ?_⟩
              rw [hlast, hw_last, hM2d]; rfl
            · refine ⟨idx + 1, by omega, ?_⟩
              let q := idx / 2
              have hq : idx = 2 * q + 1 := by omega
              have hstep : w (idx + 1) = M2.partner (w idx) := by
                dsimp only [w]
                rw [hq, show (2 * q + 1) + 1 = 2 * (q + 1) by omega, altWalk_even]
                change M2.partner (M1.partner (iter (fun z => M2.partner (M1.partner z)) q b)) =
                  M2.partner (altWalk M1 M2 b (2 * q + 1))
                rw [← altWalk_even M1 M2 b q, ← altWalk_odd M1 M2 b q]
              exact hstep
        let M : Matching n := {
          partner := fun z => if inCyc z then M1.partner z else M2.partner z
          involution := fun z => by
            dsimp only
            by_cases hcyc : inCyc z = true
            · obtain ⟨idx, hidx, hzw⟩ := (inCyc_iff z).mp hcyc
              have hM1c' : inCyc (M1.partner z) = true := by rw [← hzw]; exact hw_cyc_M1 idx hidx
              rw [t_ite_pos hcyc, t_ite_pos hM1c', M1.involution]
            · have hM2c' : inCyc (M2.partner z) = false := by
                rw [Bool.eq_false_iff]
                intro hmem
                obtain ⟨idx, hidx, hzw⟩ := (inCyc_iff _).mp hmem
                apply hcyc
                have := hw_cyc_M2 idx hidx
                rwa [hzw, M2.involution] at this
              rw [t_ite_neg hcyc, t_ite_neg (Bool.eq_false_iff.mp hM2c'), M2.involution]
        }
        refine ⟨M, fun z => ?_⟩
        dsimp only [M]
        by_cases hcyc : inCyc z = true
        · rw [t_ite_pos hcyc]
          obtain ⟨idx, hidx, hzw⟩ := (inCyc_iff z).mp hcyc
          refine ⟨(hM1 z).1, hM1_edge_G z ?_ ?_⟩
          · intro hza; apply hhit; exact ⟨idx, hidx, Or.inl (hzw.trans hza)⟩
          · intro hzc; apply hhit; exact ⟨idx, hidx, Or.inr (hzw.trans hzc)⟩
        · rw [t_ite_neg hcyc]
          refine ⟨(hM2 z).1, hM2_edge_G z ?_ ?_⟩
          · intro hzb; apply hcyc; rw [inCyc_iff]; exact ⟨0, by omega, hzb.symm⟩
          · intro hzd; apply hcyc; rw [inCyc_iff]; exact ⟨2 * L - 1, by omega, hw_last.trans hzd.symm⟩
    · refine ⟨M2, fun x => ?_⟩
      refine ⟨(hM2 x).1, ?_⟩
      have h := (hM2 x).2
      simp only [addEdgeGraph, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with (h | ⟨rfl, hxd⟩) | ⟨rfl, hxb⟩
      · exact h
      · exact absurd hxd hM2bd
      · have heq := congrArg M2.partner hxb
        rw [M2.involution] at heq
        exact absurd heq.symm hM2bd
  · refine ⟨M1, fun x => ?_⟩
    refine ⟨(hM1 x).1, ?_⟩
    have h := (hM1 x).2
    simp only [addEdgeGraph, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h | ⟨rfl, hxc⟩) | ⟨rfl, hxa⟩
    · exact h
    · exact absurd hxc hM1ac
    · have heq := congrArg M1.partner hxa
      rw [M1.involution] at heq
      exact absurd heq.symm hM1ac

/-! ### 4. Case 1 Clique-Partition Construction -/

private theorem list_nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have h := List.nodup_cons.mp hnd
    by_cases hpx : p x = true
    · rw [List.filter_cons_of_pos hpx, List.nodup_cons]
      refine ⟨fun hm => h.1 (List.mem_filter.mp hm).1, list_nodup_filter p h.2⟩
    · have hpf : p x = false := Bool.eq_false_iff.mpr hpx
      rw [List.filter_cons_of_neg (by simp [hpf])]
      exact list_nodup_filter p h.2

private theorem list_nodup_map' {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have h := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, list_nodup_map' hinj h.2⟩
    intro hm
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    exact h.1 (hinj y x hyx ▸ hy)

private def pairUpList {n : Nat} : List (Fin n) → List (Fin n × Fin n) × Option (Fin n)
  | [] => ([], none)
  | [x] => ([], some x)
  | x :: y :: rest =>
    let (ps, opt) := pairUpList rest
    ((x, y) :: ps, opt)

private theorem pairUpList_spec {n : Nat} (G : BoolGraph n) :
    ∀ (l : List (Fin n)), l.Nodup →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → G.adj x y = true) →
      let res := pairUpList l
      (pairsVerts res.1).Nodup ∧
      (∀ p ∈ res.1, G.adj p.1 p.2 = true) ∧
      (match res.2 with
       | none => l.length % 2 = 0 ∧ ∀ x, x ∈ pairsVerts res.1 ↔ x ∈ l
       | some r => l.length % 2 = 1 ∧ r ∈ l ∧ r ∉ pairsVerts res.1 ∧
           ∀ x, x ∈ l ↔ x = r ∨ x ∈ pairsVerts res.1)
  | [], _, _ => by
    simp [pairUpList, pairsVerts]
  | [x], _, _ => by
    simp [pairUpList, pairsVerts]
  | x :: y :: rest, hnd, hcliq => by
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hxy : x ≠ y := fun h => hnd1.1 (h ▸ List.mem_cons_self)
    have hcliq_rest : ∀ a ∈ rest, ∀ b ∈ rest, a ≠ b → G.adj a b = true :=
      fun a ha b hb => hcliq a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
        b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
    have ih := pairUpList_spec G rest hnd2.2 hcliq_rest
    dsimp only [pairUpList]
    have hx_rest : x ∉ rest := fun h => hnd1.1 (List.mem_cons_of_mem _ h)
    have hy_rest : y ∉ rest := hnd2.1
    have hGxy : G.adj x y = true :=
      hcliq x List.mem_cons_self y (List.mem_cons_of_mem _ List.mem_cons_self) hxy
    rcases ih with ⟨hnd_ps, hadj_ps, hspec⟩
    cases hopt : (pairUpList rest).2 with
    | none =>
      rw [hopt] at hspec
      rcases hspec with ⟨hlen, hmem⟩
      have hnd' : (pairsVerts ((x, y) :: (pairUpList rest).1)).Nodup := by
        simp only [pairsVerts, List.nodup_cons]
        refine ⟨?_, ?_, hnd_ps⟩
        · intro hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hxy rfl
          · exact hx_rest ((hmem x).mp hm)
        · exact fun hm => hy_rest ((hmem y).mp hm)
      refine ⟨hnd', fun p hp => ?_, ?_, fun z => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact hGxy
        · exact hadj_ps p hp
      · simp [List.length_cons]; omega
      · simp only [pairsVerts, List.mem_cons, (hmem z)]
    | some r =>
      rw [hopt] at hspec
      rcases hspec with ⟨hlen, hr_mem, hr_nmem, hmem⟩
      have hxr : x ≠ r := fun h => hx_rest (h ▸ hr_mem)
      have hyr : y ≠ r := fun h => hy_rest (h ▸ hr_mem)
      have hx_ps : x ∉ pairsVerts (pairUpList rest).1 := fun h => hx_rest ((hmem x).mpr (Or.inr h))
      have hy_ps : y ∉ pairsVerts (pairUpList rest).1 := fun h => hy_rest ((hmem y).mpr (Or.inr h))
      have hnd' : (pairsVerts ((x, y) :: (pairUpList rest).1)).Nodup := by
        simp only [pairsVerts, List.nodup_cons]
        refine ⟨?_, hy_ps, hnd_ps⟩
        simp [hxy, hx_ps]
      refine ⟨hnd', fun p hp => ?_, ?_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr_mem), ?_, fun z => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact hGxy
        · exact hadj_ps p hp
      · simp [List.length_cons]; omega
      · simp [pairsVerts, hxr.symm, hyr.symm, hr_nmem]
      · simp only [pairsVerts, List.mem_cons]
        constructor
        · rintro (rfl | rfl | hz)
          · right; left; rfl
          · right; right; left; rfl
          · rcases (hmem z).mp hz with rfl | hzps
            · left; rfl
            · right; right; right; exact hzps
        · rintro (rfl | rfl | rfl | hzps)
          · right; right; exact hr_mem
          · left; rfl
          · right; left; rfl
          · right; right; exact (hmem z).mpr (Or.inr hzps)

private def zipPairs {α : Type} : List α → List α → List (α × α)
  | x :: xs, y :: ys => (x, y) :: zipPairs xs ys
  | _, _ => []

private theorem zipPairs_spec {n : Nat} (G : BoolGraph n) :
    ∀ (l1 l2 : List (Fin n)), l1.Nodup → l2.Nodup → l1.length ≤ l2.length →
      (∀ x ∈ l1, x ∉ l2) →
      (∀ x ∈ l1, ∀ y ∈ l2, G.adj x y = true) →
      (∀ y1 ∈ l2, ∀ y2 ∈ l2, y1 ≠ y2 → G.adj y1 y2 = true) →
      (l2.length - l1.length) % 2 = 0 →
      let tail := l2.drop l1.length
      let ps := zipPairs l1 l2 ++ (pairUpList tail).1
      (pairsVerts ps).Nodup ∧
      (∀ p ∈ ps, G.adj p.1 p.2 = true) ∧
      ∀ z : Fin n, z ∈ pairsVerts ps ↔ (z ∈ l1 ∨ z ∈ l2)
  | [], l2, _, hnd2, _, _, _, hcliq2, heven => by
    simp only [List.length_nil, Nat.sub_zero, List.drop_zero] at heven ⊢
    have hsp := pairUpList_spec G l2 hnd2 hcliq2
    dsimp only at hsp
    rcases hsp with ⟨hnd_ps, hadj_ps, hspec⟩
    cases hopt : (pairUpList l2).2 with
    | none =>
      rw [hopt] at hspec
      rcases hspec with ⟨_, hmem⟩
      simp only [zipPairs, List.nil_append]
      refine ⟨hnd_ps, hadj_ps, fun z => by simp [hmem z]⟩
    | some r =>
      rw [hopt] at hspec
      rcases hspec with ⟨hodd, _⟩
      omega
  | x :: xs, [], _, _, hlen, _, _, _, _ => by
    simp at hlen
  | x :: xs, y :: ys, hnd1, hnd2, hlen, hdisj, hcross, hcliq2, heven => by
    have h1 := List.nodup_cons.mp hnd1
    have h2 := List.nodup_cons.mp hnd2
    have hlen' : xs.length ≤ ys.length := by simp at hlen; omega
    have heven' : (ys.length - xs.length) % 2 = 0 := by simp at heven ⊢; exact heven
    have hdisj' : ∀ a ∈ xs, a ∉ ys := fun a ha hmem =>
      hdisj a (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hmem)
    have hcross' : ∀ a ∈ xs, ∀ b ∈ ys, G.adj a b = true := fun a ha b hb =>
      hcross a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have hcliq2' : ∀ y1 ∈ ys, ∀ y2 ∈ ys, y1 ≠ y2 → G.adj y1 y2 = true := fun y1 hy1 y2 hy2 =>
      hcliq2 y1 (List.mem_cons_of_mem _ hy1) y2 (List.mem_cons_of_mem _ hy2)
    have ih := zipPairs_spec G xs ys h1.2 h2.2 hlen' hdisj' hcross' hcliq2' heven'
    dsimp only at ih
    rcases ih with ⟨hnd_ps, hadj_ps, hmem⟩
    have hx_nmem_ys : x ∉ ys := fun hm => hdisj x List.mem_cons_self (List.mem_cons_of_mem _ hm)
    have hxy : x ≠ y := fun h => hdisj x List.mem_cons_self (h ▸ List.mem_cons_self)
    have hx_nmem_ps : x ∉ pairsVerts (zipPairs xs ys ++ (pairUpList (ys.drop xs.length)).1) := by
      rw [hmem x]; simp [h1.1, hx_nmem_ys]
    have hy_nmem_ps : y ∉ pairsVerts (zipPairs xs ys ++ (pairUpList (ys.drop xs.length)).1) := by
      intro hm
      rw [hmem y] at hm
      rcases hm with hym | hym
      · exact hdisj y (List.mem_cons_of_mem _ hym) List.mem_cons_self
      · exact h2.1 hym
    simp only [zipPairs, List.cons_append, List.length_cons, List.drop_succ_cons]
    refine ⟨?_, ?_, ?_⟩
    · simp only [pairsVerts, List.nodup_cons]
      exact ⟨by simp [hxy, hx_nmem_ps], hy_nmem_ps, hnd_ps⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hcross x List.mem_cons_self y List.mem_cons_self
      · exact hadj_ps p hp
    · intro z
      simp only [pairsVerts, List.mem_cons, hmem z]
      constructor
      · rintro (rfl | rfl | hz)
        · left; left; rfl
        · right; left; rfl
        · rcases hz with hz1 | hz2
          · left; right; exact hz1
          · right; right; exact hz2
      · rintro ((rfl | hx) | (rfl | hy))
        · left; rfl
        · right; right; left; exact hx
        · right; left; rfl
        · right; right; right; exact hy

private def collectCompsPairs {n : Nat} (G : BoolGraph n) :
    List (List (Fin n)) → List (Fin n × Fin n) × List (Fin n)
  | [] => ([], [])
  | C :: Cs =>
    let (psC, opt) := pairUpList C
    let (psRest, reps) := collectCompsPairs G Cs
    match opt with
    | none => (psC ++ psRest, reps)
    | some r => (psC ++ psRest, r :: reps)

private theorem pairsVerts_append {n : Nat} :
    ∀ (l1 l2 : List (Fin n × Fin n)),
      pairsVerts (l1 ++ l2) = pairsVerts l1 ++ pairsVerts l2
  | [], _ => rfl
  | (a, b) :: rest, l2 => by simp [pairsVerts, pairsVerts_append rest l2]

private theorem collectCompsPairs_spec {n : Nat} (G : BoolGraph n) :
    ∀ (Cs : List (List (Fin n))),
      (∀ C ∈ Cs, C ≠ [] ∧ C.Nodup) →
      (∀ i j : Nat, (hi : i < Cs.length) → (hj : j < Cs.length) → i ≠ j →
        ∀ x ∈ Cs[i], x ∉ Cs[j]) →
      (∀ C ∈ Cs, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.adj x y = true) →
      let (ps, reps) := collectCompsPairs G Cs
      (pairsVerts ps).Nodup ∧
      reps.Nodup ∧
      (∀ p ∈ ps, G.adj p.1 p.2 = true) ∧
      reps.length = (Cs.filter (fun C => C.length % 2 == 1)).length ∧
      (∀ r ∈ reps, r ∉ pairsVerts ps) ∧
      (∀ x : Fin n, (∃ C ∈ Cs, x ∈ C) ↔ (x ∈ reps ∨ x ∈ pairsVerts ps))
  | [], _, _, _ => by
    simp [collectCompsPairs, pairsVerts]
  | C :: Cs, hnd, hdisj, hcliq => by
    have hC := hnd C List.mem_cons_self
    have hCs : ∀ C' ∈ Cs, C' ≠ [] ∧ C'.Nodup := fun C' h => hnd C' (List.mem_cons_of_mem _ h)
    have hdisj_Cs : ∀ i j : Nat, (hi : i < Cs.length) → (hj : j < Cs.length) → i ≠ j →
        ∀ x ∈ Cs[i], x ∉ Cs[j] := fun i j hi hj hij x hx => by
      have hi1 : i + 1 < (C :: Cs).length := by simp; exact hi
      have hj1 : j + 1 < (C :: Cs).length := by simp; exact hj
      exact hdisj (i + 1) (j + 1) hi1 hj1 (by omega) x hx
    have hcliq_C : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.adj x y = true :=
      hcliq C List.mem_cons_self
    have hcliq_Cs : ∀ C' ∈ Cs, ∀ x ∈ C', ∀ y ∈ C', x ≠ y → G.adj x y = true :=
      fun C' h => hcliq C' (List.mem_cons_of_mem _ h)
    have hC_disj_Cs : ∀ C' ∈ Cs, ∀ x ∈ C, x ∉ C' := by
      intro C' hC' x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hC'
      exact hdisj 0 (j + 1) (by simp) (by simp; exact hj) (by omega) x hx
    have ih := collectCompsPairs_spec G Cs hCs hdisj_Cs hcliq_Cs
    have hpu := pairUpList_spec G C hC.2 hcliq_C
    dsimp only [collectCompsPairs]
    rcases hpu with ⟨hnd_psC, hadj_psC, hspecC⟩
    rcases ih with ⟨hnd_psR, hnd_reps, hadj_psR, hlen_reps, hdisj_reps, hmem_Cs⟩
    have hC_vs_Cs : ∀ x ∈ C, ¬ (x ∈ (collectCompsPairs G Cs).2 ∨ x ∈ pairsVerts (collectCompsPairs G Cs).1) := fun x hx hm => by
      obtain ⟨C', hC', hx'⟩ := (hmem_Cs x).mpr hm
      exact hC_disj_Cs C' hC' x hx hx'
    cases hopt : (pairUpList C).2 with
    | none =>
      rw [hopt] at hspecC
      rcases hspecC with ⟨heven, hmemC⟩
      have hodd_false : (C.length % 2 == 1) = false := by simp; omega
      simp only [List.filter_cons, hodd_false, pairsVerts_append]
      refine ⟨?_, hnd_reps, ?_, hlen_reps, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd_psC, hnd_psR, ?_⟩
        intro a ha b hb hab
        subst hab
        have haC : a ∈ C := (hmemC a).mp ha
        exact hC_vs_Cs a haC (Or.inr hb)
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hadj_psC p hp
        · exact hadj_psR p hp
      · intro r hr
        rw [List.mem_append]
        rintro (hrC | hrR)
        · exact hC_vs_Cs r ((hmemC r).mp hrC) (Or.inl hr)
        · exact hdisj_reps r hr hrR
      · intro x
        simp only [List.mem_append]
        constructor
        · rintro ⟨C', hC', hx'⟩
          rcases List.mem_cons.mp hC' with rfl | hC'
          · right; left; exact (hmemC x).mpr hx'
          · have := (hmem_Cs x).mp ⟨C', hC', hx'⟩
            rcases this with hx | hx
            · left; exact hx
            · right; right; exact hx
        · rintro (hx | hx | hx)
          · obtain ⟨C', hC', hx'⟩ := (hmem_Cs x).mpr (Or.inl hx)
            exact ⟨C', List.mem_cons_of_mem _ hC', hx'⟩
          · exact ⟨C, List.mem_cons_self, (hmemC x).mp hx⟩
          · obtain ⟨C', hC', hx'⟩ := (hmem_Cs x).mpr (Or.inr hx)
            exact ⟨C', List.mem_cons_of_mem _ hC', hx'⟩
    | some r =>
      rw [hopt] at hspecC
      rcases hspecC with ⟨hodd, hrC, hr_nC, hmemC⟩
      have hodd_true : (C.length % 2 == 1) = true := by simp [hodd]
      simp only [List.filter_cons, hodd_true, ite_true, pairsVerts_append, List.length_cons]
      refine ⟨?_, ?_, ?_, by omega, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd_psC, hnd_psR, ?_⟩
        intro a ha b hb hab
        subst hab
        have haC : a ∈ C := (hmemC a).mpr (Or.inr ha)
        exact hC_vs_Cs a haC (Or.inr hb)
      · rw [List.nodup_cons]
        exact ⟨fun hm => hC_vs_Cs r hrC (Or.inl hm), hnd_reps⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hadj_psC p hp
        · exact hadj_psR p hp
      · intro r' hr'
        rw [List.mem_append]
        rcases List.mem_cons.mp hr' with hreq | hr'
        · subst hreq
          rintro (h | h)
          · exact hr_nC h
          · exact hC_vs_Cs r' hrC (Or.inr h)
        · rintro (h | h)
          · exact hC_vs_Cs r' ((hmemC r').mpr (Or.inr h)) (Or.inl hr')
          · exact hdisj_reps r' hr' h
      · intro x
        simp only [List.mem_cons, List.mem_append]
        constructor
        · rintro ⟨C', hC', hx'⟩
          rcases hC' with hCeq | hC'
          · subst hCeq
            rcases (hmemC x).mp hx' with rfl | hx_ps
            · left; left; rfl
            · right; left; exact hx_ps
          · rcases (hmem_Cs x).mp ⟨C', hC', hx'⟩ with hx | hx
            · left; right; exact hx
            · right; right; exact hx
        · rintro ((rfl | hx) | hx | hx)
          · exact ⟨C, Or.inl rfl, hrC⟩
          · obtain ⟨C', hC', hx'⟩ := (hmem_Cs x).mpr (Or.inl hx)
            exact ⟨C', Or.inr hC', hx'⟩
          · exact ⟨C, Or.inl rfl, (hmemC x).mpr (Or.inr hx)⟩
          · obtain ⟨C', hC', hx'⟩ := (hmem_Cs x).mpr (Or.inr hx)
            exact ⟨C', Or.inr hC', hx'⟩

/-! ### 5. Main Tutte 1-Factor Theorem (`tutte_factor`) -/

private theorem tutte_rec {n : Nat} (heven : n % 2 = 0) :
    ∀ (c : Nat) (G : BoolGraph n),
      n * n - edgeCount G ≤ c →
      ¬ (∃ M : Matching n, IsPM G M) →
      Nonempty (TutteWitness G) := by
  intro c
  induction c with
  | zero =>
    intro G hc hno
    exfalso
    apply hno
    apply pm_of_complete G heven
    intro x y hxy
    apply Classical.byContradiction
    intro hfalse
    have hf : G.adj x y = false := Bool.eq_false_iff.mpr hfalse
    have hlt := edgeCount_addEdge_lt G x y hxy hf
    have hle := edgeCount_le (addEdgeGraph G x y hxy)
    omega
  | succ c ih =>
    intro G hc hno
    let S : List (Fin n) :=
      (List.finRange n).filter (fun v => (List.finRange n).all (fun u => (u == v) || G.adj v u))
    have hS_nodup : S.Nodup := list_nodup_filter _ (List.nodup_finRange n)
    have hS_iff : ∀ v : Fin n, v ∈ S ↔ ∀ u : Fin n, u ≠ v → G.adj v u = true := by
      intro v
      simp only [S, List.mem_filter, List.mem_finRange, true_and, List.all_eq_true,
        Bool.or_eq_true, beq_iff_eq]
      constructor
      · intro h u huv
        rcases h u trivial with heq | hadj
        · exact absurd heq huv
        · exact hadj
      · intro h u _
        by_cases huv : u = v
        · exact Or.inl huv
        · exact Or.inr (h u huv)
    by_cases htrans :
        ∀ a b c : Fin n, a ∉ S → b ∉ S → c ∉ S → a ≠ c →
          G.adj a b = true → G.adj b c = true → G.adj a c = true
    · -- Case 1: G - S is a disjoint union of cliques
      let inSameComp (v u : Fin n) : Bool :=
        !(u ∈ S) && ((u == v) || G.adj v u)
      let compOf (v : Fin n) : List (Fin n) :=
        (List.finRange n).filter (inSameComp v)
      let isRep (v : Fin n) : Bool :=
        !(v ∈ S) && (List.finRange n).all (fun u => !inSameComp v u || decide (v.val ≤ u.val))
      let repsV := (List.finRange n).filter isRep
      let comps := repsV.map compOf
      have hisRep_iff : ∀ v : Fin n, isRep v = true ↔
          v ∉ S ∧ ∀ u : Fin n, inSameComp v u = true → v.val ≤ u.val := by
        intro v
        simp only [isRep, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · intro ⟨hvS, hu⟩
          refine ⟨hvS, fun u hinc => ?_⟩
          cases hu u with
          | inl h => simp [hinc] at h
          | inr hle => exact hle
        · intro ⟨hvS, hu⟩
          refine ⟨hvS, fun u => ?_⟩
          by_cases hinc : inSameComp v u = true
          · exact Or.inr (hu u hinc)
          · exact Or.inl (by simp [hinc])
      have hcompOf_iff : ∀ v u : Fin n, u ∈ compOf v ↔
          u ∉ S ∧ (u = v ∨ G.adj v u = true) := by
        intro v u
        simp only [compOf, List.mem_filter, List.mem_finRange, true_and,
          inSameComp, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          Bool.or_eq_true, beq_iff_eq]
      have hinSame_symm_trans : ∀ x v u : Fin n, x ∉ S → v ∈ compOf x →
          (u ∈ compOf v ↔ u ∈ compOf x) := by
        intro x v u hxS hvx
        obtain ⟨hvS, hv_rel⟩ := (hcompOf_iff x v).mp hvx
        rw [hcompOf_iff, hcompOf_iff]
        constructor
        · intro ⟨huS, hu_rel⟩
          refine ⟨huS, ?_⟩
          by_cases hux : u = x
          · exact Or.inl hux
          · right
            rcases hv_rel with rfl | hxv
            · rcases hu_rel with rfl | hxu
              · exact absurd rfl hux
              · exact hxu
            · rcases hu_rel with rfl | hvu
              · exact hxv
              · exact htrans x v u hxS hvS huS (fun h => hux h.symm) hxv hvu
        · intro ⟨huS, hu_rel⟩
          refine ⟨huS, ?_⟩
          by_cases huv : u = v
          · exact Or.inl huv
          · right
            rcases hv_rel with rfl | hxv
            · rcases hu_rel with rfl | hxu
              · exact absurd rfl huv
              · exact hxu
            · rcases hu_rel with rfl | hxu
              · rw [G.symm]; exact hxv
              · have hvx' : G.adj v x = true := by rw [G.symm]; exact hxv
                exact htrans v x u hvS hxS huS (fun h => huv h.symm) hvx' hxu
      have hmin_rep : ∀ x : Fin n, x ∉ S →
          ∃ v : Fin n, isRep v = true ∧ x ∈ compOf v := by
        intro x hxS
        have hmin_fin : ∀ m : Nat, (∃ v : Fin n, v.val ≤ m ∧ v ∈ compOf x) →
            ∃ v : Fin n, v.val ≤ m ∧ v ∈ compOf x ∧
              ∀ u : Fin n, u ∈ compOf x → v.val ≤ u.val := by
          intro m
          induction m with
          | zero =>
            intro ⟨v, hv0, hvx⟩
            exact ⟨v, hv0, hvx, fun u _ => by omega⟩
          | succ m ih =>
            intro ⟨v, hvm, hvx⟩
            by_cases hprev : ∃ v' : Fin n, v'.val ≤ m ∧ v' ∈ compOf x
            · obtain ⟨v', hv'm, hv'x, hv'min⟩ := ih hprev
              exact ⟨v', by omega, hv'x, hv'min⟩
            · refine ⟨v, hvm, hvx, fun u hu => ?_⟩
              apply Classical.byContradiction
              intro hlt
              exact hprev ⟨u, by omega, hu⟩
        obtain ⟨v, _, hvx, hvmin⟩ := hmin_fin n ⟨x, Nat.le_of_lt x.isLt, (hcompOf_iff x x).mpr ⟨hxS, Or.inl rfl⟩⟩
        have hvS : v ∉ S := ((hcompOf_iff x v).mp hvx).1
        refine ⟨v, (hisRep_iff v).mpr ⟨hvS, fun u hinc => ?_⟩, ?_⟩
        · have huv : u ∈ compOf v := by simp only [compOf, List.mem_filter, List.mem_finRange, true_and, hinc]
          exact hvmin u ((hinSame_symm_trans x v u hxS hvx).mp huv)
        · exact (hinSame_symm_trans x v x hxS hvx).mpr ((hcompOf_iff x x).mpr ⟨hxS, Or.inl rfl⟩)
      have hrepsV_nd : repsV.Nodup := list_nodup_filter _ (List.nodup_finRange n)
      have hcomps_ne_nd : ∀ C ∈ comps, C ≠ [] ∧ C.Nodup := by
        intro C hC
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hC
        have hvS : v ∉ S := ((hisRep_iff v).mp (List.mem_filter.mp hv).2).1
        refine ⟨?_, list_nodup_filter _ (List.nodup_finRange n)⟩
        intro hnil
        have hmem : v ∈ compOf v := (hcompOf_iff v v).mpr ⟨hvS, Or.inl rfl⟩
        rw [hnil] at hmem
        cases hmem
      have hcomps_disj_S : ∀ C ∈ comps, ∀ x ∈ C, x ∉ S := by
        intro C hC x hx
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hC
        exact ((hcompOf_iff v x).mp hx).1
      have hcomps_cover : ∀ x : Fin n, x ∉ S → ∃ C ∈ comps, x ∈ C := by
        intro x hxS
        obtain ⟨v, hrep, hxv⟩ := hmin_rep x hxS
        exact ⟨compOf v, List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, hrep⟩, rfl⟩, hxv⟩
      have hcomp_disj_rep : ∀ v1 v2 : Fin n, isRep v1 = true → isRep v2 = true → v1 ≠ v2 →
          ∀ x ∈ compOf v1, x ∉ compOf v2 := by
        intro v1 v2 hr1 hr2 hne x hx1 hx2
        obtain ⟨hv1S, hmin1⟩ := (hisRep_iff v1).mp hr1
        obtain ⟨hv2S, hmin2⟩ := (hisRep_iff v2).mp hr2
        obtain ⟨hxS, _⟩ := (hcompOf_iff v1 x).mp hx1
        have hx_in_1' : v1 ∈ compOf x := by
          rw [hcompOf_iff]
          rcases (hcompOf_iff v1 x).mp hx1 with ⟨_, rfl | h1x⟩
          · exact ⟨hv1S, Or.inl rfl⟩
          · exact ⟨hv1S, Or.inr (by rw [G.symm]; exact h1x)⟩
        have hx_in_2' : v2 ∈ compOf x := by
          rw [hcompOf_iff]
          rcases (hcompOf_iff v2 x).mp hx2 with ⟨_, rfl | h2x⟩
          · exact ⟨hv2S, Or.inl rfl⟩
          · exact ⟨hv2S, Or.inr (by rw [G.symm]; exact h2x)⟩
        have h1 : v2 ∈ compOf v1 := (hinSame_symm_trans x v1 v2 hxS hx_in_1').mpr ((hcompOf_iff x v2).mpr (by
          rcases (hcompOf_iff x v2).mp hx_in_2' with ⟨h2S, hrel⟩
          exact ⟨h2S, hrel⟩))
        have h2 : v1 ∈ compOf v2 := (hinSame_symm_trans x v2 v1 hxS hx_in_2').mpr hx_in_1'
        have hle1 : v1.val ≤ v2.val := hmin1 v2 (List.mem_filter.mp h1).2
        have hle2 : v2.val ≤ v1.val := hmin2 v1 (List.mem_filter.mp h2).2
        exact hne (Fin.ext (by omega))
      have nodup_getElem_ne : ∀ {l : List (Fin n)}, l.Nodup →
          ∀ i j : Nat, (hi : i < l.length) → (hj : j < l.length) → i ≠ j → l[i] ≠ l[j] := by
        intro l hnd
        induction l with
        | nil => intro i _ hi; simp at hi
        | cons u us ih =>
          intro i j hi hj hij
          have hndu := List.nodup_cons.mp hnd
          cases i with
          | zero =>
            cases j with
            | zero => exact absurd rfl hij
            | succ j' =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              intro heq
              exact hndu.1 (heq ▸ List.getElem_mem (by simp at hj; omega))
          | succ i' =>
            cases j with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              intro heq
              exact hndu.1 (heq.symm ▸ List.getElem_mem (by simp at hi; omega))
            | succ j' =>
              simp only [List.getElem_cons_succ]
              exact ih hndu.2 i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)
      have hcomps_pw_disj : ∀ i j : Nat, (hi : i < comps.length) → (hj : j < comps.length) →
          i ≠ j → ∀ x ∈ comps[i], x ∉ comps[j] := by
        intro i j hi hj hij x hx
        have hi' : i < repsV.length := by simpa [comps] using hi
        have hj' : j < repsV.length := by simpa [comps] using hj
        let v1 := repsV[i]
        let v2 := repsV[j]
        have hvi_mem : v1 ∈ repsV := List.getElem_mem hi'
        have hvj_mem : v2 ∈ repsV := List.getElem_mem hj'
        have hne_v : v1 ≠ v2 := nodup_getElem_ne hrepsV_nd i j hi' hj' hij
        have hr1 := (List.mem_filter.mp hvi_mem).2
        have hr2 := (List.mem_filter.mp hvj_mem).2
        simp only [comps, List.getElem_map] at hx ⊢
        exact hcomp_disj_rep v1 v2 hr1 hr2 hne_v x hx
      have hcomps_no_cross : ∀ i j : Nat, (hi : i < comps.length) → (hj : j < comps.length) →
          i ≠ j → ∀ x ∈ comps[i], ∀ y ∈ comps[j], G.adj x y = false := by
        intro i j hi hj hij x hx y hy
        apply Bool.eq_false_iff.mpr
        intro hGxy
        have hi' : i < repsV.length := by simpa [comps] using hi
        have hj' : j < repsV.length := by simpa [comps] using hj
        let v1 := repsV[i]
        let v2 := repsV[j]
        have hvi_mem : v1 ∈ repsV := List.getElem_mem hi'
        have hvj_mem : v2 ∈ repsV := List.getElem_mem hj'
        have hne_v : v1 ≠ v2 := nodup_getElem_ne hrepsV_nd i j hi' hj' hij
        have hr1 := (List.mem_filter.mp hvi_mem).2
        have hr2 := (List.mem_filter.mp hvj_mem).2
        have hv1S := ((hisRep_iff v1).mp hr1).1
        simp only [comps, List.getElem_map] at hx hy
        obtain ⟨hxS, hxv1⟩ := (hcompOf_iff v1 x).mp hx
        obtain ⟨hyS, _⟩ := (hcompOf_iff v2 y).mp hy
        have hy_in_1 : y ∈ compOf v1 := by
          rw [hcompOf_iff]
          refine ⟨hyS, ?_⟩
          by_cases hy1 : y = v1
          · exact Or.inl hy1
          · right
            rcases hxv1 with rfl | hv1x
            · exact hGxy
            · exact htrans v1 x y hv1S hxS hyS (fun h => hy1 h.symm) hv1x hGxy
        exact hcomp_disj_rep v1 v2 hr1 hr2 hne_v y hy_in_1 hy
      by_cases hodd_gt : S.length < (comps.filter (fun C => C.length % 2 == 1)).length
      · exact ⟨{
          S := S
          comps := comps
          S_nodup := hS_nodup
          comps_nonempty_nodup := hcomps_ne_nd
          comps_disjoint_S := hcomps_disj_S
          comps_cover := hcomps_cover
          comps_pairwise_disjoint := hcomps_pw_disj
          comps_no_cross_edge := hcomps_no_cross
          odd_gt := hodd_gt
        }⟩
      · exfalso
        have hcliq_clean : ∀ C ∈ comps, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.adj x y = true := by
          intro C hC x hx y hy hxy
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hC
          have hvS := ((hisRep_iff v).mp (List.mem_filter.mp hv).2).1
          obtain ⟨hxS, hxv⟩ := (hcompOf_iff v x).mp hx
          obtain ⟨hyS, hyv⟩ := (hcompOf_iff v y).mp hy
          rcases hxv with rfl | hvx <;> rcases hyv with rfl | hvy
          · exact absurd rfl hxy
          · exact hvy
          · rw [G.symm]; exact hvx
          · exact htrans x v y hxS hvS hyS hxy (by rw [G.symm]; exact hvx) hvy
        have hcol := collectCompsPairs_spec G comps hcomps_ne_nd hcomps_pw_disj hcliq_clean
        dsimp only at hcol
        let psC := (collectCompsPairs G comps).1
        let reps := (collectCompsPairs G comps).2
        rcases hcol with ⟨hnd_psC, hnd_reps, hadj_psC, hlen_reps, hdisj_reps, hmem_comps⟩
        have hreps_le_S : reps.length ≤ S.length := by
          dsimp only [reps]
          omega
        have hreps_nmem_S : ∀ r ∈ reps, r ∉ S := fun r hr => by
          obtain ⟨C, hC, hrC⟩ := (hmem_comps r).mpr (Or.inl hr)
          exact hcomps_disj_S C hC r hrC
        have hreps_S_adj : ∀ r ∈ reps, ∀ s ∈ S, G.adj r s = true := fun r hr s hs => by
          have hrs : r ≠ s := fun h => hreps_nmem_S r hr (h ▸ hs)
          rw [G.symm]
          exact (hS_iff s).mp hs r hrs
        have hS_cliq : ∀ s1 ∈ S, ∀ s2 ∈ S, s1 ≠ s2 → G.adj s1 s2 = true := fun s1 hs1 s2 _ hne =>
          (hS_iff s1).mp hs1 s2 hne.symm
        have hpairsVerts_len : ∀ ps : List (Fin n × Fin n), (pairsVerts ps).length = 2 * ps.length := by
          intro ps; induction ps with
          | nil => simp [pairsVerts]
          | cons p rest ih => simp [pairsVerts, ih]; omega
        have hfull_nd : (S ++ reps ++ pairsVerts psC).Nodup := by
          rw [List.nodup_append, List.nodup_append]
          refine ⟨⟨hS_nodup, hnd_reps, fun a ha b hb hab => hreps_nmem_S b hb (hab ▸ ha)⟩,
            hnd_psC, ?_⟩
          intro a ha b hb hab
          subst hab
          rw [List.mem_append] at ha
          rcases ha with haS | haR
          · obtain ⟨C, hC, haC⟩ := (hmem_comps a).mpr (Or.inr hb)
            exact hcomps_disj_S C hC a haC haS
          · exact hdisj_reps a haR hb
        have hfull_cov : ∀ x : Fin n, x ∈ S ++ reps ++ pairsVerts psC := by
          intro x
          rw [List.mem_append, List.mem_append]
          by_cases hxS : x ∈ S
          · left; left; exact hxS
          · have := (hmem_comps x).mp (hcomps_cover x hxS)
            rcases this with hxR | hxP
            · left; right; exact hxR
            · right; exact hxP
        have hlen_le1 := list_nodup_length_le hfull_nd (fun z _ => List.mem_finRange z)
        have hlen_le2 := list_nodup_length_le (List.nodup_finRange n) (fun z _ => hfull_cov z)
        have hlen_eq : S.length + reps.length + 2 * psC.length = n := by
          simp only [List.length_append, List.length_finRange, hpairsVerts_len] at hlen_le1 hlen_le2
          omega
        have heven_diff : (S.length - reps.length) % 2 = 0 := by omega
        have hzip := zipPairs_spec G reps S hnd_reps hS_nodup hreps_le_S hreps_nmem_S hreps_S_adj hS_cliq heven_diff
        dsimp only at hzip
        rcases hzip with ⟨hnd_zip, hadj_zip, hmem_zip⟩
        let allPairs := psC ++ (zipPairs reps S ++ (pairUpList (S.drop reps.length)).1)
        have hall_nd : (pairsVerts allPairs).Nodup := by
          dsimp only [allPairs]
          rw [pairsVerts_append, List.nodup_append]
          refine ⟨hnd_psC, hnd_zip, fun a ha b hb hab => ?_⟩
          subst hab
          have ha_comp := (hmem_comps a).mpr (Or.inr ha)
          obtain ⟨C, hC, haC⟩ := ha_comp
          rcases (hmem_zip a).mp hb with haR | haS
          · exact hdisj_reps a haR ha
          · exact hcomps_disj_S C hC a haC haS
        have hall_adj : ∀ p ∈ allPairs, G.adj p.1 p.2 = true := by
          intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hadj_psC p hp
          · exact hadj_zip p hp
        have hall_cov : ∀ x : Fin n, x ∈ pairsVerts allPairs := by
          intro x
          dsimp only [allPairs]
          rw [pairsVerts_append, List.mem_append]
          by_cases hxS : x ∈ S
          · right; exact (hmem_zip x).mpr (Or.inr hxS)
          · rcases (hmem_comps x).mp (hcomps_cover x hxS) with hxR | hxP
            · right; exact (hmem_zip x).mpr (Or.inl hxR)
            · left; exact hxP
        exact hno ⟨(pmOfPairs G allPairs hall_nd hall_adj hall_cov).1,
          (pmOfPairs G allPairs hall_nd hall_adj hall_cov).2⟩
    · -- Case 2: non-transitive triple a, b, c ∉ S with ab, bc ∈ G, ac ∉ G
      have hex3 : ∃ a b c : Fin n, a ∉ S ∧ b ∉ S ∧ c ∉ S ∧ a ≠ c ∧
          G.adj a b = true ∧ G.adj b c = true ∧ G.adj a c = false := by
        apply Classical.byContradiction
        intro hno3
        apply htrans
        intro a b c ha hb hc hac hab hbc
        apply Classical.byContradiction
        intro hfac
        exact hno3 ⟨a, b, c, ha, hb, hc, hac, hab, hbc, Bool.eq_false_iff.mpr hfac⟩
      obtain ⟨a, b, c_v, haS, hbS, hcS, hac, hGab, hGbc, hno_ac⟩ := hex3
      have hab : a ≠ b := fun h => by subst h; rw [G.irrefl] at hGab; cases hGab
      have hbc : b ≠ c_v := fun h => by subst h; rw [G.irrefl] at hGbc; cases hGbc
      have hex_d : ∃ d : Fin n, d ≠ b ∧ G.adj b d = false := by
        apply Classical.byContradiction
        intro hnod
        apply hbS
        rw [hS_iff]
        intro u hub
        apply Classical.byContradiction
        intro hf
        exact hnod ⟨u, hub, Bool.eq_false_iff.mpr hf⟩
      obtain ⟨d, hdb, hno_bd⟩ := hex_d
      have hGba : G.adj b a = true := by rw [G.symm]; exact hGab
      have hda : d ≠ a := fun h => by subst h; rw [hGba] at hno_bd; cases hno_bd
      have hdc : d ≠ c_v := fun h => by subst h; rw [hGbc] at hno_bd; cases hno_bd
      let G1 := addEdgeGraph G a c_v hac
      let G2 := addEdgeGraph G b d hdb.symm
      have hlt1 : edgeCount G < edgeCount G1 := edgeCount_addEdge_lt G a c_v hac hno_ac
      have hlt2 : edgeCount G < edgeCount G2 := edgeCount_addEdge_lt G b d hdb.symm hno_bd
      have hle1 := edgeCount_le G1
      have hle2 := edgeCount_le G2
      by_cases hPM1 : ∃ M1 : Matching n, IsPM G1 M1
      · by_cases hPM2 : ∃ M2 : Matching n, IsPM G2 M2
        · obtain ⟨M1, hM1⟩ := hPM1
          obtain ⟨M2, hM2⟩ := hPM2
          exact absurd (lovasz_switch G a b c_v d hab hbc hac hdb hda hdc
            hGba hGbc hno_ac hno_bd M1 hM1 M2 hM2) hno
        · obtain ⟨W⟩ := ih G2 (by omega) hPM2
          exact ⟨{
            S := W.S
            comps := W.comps
            S_nodup := W.S_nodup
            comps_nonempty_nodup := W.comps_nonempty_nodup
            comps_disjoint_S := W.comps_disjoint_S
            comps_cover := W.comps_cover
            comps_pairwise_disjoint := W.comps_pairwise_disjoint
            comps_no_cross_edge := fun i j hi hj hij x hx y hy => by
              have h0 := W.comps_no_cross_edge i j hi hj hij x hx y hy
              dsimp only [G2, addEdgeGraph] at h0
              by_cases hG : G.adj x y = true
              · simp [hG] at h0
              · exact Bool.eq_false_iff.mpr hG
            odd_gt := W.odd_gt
          }⟩
      · obtain ⟨W⟩ := ih G1 (by omega) hPM1
        exact ⟨{
          S := W.S
          comps := W.comps
          S_nodup := W.S_nodup
          comps_nonempty_nodup := W.comps_nonempty_nodup
          comps_disjoint_S := W.comps_disjoint_S
          comps_cover := W.comps_cover
          comps_pairwise_disjoint := W.comps_pairwise_disjoint
          comps_no_cross_edge := fun i j hi hj hij x hx y hy => by
            have h0 := W.comps_no_cross_edge i j hi hj hij x hx y hy
            dsimp only [G1, addEdgeGraph] at h0
            by_cases hG : G.adj x y = true
            · simp [hG] at h0
            · exact Bool.eq_false_iff.mpr hG
          odd_gt := W.odd_gt
        }⟩

/-- **Tutte's 1-Factor Theorem** on finite graphs of even order:
    If `G : BoolGraph n` (`n` even) has no perfect matching, then there exists a
    Tutte witness `(S, comps)` with strictly more odd components than `|S|`. -/
theorem tutte_factor {n : Nat} (G : BoolGraph n) (heven : n % 2 = 0)
    (hno : ¬ (∃ M : Matching n, IsPM G M)) :
    Nonempty (TutteWitness G) :=
  tutte_rec heven (n * n) G (Nat.sub_le (n * n) (edgeCount G)) hno

end StableRoommates
