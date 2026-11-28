module

public import FanelliMoscardelli.Problem2_Defs
public import FanelliMoscardelli.Problem2_Bounds
public import FanelliMoscardelli.Problem2_Upper_Tutte
public import FanelliMoscardelli.Problem2_Upper
public import FanelliMoscardelli.Problem2_Upper_CaseIb
public import FanelliMoscardelli.Problem2_Upper_UltraIb

/-!
# Problem 2 Round 3: `≤ 1-Asym + H_{m-1}` Alternating-Path Stability

Formalizes in Lean 4 core (`Init` only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`):
1. **`even_rank1_inertness_gen`**: Rank-1 inertness on `U₀ \ {u₀}` without requiring global
   `(m - 1)`-immunity on `V₁` (needed whenever an alternating path uses non-immune `V₁` endpoints).
2. **`admitsKStable_of_oneAsym_altPath`**: The **`≤ 1-Asym + H_{m-1}` Alternating-Path Stability Lemma**
   for arbitrary path length `r ≥ 1` (`0` or `1` asymmetric `G_{≤m-1}` bridge + remaining `H_{m-1}`
   bridges + arbitrary `f`-compatible pairing of `U₀ \ {u₀}`), reducing global `(m - 1)`-stability
   to explicit rank conditions on at most `5` active vertices `{u₀, v₁, q*, w_r, z}`.
3. **`admitsKStable_of_zeroAsym_altPath`**: The `0`-asymmetric specialization (all internal bridges
   in `H_{m-1}`), reducing stability to just the `3` pairs `(u₀, w_r), (v₁, z), (v₁, w_r)`.
-/

@[expose] public section

namespace StableRoommates

/-! ### 1. General Rank-1 Inertness (No `V₁` Immunity Assumption Needed) -/

/-- When `P'.rank v (f⁻¹ v) = 1` for all `v ∈ U₀`, any matching `M` satisfying
    1. `P'.rank u₀ (M.partner u₀) ≤ 2 * m - 2`,
    2. every `v ∈ U₀ \ {u₀}` satisfies `P'.rank v (M.partner v) ≤ m - 1 ∨ M.partner v = f v`,
    has **zero `(m - 1)`-blocking pairs touching `U₀ \ {u₀}`** (without requiring `V₁` immunity). -/
theorem even_rank1_inertness_gen {m t : Nat} (hm : 3 ≤ m) (_ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m))
    (f : Fin (2 * m) → Fin (2 * m))
    (hf_prop : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u (f u) = m)
    (hf_surj : ∀ v : Fin (2 * m), 2 * t ≤ v.val → v.val < 2 * m - 1 →
      ∃ u : Fin (2 * m), 2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ f u = v ∧ P'.rank v u = 1)
    (u0 : Fin (2 * m)) (M : Matching (2 * m))
    (hu0_bd : P'.rank u0 (M.partner u0) ≤ 2 * m - 2)
    (hU_match : ∀ v : Fin (2 * m), 2 * t ≤ v.val → v.val < 2 * m - 1 → v ≠ u0 →
      P'.rank v (M.partner v) ≤ m - 1 ∨ M.partner v = f v) :
    ∀ a b : Fin (2 * m), isKBlockingPair P' M (m - 1) a b →
      ¬ (2 * t ≤ a.val ∧ a.val < 2 * m - 1 ∧ a ≠ u0) := by
  intro a b ⟨hab, hMab, h1, h2⟩ ⟨ha1, ha2, hau0⟩
  rcases hU_match a ha1 ha2 hau0 with himm | hfa
  · have hpos := (P'.valid.2.1 a b hab.symm).1; omega
  · have hram : P'.rank a (M.partner a) = m := by rw [hfa]; exact hf_prop a ha1 ha2
    have hrb1 : P'.rank a b = 1 := by
      have hpos := (P'.valid.2.1 a b hab.symm).1
      omega
    obtain ⟨u', hu'1, hu'2, hu'f, hu'r1⟩ := hf_surj a ha1 ha2
    have hbu' : b = u' := P'.valid.2.2 a b u' (hrb1.trans hu'r1.symm)
    subst hbu'
    by_cases hbu0 : b = u0
    · rw [hbu0] at h2 hu'f hu'1 hu'2
      have := hf_prop u0 hu'1 hu'2
      rw [hu'f] at this
      omega
    · rcases hU_match b hu'1 hu'2 hbu0 with himm | hfb
      · have hpos := (P'.valid.2.1 b a hab).1; omega
      · apply hMab
        have : M.partner b = a := hfb.trans hu'f
        rw [← this, M.involution]

/-! ### 2. Disjoint-Pair Matching Helpers -/

private def completeBoolGraph (n : Nat) : BoolGraph n where
  adj x y := !(x == y)
  symm x y := by
    by_cases h : x = y
    · subst h; simp
    · have hne : y ≠ x := fun h' => h h'.symm
      simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]
  irrefl x := by simp

private theorem mem_pairsVerts_of_mem {n : Nat} :
    ∀ (ps : List (Fin n × Fin n)) (p : Fin n × Fin n),
      p ∈ ps → p.1 ∈ pairsVerts ps ∧ p.2 ∈ pairsVerts ps
  | [], _, hp => by cases hp
  | r :: rs, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hr
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · have h := mem_pairsVerts_of_mem rs p hr
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.1),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.2)⟩

private theorem completeBoolGraph_adj_of_nodup {n : Nat} :
    ∀ (ps : List (Fin n × Fin n)), (pairsVerts ps).Nodup →
      ∀ p ∈ ps, (completeBoolGraph n).adj p.1 p.2 = true
  | [], _, _, hp => by cases hp
  | q :: qs, hnd', p, hp => by
    simp only [pairsVerts, List.nodup_cons] at hnd'
    rcases List.mem_cons.mp hp with rfl | hp'
    · have hne : p.1 ≠ p.2 := fun heq => hnd'.1 (heq ▸ List.mem_cons_self)
      simp [completeBoolGraph, hne]
    · exact completeBoolGraph_adj_of_nodup qs hnd'.2.2 p hp'

theorem pairPartner_involution_of_nodup {n : Nat} (pairs : List (Fin n × Fin n))
    (hnd : (pairsVerts pairs).Nodup) (x : Fin n) :
    pairPartner pairs (pairPartner pairs x) = x := by
  by_cases hx : x ∈ pairsVerts pairs
  · exact (pairPartner_mem_spec (completeBoolGraph n) pairs hnd
      (completeBoolGraph_adj_of_nodup pairs hnd) x hx).1
  · rw [pairPartner_not_mem pairs x hx, pairPartner_not_mem pairs x hx]

theorem pairPartner_of_mem_pairs {n : Nat} :
    ∀ (pairs : List (Fin n × Fin n)), (pairsVerts pairs).Nodup →
      ∀ p ∈ pairs, pairPartner pairs p.1 = p.2 ∧ pairPartner pairs p.2 = p.1
  | [], _, _, hp => by cases hp
  | q :: qs, hnd, p, hp => by
    simp only [pairsVerts, List.nodup_cons] at hnd
    have hq_ne : q.1 ≠ q.2 := fun h => hnd.1 (h ▸ List.mem_cons_self)
    have hq1_qs : q.1 ∉ pairsVerts qs := fun h => hnd.1 (List.mem_cons_of_mem _ h)
    have hq2_qs : q.2 ∉ pairsVerts qs := hnd.2.1
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp [pairPartner, hq_ne.symm]
    · have hp_verts := mem_pairsVerts_of_mem qs p hp'
      have h1q1 : p.1 ≠ q.1 := fun h => hq1_qs (h ▸ hp_verts.1)
      have h1q2 : p.1 ≠ q.2 := fun h => hq2_qs (h ▸ hp_verts.1)
      have h2q1 : p.2 ≠ q.1 := fun h => hq1_qs (h ▸ hp_verts.2)
      have h2q2 : p.2 ≠ q.2 := fun h => hq2_qs (h ▸ hp_verts.2)
      have ih := pairPartner_of_mem_pairs qs hnd.2.2 p hp'
      simp only [pairPartner, h1q1, h1q2, h2q1, h2q2, ite_false]
      exact ih

private theorem pairPartner_append_right {n : Nat} :
    ∀ (A B : List (Fin n × Fin n)) (x : Fin n),
      x ∉ pairsVerts A → pairPartner (A ++ B) x = pairPartner B x
  | [], _, _, _ => rfl
  | (a, b) :: as, B, x, hx => by
    simp only [pairsVerts, List.mem_cons, not_or] at hx
    simp only [List.cons_append, pairPartner, hx.1, hx.2.1, ite_false]
    exact pairPartner_append_right as B x hx.2.2

private theorem pairsVerts_append {n : Nat} :
    ∀ (A B : List (Fin n × Fin n)), pairsVerts (A ++ B) = pairsVerts A ++ pairsVerts B
  | [], _ => rfl
  | _ :: as, B => by
    simp only [List.cons_append, pairsVerts, pairsVerts_append as B]

private theorem mem_pairsVerts_iff {n : Nat} :
    ∀ (ps : List (Fin n × Fin n)) (x : Fin n),
      x ∈ pairsVerts ps ↔ ∃ p ∈ ps, x = p.1 ∨ x = p.2
  | [], _ => by simp [pairsVerts]
  | (a, b) :: rest, x => by
    simp only [pairsVerts, List.mem_cons]
    constructor
    · intro h
      rcases h with rfl | rfl | h
      · exact ⟨(x, b), Or.inl rfl, Or.inl rfl⟩
      · exact ⟨(a, x), Or.inl rfl, Or.inr rfl⟩
      · obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts_iff rest x).mp h
        exact ⟨p, Or.inr hp, hpx⟩
    · rintro ⟨p, hp, hpx⟩
      rcases hp with rfl | hp
      · rcases hpx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((mem_pairsVerts_iff rest x).mpr ⟨p, hp, hpx⟩))

/-! ### 3. Alternating-Path Structure & `M₁` Partner Helpers -/

/-- Canonical `M₁`-partner map on `Fin (2 * m)` (`2i ↔ 2i + 1`). -/
def m1Partner {m : Nat} (x : Fin (2 * m)) : Fin (2 * m) :=
  if h : x.val % 2 = 0 then ⟨x.val + 1, by have := x.isLt; omega⟩
  else ⟨x.val - 1, by have := x.isLt; omega⟩

theorem m1Partner_lt {m t : Nat} {x : Fin (2 * m)} (hx : x.val < 2 * t) :
    (m1Partner x).val < 2 * t := by
  by_cases h : x.val % 2 = 0
  · simp [m1Partner, h]; omega
  · simp [m1Partner, h]; omega

theorem m1Partner_involution {m : Nat} (x : Fin (2 * m)) :
    m1Partner (m1Partner x) = x := by
  apply Fin.ext
  by_cases h : x.val % 2 = 0
  · have hodd : ¬ (x.val + 1) % 2 = 0 := by omega
    simp [m1Partner, h, hodd]
  · have hev : (x.val - 1) % 2 = 0 := by omega
    simp [m1Partner, h, hev]
    omega

theorem m1Partner_rank_le {m t : Nat} (ht : t ≤ m - 2) (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    {x : Fin (2 * m)} (hx : x.val < 2 * t) :
    P'.rank x (m1Partner x) ≤ m - 1 := by
  have hi : x.val / 2 < t := by omega
  dsimp only [m1Partner]
  split
  · next hev =>
    have hpair := (hM1 (x.val / 2) hi).1
    have hx_eq : (⟨2 * (x.val / 2), by omega⟩ : Fin (2 * m)) = x := Fin.ext (by simp; omega)
    have hy_eq : (⟨2 * (x.val / 2) + 1, by omega⟩ : Fin (2 * m)) = ⟨x.val + 1, by have := x.isLt; omega⟩ :=
      Fin.ext (by simp; omega)
    rwa [hx_eq, hy_eq] at hpair
  · next hodd =>
    have hpair := (hM1 (x.val / 2) hi).2
    have hx_eq : (⟨2 * (x.val / 2) + 1, by omega⟩ : Fin (2 * m)) = x := Fin.ext (by simp; omega)
    have hy_eq : (⟨2 * (x.val / 2), by omega⟩ : Fin (2 * m)) = ⟨x.val - 1, by have := x.isLt; omega⟩ :=
      Fin.ext (by simp; omega)
    rwa [hx_eq, hy_eq] at hpair

/-- Alternating-path edges `[(u₀, v₁), (w₁, v₂), ..., (w_r, z)]` along `M₁`-pairs `path`. -/
def altBridges {n : Nat} (cur : Fin n) : List (Fin n × Fin n) → Fin n → List (Fin n × Fin n)
  | [], z => [(cur, z)]
  | (v, w) :: rest, z => (cur, v) :: altBridges w rest z

/-- Final `M₁`-vertex `w_r` of a nonempty `M₁`-pair sequence `p₀ :: ps`. -/
def lastW {n : Nat} (p0 : Fin n × Fin n) : List (Fin n × Fin n) → Fin n
  | [] => p0.2
  | p1 :: ps => lastW p1 ps

/-- Internal bridges `[(w₁, v₂), ..., (w_{r-1}, v_r)]` of `p₀ :: ps`. -/
def internalBridges {n : Nat} (p0 : Fin n × Fin n) : List (Fin n × Fin n) → List (Fin n × Fin n)
  | [] => []
  | p1 :: ps => (p0.2, p1.1) :: internalBridges p1 ps

private theorem pairsVerts_altBridges {n : Nat} :
    ∀ (path : List (Fin n × Fin n)) (cur z : Fin n),
      pairsVerts (altBridges cur path z) = cur :: (pairsVerts path ++ [z])
  | [], cur, z => rfl
  | (v, w) :: rest, cur, z => by
    simp only [altBridges, pairsVerts, List.cons_append, pairsVerts_altBridges rest w z]

private theorem head_mem_altBridges {n : Nat} (u0 z : Fin n) (p0 : Fin n × Fin n)
    (ps : List (Fin n × Fin n)) :
    (u0, p0.1) ∈ altBridges u0 (p0 :: ps) z :=
  List.mem_cons_self

private theorem last_mem_altBridges {n : Nat} :
    ∀ (ps : List (Fin n × Fin n)) (u0 z : Fin n) (p0 : Fin n × Fin n),
      (lastW p0 ps, z) ∈ altBridges u0 (p0 :: ps) z
  | [], u0, z, p0 => by
    simp [lastW, altBridges]
  | p1 :: ps', u0, z, p0 => by
    simp only [lastW, altBridges]
    exact List.mem_cons_of_mem _ (last_mem_altBridges ps' p0.2 z p1)

private theorem internalBridges_sub_altBridges {n : Nat} :
    ∀ (ps : List (Fin n × Fin n)) (u0 z : Fin n) (p0 : Fin n × Fin n) (ab : Fin n × Fin n),
      ab ∈ internalBridges p0 ps → ab ∈ altBridges u0 (p0 :: ps) z
  | [], _, _, _, _, hab => by cases hab
  | p1 :: ps', u0, z, p0, ab, hab => by
    simp only [internalBridges, List.mem_cons] at hab
    simp only [altBridges]
    rcases hab with rfl | hab'
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (internalBridges_sub_altBridges ps' p0.2 z p1 ab hab')

private theorem mem_pairsVerts_path_cases {n : Nat} :
    ∀ (ps : List (Fin n × Fin n)) (p0 : Fin n × Fin n) (x : Fin n),
      x ∈ pairsVerts (p0 :: ps) →
      x = p0.1 ∨ x = lastW p0 ps ∨ ∃ ab ∈ internalBridges p0 ps, x = ab.1 ∨ x = ab.2
  | [], p0, x, hx => by
    simp only [pairsVerts, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | p1 :: ps', p0, x, hx => by
    dsimp only [pairsVerts] at hx
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact Or.inl rfl
    · rcases List.mem_cons.mp hx1 with rfl | hx'
      · exact Or.inr (Or.inr ⟨(p0.2, p1.1), List.mem_cons_self, Or.inl rfl⟩)
      · have ih := mem_pairsVerts_path_cases ps' p1 x hx'
        rcases ih with rfl | hlast | ⟨ab, hab, hxy⟩
        · exact Or.inr (Or.inr ⟨(p0.2, p1.1), List.mem_cons_self, Or.inr rfl⟩)
        · exact Or.inr (Or.inl hlast)
        · exact Or.inr (Or.inr ⟨ab, List.mem_cons_of_mem _ hab, hxy⟩)

/-! ### 4. Main `≤ 1-Asym + H_{m-1}` Alternating-Path Stability Lemma -/

/-- **`≤ 1-Asym + H_{m-1}` Alternating-Path Stability Lemma (`admitsKStable_of_oneAsym_altPath`)**:
    In Case Ib (`3 ≤ m`, `t ≤ m - 2`) with `f : U₀ → U₀` having `r_u(f u) = m` and `r_v(f⁻¹ v) = 1`:
    Let `p₀ :: ps` be an arbitrary nonempty (`r ≥ 1`) sequence of distinct `M₁`-pairs (`w = m1Partner v`),
    `v₁ := p₀.1`, `w_r := lastW p₀ ps`, and let `rest` be an `f`-compatible pairing of `U₀ \ {u₀}`.
    If every internal bridge in `internalBridges p₀ ps` is in `H_{m-1}` EXCEPT possibly one
    asymmetric `G_{≤ m-1}` bridge (`qOpt = some (q*, p*)`) leaving a single non-immune endpoint `q*`,
    and none of the at most `7` non-immune active pairs among `{u₀, v₁, q*, w_r, z}` blocks `M`,
    then `P'` admits an `(m - 1)`-stable matching. -/
theorem admitsKStable_of_oneAsym_altPath {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (f : Fin (2 * m) → Fin (2 * m))
    (hf_prop : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u (f u) = m)
    (hf_surj : ∀ v : Fin (2 * m), 2 * t ≤ v.val → v.val < 2 * m - 1 →
      ∃ u : Fin (2 * m), 2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ f u = v ∧ P'.rank v u = 1)
    (u0 : Fin (2 * m)) (hu0_ge : 2 * t ≤ u0.val) (hu0_lt : u0.val < 2 * m - 1)
    (rest : List (Fin (2 * m))) (hrest_nd : rest.Nodup) (hrest_ev : rest.length % 2 = 0)
    (hrest_mem : ∀ x : Fin (2 * m), x ∈ rest ↔ 2 * t ≤ x.val ∧ x.val < 2 * m - 1 ∧ x ≠ u0)
    (hrest_match : ∀ v ∈ rest,
      let M_rest := matchingOfList rest hrest_nd hrest_ev
      P'.rank v (M_rest.partner v) ≤ m - 1 ∨ M_rest.partner v = f v)
    (p0 : Fin (2 * m) × Fin (2 * m)) (ps : List (Fin (2 * m) × Fin (2 * m)))
    (hpath_m1 : ∀ p ∈ p0 :: ps, p.1.val < 2 * t ∧ p.2 = m1Partner p.1)
    (hpath_nd : (pairsVerts (p0 :: ps)).Nodup)
    (qOpt : Option (Fin (2 * m) × Fin (2 * m)))
    (hq_bridge : ∀ q p : Fin (2 * m), qOpt = some (q, p) →
      (q, p) ∈ internalBridges p0 ps ∨ (p, q) ∈ internalBridges p0 ps)
    (hbridges : ∀ ab ∈ internalBridges p0 ps,
      (P'.rank ab.1 ab.2 ≤ m - 1 ∧ P'.rank ab.2 ab.1 ≤ m - 1) ∨
      (∃ q p, qOpt = some (q, p) ∧
        ((ab.1 = q ∧ ab.2 = p ∧ P'.rank ab.2 ab.1 ≤ m - 1) ∨
         (ab.2 = q ∧ ab.1 = p ∧ P'.rank ab.1 ab.2 ≤ m - 1))))
    (hno_u0_wr : ¬ (P'.rank u0 (lastW p0 ps) + (m - 1) ≤ P'.rank u0 p0.1 ∧
                    P'.rank (lastW p0 ps) u0 + (m - 1) ≤ P'.rank (lastW p0 ps) ⟨2 * m - 1, by omega⟩))
    (hno_v1_z : ¬ (P'.rank p0.1 ⟨2 * m - 1, by omega⟩ + (m - 1) ≤ P'.rank p0.1 u0 ∧
                   P'.rank ⟨2 * m - 1, by omega⟩ p0.1 + (m - 1) ≤ P'.rank ⟨2 * m - 1, by omega⟩ (lastW p0 ps)))
    (hno_v1_wr : ¬ (P'.rank p0.1 (lastW p0 ps) + (m - 1) ≤ P'.rank p0.1 u0 ∧
                    P'.rank (lastW p0 ps) p0.1 + (m - 1) ≤ P'.rank (lastW p0 ps) ⟨2 * m - 1, by omega⟩))
    (hno_q : ∀ q p : Fin (2 * m), qOpt = some (q, p) →
      ¬ (P'.rank u0 q + (m - 1) ≤ P'.rank u0 p0.1 ∧ P'.rank q u0 + (m - 1) ≤ P'.rank q p) ∧
      ¬ (P'.rank p0.1 q + (m - 1) ≤ P'.rank p0.1 u0 ∧ P'.rank q p0.1 + (m - 1) ≤ P'.rank q p) ∧
      ¬ (P'.rank q (lastW p0 ps) + (m - 1) ≤ P'.rank q p ∧
         P'.rank (lastW p0 ps) q + (m - 1) ≤ P'.rank (lastW p0 ps) ⟨2 * m - 1, by omega⟩) ∧
      ¬ (P'.rank q ⟨2 * m - 1, by omega⟩ + (m - 1) ≤ P'.rank q p ∧
         P'.rank ⟨2 * m - 1, by omega⟩ q + (m - 1) ≤ P'.rank ⟨2 * m - 1, by omega⟩ (lastW p0 ps))) :
    admitsKStable P' (m - 1) := by
  let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  let path := p0 :: ps
  let pathVerts := pairsVerts path
  let v1 := p0.1
  let wr := lastW p0 ps
  let M_rest := matchingOfList rest hrest_nd hrest_ev
  have hpath_lt : ∀ x ∈ pathVerts, x.val < 2 * t := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts_iff path x).mp hx
    have hpm := hpath_m1 p hp
    rcases hpx with rfl | rfl
    · exact hpm.1
    · rw [hpm.2]; exact m1Partner_lt hpm.1
  have hpath_m1_closed : ∀ x ∈ pathVerts, m1Partner x ∈ pathVerts := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts_iff path x).mp hx
    have hpm := hpath_m1 p hp
    apply (mem_pairsVerts_iff path (m1Partner x)).mpr
    refine ⟨p, hp, ?_⟩
    rcases hpx with rfl | rfl
    · exact Or.inr hpm.2.symm
    · rw [hpm.2, m1Partner_involution]; exact Or.inl rfl
  let keptIdx : List (Fin t) :=
    (List.finRange t).filter (fun i => decide (⟨2 * i.val, by omega⟩ ∉ pathVerts))
  let v1Kept : List (Fin (2 * m) × Fin (2 * m)) :=
    keptIdx.map (fun i => (⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩))
  let activePairs := v1Kept ++ altBridges u0 path z
  have hv1Kept_mem : ∀ x : Fin (2 * m), x ∈ pairsVerts v1Kept ↔ x.val < 2 * t ∧ x ∉ pathVerts := by
    intro x
    constructor
    · intro hx
      obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts_iff v1Kept x).mp hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi_nmem : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ∉ pathVerts := by
        simpa [keptIdx] using (List.mem_filter.mp hi).2
      have hx_lt : x.val < 2 * t := by
        rcases hpx with rfl | rfl <;> simp <;> omega
      have hx_nmem : x ∉ pathVerts := by
        rcases hpx with h1 | h2
        · rw [h1]; exact hi_nmem
        · intro hmem
          have hm1 := hpath_m1_closed _ hmem
          have hm1_eq : m1Partner x = ⟨2 * i.val, by omega⟩ := by
            rw [h2]
            apply Fin.ext
            simp [m1Partner]
          rw [hm1_eq] at hm1
          exact hi_nmem hm1
      exact ⟨hx_lt, hx_nmem⟩
    · intro ⟨hx_lt, hx_nmem⟩
      let i : Fin t := ⟨x.val / 2, by omega⟩
      have hi_nmem : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ∉ pathVerts := by
        intro hmem
        by_cases hev : x.val % 2 = 0
        · have hxeq : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) = x := Fin.ext (by simp [i]; omega)
          rw [hxeq] at hmem; exact hx_nmem hmem
        · have hm1 := hpath_m1_closed _ hmem
          have hev2 : (2 * i.val) % 2 = 0 := by omega
          have hm1_eq : m1Partner ⟨2 * i.val, by omega⟩ = x := by
            apply Fin.ext
            simp [m1Partner, hev2, i]
            omega
          rw [hm1_eq] at hm1
          exact hx_nmem hm1
      have hi_mem : i ∈ keptIdx := by
        simp [keptIdx, hi_nmem]
      apply (mem_pairsVerts_iff v1Kept x).mpr
      refine ⟨(⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩),
        List.mem_map_of_mem hi_mem, ?_⟩
      by_cases hev : x.val % 2 = 0
      · left; exact Fin.ext (by simp [i]; omega)
      · right; exact Fin.ext (by simp [i]; omega)
  have hv1Kept_nd : (pairsVerts v1Kept).Nodup := by
    have aux : ∀ (l : List (Fin t)), l.Nodup →
        (pairsVerts (l.map (fun i => ((⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩) :
          Fin (2 * m) × Fin (2 * m))))).Nodup := by
      intro l hnd
      induction l with
      | nil => simp [pairsVerts]
      | cons i is ih =>
        have hnd' := List.nodup_cons.mp hnd
        simp only [List.map_cons, pairsVerts, List.nodup_cons]
        have hne : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * i.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        have h1_is : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ∉
            pairsVerts (is.map (fun j => (⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩))) := by
          intro hm
          obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts_iff _ _).mp hm
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
          have hveq : (2 * i.val = 2 * j.val) ∨ (2 * i.val = 2 * j.val + 1) := by
            rcases hpx with h | h <;> have := congrArg Fin.val h <;> simp at this <;> omega
          have hij : i = j := Fin.ext (by omega)
          exact hnd'.1 (hij ▸ hj)
        have h2_is : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) ∉
            pairsVerts (is.map (fun j => (⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩))) := by
          intro hm
          obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts_iff _ _).mp hm
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
          have hveq : (2 * i.val + 1 = 2 * j.val) ∨ (2 * i.val + 1 = 2 * j.val + 1) := by
            rcases hpx with h | h <;> have := congrArg Fin.val h <;> simp at this <;> omega
          have hij : i = j := Fin.ext (by omega)
          exact hnd'.1 (hij ▸ hj)
        refine ⟨fun hm => ?_, h2_is, ih hnd'.2⟩
        rcases List.mem_cons.mp hm with heq | hm'
        · exact hne heq
        · exact h1_is hm'
    exact aux keptIdx ((List.nodup_finRange t).filter _)
  have halt_nd : (pairsVerts (altBridges u0 path z)).Nodup := by
    rw [pairsVerts_altBridges path u0 z, List.nodup_cons]
    have hu0_nmem_p : u0 ∉ pathVerts := fun h => by have := hpath_lt u0 h; omega
    have hz_nmem_p : z ∉ pathVerts := fun h => by have := hpath_lt z h; simp [z] at this; omega
    have hu0z : u0 ≠ z := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
    refine ⟨fun hm => ?_, ?_⟩
    · rcases List.mem_append.mp hm with hm1 | hm2
      · exact hu0_nmem_p hm1
      · rw [List.mem_singleton] at hm2; exact hu0z hm2
    · rw [List.nodup_append]
      exact ⟨hpath_nd, by simp, fun a ha b hb heq => by
        rw [List.mem_singleton] at hb; subst hb; exact hz_nmem_p (heq ▸ ha)⟩
  have hact_nd : (pairsVerts activePairs).Nodup := by
    dsimp only [activePairs]
    rw [pairsVerts_append, List.nodup_append]
    refine ⟨hv1Kept_nd, halt_nd, fun a ha b hb heq => ?_⟩
    subst heq
    have ha' := (hv1Kept_mem a).mp ha
    rw [pairsVerts_altBridges path u0 z, List.mem_cons] at hb
    rcases hb with rfl | hb'
    · omega
    · rcases List.mem_append.mp hb' with hp | hz'
      · exact ha'.2 hp
      · rw [List.mem_singleton] at hz'; subst hz'; simp [z] at ha'; omega
  let partnerFn : Fin (2 * m) → Fin (2 * m) := fun x =>
    if x ∈ rest then M_rest.partner x
    else pairPartner activePairs x
  have hact_disj_rest : ∀ x : Fin (2 * m), x ∈ rest → x ∉ pairsVerts activePairs := by
    intro x hx hact
    have hx_info := (hrest_mem x).mp hx
    dsimp only [activePairs] at hact
    rw [pairsVerts_append, List.mem_append] at hact
    rcases hact with h1 | h2
    · have := (hv1Kept_mem x).mp h1; omega
    · rw [pairsVerts_altBridges path u0 z, List.mem_cons] at h2
      rcases h2 with rfl | h2'
      · exact hx_info.2.2 rfl
      · rcases List.mem_append.mp h2' with hp | hz'
        · have := hpath_lt x hp; omega
        · rw [List.mem_singleton] at hz'; subst hz'; simp [z] at hx_info
  have hact_closed : ∀ x : Fin (2 * m), x ∉ rest → pairPartner activePairs x ∉ rest := by
    intro x hx hmem
    have hnot := hact_disj_rest _ hmem
    have hinv := pairPartner_involution_of_nodup activePairs hact_nd x
    by_cases hxa : x ∈ pairsVerts activePairs
    · have hpa_nmem : pairPartner activePairs x ∉ pairsVerts activePairs := hnot
      rw [pairPartner_not_mem activePairs _ hpa_nmem] at hinv
      rw [hinv] at hmem
      exact hx hmem
    · rw [pairPartner_not_mem activePairs x hxa] at hmem
      exact hx hmem
  let M : Matching (2 * m) := {
    partner := partnerFn
    involution := fun x => by
      dsimp only [partnerFn]
      by_cases hx : x ∈ rest
      · have hmx : M_rest.partner x ∈ rest :=
          ((matchingOfList_spec rest hrest_nd hrest_ev x).1 hx).1
        simp only [hx, hmx, ite_true]
        exact M_rest.involution x
      · have hpx : pairPartner activePairs x ∉ rest := hact_closed x hx
        simp only [hx, hpx, ite_false]
        exact pairPartner_involution_of_nodup activePairs hact_nd x
  }
  have hM_rest : ∀ v ∈ rest, M.partner v = M_rest.partner v := fun v hv => by
    simp only [M, partnerFn, hv, ite_true]
  have hM_act_pair : ∀ (a b : Fin (2 * m)), (a, b) ∈ altBridges u0 path z →
      M.partner a = b ∧ M.partner b = a := by
    intro a b hab
    have hab_act : (a, b) ∈ activePairs := List.mem_append_right _ hab
    have ha_v : a ∈ pairsVerts activePairs :=
      (mem_pairsVerts_iff activePairs a).mpr ⟨(a, b), hab_act, Or.inl rfl⟩
    have hb_v : b ∈ pairsVerts activePairs :=
      (mem_pairsVerts_iff activePairs b).mpr ⟨(a, b), hab_act, Or.inr rfl⟩
    have ha_nr : a ∉ rest := fun h => hact_disj_rest a h ha_v
    have hb_nr : b ∉ rest := fun h => hact_disj_rest b h hb_v
    have hpp := pairPartner_of_mem_pairs activePairs hact_nd (a, b) hab_act
    simp only [M, partnerFn, ha_nr, hb_nr, ite_false]
    exact hpp
  have hM_u0 : M.partner u0 = v1 ∧ M.partner v1 = u0 :=
    hM_act_pair u0 v1 (head_mem_altBridges u0 z p0 ps)
  have hM_wr : M.partner wr = z ∧ M.partner z = wr :=
    hM_act_pair wr z (last_mem_altBridges ps u0 z p0)
  have hM_kept : ∀ x : Fin (2 * m), x.val < 2 * t → x ∉ pathVerts →
      P'.rank x (M.partner x) ≤ m - 1 := by
    intro x hx_lt hx_nmem
    have hx_nr : x ∉ rest := fun h => by have := ((hrest_mem x).mp h).1; omega
    have hx_kept : x ∈ pairsVerts v1Kept := (hv1Kept_mem x).mpr ⟨hx_lt, hx_nmem⟩
    obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts_iff v1Kept x).mp hx_kept
    have hp_act : p ∈ activePairs := List.mem_append_left _ hp
    have hpp := pairPartner_of_mem_pairs activePairs hact_nd p hp_act
    have hpx_eq : M.partner x = m1Partner x := by
      simp only [M, partnerFn, hx_nr, ite_false]
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      rcases hpx with h1 | h2
      · rw [h1, hpp.1]; apply Fin.ext; dsimp [m1Partner]; split <;> simp_all <;> omega
      · rw [h2, hpp.2]; apply Fin.ext; dsimp [m1Partner]; split <;> simp_all <;> omega
    rw [hpx_eq]
    exact m1Partner_rank_le ht P' hM1 hx_lt
  have hM_q : ∀ q p : Fin (2 * m), qOpt = some (q, p) → M.partner q = p := by
    intro q p hqp
    rcases hq_bridge q p hqp with hmem | hmem
    · exact (hM_act_pair q p (internalBridges_sub_altBridges ps u0 z p0 (q, p) hmem)).1
    · exact (hM_act_pair p q (internalBridges_sub_altBridges ps u0 z p0 (p, q) hmem)).2
  have hM_path_imm : ∀ x ∈ pathVerts, x ≠ v1 → x ≠ wr →
      (∀ q p : Fin (2 * m), qOpt = some (q, p) → x ≠ q) →
      P'.rank x (M.partner x) ≤ m - 1 := by
    intro x hx hxv hxw hxq
    rcases mem_pairsVerts_path_cases ps p0 x hx with heq | heq | ⟨ab, hab, hxab⟩
    · exact absurd heq hxv
    · exact absurd heq hxw
    · have hab_act := hM_act_pair ab.1 ab.2 (internalBridges_sub_altBridges ps u0 z p0 ab hab)
      rcases hbridges ab hab with ⟨h1, h2⟩ | ⟨q, p, hqp, hcas⟩
      · rcases hxab with rfl | rfl
        · rw [hab_act.1]; exact h1
        · rw [hab_act.2]; exact h2
      · have hne_q := hxq q p hqp
        rcases hcas with ⟨rfl, rfl, hle⟩ | ⟨rfl, rfl, hle⟩
        · rcases hxab with h1 | h2
          · exact absurd h1 hne_q
          · subst h2; rw [hab_act.2]; exact hle
        · rcases hxab with h1 | h2
          · subst h1; rw [hab_act.1]; exact hle
          · exact absurd h2 hne_q
  have hv1_lt : v1.val < 2 * t := (hpath_m1 p0 List.mem_cons_self).1
  have hu0_bd : P'.rank u0 (M.partner u0) ≤ 2 * m - 2 := by
    rw [hM_u0.1]
    have hne_z : v1 ≠ z := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
    have hne_u0 : v1 ≠ u0 := fun h => by subst h; omega
    have hle := (P'.valid.2.1 u0 v1 hne_u0).2
    have hneq_r : P'.rank u0 v1 ≠ P'.rank u0 z := fun h => hne_z (P'.valid.2.2 u0 v1 z h)
    have hrz : P'.rank u0 z = 2 * m - 1 := hCaseIb u0 hu0_ge hu0_lt
    omega
  have hinert := even_rank1_inertness_gen hm ht P' f hf_prop hf_surj u0 M hu0_bd (fun v hv1 hv2 hvu0 => by
    have hv_rest : v ∈ rest := (hrest_mem v).mpr ⟨hv1, hv2, hvu0⟩
    rw [hM_rest v hv_rest]
    exact hrest_match v hv_rest)
  have hactive_mem : ∀ x y : Fin (2 * m), isKBlockingPair P' M (m - 1) x y →
      x = u0 ∨ x = v1 ∨ x = wr ∨ x = z ∨ (∃ q p, qOpt = some (q, p) ∧ x = q) := by
    intro x y hbp
    have hnot_imm : ¬ (P'.rank x (M.partner x) ≤ m - 1) := fun himm => by
      have hpos := (P'.valid.2.1 x y hbp.1.symm).1
      have h1 := hbp.2.2.1
      omega
    by_cases hx_lt : x.val < 2 * t
    · by_cases hx_p : x ∈ pathVerts
      · by_cases hxv : x = v1
        · exact Or.inr (Or.inl hxv)
        · by_cases hxw : x = wr
          · exact Or.inr (Or.inr (Or.inl hxw))
          · by_cases hxq : ∃ q p, qOpt = some (q, p) ∧ x = q
            · exact Or.inr (Or.inr (Or.inr (Or.inr hxq)))
            · exfalso
              apply hnot_imm
              exact hM_path_imm x hx_p hxv hxw (fun q p hqp h => hxq ⟨q, p, hqp, h⟩)
      · exact absurd (hM_kept x hx_lt hx_p) hnot_imm
    · by_cases hxz : x = z
      · exact Or.inr (Or.inr (Or.inr (Or.inl hxz)))
      · by_cases hxu : x = u0
        · exact Or.inl hxu
        · exfalso
          have hx_lt' : x.val < 2 * m - 1 := by
            have : x.val ≠ 2 * m - 1 := fun h => hxz (Fin.ext (by simp [z]; exact h))
            omega
          exact hinert x y hbp ⟨by omega, hx_lt', hxu⟩
  have hno_u0_z : ∀ x y : Fin (2 * m), isKBlockingPair P' M (m - 1) x y →
      ¬ (x = u0 ∧ y = z) := by
    intro x y hbp ⟨hx, hy⟩
    rw [hx, hy] at hbp
    have h1 := hbp.2.2.1
    rw [hCaseIb u0 hu0_ge hu0_lt] at h1
    omega
  -- Check an ordered pair `(x, y)` is not blocking; also handles symmetric `(y, x)` via `isKBlockingPair_symm`
  have check_ord : ∀ a b : Fin (2 * m), isKBlockingPair P' M (m - 1) a b →
      (a = u0 ∨ a = v1 ∨ a = wr ∨ a = z ∨ (∃ q p, qOpt = some (q, p) ∧ a = q)) →
      (b = u0 ∨ b = v1 ∨ b = wr ∨ b = z ∨ (∃ q p, qOpt = some (q, p) ∧ b = q)) →
      False := by
    intro a b hbp ha hb
    rcases ha with ha | ha | ha | ha | ⟨q, p, hqp, ha⟩ <;>
      rcases hb with hb | hb | hb | hb | ⟨q', p', hqp', hb⟩
    · exact hbp.1 (ha.trans hb.symm)
    · rw [ha, hb] at hbp; exact hbp.2.1 hM_u0.1
    · rw [ha, hb] at hbp; apply hno_u0_wr; refine ⟨?_, ?_⟩
      · have h1 := hbp.2.2.1; rwa [hM_u0.1] at h1
      · have h2 := hbp.2.2.2; rwa [hM_wr.1] at h2
    · exact hno_u0_z a b hbp ⟨ha, hb⟩
    · rw [ha, hb] at hbp; apply (hno_q q' p' hqp').1; refine ⟨?_, ?_⟩
      · have h1 := hbp.2.2.1; rwa [hM_u0.1] at h1
      · have h2 := hbp.2.2.2; rwa [hM_q q' p' hqp'] at h2
    · rw [ha, hb] at hbp; exact hbp.2.1 hM_u0.2
    · exact hbp.1 (ha.trans hb.symm)
    · rw [ha, hb] at hbp; apply hno_v1_wr; refine ⟨?_, ?_⟩
      · have h1 := hbp.2.2.1; rwa [hM_u0.2] at h1
      · have h2 := hbp.2.2.2; rwa [hM_wr.1] at h2
    · rw [ha, hb] at hbp; apply hno_v1_z; refine ⟨?_, ?_⟩
      · have h1 := hbp.2.2.1; rwa [hM_u0.2] at h1
      · have h2 := hbp.2.2.2; rwa [hM_wr.2] at h2
    · rw [ha, hb] at hbp; apply (hno_q q' p' hqp').2.1; refine ⟨?_, ?_⟩
      · have h1 := hbp.2.2.1; rwa [hM_u0.2] at h1
      · have h2 := hbp.2.2.2; rwa [hM_q q' p' hqp'] at h2
    · rw [ha, hb] at hbp; apply hno_u0_wr; refine ⟨?_, ?_⟩
      · have h2 := hbp.2.2.2; rwa [hM_u0.1] at h2
      · have h1 := hbp.2.2.1; rwa [hM_wr.1] at h1
    · rw [ha, hb] at hbp; apply hno_v1_wr; refine ⟨?_, ?_⟩
      · have h2 := hbp.2.2.2; rwa [hM_u0.2] at h2
      · have h1 := hbp.2.2.1; rwa [hM_wr.1] at h1
    · exact hbp.1 (ha.trans hb.symm)
    · rw [ha, hb] at hbp; exact hbp.2.1 hM_wr.1
    · rw [ha, hb] at hbp; apply (hno_q q' p' hqp').2.2.1; refine ⟨?_, ?_⟩
      · have h2 := hbp.2.2.2; rwa [hM_q q' p' hqp'] at h2
      · have h1 := hbp.2.2.1; rwa [hM_wr.1] at h1
    · exact hno_u0_z b a (isKBlockingPair_symm P' M (m - 1) hbp) ⟨hb, ha⟩
    · rw [ha, hb] at hbp; apply hno_v1_z; refine ⟨?_, ?_⟩
      · have h2 := hbp.2.2.2; rwa [hM_u0.2] at h2
      · have h1 := hbp.2.2.1; rwa [hM_wr.2] at h1
    · rw [ha, hb] at hbp; exact hbp.2.1 hM_wr.2
    · exact hbp.1 (ha.trans hb.symm)
    · rw [ha, hb] at hbp; apply (hno_q q' p' hqp').2.2.2; refine ⟨?_, ?_⟩
      · have h2 := hbp.2.2.2; rwa [hM_q q' p' hqp'] at h2
      · have h1 := hbp.2.2.1; rwa [hM_wr.2] at h1
    · rw [ha, hb] at hbp; apply (hno_q q p hqp).1; refine ⟨?_, ?_⟩
      · have h2 := hbp.2.2.2; rwa [hM_u0.1] at h2
      · have h1 := hbp.2.2.1; rwa [hM_q q p hqp] at h1
    · rw [ha, hb] at hbp; apply (hno_q q p hqp).2.1; refine ⟨?_, ?_⟩
      · have h2 := hbp.2.2.2; rwa [hM_u0.2] at h2
      · have h1 := hbp.2.2.1; rwa [hM_q q p hqp] at h1
    · rw [ha, hb] at hbp; apply (hno_q q p hqp).2.2.1; refine ⟨?_, ?_⟩
      · have h1 := hbp.2.2.1; rwa [hM_q q p hqp] at h1
      · have h2 := hbp.2.2.2; rwa [hM_wr.1] at h2
    · rw [ha, hb] at hbp; apply (hno_q q p hqp).2.2.2; refine ⟨?_, ?_⟩
      · have h1 := hbp.2.2.1; rwa [hM_q q p hqp] at h1
      · have h2 := hbp.2.2.2; rwa [hM_wr.2] at h2
    · rw [hqp] at hqp'
      have hqq : q = q' := congrArg Prod.fst (Option.some.inj hqp')
      exact hbp.1 (ha.trans (hqq.trans hb.symm))
  exact ⟨M, fun x y hbp =>
    check_ord x y hbp (hactive_mem x y hbp) (hactive_mem y x (isKBlockingPair_symm P' M (m - 1) hbp))⟩

/-- **`0-Asym` (`H_{m-1}`-Only) Alternating-Path Stability Corollary**:
    When all internal bridges in `internalBridges p₀ ps` belong to `H_{m-1}`, stability reduces to
    the `3` active-pair non-blocking conditions `(u₀, w_r), (v₁, z), (v₁, w_r)`. -/
theorem admitsKStable_of_zeroAsym_altPath {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (f : Fin (2 * m) → Fin (2 * m))
    (hf_prop : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u (f u) = m)
    (hf_surj : ∀ v : Fin (2 * m), 2 * t ≤ v.val → v.val < 2 * m - 1 →
      ∃ u : Fin (2 * m), 2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ f u = v ∧ P'.rank v u = 1)
    (u0 : Fin (2 * m)) (hu0_ge : 2 * t ≤ u0.val) (hu0_lt : u0.val < 2 * m - 1)
    (rest : List (Fin (2 * m))) (hrest_nd : rest.Nodup) (hrest_ev : rest.length % 2 = 0)
    (hrest_mem : ∀ x : Fin (2 * m), x ∈ rest ↔ 2 * t ≤ x.val ∧ x.val < 2 * m - 1 ∧ x ≠ u0)
    (hrest_match : ∀ v ∈ rest,
      let M_rest := matchingOfList rest hrest_nd hrest_ev
      P'.rank v (M_rest.partner v) ≤ m - 1 ∨ M_rest.partner v = f v)
    (p0 : Fin (2 * m) × Fin (2 * m)) (ps : List (Fin (2 * m) × Fin (2 * m)))
    (hpath_m1 : ∀ p ∈ p0 :: ps, p.1.val < 2 * t ∧ p.2 = m1Partner p.1)
    (hpath_nd : (pairsVerts (p0 :: ps)).Nodup)
    (hbridges : ∀ ab ∈ internalBridges p0 ps,
      P'.rank ab.1 ab.2 ≤ m - 1 ∧ P'.rank ab.2 ab.1 ≤ m - 1)
    (hno_u0_wr : ¬ (P'.rank u0 (lastW p0 ps) + (m - 1) ≤ P'.rank u0 p0.1 ∧
                    P'.rank (lastW p0 ps) u0 + (m - 1) ≤ P'.rank (lastW p0 ps) ⟨2 * m - 1, by omega⟩))
    (hno_v1_z : ¬ (P'.rank p0.1 ⟨2 * m - 1, by omega⟩ + (m - 1) ≤ P'.rank p0.1 u0 ∧
                   P'.rank ⟨2 * m - 1, by omega⟩ p0.1 + (m - 1) ≤ P'.rank ⟨2 * m - 1, by omega⟩ (lastW p0 ps)))
    (hno_v1_wr : ¬ (P'.rank p0.1 (lastW p0 ps) + (m - 1) ≤ P'.rank p0.1 u0 ∧
                    P'.rank (lastW p0 ps) p0.1 + (m - 1) ≤ P'.rank (lastW p0 ps) ⟨2 * m - 1, by omega⟩)) :
    admitsKStable P' (m - 1) :=
  admitsKStable_of_oneAsym_altPath hm ht P' hM1 hCaseIb f hf_prop hf_surj u0 hu0_ge hu0_lt
    rest hrest_nd hrest_ev hrest_mem hrest_match p0 ps hpath_m1 hpath_nd none
    (fun _ _ h => by cases h) (fun ab hab => Or.inl (hbridges ab hab))
    hno_u0_wr hno_v1_z hno_v1_wr (fun _ _ h => by cases h)

end StableRoommates
