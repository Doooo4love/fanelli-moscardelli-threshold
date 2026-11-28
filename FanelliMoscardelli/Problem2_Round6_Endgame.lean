module

public import FanelliMoscardelli.Problem2_Defs
public import FanelliMoscardelli.Problem2_Bounds
public import FanelliMoscardelli.Problem2_Upper_Tutte
public import FanelliMoscardelli.Problem2_Upper
public import FanelliMoscardelli.Problem2_Upper_CaseIb
public import FanelliMoscardelli.Problem2_Upper_UltraIb
public import FanelliMoscardelli.Problem2_Round3
public import FanelliMoscardelli.Problem2_Round3_Asymp
public import FanelliMoscardelli.Problem2_Round4_Forcing
public import FanelliMoscardelli.Problem2_Round4_Asymp
public import FanelliMoscardelli.Problem2_Round5_Bridge
public import FanelliMoscardelli.Problem2_Round6_HmForcing

/-!
# Problem 2 Round 6 — Breakthrough 6C Structural Theorems & Round 6 Endgame

Formalizes in Lean 4 core (`Init` only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`):
1. **`hm_Ustar_bp_free` (Theorem 6C-1a):**
   For any `PrefProfile (2 * m)` and matching `M : Matching (2 * m)`, if `Ustar` has
   `H_m[Ustar] = ∅` and `M` pairs `Ustar` completely within `Ustar` (`M.partner u ∈ Ustar`
   and `M.partner u ≠ u`), then **zero** `(m - 1)`-blocking pairs lie inside `Ustar`.
2. **`rm_top1_unique` (Theorem 6C-1b):**
   If `Mstar ⊆ H_m(P)` and `M` agrees with `Mstar` on `V(Mstar)` (`Mstar.partner x ≠ x`), then
   every `v ∈ V(Mstar) \ R_m(Mstar)` (`P.rank v (Mstar.partner v) ≤ m - 1`) is `(m - 1)`-immune,
   and every `a ∈ V(Mstar)` in a blocking pair `(a, b)` satisfies `P.rank a (Mstar.partner a) = m`
   (`a ∈ R_m(Mstar)`) and `P.rank a b = 1` (`b = top₁(a)` is unique).
3. **`t1_bp_classification` (Corollary 6C-1c):**
   Combining 6C-1a and 6C-1b (`2 ≤ m`), every `(m - 1)`-blocking pair `{a, b}` of `Mstar ∪ M_{Ustar}`
   is either a mutual `T₁` 2-cycle `a ↔ b` in `R_m(Mstar)` (and `{Mstar(a), Mstar(b)} ∉ H_m(P)`
   whenever `Mstar` maximizes `|Mstar ∩ H_{m-1}(P)|`) or a `T₁`-arc `a → b ∈ Ustar` (`a ∈ R_m(Mstar)`).
4. **`bipartite_gs_no_crossing_bp` (Lemma 6C-2a):**
   Under any bipartition `A, B` and any semiorder-consistent key (`P.rank x y + k ≤ P.rank x y' →
   key x y < key x y'`), a key-stable matching produces **zero** `k`-blocking pairs crossing `A ↔ B`.
5. **`ur_ib_Ustar_bound` (Theorem 6C-1d):**
   In any Ultra-Rigid Case Ib profile (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
   there exists a matching `Mhm ⊆ H_m(P')` whose unmatched vertices `Ustar` satisfy
   `Ustar.length ≤ 1 + (2 * m - 2 * t - 1) / 3` (in particular, `Ustar.length ≤ 2` when `t = m - 2`).
-/

@[expose] public section

namespace StableRoommates

/-! ### 1. Breakthrough 6C-1 & 6C-2 Structural Theorems -/

/-- **Theorem 6C-1a (`hm_Ustar_bp_free`)**:
    If `H_m[Ustar] = ∅` and `M` pairs `Ustar` within itself with no fixed points in `Ustar`,
    then NO pair `(u, v)` with `u, v ∈ Ustar` is an `(m - 1)`-blocking pair of `M`. -/
theorem hm_Ustar_bp_free {m : Nat} (P : PrefProfile (2 * m)) (M : Matching (2 * m))
    (Ustar : List (Fin (2 * m)))
    (hHm_empty : ∀ u ∈ Ustar, ∀ v ∈ Ustar, u ≠ v → ¬ (P.rank u v ≤ m ∧ P.rank v u ≤ m))
    (hM_closed : ∀ u ∈ Ustar, M.partner u ∈ Ustar ∧ M.partner u ≠ u) :
    ∀ u ∈ Ustar, ∀ v ∈ Ustar, ¬ isKBlockingPair P M (m - 1) u v := by
  intro u hu v hv ⟨huv, _, h1, h2⟩
  have hm1 : 1 ≤ m := by
    have hlt := u.isLt
    omega
  have hMu_ne : M.partner u ≠ u := (hM_closed u hu).2
  have hMv_ne : M.partner v ≠ v := (hM_closed v hv).2
  have hbu := (P.valid.2.1 u (M.partner u) hMu_ne).2
  have hbv := (P.valid.2.1 v (M.partner v) hMv_ne).2
  exact hHm_empty u hu v hv huv ⟨by omega, by omega⟩

/-- **Theorem 6C-1b (`rm_top1_unique`)**:
    For any matching `Mstar` with `Mstar ⊆ H_m(P)` and any matching `M` agreeing with `Mstar`
    on `V(Mstar)`:
    1. Every `v ∈ V(Mstar)` with `P.rank v (Mstar.partner v) ≤ m - 1` is `(m - 1)`-immune in `M`.
    2. Every `a ∈ V(Mstar)` participating in an `(m - 1)`-blocking pair `(a, b)` of `M` satisfies
       `P.rank a (Mstar.partner a) = m` (`a ∈ R_m(Mstar)`) and `P.rank a b = 1`.
    3. Hence each `a ∈ V(Mstar)` has at most one blocking suitor `b` (`top₁(a)`). -/
theorem rm_top1_unique {m : Nat} (P : PrefProfile (2 * m)) (Mstar M : Matching (2 * m))
    (hMstar_Hm : ∀ x : Fin (2 * m), Mstar.partner x ≠ x → P.rank x (Mstar.partner x) ≤ m)
    (hagree : ∀ x : Fin (2 * m), Mstar.partner x ≠ x → M.partner x = Mstar.partner x) :
    (∀ v y : Fin (2 * m), Mstar.partner v ≠ v → P.rank v (Mstar.partner v) ≤ m - 1 →
      ¬ isKBlockingPair P M (m - 1) v y) ∧
    (∀ a b : Fin (2 * m), Mstar.partner a ≠ a → isKBlockingPair P M (m - 1) a b →
      P.rank a (Mstar.partner a) = m ∧ P.rank a b = 1) ∧
    (∀ a b1 b2 : Fin (2 * m), Mstar.partner a ≠ a →
      isKBlockingPair P M (m - 1) a b1 → isKBlockingPair P M (m - 1) a b2 → b1 = b2) := by
  have himm : ∀ v y : Fin (2 * m), Mstar.partner v ≠ v → P.rank v (Mstar.partner v) ≤ m - 1 →
      ¬ isKBlockingPair P M (m - 1) v y := by
    intro v y hv hle ⟨hvy, _, h1, _⟩
    rw [hagree v hv] at h1
    have hpos := (P.valid.2.1 v y hvy.symm).1
    omega
  have hrm : ∀ a b : Fin (2 * m), Mstar.partner a ≠ a → isKBlockingPair P M (m - 1) a b →
      P.rank a (Mstar.partner a) = m ∧ P.rank a b = 1 := by
    intro a b ha ⟨hab, _, h1, _⟩
    rw [hagree a ha] at h1
    have hle := hMstar_Hm a ha
    have hpos := (P.valid.2.1 a b hab.symm).1
    exact ⟨by omega, by omega⟩
  refine ⟨himm, hrm, fun a b1 b2 ha hb1 hb2 => ?_⟩
  have hr1 := (hrm a b1 ha hb1).2
  have hr2 := (hrm a b2 ha hb2).2
  exact P.valid.2.2 a b1 b2 (hr1.trans hr2.symm)

private theorem sum_filter_le_of_swap6E {N : Nat} (p q : Fin N → Bool) (a b c d : Fin N)
    (hne_ab : a ≠ b) (_hne_ac : a ≠ c) (_hne_ad : a ≠ d)
    (_hne_bc : b ≠ c) (_hne_bd : b ≠ d) (_hne_cd : c ≠ d)
    (hp_a : p a = true) (hp_b : p b = true)
    (hq_a : q a = false) (hq_b : q b = false) (hq_c : q c = false) (hq_d : q d = false)
    (heq : ∀ x : Fin N, x ≠ a → x ≠ b → x ≠ c → x ≠ d → p x = q x) :
    ((List.finRange N).filter q).length + 2 ≤ ((List.finRange N).filter p).length := by
  let L := List.finRange N
  have hnd : L.Nodup := List.nodup_finRange N
  have hmem : ∀ x : Fin N, x ∈ L := List.mem_finRange
  let fp := L.filter p
  let fq := L.filter q
  have hfp_nd : fp.Nodup := hnd.filter _
  have hfq_nd : fq.Nodup := hnd.filter _
  have hsub : ∀ x ∈ a :: b :: fq, x ∈ fp := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact List.mem_filter.mpr ⟨hmem x, hp_a⟩
    · rcases List.mem_cons.mp hx1 with rfl | hx2
      · exact List.mem_filter.mpr ⟨hmem x, hp_b⟩
      · have hqx := (List.mem_filter.mp hx2).2
        have hxa : x ≠ a := fun h => by rw [h] at hqx; simp [hq_a] at hqx
        have hxb : x ≠ b := fun h => by rw [h] at hqx; simp [hq_b] at hqx
        have hxc : x ≠ c := fun h => by rw [h] at hqx; simp [hq_c] at hqx
        have hxd : x ≠ d := fun h => by rw [h] at hqx; simp [hq_d] at hqx
        exact List.mem_filter.mpr ⟨hmem x, (heq x hxa hxb hxc hxd).symm ▸ hqx⟩
  have ha_nfq : a ∉ fq := fun ha => by
    have := (List.mem_filter.mp ha).2; simp [hq_a] at this
  have hb_nfq : b ∉ fq := fun hb => by
    have := (List.mem_filter.mp hb).2; simp [hq_b] at this
  have hnd2 : (a :: b :: fq).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    exact ⟨fun h => by rcases List.mem_cons.mp h with hab | ha'; exact hne_ab hab; exact ha_nfq ha',
      hb_nfq, hfq_nd⟩
  have hle := list_nodup_length_le hnd2 hsub
  simp only [List.length_cons] at hle
  exact hle

/-- **Corollary 6C-1c (`t1_bp_classification`)**:
    Combining `hm_Ustar_bp_free` and `rm_top1_unique` (`2 ≤ m`), every `(m - 1)`-blocking pair
    `{a, b}` of `M` is either:
    1. A mutual `T₁` 2-cycle `a ↔ b` in `R_m(Mstar)` (and `{Mstar(a), Mstar(b)} ∉ H_m(P)`
       when `Mstar` maximizes `|Mstar ∩ H_{m-1}(P)|`), OR
    2. A `T₁`-arc `a → b ∈ Ustar` (with `a ∈ R_m(Mstar)`), OR its symmetric swap `b → a ∈ Ustar`. -/
theorem t1_bp_classification {m : Nat} (hm : 2 ≤ m) (P : PrefProfile (2 * m))
    (Mstar M : Matching (2 * m))
    (hMstar_Hm : ∀ x : Fin (2 * m), Mstar.partner x ≠ x →
      P.rank x (Mstar.partner x) ≤ m ∧ P.rank (Mstar.partner x) x ≤ m)
    (hagree : ∀ x : Fin (2 * m), Mstar.partner x ≠ x → M.partner x = Mstar.partner x)
    (hU_paired : ∀ u : Fin (2 * m), Mstar.partner u = u →
      M.partner u ≠ u ∧ Mstar.partner (M.partner u) = M.partner u)
    (hHm_U : ∀ u v : Fin (2 * m), u ≠ v → Mstar.partner u = u → Mstar.partner v = v →
      ¬ (P.rank u v ≤ m ∧ P.rank v u ≤ m))
    (hmax_Hm1 : ∀ M' : Matching (2 * m),
      (∀ x : Fin (2 * m), M'.partner x ≠ x → P.rank x (M'.partner x) ≤ m ∧ P.rank (M'.partner x) x ≤ m) →
      (∀ x : Fin (2 * m), Mstar.partner x ≠ x → M'.partner x ≠ x) →
      ((List.finRange (2 * m)).filter (fun x =>
        decide (M'.partner x ≠ x ∧ P.rank x (M'.partner x) ≤ m - 1 ∧ P.rank (M'.partner x) x ≤ m - 1))).length ≤
      ((List.finRange (2 * m)).filter (fun x =>
        decide (Mstar.partner x ≠ x ∧ P.rank x (Mstar.partner x) ≤ m - 1 ∧ P.rank (Mstar.partner x) x ≤ m - 1))).length)
    (a b : Fin (2 * m)) (hbp : isKBlockingPair P M (m - 1) a b) :
    (Mstar.partner a ≠ a ∧ Mstar.partner b ≠ b ∧
      P.rank a (Mstar.partner a) = m ∧ P.rank b (Mstar.partner b) = m ∧
      P.rank a b = 1 ∧ P.rank b a = 1 ∧
      ¬ (P.rank (Mstar.partner a) (Mstar.partner b) ≤ m ∧
         P.rank (Mstar.partner b) (Mstar.partner a) ≤ m)) ∨
    (Mstar.partner a ≠ a ∧ Mstar.partner b = b ∧
      P.rank a (Mstar.partner a) = m ∧ P.rank a b = 1) ∨
    (Mstar.partner b ≠ b ∧ Mstar.partner a = a ∧
      P.rank b (Mstar.partner b) = m ∧ P.rank b a = 1) := by
  have hrm := rm_top1_unique P Mstar M (fun x hx => (hMstar_Hm x hx).1) hagree
  have hbp_sym : isKBlockingPair P M (m - 1) b a := isKBlockingPair_symm P M (m - 1) hbp
  by_cases ha : Mstar.partner a = a
  · by_cases hb : Mstar.partner b = b
    · exfalso
      let hU_list := (List.finRange (2 * m)).filter (fun u => decide (Mstar.partner u = u))
      have hsub := hm_Ustar_bp_free P M hU_list
        (fun u hu v hv huv => by
          have hu' := decide_eq_true_eq.mp (List.mem_filter.mp hu).2
          have hv' := decide_eq_true_eq.mp (List.mem_filter.mp hv).2
          exact hHm_U u v huv hu' hv')
        (fun u hu => by
          have hu' := decide_eq_true_eq.mp (List.mem_filter.mp hu).2
          have hp := hU_paired u hu'
          exact ⟨List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true_eq.mpr hp.2⟩, hp.1⟩)
      exact hsub a (List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true_eq.mpr ha⟩)
        b (List.mem_filter.mpr ⟨List.mem_finRange b, decide_eq_true_eq.mpr hb⟩) hbp
    · have hrb := hrm.2.1 b a hb hbp_sym
      exact Or.inr (Or.inr ⟨hb, ha, hrb.1, hrb.2⟩)
  · by_cases hb : Mstar.partner b = b
    · have hra := hrm.2.1 a b ha hbp
      exact Or.inr (Or.inl ⟨ha, hb, hra.1, hra.2⟩)
    · have hra := hrm.2.1 a b ha hbp
      have hrb := hrm.2.1 b a hb hbp_sym
      refine Or.inl ⟨ha, hb, hra.1, hrb.1, hra.2, hrb.2, ?_⟩
      intro ⟨hcd1, hcd2⟩
      let c := Mstar.partner a
      let d := Mstar.partner b
      have hne_ab : a ≠ b := hbp.1
      have hne_ac : a ≠ c := Ne.symm ha
      have hne_bd : b ≠ d := Ne.symm hb
      have hne_ad : a ≠ d := by
        intro heq
        have : Mstar.partner a = b := by rw [heq]; exact Mstar.involution b
        have := hagree a ha
        exact hbp.2.1 (by rw [this]; assumption)
      have hne_bc : b ≠ c := by
        intro heq
        have : Mstar.partner a = b := heq.symm
        exact hbp.2.1 (by rw [hagree a ha]; exact this)
      have hne_cd : c ≠ d := fun heq => hne_ab (by
        have := congrArg Mstar.partner heq
        dsimp only [c, d] at this
        rwa [Mstar.involution a, Mstar.involution b] at this)
      let M'partner : Fin (2 * m) → Fin (2 * m) := fun x =>
        if x = a then b
        else if x = b then a
        else if x = c then d
        else if x = d then c
        else Mstar.partner x
      have hM'a : M'partner a = b := by simp [M'partner]
      have hM'b : M'partner b = a := by simp [M'partner, hne_ab.symm]
      have hM'c : M'partner c = d := by simp [M'partner, hne_ac.symm, hne_bc.symm]
      have hM'd : M'partner d = c := by simp [M'partner, hne_ad.symm, hne_bd.symm, hne_cd.symm]
      have hM'o : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → M'partner x = Mstar.partner x :=
        fun x hxa hxb hxc hxd => by simp [M'partner, hxa, hxb, hxc, hxd]
      let M' : Matching (2 * m) := {
        partner := M'partner
        involution := fun x => by
          by_cases hxa : x = a
          · rw [hxa, hM'a, hM'b]
          · by_cases hxb : x = b
            · rw [hxb, hM'b, hM'a]
            · by_cases hxc : x = c
              · rw [hxc, hM'c, hM'd]
              · by_cases hxd : x = d
                · rw [hxd, hM'd, hM'c]
                · have hMa : Mstar.partner x ≠ a := fun h => hxc (by
                    have := congrArg Mstar.partner h; rwa [Mstar.involution x] at this)
                  have hMb : Mstar.partner x ≠ b := fun h => hxd (by
                    have := congrArg Mstar.partner h; rwa [Mstar.involution x] at this)
                  have hMc : Mstar.partner x ≠ c := fun h => hxa (by
                    have := congrArg Mstar.partner h
                    dsimp only [c] at this
                    rwa [Mstar.involution x, Mstar.involution a] at this)
                  have hMd : Mstar.partner x ≠ d := fun h => hxb (by
                    have := congrArg Mstar.partner h
                    dsimp only [d] at this
                    rwa [Mstar.involution x, Mstar.involution b] at this)
                  rw [hM'o x hxa hxb hxc hxd, hM'o _ hMa hMb hMc hMd, Mstar.involution x]
      }
      have hM'_Hm : ∀ x : Fin (2 * m), M'.partner x ≠ x →
          P.rank x (M'.partner x) ≤ m ∧ P.rank (M'.partner x) x ≤ m := by
        intro x hx
        by_cases hxa : x = a
        · rw [hxa]; change P.rank a (M'partner a) ≤ m ∧ P.rank (M'partner a) a ≤ m; rw [hM'a]; exact ⟨by omega, by omega⟩
        · by_cases hxb : x = b
          · rw [hxb]; change P.rank b (M'partner b) ≤ m ∧ P.rank (M'partner b) b ≤ m; rw [hM'b]; exact ⟨by omega, by omega⟩
          · by_cases hxc : x = c
            · rw [hxc]; change P.rank c (M'partner c) ≤ m ∧ P.rank (M'partner c) c ≤ m; rw [hM'c]; exact ⟨hcd1, hcd2⟩
            · by_cases hxd : x = d
              · rw [hxd]; change P.rank d (M'partner d) ≤ m ∧ P.rank (M'partner d) d ≤ m; rw [hM'd]; exact ⟨hcd2, hcd1⟩
              · have hpx : M'.partner x = Mstar.partner x := hM'o x hxa hxb hxc hxd
                rw [hpx] at hx ⊢
                exact hMstar_Hm x hx
      have hM'_cov : ∀ x : Fin (2 * m), Mstar.partner x ≠ x → M'.partner x ≠ x := by
        intro x hx
        by_cases hxa : x = a
        · rw [hxa]; change M'partner a ≠ a; rw [hM'a]; exact hne_ab.symm
        · by_cases hxb : x = b
          · rw [hxb]; change M'partner b ≠ b; rw [hM'b]; exact hne_ab
          · by_cases hxc : x = c
            · rw [hxc]; change M'partner c ≠ c; rw [hM'c]; exact hne_cd.symm
            · by_cases hxd : x = d
              · rw [hxd]; change M'partner d ≠ d; rw [hM'd]; exact hne_cd
              · change M'partner x ≠ x
                rw [hM'o x hxa hxb hxc hxd]; exact hx
      have hmax := hmax_Hm1 M' hM'_Hm hM'_cov
      let p : Fin (2 * m) → Bool := fun x =>
        decide (M'.partner x ≠ x ∧ P.rank x (M'.partner x) ≤ m - 1 ∧ P.rank (M'.partner x) x ≤ m - 1)
      let q : Fin (2 * m) → Bool := fun x =>
        decide (Mstar.partner x ≠ x ∧ P.rank x (Mstar.partner x) ≤ m - 1 ∧ P.rank (Mstar.partner x) x ≤ m - 1)
      have hstrict : ((List.finRange (2 * m)).filter q).length + 2 ≤ ((List.finRange (2 * m)).filter p).length := by
        refine sum_filter_le_of_swap6E p q a b c d hne_ab hne_ac hne_ad hne_bc hne_bd hne_cd ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · change decide (M'partner a ≠ a ∧ P.rank a (M'partner a) ≤ m - 1 ∧ P.rank (M'partner a) a ≤ m - 1) = true
          rw [hM'a, decide_eq_true_eq]; exact ⟨hne_ab.symm, by omega, by omega⟩
        · change decide (M'partner b ≠ b ∧ P.rank b (M'partner b) ≤ m - 1 ∧ P.rank (M'partner b) b ≤ m - 1) = true
          rw [hM'b, decide_eq_true_eq]; exact ⟨hne_ab, by omega, by omega⟩
        · simp only [q, decide_eq_false_iff_not]; rintro ⟨_, h1, _⟩; omega
        · simp only [q, decide_eq_false_iff_not]; rintro ⟨_, h1, _⟩; omega
        · have hca : Mstar.partner c = a := Mstar.involution a
          simp only [q, hca, decide_eq_false_iff_not]; rintro ⟨_, _, h2⟩; dsimp only [c] at h2; omega
        · have hdb : Mstar.partner d = b := Mstar.involution b
          simp only [q, hdb, decide_eq_false_iff_not]; rintro ⟨_, _, h2⟩; dsimp only [d] at h2; omega
        · intro x hxa hxb hxc hxd
          have hpx : M'.partner x = Mstar.partner x := hM'o x hxa hxb hxc hxd
          simp [p, q, hpx]
      change ((List.finRange (2 * m)).filter p).length ≤ ((List.finRange (2 * m)).filter q).length at hmax
      omega

/-- **Lemma 6C-2a (`bipartite_gs_no_crossing_bp`)**:
    Under any bipartition `A, B` and any semiorder-consistent priority key
    (`P.rank x y + k ≤ P.rank x y' → key x y < key x y'`), any key-stable matching `M`
    without fixed points in `A ∪ B` produces **zero** `k`-blocking pairs crossing `A ↔ B`. -/
theorem bipartite_gs_no_crossing_bp {N : Nat} (P : PrefProfile N) (M : Matching N) (k : Nat)
    (A B : List (Fin N)) (key : Fin N → Fin N → Nat)
    (hM_A : ∀ a ∈ A, M.partner a ≠ a)
    (hM_B : ∀ b ∈ B, M.partner b ≠ b)
    (hsemi : ∀ x y y' : Fin N, y ≠ x → y' ≠ x → P.rank x y + k ≤ P.rank x y' → key x y < key x y')
    (hgs : ∀ a ∈ A, ∀ b ∈ B, M.partner a ≠ b →
      key a (M.partner a) < key a b ∨ key b (M.partner b) < key b a) :
    ∀ a ∈ A, ∀ b ∈ B, ¬ isKBlockingPair P M k a b := by
  intro a ha b hb ⟨hab, hMab, h1, h2⟩
  have hka := hsemi a b (M.partner a) hab.symm (hM_A a ha) h1
  have hkb := hsemi b a (M.partner b) hab (hM_B b hb) h2
  rcases hgs a ha b hb hMab with hga | hgb <;> omega

/-! ### 2. Breakthrough 6C-1d: `H_m(P')` Matching Unmatched Bound in Ultra-Rigid Case Ib -/

def iterF6E {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterF6E f n x)

private theorem iterF6E_add {α : Type} (f : α → α) :
    ∀ (a b : Nat) (x : α), iterF6E f (a + b) x = iterF6E f a (iterF6E f b x)
  | 0, _, _ => by simp [iterF6E]
  | a + 1, b, x => by
    rw [show (a + 1) + b = (a + b) + 1 by omega]
    simp only [iterF6E]
    rw [iterF6E_add f a b x]

private theorem iterF6E_mem_of_closed {α : Type} (f : α → α) (S : List α)
    (hclosed : ∀ y ∈ S, f y ∈ S) {x : α} (hx : x ∈ S) :
    ∀ n : Nat, iterF6E f n x ∈ S
  | 0 => hx
  | n + 1 => hclosed _ (iterF6E_mem_of_closed f S hclosed hx n)

private theorem iterF6E_inj_cancel {α : Type} (f : α → α) (S : List α)
    (hclosed : ∀ y ∈ S, f y ∈ S)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    ∀ n : Nat, iterF6E f n x = iterF6E f n y → x = y
  | 0, h => h
  | n + 1, h => by
    have hxn := iterF6E_mem_of_closed f S hclosed hx n
    have hyn := iterF6E_mem_of_closed f S hclosed hy n
    exact iterF6E_inj_cancel f S hclosed hinj hx hy n (hinj _ hxn _ hyn h)

private theorem exists_period_of_closed6E {α : Type} [DecidableEq α] (f : α → α) (S : List α)
    (hclosed : ∀ y ∈ S, f y ∈ S)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    {x : α} (hx : x ∈ S) :
    ∃ L : Nat, 1 ≤ L ∧ L ≤ S.length ∧ iterF6E f L x = x := by
  let orb := (List.range (S.length + 1)).map (fun j => iterF6E f j x)
  have hnot_nd : ¬ orb.Nodup := by
    intro hnd
    have hsub : ∀ y ∈ orb, y ∈ S := by
      intro y hy
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      exact iterF6E_mem_of_closed f S hclosed hx j
    have hle := list_nodup_length_le hnd hsub
    simp only [orb, List.length_map, List.length_range] at hle
    omega
  have hdup_nd : ∀ (l : List Nat) (g : Nat → α), l.Nodup →
      ¬ (l.map g).Nodup → ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ g i = g j := by
    intro l g hnd hnot
    induction l with
    | nil => exact absurd List.nodup_nil hnot
    | cons a as ih =>
      have hnd' := List.nodup_cons.mp hnd
      rw [List.map_cons, List.nodup_cons] at hnot
      by_cases hm : g a ∈ as.map g
      · obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
        have hab : a ≠ b := fun h => hnd'.1 (h ▸ hb)
        exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ hb, hab, hba.symm⟩
      · have hnot' : ¬ (as.map g).Nodup := fun hnd2 => hnot ⟨hm, hnd2⟩
        obtain ⟨i, hi, j, hj, hij, hge⟩ := ih hnd'.2 hnot'
        exact ⟨i, List.mem_cons_of_mem _ hi, j, List.mem_cons_of_mem _ hj, hij, hge⟩
  obtain ⟨i, hi, j, hj, hij, heq⟩ := hdup_nd (List.range (S.length + 1)) (fun j => iterF6E f j x)
    List.nodup_range hnot_nd
  rw [List.mem_range] at hi hj
  by_cases hlt : i < j
  · refine ⟨j - i, by omega, by omega, ?_⟩
    have hadd : iterF6E f i (iterF6E f (j - i) x) = iterF6E f i x := by
      rw [← iterF6E_add f i (j - i) x, show i + (j - i) = j by omega]
      exact heq.symm
    exact iterF6E_inj_cancel f S hclosed hinj (iterF6E_mem_of_closed f S hclosed hx (j - i)) hx i hadd
  · have hlt' : j < i := by omega
    refine ⟨i - j, by omega, by omega, ?_⟩
    have hadd : iterF6E f j (iterF6E f (i - j) x) = iterF6E f j x := by
      rw [← iterF6E_add f j (i - j) x, show j + (i - j) = i by omega]
      exact heq
    exact iterF6E_inj_cancel f S hclosed hinj (iterF6E_mem_of_closed f S hclosed hx (i - j)) hx j hadd

private theorem findMinPeriod_exists6E {α : Type} (f : α → α) (x : α)
    (bd : Nat) (hex : ∃ L : Nat, 1 ≤ L ∧ L ≤ bd ∧ iterF6E f L x = x) :
    ∃ L : Nat, 1 ≤ L ∧ L ≤ bd ∧ iterF6E f L x = x ∧
      ∀ L' : Nat, 1 ≤ L' → L' < L → iterF6E f L' x ≠ x := by
  induction bd with
  | zero =>
    obtain ⟨L, h1, h0, _⟩ := hex
    omega
  | succ bd' ih =>
    by_cases hex' : ∃ L : Nat, 1 ≤ L ∧ L ≤ bd' ∧ iterF6E f L x = x
    · obtain ⟨L, h1, hle, hL, hmin⟩ := ih hex'
      exact ⟨L, h1, by omega, hL, hmin⟩
    · obtain ⟨L, h1, hle, hL⟩ := hex
      have hLeq : L = bd' + 1 := by
        apply Classical.byContradiction
        intro hne
        exact hex' ⟨L, h1, by omega, hL⟩
      subst hLeq
      exact ⟨bd' + 1, h1, Nat.le_refl _, hL, fun L' h1' hlt' hL' => hex' ⟨L', h1', by omega, hL'⟩⟩

private theorem orbitCycle_exists6E {α : Type} [DecidableEq α] (f : α → α) (S : List α)
    (hclosed : ∀ y ∈ S, f y ∈ S)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    (hno1 : ∀ y ∈ S, f y ≠ y)
    (hno2 : ∀ y ∈ S, f (f y) ≠ y)
    {x : α} (hx : x ∈ S) :
    ∃ C : List α, IsFCycle f C ∧ C[0]? = some x ∧
      (∀ y ∈ C, y ∈ S) ∧ (∀ y ∈ C, f y ∈ C) ∧
      (∀ y ∈ S, y ∉ C → f y ∉ C) := by
  obtain ⟨L, hL1, hLbd, hLx, hLmin⟩ :=
    findMinPeriod_exists6E f x S.length (exists_period_of_closed6E f S hclosed hinj hx)
  have hL3 : 3 ≤ L := by
    by_cases h1 : L = 1
    · rw [h1] at hLx; exact absurd hLx (hno1 x hx)
    · by_cases h2 : L = 2
      · rw [h2] at hLx; exact absurd hLx (hno2 x hx)
      · omega
  let C : List α := (List.range L).map (fun j => iterF6E f j x)
  have hC_len : C.length = L := by simp [C]
  have hC_nd : C.Nodup := by
    apply nodup_map_inj_on _ List.nodup_range
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    by_cases hab : a = b
    · exact hab
    · by_cases hlt : a < b
      · exfalso
        have hadd : iterF6E f a (iterF6E f (b - a) x) = iterF6E f a x := by
          rw [← iterF6E_add f a (b - a) x, show a + (b - a) = b by omega]
          exact heq.symm
        have hper := iterF6E_inj_cancel f S hclosed hinj (iterF6E_mem_of_closed f S hclosed hx (b - a)) hx a hadd
        exact hLmin (b - a) (by omega) (by omega) hper
      · exfalso
        have hadd : iterF6E f b (iterF6E f (a - b) x) = iterF6E f b x := by
          rw [← iterF6E_add f b (a - b) x, show b + (a - b) = a by omega]
          exact heq
        have hper := iterF6E_inj_cancel f S hclosed hinj (iterF6E_mem_of_closed f S hclosed hx (a - b)) hx b hadd
        exact hLmin (a - b) (by omega) (by omega) hper
  have hC_step : ∀ (i : Nat) (hi : i < C.length),
      f (C[i]'hi) = C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
    intro i hi
    have hiL : i < L := by simpa [hC_len] using hi
    have hci : C[i]'hi = iterF6E f i x := by simp [C]
    rw [hci]
    by_cases hlast : i + 1 < L
    · have hmod : (i + 1) % C.length = i + 1 := by rw [hC_len]; exact Nat.mod_eq_of_lt hlast
      have hcnext : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = iterF6E f (i + 1) x := by
        simp only [C, hmod, List.getElem_map, List.getElem_range]
      rw [hcnext]
      rfl
    · have hi_eq : i + 1 = L := by omega
      have hmod : (i + 1) % C.length = 0 := by rw [hC_len, hi_eq, Nat.mod_self]
      have hc0 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = iterF6E f 0 x := by
        simp only [C, hmod, List.getElem_map, List.getElem_range]
      rw [hc0]
      change iterF6E f (i + 1) x = x
      rw [hi_eq, hLx]
  have hC_sub : ∀ y ∈ C, y ∈ S := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact iterF6E_mem_of_closed f S hclosed hx j
  have hC_closed : ∀ y ∈ C, f y ∈ C := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    rw [List.mem_range] at hj
    have hstep := hC_step j (by rw [hC_len]; exact hj)
    have hcj : C[j]'(by rw [hC_len]; exact hj) = iterF6E f j x := by simp [C]
    rw [hcj] at hstep
    rw [hstep]
    exact List.getElem_mem (Nat.mod_lt _ (by omega))
  have hC_out : ∀ y ∈ S, y ∉ C → f y ∉ C := by
    intro y hy hyn hfy
    obtain ⟨j, hj, hj_eq⟩ := List.mem_map.mp hfy
    rw [List.mem_range] at hj
    let prev := (j + L - 1) % L
    have hprev_lt : prev < L := Nat.mod_lt _ (by omega)
    have hprev_C : iterF6E f prev x ∈ C := List.mem_map.mpr ⟨prev, List.mem_range.mpr hprev_lt, rfl⟩
    have hprev_S : iterF6E f prev x ∈ S := hC_sub _ hprev_C
    have hfprev : f (iterF6E f prev x) = iterF6E f j x := by
      have hs := hC_step prev (by rw [hC_len]; exact hprev_lt)
      have hc1 : C[prev]'(by rw [hC_len]; exact hprev_lt) = iterF6E f prev x := by simp [C]
      have hmod : (prev + 1) % C.length = j := by
        rw [hC_len]; dsimp [prev]
        by_cases hj0 : j = 0
        · subst hj0
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
            show L - 1 + 1 = L by omega, Nat.mod_self]
        · rw [show j + L - 1 = (j - 1) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : j - 1 < L), show j - 1 + 1 = j by omega,
            Nat.mod_eq_of_lt hj]
      have hc2 : C[(prev + 1) % C.length]'(Nat.mod_lt _ (by omega)) = iterF6E f j x := by
        simp only [C, hmod, List.getElem_map, List.getElem_range]
      rw [hc1, hc2] at hs
      exact hs
    have hy_eq : y = iterF6E f prev x := hinj y hy _ hprev_S (hj_eq.symm.trans hfprev.symm)
    exact hyn (hy_eq ▸ hprev_C)
  refine ⟨C, ⟨hC_nd, by omega, hC_step⟩, ?_, hC_sub, hC_closed, hC_out⟩
  have h0 : 0 < C.length := by rw [hC_len]; omega
  simp [C, List.getElem?_eq_getElem h0, iterF6E]

private theorem cycleDecomp_aux6E {α : Type} [DecidableEq α] (f : α → α) :
    ∀ (bd : Nat) (S : List α), S.length ≤ bd → S.Nodup →
      (∀ y ∈ S, f y ∈ S) →
      (∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) →
      (∀ y ∈ S, f y ≠ y) →
      (∀ y ∈ S, f (f y) ≠ y) →
      ∃ Cs : List (List α),
        (∀ C ∈ Cs, IsFCycle f C) ∧
        (Cs.flatten.Nodup) ∧
        (∀ y : α, y ∈ Cs.flatten ↔ y ∈ S)
  | 0, [], _, _, _, _, _, _ => ⟨[], fun _ h => absurd h (by simp), List.nodup_nil, fun y => by simp⟩
  | 0, _ :: _, hbd, _, _, _, _, _ => by simp at hbd
  | bd + 1, [], _, _, _, _, _, _ => ⟨[], fun _ h => absurd h (by simp), List.nodup_nil, fun y => by simp⟩
  | bd + 1, x :: xs, hbd, hS_nd, hclosed, hinj, hno1, hno2 => by
    let S := x :: xs
    obtain ⟨C, hC_cyc, hC0, hC_sub, _, hC_out⟩ :=
      orbitCycle_exists6E f S hclosed hinj hno1 hno2 List.mem_cons_self
    let S' := S.filter (fun y => decide (y ∉ C))
    have hS'_nd : S'.Nodup := hS_nd.filter _
    have hS'_sub_er : ∀ y ∈ S', y ∈ S.erase x := by
      intro y hy
      have hy' := List.mem_filter.mp hy
      simp only [decide_eq_true_eq] at hy'
      have hxC : x ∈ C := by
        have hlen := hC_cyc.2.1
        cases C with
        | nil => simp at hlen
        | cons c0 cs =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hC0
          rw [hC0]; exact List.mem_cons_self
      exact (List.Nodup.mem_erase_iff hS_nd).mpr ⟨fun heq => hy'.2 (heq ▸ hxC), hy'.1⟩
    have hS'_len : S'.length ≤ bd := by
      have hle := list_nodup_length_le hS'_nd hS'_sub_er
      rw [List.length_erase_of_mem List.mem_cons_self] at hle
      simp only [List.length_cons] at hle hbd
      omega
    have hS'_closed : ∀ y ∈ S', f y ∈ S' := by
      intro y hy
      have hy' := List.mem_filter.mp hy
      simp only [decide_eq_true_eq] at hy'
      exact List.mem_filter.mpr ⟨hclosed y hy'.1, by simp [hC_out y hy'.1 hy'.2]⟩
    have hS'_inj : ∀ a ∈ S', ∀ b ∈ S', f a = f b → a = b :=
      fun a ha b hb => hinj a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
    have hS'_no1 : ∀ y ∈ S', f y ≠ y := fun y hy => hno1 y (List.mem_filter.mp hy).1
    have hS'_no2 : ∀ y ∈ S', f (f y) ≠ y := fun y hy => hno2 y (List.mem_filter.mp hy).1
    obtain ⟨Cs, hCs_cyc, hCs_nd, hCs_mem⟩ :=
      cycleDecomp_aux6E f bd S' hS'_len hS'_nd hS'_closed hS'_inj hS'_no1 hS'_no2
    refine ⟨C :: Cs, ?_, ?_, ?_⟩
    · intro D hD
      rcases List.mem_cons.mp hD with rfl | hD'
      · exact hC_cyc
      · exact hCs_cyc D hD'
    · rw [List.flatten_cons, List.nodup_append]
      refine ⟨hC_cyc.1, hCs_nd, fun a ha b hb heq => ?_⟩
      subst heq
      have hb' := (hCs_mem a).mp hb
      have hb_f := List.mem_filter.mp hb'
      simp only [decide_eq_true_eq] at hb_f
      exact hb_f.2 ha
    · intro y
      rw [List.flatten_cons, List.mem_append, hCs_mem]
      constructor
      · rintro (hyC | hyS')
        · exact hC_sub y hyC
        · exact (List.mem_filter.mp hyS').1
      · intro hyS
        by_cases hyC : y ∈ C
        · exact Or.inl hyC
        · exact Or.inr (List.mem_filter.mpr ⟨hyS, by simp [hyC]⟩)

def takeEvenPrefix6E {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | a :: b :: rest => a :: b :: takeEvenPrefix6E rest

private theorem takeEvenPrefix6E_even {α : Type} :
    ∀ (l : List α), (takeEvenPrefix6E l).length % 2 = 0
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by
    simp only [takeEvenPrefix6E, List.length_cons]
    have := takeEvenPrefix6E_even rest
    omega

private theorem takeEvenPrefix6E_sub {α : Type} :
    ∀ (l : List α) (x : α), x ∈ takeEvenPrefix6E l → x ∈ l
  | [], _, hx => by cases hx
  | [_], _, hx => by cases hx
  | a :: b :: rest, x, hx => by
    simp only [takeEvenPrefix6E, List.mem_cons] at hx ⊢
    rcases hx with rfl | rfl | hr
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (takeEvenPrefix6E_sub rest x hr))

private theorem takeEvenPrefix6E_nd {α : Type} :
    ∀ (l : List α), l.Nodup → (takeEvenPrefix6E l).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_nil
  | a :: b :: rest, hnd => by
    have h1 := List.nodup_cons.mp hnd
    have h2 := List.nodup_cons.mp h1.2
    simp only [takeEvenPrefix6E, List.nodup_cons]
    refine ⟨?_, ?_, takeEvenPrefix6E_nd rest h2.2⟩
    · intro h
      rcases List.mem_cons.mp h with rfl | hr
      · exact h1.1 List.mem_cons_self
      · exact h1.1 (List.mem_cons_of_mem _ (takeEvenPrefix6E_sub rest a hr))
    · intro hr
      exact h2.1 (takeEvenPrefix6E_sub rest b hr)

private theorem takeEvenPrefix6E_len {α : Type} :
    ∀ (l : List α),
      (takeEvenPrefix6E l).length + l.length % 2 = l.length
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [takeEvenPrefix6E, List.length_cons]
    have ih := takeEvenPrefix6E_len rest
    omega

def adjPairs6E {α : Type} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: adjPairs6E rest

private theorem pairsVerts_adjPairs6E {n : Nat} :
    ∀ l : List (Fin n), l.length % 2 = 0 → pairsVerts (adjPairs6E l) = l
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: rest, h => by
    have hrest : rest.length % 2 = 0 := by simp at h; omega
    simp [adjPairs6E, pairsVerts, pairsVerts_adjPairs6E rest hrest]

private theorem pairPartner_cons_mem6E {n : Nat} :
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
      have ih := pairPartner_cons_mem6E rest x hnd.2.2 hx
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

def matchingOfList6E {N : Nat} (l : List (Fin N)) (hnd : l.Nodup)
    (heven : l.length % 2 = 0) : Matching N where
  partner := pairPartner (adjPairs6E l)
  involution x := by
    have hpnd : (pairsVerts (adjPairs6E l)).Nodup := by
      rw [pairsVerts_adjPairs6E l heven]; exact hnd
    by_cases hx : x ∈ l
    · have hx' : x ∈ pairsVerts (adjPairs6E l) := by rw [pairsVerts_adjPairs6E l heven]; exact hx
      exact (pairPartner_cons_mem6E (adjPairs6E l) x hpnd hx').2.1
    · have hx' : x ∉ pairsVerts (adjPairs6E l) := by rw [pairsVerts_adjPairs6E l heven]; exact hx
      rw [pairPartner_not_mem (adjPairs6E l) x hx', pairPartner_not_mem (adjPairs6E l) x hx']

private theorem matchingOfList6E_spec {N : Nat} (l : List (Fin N)) (hnd : l.Nodup)
    (heven : l.length % 2 = 0) (x : Fin N) :
    (x ∈ l → (matchingOfList6E l hnd heven).partner x ∈ l ∧
      (matchingOfList6E l hnd heven).partner x ≠ x) ∧
    (x ∉ l → (matchingOfList6E l hnd heven).partner x = x) := by
  have hpnd : (pairsVerts (adjPairs6E l)).Nodup := by
    rw [pairsVerts_adjPairs6E l heven]; exact hnd
  constructor
  · intro hx
    have hx' : x ∈ pairsVerts (adjPairs6E l) := by rw [pairsVerts_adjPairs6E l heven]; exact hx
    have hspec := pairPartner_cons_mem6E (adjPairs6E l) x hpnd hx'
    have hmem : pairPartner (adjPairs6E l) x ∈ l := by
      have h1 := hspec.1
      rw [pairsVerts_adjPairs6E l heven] at h1
      exact h1
    exact ⟨hmem, hspec.2.2.1⟩
  · intro hx
    have hx' : x ∉ pairsVerts (adjPairs6E l) := by rw [pairsVerts_adjPairs6E l heven]; exact hx
    exact pairPartner_not_mem (adjPairs6E l) x hx'

private theorem takeEvenPrefix6E_adj_f {n : Nat} (f : Fin n → Fin n) :
    ∀ (l : List (Fin n)),
      (∀ (i : Nat) (hi : i + 1 < l.length), f (l[i]'(by omega)) = l[i + 1]'hi) →
      ∀ p ∈ adjPairs6E (takeEvenPrefix6E l), p.2 = f p.1
  | [], _, _, hp => by cases hp
  | [_], _, _, hp => by cases hp
  | a :: b :: rest, hstep, p, hp => by
    simp only [takeEvenPrefix6E, adjPairs6E, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact (hstep 0 (by simp)).symm
    · apply takeEvenPrefix6E_adj_f f rest (fun i hi => by
        have hs := hstep (i + 2) (by simp only [List.length_cons]; omega)
        simpa using hs) p hp'

private theorem nodup_flatten_takeEven_cycles6E {α : Type} :
    ∀ (Cs : List (List α)),
      Cs.flatten.Nodup →
      ((Cs.map takeEvenPrefix6E).flatten).Nodup ∧
      (∀ x, x ∈ (Cs.map takeEvenPrefix6E).flatten → x ∈ Cs.flatten)
  | [], _ => ⟨List.nodup_nil, fun _ h => by cases h⟩
  | C :: Cs, hnd => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    have ih := nodup_flatten_takeEven_cycles6E Cs hnd.2.1
    simp only [List.map_cons, List.flatten_cons, List.nodup_append, List.mem_append]
    refine ⟨⟨takeEvenPrefix6E_nd C hnd.1, ih.1, fun a ha b hb heq => ?_⟩, ?_⟩
    · exact hnd.2.2 a (takeEvenPrefix6E_sub C a ha) b (ih.2 b hb) heq
    · intro x hx
      rcases hx with h1 | h2
      · exact Or.inl (takeEvenPrefix6E_sub C x h1)
      · exact Or.inr (ih.2 x h2)

private theorem adjPairs6E_append {α : Type} :
    ∀ (l1 l2 : List α), l1.length % 2 = 0 → adjPairs6E (l1 ++ l2) = adjPairs6E l1 ++ adjPairs6E l2
  | [], _, _ => rfl
  | [_], _, hl => by simp at hl
  | a :: b :: rest, l2, hl => by
    have hrest : rest.length % 2 = 0 := by simp at hl ⊢; omega
    simp only [List.cons_append, adjPairs6E, adjPairs6E_append rest l2 hrest]

private theorem flatten_takeEven_even6E {α : Type} :
    ∀ (Cs : List (List α)), ((Cs.map takeEvenPrefix6E).flatten).length % 2 = 0
  | [] => rfl
  | C :: Cs => by
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    have h1 := takeEvenPrefix6E_even C
    have h2 := flatten_takeEven_even6E Cs
    omega

private theorem adjPairs6E_flatten_takeEven {n : Nat} (f : Fin n → Fin n) :
    ∀ (Cs : List (List (Fin n))),
      (∀ C ∈ Cs, IsFCycle f C) →
      ∀ p ∈ adjPairs6E ((Cs.map takeEvenPrefix6E).flatten), p.2 = f p.1
  | [], _, _, hp => by cases hp
  | C :: Cs, hCs, p, hp => by
    have hC := hCs C List.mem_cons_self
    have hCs' : ∀ D ∈ Cs, IsFCycle f D := fun D hD => hCs D (List.mem_cons_of_mem _ hD)
    simp only [List.map_cons, List.flatten_cons] at hp
    rw [adjPairs6E_append (takeEvenPrefix6E C) _ (takeEvenPrefix6E_even C), List.mem_append] at hp
    rcases hp with h1 | h2
    · refine takeEvenPrefix6E_adj_f f C (fun i hi => ?_) p h1
      have hs := hC.2.2 i (by omega)
      have hm : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hi
      have hc : C[(i + 1) % C.length]'(Nat.mod_lt _ (by have := hC.2.1; omega)) = C[i + 1]'hi := by congr 1
      rw [hc] at hs
      exact hs
    · exact adjPairs6E_flatten_takeEven f Cs hCs' p h2

private theorem nodup_length_sum_flatten6E {α : Type} :
    ∀ (Ls : List (List α)), Ls.flatten.length = (Ls.map List.length).sum
  | [] => rfl
  | l :: ls => by simp [List.flatten_cons, List.length_append, nodup_length_sum_flatten6E ls]

private theorem sum_map_add6E {α : Type} (L : List α) (f g : α → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_le_of_le6E {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have has := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem sum_map_const_mul6E {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem mem_pairsVerts6E {n : Nat} :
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
      · obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts6E rest x).mp h
        exact ⟨p, Or.inr hp, hpx⟩
    · rintro ⟨p, hp, hpx⟩
      rcases hp with rfl | hp
      · rcases hpx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((mem_pairsVerts6E rest x).mpr ⟨p, hp, hpx⟩))

private theorem nodup_length_eq_of_mem_iff6E {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length :=
  Nat.le_antisymm
    (list_nodup_length_le h₁ (fun x hx => (hiff x).mp hx))
    (list_nodup_length_le h₂ (fun x hx => (hiff x).mpr hx))

/-- **Theorem 6C-1d (`ur_ib_Ustar_bound`)**:
    In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    there exists a matching `Mhm : Matching (2 * m)` whose every matched edge lies in `H_m(P')`
    and whose unmatched vertex list `Ustar` satisfies:
    **`Ustar.length ≤ 1 + (2 * m - 2 * t - 1) / 3`** (hence `Ustar.length ≤ 2` when `t = m - 2`). -/
theorem ur_ib_Ustar_bound {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1) :
    ∃ Mhm : Matching (2 * m),
      (∀ x : Fin (2 * m), Mhm.partner x ≠ x →
        P'.rank x (Mhm.partner x) ≤ m ∧ P'.rank (Mhm.partner x) x ≤ m) ∧
      ((List.finRange (2 * m)).filter (fun x => decide (Mhm.partner x = x))).length ≤
        1 + (2 * m - 2 * t - 1) / 3 := by
  obtain ⟨f, hf_prop, hf_inj, _⟩ := caseIb_rank1_bijection5 hm ht P' hno hM1 hUH hpiv hCaseIb
  have ht1 : t ≤ m - 1 := by omega
  let u0List := uBaseList m t ht1
  have hu0_nd : u0List.Nodup := nodup_uBaseList m t ht1
  have hu0_len : u0List.length = 2 * m - 1 - 2 * t := uBaseList_length m t ht1
  have hclosed : ∀ y ∈ u0List, f y ∈ u0List := fun y hy => by
    have hy' := (mem_uBaseList m t ht1 y).mp hy
    have hfy := hf_prop y hy'.1 hy'.2
    exact (mem_uBaseList m t ht1 _).mpr ⟨hfy.1, hfy.2.1⟩
  have hinj : ∀ a ∈ u0List, ∀ b ∈ u0List, f a = f b → a = b := fun a ha b hb => by
    have ha' := (mem_uBaseList m t ht1 a).mp ha
    have hb' := (mem_uBaseList m t ht1 b).mp hb
    exact hf_inj a b ha'.1 ha'.2 hb'.1 hb'.2
  have hno1 : ∀ y ∈ u0List, f y ≠ y := fun y hy =>
    (hf_prop y ((mem_uBaseList m t ht1 y).mp hy).1 ((mem_uBaseList m t ht1 y).mp hy).2).2.2.1
  have hno2 : ∀ y ∈ u0List, f (f y) ≠ y := fun y hy =>
    (hf_prop y ((mem_uBaseList m t ht1 y).mp hy).1 ((mem_uBaseList m t ht1 y).mp hy).2).2.2.2.1
  obtain ⟨Cs, hCs, hflat_nd, hflat_mem⟩ :=
    cycleDecomp_aux6E f u0List.length u0List (Nat.le_refl _) hu0_nd hclosed hinj hno1 hno2
  let htV : 2 * t ≤ 2 * m := by omega
  let V1 := v1List5 t htV
  let Ucov := (Cs.map takeEvenPrefix6E).flatten
  have hUcov_nd_sub := nodup_flatten_takeEven_cycles6E Cs hflat_nd
  have hUcov_nd : Ucov.Nodup := hUcov_nd_sub.1
  have hUcov_even : Ucov.length % 2 = 0 := flatten_takeEven_even6E Cs
  have hUcov_ge : ∀ x ∈ Ucov, 2 * t ≤ x.val ∧ x.val < 2 * m - 1 := fun x hx => by
    have h1 := hUcov_nd_sub.2 x hx
    have h2 := (hflat_mem x).mp h1
    exact (mem_uBaseList m t ht1 x).mp h2
  let MU : Matching (2 * m) := matchingOfList6E Ucov hUcov_nd hUcov_even
  have hMU_ge : ∀ x : Fin (2 * m), 2 * t ≤ x.val → 2 * t ≤ (MU.partner x).val := by
    intro x hx
    by_cases hxU : x ∈ Ucov
    · exact (hUcov_ge _ ((matchingOfList6E_spec Ucov hUcov_nd hUcov_even x).1 hxU).1).1
    · rw [(matchingOfList6E_spec Ucov hUcov_nd hUcov_even x).2 hxU]; exact hx
  let Mhm : Matching (2 * m) := {
    partner := fun x => if x.val < 2 * t then m1Partner x else MU.partner x
    involution := fun x => by
      by_cases hx : x.val < 2 * t
      · have hm_lt := m1Partner_lt hx
        simp only [hx, hm_lt, ↓reduceIte, m1Partner_involution x]
      · have hnot : ¬ (MU.partner x).val < 2 * t := by
          have := hMU_ge x (by omega)
          omega
        simp only [hx, hnot, ↓reduceIte, MU.involution x]
  }
  have hm1_ne : ∀ x : Fin (2 * m), m1Partner x ≠ x := by
    intro x h
    have hv := congrArg Fin.val h
    by_cases he : x.val % 2 = 0 <;> simp [m1Partner, he] at hv <;> omega
  have hm1_ranks : ∀ x : Fin (2 * m), x.val < 2 * t →
      P'.rank x (m1Partner x) ≤ m - 1 ∧ P'.rank (m1Partner x) x ≤ m - 1 := by
    intro x hx
    let idx : Nat := x.val / 2
    have hidx : idx < t := by omega
    have hm1 := hM1 idx hidx
    by_cases hev : x.val % 2 = 0
    · have hxe : (⟨2 * idx, by omega⟩ : Fin (2 * m)) = x := Fin.ext (by simp [idx]; omega)
      have hme : (⟨2 * idx + 1, by omega⟩ : Fin (2 * m)) = m1Partner x :=
        Fin.ext (by simp [m1Partner, hev, idx]; omega)
      rwa [hxe, hme] at hm1
    · have hxe : (⟨2 * idx + 1, by omega⟩ : Fin (2 * m)) = x := Fin.ext (by simp [idx]; omega)
      have hme : (⟨2 * idx, by omega⟩ : Fin (2 * m)) = m1Partner x :=
        Fin.ext (by simp [m1Partner, hev, idx]; omega)
      rw [hxe, hme] at hm1
      exact ⟨hm1.2, hm1.1⟩
  refine ⟨Mhm, ?_, ?_⟩
  · intro x hx
    by_cases hxv : x.val < 2 * t
    · have hpx : Mhm.partner x = m1Partner x := by simp [Mhm, hxv]
      rw [hpx]
      have hr := hm1_ranks x hxv
      exact ⟨by omega, by omega⟩
    · have hpx : Mhm.partner x = MU.partner x := by simp [Mhm, hxv]
      rw [hpx]
      rw [hpx] at hx
      have hxU : x ∈ Ucov := by
        apply Classical.byContradiction
        intro hnot
        exact hx ((matchingOfList6E_spec Ucov hUcov_nd hUcov_even x).2 hnot)
      have hpnd : (pairsVerts (adjPairs6E Ucov)).Nodup := by
        rw [pairsVerts_adjPairs6E Ucov hUcov_even]; exact hUcov_nd
      have hx_pv : x ∈ pairsVerts (adjPairs6E Ucov) := by
        rw [pairsVerts_adjPairs6E Ucov hUcov_even]; exact hxU
      have hpair_mem := (pairPartner_cons_mem6E (adjPairs6E Ucov) x hpnd hx_pv).2.2.2
      change (x, MU.partner x) ∈ adjPairs6E Ucov ∨ (MU.partner x, x) ∈ adjPairs6E Ucov at hpair_mem
      rcases hpair_mem with hp1 | hp2
      · have hf_p := adjPairs6E_flatten_takeEven f Cs hCs (x, MU.partner x) hp1
        have hx_i := hUcov_ge x hxU
        have hfp := hf_prop x hx_i.1 hx_i.2
        dsimp only at hf_p
        have h1 : P'.rank x (f x) = m := hfp.2.2.2.2.1
        have h2 : P'.rank (f x) x = 1 := hfp.2.2.2.2.2.1
        rw [← hf_p] at h1 h2
        exact ⟨by omega, by omega⟩
      · have hf_p := adjPairs6E_flatten_takeEven f Cs hCs (MU.partner x, x) hp2
        have hm_U : MU.partner x ∈ Ucov :=
          ((matchingOfList6E_spec Ucov hUcov_nd hUcov_even x).1 hxU).1
        have hm_i := hUcov_ge (MU.partner x) hm_U
        have hfp := hf_prop (MU.partner x) hm_i.1 hm_i.2
        dsimp only at hf_p
        have h1 : P'.rank (f (MU.partner x)) (MU.partner x) = 1 := hfp.2.2.2.2.2.1
        have h2 : P'.rank (MU.partner x) (f (MU.partner x)) = m := hfp.2.2.2.2.1
        rw [← hf_p] at h1 h2
        exact ⟨by omega, by omega⟩
  · let Ustar := (List.finRange (2 * m)).filter (fun x => decide (Mhm.partner x = x))
    have hV1_nd : V1.Nodup := by
      dsimp only [V1, v1List5]
      apply nodup_map_inj_on _ (List.nodup_finRange (2 * t))
      intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
    have hV1_mem : ∀ x : Fin (2 * m), x ∈ V1 ↔ x.val < 2 * t := by
      intro x; dsimp only [V1, v1List5]; constructor
      · intro hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact i.isLt
      · intro hx; exact List.mem_map.mpr ⟨⟨x.val, hx⟩, List.mem_finRange _, Fin.ext rfl⟩
    have hV1_len : V1.length = 2 * t := by simp [V1, v1List5]
    have hUstar_nd : Ustar.Nodup := (List.nodup_finRange (2 * m)).filter _
    have hUstar_nV1 : ∀ x ∈ Ustar, x ∉ V1 := by
      intro x hx hxV
      have hxv := (hV1_mem x).mp hxV
      have hfx := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
      have hpx : Mhm.partner x = m1Partner x := by simp [Mhm, hxv]
      rw [hpx] at hfx
      exact hm1_ne x hfx
    have hUstar_nUcov : ∀ x ∈ Ustar, x ∉ Ucov := by
      intro x hx hxU
      have hxv : ¬ x.val < 2 * t := fun h => hUstar_nV1 x hx ((hV1_mem x).mpr h)
      have hfx := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
      have hpx : Mhm.partner x = MU.partner x := by simp [Mhm, hxv]
      rw [hpx] at hfx
      exact ((matchingOfList6E_spec Ucov hUcov_nd hUcov_even x).1 hxU).2 hfx
    have hV1_nUcov : ∀ x ∈ V1, ∀ y ∈ Ucov, x ≠ y := by
      intro x hx y hy heq
      subst heq
      have h1 := (hV1_mem x).mp hx
      have h2 := hUcov_ge x hy
      omega
    have hAll_nd : (V1 ++ Ucov ++ Ustar).Nodup := by
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hV1_nd, hUcov_nd, hV1_nUcov⟩, hUstar_nd, fun a ha b hb heq => ?_⟩
      subst heq
      rcases List.mem_append.mp ha with h1 | h2
      · exact hUstar_nV1 a hb h1
      · exact hUstar_nUcov a hb h2
    have hlen_le : V1.length + Ucov.length + Ustar.length ≤ 2 * m := by
      have hsub : ∀ x ∈ V1 ++ Ucov ++ Ustar, x ∈ List.finRange (2 * m) :=
        fun x _ => List.mem_finRange x
      have hle := list_nodup_length_le hAll_nd hsub
      simp only [List.length_append, List.length_finRange] at hle
      exact hle
    have hUcov_sum : Ucov.length + (Cs.map (fun C => C.length % 2)).sum =
        (Cs.map List.length).sum := by
      dsimp only [Ucov]
      rw [nodup_length_sum_flatten6E, List.map_map]
      have hmap : ((Cs.map (List.length ∘ takeEvenPrefix6E)).sum) +
          (Cs.map (fun C => C.length % 2)).sum =
          (Cs.map (fun C => (takeEvenPrefix6E C).length + C.length % 2)).sum := by
        rw [sum_map_add6E]
        rfl
      rw [hmap]
      congr 1
      apply List.map_congr_left
      intro C _
      exact takeEvenPrefix6E_len C
    have hCs_sum : (Cs.map List.length).sum = 2 * m - 2 * t - 1 := by
      rw [← nodup_length_sum_flatten6E Cs]
      have heq : Cs.flatten.length = u0List.length :=
        nodup_length_eq_of_mem_iff6E hflat_nd hu0_nd hflat_mem
      rw [heq, hu0_len]
      omega
    have hodd_3 : 3 * (Cs.map (fun C => C.length % 2)).sum ≤ (Cs.map List.length).sum := by
      rw [← sum_map_const_mul6E Cs 3 (fun C => C.length % 2)]
      apply sum_map_le_of_le6E Cs
      intro C hC
      have hC3 := (hCs C hC).2.1
      omega
    have hodd_div : (Cs.map (fun C => C.length % 2)).sum ≤ (2 * m - 2 * t - 1) / 3 := by
      have h1 : 3 * (Cs.map (fun C => C.length % 2)).sum ≤ 2 * m - 2 * t - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by rw [Nat.mul_comm]; exact h1)
    rw [hV1_len] at hlen_le
    change Ustar.length ≤ 1 + (2 * m - 2 * t - 1) / 3
    omega

/-! ### 3. Breakthrough 6B-1: `H_{m-1}[V₁]` Square-Closure (`even_H_square_forcing`) -/

private theorem m1Partner_ne_self6B {m : Nat} (x : Fin (2 * m)) : m1Partner x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  by_cases he : x.val % 2 = 0 <;> simp [m1Partner, he] at hv <;> omega

private theorem m1Partner_pair_ranks6B {m t : Nat} (ht : 2 * t ≤ 2 * m) (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    {a : Fin (2 * m)} (ha : a.val < 2 * t) :
    P'.rank a (m1Partner a) ≤ m - 1 ∧ P'.rank (m1Partner a) a ≤ m - 1 := by
  let idx : Nat := a.val / 2
  have hidx : idx < t := by omega
  have hm1 := hM1 idx hidx
  by_cases hev : a.val % 2 = 0
  · have hae : (⟨2 * idx, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by simp [idx]; omega)
    have hme : (⟨2 * idx + 1, by omega⟩ : Fin (2 * m)) = m1Partner a :=
      Fin.ext (by simp [m1Partner, hev, idx]; omega)
    rwa [hae, hme] at hm1
  · have hae : (⟨2 * idx + 1, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by simp [idx]; omega)
    have hme : (⟨2 * idx, by omega⟩ : Fin (2 * m)) = m1Partner a :=
      Fin.ext (by simp [m1Partner, hev, idx]; omega)
    rw [hae, hme] at hm1
    exact ⟨hm1.2, hm1.1⟩

private theorem exists_u0_rank_le_2m2_6B {m t : Nat} (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (a : Fin (2 * m)) (ha : a.val < 2 * t) :
    ∃ u0 : Fin (2 * m), 2 * t ≤ u0.val ∧ u0.val < 2 * m - 1 ∧ P'.rank a u0 ≤ 2 * m - 2 := by
  let u1 : Fin (2 * m) := ⟨2 * t, by omega⟩
  let u2 : Fin (2 * m) := ⟨2 * t + 1, by omega⟩
  have hu12 : u1 ≠ u2 := fun h => by have := congrArg Fin.val h; simp [u1, u2] at this
  have hbu1 : u1 ≠ a := fun h => by have := congrArg Fin.val h; simp [u1] at this; omega
  have hbu2 : u2 ≠ a := fun h => by have := congrArg Fin.val h; simp [u2] at this; omega
  by_cases h1 : P'.rank a u1 ≤ 2 * m - 2
  · exact ⟨u1, by simp [u1], by simp [u1]; omega, h1⟩
  · have hbd1 := (P'.valid.2.1 a u1 hbu1).2
    have hbd2 := (P'.valid.2.1 a u2 hbu2).2
    have heq1 : P'.rank a u1 = 2 * m - 1 := by omega
    have hne2 : P'.rank a u2 ≠ 2 * m - 1 := fun h => hu12 (P'.valid.2.2 a u1 u2 (heq1.trans h.symm))
    exact ⟨u2, by simp [u2], by simp [u2]; omega, by omega⟩

private theorem degH_ge2_of_edge6B {m t : Nat} (ht : t ≤ m - 2) (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    {y x : Fin (2 * m)} (hy : y.val < 2 * t) (hx : x.val < 2 * t)
    (hne1 : x ≠ y) (hne2 : x ≠ m1Partner y)
    (hxy : P'.rank y x ≤ m - 1 ∧ P'.rank x y ≤ m - 1) :
    2 ≤ ((v1List5 t (by omega : 2 * t ≤ 2 * m)).filter (fun z =>
      decide (z ≠ y ∧ P'.rank y z ≤ m - 1 ∧ P'.rank z y ≤ m - 1))).length := by
  let htV : 2 * t ≤ 2 * m := by omega
  let V1 := v1List5 t htV
  have hV1_nd : V1.Nodup := by
    dsimp only [V1, v1List5]
    apply nodup_map_inj_on _ (List.nodup_finRange (2 * t))
    intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
  have hV1_mem : ∀ w : Fin (2 * m), w ∈ V1 ↔ w.val < 2 * t := by
    intro w; dsimp only [V1, v1List5]; constructor
    · intro hw; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact i.isLt
    · intro hw; exact List.mem_map.mpr ⟨⟨w.val, hw⟩, List.mem_finRange _, Fin.ext rfl⟩
  let F := V1.filter (fun z => decide (z ≠ y ∧ P'.rank y z ≤ m - 1 ∧ P'.rank z y ≤ m - 1))
  have hm1_r := m1Partner_pair_ranks6B htV P' hM1 hy
  have hsub : ∀ w ∈ [m1Partner y, x], w ∈ F := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact List.mem_filter.mpr ⟨(hV1_mem _).mpr (m1Partner_lt hy),
        decide_eq_true_eq.mpr ⟨m1Partner_ne_self6B y, hm1_r.1, hm1_r.2⟩⟩
    · rw [List.mem_singleton.mp hw']
      exact List.mem_filter.mpr ⟨(hV1_mem _).mpr hx, decide_eq_true_eq.mpr ⟨hne1, hxy.1, hxy.2⟩⟩
  have hnd2 : ([m1Partner y, x] : List (Fin (2 * m))).Nodup := by
    simp [hne2.symm]
  have hle := list_nodup_length_le hnd2 hsub
  simp only [List.length_cons, List.length_nil] at hle
  exact hle

private theorem H_square_one_dir6B {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (x y : Fin (2 * m)) (hx : x.val < 2 * t) (hy : y.val < 2 * t)
    (hne1 : x ≠ y) (hne2 : y ≠ m1Partner x)
    (hxy : P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1) :
    P'.rank (m1Partner x) (m1Partner y) ≤ m - 1 := by
  let a := m1Partner x
  let b := m1Partner y
  have ha : a.val < 2 * t := m1Partner_lt hx
  have hb : b.val < 2 * t := m1Partner_lt hy
  have hax_ne : a ≠ x := m1Partner_ne_self6B x
  have hyb_ne : y ≠ b := (m1Partner_ne_self6B y).symm
  have hay_ne : a ≠ y := hne2.symm
  have hxb_ne : x ≠ b := fun h => hne2 (by
    have h1 := congrArg m1Partner h; dsimp only [b] at h1; rw [m1Partner_involution y] at h1; exact h1.symm)
  have hab_ne : a ≠ b := fun h => hne1 (by
    have h1 := congrArg m1Partner h; dsimp only [a, b] at h1
    rw [m1Partner_involution x, m1Partner_involution y] at h1; exact h1)
  have hxy_ne_b : x ≠ m1Partner y := hxb_ne
  obtain ⟨u0, hu0_1, hu0_2, ha_u0⟩ := exists_u0_rank_le_2m2_6B ht P' a ha
  obtain ⟨f, hf_prop, hf_inj, hf_surj⟩ :=
    caseIb_rank1_bijection5 hm ht P' hno hM1 hUH hpiv hCaseIb
  have hdeg_y : 2 ≤ ((v1List5 t (by omega : 2 * t ≤ 2 * m)).filter (fun z =>
      decide (z ≠ m1Partner b ∧ P'.rank (m1Partner b) z ≤ m - 1 ∧ P'.rank z (m1Partner b) ≤ m - 1))).length := by
    rw [m1Partner_involution y]
    exact degH_ge2_of_edge6B ht P' hM1 hy hx hne1 hxy_ne_b ⟨hxy.2, hxy.1⟩
  have hno_z := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb a ha
  have hblk : P'.rank a b + (m - 1) ≤ P'.rank a u0 ∧ P'.rank b a + (m - 1) ≤ P'.rank b ⟨2 * m - 1, by omega⟩ := by
    apply Classical.byContradiction
    intro hnot
    apply hno
    refine admitsKStable_of_zeroAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb f hf_prop hf_inj hf_surj
      u0 hu0_1 hu0_2 (a, x) [(y, b)]
      (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨ha, (m1Partner_involution x).symm⟩
        · rw [List.mem_singleton.mp hp']; exact ⟨hy, rfl⟩)
      (by
        simp only [pairsVerts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, not_false_eq_true, and_true, List.nodup_nil]
        exact ⟨⟨hax_ne, hay_ne, hab_ne⟩, ⟨hne1, hxb_ne⟩, hyb_ne⟩)
      (fun ab hab => by
        simp only [internalBridges, List.mem_singleton] at hab
        subst hab; exact hxy)
      ha_u0 ?_ ?_ hnot
    · rintro ⟨h1, h2⟩
      simp only [lastW] at h1 h2
      have hne_ua : a ≠ u0 := fun h => by rw [← h] at hu0_1; omega
      have hpos := (P'.valid.2.1 u0 a hne_ua).1
      have hne_bz : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ b := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hbz := (P'.valid.2.1 b ⟨2 * m - 1, by omega⟩ hne_bz).2
      have hbu_le : P'.rank b u0 ≤ m := by omega
      have hne_ub : b ≠ u0 := fun h => by rw [← h] at hu0_1; omega
      have hpos_ub := (P'.valid.2.1 u0 b hne_ub).1
      have hua_bd : P'.rank u0 a ≤ 2 * m - 2 := by
        have hne_az : a ≠ ⟨2 * m - 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        have hle := (P'.valid.2.1 u0 a hne_ua).2
        have hneq : P'.rank u0 a ≠ P'.rank u0 ⟨2 * m - 1, by omega⟩ := fun h =>
          hne_az (P'.valid.2.2 u0 a _ h)
        have hrz := hCaseIb u0 hu0_1 hu0_2
        omega
      have hub_le : P'.rank u0 b ≤ m - 1 := by omega
      have h6a := even_Hm_bridge_forcing_deg_ge2 hm ht P' hno hM1 hUH hpiv hCaseIb
        b u0 hb hu0_1 hu0_2 hdeg_y hub_le
      omega
    · rintro ⟨h1, _⟩
      dsimp only at h1
      omega
  dsimp only [a, b] at hblk ha_u0
  omega

/-- **Breakthrough 6B-1 (`even_H_square_forcing` — Square-Closure)**:
    In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    if `x, y ∈ V₁` (`x ≠ y`, `y ≠ m1Partner x`) form an `H_{m-1}`-edge, then
    `m1Partner x` and `m1Partner y` also form an `H_{m-1}`-edge. -/
theorem even_H_square_forcing {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (x y : Fin (2 * m)) (hx : x.val < 2 * t) (hy : y.val < 2 * t)
    (hne1 : x ≠ y) (hne2 : y ≠ m1Partner x)
    (hxy : P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1) :
    P'.rank (m1Partner x) (m1Partner y) ≤ m - 1 ∧
    P'.rank (m1Partner y) (m1Partner x) ≤ m - 1 := by
  have h1 := H_square_one_dir6B hm ht P' hno hM1 hUH hpiv hCaseIb x y hx hy hne1 hne2 hxy
  have hne2' : x ≠ m1Partner y := fun h => hne2 (by
    have h1 := congrArg m1Partner h; rw [m1Partner_involution y] at h1; exact h1.symm)
  have h2 := H_square_one_dir6B hm ht P' hno hM1 hUH hpiv hCaseIb y x hy hx hne1.symm hne2' ⟨hxy.2, hxy.1⟩
  exact ⟨h1, h2⟩

/-! ### 4. Breakthrough 6B-2: `H_{m-1}[V₁]` Component Decomposition & Reach Sum Bound -/

def adjH6B {m : Nat} (P' : PrefProfile (2 * m)) (x y : Fin (2 * m)) : Bool :=
  decide (P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1)

private theorem adjH6B_symm {m : Nat} (P' : PrefProfile (2 * m)) (x y : Fin (2 * m)) :
    adjH6B P' x y = adjH6B P' y x := by
  apply Bool.eq_iff_iff.mpr
  simp [adjH6B, and_comm]

def stepH6B {m : Nat} (P' : PrefProfile (2 * m)) (V1 cur : List (Fin (2 * m))) :
    List (Fin (2 * m)) :=
  V1.filter (fun y => cur.any (fun x => decide (x = y) || adjH6B P' x y))

def iterStepH6B {m : Nat} (P' : PrefProfile (2 * m)) (V1 : List (Fin (2 * m))) :
    Nat → List (Fin (2 * m)) → List (Fin (2 * m))
  | 0, cur => cur
  | k + 1, cur => iterStepH6B P' V1 k (stepH6B P' V1 cur)

private theorem stepH6B_nd {m : Nat} (P' : PrefProfile (2 * m)) {V1 : List (Fin (2 * m))}
    (hV1 : V1.Nodup) (cur : List (Fin (2 * m))) : (stepH6B P' V1 cur).Nodup :=
  hV1.filter _

private theorem stepH6B_sub_V1 {m : Nat} (P' : PrefProfile (2 * m)) (V1 cur : List (Fin (2 * m)))
    (y : Fin (2 * m)) (hy : y ∈ stepH6B P' V1 cur) : y ∈ V1 :=
  (List.mem_filter.mp hy).1

private theorem sub_stepH6B {m : Nat} (P' : PrefProfile (2 * m)) (V1 cur : List (Fin (2 * m)))
    (hsub : ∀ x ∈ cur, x ∈ V1) (x : Fin (2 * m)) (hx : x ∈ cur) :
    x ∈ stepH6B P' V1 cur := by
  apply List.mem_filter.mpr
  refine ⟨hsub x hx, List.any_eq_true.mpr ⟨x, hx, ?_⟩⟩
  simp

private theorem stepH6B_mono {m : Nat} (P' : PrefProfile (2 * m)) (V1 l1 l2 : List (Fin (2 * m)))
    (hsub : ∀ x ∈ l1, x ∈ l2) (y : Fin (2 * m)) (hy : y ∈ stepH6B P' V1 l1) :
    y ∈ stepH6B P' V1 l2 := by
  have hy' := List.mem_filter.mp hy
  obtain ⟨x, hx1, hrel⟩ := List.any_eq_true.mp hy'.2
  exact List.mem_filter.mpr ⟨hy'.1, List.any_eq_true.mpr ⟨x, hsub x hx1, hrel⟩⟩

private theorem iterStepH6B_sub_V1 {m : Nat} (P' : PrefProfile (2 * m)) (V1 : List (Fin (2 * m))) :
    ∀ k cur, (∀ x ∈ cur, x ∈ V1) → ∀ x ∈ iterStepH6B P' V1 k cur, x ∈ V1
  | 0, _, hc, _, hx => hc _ hx
  | k + 1, cur, _, x, hx =>
    iterStepH6B_sub_V1 P' V1 k (stepH6B P' V1 cur) (stepH6B_sub_V1 P' V1 cur) x hx

private theorem iterStepH6B_nd {m : Nat} (P' : PrefProfile (2 * m)) (V1 : List (Fin (2 * m)))
    (hV1 : V1.Nodup) : ∀ k cur, cur.Nodup → (iterStepH6B P' V1 k cur).Nodup
  | 0, _, hcur => hcur
  | k + 1, cur, _ => iterStepH6B_nd P' V1 hV1 k (stepH6B P' V1 cur) (stepH6B_nd P' hV1 cur)

private theorem iterStepH6B_sub_D {m : Nat} (P' : PrefProfile (2 * m)) (V1 D : List (Fin (2 * m)))
    (hD : ∀ x ∈ D, ∀ y ∈ V1, adjH6B P' x y = true → y ∈ D) :
    ∀ k cur, (∀ x ∈ cur, x ∈ D) → ∀ x ∈ iterStepH6B P' V1 k cur, x ∈ D
  | 0, _, hcur, _, hx => hcur _ hx
  | k + 1, cur, hcur, z, hz => by
    apply iterStepH6B_sub_D P' V1 D hD k (stepH6B P' V1 cur) _ z hz
    intro y hy
    have hy' := List.mem_filter.mp hy
    obtain ⟨x, hx, hrel⟩ := List.any_eq_true.mp hy'.2
    rcases Bool.or_eq_true _ _ |>.mp hrel with hxy | hadj
    · rw [← decide_eq_true_eq.mp hxy]; exact hcur x hx
    · exact hD x (hcur x hx) y hy'.1 hadj

private theorem iterStepH6B_mem_of_lt {m : Nat} (P' : PrefProfile (2 * m)) (V1 : List (Fin (2 * m))) :
    ∀ k cur, (∀ x ∈ cur, x ∈ V1) → ∀ x ∈ cur, x ∈ iterStepH6B P' V1 k cur
  | 0, _, _, _, hx => hx
  | k + 1, cur, hsub, x, hx =>
    iterStepH6B_mem_of_lt P' V1 k (stepH6B P' V1 cur) (stepH6B_sub_V1 P' V1 cur) x
      (sub_stepH6B P' V1 cur hsub x hx)

private theorem stepH6B_closed_of_len_eq {m : Nat} (P' : PrefProfile (2 * m)) (V1 cur : List (Fin (2 * m)))
    (_hV1 : V1.Nodup) (hcur_nd : cur.Nodup) (hsub : ∀ x ∈ cur, x ∈ V1)
    (hlen : (stepH6B P' V1 cur).length ≤ cur.length) :
    ∀ x ∈ cur, ∀ y ∈ V1, adjH6B P' x y = true → y ∈ cur := by
  intro x hx y hyV hadj
  have hy_step : y ∈ stepH6B P' V1 cur := by
    refine List.mem_filter.mpr ⟨hyV, List.any_eq_true.mpr ⟨x, hx, ?_⟩⟩
    simp [hadj]
  apply Classical.byContradiction
  intro hnot
  have hsub' : ∀ z ∈ y :: cur, z ∈ stepH6B P' V1 cur := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hy_step
    · exact sub_stepH6B P' V1 cur hsub z hz'
  have hnd' : (y :: cur).Nodup := List.nodup_cons.mpr ⟨hnot, hcur_nd⟩
  have hle := list_nodup_length_le hnd' hsub'
  simp only [List.length_cons] at hle
  omega

private theorem iterStepH6B_add {m : Nat} (P' : PrefProfile (2 * m)) (V1 : List (Fin (2 * m))) :
    ∀ a b cur, iterStepH6B P' V1 (a + b) cur = iterStepH6B P' V1 b (iterStepH6B P' V1 a cur)
  | 0, b, cur => by simp [iterStepH6B]
  | a + 1, b, cur => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [iterStepH6B]
    exact iterStepH6B_add P' V1 a b (stepH6B P' V1 cur)

private theorem iterStepH6B_closed_of_closed {m : Nat} (P' : PrefProfile (2 * m)) (V1 : List (Fin (2 * m)))
    (cur : List (Fin (2 * m))) (hsub : ∀ x ∈ cur, x ∈ V1)
    (hclosed : ∀ x ∈ cur, ∀ y ∈ V1, adjH6B P' x y = true → y ∈ cur) :
    ∀ k x, x ∈ iterStepH6B P' V1 k cur ↔ x ∈ cur := by
  intro k x
  constructor
  · exact iterStepH6B_sub_D P' V1 cur hclosed k cur (fun _ h => h) x
  · exact iterStepH6B_mem_of_lt P' V1 k cur hsub x

private theorem iterStepH6B_stabilizes {m : Nat} (P' : PrefProfile (2 * m)) (V1 : List (Fin (2 * m)))
    (hV1 : V1.Nodup) :
    ∀ bd cur, cur.Nodup → (∀ x ∈ cur, x ∈ V1) → V1.length ≤ bd + cur.length →
      ∀ x ∈ iterStepH6B P' V1 bd cur, ∀ y ∈ V1, adjH6B P' x y = true → y ∈ iterStepH6B P' V1 bd cur
  | 0, cur, hnd, hsub, hbd => by
    have hle : (stepH6B P' V1 cur).length ≤ cur.length := by
      have h1 := list_nodup_length_le (stepH6B_nd P' hV1 cur) (stepH6B_sub_V1 P' V1 cur)
      omega
    exact stepH6B_closed_of_len_eq P' V1 cur hV1 hnd hsub hle
  | bd + 1, cur, hnd, hsub, hbd => by
    by_cases hlen : (stepH6B P' V1 cur).length ≤ cur.length
    · have hclosed := stepH6B_closed_of_len_eq P' V1 cur hV1 hnd hsub hlen
      intro x hx y hyV hadj
      have hx' := (iterStepH6B_closed_of_closed P' V1 cur hsub hclosed (bd + 1) x).mp hx
      exact (iterStepH6B_closed_of_closed P' V1 cur hsub hclosed (bd + 1) y).mpr (hclosed x hx' y hyV hadj)
    · have hlt : cur.length + 1 ≤ (stepH6B P' V1 cur).length := by omega
      exact iterStepH6B_stabilizes P' V1 hV1 bd (stepH6B P' V1 cur)
        (stepH6B_nd P' hV1 cur) (stepH6B_sub_V1 P' V1 cur) (by omega)

def reachH6B {m : Nat} (P' : PrefProfile (2 * m)) (t : Nat) (htV : 2 * t ≤ 2 * m)
    (v : Fin (2 * m)) : List (Fin (2 * m)) :=
  iterStepH6B P' (v1List5 t htV) (2 * t) [v]

private theorem reachH6B_nd {m t : Nat} (P' : PrefProfile (2 * m)) (htV : 2 * t ≤ 2 * m)
    (v : Fin (2 * m)) : (reachH6B P' t htV v).Nodup := by
  dsimp only [reachH6B]
  have hV1_nd : (v1List5 t htV).Nodup := by
    dsimp only [v1List5]
    apply nodup_map_inj_on _ (List.nodup_finRange (2 * t))
    intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
  exact iterStepH6B_nd P' (v1List5 t htV) hV1_nd (2 * t) [v] (by simp)

private theorem reachH6B_sub_V1 {m t : Nat} (P' : PrefProfile (2 * m)) (htV : 2 * t ≤ 2 * m)
    {v : Fin (2 * m)} (hv : v ∈ v1List5 t htV) :
    ∀ x ∈ reachH6B P' t htV v, x ∈ v1List5 t htV := by
  dsimp only [reachH6B]
  exact iterStepH6B_sub_V1 P' (v1List5 t htV) (2 * t) [v] (fun x hx => by
    rw [List.mem_singleton.mp hx]; exact hv)

private theorem reachH6B_self {m t : Nat} (P' : PrefProfile (2 * m)) (htV : 2 * t ≤ 2 * m)
    {v : Fin (2 * m)} (hv : v ∈ v1List5 t htV) : v ∈ reachH6B P' t htV v := by
  dsimp only [reachH6B]
  exact iterStepH6B_mem_of_lt P' (v1List5 t htV) (2 * t) [v]
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hv) v List.mem_cons_self

private theorem reachH6B_closed {m t : Nat} (P' : PrefProfile (2 * m)) (htV : 2 * t ≤ 2 * m)
    {v : Fin (2 * m)} (hv : v ∈ v1List5 t htV) :
    ∀ x ∈ reachH6B P' t htV v, ∀ y ∈ v1List5 t htV,
      adjH6B P' x y = true → y ∈ reachH6B P' t htV v := by
  dsimp only [reachH6B]
  have hV1_nd : (v1List5 t htV).Nodup := by
    dsimp only [v1List5]
    apply nodup_map_inj_on _ (List.nodup_finRange (2 * t))
    intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
  have hlen : (v1List5 t htV).length ≤ 2 * t + ([v] : List (Fin (2 * m))).length := by
    simp [v1List5]
  exact iterStepH6B_stabilizes P' (v1List5 t htV) hV1_nd (2 * t) [v] (by simp)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hv) hlen

private theorem reachH6B_min {m t : Nat} (P' : PrefProfile (2 * m)) (htV : 2 * t ≤ 2 * m)
    {v : Fin (2 * m)} (D : List (Fin (2 * m))) (hvD : v ∈ D)
    (hD : ∀ x ∈ D, ∀ y ∈ v1List5 t htV, adjH6B P' x y = true → y ∈ D) :
    ∀ x ∈ reachH6B P' t htV v, x ∈ D := by
  dsimp only [reachH6B]
  exact iterStepH6B_sub_D P' (v1List5 t htV) D hD (2 * t) [v] (fun x hx => by
    rw [List.mem_singleton.mp hx]; exact hvD)

private theorem reachH6B_eq_of_mem {m t : Nat} (P' : PrefProfile (2 * m)) (htV : 2 * t ≤ 2 * m)
    {v w : Fin (2 * m)} (hv : v ∈ v1List5 t htV) (hw : w ∈ v1List5 t htV)
    (hwv : w ∈ reachH6B P' t htV v) :
    ∀ x, x ∈ reachH6B P' t htV w ↔ x ∈ reachH6B P' t htV v := by
  let D := (v1List5 t htV).filter (fun z => decide (v ∈ reachH6B P' t htV z))
  have hvD : v ∈ D := List.mem_filter.mpr ⟨hv, decide_eq_true_eq.mpr (reachH6B_self P' htV hv)⟩
  have hD_cl : ∀ x ∈ D, ∀ y ∈ v1List5 t htV, adjH6B P' x y = true → y ∈ D := by
    intro x hx y hy hadj
    have hx' := List.mem_filter.mp hx
    have hvx : v ∈ reachH6B P' t htV x := decide_eq_true_eq.mp hx'.2
    have hsub : ∀ z ∈ reachH6B P' t htV x, z ∈ reachH6B P' t htV y :=
      reachH6B_min P' htV (reachH6B P' t htV y)
        (reachH6B_closed P' htV hy y (reachH6B_self P' htV hy) x hx'.1 (by rw [adjH6B_symm]; exact hadj))
        (reachH6B_closed P' htV hy)
    exact List.mem_filter.mpr ⟨hy, decide_eq_true_eq.mpr (hsub v hvx)⟩
  have hvw : v ∈ reachH6B P' t htV w :=
    decide_eq_true_eq.mp (List.mem_filter.mp (reachH6B_min P' htV D hvD hD_cl w hwv)).2
  intro x
  exact ⟨reachH6B_min P' htV _ hwv (reachH6B_closed P' htV hv) x,
    reachH6B_min P' htV _ hvw (reachH6B_closed P' htV hw) x⟩

private theorem compDecompAux6B {m t : Nat} (P' : PrefProfile (2 * m)) (htV : 2 * t ≤ 2 * m) :
    ∀ (bd : Nat) (S : List (Fin (2 * m))),
      S.length ≤ bd → S.Nodup → (∀ x ∈ S, x ∈ v1List5 t htV) →
      (∀ x ∈ S, ∀ y ∈ v1List5 t htV, adjH6B P' x y = true → y ∈ S) →
      ∃ Cs : List (List (Fin (2 * m))),
        (∀ C ∈ Cs, C ≠ [] ∧ C.Nodup ∧ (∀ x ∈ C, x ∈ v1List5 t htV) ∧
          (∀ x ∈ C, ∀ y ∈ v1List5 t htV, adjH6B P' x y = true → y ∈ C) ∧
          (∃ v ∈ C, ∀ x, x ∈ C ↔ x ∈ reachH6B P' t htV v)) ∧
        Cs.flatten.Nodup ∧
        (∀ x, x ∈ Cs.flatten ↔ x ∈ S)
  | 0, [], _, _, _, _ => ⟨[], fun _ h => absurd h (by simp), List.nodup_nil, fun _ => by simp⟩
  | 0, _ :: _, hbd, _, _, _ => by simp at hbd
  | bd + 1, [], _, _, _, _ => ⟨[], fun _ h => absurd h (by simp), List.nodup_nil, fun _ => by simp⟩
  | bd + 1, v :: vs, hbd, hS_nd, hS_V1, hS_cl => by
    let S := v :: vs
    have hv_V1 : v ∈ v1List5 t htV := hS_V1 v List.mem_cons_self
    let C := reachH6B P' t htV v
    have hC_nd : C.Nodup := reachH6B_nd P' htV v
    have hC_V1 : ∀ x ∈ C, x ∈ v1List5 t htV := reachH6B_sub_V1 P' htV hv_V1
    have hC_cl : ∀ x ∈ C, ∀ y ∈ v1List5 t htV, adjH6B P' x y = true → y ∈ C :=
      reachH6B_closed P' htV hv_V1
    have hC_sub_S : ∀ x ∈ C, x ∈ S := reachH6B_min P' htV S List.mem_cons_self hS_cl
    have hvC : v ∈ C := reachH6B_self P' htV hv_V1
    let S' := S.filter (fun x => decide (x ∉ C))
    have hS'_nd : S'.Nodup := hS_nd.filter _
    have hS'_sub_er : ∀ x ∈ S', x ∈ S.erase v := fun x hx => by
      have hx' := List.mem_filter.mp hx
      exact (List.Nodup.mem_erase_iff hS_nd).mpr
        ⟨fun h => (decide_eq_true_eq.mp hx'.2) (h ▸ hvC), hx'.1⟩
    have hS'_len : S'.length ≤ bd := by
      have hle := list_nodup_length_le hS'_nd hS'_sub_er
      rw [List.length_erase_of_mem List.mem_cons_self] at hle
      simp only [List.length_cons] at hle hbd
      omega
    have hS'_V1 : ∀ x ∈ S', x ∈ v1List5 t htV := fun x hx => hS_V1 x (List.mem_filter.mp hx).1
    have hS'_cl : ∀ x ∈ S', ∀ y ∈ v1List5 t htV, adjH6B P' x y = true → y ∈ S' := by
      intro x hx y hy hadj
      have hx' := List.mem_filter.mp hx
      refine List.mem_filter.mpr ⟨hS_cl x hx'.1 y hy hadj, decide_eq_true_eq.mpr ?_⟩
      intro hyC
      have hxC : x ∈ C := by
        have hsub := (reachH6B_eq_of_mem P' htV hv_V1 hy hyC x).mp
        exact hsub (reachH6B_closed P' htV hy y (reachH6B_self P' htV hy) x (hS_V1 x hx'.1)
          (by rw [adjH6B_symm]; exact hadj))
      exact (decide_eq_true_eq.mp hx'.2) hxC
    obtain ⟨Cs, hCs, hflat_nd, hflat_mem⟩ :=
      compDecompAux6B P' htV bd S' hS'_len hS'_nd hS'_V1 hS'_cl
    refine ⟨C :: Cs, ?_, ?_, ?_⟩
    · intro D hD
      rcases List.mem_cons.mp hD with rfl | hD'
      · have hC_ne : C ≠ [] := fun h => by rw [h] at hvC; cases hvC
        exact ⟨hC_ne, hC_nd, hC_V1, hC_cl, ⟨v, hvC, fun _ => Iff.rfl⟩⟩
      · exact hCs D hD'
    · rw [List.flatten_cons, List.nodup_append]
      refine ⟨hC_nd, hflat_nd, fun a ha b hb heq => ?_⟩
      subst heq
      have hb' := List.mem_filter.mp ((hflat_mem a).mp hb)
      exact (decide_eq_true_eq.mp hb'.2) ha
    · intro x
      rw [List.flatten_cons, List.mem_append, hflat_mem]
      constructor
      · rintro (h1 | h2)
        · exact hC_sub_S x h1
        · exact (List.mem_filter.mp h2).1
      · intro hxS
        by_cases hxC : x ∈ C
        · exact Or.inl hxC
        · exact Or.inr (List.mem_filter.mpr ⟨hxS, decide_eq_true_eq.mpr hxC⟩)

/-- **Breakthrough 6B-2 (`even_comp_reach_sum_bound`)**:
    In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    there exists a partition `Cs` of `V₁` into `H_{m-1}[V₁]`-connected components such that:
    1. Every `C ∈ Cs` is nonempty (`2 ≤ C.length`), `Nodup`, `M₁`-closed, and `H`-closed,
    2. For every `C ∈ Cs` and every `v ∈ C`, `2 * d_N(v) + C.length ≤ 2 * m + 2`,
    3. **`∑_{C ∈ Cs} |C|² + 2 * (2 * m - 2 * t - 1) * (m - 2) ≤ 4 * t * (m + 1)`**. -/
theorem even_comp_reach_sum_bound {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1) :
    let htV : 2 * t ≤ 2 * m := by omega
    let V1 := v1List5 t htV
    let U0 := u0List5 (m := m) t
    let dN (v : Fin (2 * m)) := (U0.filter (fun u => decide (P'.rank u v ≤ m - 1))).length
    ∃ Cs : List (List (Fin (2 * m))),
      (∀ C ∈ Cs, 2 ≤ C.length ∧ C.Nodup ∧ (∀ x ∈ C, x ∈ V1) ∧
        (∀ x ∈ C, m1Partner x ∈ C) ∧
        (∀ x ∈ C, ∀ y ∈ V1, P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1 → y ∈ C) ∧
        (∀ v ∈ C, 2 * dN v + C.length ≤ 2 * m + 2)) ∧
      Cs.flatten.Nodup ∧
      (∀ x, x ∈ Cs.flatten ↔ x ∈ V1) ∧
      (Cs.map (fun C => C.length * C.length)).sum + 2 * (2 * m - 2 * t - 1) * (m - 2) ≤
        4 * t * (m + 1) := by
  intro htV V1 U0 dN
  have hV1_nd : V1.Nodup := by
    dsimp only [V1, v1List5]
    apply nodup_map_inj_on _ (List.nodup_finRange (2 * t))
    intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
  have hV1_mem : ∀ x : Fin (2 * m), x ∈ V1 ↔ x.val < 2 * t := by
    intro x; dsimp only [V1, v1List5]; constructor
    · intro hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact i.isLt
    · intro hx; exact List.mem_map.mpr ⟨⟨x.val, hx⟩, List.mem_finRange _, Fin.ext rfl⟩
  have hV1_len : V1.length = 2 * t := by simp [V1, v1List5]
  obtain ⟨Cs, hCs_raw, hflat_nd, hflat_mem⟩ :=
    compDecompAux6B P' htV V1.length V1 (Nat.le_refl _) hV1_nd
      (fun _ h => h) (fun _ _ y hy _ => hy)
  have hper_v : ∀ C ∈ Cs, ∀ v ∈ C, 2 * dN v + C.length ≤ 2 * m + 2 := by
    intro C hC v hv
    have hCi := hCs_raw C hC
    obtain ⟨v0, hv0C, hv0_eq⟩ := hCi.2.2.2.2
    have hv_lt := (hV1_mem v).mp (hCi.2.2.1 v hv)
    have hv0_lt := (hV1_mem v0).mp (hCi.2.2.1 v0 hv0C)
    by_cases hdN : 2 ≤ dN v
    · have hdN_eq : dN v = ((List.finRange (2 * m)).filter
          (fun u => decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u v ≤ m - 1))).length := by
        dsimp only [dN, U0, u0List5]
        apply nodup_length_eq_of_mem_iff6E (((List.nodup_finRange _).filter _).filter _) ((List.nodup_finRange _).filter _)
        intro u
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      have hdN_ge2_std : 2 ≤ ((List.finRange (2 * m)).filter
          (fun u => decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u v ≤ m - 1))).length := by
        rw [← hdN_eq]; exact hdN
      have hdN_le : dN v ≤ m + 1 := by
        have h1 : 1 ≤ ((List.finRange (2 * m)).filter
            (fun u => decide (2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ P'.rank u v ≤ m - 1))).length :=
          Nat.le_trans (by decide : 1 ≤ 2) hdN_ge2_std
        have hlen := even_dual_sided_rank_slot hm ht P' hno hM1 hUH hpiv hCaseIb v hv_lt h1
        dsimp only at hlen
        rw [← hdN_eq] at hlen
        omega
      have hadj_ranks : ∀ x y, adjH6B P' x y = true → P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1 :=
        fun x y hadj => decide_eq_true_eq.mp hadj
      letI := Classical.propDecidable
      let R := V1.filter (fun w => decide (∃ p0 ps, IsZeroAsymAltPath P' t v w p0 ps))
      have hR_nd : R.Nodup := hV1_nd.filter _
      have hR_reach : ∀ w ∈ R, ∃ p0 ps, IsZeroAsymAltPath P' t v w p0 ps := fun w hw =>
        decide_eq_true_eq.mp (List.mem_filter.mp hw).2
      have hR_bd := even_zeroAsym_reach_bound hm ht P' hno hM1 hUH hpiv hCaseIb v hv_lt hdN_ge2_std R hR_nd hR_reach
      rw [← hdN_eq] at hR_bd
      let Cv := V1.filter (fun x => decide (x ∈ R ∨ m1Partner x ∈ R))
      have hCv_nd : Cv.Nodup := hV1_nd.filter _
      have hmv_R : m1Partner v ∈ R := by
        refine List.mem_filter.mpr ⟨(hV1_mem _).mpr (m1Partner_lt hv_lt), decide_eq_true_eq.mpr ?_⟩
        refine ⟨(v, m1Partner v), [], rfl, by simp [lastW], ?_, ?_, fun _ h => by cases h⟩
        · intro p hp; rw [List.mem_singleton.mp hp]; exact ⟨hv_lt, rfl⟩
        · simp only [pairsVerts, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
            not_false_eq_true, List.nodup_nil, and_true]
          exact (m1Partner_ne_self6B v).symm
      have hv_Cv : v ∈ Cv := List.mem_filter.mpr ⟨(hV1_mem v).mpr hv_lt, decide_eq_true_eq.mpr (Or.inr hmv_R)⟩
      have hCv_cl : ∀ x ∈ Cv, ∀ y ∈ V1, adjH6B P' x y = true → y ∈ Cv := by
        intro x hx y hy hadj
        have hy_lt := (hV1_mem y).mp hy
        have hx_lt := (hV1_mem x).mp (List.mem_filter.mp hx).1
        have hxy_r := hadj_ranks x y hadj
        have hx_or := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
        refine List.mem_filter.mpr ⟨hy, decide_eq_true_eq.mpr ?_⟩
        rcases hx_or with hxR | hmxR
        · obtain ⟨p0, ps, hp⟩ := hR_reach x hxR
          by_cases hreach_y : (∃ p0' ps', IsZeroAsymAltPath P' t v y p0' ps') ∨
              (∃ p0' ps', IsZeroAsymAltPath P' t v (m1Partner y) p0' ps')
          · rcases hreach_y with h1 | h2
            · exact Or.inl (List.mem_filter.mpr ⟨hy, decide_eq_true_eq.mpr h1⟩)
            · exact Or.inr (List.mem_filter.mpr ⟨(hV1_mem _).mpr (m1Partner_lt hy_lt), decide_eq_true_eq.mpr h2⟩)
          · exfalso
            have hnot1 : ¬ ∃ p0' ps', IsZeroAsymAltPath P' t v y p0' ps' := fun h => hreach_y (Or.inl h)
            have hnot2 : ¬ ∃ p0' ps', IsZeroAsymAltPath P' t v (m1Partner y) p0' ps' := fun h => hreach_y (Or.inr h)
            have hcl := even_zeroAsym_reach_closed_H P' v x y hy_lt p0 ps hp hnot1 hnot2
            exact hcl hxy_r
        · by_cases hy_mx : y = m1Partner x
          · rw [hy_mx]; exact Or.inl hmxR
          · by_cases hy_x : y = x
            · rw [hy_x]; exact Or.inr hmxR
            · have hsq := even_H_square_forcing hm ht P' hno hM1 hUH hpiv hCaseIb
                x y hx_lt hy_lt (fun h => hy_x h.symm) hy_mx hxy_r
              obtain ⟨p0, ps, hp⟩ := hR_reach (m1Partner x) hmxR
              by_cases hreach_my : (∃ p0' ps', IsZeroAsymAltPath P' t v (m1Partner y) p0' ps') ∨
                  (∃ p0' ps', IsZeroAsymAltPath P' t v (m1Partner (m1Partner y)) p0' ps')
              · rcases hreach_my with h1 | h2
                · exact Or.inr (List.mem_filter.mpr ⟨(hV1_mem _).mpr (m1Partner_lt hy_lt), decide_eq_true_eq.mpr h1⟩)
                · rw [m1Partner_involution y] at h2
                  exact Or.inl (List.mem_filter.mpr ⟨hy, decide_eq_true_eq.mpr h2⟩)
              · exfalso
                have hnot1 : ¬ ∃ p0' ps', IsZeroAsymAltPath P' t v (m1Partner y) p0' ps' := fun h => hreach_my (Or.inl h)
                have hnot2 : ¬ ∃ p0' ps', IsZeroAsymAltPath P' t v (m1Partner (m1Partner y)) p0' ps' := fun h => hreach_my (Or.inr h)
                have hcl := even_zeroAsym_reach_closed_H P' v (m1Partner x) (m1Partner y)
                  (m1Partner_lt hy_lt) p0 ps hp hnot1 hnot2
                exact hcl hsq
      have hC_eq_v : ∀ x, x ∈ C ↔ x ∈ reachH6B P' t htV v := fun x =>
        (hv0_eq x).trans ((reachH6B_eq_of_mem P' htV ((hV1_mem v0).mpr hv0_lt) ((hV1_mem v).mpr hv_lt)
          ((hv0_eq v).mp hv)) x).symm
      have hC_sub_Cv : ∀ x ∈ C, x ∈ Cv := fun x hx =>
        reachH6B_min P' htV Cv hv_Cv hCv_cl x ((hC_eq_v x).mp hx)
      have hC_le_Cv : C.length ≤ Cv.length := list_nodup_length_le hCi.2.1 hC_sub_Cv
      have hCv_le_2R : Cv.length ≤ (R ++ R.map m1Partner).length := by
        apply list_nodup_length_le hCv_nd
        intro x hx
        rcases decide_eq_true_eq.mp (List.mem_filter.mp hx).2 with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨m1Partner x, h2, m1Partner_involution x⟩)
      have h2R_len : (R ++ R.map m1Partner).length = 2 * R.length := by
        simp only [List.length_append, List.length_map]
        exact (Nat.two_mul R.length).symm
      have hC_le_2R : C.length ≤ 2 * R.length :=
        h2R_len ▸ Nat.le_trans hC_le_Cv hCv_le_2R
      have h2R_bd : 2 * dN v + 2 * R.length ≤ 2 * m + 2 := by
        have h1 : 2 * R.length ≤ 2 * (m + 1 - dN v) := Nat.mul_le_mul_left 2 hR_bd
        have h2 : 2 * dN v + 2 * (m + 1 - dN v) = 2 * (dN v + (m + 1 - dN v)) := (Nat.mul_add 2 _ _).symm
        have h3 : dN v + (m + 1 - dN v) = m + 1 := Nat.add_sub_of_le hdN_le
        rw [h3] at h2
        exact Nat.le_trans (Nat.add_le_add_left h1 _) (by rw [h2]; exact Nat.le_refl _)
      exact Nat.le_trans (Nat.add_le_add_left hC_le_2R _) h2R_bd
    · have hC_le_V1 : C.length ≤ V1.length := list_nodup_length_le hCi.2.1 hCi.2.2.1
      rw [hV1_len] at hC_le_V1
      omega
  have hCs_spec : ∀ C ∈ Cs, 2 ≤ C.length ∧ C.Nodup ∧ (∀ x ∈ C, x ∈ V1) ∧
      (∀ x ∈ C, m1Partner x ∈ C) ∧
      (∀ x ∈ C, ∀ y ∈ V1, P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1 → y ∈ C) ∧
      (∀ v ∈ C, 2 * dN v + C.length ≤ 2 * m + 2) := by
    intro C hC
    have hCi := hCs_raw C hC
    have hm1_cl : ∀ x ∈ C, m1Partner x ∈ C := fun x hx => by
      have hx_lt := (hV1_mem x).mp (hCi.2.2.1 x hx)
      have hr := m1Partner_pair_ranks6B htV P' hM1 hx_lt
      exact hCi.2.2.2.1 x hx (m1Partner x) ((hV1_mem _).mpr (m1Partner_lt hx_lt))
        (by simp [adjH6B, hr])
    have h2 : 2 ≤ C.length := by
      cases hC_eq : C with
      | nil => exact absurd hC_eq hCi.1
      | cons a rest =>
        have haC : a ∈ C := by rw [hC_eq]; simp
        have hmaC : m1Partner a ∈ C := hm1_cl a haC
        have hne : m1Partner a ≠ a := m1Partner_ne_self6B a
        have hsub : ∀ z ∈ [a, m1Partner a], z ∈ C := fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact haC
          · rw [List.mem_singleton.mp hz']; exact hmaC
        have hle := list_nodup_length_le (by simp [hne.symm] : ([a, m1Partner a] : List (Fin (2 * m))).Nodup) hsub
        rw [hC_eq] at hle
        simpa using hle
    exact ⟨h2, hCi.2.1, hCi.2.2.1, hm1_cl, fun x hx y hy hxy =>
      hCi.2.2.2.1 x hx y hy (decide_eq_true_eq.mpr hxy), hper_v C hC⟩
  have hdN_sum : (V1.map dN).sum = (2 * m - 2 * t - 1) * (m - 2) := by
    obtain ⟨f, hf_prop, _, hf_surj⟩ :=
      caseIb_rank1_bijection5 hm ht P' hno hM1 hUH hpiv hCaseIb
    have hU0_nd : U0.Nodup := (List.nodup_finRange (2 * m)).filter _
    have hU0_mem : ∀ u : Fin (2 * m), u ∈ U0 ↔ 2 * t ≤ u.val ∧ u.val < 2 * m - 1 := fun u => by
      simp [U0, u0List5, List.mem_finRange]
    have hU0_len : U0.length = 2 * m - 2 * t - 1 := by
      have heq : U0.length = ((List.finRange (2 * m - 2 * t - 1)).map
          (fun i => (⟨2 * t + i.val, by omega⟩ : Fin (2 * m)))).length := by
        apply nodup_length_eq_of_mem_iff6E hU0_nd
        · apply nodup_map_inj_on _ (List.nodup_finRange _)
          intro a _ b _ hab
          have hval := congrArg Fin.val hab; simp at hval; exact Fin.ext (by omega)
        · intro x
          rw [hU0_mem, List.mem_map]
          constructor
          · intro ⟨h1, h2⟩; refine ⟨⟨x.val - 2 * t, by omega⟩, List.mem_finRange _, Fin.ext (by simp; omega)⟩
          · rintro ⟨i, _, rfl⟩; simp; omega
      simpa using heq
    have hsum_ind : ∀ {α : Type} (l : List α) (p : α → Bool),
        (l.map (fun x => if p x then 1 else 0)).sum = (l.filter p).length := by
      intro α l p; induction l with
      | nil => simp
      | cons a as ih =>
        by_cases hp : p a = true
        · simp [hp, ih]; omega
        · have hf : p a = false := by cases h : p a <;> simp_all
          simp [hf, ih]
    have hswap : (V1.map dN).sum =
        (U0.map (fun u => (V1.filter (fun x => decide (P'.rank u x ≤ m - 1))).length)).sum := by
      have hs : ∀ (L1 L2 : List (Fin (2 * m))) (p : Fin (2 * m) → Fin (2 * m) → Bool),
          (L1.map (fun a => (L2.filter (fun b => p a b)).length)).sum =
            (L2.map (fun b => (L1.filter (fun a => p a b)).length)).sum := by
        intro L1 L2 p
        induction L1 with
        | nil =>
          simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
          symm
          have h0 : ∀ l2 : List (Fin (2 * m)), (l2.map (fun _ => (0 : Nat))).sum = 0 := by
            intro l2; induction l2 with | nil => simp | cons _ _ ih => simp [ih]
          exact h0 L2
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          have hsp : (L2.map (fun b => (List.filter (fun x => p x b) (a :: as)).length)).sum =
              (L2.map (fun b => (if p a b then 1 else 0) + (as.filter (fun x => p x b)).length)).sum := by
            congr 1; apply List.map_congr_left; intro b _
            by_cases hp : p a b = true
            · simp [hp]; omega
            · have hf : p a b = false := by cases h : p a b <;> simp_all
              simp [hf]
          rw [hsp, sum_map_add6E, hsum_ind]
      exact hs V1 U0 (fun x u => decide (P'.rank u x ≤ m - 1))
    have hper_u : ∀ u ∈ U0, (V1.filter (fun x => decide (P'.rank u x ≤ m - 1))).length = m - 2 := by
      intro u hu
      have hu_i := (hU0_mem u).mp hu
      obtain ⟨u_pre, hup1, hup2, hup_f⟩ := hf_surj u hu_i.1 hu_i.2
      have hup_prop := hf_prop u_pre hup1 hup2
      rw [hup_f] at hup_prop
      let all := (List.finRange (2 * m)).filter (fun x => decide (x ≠ u ∧ P'.rank u x ≤ m - 1))
      have hall : all.length = m - 1 := by
        have hmap : (all.map (fun x => P'.rank u x)).Nodup := by
          apply nodup_map_inj_on _ ((List.nodup_finRange _).filter _)
          intro a _ b _ hab; exact P'.valid.2.2 u a b hab
        have hrange : (List.range' 1 (m - 1)).Nodup := List.nodup_range'
        have heq_r : all.length = (List.range' 1 (m - 1)).length := by
          rw [← List.length_map (f := fun x => P'.rank u x)]
          apply nodup_length_eq_of_mem_iff6E hmap hrange
          intro r
          rw [List.mem_map, List.mem_range']
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hx' := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
            have hpos := (P'.valid.2.1 u x hx'.1).1
            exact ⟨P'.rank u x - 1, by omega, by omega⟩
          · rintro ⟨i, hi, rfl⟩
            have hlt : 1 + i ≤ 2 * m - 1 := by omega
            -- Surjectivity of rank on 1..2m-1:
            have hex : ∃ x : Fin (2 * m), x ≠ u ∧ P'.rank u x = 1 + i := by
              let L := (List.finRange (2 * m)).filter (fun x => decide (x ≠ u))
              have hL_nd : L.Nodup := (List.nodup_finRange _).filter _
              have hL_len : L.length = 2 * m - 1 := by
                have he : (u :: L).length = (List.finRange (2 * m)).length := by
                  apply nodup_length_eq_of_mem_iff6E
                  · refine List.nodup_cons.mpr ⟨fun hm => ?_, hL_nd⟩
                    exact (decide_eq_true_eq.mp (List.mem_filter.mp hm).2) rfl
                  · exact List.nodup_finRange _
                  · intro x
                    simp only [List.mem_cons, L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
                    exact ⟨by rintro (rfl | hne); trivial; trivial,
                      fun _ => by by_cases hx : x = u; exact Or.inl hx; exact Or.inr hx⟩
                simp only [List.length_cons, List.length_finRange] at he; omega
              have hL_map_nd : (L.map (fun x => P'.rank u x)).Nodup := by
                apply nodup_map_inj_on _ hL_nd
                intro a _ b _ hab; exact P'.valid.2.2 u a b hab
              have hL_sub : ∀ rk ∈ L.map (fun x => P'.rank u x), rk ∈ List.range' 1 (2 * m - 1) := by
                intro rk hrk
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hrk
                have hne := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
                have hbd := P'.valid.2.1 u x hne
                exact List.mem_range'.mpr ⟨P'.rank u x - 1, by omega, by omega⟩
              have heq_all : ∀ rk ∈ List.range' 1 (2 * m - 1), rk ∈ L.map (fun x => P'.rank u x) := by
                intro rk hrk
                apply Classical.byContradiction
                intro hnot
                have hsub' : ∀ rk' ∈ rk :: L.map (fun x => P'.rank u x), rk' ∈ List.range' 1 (2 * m - 1) := by
                  intro rk' hrk'
                  rcases List.mem_cons.mp hrk' with rfl | hrk''
                  · exact hrk
                  · exact hL_sub rk' hrk''
                have hle := list_nodup_length_le (List.nodup_cons.mpr ⟨hnot, hL_map_nd⟩) hsub'
                simp only [List.length_cons, List.length_map, List.length_range', hL_len] at hle
                omega
              obtain ⟨x, hxL, hrx⟩ := List.mem_map.mp (heq_all (1 + i)
                (List.mem_range'.mpr ⟨i, by omega, by omega⟩))
              exact ⟨x, decide_eq_true_eq.mp (List.mem_filter.mp hxL).2, hrx⟩
            obtain ⟨x, hne, hrx⟩ := hex
            exact ⟨x, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true_eq.mpr ⟨hne, by omega⟩⟩, by omega⟩
        simpa using heq_r
      let Av1 := V1.filter (fun x => decide (P'.rank u x ≤ m - 1))
      have heq : all.length = (u_pre :: Av1).length := by
        apply nodup_length_eq_of_mem_iff6E ((List.nodup_finRange _).filter _)
        · refine List.nodup_cons.mpr ⟨fun hm => ?_, hV1_nd.filter _⟩
          have hm' := (hV1_mem u_pre).mp (List.mem_filter.mp hm).1
          omega
        · intro x
          rw [List.mem_cons]
          simp only [Av1, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          constructor
          · rintro ⟨hx_ne, hx_rk⟩
            by_cases hx_lt : x.val < 2 * t
            · exact Or.inr ⟨(hV1_mem x).mpr hx_lt, hx_rk⟩
            · by_cases hxz : x.val = 2 * m - 1
              · exfalso
                have hxe : x = ⟨2 * m - 1, by omega⟩ := Fin.ext hxz
                rw [hxe, hCaseIb u hu_i.1 hu_i.2] at hx_rk
                omega
              · left
                apply Classical.byContradiction
                intro hne
                have hge := hup_prop.2.2.2.2.2.2 x (by omega) (by omega) hne hx_ne
                omega
          · rintro (rfl | ⟨hx_v1, hx_rk⟩)
            · exact ⟨hup_prop.2.2.1.symm, by rw [hup_prop.2.2.2.2.2.1]; omega⟩
            · have hx_lt := (hV1_mem x).mp hx_v1
              exact ⟨fun h => by subst h; omega, hx_rk⟩
      rw [List.length_cons] at heq
      change all.length = Av1.length + 1 at heq
      rw [hall] at heq
      change Av1.length = m - 2
      omega
    have hsum_u : (U0.map (fun u => (V1.filter (fun x => decide (P'.rank u x ≤ m - 1))).length)).sum =
        (U0.map (fun _ => m - 2)).sum := by
      congr 1; exact List.map_congr_left hper_u
    have hconst : ∀ (l : List (Fin (2 * m))) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
      intro l c; induction l with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hswap, hsum_u, hconst, hU0_len]
  have hsum_Cs : (Cs.map (fun C => C.length * C.length)).sum +
      2 * (Cs.map (fun C => (C.map dN).sum)).sum ≤
      (Cs.map (fun C => C.length * (2 * m + 2))).sum := by
    have hle_each : ∀ C ∈ Cs, C.length * C.length + 2 * (C.map dN).sum ≤ C.length * (2 * m + 2) := by
      intro C hC
      have h1 : (C.map (fun v => 2 * dN v + C.length)).sum ≤ (C.map (fun _ => 2 * m + 2)).sum :=
        sum_map_le_of_le6E C _ _ (fun v hv => hper_v C hC v hv)
      have hconst : ∀ (l : List (Fin (2 * m))) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
        intro l c; induction l with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have h2m : (C.map (fun v => 2 * dN v)).sum = 2 * (C.map dN).sum :=
        sum_map_const_mul6E C 2 dN
      rw [sum_map_add6E, h2m, hconst, hconst] at h1
      omega
    rw [← sum_map_const_mul6E Cs 2 (fun C => (C.map dN).sum), ← sum_map_add6E]
    exact sum_map_le_of_le6E Cs _ _ hle_each
  have hflat_dN : (Cs.map (fun C => (C.map dN).sum)).sum = (V1.map dN).sum := by
    have hsum_fl : ∀ (Ls : List (List (Fin (2 * m)))),
        (Ls.map (fun C => (C.map dN).sum)).sum = (Ls.flatten.map dN).sum := by
      intro Ls; induction Ls with
      | nil => simp
      | cons l ls ih => simp [List.flatten_cons, List.map_append, List.sum_append, ih]
    rw [hsum_fl Cs]
    -- Cs.flatten and V1 are both Nodup with same elements!
    have heq_perm : ∀ (l1 l2 : List (Fin (2 * m))), l1.Nodup → l2.Nodup →
        (∀ x, x ∈ l1 ↔ x ∈ l2) → (l1.map dN).sum = (l2.map dN).sum := by
      intro l1 l2 h1 h2 hiff
      induction l1 generalizing l2 with
      | nil =>
        have hl2 : l2 = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by
          simpa using (hiff x).mpr hx)
        subst hl2; simp
      | cons a as ih =>
        have hnd := List.nodup_cons.mp h1
        have ha2 : a ∈ l2 := (hiff a).mp List.mem_cons_self
        have h_er : (l2.erase a).Nodup := h2.erase a
        have hiff' : ∀ x, x ∈ as ↔ x ∈ l2.erase a := fun x => by
          rw [List.Nodup.mem_erase_iff h2]
          constructor
          · intro hx
            exact ⟨fun heq => hnd.1 (heq ▸ hx), (hiff x).mp (List.mem_cons_of_mem _ hx)⟩
          · rintro ⟨hne, hx2⟩
            rcases List.mem_cons.mp ((hiff x).mpr hx2) with rfl | hx'
            · exact absurd rfl hne
            · exact hx'
        have ih' := ih (l2.erase a) hnd.2 h_er hiff'
        have hsum_er : dN a + ((l2.erase a).map dN).sum = (l2.map dN).sum := by
          clear h1 hiff hiff' ih ih'
          induction l2 with
          | nil => simp at ha2
          | cons y ys ihy =>
            by_cases hya : y = a
            · subst hya; simp [List.erase_cons_head]
            · have ha' : a ∈ ys := (List.mem_cons.mp ha2).resolve_left (fun h => hya h.symm)
              have h_er' : (y :: ys).erase a = y :: ys.erase a := by
                rw [List.erase_cons]; simp [beq_eq_false_iff_ne.mpr hya]
              rw [h_er']
              simp only [List.map_cons, List.sum_cons]
              have h_ys := ihy h2.of_cons ha' (h2.of_cons.erase a)
              rw [Nat.add_left_comm, h_ys]
        simp only [List.map_cons, List.sum_cons, ih', hsum_er]
    exact heq_perm Cs.flatten V1 hflat_nd hV1_nd hflat_mem
  have hflat_len : (Cs.map (fun C => C.length * (2 * m + 2))).sum = 4 * t * (m + 1) := by
    have hmul_sum : ∀ Ls : List (List (Fin (2 * m))),
        (Ls.map (fun C => C.length * (2 * m + 2))).sum = (Ls.map List.length).sum * (2 * m + 2) := by
      intro Ls
      induction Ls with
      | nil => simp
      | cons c cs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]
    have h1 := hmul_sum Cs
    have hcs_len : (Cs.map List.length).sum = 2 * t := by
      rw [← nodup_length_sum_flatten6E Cs]
      have heq := nodup_length_eq_of_mem_iff6E hflat_nd hV1_nd hflat_mem
      rw [heq, hV1_len]
    rw [h1, hcs_len]
    have h2 : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [h2, Nat.mul_left_comm (2 * t) 2 (m + 1), ← Nat.mul_assoc 2 (2 * t) (m + 1), ← Nat.mul_assoc 2 2 t]
  rw [hflat_dN, hdN_sum, hflat_len] at hsum_Cs
  rw [← Nat.mul_assoc 2 (2 * m - 2 * t - 1) (m - 2)] at hsum_Cs
  exact ⟨Cs, hCs_spec, hflat_nd, hflat_mem, hsum_Cs⟩

/-! ### 5. Breakthrough 6B-3: Cross-Component `1-Asym` In-Degree Bound & Double-Counting -/

private theorem sum_filter_swap6E {α β : Type} (L1 : List α) (L2 : List β) (p : α → β → Bool) :
    (L1.map (fun a => (L2.filter (fun b => p a b)).length)).sum =
      (L2.map (fun b => (L1.filter (fun a => p a b)).length)).sum := by
  have hsum_ind : ∀ {γ : Type} (l : List γ) (q : γ → Bool),
      (l.map (fun x => if q x then 1 else 0)).sum = (l.filter q).length := by
    intro γ l q; induction l with
    | nil => simp
    | cons a as ih =>
      by_cases hq : q a = true
      · simp [hq, ih]; omega
      · have hf : q a = false := by cases h : q a <;> simp_all
        simp [hf, ih]
  induction L1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
    symm
    have h0 : ∀ l2 : List β, (l2.map (fun _ => (0 : Nat))).sum = 0 := by
      intro l2; induction l2 with | nil => simp | cons _ _ ih => simp [ih]
    exact h0 L2
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hsp : (L2.map (fun b => (List.filter (fun x => p x b) (a :: as)).length)).sum =
        (L2.map (fun b => (if p a b then 1 else 0) + (as.filter (fun x => p x b)).length)).sum := by
      congr 1; apply List.map_congr_left; intro b _
      by_cases hp : p a b = true
      · simp [hp]; omega
      · have hf : p a b = false := by cases h : p a b <;> simp_all
        simp [hf]
    rw [hsp, sum_map_add6E, hsum_ind]

private theorem list_argmax_rank6E {m : Nat} (P' : PrefProfile (2 * m)) (x : Fin (2 * m)) :
    ∀ L : List (Fin (2 * m)), L ≠ [] → ∃ y ∈ L, ∀ z ∈ L, P'.rank x z ≤ P'.rank x y
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, fun z hz => by rw [List.mem_singleton.mp hz]; exact Nat.le_refl _⟩
  | a :: b :: rest, _ => by
    obtain ⟨y, hy, hmax⟩ := list_argmax_rank6E P' x (b :: rest) (by simp)
    by_cases hle : P'.rank x a ≤ P'.rank x y
    · refine ⟨y, List.mem_cons_of_mem _ hy, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hle
      · exact hmax z hz'
    · refine ⟨a, List.mem_cons_self, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Nat.le_refl _
      · exact Nat.le_trans (hmax z hz') (by omega)

private theorem rank_interval_length_le6E {m : Nat} (P' : PrefProfile (2 * m)) (x : Fin (2 * m))
    (L : List (Fin (2 * m))) (hnd : L.Nodup) (_hx_nmem : x ∉ L) (lo hi : Nat)
    (hbd : ∀ y ∈ L, lo ≤ P'.rank x y ∧ P'.rank x y ≤ hi) :
    L.length ≤ hi + 1 - lo := by
  by_cases hle : lo ≤ hi
  · have hlen_map : (L.map (fun y => P'.rank x y)).length = L.length := List.length_map _
    have hnd_map : (L.map (fun y => P'.rank x y)).Nodup := by
      apply nodup_map_inj_on _ hnd
      intro a _ b _ hab; exact P'.valid.2.2 x a b hab
    have hsub : ∀ r ∈ L.map (fun y => P'.rank x y), r ∈ List.range' lo (hi + 1 - lo) := by
      intro r hr
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
      have hy_bd := hbd y hy
      exact List.mem_range'.mpr ⟨P'.rank x y - lo, by omega, by omega⟩
    have hle_len := list_nodup_length_le hnd_map hsub
    rw [List.length_map, List.length_range'] at hle_len
    exact hle_len
  · cases hL : L with
    | nil => simp
    | cons a _ =>
      have ha_bd := hbd a (by rw [hL]; exact List.mem_cons_self)
      exfalso; omega

private theorem add_m_not_le_2m2_6E {m r : Nat} (hm : 3 ≤ m) (hr : r ≤ 2 * m - 2) :
    ¬ (m + (m - 1) ≤ r) := by omega

private theorem le_m1_of_add_le_2m2_6E {a u m : Nat} (hm : 3 ≤ m) (hu : u ≤ 2 * m - 2)
    (h : a + (m - 1) ≤ u) : a ≤ m - 1 := by omega

private theorem le_m_of_add_le_2m1_6E {a z m : Nat} (hz : z ≤ 2 * m - 1)
    (h : a + (m - 1) ≤ z) : a ≤ m := by omega

private theorem lt_add_of_add_le_lt_6E {a b c k : Nat} (h1 : a + k ≤ b) (h2 : b < c + k) :
    a < c + k := by omega

private theorem le_m1_of_add_lt_add_6E {a b m : Nat} (_hm : 3 ≤ m) (hb : b ≤ m - 1)
    (h : a + (m - 1) < b + (m - 1)) : a ≤ m - 1 := by omega

private theorem not_le_and_ge_6E {a m : Nat} (hm : 3 ≤ m) (h1 : a ≤ m - 1) (h2 : m ≤ a) :
    False := by omega

private theorem not_m1_le_and_ge_6E {a m : Nat} (h1 : m + 1 ≤ a) (h2 : a ≤ m) : False := by omega

private theorem not_add_le_of_lt_6E {a b k : Nat} (h1 : a < b) (h2 : b + k ≤ a) : False := by omega

private theorem both_le_m1_of_not_or_ge_6E {a b m : Nat}
    (hnot : ¬ (m ≤ a ∨ m ≤ b)) : a ≤ m - 1 ∧ b ≤ m - 1 := by omega

private theorem le_2m2_of_lt_add6E {a b m : Nat} (hm : 3 ≤ m) (hb : b ≤ m - 1)
    (h : a < b + (m - 1)) : a ≤ 2 * m - 2 := by omega

private theorem fin_last_ne_lt6E {m t : Nat} {a : Fin (2 * m)} (ht : t ≤ m - 2)
    (ha : a.val < 2 * t) : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ a := fun h => by
  have := congrArg Fin.val h; simp at this; omega

private theorem fin_ne_of_lt_ge6E {m t : Nat} {a u : Fin (2 * m)} (ha : a.val < 2 * t)
    (hu : 2 * t ≤ u.val) : a ≠ u := fun h => by rw [h] at ha; omega

private theorem u0_rank_lt_le_2m2_6E {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (u0 v : Fin (2 * m)) (hu1 : 2 * t ≤ u0.val) (hu2 : u0.val < 2 * m - 1) (hv : v.val < 2 * t) :
    P'.rank u0 v ≤ 2 * m - 2 := by
  have hne_uv : v ≠ u0 := fun h => by rw [h] at hv; omega
  have hv_nz : v ≠ ⟨2 * m - 1, by omega⟩ := (fin_last_ne_lt6E ht hv).symm
  have hne_r : P'.rank u0 v ≠ P'.rank u0 ⟨2 * m - 1, by omega⟩ := fun h =>
    hv_nz (P'.valid.2.2 u0 v _ h)
  have hrz := hCaseIb u0 hu1 hu2
  have hle := (P'.valid.2.1 u0 v hne_uv).2
  omega

private theorem rank_last_le_2m1_6E {m t : Nat} (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (v : Fin (2 * m)) (hv : v.val < 2 * t) :
    P'.rank v ⟨2 * m - 1, by omega⟩ ≤ 2 * m - 1 :=
  (P'.valid.2.1 v ⟨2 * m - 1, by omega⟩ (fin_last_ne_lt6E ht hv)).2

private theorem hx_ge1_lo_map_m_6E {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (C : List (Fin (2 * m)))
    (hC_V1 : ∀ y ∈ C, y.val < 2 * t)
    (hC_m1 : ∀ y ∈ C, m1Partner y ∈ C)
    (hC_cl : ∀ y ∈ C, ∀ w : Fin (2 * m), w.val < 2 * t →
      P'.rank y w ≤ m - 1 ∧ P'.rank w y ≤ m - 1 → w ∈ C)
    (x y_far : Fin (2 * m)) (hxC : x ∈ C) (hy_far_C : y_far ∈ C)
    (hy_far_lt : y_far.val < 2 * t)
    (hy_far_hi : P'.rank x y_far ≤ m - 1)
    (hy_far_rel : y_far = m1Partner x ∨ (y_far ≠ x ∧ y_far ≠ m1Partner x ∧ P'.rank x y_far ≤ m - 1 ∧ P'.rank y_far x ≤ m - 1))
    (hdeg_x : 2 ≤ ((v1List5 t (by omega : 2 * t ≤ 2 * m)).filter (fun z =>
      decide (z ≠ x ∧ P'.rank x z ≤ m - 1 ∧ P'.rank z x ≤ m - 1))).length)
    (hU0_tail : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank x y_far + (m - 1) ≤ P'.rank x u)
    (w1 : Fin (2 * m)) (hw1_lt : w1.val < 2 * t) (hw1_nC : w1 ∉ C)
    (hw1_x : P'.rank w1 x ≤ m - 1) (hw1_lo : P'.rank x w1 < P'.rank x y_far + (m - 1)) :
    P'.rank y_far (m1Partner w1) = m := by
  have hx_lt : x.val < 2 * t := hC_V1 x hxC
  have htV : 2 * t ≤ 2 * m := by omega
  let V1 := v1List5 t htV
  have hV1_mem : ∀ w : Fin (2 * m), w ∈ V1 ↔ w.val < 2 * t := by
    intro w; dsimp only [V1, v1List5]; constructor
    · intro hw; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact i.isLt
    · intro hw; exact List.mem_map.mpr ⟨⟨w.val, hw⟩, List.mem_finRange _, Fin.ext rfl⟩
  let mx := m1Partner x
  have hmx_lt : mx.val < 2 * t := m1Partner_lt hx_lt
  have hmx_ne : mx ≠ x := m1Partner_ne_self6B x
  obtain ⟨f, hf_prop, hf_inj, hf_surj⟩ :=
    caseIb_rank1_bijection5 hm ht P' hno hM1 hUH hpiv hCaseIb
  have hno_xz := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb x hx_lt
  have hmw1_lt : (m1Partner w1).val < 2 * t := m1Partner_lt hw1_lt
  have hmw1_nC : m1Partner w1 ∉ C := fun hmem =>
    hw1_nC (by have := hC_m1 _ hmem; rwa [m1Partner_involution w1] at this)
  have hmw1_w1 : m1Partner w1 ≠ w1 := m1Partner_ne_self6B w1
  have hw1_nx : w1 ≠ x := fun h => hw1_nC (h ▸ hxC)
  have hw1_nmx : w1 ≠ mx := fun h => hw1_nC (h ▸ hC_m1 x hxC)
  have hmw1_nx : m1Partner w1 ≠ x := fun h => hmw1_nC (h ▸ hxC)
  have hmw1_nmx : m1Partner w1 ≠ mx := fun h => hmw1_nC (h ▸ hC_m1 x hxC)
  have hx_mw1_ge : m ≤ P'.rank x (m1Partner w1) ∨ m ≤ P'.rank (m1Partner w1) x := by
    apply Classical.byContradiction
    intro hnot
    exact hmw1_nC (hC_cl x hxC (m1Partner w1) hmw1_lt (both_le_m1_of_not_or_ge_6E hnot))
  have hy_mw1_ge : m ≤ P'.rank y_far (m1Partner w1) ∨ m ≤ P'.rank (m1Partner w1) y_far := by
    apply Classical.byContradiction
    intro hnot
    exact hmw1_nC (hC_cl y_far hy_far_C (m1Partner w1) hmw1_lt (both_le_m1_of_not_or_ge_6E hnot))
  obtain ⟨u0, hu0_1, hu0_2, hmw1_u0⟩ := exists_u0_rank_le_2m2_6B ht P' (m1Partner w1) hmw1_lt
  have hx_u0_ge := hU0_tail u0 hu0_1 hu0_2
  have hx_w1_lt_u0 : P'.rank x w1 < P'.rank x u0 := Nat.lt_of_lt_of_le hw1_lo hx_u0_ge
  have hx_w1_bd : P'.rank x w1 ≤ 2 * m - 2 := le_2m2_of_lt_add6E hm hy_far_hi hw1_lo
  have hmw1_z := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb (m1Partner w1) hmw1_lt
  have hmw1_mx_ge : P'.rank (m1Partner w1) y_far + (m - 1) ≤ P'.rank (m1Partner w1) u0 ∧
      P'.rank y_far (m1Partner w1) + (m - 1) ≤ P'.rank y_far ⟨2 * m - 1, by omega⟩ := by
    apply Classical.byContradiction
    intro hnot
    apply hno
    rcases hy_far_rel with rfl | hy_sp
    · refine admitsKStable_of_oneAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb f hf_prop
        hf_inj hf_surj u0 hu0_1 hu0_2 (m1Partner w1, w1) [(x, mx)]
        (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨hmw1_lt, (m1Partner_involution w1).symm⟩
          · rw [List.mem_singleton.mp hp']; exact ⟨hx_lt, rfl⟩)
        (by
          simp only [pairsVerts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_or, not_false_eq_true, and_true, List.nodup_nil]
          exact ⟨⟨hmw1_w1, hmw1_nx, hmw1_nmx⟩, ⟨hw1_nx, hw1_nmx⟩, hmx_ne.symm⟩)
        (some (x, w1))
        (fun q p hqp => by
          cases hqp
          exact Or.inr (by simp [internalBridges]))
        (fun q p hqp => by cases hqp; exact hx_w1_bd)
        (fun ab hab => by
          simp only [internalBridges, List.mem_singleton] at hab
          subst hab
          exact Or.inr ⟨x, w1, rfl, Or.inr ⟨rfl, rfl, hw1_x⟩⟩)
        hmw1_u0 ?_ ?_ ?_ ?_
      · rintro ⟨h1, h2⟩
        have h1' : P'.rank u0 mx + (m - 1) ≤ P'.rank u0 (m1Partner w1) := h1
        have h2' : P'.rank mx u0 + (m - 1) ≤ P'.rank mx ⟨2 * m - 1, by omega⟩ := h2
        have hyz := rank_last_le_2m1_6E ht P' mx hmx_lt
        have huw_le2 := u0_rank_lt_le_2m2_6E hm ht P' hCaseIb u0 (m1Partner w1) hu0_1 hu0_2 hmw1_lt
        have huy := le_m1_of_add_le_2m2_6E hm huw_le2 h1'
        have hyu := le_m_of_add_le_2m1_6E hyz h2'
        have h6a := even_Hm_bridge_forcing_deg_ge2 hm ht P' hno hM1 hUH hpiv hCaseIb
          mx u0 hmx_lt hu0_1 hu0_2 (by dsimp only [mx]; rw [m1Partner_involution x]; exact hdeg_x) huy
        exact not_m1_le_and_ge_6E h6a hyu
      · rintro ⟨h1, _⟩
        dsimp only at h1
        exact absurd (Nat.le_trans (Nat.add_le_add_right hmw1_z (m - 1)) h1)
          (add_m_not_le_2m2_6E hm hmw1_u0)
      · rintro ⟨h1, h2⟩
        exact hnot ⟨h1, h2⟩
      · intro q p hqp
        cases hqp
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro ⟨_, h2⟩; exact not_add_le_of_lt_6E hx_w1_lt_u0 h2
        · rintro ⟨h1, h2⟩
          have h1_le := le_m1_of_add_le_2m2_6E hm hx_w1_bd h2
          have h2_le := le_m1_of_add_le_2m2_6E hm hmw1_u0 h1
          rcases hx_mw1_ge with hge | hge
          · exact not_le_and_ge_6E hm h1_le hge
          · exact not_le_and_ge_6E hm h2_le hge
        · rintro ⟨h1, _⟩
          exact absurd h1 (Nat.not_le_of_gt hw1_lo)
        · rintro ⟨h1, _⟩
          exact absurd (Nat.le_trans (Nat.add_le_add_right hno_xz (m - 1)) h1)
            (add_m_not_le_2m2_6E hm hx_w1_bd)
    · let my := m1Partner y_far
      have hmy_lt : my.val < 2 * t := m1Partner_lt hy_far_lt
      have hsq := even_H_square_forcing hm ht P' hno hM1 hUH hpiv hCaseIb
        x y_far hx_lt hy_far_lt hy_sp.1.symm hy_sp.2.1 hy_sp.2.2
      have hw1_ny : w1 ≠ y_far := fun h => hw1_nC (h ▸ hy_far_C)
      have hw1_nmy : w1 ≠ my := fun h => hw1_nC (h ▸ hC_m1 y_far hy_far_C)
      have hmw1_ny : m1Partner w1 ≠ y_far := fun h => hmw1_nC (h ▸ hy_far_C)
      have hmw1_nmy : m1Partner w1 ≠ my := fun h => hmw1_nC (h ▸ hC_m1 y_far hy_far_C)
      have hx_my_ne : x ≠ my := fun h => hy_sp.2.1 (by
        have h1 := congrArg m1Partner h; dsimp only [my] at h1; rw [m1Partner_involution y_far] at h1; exact h1.symm)
      have hmx_my_ne : mx ≠ my := fun h => hy_sp.1 (by
        have h1 := congrArg m1Partner h; dsimp only [mx, my] at h1
        rw [m1Partner_involution x, m1Partner_involution y_far] at h1; exact h1.symm)
      have hmy_y_ne : my ≠ y_far := m1Partner_ne_self6B y_far
      have hdeg_my : 2 ≤ (V1.filter (fun z =>
          decide (z ≠ m1Partner y_far ∧ P'.rank (m1Partner y_far) z ≤ m - 1 ∧
            P'.rank z (m1Partner y_far) ≤ m - 1))).length := by
        let F := V1.filter (fun z =>
          decide (z ≠ m1Partner y_far ∧ P'.rank (m1Partner y_far) z ≤ m - 1 ∧
            P'.rank z (m1Partner y_far) ≤ m - 1))
        have hy_ranks := m1Partner_pair_ranks6B htV P' hM1 hy_far_lt
        have hsub : ∀ z ∈ [y_far, mx], z ∈ F := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_filter.mpr ⟨(hV1_mem _).mpr hy_far_lt,
              decide_eq_true_eq.mpr ⟨hmy_y_ne.symm, hy_ranks.2, hy_ranks.1⟩⟩
          · rw [List.mem_singleton.mp hz']
            exact List.mem_filter.mpr ⟨(hV1_mem _).mpr hmx_lt,
              decide_eq_true_eq.mpr ⟨hmx_my_ne, hsq.2, hsq.1⟩⟩
        have hnd2 : ([y_far, mx] : List (Fin (2 * m))).Nodup :=
          List.nodup_cons.mpr ⟨fun h => hy_sp.2.1 (List.mem_singleton.mp h), by simp⟩
        have hle := list_nodup_length_le hnd2 hsub
        simpa only [List.length_cons, List.length_nil] using hle
      refine admitsKStable_of_oneAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb f hf_prop
        hf_inj hf_surj u0 hu0_1 hu0_2 (m1Partner w1, w1) [(x, mx), (my, y_far)]
        (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨hmw1_lt, (m1Partner_involution w1).symm⟩
          · rcases List.mem_cons.mp hp' with rfl | hp''
            · exact ⟨hx_lt, rfl⟩
            · rw [List.mem_singleton.mp hp'']; exact ⟨hmy_lt, (m1Partner_involution y_far).symm⟩)
        (by
          simp only [pairsVerts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_or, not_false_eq_true, and_true, List.nodup_nil]
          exact ⟨⟨hmw1_w1, hmw1_nx, hmw1_nmx, hmw1_nmy, hmw1_ny⟩,
            ⟨hw1_nx, hw1_nmx, hw1_nmy, hw1_ny⟩,
            ⟨hmx_ne.symm, hx_my_ne, hy_sp.1.symm⟩,
            ⟨hmx_my_ne, hy_sp.2.1.symm⟩,
            hmy_y_ne⟩)
        (some (x, w1))
        (fun q p hqp => by
          cases hqp
          exact Or.inr (by simp [internalBridges]))
        (fun q p hqp => by cases hqp; exact hx_w1_bd)
        (fun ab hab => by
          simp only [internalBridges, List.mem_cons, List.not_mem_nil, or_false] at hab
          rcases hab with rfl | rfl
          · exact Or.inr ⟨x, w1, rfl, Or.inr ⟨rfl, rfl, hw1_x⟩⟩
          · exact Or.inl hsq)
        hmw1_u0 ?_ ?_ ?_ ?_
      · rintro ⟨h1, h2⟩
        simp only [lastW] at h1 h2
        have hyz := rank_last_le_2m1_6E ht P' y_far hy_far_lt
        have huw_le2 := u0_rank_lt_le_2m2_6E hm ht P' hCaseIb u0 (m1Partner w1) hu0_1 hu0_2 hmw1_lt
        have huy := le_m1_of_add_le_2m2_6E hm huw_le2 h1
        have hyu := le_m_of_add_le_2m1_6E hyz h2
        have h6a := even_Hm_bridge_forcing_deg_ge2 hm ht P' hno hM1 hUH hpiv hCaseIb
          y_far u0 hy_far_lt hu0_1 hu0_2 hdeg_my huy
        exact not_m1_le_and_ge_6E h6a hyu
      · rintro ⟨h1, _⟩
        dsimp only at h1
        exact absurd (Nat.le_trans (Nat.add_le_add_right hmw1_z (m - 1)) h1)
          (add_m_not_le_2m2_6E hm hmw1_u0)
      · rintro ⟨h1, h2⟩; simp only [lastW] at h1 h2; exact hnot ⟨h1, h2⟩
      · intro q p hqp
        cases hqp
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro ⟨_, h2⟩; exact not_add_le_of_lt_6E hx_w1_lt_u0 h2
        · rintro ⟨h1, h2⟩
          have h1_le := le_m1_of_add_le_2m2_6E hm hx_w1_bd h2
          have h2_le := le_m1_of_add_le_2m2_6E hm hmw1_u0 h1
          rcases hx_mw1_ge with hge | hge
          · exact not_le_and_ge_6E hm h1_le hge
          · exact not_le_and_ge_6E hm h2_le hge
        · rintro ⟨h1, _⟩; simp only [lastW] at h1; exact absurd h1 (Nat.not_le_of_gt hw1_lo)
        · rintro ⟨h1, _⟩
          exact absurd (Nat.le_trans (Nat.add_le_add_right hno_xz (m - 1)) h1)
            (add_m_not_le_2m2_6E hm hx_w1_bd)
  have hyz := rank_last_le_2m1_6E ht P' y_far hy_far_lt
  have h1_le := le_m1_of_add_le_2m2_6E hm hmw1_u0 hmw1_mx_ge.1
  have h2_le := le_m_of_add_le_2m1_6E hyz hmw1_mx_ge.2
  rcases hy_mw1_ge with hge | hge
  · exact Nat.le_antisymm h2_le hge
  · exact absurd (not_le_and_ge_6E hm h1_le hge) False.elim

private theorem per_vertex_cross_din_hx_ge1_6E {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (C : List (Fin (2 * m))) (hC_nd : C.Nodup)
    (hC_V1 : ∀ y ∈ C, y.val < 2 * t)
    (hC_m1 : ∀ y ∈ C, m1Partner y ∈ C)
    (hC_cl : ∀ y ∈ C, ∀ w : Fin (2 * m), w.val < 2 * t →
      P'.rank y w ≤ m - 1 ∧ P'.rank w y ≤ m - 1 → w ∈ C)
    (x : Fin (2 * m)) (hxC : x ∈ C) :
    let htV : 2 * t ≤ 2 * m := by omega
    let V1 := v1List5 t htV
    let U0 := u0List5 (m := m) t
    let hx := (C.filter (fun y =>
      decide (y ≠ x ∧ y ≠ m1Partner x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length
    let din := (V1.filter (fun w => decide (w ∉ C ∧ P'.rank w x ≤ m - 1))).length
    let Ux := (U0.filter (fun u => decide (P'.rank x u ≤ m - 1))).length
    1 ≤ hx → Ux = 0 ∧ din + (2 * m - 2 * t - 1) + hx ≤ m + 1 := by
  intro htV V1 U0 hx din Ux h1_hx
  have hx_lt : x.val < 2 * t := hC_V1 x hxC
  have hV1_nd : V1.Nodup := by
    dsimp only [V1, v1List5]
    apply nodup_map_inj_on _ (List.nodup_finRange (2 * t))
    intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
  have hV1_mem : ∀ w : Fin (2 * m), w ∈ V1 ↔ w.val < 2 * t := by
    intro w; dsimp only [V1, v1List5]; constructor
    · intro hw; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact i.isLt
    · intro hw; exact List.mem_map.mpr ⟨⟨w.val, hw⟩, List.mem_finRange _, Fin.ext rfl⟩
  have hU0_nd : U0.Nodup := (List.nodup_finRange (2 * m)).filter _
  have hU0_mem : ∀ u : Fin (2 * m), u ∈ U0 ↔ 2 * t ≤ u.val ∧ u.val < 2 * m - 1 := fun u => by
    simp [U0, u0List5, List.mem_finRange]
  have hU0_len : U0.length = 2 * m - 2 * t - 1 := by
    have heq : U0.length = ((List.finRange (2 * m - 2 * t - 1)).map
        (fun i => (⟨2 * t + i.val, by omega⟩ : Fin (2 * m)))).length := by
      apply nodup_length_eq_of_mem_iff6E hU0_nd
      · apply nodup_map_inj_on _ (List.nodup_finRange _)
        intro a _ b _ hab; have hval := congrArg Fin.val hab; simp at hval; exact Fin.ext (by omega)
      · intro u; rw [hU0_mem, List.mem_map]; constructor
        · intro ⟨h1, h2⟩; refine ⟨⟨u.val - 2 * t, by omega⟩, List.mem_finRange _, Fin.ext (by simp; omega)⟩
        · rintro ⟨i, _, rfl⟩; simp; omega
    simpa using heq
  let NH_star := C.filter (fun y =>
    decide (y ≠ x ∧ y ≠ m1Partner x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))
  have hNH_star_ne : NH_star ≠ [] := fun h => by
    have h0 : hx = 0 := by dsimp only [hx]; change NH_star.length = 0; rw [h]; simp
    omega
  obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil NH_star hNH_star_ne
  have hy0_spec := decide_eq_true_eq.mp (List.mem_filter.mp hy0).2
  have hy0_C : y0 ∈ C := (List.mem_filter.mp hy0).1
  have hy0_lt : y0.val < 2 * t := hC_V1 y0 hy0_C
  -- Ux = 0 from even_Au_isolated_in_H
  have hUx0 : Ux = 0 := by
    have hempty : U0.filter (fun u => decide (P'.rank x u ≤ m - 1)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u hu
      have hu_i := (hU0_mem u).mp (List.mem_filter.mp hu).1
      have hxu := decide_eq_true_eq.mp (List.mem_filter.mp hu).2
      have hiso := (even_Au_isolated_in_H hm ht P' hno hM1 hUH hpiv hCaseIb x u hx_lt hu_i.1 hu_i.2 hxu).2.1
      exact hiso y0 hy0_lt hy0_spec.2.1 hy0_spec.1 hy0_spec.2.2
    dsimp only [Ux]; rw [hempty]; simp
  let mx := m1Partner x
  have hmx_lt : mx.val < 2 * t := m1Partner_lt hx_lt
  have hmx_ne : mx ≠ x := m1Partner_ne_self6B x
  have hmx_ranks := m1Partner_pair_ranks6B htV P' hM1 hx_lt
  have hdeg_x : 2 ≤ (V1.filter (fun z =>
      decide (z ≠ x ∧ P'.rank x z ≤ m - 1 ∧ P'.rank z x ≤ m - 1))).length := by
    let Fx := V1.filter (fun z =>
      decide (z ≠ x ∧ P'.rank x z ≤ m - 1 ∧ P'.rank z x ≤ m - 1))
    have hsub : ∀ z ∈ [mx, y0], z ∈ Fx := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact List.mem_filter.mpr ⟨(hV1_mem _).mpr hmx_lt,
          decide_eq_true_eq.mpr ⟨hmx_ne, hmx_ranks.1, hmx_ranks.2⟩⟩
      · rw [List.mem_singleton.mp hz']
        exact List.mem_filter.mpr ⟨(hV1_mem _).mpr hy0_lt,
          decide_eq_true_eq.mpr ⟨hy0_spec.1, hy0_spec.2.2⟩⟩
    have hnd2 : ([mx, y0] : List (Fin (2 * m))).Nodup :=
      List.nodup_cons.mpr ⟨fun h => hy0_spec.2.1 (List.mem_singleton.mp h).symm, by simp⟩
    have hle := list_nodup_length_le hnd2 hsub
    simpa only [List.length_cons, List.length_nil] using hle
  let NH := mx :: NH_star
  have hNH_nd : NH.Nodup := List.nodup_cons.mpr ⟨fun hm =>
    (decide_eq_true_eq.mp (List.mem_filter.mp hm).2).2.1 rfl, hC_nd.filter _⟩
  have hNH_len : NH.length = hx + 1 := by simp [NH, NH_star, hx]
  have hNH_spec : ∀ y ∈ NH, y ∈ C ∧ y.val < 2 * t ∧ y ≠ x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1 := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨hC_m1 x hxC, hmx_lt, hmx_ne, hmx_ranks.1, hmx_ranks.2⟩
    · have h1 := (List.mem_filter.mp hy').1
      have h2 := decide_eq_true_eq.mp (List.mem_filter.mp hy').2
      exact ⟨h1, hC_V1 y h1, h2.1, h2.2.2.1, h2.2.2.2⟩
  obtain ⟨y_far, hy_far_mem, hy_far_max⟩ := list_argmax_rank6E P' x NH (by simp [NH])
  have hy_far_sp := hNH_spec y_far hy_far_mem
  have hy_far_lo : hx + 1 ≤ P'.rank x y_far := by
    have hbd := rank_interval_length_le6E P' x NH hNH_nd
      (fun hm => (hNH_spec x hm).2.2.1 rfl) 1 (P'.rank x y_far)
      (fun y hy => ⟨(P'.valid.2.1 x y (hNH_spec y hy).2.2.1).1, hy_far_max y hy⟩)
    rw [hNH_len] at hbd
    omega
  have hy_far_hi : P'.rank x y_far ≤ m - 1 := hy_far_sp.2.2.2.1
  have hx_ub : hx ≤ m - 2 := by omega
  obtain ⟨f, hf_prop, hf_inj, hf_surj⟩ :=
    caseIb_rank1_bijection5 hm ht P' hno hM1 hUH hpiv hCaseIb
  have hno_xz := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb x hx_lt
  have hU0_tail : ∀ u ∈ U0, P'.rank x y_far + (m - 1) ≤ P'.rank x u := by
    intro u hu
    have hu_i := (hU0_mem u).mp hu
    apply Classical.byContradiction
    intro hlt
    have hxu_bd : P'.rank x u ≤ 2 * m - 2 := by omega
    by_cases hy_mx : y_far = mx
    · rw [hy_mx] at hlt
      apply hno
      refine admitsKStable_of_zeroAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb f hf_prop
        hf_inj hf_surj u hu_i.1 hu_i.2 (x, mx) []
        (fun p hp => by rw [List.mem_singleton.mp hp]; exact ⟨hx_lt, rfl⟩)
        (by simp [pairsVerts, hmx_ne.symm])
        (fun ab hab => by simp [internalBridges] at hab)
        hxu_bd ?_ ?_ ?_
      · rintro ⟨h1, h2⟩
        simp only [lastW] at h1 h2
        have hne_ux : mx ≠ u := fun h => by rw [h] at hmx_lt; omega
        have hpos := (P'.valid.2.1 u mx hne_ux).1
        have hne_uz : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ mx := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        have hbz := (P'.valid.2.1 mx ⟨2 * m - 1, by omega⟩ hne_uz).2
        have hne_ux2 : x ≠ u := fun h => by rw [h] at hx_lt; omega
        have hx_nz : x ≠ ⟨2 * m - 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        have hne_r : P'.rank u x ≠ P'.rank u ⟨2 * m - 1, by omega⟩ := fun h =>
          hx_nz (P'.valid.2.2 u x _ h)
        have hrz := hCaseIb u hu_i.1 hu_i.2
        have hle_u := (P'.valid.2.1 u x hne_ux2).2
        have hux_le2 : P'.rank u x ≤ 2 * m - 2 :=
          Nat.le_pred_of_lt (Nat.lt_of_le_of_ne hle_u (fun h => hne_r (h.trans hrz.symm)))
        have humx : P'.rank u mx ≤ m - 1 := le_m1_of_add_le_2m2_6E hm hux_le2 h1
        have hmxu : P'.rank mx u ≤ m := le_m_of_add_le_2m1_6E hbz h2
        have h6a := even_Hm_bridge_forcing_deg_ge2 hm ht P' hno hM1 hUH hpiv hCaseIb
          mx u hmx_lt hu_i.1 hu_i.2 (by rw [m1Partner_involution x]; exact hdeg_x) humx
        exact not_m1_le_and_ge_6E h6a hmxu
      · rintro ⟨h1, _⟩
        dsimp only at h1
        exact absurd (Nat.le_trans (Nat.add_le_add_right hno_xz (m - 1)) h1)
          (add_m_not_le_2m2_6E hm hxu_bd)
      · rintro ⟨h1, _⟩; simp only [lastW] at h1; exact hlt h1
    · have hy_star : y_far ∈ NH_star := by
        rcases List.mem_cons.mp hy_far_mem with rfl | hmem
        · exact absurd rfl hy_mx
        · exact hmem
      have hy_sp := decide_eq_true_eq.mp (List.mem_filter.mp hy_star).2
      let my := m1Partner y_far
      have hmy_lt : my.val < 2 * t := m1Partner_lt hy_far_sp.2.1
      have hx_my_ne : x ≠ my := fun h => hy_sp.2.1 (by
        have h1 := congrArg m1Partner h; dsimp only [my] at h1; rw [m1Partner_involution y_far] at h1; exact h1.symm)
      have hmx_my_ne : mx ≠ my := fun h => hy_sp.1 (by
        have h1 := congrArg m1Partner h; dsimp only [mx, my] at h1
        rw [m1Partner_involution x, m1Partner_involution y_far] at h1; exact h1.symm)
      have hmy_y_ne : my ≠ y_far := m1Partner_ne_self6B y_far
      have hsq := even_H_square_forcing hm ht P' hno hM1 hUH hpiv hCaseIb
        x y_far hx_lt hy_far_sp.2.1 hy_sp.1.symm hy_sp.2.1 hy_sp.2.2
      have hdeg_my : 2 ≤ (V1.filter (fun z =>
          decide (z ≠ m1Partner y_far ∧ P'.rank (m1Partner y_far) z ≤ m - 1 ∧
            P'.rank z (m1Partner y_far) ≤ m - 1))).length := by
        let F := V1.filter (fun z =>
          decide (z ≠ m1Partner y_far ∧ P'.rank (m1Partner y_far) z ≤ m - 1 ∧
            P'.rank z (m1Partner y_far) ≤ m - 1))
        have hy_ranks := m1Partner_pair_ranks6B htV P' hM1 hy_far_sp.2.1
        have hsub : ∀ z ∈ [y_far, mx], z ∈ F := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_filter.mpr ⟨(hV1_mem _).mpr hy_far_sp.2.1,
              decide_eq_true_eq.mpr ⟨hmy_y_ne.symm, hy_ranks.2, hy_ranks.1⟩⟩
          · rw [List.mem_singleton.mp hz']
            exact List.mem_filter.mpr ⟨(hV1_mem _).mpr hmx_lt,
              decide_eq_true_eq.mpr ⟨hmx_my_ne, hsq.2, hsq.1⟩⟩
        have hnd2 : ([y_far, mx] : List (Fin (2 * m))).Nodup :=
          List.nodup_cons.mpr ⟨fun h => hy_sp.2.1 (List.mem_singleton.mp h), by simp⟩
        have hle := list_nodup_length_le hnd2 hsub
        simpa only [List.length_cons, List.length_nil] using hle
      apply hno
      refine admitsKStable_of_zeroAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb f hf_prop
        hf_inj hf_surj u hu_i.1 hu_i.2 (x, mx) [(my, y_far)]
        (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨hx_lt, rfl⟩
          · rw [List.mem_singleton.mp hp']; exact ⟨hmy_lt, m1Partner_involution y_far |>.symm⟩)
        (by
          simp only [pairsVerts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_or, not_false_eq_true, and_true, List.nodup_nil]
          exact ⟨⟨hmx_ne.symm, hx_my_ne, hy_sp.1.symm⟩, ⟨hmx_my_ne, hy_sp.2.1.symm⟩, hmy_y_ne⟩)
        (fun ab hab => by
          simp only [internalBridges, List.mem_singleton] at hab
          subst hab; exact hsq)
        hxu_bd ?_ ?_ ?_
      · rintro ⟨h1, h2⟩
        simp only [lastW] at h1 h2
        have hne_uy : y_far ≠ u := fun h => by rw [h] at hy_far_sp; omega
        have hne_yz : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ y_far := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        have hyz := (P'.valid.2.1 y_far ⟨2 * m - 1, by omega⟩ hne_yz).2
        have hne_ux2 : x ≠ u := fun h => by rw [h] at hx_lt; omega
        have hx_nz : x ≠ ⟨2 * m - 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        have hne_r : P'.rank u x ≠ P'.rank u ⟨2 * m - 1, by omega⟩ := fun h =>
          hx_nz (P'.valid.2.2 u x _ h)
        have hrz := hCaseIb u hu_i.1 hu_i.2
        have hle_u := (P'.valid.2.1 u x hne_ux2).2
        have hux_le2 : P'.rank u x ≤ 2 * m - 2 :=
          Nat.le_pred_of_lt (Nat.lt_of_le_of_ne hle_u (fun h => hne_r (h.trans hrz.symm)))
        have huy : P'.rank u y_far ≤ m - 1 := le_m1_of_add_le_2m2_6E hm hux_le2 h1
        have hyu : P'.rank y_far u ≤ m := le_m_of_add_le_2m1_6E hyz h2
        have h6a := even_Hm_bridge_forcing_deg_ge2 hm ht P' hno hM1 hUH hpiv hCaseIb
          y_far u hy_far_sp.2.1 hu_i.1 hu_i.2 hdeg_my huy
        exact not_m1_le_and_ge_6E h6a hyu
      · rintro ⟨h1, _⟩
        dsimp only at h1
        exact absurd (Nat.le_trans (Nat.add_le_add_right hno_xz (m - 1)) h1)
          (add_m_not_le_2m2_6E hm hxu_bd)
      · rintro ⟨h1, _⟩
        simp only [lastW] at h1
        exact hlt h1
  let S := V1.filter (fun w => decide (w ∉ C ∧ P'.rank w x ≤ m - 1))
  let S_hi := S.filter (fun w => decide (P'.rank x y_far + (m - 1) ≤ P'.rank x w))
  let S_lo := S.filter (fun w => decide (P'.rank x w < P'.rank x y_far + (m - 1)))
  have hS_split : S.length = S_hi.length + S_lo.length := by
    have hp : ∀ xs : List (Fin (2 * m)),
        xs.length = (xs.filter (fun w => decide (P'.rank x y_far + (m - 1) ≤ P'.rank x w))).length +
          (xs.filter (fun w => decide (P'.rank x w < P'.rank x y_far + (m - 1)))).length := by
      intro xs; induction xs with
      | nil => simp
      | cons a as ih =>
        by_cases h : P'.rank x y_far + (m - 1) ≤ P'.rank x a
        · have ht1 : decide (P'.rank x y_far + (m - 1) ≤ P'.rank x a) = true := decide_eq_true_eq.mpr h
          have hf1 : decide (P'.rank x a < P'.rank x y_far + (m - 1)) = false := by
            cases h2 : decide (P'.rank x a < P'.rank x y_far + (m - 1))
            · rfl
            · have := decide_eq_true_eq.mp h2; omega
          simp [ht1, hf1, ih]; omega
        · have hf1 : decide (P'.rank x y_far + (m - 1) ≤ P'.rank x a) = false := by
            cases h2 : decide (P'.rank x y_far + (m - 1) ≤ P'.rank x a)
            · rfl
            · exact absurd (decide_eq_true_eq.mp h2) h
          have ht1 : decide (P'.rank x a < P'.rank x y_far + (m - 1)) = true :=
            decide_eq_true_eq.mpr (by omega)
          simp [ht1, hf1, ih]; omega
    exact hp S
  have hhi_bd : (2 * m - 2 * t - 1) + S_hi.length ≤ m - hx := by
    have hnd_us : (U0 ++ S_hi).Nodup := by
      rw [List.nodup_append]
      refine ⟨hU0_nd, (hV1_nd.filter _).filter _, fun u hu w hw heq => ?_⟩
      subst heq
      have hu_lt := (hU0_mem u).mp hu
      have hw_lt := (hV1_mem u).mp (List.mem_filter.mp (List.mem_filter.mp hw).1).1
      omega
    have hx_nmem_us : x ∉ U0 ++ S_hi := by
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · have := (hU0_mem x).mp h1; omega
      · exact (decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_filter.mp h2).1).2).1 hxC
    have hbd := rank_interval_length_le6E P' x (U0 ++ S_hi) hnd_us hx_nmem_us
      (P'.rank x y_far + (m - 1)) (2 * m - 1) (by
        intro q hq
        have hne : q ≠ x := fun h => hx_nmem_us (h ▸ hq)
        have hub := (P'.valid.2.1 x q hne).2
        rcases List.mem_append.mp hq with h1 | h2
        · exact ⟨hU0_tail q h1, hub⟩
        · exact ⟨decide_eq_true_eq.mp (List.mem_filter.mp h2).2, hub⟩)
    rw [List.length_append, hU0_len] at hbd
    omega
  have hlo_map_m : ∀ w1 ∈ S_lo, P'.rank y_far (m1Partner w1) = m := by
    intro w1 hw1
    have hw1_S := List.mem_filter.mp hw1
    have hw1_V1 := List.mem_filter.mp hw1_S.1
    have hw1_lt := (hV1_mem w1).mp hw1_V1.1
    have hw1_spec := decide_eq_true_eq.mp hw1_V1.2
    have hw1_lo := decide_eq_true_eq.mp hw1_S.2
    have hy_rel : y_far = mx ∨
        (y_far ≠ x ∧ y_far ≠ m1Partner x ∧ P'.rank x y_far ≤ m - 1 ∧ P'.rank y_far x ≤ m - 1) := by
      rcases List.mem_cons.mp hy_far_mem with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (decide_eq_true_eq.mp (List.mem_filter.mp hmem).2)
    exact hx_ge1_lo_map_m_6E hm ht P' hno hM1 hUH hpiv hCaseIb C hC_V1 hC_m1 hC_cl
      x y_far hxC hy_far_sp.1 hy_far_sp.2.1 hy_far_hi hy_rel hdeg_x
      (fun u hu1 hu2 => hU0_tail u ((hU0_mem u).mpr ⟨hu1, hu2⟩))
      w1 hw1_lt hw1_spec.1 hw1_spec.2 hw1_lo
  have hlo_bd : S_lo.length ≤ 1 := by
    have hsub : ∀ r ∈ S_lo.map (fun w1 => P'.rank y_far (m1Partner w1)), r ∈ [m] := by
      intro r hr
      obtain ⟨w1, hw1, rfl⟩ := List.mem_map.mp hr
      exact List.mem_singleton.mpr (hlo_map_m w1 hw1)
    have hnd_lo : (S_lo.map (fun w1 => P'.rank y_far (m1Partner w1))).Nodup := by
      apply nodup_map_inj_on _ ((hV1_nd.filter _).filter _)
      intro a _ b _ hab
      have h1 := P'.valid.2.2 y_far _ _ hab
      have := congrArg m1Partner h1
      rwa [m1Partner_involution a, m1Partner_involution b] at this
    have hle := list_nodup_length_le hnd_lo hsub
    simpa only [List.length_map, List.length_cons, List.length_nil, Nat.zero_add] using hle
  exact ⟨hUx0, by change S.length + (2 * m - 2 * t - 1) + hx ≤ m + 1; omega⟩

private theorem per_vertex_cross_din_all_6E {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (C : List (Fin (2 * m))) (hC_nd : C.Nodup)
    (hC_V1 : ∀ y ∈ C, y.val < 2 * t)
    (hC_m1 : ∀ y ∈ C, m1Partner y ∈ C)
    (hC_cl : ∀ y ∈ C, ∀ w : Fin (2 * m), w.val < 2 * t →
      P'.rank y w ≤ m - 1 ∧ P'.rank w y ≤ m - 1 → w ∈ C)
    (x : Fin (2 * m)) (hxC : x ∈ C) :
    let htV : 2 * t ≤ 2 * m := by omega
    let V1 := v1List5 t htV
    let U0 := u0List5 (m := m) t
    let hx := (C.filter (fun y =>
      decide (y ≠ x ∧ y ≠ m1Partner x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length
    let din := (V1.filter (fun w => decide (w ∉ C ∧ P'.rank w x ≤ m - 1))).length
    let Ux := (U0.filter (fun u => decide (P'.rank x u ≤ m - 1))).length
    din + (2 * m - 2 * t - 1) + hx + Ux ≤ m + 2 := by
  intro htV V1 U0 hx din Ux
  by_cases hhx : 1 ≤ hx
  · have hge1 := per_vertex_cross_din_hx_ge1_6E hm ht P' hno hM1 hUH hpiv hCaseIb
      C hC_nd hC_V1 hC_m1 hC_cl x hxC hhx
    change Ux = 0 ∧ din + (2 * m - 2 * t - 1) + hx ≤ m + 1 at hge1
    omega
  · have hhx0 : hx = 0 := by omega
    have hx_lt : x.val < 2 * t := hC_V1 x hxC
    have hV1_nd : V1.Nodup := by
      dsimp only [V1, v1List5]
      apply nodup_map_inj_on _ (List.nodup_finRange (2 * t))
      intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
    have hV1_mem : ∀ w : Fin (2 * m), w ∈ V1 ↔ w.val < 2 * t := by
      intro w; dsimp only [V1, v1List5]; constructor
      · intro hw; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact i.isLt
      · intro hw; exact List.mem_map.mpr ⟨⟨w.val, hw⟩, List.mem_finRange _, Fin.ext rfl⟩
    have hU0_nd : U0.Nodup := (List.nodup_finRange (2 * m)).filter _
    have hU0_mem : ∀ u : Fin (2 * m), u ∈ U0 ↔ 2 * t ≤ u.val ∧ u.val < 2 * m - 1 := fun u => by
      simp [U0, u0List5, List.mem_finRange]
    have hU0_len : U0.length = 2 * m - 2 * t - 1 := by
      have heq : U0.length = ((List.finRange (2 * m - 2 * t - 1)).map
          (fun i => (⟨2 * t + i.val, by omega⟩ : Fin (2 * m)))).length := by
        apply nodup_length_eq_of_mem_iff6E hU0_nd
        · apply nodup_map_inj_on _ (List.nodup_finRange _)
          intro a _ b _ hab; have hval := congrArg Fin.val hab; simp at hval; exact Fin.ext (by omega)
        · intro u; rw [hU0_mem, List.mem_map]; constructor
          · intro ⟨h1, h2⟩; refine ⟨⟨u.val - 2 * t, by omega⟩, List.mem_finRange _, Fin.ext (by simp; omega)⟩
          · rintro ⟨i, _, rfl⟩; simp; omega
      simpa using heq
    let mx := m1Partner x
    have hmx_lt : mx.val < 2 * t := m1Partner_lt hx_lt
    have hmx_ne : mx ≠ x := m1Partner_ne_self6B x
    have hmx_ranks := m1Partner_pair_ranks6B htV P' hM1 hx_lt
    have hno_xz := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb x hx_lt
    have hmx_pos : 1 ≤ P'.rank x mx := (P'.valid.2.1 x mx hmx_ne).1
    obtain ⟨f, hf_prop, hf_inj, hf_surj⟩ :=
      caseIb_rank1_bijection5 hm ht P' hno hM1 hUH hpiv hCaseIb
    have hU0_lo_rank : ∀ u ∈ U0, P'.rank x u < P'.rank x mx + (m - 1) → P'.rank mx u = m := by
      intro u hu hlt
      have hu_i := (hU0_mem u).mp hu
      have hmx_r1 : P'.rank x mx ≤ m - 1 := hmx_ranks.1
      have hxu_bd : P'.rank x u ≤ 2 * m - 2 := by omega
      have hne_umx : mx ≠ u := fun h => by rw [h] at hmx_lt; omega
      have hpos := (P'.valid.2.1 u mx hne_umx).1
      have hne_mxz : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ mx := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hmxz := (P'.valid.2.1 mx ⟨2 * m - 1, by omega⟩ hne_mxz).2
      have hblk : P'.rank u mx + (m - 1) ≤ P'.rank u x ∧
          P'.rank mx u + (m - 1) ≤ P'.rank mx ⟨2 * m - 1, by omega⟩ := by
        apply Classical.byContradiction
        intro hnot
        apply hno
        refine admitsKStable_of_zeroAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb f hf_prop
          hf_inj hf_surj u hu_i.1 hu_i.2 (x, mx) []
          (fun p hp => by rw [List.mem_singleton.mp hp]; exact ⟨hx_lt, rfl⟩)
          (by simp [pairsVerts, hmx_ne.symm])
          (fun ab hab => by simp [internalBridges] at hab)
          hxu_bd ?_ ?_ ?_
        · rintro ⟨h1, h2⟩; simp only [lastW] at h1 h2; exact hnot ⟨h1, h2⟩
        · rintro ⟨h1, _⟩; dsimp only at h1; omega
        · rintro ⟨h1, _⟩; simp only [lastW] at h1; omega
      have hne_ux : x ≠ u := fun h => by rw [h] at hx_lt; omega
      have hx_nz : x ≠ ⟨2 * m - 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hne_r : P'.rank u x ≠ P'.rank u ⟨2 * m - 1, by omega⟩ := fun h =>
        hx_nz (P'.valid.2.2 u x _ h)
      have hrz := hCaseIb u hu_i.1 hu_i.2
      have hle_ux := (P'.valid.2.1 u x hne_ux).2
      have humx : P'.rank u mx ≤ m - 1 := by omega
      have hmxu_ge : m ≤ P'.rank mx u := by
        apply Classical.byContradiction
        intro hlt2
        exact hpiv u mx hu_i.1 hmx_lt ⟨humx, by omega⟩
      omega
    let U0_lo := U0.filter (fun u => decide (P'.rank x u < P'.rank x mx + (m - 1)))
    let U0_hi := U0.filter (fun u => decide (P'.rank x mx + (m - 1) ≤ P'.rank x u))
    have hU0_split : U0.length = U0_lo.length + U0_hi.length := by
      have hp : ∀ xs : List (Fin (2 * m)),
          xs.length = (xs.filter (fun u => decide (P'.rank x u < P'.rank x mx + (m - 1)))).length +
            (xs.filter (fun u => decide (P'.rank x mx + (m - 1) ≤ P'.rank x u))).length := by
        intro xs; induction xs with
        | nil => simp
        | cons a as ih =>
          by_cases h : P'.rank x a < P'.rank x mx + (m - 1)
          · have ht1 : decide (P'.rank x a < P'.rank x mx + (m - 1)) = true := decide_eq_true_eq.mpr h
            have hf1 : decide (P'.rank x mx + (m - 1) ≤ P'.rank x a) = false := by
              cases h2 : decide (P'.rank x mx + (m - 1) ≤ P'.rank x a)
              · rfl
              · have := decide_eq_true_eq.mp h2; omega
            simp [ht1, hf1, ih]; omega
          · have hf1 : decide (P'.rank x a < P'.rank x mx + (m - 1)) = false := by
              cases h2 : decide (P'.rank x a < P'.rank x mx + (m - 1))
              · rfl
              · exact absurd (decide_eq_true_eq.mp h2) h
            have ht1 : decide (P'.rank x mx + (m - 1) ≤ P'.rank x a) = true :=
              decide_eq_true_eq.mpr (by omega)
            simp [ht1, hf1, ih]; omega
      exact hp U0
    have hU0_lo_bd : U0_lo.length ≤ 1 := by
      have hsub : ∀ r ∈ U0_lo.map (fun u => P'.rank mx u), r ∈ [m] := by
        intro r hr
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
        have hu' := List.mem_filter.mp hu
        exact List.mem_singleton.mpr (hU0_lo_rank u hu'.1 (decide_eq_true_eq.mp hu'.2))
      have hnd_lo : (U0_lo.map (fun u => P'.rank mx u)).Nodup := by
        apply nodup_map_inj_on _ (hU0_nd.filter _)
        intro a _ b _ hab; exact P'.valid.2.2 mx a b hab
      have hle := list_nodup_length_le hnd_lo hsub
      simpa using hle
    let S := V1.filter (fun w => decide (w ∉ C ∧ P'.rank w x ≤ m - 1))
    let S_hi := S.filter (fun w => decide (P'.rank x mx + (m - 1) ≤ P'.rank x w))
    let S_lo := S.filter (fun w => decide (P'.rank x w < P'.rank x mx + (m - 1)))
    have hS_split : S.length = S_hi.length + S_lo.length := by
      have hp : ∀ xs : List (Fin (2 * m)),
          xs.length = (xs.filter (fun w => decide (P'.rank x mx + (m - 1) ≤ P'.rank x w))).length +
            (xs.filter (fun w => decide (P'.rank x w < P'.rank x mx + (m - 1)))).length := by
        intro xs; induction xs with
        | nil => simp
        | cons a as ih =>
          by_cases h : P'.rank x mx + (m - 1) ≤ P'.rank x a
          · have ht1 : decide (P'.rank x mx + (m - 1) ≤ P'.rank x a) = true := decide_eq_true_eq.mpr h
            have hf1 : decide (P'.rank x a < P'.rank x mx + (m - 1)) = false := by
              cases h2 : decide (P'.rank x a < P'.rank x mx + (m - 1))
              · rfl
              · have := decide_eq_true_eq.mp h2; omega
            simp [ht1, hf1, ih]; omega
          · have hf1 : decide (P'.rank x mx + (m - 1) ≤ P'.rank x a) = false := by
              cases h2 : decide (P'.rank x mx + (m - 1) ≤ P'.rank x a)
              · rfl
              · exact absurd (decide_eq_true_eq.mp h2) h
            have ht1 : decide (P'.rank x a < P'.rank x mx + (m - 1)) = true :=
              decide_eq_true_eq.mpr (by omega)
            simp [ht1, hf1, ih]; omega
      exact hp S
    have hhi_bd : U0_hi.length + S_hi.length ≤ m := by
      have hnd_us : (U0_hi ++ S_hi).Nodup := by
        rw [List.nodup_append]
        refine ⟨hU0_nd.filter _, (hV1_nd.filter _).filter _, fun u hu w hw heq => ?_⟩
        subst heq
        have hu_lt := (hU0_mem u).mp (List.mem_filter.mp hu).1
        have hw_lt := (hV1_mem u).mp (List.mem_filter.mp (List.mem_filter.mp hw).1).1
        omega
      have hx_nmem_us : x ∉ U0_hi ++ S_hi := by
        intro hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · have := (hU0_mem x).mp (List.mem_filter.mp h1).1; omega
        · exact (decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_filter.mp h2).1).2).1 hxC
      have hbd := rank_interval_length_le6E P' x (U0_hi ++ S_hi) hnd_us hx_nmem_us
        (P'.rank x mx + (m - 1)) (2 * m - 1) (by
          intro q hq
          have hne : q ≠ x := fun h => hx_nmem_us (h ▸ hq)
          have hub := (P'.valid.2.1 x q hne).2
          rcases List.mem_append.mp hq with h1 | h2
          · exact ⟨decide_eq_true_eq.mp (List.mem_filter.mp h1).2, hub⟩
          · exact ⟨decide_eq_true_eq.mp (List.mem_filter.mp h2).2, hub⟩)
      rw [List.length_append] at hbd
      omega
    have hlo_map_m : ∀ w1 ∈ S_lo, P'.rank mx (m1Partner w1) = m := by
      intro w1 hw1
      have hw1_S := List.mem_filter.mp hw1
      have hw1_V1 := List.mem_filter.mp hw1_S.1
      have hw1_lt := (hV1_mem w1).mp hw1_V1.1
      have hw1_spec := decide_eq_true_eq.mp hw1_V1.2
      have hw1_lo := decide_eq_true_eq.mp hw1_S.2
      have hmw1_lt : (m1Partner w1).val < 2 * t := m1Partner_lt hw1_lt
      have hmw1_nC : m1Partner w1 ∉ C := fun hmem =>
        hw1_spec.1 (by have := hC_m1 _ hmem; rwa [m1Partner_involution w1] at this)
      have hmw1_w1 : m1Partner w1 ≠ w1 := m1Partner_ne_self6B w1
      have hw1_nx : w1 ≠ x := fun h => hw1_spec.1 (h ▸ hxC)
      have hw1_nmx : w1 ≠ mx := fun h => hw1_spec.1 (h ▸ hC_m1 x hxC)
      have hmw1_nx : m1Partner w1 ≠ x := fun h => hmw1_nC (h ▸ hxC)
      have hmw1_nmx : m1Partner w1 ≠ mx := fun h => hmw1_nC (h ▸ hC_m1 x hxC)
      have hx_w1_ge : m ≤ P'.rank x w1 := by
        apply Classical.byContradiction
        intro hlt
        exact hw1_spec.1 (hC_cl x hxC w1 hw1_lt ⟨by omega, hw1_spec.2⟩)
      have hx_mw1_ge : m ≤ P'.rank x (m1Partner w1) ∨ m ≤ P'.rank (m1Partner w1) x := by
        apply Classical.byContradiction
        intro hnot
        have h1 : P'.rank x (m1Partner w1) ≤ m - 1 := by omega
        have h2 : P'.rank (m1Partner w1) x ≤ m - 1 := by omega
        exact hmw1_nC (hC_cl x hxC (m1Partner w1) hmw1_lt ⟨h1, h2⟩)
      have hmx_mw1_ge : m ≤ P'.rank mx (m1Partner w1) ∨ m ≤ P'.rank (m1Partner w1) mx := by
        apply Classical.byContradiction
        intro hnot
        have h1 : P'.rank mx (m1Partner w1) ≤ m - 1 := by omega
        have h2 : P'.rank (m1Partner w1) mx ≤ m - 1 := by omega
        exact hmw1_nC (hC_cl mx (hC_m1 x hxC) (m1Partner w1) hmw1_lt ⟨h1, h2⟩)
      -- Pick u0 in U0 avoiding the <=1 rank-(2m-1) of m1Partner w1 and <=1 rank-m of mx (since s >= 3)
      let U0_good := U0.filter (fun u =>
        decide (P'.rank (m1Partner w1) u ≤ 2 * m - 2 ∧ P'.rank mx u ≠ m))
      have hgood_ne : U0_good ≠ [] := by
        intro hnil
        let F1 := U0.filter (fun u => decide (P'.rank (m1Partner w1) u = 2 * m - 1))
        let F2 := U0.filter (fun u => decide (P'.rank mx u = m))
        have hF1_le : F1.length ≤ 1 := by
          have hsub : ∀ r ∈ F1.map (fun u => P'.rank (m1Partner w1) u), r ∈ [2 * m - 1] := by
            intro r hr; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
            exact List.mem_singleton.mpr (decide_eq_true_eq.mp (List.mem_filter.mp hu).2)
          have hnd : (F1.map (fun u => P'.rank (m1Partner w1) u)).Nodup := by
            apply nodup_map_inj_on _ (hU0_nd.filter _)
            intro a _ b _ hab; exact P'.valid.2.2 (m1Partner w1) a b hab
          simpa using list_nodup_length_le hnd hsub
        have hF2_le : F2.length ≤ 1 := by
          have hsub : ∀ r ∈ F2.map (fun u => P'.rank mx u), r ∈ [m] := by
            intro r hr; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
            exact List.mem_singleton.mpr (decide_eq_true_eq.mp (List.mem_filter.mp hu).2)
          have hnd : (F2.map (fun u => P'.rank mx u)).Nodup := by
            apply nodup_map_inj_on _ (hU0_nd.filter _)
            intro a _ b _ hab; exact P'.valid.2.2 mx a b hab
          simpa using list_nodup_length_le hnd hsub
        have hsub : ∀ u ∈ U0, u ∈ F1 ++ F2 := by
          intro u hu
          have hnot_good : ¬ (P'.rank (m1Partner w1) u ≤ 2 * m - 2 ∧ P'.rank mx u ≠ m) := by
            intro hg
            have hmem : u ∈ U0_good := List.mem_filter.mpr ⟨hu, decide_eq_true_eq.mpr hg⟩
            rw [hnil] at hmem; cases hmem
          have hu_i := (hU0_mem u).mp hu
          have hne_uw : u ≠ m1Partner w1 := fun h => by rw [h] at hu_i; omega
          have hbd := (P'.valid.2.1 (m1Partner w1) u hne_uw).2
          by_cases h1 : P'.rank (m1Partner w1) u = 2 * m - 1
          · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hu, decide_eq_true_eq.mpr h1⟩)
          · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu, decide_eq_true_eq.mpr (by omega)⟩)
        have hle := list_nodup_length_le hU0_nd hsub
        rw [List.length_append, hU0_len] at hle
        omega
      obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil U0_good hgood_ne
      have hu0_U0 := (List.mem_filter.mp hu0).1
      have hu0_i := (hU0_mem u0).mp hu0_U0
      have hu0_sp := decide_eq_true_eq.mp (List.mem_filter.mp hu0).2
      have hmx_r1 : P'.rank x mx ≤ m - 1 := hmx_ranks.1
      have hx_w1_bd : P'.rank x w1 ≤ 2 * m - 2 := by omega
      have hmw1_z := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb (m1Partner w1) hmw1_lt
      have hblk : P'.rank (m1Partner w1) mx + (m - 1) ≤ P'.rank (m1Partner w1) u0 ∧
          P'.rank mx (m1Partner w1) + (m - 1) ≤ P'.rank mx ⟨2 * m - 1, by omega⟩ := by
        apply Classical.byContradiction
        intro hnot
        apply hno
        refine admitsKStable_of_oneAsym_altPath_multicycle hm ht P' hM1 hpiv hCaseIb f hf_prop
          hf_inj hf_surj u0 hu0_i.1 hu0_i.2 (m1Partner w1, w1) [(x, mx)]
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨hmw1_lt, (m1Partner_involution w1).symm⟩
            · rw [List.mem_singleton.mp hp']; exact ⟨hx_lt, rfl⟩)
          (by
            simp only [pairsVerts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              not_or, not_false_eq_true, and_true, List.nodup_nil]
            exact ⟨⟨hmw1_w1, hmw1_nx, hmw1_nmx⟩, ⟨hw1_nx, hw1_nmx⟩, hmx_ne.symm⟩)
          (some (x, w1))
          (fun q p hqp => by
            cases hqp
            exact Or.inr (by simp [internalBridges]))
          (fun q p hqp => by cases hqp; exact hx_w1_bd)
          (fun ab hab => by
            simp only [internalBridges, List.mem_singleton] at hab
            subst hab
            exact Or.inr ⟨x, w1, rfl, Or.inr ⟨rfl, rfl, hw1_spec.2⟩⟩)
          hu0_sp.1 ?_ ?_ ?_ ?_
        · rintro ⟨h1, h2⟩
          simp only [lastW] at h1 h2
          have hne_uw : m1Partner w1 ≠ u0 := fun h => by rw [h] at hmw1_lt; omega
          have hw_nz : m1Partner w1 ≠ ⟨2 * m - 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          have hne_r : P'.rank u0 (m1Partner w1) ≠ P'.rank u0 ⟨2 * m - 1, by omega⟩ := fun h =>
            hw_nz (P'.valid.2.2 u0 (m1Partner w1) _ h)
          have hrz := hCaseIb u0 hu0_i.1 hu0_i.2
          have hle_u := (P'.valid.2.1 u0 (m1Partner w1) hne_uw).2
          have huw_le2 : P'.rank u0 (m1Partner w1) ≤ 2 * m - 2 :=
            Nat.le_pred_of_lt (Nat.lt_of_le_of_ne hle_u (fun h => hne_r (h.trans hrz.symm)))
          have hne_mxz : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ mx := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          have hmxz := (P'.valid.2.1 mx ⟨2 * m - 1, by omega⟩ hne_mxz).2
          have hmx_u0_le : P'.rank mx u0 ≤ m := le_m_of_add_le_2m1_6E hmxz h2
          have humx_le : P'.rank u0 mx ≤ m - 1 := le_m1_of_add_le_2m2_6E hm huw_le2 h1
          have hmx_u0_ge : m ≤ P'.rank mx u0 := by
            apply Classical.byContradiction
            intro hlt2
            exact hpiv u0 mx hu0_i.1 hmx_lt ⟨humx_le, Nat.le_pred_of_lt (Nat.lt_of_not_le hlt2)⟩
          exact hu0_sp.2 (Nat.le_antisymm hmx_u0_le hmx_u0_ge)
        · rintro ⟨h1, _⟩
          dsimp only at h1
          exact absurd (Nat.le_trans (Nat.add_le_add_right hmw1_z (m - 1)) h1)
            (add_m_not_le_2m2_6E hm hu0_sp.1)
        · rintro ⟨h1, h2⟩; simp only [lastW] at h1 h2; exact hnot ⟨h1, h2⟩
        · intro q p hqp
          cases hqp
          refine ⟨?_, ?_, ?_, ?_⟩
          · rintro ⟨_, h2⟩
            exact hu0_sp.2 (hU0_lo_rank u0 hu0_U0 (lt_add_of_add_le_lt_6E h2 hw1_lo))
          · rintro ⟨h1, h2⟩
            have h1_le : P'.rank x (m1Partner w1) ≤ m - 1 :=
              le_m1_of_add_lt_add_6E hm hmx_r1 (Nat.lt_of_le_of_lt h2 hw1_lo)
            have h2_le : P'.rank (m1Partner w1) x ≤ m - 1 :=
              le_m1_of_add_le_2m2_6E hm hu0_sp.1 h1
            rcases hx_mw1_ge with hge | hge
            · exact not_le_and_ge_6E hm h1_le hge
            · exact not_le_and_ge_6E hm h2_le hge
          · rintro ⟨h1, _⟩
            simp only [lastW] at h1
            exact absurd h1 (Nat.not_le_of_gt hw1_lo)
          · rintro ⟨h1, _⟩
            exact absurd (Nat.le_trans (Nat.add_le_add_right hno_xz (m - 1)) h1)
              (add_m_not_le_2m2_6E hm hx_w1_bd)
      have hne_mxz : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ mx := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hmxz := (P'.valid.2.1 mx ⟨2 * m - 1, by omega⟩ hne_mxz).2
      have h1_le : P'.rank (m1Partner w1) mx ≤ m - 1 :=
        le_m1_of_add_le_2m2_6E hm hu0_sp.1 hblk.1
      have h2_le : P'.rank mx (m1Partner w1) ≤ m :=
        le_m_of_add_le_2m1_6E hmxz hblk.2
      rcases hmx_mw1_ge with hge | hge
      · exact Nat.le_antisymm h2_le hge
      · exact absurd (not_le_and_ge_6E hm h1_le hge) False.elim
    have hUx_lo : Ux ≤ 1 ∧ (1 ≤ Ux → S_lo.length = 0) := by
      let Fux := U0.filter (fun u => decide (P'.rank x u ≤ m - 1))
      have hFux_sub : ∀ u ∈ Fux, P'.rank mx u = m := by
        intro u hu
        have hu' := List.mem_filter.mp hu
        have hxu := decide_eq_true_eq.mp hu'.2
        exact hU0_lo_rank u hu'.1 (by omega)
      have hUx1 : Ux ≤ 1 := by
        have hsub : ∀ r ∈ Fux.map (fun u => P'.rank mx u), r ∈ [m] := by
          intro r hr; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
          exact List.mem_singleton.mpr (hFux_sub u hu)
        have hnd : (Fux.map (fun u => P'.rank mx u)).Nodup := by
          apply nodup_map_inj_on _ (hU0_nd.filter _)
          intro a _ b _ hab; exact P'.valid.2.2 mx a b hab
        simpa using list_nodup_length_le hnd hsub
      refine ⟨hUx1, fun h1 => ?_⟩
      have hne_nil : Fux ≠ [] := fun h => by
        have : Ux = 0 := by change Fux.length = 0; rw [h]; simp
        omega
      obtain ⟨ux, hux⟩ := List.exists_mem_of_ne_nil Fux hne_nil
      have hux_m := hFux_sub ux hux
      have hux_i := (hU0_mem ux).mp (List.mem_filter.mp hux).1
      have hSlo_nil : S_lo = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro w1 hw1
        have hw1_m := hlo_map_m w1 hw1
        have hw1_lt := (hV1_mem w1).mp (List.mem_filter.mp (List.mem_filter.mp hw1).1).1
        have hmw1_lt := m1Partner_lt hw1_lt
        have heq := P'.valid.2.2 mx (m1Partner w1) ux (hw1_m.trans hux_m.symm)
        rw [heq] at hmw1_lt; omega
      rw [hSlo_nil]; simp
    have hSlo_bd : S_lo.length ≤ 1 := by
      have hsub : ∀ r ∈ S_lo.map (fun w1 => P'.rank mx (m1Partner w1)), r ∈ [m] := by
        intro r hr; obtain ⟨w1, hw1, rfl⟩ := List.mem_map.mp hr
        exact List.mem_singleton.mpr (hlo_map_m w1 hw1)
      have hnd : (S_lo.map (fun w1 => P'.rank mx (m1Partner w1))).Nodup := by
        apply nodup_map_inj_on _ ((hV1_nd.filter _).filter _)
        intro a _ b _ hab
        have h1 := P'.valid.2.2 mx _ _ hab
        have := congrArg m1Partner h1
        rwa [m1Partner_involution a, m1Partner_involution b] at this
      simpa using list_nodup_length_le hnd hsub
    change S.length + (2 * m - 2 * t - 1) + hx + Ux ≤ m + 2
    by_cases hUx_ge1 : 1 ≤ Ux
    · have h0 := hUx_lo.2 hUx_ge1
      omega
    · omega

/-- **Breakthrough 6B-3 (`even_cross_din_bound`)**:
    In any Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    with the `H_{m-1}[V₁]` component partition `Cs` from `even_comp_reach_sum_bound`:
    1. Every `C ∈ Cs`, `x ∈ C` satisfies `din_cross C x + (2 * m - 2 * t - 1) + hx x + Ux x ≤ m + 2`
       (and `Ux x = 0 ∧ din_cross C x + (2 * m - 2 * t - 1) + hx x ≤ m + 1` whenever `1 ≤ hx x`).
    2. Global cross-component double-count:
       **`2 * e_H + 4 * t * (2 * m - 2 * t - 1) ≤ (Cs.map (fun C => C.length * C.length)).sum + 12 * t`**. -/
theorem even_cross_din_bound {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1) :
    let htV : 2 * t ≤ 2 * m := by omega
    let V1 := v1List5 t htV
    let eH := (V1.map (fun a => (V1.filter (fun b =>
      decide (a.val < b.val) &&
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length)).sum
    ∃ Cs : List (List (Fin (2 * m))),
      (Cs.map (fun C => C.length * C.length)).sum + 2 * (2 * m - 2 * t - 1) * (m - 2) ≤
        4 * t * (m + 1) ∧
      2 * eH + 4 * t * (2 * m - 2 * t - 1) ≤
        (Cs.map (fun C => C.length * C.length)).sum + 12 * t := by
  intro htV V1 eH
  obtain ⟨Cs, hCs_spec, hflat_nd, hflat_mem, hcomp_bd⟩ :=
    even_comp_reach_sum_bound hm ht P' hno hM1 hUH hpiv hCaseIb
  dsimp only at hCs_spec hcomp_bd
  let U0 := u0List5 (m := m) t
  have hV1_nd : V1.Nodup := by
    dsimp only [V1, v1List5]
    apply nodup_map_inj_on _ (List.nodup_finRange (2 * t))
    intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
  have hV1_mem : ∀ w : Fin (2 * m), w ∈ V1 ↔ w.val < 2 * t := by
    intro w; dsimp only [V1, v1List5]; constructor
    · intro hw; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact i.isLt
    · intro hw; exact List.mem_map.mpr ⟨⟨w.val, hw⟩, List.mem_finRange _, Fin.ext rfl⟩
  have hV1_len : V1.length = 2 * t := by simp [V1, v1List5]
  have hU0_mem : ∀ u : Fin (2 * m), u ∈ U0 ↔ 2 * t ≤ u.val ∧ u.val < 2 * m - 1 := fun u => by
    simp [U0, u0List5, List.mem_finRange]
  let hxV (x : Fin (2 * m)) := (V1.filter (fun y =>
    decide (y ≠ x ∧ y ≠ m1Partner x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length
  let Ux (x : Fin (2 * m)) := (U0.filter (fun u => decide (P'.rank x u ≤ m - 1))).length
  let din_C (C : List (Fin (2 * m))) (x : Fin (2 * m)) :=
    (V1.filter (fun w => decide (w ∉ C ∧ P'.rank w x ≤ m - 1))).length
  let dout_C (C : List (Fin (2 * m))) (w : Fin (2 * m)) :=
    (V1.filter (fun x => decide (x ∉ C ∧ P'.rank w x ≤ m - 1))).length
  let dout_inC (C : List (Fin (2 * m))) (w : Fin (2 * m)) :=
    (C.filter (fun x => decide (x ≠ w ∧ x ≠ m1Partner w ∧ P'.rank w x ≤ m - 1 ∧ m ≤ P'.rank x w))).length
  -- 1. Permutation helper: sum over Cs of sum over C equals sum over V1
  have hperm_sum : ∀ (g : Fin (2 * m) → Nat),
      (Cs.map (fun C => (C.map g).sum)).sum = (V1.map g).sum := by
    intro g
    have hsum_fl : ∀ (Ls : List (List (Fin (2 * m)))),
        (Ls.map (fun C => (C.map g).sum)).sum = (Ls.flatten.map g).sum := by
      intro Ls; induction Ls with
      | nil => simp
      | cons l ls ih => simp [List.flatten_cons, List.map_append, List.sum_append, ih]
    rw [hsum_fl Cs]
    have heq_perm : ∀ (l1 l2 : List (Fin (2 * m))), l1.Nodup → l2.Nodup →
        (∀ x, x ∈ l1 ↔ x ∈ l2) → (l1.map g).sum = (l2.map g).sum := by
      intro l1 l2 h1 h2 hiff
      induction l1 generalizing l2 with
      | nil =>
        have hl2 : l2 = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by simpa using (hiff x).mpr hx)
        subst hl2; simp
      | cons a as ih =>
        have hnd := List.nodup_cons.mp h1
        have ha2 : a ∈ l2 := (hiff a).mp List.mem_cons_self
        have h_er : (l2.erase a).Nodup := h2.erase a
        have hiff' : ∀ x, x ∈ as ↔ x ∈ l2.erase a := fun x => by
          rw [List.Nodup.mem_erase_iff h2]; constructor
          · intro hx; exact ⟨fun heq => hnd.1 (heq ▸ hx), (hiff x).mp (List.mem_cons_of_mem _ hx)⟩
          · rintro ⟨hne, hx2⟩
            rcases List.mem_cons.mp ((hiff x).mpr hx2) with rfl | hx'
            · exact absurd rfl hne
            · exact hx'
        have ih' := ih (l2.erase a) hnd.2 h_er hiff'
        have hsum_er : g a + ((l2.erase a).map g).sum = (l2.map g).sum := by
          clear h1 hiff hiff' ih ih'
          induction l2 with
          | nil => simp at ha2
          | cons y ys ihy =>
            by_cases hya : y = a
            · subst hya; simp [List.erase_cons_head]
            · have ha' : a ∈ ys := (List.mem_cons.mp ha2).resolve_left (fun h => hya h.symm)
              have h_er' : (y :: ys).erase a = y :: ys.erase a := by
                rw [List.erase_cons]; simp [beq_eq_false_iff_ne.mpr hya]
              rw [h_er']; simp only [List.map_cons, List.sum_cons]
              have h_ys := ihy h2.of_cons ha' (h2.of_cons.erase a)
              rw [Nat.add_left_comm, h_ys]
        simp only [List.map_cons, List.sum_cons, ih', hsum_er]
    exact heq_perm Cs.flatten V1 hflat_nd hV1_nd hflat_mem
  -- 2. For C ∈ Cs, x ∈ C: hx_C(x) = hxV x
  have hhx_eq : ∀ C ∈ Cs, ∀ x ∈ C,
      (C.filter (fun y => decide (y ≠ x ∧ y ≠ m1Partner x ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))).length =
        hxV x := by
    intro C hC x hx
    have hCi := hCs_spec C hC
    apply nodup_length_eq_of_mem_iff6E (hCi.2.1.filter _) (hV1_nd.filter _)
    intro y
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hyC, hy_sp⟩; exact ⟨hCi.2.2.1 y hyC, hy_sp⟩
    · rintro ⟨hyV1, hy_sp⟩; exact ⟨hCi.2.2.2.2.1 x hx y hyV1 hy_sp.2.2, hy_sp⟩
  -- 3. Sum of per-vertex cross din bounds
  have hsum_din_ub : (Cs.map (fun C => (C.map (din_C C)).sum)).sum +
      2 * t * (2 * m - 2 * t - 1) + (V1.map hxV).sum + (V1.map Ux).sum ≤
      2 * t * (m + 2) := by
    have hper_C : ∀ C ∈ Cs,
        (C.map (din_C C)).sum + C.length * (2 * m - 2 * t - 1) + (C.map hxV).sum + (C.map Ux).sum ≤
          C.length * (m + 2) := by
      intro C hC
      have hCi := hCs_spec C hC
      have hpt : ∀ x ∈ C, din_C C x + (2 * m - 2 * t - 1) + hxV x + Ux x ≤ m + 2 := by
        intro x hx
        have hb := per_vertex_cross_din_all_6E hm ht P' hno hM1 hUH hpiv hCaseIb
          C hCi.2.1 (fun y hy => (hV1_mem y).mp (hCi.2.2.1 y hy)) hCi.2.2.2.1
          (fun y hy w hw hr => hCi.2.2.2.2.1 y hy w ((hV1_mem w).mpr hw) hr) x hx
        dsimp only at hb
        rw [hhx_eq C hC x hx] at hb
        exact hb
      have hsum_pt := sum_map_le_of_le6E C _ _ hpt
      have hconst : ∀ (l : List (Fin (2 * m))) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
        intro l c; induction l with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [sum_map_add6E, sum_map_add6E, sum_map_add6E, hconst, hconst] at hsum_pt
      exact hsum_pt
    have hsum_all := sum_map_le_of_le6E Cs _ _ hper_C
    have hcs_add : ∀ (Ls : List (List (Fin (2 * m)))) (c : Nat),
        (Ls.map (fun C => C.length * c)).sum = (Ls.map List.length).sum * c := by
      intro Ls c; induction Ls with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]
    have hcs_len : (Cs.map List.length).sum = 2 * t := by
      rw [← nodup_length_sum_flatten6E Cs]
      have heq := nodup_length_eq_of_mem_iff6E hflat_nd hV1_nd hflat_mem
      rw [heq, hV1_len]
    rw [sum_map_add6E, sum_map_add6E, sum_map_add6E, hcs_add, hcs_add, hcs_len,
      hperm_sum hxV, hperm_sum Ux] at hsum_all
    exact hsum_all
  -- 4. Double-count equality: sum din_C = sum dout_C
  have hdin_eq_dout : (Cs.map (fun C => (C.map (din_C C)).sum)).sum =
      (Cs.map (fun C => (C.map (dout_C C)).sum)).sum := by
    let sameComp (w x : Fin (2 * m)) : Bool := decide (∃ C ∈ Cs, w ∈ C ∧ x ∈ C)
    have hs1 : ∀ C ∈ Cs, ∀ x ∈ C,
        din_C C x = (V1.filter (fun w => decide (sameComp w x = false ∧ P'.rank w x ≤ m - 1))).length := by
      intro C hC x hx
      apply nodup_length_eq_of_mem_iff6E (hV1_nd.filter _) (hV1_nd.filter _)
      intro w
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨hwV1, hw_nC, hwx⟩
        refine ⟨hwV1, Bool.eq_false_iff.mpr fun hsame => ?_, hwx⟩
        obtain ⟨C', hC', hwC', hxC'⟩ := decide_eq_true_eq.mp hsame
        by_cases heq : C' = C
        · rw [heq] at hwC'; exact hw_nC hwC'
        · -- x ∈ C and x ∈ C' contradicts Cs.flatten.Nodup!
          have hdisj : ∀ (Ls : List (List (Fin (2 * m)))), Ls.flatten.Nodup →
              ∀ C1 ∈ Ls, ∀ C2 ∈ Ls, (∃ z, z ∈ C1 ∧ z ∈ C2) → C1 = C2 := by
            intro Ls hnd C1 h1 C2 h2 ⟨z, hz1, hz2⟩
            induction Ls with
            | nil => cases h1
            | cons L Ls ih =>
              rw [List.flatten_cons, List.nodup_append] at hnd
              rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
              · rfl
              · exact absurd (List.mem_flatten.mpr ⟨C2, h2', hz2⟩) (fun hf => hnd.2.2 z hz1 z hf rfl)
              · exact absurd (List.mem_flatten.mpr ⟨C1, h1', hz1⟩) (fun hf => hnd.2.2 z hz2 z hf rfl)
              · exact ih hnd.2.1 h1' h2'
          exact heq (hdisj Cs hflat_nd C' hC' C hC ⟨x, hxC', hx⟩)
      · rintro ⟨hwV1, hw_ns, hwx⟩
        refine ⟨hwV1, fun hwC => Bool.eq_false_iff.mp hw_ns (decide_eq_true_eq.mpr ⟨C, hC, hwC, hx⟩), hwx⟩
    have hs2 : ∀ C ∈ Cs, ∀ w ∈ C,
        dout_C C w = (V1.filter (fun x => decide (sameComp w x = false ∧ P'.rank w x ≤ m - 1))).length := by
      intro C hC w hw
      apply nodup_length_eq_of_mem_iff6E (hV1_nd.filter _) (hV1_nd.filter _)
      intro x
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨hxV1, hx_nC, hwx⟩
        refine ⟨hxV1, Bool.eq_false_iff.mpr fun hsame => ?_, hwx⟩
        obtain ⟨C', hC', hwC', hxC'⟩ := decide_eq_true_eq.mp hsame
        by_cases heq : C' = C
        · rw [heq] at hxC'; exact hx_nC hxC'
        · have hdisj : ∀ (Ls : List (List (Fin (2 * m)))), Ls.flatten.Nodup →
              ∀ C1 ∈ Ls, ∀ C2 ∈ Ls, (∃ z, z ∈ C1 ∧ z ∈ C2) → C1 = C2 := by
            intro Ls hnd C1 h1 C2 h2 ⟨z, hz1, hz2⟩
            induction Ls with
            | nil => cases h1
            | cons L Ls ih =>
              rw [List.flatten_cons, List.nodup_append] at hnd
              rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
              · rfl
              · exact absurd (List.mem_flatten.mpr ⟨C2, h2', hz2⟩) (fun hf => hnd.2.2 z hz1 z hf rfl)
              · exact absurd (List.mem_flatten.mpr ⟨C1, h1', hz1⟩) (fun hf => hnd.2.2 z hz2 z hf rfl)
              · exact ih hnd.2.1 h1' h2'
          exact heq (hdisj Cs hflat_nd C' hC' C hC ⟨w, hwC', hw⟩)
      · rintro ⟨hxV1, hx_ns, hwx⟩
        refine ⟨hxV1, fun hxC => Bool.eq_false_iff.mp hx_ns (decide_eq_true_eq.mpr ⟨C, hC, hw, hxC⟩), hwx⟩
    have hL : (Cs.map (fun C => (C.map (din_C C)).sum)).sum =
        (Cs.map (fun C => (C.map (fun x =>
          (V1.filter (fun w => decide (sameComp w x = false ∧ P'.rank w x ≤ m - 1))).length)).sum)).sum := by
      congr 1; apply List.map_congr_left; intro C hC
      congr 1; exact List.map_congr_left (hs1 C hC)
    have hR : (Cs.map (fun C => (C.map (dout_C C)).sum)).sum =
        (Cs.map (fun C => (C.map (fun w =>
          (V1.filter (fun x => decide (sameComp w x = false ∧ P'.rank w x ≤ m - 1))).length)).sum)).sum := by
      congr 1; apply List.map_congr_left; intro C hC
      congr 1; exact List.map_congr_left (hs2 C hC)
    rw [hL, hR, hperm_sum _, hperm_sum _]
    exact sum_filter_swap6E V1 V1 (fun x w => decide (sameComp w x = false ∧ P'.rank w x ≤ m - 1))
  -- 5. Relate sum hxV = 2 * eH
  have hsum_hx_eq_2eH : (V1.map hxV).sum = 2 * eH := by
    let pH (a b : Fin (2 * m)) : Bool :=
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1)
    have hpH_symm : ∀ a b, pH a b = pH b a := by
      intro a b
      have h1 : (b ≠ m1Partner a) ↔ (a ≠ m1Partner b) := by
        constructor
        · intro h heq; apply h; rw [heq, m1Partner_involution b]
        · intro h heq; apply h; rw [heq, m1Partner_involution a]
      apply Bool.eq_iff_iff.mpr
      simp only [pH, decide_eq_true_eq]
      constructor
      · rintro ⟨hba, hm1, hr1, hr2⟩; exact ⟨hba.symm, h1.mp hm1, hr2, hr1⟩
      · rintro ⟨hab, hm1, hr1, hr2⟩; exact ⟨hab.symm, h1.mpr hm1, hr2, hr1⟩
    have hsplit : ∀ a b : Fin (2 * m),
        (if pH a b then 1 else 0) =
          (if decide (a.val < b.val) && pH a b then 1 else 0) +
          (if decide (b.val < a.val) && pH a b then 1 else 0) := by
      intro a b
      by_cases h : pH a b = true
      · by_cases hlt : a.val < b.val
        · have hf : decide (b.val < a.val) = false := decide_eq_false_iff_not.mpr (by omega)
          simp [h, decide_eq_true_eq.mpr hlt, hf]
        · by_cases hgt : b.val < a.val
          · have hf : decide (a.val < b.val) = false := decide_eq_false_iff_not.mpr (by omega)
            simp [h, decide_eq_true_eq.mpr hgt, hf]
          · have heq : a = b := Fin.ext (by omega)
            have hf : pH a b = false := decide_eq_false_iff_not.mpr (fun hd => hd.1 heq.symm)
            simp [hf] at h
      · have hf : pH a b = false := by cases hx : pH a b <;> simp_all
        simp [hf]
    have hsum_ind : ∀ (l : List (Fin (2 * m))) (q : Fin (2 * m) → Bool),
        (l.map (fun x => if q x then 1 else 0)).sum = (l.filter q).length := by
      intro l q; induction l with
      | nil => simp
      | cons y ys ih =>
        by_cases hy : q y = true
        · simp [hy, ih]; omega
        · have hf : q y = false := by cases h : q y <;> simp_all
          simp [hf, ih]
    have hV_split : (V1.map hxV).sum =
        eH + (V1.map (fun a => (V1.filter (fun b => decide (b.val < a.val) && pH a b)).length)).sum := by
      have h1 : ∀ a : Fin (2 * m), hxV a =
          (V1.filter (fun b => decide (a.val < b.val) && pH a b)).length +
          (V1.filter (fun b => decide (b.val < a.val) && pH a b)).length := by
        intro a
        change (V1.filter (fun b => pH a b)).length = _
        rw [← hsum_ind V1 (pH a), ← hsum_ind V1 (fun b => decide (a.val < b.val) && pH a b),
          ← hsum_ind V1 (fun b => decide (b.val < a.val) && pH a b)]
        rw [← sum_map_add6E]
        congr 1; apply List.map_congr_left; intro b _; exact hsplit a b
      rw [show (V1.map hxV).sum = (V1.map (fun a =>
          (V1.filter (fun b => decide (a.val < b.val) && pH a b)).length +
          (V1.filter (fun b => decide (b.val < a.val) && pH a b)).length)).sum by
        congr 1; exact List.map_congr_left (fun a _ => h1 a)]
      rw [sum_map_add6E]
    have hswap_eH : (V1.map (fun a => (V1.filter (fun b => decide (b.val < a.val) && pH a b)).length)).sum = eH := by
      rw [sum_filter_swap6E V1 V1 (fun a b => decide (b.val < a.val) && pH a b)]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      apply congrArg List.length
      apply List.filter_congr
      intro b _
      rw [hpH_symm b a]
    rw [hV_split, hswap_eH]
    omega
  -- 6. Out-degree inside C + cross C >= m - 2 - Ux(w) - hxV(w) for w ∈ C
  have hout_per_w : ∀ C ∈ Cs, ∀ w ∈ C,
      m - 2 ≤ dout_C C w + dout_inC C w + hxV w + Ux w := by
    intro C hC w hw
    have hCi := hCs_spec C hC
    have hw_lt := (hV1_mem w).mp (hCi.2.2.1 w hw)
    have hw_m1 := m1Partner_lt hw_lt
    have hw_m1_ne := m1Partner_ne_self6B w
    have hw_m1_r := m1Partner_pair_ranks6B htV P' hM1 hw_lt
    -- Total items ranked <= m - 1 by w is m - 1:
    let all_top := (List.finRange (2 * m)).filter (fun y => decide (y ≠ w ∧ P'.rank w y ≤ m - 1))
    have hall_len : all_top.length = m - 1 := by
      have hmap : (all_top.map (fun y => P'.rank w y)).Nodup := by
        apply nodup_map_inj_on _ ((List.nodup_finRange _).filter _)
        intro a _ b _ hab; exact P'.valid.2.2 w a b hab
      have heq : all_top.length = (List.range' 1 (m - 1)).length := by
        rw [← List.length_map (f := fun y => P'.rank w y)]
        apply nodup_length_eq_of_mem_iff6E hmap List.nodup_range'
        intro r; rw [List.mem_map, List.mem_range']; constructor
        · rintro ⟨y, hy, rfl⟩
          have hy' := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
          have hpos := (P'.valid.2.1 w y hy'.1).1
          exact ⟨P'.rank w y - 1, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩
          -- surjectivity of rank w
          have hex : ∃ y : Fin (2 * m), y ≠ w ∧ P'.rank w y = 1 + i := by
            let L := (List.finRange (2 * m)).filter (fun y => decide (y ≠ w))
            have hL_nd : L.Nodup := (List.nodup_finRange _).filter _
            have hL_len : L.length = 2 * m - 1 := by
              have he : (w :: L).length = (List.finRange (2 * m)).length := by
                apply nodup_length_eq_of_mem_iff6E
                · refine List.nodup_cons.mpr ⟨fun hm => ?_, hL_nd⟩
                  exact (decide_eq_true_eq.mp (List.mem_filter.mp hm).2) rfl
                · exact List.nodup_finRange _
                · intro y
                  simp only [List.mem_cons, L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
                  exact ⟨by rintro (rfl | _); trivial; trivial,
                    fun _ => by by_cases hy : y = w; exact Or.inl hy; exact Or.inr hy⟩
              simp only [List.length_cons, List.length_finRange] at he; omega
            have hL_map_nd : (L.map (fun y => P'.rank w y)).Nodup := by
              apply nodup_map_inj_on _ hL_nd
              intro a _ b _ hab; exact P'.valid.2.2 w a b hab
            have hL_sub : ∀ rk ∈ L.map (fun y => P'.rank w y), rk ∈ List.range' 1 (2 * m - 1) := by
              intro rk hrk; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hrk
              have hne := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
              have hbd := P'.valid.2.1 w y hne
              exact List.mem_range'.mpr ⟨P'.rank w y - 1, by omega, by omega⟩
            have heq_all : ∀ rk ∈ List.range' 1 (2 * m - 1), rk ∈ L.map (fun y => P'.rank w y) := by
              intro rk hrk; apply Classical.byContradiction; intro hnot
              have hsub' : ∀ rk' ∈ rk :: L.map (fun y => P'.rank w y), rk' ∈ List.range' 1 (2 * m - 1) := by
                intro rk' hrk'; rcases List.mem_cons.mp hrk' with rfl | hrk''
                · exact hrk
                · exact hL_sub rk' hrk''
              have hle := list_nodup_length_le (List.nodup_cons.mpr ⟨hnot, hL_map_nd⟩) hsub'
              simp only [List.length_cons, List.length_map, List.length_range', hL_len] at hle; omega
            obtain ⟨y, hyL, hry⟩ := List.mem_map.mp (heq_all (1 + i)
              (List.mem_range'.mpr ⟨i, by omega, by omega⟩))
            exact ⟨y, decide_eq_true_eq.mp (List.mem_filter.mp hyL).2, hry⟩
          obtain ⟨y, hne, hry⟩ := hex
          exact ⟨y, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true_eq.mpr ⟨hne, by omega⟩⟩, by omega⟩
      simpa using heq
    have hno_wz := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb w hw_lt
    let other := V1.filter (fun x => decide (x ≠ w ∧ x ≠ m1Partner w ∧ P'.rank w x ≤ m - 1))
    have htop_sub : ∀ y ∈ all_top, y ∈ m1Partner w :: (U0.filter (fun u => decide (P'.rank w u ≤ m - 1)) ++ other) := by
      intro y hy
      have hy' := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
      by_cases hy_V1 : y.val < 2 * t
      · by_cases hy_mw : y = m1Partner w
        · rw [hy_mw]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_filter.mpr
            ⟨(hV1_mem y).mpr hy_V1, decide_eq_true_eq.mpr ⟨hy'.1, hy_mw, hy'.2⟩⟩))
      · by_cases hyz : y.val = 2 * m - 1
        · exfalso; have hye : y = ⟨2 * m - 1, by omega⟩ := Fin.ext hyz
          rw [hye] at hy'; omega
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_filter.mpr
            ⟨(hU0_mem y).mpr ⟨by omega, by omega⟩, decide_eq_true_eq.mpr hy'.2⟩))
    have hle_all := list_nodup_length_le ((List.nodup_finRange _).filter _) htop_sub
    rw [List.length_cons, List.length_append, hall_len] at hle_all
    have hother_bd : other.length ≤ dout_C C w + dout_inC C w + hxV w := by
      have hsub : ∀ x ∈ other,
          x ∈ V1.filter (fun x => decide (x ∉ C ∧ P'.rank w x ≤ m - 1)) ++
            (C.filter (fun x => decide (x ≠ w ∧ x ≠ m1Partner w ∧ P'.rank w x ≤ m - 1 ∧ m ≤ P'.rank x w)) ++
             V1.filter (fun y => decide (y ≠ w ∧ y ≠ m1Partner w ∧ P'.rank w y ≤ m - 1 ∧ P'.rank y w ≤ m - 1))) := by
        intro x hx
        have hx1 := List.mem_filter.mp hx
        have hx2 := decide_eq_true_eq.mp hx1.2
        by_cases hxC : x ∈ C
        · apply List.mem_append_right
          by_cases hxw : P'.rank x w ≤ m - 1
          · exact List.mem_append_right _ (List.mem_filter.mpr
              ⟨hx1.1, decide_eq_true_eq.mpr ⟨hx2.1, hx2.2.1, hx2.2.2, hxw⟩⟩)
          · exact List.mem_append_left _ (List.mem_filter.mpr
              ⟨hxC, decide_eq_true_eq.mpr ⟨hx2.1, hx2.2.1, hx2.2.2, by omega⟩⟩)
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hx1.1, decide_eq_true_eq.mpr ⟨hxC, hx2.2.2⟩⟩)
      have hle := list_nodup_length_le (hV1_nd.filter _) hsub
      rw [List.length_append, List.length_append] at hle
      change other.length ≤ dout_C C w + (dout_inC C w + hxV w) at hle
      omega
    change Ux w + other.length + 1 ≥ m - 1 at hle_all
    omega
  -- 7. Within-C bound: 2 * sum dout_inC + sum hxV + 2 * |C| <= |C|^2
  have hinC_bd : ∀ C ∈ Cs,
      2 * (C.map (dout_inC C)).sum + (C.map hxV).sum + 2 * C.length ≤ C.length * C.length := by
    intro C hC
    have hCi := hCs_spec C hC
    let pOut (a b : Fin (2 * m)) : Bool :=
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ m ≤ P'.rank b a)
    let pH (a b : Fin (2 * m)) : Bool :=
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1)
    have hsum_ind : ∀ (l : List (Fin (2 * m))) (q : Fin (2 * m) → Bool),
        (l.map (fun x => if q x then 1 else 0)).sum = (l.filter q).length := by
      intro l q; induction l with
      | nil => simp
      | cons y ys ih =>
        by_cases hy : q y = true
        · simp [hy, ih]; omega
        · have hf : q y = false := by cases h : q y <;> simp_all
          simp [hf, ih]
    let pairWt (a b : Fin (2 * m)) : Nat :=
      (if pOut a b then 2 else 0) + (if pH a b then 1 else 0)
    have hpair_symm_bd : ∀ a b : Fin (2 * m), pairWt a b + pairWt b a ≤ 2 := by
      intro a b
      by_cases hab : b = a
      · have hp1 : pOut a b = false := decide_eq_false_iff_not.mpr (fun h => h.1 hab)
        have hp2 : pOut b a = false := decide_eq_false_iff_not.mpr (fun h => h.1 hab.symm)
        have hp3 : pH a b = false := decide_eq_false_iff_not.mpr (fun h => h.1 hab)
        have hp4 : pH b a = false := decide_eq_false_iff_not.mpr (fun h => h.1 hab.symm)
        simp [pairWt, hp1, hp2, hp3, hp4]
      · by_cases ha_b : b = m1Partner a
        · have hb_a : a = m1Partner b := by rw [ha_b, m1Partner_involution]
          have hp1 : pOut a b = false := decide_eq_false_iff_not.mpr (fun h => h.2.1 ha_b)
          have hp2 : pOut b a = false := decide_eq_false_iff_not.mpr (fun h => h.2.1 hb_a)
          have hp3 : pH a b = false := decide_eq_false_iff_not.mpr (fun h => h.2.1 ha_b)
          have hp4 : pH b a = false := decide_eq_false_iff_not.mpr (fun h => h.2.1 hb_a)
          simp [pairWt, hp1, hp2, hp3, hp4]
        · dsimp only [pairWt, pOut, pH]
          by_cases r1 : P'.rank a b ≤ m - 1 <;> by_cases r2 : P'.rank b a ≤ m - 1
          · have hp1 : decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ m ≤ P'.rank b a) = false :=
              decide_eq_false_iff_not.mpr (fun h => by have := h.2.2.2; omega)
            have hp2 : decide (a ≠ b ∧ a ≠ m1Partner b ∧ P'.rank b a ≤ m - 1 ∧ m ≤ P'.rank a b) = false :=
              decide_eq_false_iff_not.mpr (fun h => by have := h.2.2.2; omega)
            have hp3 : decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1) = true :=
              decide_eq_true_eq.mpr ⟨hab, ha_b, r1, r2⟩
            have hp4 : decide (a ≠ b ∧ a ≠ m1Partner b ∧ P'.rank b a ≤ m - 1 ∧ P'.rank a b ≤ m - 1) = true :=
              decide_eq_true_eq.mpr ⟨Ne.symm hab, fun h => ha_b (by rw [h, m1Partner_involution]), r2, r1⟩
            simp [hp1, hp2, hp3, hp4]
          · have hf3 : decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1) = false :=
              decide_eq_false_iff_not.mpr (fun h => r2 h.2.2.2)
            have hf4 : decide (a ≠ b ∧ a ≠ m1Partner b ∧ P'.rank b a ≤ m - 1 ∧ P'.rank a b ≤ m - 1) = false :=
              decide_eq_false_iff_not.mpr (fun h => r2 h.2.2.1)
            have hf2 : decide (a ≠ b ∧ a ≠ m1Partner b ∧ P'.rank b a ≤ m - 1 ∧ m ≤ P'.rank a b) = false :=
              decide_eq_false_iff_not.mpr (fun h => r2 h.2.2.1)
            by_cases hc : b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ m ≤ P'.rank b a
            · have ht1 : decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ m ≤ P'.rank b a) = true :=
                decide_eq_true_eq.mpr hc
              simp [ht1, hf2, hf3, hf4]
            · have hf1 : decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ m ≤ P'.rank b a) = false :=
                decide_eq_false_iff_not.mpr hc
              simp [hf1, hf2, hf3, hf4]
          · have hf3 : decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1) = false :=
              decide_eq_false_iff_not.mpr (fun h => r1 h.2.2.1)
            have hf4 : decide (a ≠ b ∧ a ≠ m1Partner b ∧ P'.rank b a ≤ m - 1 ∧ P'.rank a b ≤ m - 1) = false :=
              decide_eq_false_iff_not.mpr (fun h => r1 h.2.2.2)
            have hf1 : decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ m ≤ P'.rank b a) = false :=
              decide_eq_false_iff_not.mpr (fun h => r1 h.2.2.1)
            by_cases hc : a ≠ b ∧ a ≠ m1Partner b ∧ P'.rank b a ≤ m - 1 ∧ m ≤ P'.rank a b
            · have ht2 : decide (a ≠ b ∧ a ≠ m1Partner b ∧ P'.rank b a ≤ m - 1 ∧ m ≤ P'.rank a b) = true :=
                decide_eq_true_eq.mpr hc
              simp [hf1, ht2, hf3, hf4]
            · have hf2 : decide (a ≠ b ∧ a ≠ m1Partner b ∧ P'.rank b a ≤ m - 1 ∧ m ≤ P'.rank a b) = false :=
                decide_eq_false_iff_not.mpr hc
              simp [hf1, hf2, hf3, hf4]
          · have hf1 : decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ m ≤ P'.rank b a) = false :=
              decide_eq_false_iff_not.mpr (fun h => r1 h.2.2.1)
            have hf2 : decide (a ≠ b ∧ a ≠ m1Partner b ∧ P'.rank b a ≤ m - 1 ∧ m ≤ P'.rank a b) = false :=
              decide_eq_false_iff_not.mpr (fun h => r2 h.2.2.1)
            have hf3 : decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1) = false :=
              decide_eq_false_iff_not.mpr (fun h => r1 h.2.2.1)
            have hf4 : decide (a ≠ b ∧ a ≠ m1Partner b ∧ P'.rank b a ≤ m - 1 ∧ P'.rank a b ≤ m - 1) = false :=
              decide_eq_false_iff_not.mpr (fun h => r2 h.2.2.1)
            simp [hf1, hf2, hf3, hf4]
    have hsym_row : ∀ w ∈ C,
        (C.map (fun x => pairWt w x + pairWt x w)).sum + 4 ≤ 2 * C.length := by
      intro w hw
      have hw_m1 := hCi.2.2.2.1 w hw
      have hw_ne := m1Partner_ne_self6B w
      have hle_wt : ∀ x ∈ C,
          pairWt w x + pairWt x w + (if x = w ∨ x = m1Partner w then 2 else 0) ≤ 2 := by
        intro x _
        by_cases h1 : x = w ∨ x = m1Partner w
        · rcases h1 with rfl | rfl
          · have hp1 : pOut x x = false := decide_eq_false_iff_not.mpr (fun h => h.1 rfl)
            have hp2 : pH x x = false := decide_eq_false_iff_not.mpr (fun h => h.1 rfl)
            simp [pairWt, hp1, hp2]
          · have hxw : w = m1Partner (m1Partner w) := (m1Partner_involution w).symm
            have hp1 : pOut w (m1Partner w) = false := decide_eq_false_iff_not.mpr (fun h => h.2.1 rfl)
            have hp2 : pOut (m1Partner w) w = false := decide_eq_false_iff_not.mpr (fun h => h.2.1 hxw)
            have hp3 : pH w (m1Partner w) = false := decide_eq_false_iff_not.mpr (fun h => h.2.1 rfl)
            have hp4 : pH (m1Partner w) w = false := decide_eq_false_iff_not.mpr (fun h => h.2.1 hxw)
            simp [pairWt, hp1, hp2, hp3, hp4]
        · have hite : (if x = w ∨ x = m1Partner w then 2 else 0) = 0 := by
            split
            · next h => exact absurd h h1
            · rfl
          rw [hite, Nat.add_zero]
          exact hpair_symm_bd w x
      have hsum_le := sum_map_le_of_le6E C _ _ hle_wt
      have hconst2 : ∀ (l : List (Fin (2 * m))) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
        intro l c; induction l with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [sum_map_add6E, hconst2] at hsum_le
      have hbonus : 4 ≤ (C.map (fun x => if x = w ∨ x = m1Partner w then 2 else 0)).sum := by
        let Fz := C.filter (fun x => decide (x = w ∨ x = m1Partner w))
        have hsub : ∀ z ∈ [w, m1Partner w], z ∈ Fz := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_filter.mpr ⟨hw, decide_eq_true_eq.mpr (Or.inl rfl)⟩
          · rw [List.mem_singleton.mp hz']
            exact List.mem_filter.mpr ⟨hw_m1, decide_eq_true_eq.mpr (Or.inr rfl)⟩
        have hnd2 : ([w, m1Partner w] : List (Fin (2 * m))).Nodup := by simp [hw_ne.symm]
        have hle2 : 2 ≤ (C.filter (fun x => decide (x = w ∨ x = m1Partner w))).length := by
          have h0 := list_nodup_length_le hnd2 hsub
          simpa only [List.length_cons, List.length_nil] using h0
        have hmul2 : ∀ l : List (Fin (2 * m)),
            (l.map (fun x => if x = w ∨ x = m1Partner w then 2 else 0)).sum =
              2 * (l.filter (fun x => decide (x = w ∨ x = m1Partner w))).length := by
          intro l; induction l with
          | nil => simp
          | cons y ys ih =>
            by_cases hy : y = w ∨ y = m1Partner w
            · have ht : decide (y = w ∨ y = m1Partner w) = true := decide_eq_true_eq.mpr hy
              have hflt : List.filter (fun x => decide (x = w ∨ x = m1Partner w)) (y :: ys) =
                  y :: List.filter (fun x => decide (x = w ∨ x = m1Partner w)) ys := by
                simp only [List.filter_cons, ht, ↓reduceIte]
              have hite : (if y = w ∨ y = m1Partner w then 2 else 0) = 2 := by
                split
                · rfl
                · next h => exact absurd hy h
              rw [List.map_cons, List.sum_cons, hflt, List.length_cons, hite, ih]
              omega
            · have hf : decide (y = w ∨ y = m1Partner w) = false := decide_eq_false_iff_not.mpr hy
              have hflt : List.filter (fun x => decide (x = w ∨ x = m1Partner w)) (y :: ys) =
                  List.filter (fun x => decide (x = w ∨ x = m1Partner w)) ys := by
                simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte]
              have hite : (if y = w ∨ y = m1Partner w then 2 else 0) = 0 := by
                split
                · next h => exact absurd h hy
                · rfl
              rw [List.map_cons, List.sum_cons, hflt, hite, ih, Nat.zero_add]
        rw [hmul2]
        omega
      omega
    have hsum_rows := sum_map_le_of_le6E C _ _ hsym_row
    have hconst4 : ∀ (l : List (Fin (2 * m))) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
      intro l c; induction l with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [sum_map_add6E, hconst4, hconst4] at hsum_rows
    have hswap_wt : ∀ (L1 L2 : List (Fin (2 * m))) (f : Fin (2 * m) → Fin (2 * m) → Nat),
        (L1.map (fun a => (L2.map (fun b => f a b)).sum)).sum =
          (L2.map (fun b => (L1.map (fun a => f a b)).sum)).sum := by
      intro L1 L2 f
      induction L1 with
      | nil =>
        simp only [List.map_nil, List.sum_nil]
        symm
        have h0 : ∀ l2 : List (Fin (2 * m)), (l2.map (fun _ => (0 : Nat))).sum = 0 := by
          intro l2; induction l2 with | nil => simp | cons _ _ ih => simp [ih]
        exact h0 L2
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        rw [sum_map_add6E]
    have hadd_wt : (C.map (fun w => (C.map (fun x => pairWt w x + pairWt x w)).sum)).sum =
        2 * (C.map (fun w => (C.map (fun x => pairWt w x)).sum)).sum := by
      have h1 : ∀ w : Fin (2 * m),
          (C.map (fun x => pairWt w x + pairWt x w)).sum =
            (C.map (fun x => pairWt w x)).sum + (C.map (fun x => pairWt x w)).sum :=
        fun w => sum_map_add6E C (fun x => pairWt w x) (fun x => pairWt x w)
      rw [show (C.map (fun w => (C.map (fun x => pairWt w x + pairWt x w)).sum)).sum =
          (C.map (fun w => (C.map (fun x => pairWt w x)).sum +
            (C.map (fun x => pairWt x w)).sum)).sum by
        congr 1; exact List.map_congr_left (fun w _ => h1 w)]
      rw [sum_map_add6E, hswap_wt C C (fun x w => pairWt x w)]
      omega
    have hrow_val : (C.map (fun w => (C.map (fun x => pairWt w x)).sum)).sum =
        2 * (C.map (dout_inC C)).sum + (C.map hxV).sum := by
      have h1 : ∀ w ∈ C, (C.map (fun x => pairWt w x)).sum = 2 * dout_inC C w + hxV w := by
        intro w hw
        have h2 := sum_map_add6E C (fun x => if pOut w x then 2 else 0) (fun x => if pH w x then 1 else 0)
        have h2' : (C.map (fun x => if pOut w x then 2 else 0)).sum = 2 * dout_inC C w := by
          have : ∀ l : List (Fin (2 * m)),
              (l.map (fun x => if pOut w x then 2 else 0)).sum = 2 * (l.filter (pOut w)).length := by
            intro l; induction l with
            | nil => simp
            | cons y ys ih =>
              by_cases hy : pOut w y = true
              · simp [hy, ih]; omega
              · have hf : pOut w y = false := Bool.eq_false_iff.mpr hy
                simp [hf, ih]
          exact this C
        have h3' : (C.map (fun x => if pH w x then 1 else 0)).sum =
            (C.filter (pH w)).length := hsum_ind C (pH w)
        change (C.map (fun x => (if pOut w x then 2 else 0) + (if pH w x then 1 else 0))).sum = _
        rw [h2, h2', h3', hhx_eq C hC w hw]
      rw [show (C.map (fun w => (C.map (fun x => pairWt w x)).sum)).sum =
          (C.map (fun w => 2 * dout_inC C w + hxV w)).sum by
        congr 1; exact List.map_congr_left h1]
      rw [sum_map_add6E, sum_map_const_mul6E]
    rw [hadd_wt, hrow_val] at hsum_rows
    have hmul_c : C.length * (2 * C.length) = 2 * (C.length * C.length) := Nat.mul_left_comm _ _ _
    rw [hmul_c, Nat.mul_comm C.length 4] at hsum_rows
    have hfin_row : 2 * (2 * (C.map (dout_inC C)).sum + (C.map hxV).sum) + 4 * C.length ≤
        2 * (C.length * C.length) := hsum_rows
    omega
  -- 8. Combine Steps 3, 4, 5, 6, 7
  have hsum_out_lb : 2 * t * (m - 2) ≤
      (Cs.map (fun C => (C.map (dout_C C)).sum)).sum +
      (Cs.map (fun C => (C.map (dout_inC C)).sum)).sum +
      (V1.map hxV).sum + (V1.map Ux).sum := by
    have hper_C : ∀ C ∈ Cs, C.length * (m - 2) ≤
        (C.map (dout_C C)).sum + (C.map (dout_inC C)).sum + (C.map hxV).sum + (C.map Ux).sum := by
      intro C hC
      have h1 := sum_map_le_of_le6E C (fun _ => m - 2)
        (fun w => dout_C C w + dout_inC C w + hxV w + Ux w) (hout_per_w C hC)
      have hconst : ∀ (l : List (Fin (2 * m))) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
        intro l c; induction l with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hconst, sum_map_add6E, sum_map_add6E, sum_map_add6E] at h1
      exact h1
    have hsum_all := sum_map_le_of_le6E Cs _ _ hper_C
    have hcs_add : ∀ (Ls : List (List (Fin (2 * m)))) (c : Nat),
        (Ls.map (fun C => C.length * c)).sum = (Ls.map List.length).sum * c := by
      intro Ls c; induction Ls with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]
    have hcs_len : (Cs.map List.length).sum = 2 * t := by
      rw [← nodup_length_sum_flatten6E Cs]
      have heq := nodup_length_eq_of_mem_iff6E hflat_nd hV1_nd hflat_mem
      rw [heq, hV1_len]
    rw [hcs_add, hcs_len, sum_map_add6E, sum_map_add6E, sum_map_add6E,
      hperm_sum hxV, hperm_sum Ux] at hsum_all
    exact hsum_all
  have hsum_inC_all : 2 * (Cs.map (fun C => (C.map (dout_inC C)).sum)).sum +
      (V1.map hxV).sum + 4 * t ≤ (Cs.map (fun C => C.length * C.length)).sum := by
    have hsum_all := sum_map_le_of_le6E Cs _ _ hinC_bd
    have hcs_add2 : ∀ Ls : List (List (Fin (2 * m))),
        (Ls.map (fun C => 2 * C.length)).sum = 2 * (Ls.map List.length).sum := by
      intro Ls; induction Ls with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    have hcs_len : (Cs.map List.length).sum = 2 * t := by
      rw [← nodup_length_sum_flatten6E Cs]
      have heq := nodup_length_eq_of_mem_iff6E hflat_nd hV1_nd hflat_mem
      rw [heq, hV1_len]
    rw [sum_map_add6E, sum_map_add6E, sum_map_const_mul6E, hcs_add2, hcs_len,
      hperm_sum hxV] at hsum_all
    omega
  let Sdin := (Cs.map (fun C => (C.map (din_C C)).sum)).sum
  let SinC := (Cs.map (fun C => (C.map (dout_inC C)).sum)).sum
  let K := (V1.map Ux).sum
  let SQ := (Cs.map (fun C => C.length * C.length)).sum
  have h1 : Sdin + 2 * t * (2 * m - 2 * t - 1) + 2 * eH + K ≤ 2 * t * (m + 2) := by
    rwa [hsum_hx_eq_2eH] at hsum_din_ub
  have h2 : 2 * t * (m - 2) ≤ Sdin + SinC + 2 * eH + K := by
    rw [← hdin_eq_dout, hsum_hx_eq_2eH] at hsum_out_lb
    exact hsum_out_lb
  have h3 : 2 * SinC + 2 * eH + 4 * t ≤ SQ := by
    rwa [hsum_hx_eq_2eH] at hsum_inC_all
  have htm : 2 * t * (m + 2) = 2 * t * (m - 2) + 8 * t := by
    have hm2 : m + 2 = (m - 2) + 4 := by omega
    rw [hm2, Nat.mul_add]
    have : 2 * t * 4 = 8 * t := by omega
    omega
  rw [htm] at h1
  let tm := 2 * t * (m - 2)
  have h1' : Sdin + 2 * t * (2 * m - 2 * t - 1) + 2 * eH + K ≤ tm + 8 * t := h1
  have h2' : tm ≤ Sdin + SinC + 2 * eH + K := h2
  have hfin : 2 * eH + 4 * t * (2 * m - 2 * t - 1) ≤ SQ + 12 * t := by
    have h4 : 2 * t * (2 * m - 2 * t - 1) ≤ SinC + 8 * t := by omega
    have h4_mul2 : 4 * t * (2 * m - 2 * t - 1) ≤ 2 * SinC + 16 * t := by
      have : 4 * t * (2 * m - 2 * t - 1) = 2 * (2 * t * (2 * m - 2 * t - 1)) := by
        rw [← Nat.mul_assoc 2 (2 * t) _]; congr 1; omega
      omega
    omega
  exact ⟨Cs, hcomp_bd, hfin⟩

/-! ### 6. Theorem 6B-4: Zero-Case-Split Quadratic Polynomial & Endgame Thresholds (`1.50m`, `1.53m`) -/

/-- **Combined 6B Quadratic Contradiction Polynomial (`even_ultra_ib_6b_poly`)**:
    For ANY Ultra-Rigid Case Ib counterexample (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    combining `even_eH_global_linear_tight`, `even_comp_reach_sum_bound`, and `even_cross_din_bound`
    yields **`16*m^2 + 16*m*t - 48*t^2 - 90*m - 14*t + 41 ≤ 0`** in `Int` (for ALL `c ≥ 1`). -/
theorem even_ultra_ib_6b_poly {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1) :
    let mi : Int := m
    let ti : Int := t
    16 * mi * mi + 16 * mi * ti - 48 * ti * ti - 90 * mi - 14 * ti + 41 ≤ 0 := by
  intro mi ti
  have hlin := even_eH_global_linear_tight hm ht P' hno hM1 hUH hpiv hCaseIb
  dsimp only at hlin
  obtain ⟨Cs, hcomp, hcross⟩ := even_cross_din_bound hm ht P' hno hM1 hUH hpiv hCaseIb
  let htV : 2 * t ≤ 2 * m := by omega
  let V1 := v1List5 t htV
  let eH := (V1.map (fun a => (V1.filter (fun b =>
    decide (a.val < b.val) &&
    decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length)).sum
  let sq := (Cs.map (fun C => C.length * C.length)).sum
  let si : Int := 2 * mi - 2 * ti - 1
  let eHi : Int := eH
  let sqi : Int := sq
  have h1_nat : 8 * t * (2 * m - 2 * t - 2) ≤ 8 * eH + 25 * (2 * m - 2 * t - 1) := hlin
  have h2_nat : sq + 2 * (2 * m - 2 * t - 1) * (m - 2) ≤ 4 * t * (m + 1) := hcomp
  have h3_nat : 2 * eH + 4 * t * (2 * m - 2 * t - 1) ≤ sq + 12 * t := hcross
  have h1_int : 8 * (ti * (si - 1)) ≤ 8 * eHi + 25 * si := by
    have hcast : ((8 * t * (2 * m - 2 * t - 2) : Nat) : Int) ≤ ((8 * eH + 25 * (2 * m - 2 * t - 1) : Nat) : Int) :=
      Int.ofNat_le.mpr h1_nat
    push_cast at hcast
    have hs1 : ((2 * m - 2 * t - 1 : Nat) : Int) = si := by dsimp only [si, mi, ti]; omega
    have hs2 : ((2 * m - 2 * t - 2 : Nat) : Int) = si - 1 := by dsimp only [si, mi, ti]; omega
    rw [hs1, hs2, Int.mul_assoc 8 ti (si - 1)] at hcast
    exact hcast
  have h2_int : sqi + 2 * (si * (mi - 2)) ≤ 4 * (ti * (mi + 1)) := by
    have hcast : ((sq + 2 * (2 * m - 2 * t - 1) * (m - 2) : Nat) : Int) ≤ ((4 * t * (m + 1) : Nat) : Int) :=
      Int.ofNat_le.mpr h2_nat
    push_cast at hcast
    have hs1 : ((2 * m - 2 * t - 1 : Nat) : Int) = si := by dsimp only [si, mi, ti]; omega
    have hm2 : ((m - 2 : Nat) : Int) = mi - 2 := by dsimp only [mi]; omega
    rw [hs1, hm2, Int.mul_assoc 2 si (mi - 2), Int.mul_assoc 4 ti (mi + 1)] at hcast
    exact hcast
  have h3_int : 2 * eHi + 4 * (ti * si) ≤ sqi + 12 * ti := by
    have hcast : ((2 * eH + 4 * t * (2 * m - 2 * t - 1) : Nat) : Int) ≤ ((sq + 12 * t : Nat) : Int) :=
      Int.ofNat_le.mpr h3_nat
    push_cast at hcast
    have hs1 : ((2 * m - 2 * t - 1 : Nat) : Int) = si := by dsimp only [si, mi, ti]; omega
    rw [hs1, Int.mul_assoc 4 ti si] at hcast
    exact hcast
  have hcomb : 8 * (ti * (si - 1)) + 8 * (si * (mi - 2)) + 16 * (ti * si) ≤
      25 * si + 16 * (ti * (mi + 1)) + 48 * ti := by omega
  have hts : ti * si = 2 * (mi * ti) - 2 * (ti * ti) - ti := by
    dsimp only [si]
    rw [Int.mul_sub, Int.mul_sub, Int.mul_one]
    have h1 : ti * (2 * mi) = 2 * (mi * ti) := by
      rw [Int.mul_left_comm, Int.mul_comm ti mi]
    have h2 : ti * (2 * ti) = 2 * (ti * ti) := by
      rw [Int.mul_left_comm]
    rw [h1, h2]
  have hsm : si * (mi - 2) = 2 * (mi * mi) - 2 * (mi * ti) - 5 * mi + 4 * ti + 2 := by
    dsimp only [si]
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul]
    have h1 : 2 * mi * mi = 2 * (mi * mi) := Int.mul_assoc 2 mi mi
    have h2 : 2 * ti * mi = 2 * (mi * ti) := by rw [Int.mul_assoc 2 ti mi, Int.mul_comm ti mi]
    have h3 : 2 * mi * 2 = 4 * mi := by omega
    have h4 : 2 * ti * 2 = 4 * ti := by omega
    rw [h1, h2, h3, h4]
    omega
  have htm : ti * (mi + 1) = mi * ti + ti := by
    rw [Int.mul_add, Int.mul_one, Int.mul_comm ti mi]
  have hti_sub : ti * (si - 1) = ti * si - ti := by
    rw [Int.mul_sub, Int.mul_one]
  rw [hti_sub, hts, hsm, htm] at hcomb
  dsimp only [si] at hcomb
  rw [Int.mul_assoc 16 mi mi, Int.mul_assoc 16 mi ti, Int.mul_assoc 48 ti ti]
  omega

/-- **Endgame Theorem 6B-4a (`even_ultra_ib_150_4_3`)**:
    In Ultra-Rigid Case Ib (`101 ≤ m`, `4 * t ≤ 3 * m`, `t ≤ m - 2`),
    every profile `P'` admits an `(m - 1)`-stable matching (`2t ≤ 1.50m`). -/
theorem even_ultra_ib_150_4_3 {m t : Nat} (hm101 : 101 ≤ m) (h150 : 4 * t ≤ 3 * m)
    (ht : t ≤ m - 2) (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1) :
    admitsKStable P' (m - 1) := by
  apply Classical.byContradiction
  intro hno
  have hpoly := even_ultra_ib_6b_poly (by omega) ht P' hno hM1 hUH hpiv hCaseIb
  dsimp only at hpoly
  let mi : Int := m
  let ti : Int := t
  have h1 : 0 ≤ (3 * mi - 4 * ti) * (mi + 3 * ti) :=
    Int.mul_nonneg (by dsimp only [mi, ti]; omega) (by dsimp only [mi, ti]; omega)
  have h2 : 0 ≤ mi * (4 * (mi - ti) - mi) :=
    Int.mul_nonneg (by dsimp only [mi]; omega) (by dsimp only [mi, ti]; omega)
  have h3 : 0 ≤ (mi - 101) * mi :=
    Int.mul_nonneg (by dsimp only [mi]; omega) (by dsimp only [mi]; omega)
  have hid1 : (3 * mi - 4 * ti) * (mi + 3 * ti) =
      3 * (mi * mi) + 5 * (mi * ti) - 12 * (ti * ti) := by
    simp only [Int.sub_mul, Int.mul_add]
    have ha : 3 * mi * mi = 3 * (mi * mi) := Int.mul_assoc 3 mi mi
    have hb : 3 * mi * (3 * ti) = 9 * (mi * ti) := by
      rw [Int.mul_assoc 3 mi (3 * ti), Int.mul_left_comm mi 3 ti, ← Int.mul_assoc 3 3 (mi * ti)]
      rfl
    have hc : 4 * ti * mi = 4 * (mi * ti) := by
      rw [Int.mul_assoc 4 ti mi, Int.mul_comm ti mi]
    have hd : 4 * ti * (3 * ti) = 12 * (ti * ti) := by
      rw [Int.mul_assoc 4 ti (3 * ti), Int.mul_left_comm ti 3 ti, ← Int.mul_assoc 4 3 (ti * ti)]
      rfl
    rw [ha, hb, hc, hd]
    omega
  have hid2 : mi * (4 * (mi - ti) - mi) = 3 * (mi * mi) - 4 * (mi * ti) := by
    have h0 : 4 * (mi - ti) - mi = 3 * mi - 4 * ti := by omega
    rw [h0, Int.mul_sub]
    have ha : mi * (3 * mi) = 3 * (mi * mi) := Int.mul_left_comm mi 3 mi
    have hb : mi * (4 * ti) = 4 * (mi * ti) := Int.mul_left_comm mi 4 ti
    rw [ha, hb]
  have hid3 : (mi - 101) * mi = mi * mi - 101 * mi := by
    rw [Int.sub_mul]
  rw [hid1] at h1
  rw [hid2] at h2
  rw [hid3] at h3
  have h4 : 16 * mi * mi = 16 * (mi * mi) := Int.mul_assoc 16 mi mi
  have h5 : 16 * mi * ti = 16 * (mi * ti) := Int.mul_assoc 16 mi ti
  have h6 : 48 * ti * ti = 48 * (ti * ti) := Int.mul_assoc 48 ti ti
  rw [h4, h5, h6] at hpoly
  omega

def check6B_652_674_bool : Bool :=
  (List.range' 652 23).all fun m =>
    let t : Int := (153 * (m : Int)) / 200
    let mi : Int := m
    decide (0 < 16 * mi * mi + 16 * mi * t - 48 * t * t - 90 * mi - 14 * t + 41)

private theorem check6B_652_674_ok : check6B_652_674_bool = true := by decide

private theorem extract6B_652_674 {m : Nat} (hlo : 652 ≤ m) (hhi : m ≤ 674) :
    let t : Int := (153 * (m : Int)) / 200
    let mi : Int := m
    0 < 16 * mi * mi + 16 * mi * t - 48 * t * t - 90 * mi - 14 * t + 41 := by
  have hall := List.all_eq_true.mp check6B_652_674_ok
  have hmem : m ∈ List.range' 652 23 := List.mem_range'.mpr ⟨m - 652, by omega, by omega⟩
  exact decide_eq_true_eq.mp (hall m hmem)

/-- **Endgame Theorem 6B-4b (`even_ultra_ib_153_200`)**:
    In Ultra-Rigid Case Ib (`652 ≤ m`, `200 * t ≤ 153 * m`, `t ≤ m - 2`),
    every profile `P'` admits an `(m - 1)`-stable matching (`2t ≤ 1.53m`),
    strictly advancing beyond Round 5's `2t ≤ 1.38m` (`even_ultra_ib_linear_138_200`). -/
theorem even_ultra_ib_153_200 {m t : Nat} (hm652 : 652 ≤ m) (h153 : 200 * t ≤ 153 * m)
    (ht : t ≤ m - 2) (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1) :
    admitsKStable P' (m - 1) := by
  by_cases h150 : 4 * t ≤ 3 * m
  · exact even_ultra_ib_150_4_3 (by omega) h150 ht P' hM1 hUH hpiv hCaseIb
  · apply Classical.byContradiction
    intro hno
    have hpoly := even_ultra_ib_6b_poly (by omega) ht P' hno hM1 hUH hpiv hCaseIb
    dsimp only at hpoly
    let mi : Int := m
    let ti : Int := t
    have h4 : 16 * mi * mi = 16 * (mi * mi) := Int.mul_assoc 16 mi mi
    have h5 : 16 * mi * ti = 16 * (mi * ti) := Int.mul_assoc 16 mi ti
    have h6 : 48 * ti * ti = 48 * (ti * ti) := Int.mul_assoc 48 ti ti
    rw [h4, h5, h6] at hpoly
    by_cases hm675 : 675 ≤ m
    · have h1 : 0 ≤ (153 * mi - 200 * ti) * (1036 * mi + 2400 * ti) :=
        Int.mul_nonneg (by dsimp only [mi, ti]; omega) (by dsimp only [mi, ti]; omega)
      have h2 : 0 ≤ (mi - 675) * mi :=
        Int.mul_nonneg (by dsimp only [mi]; omega) (by dsimp only [mi]; omega)
      have hid1 : (153 * mi - 200 * ti) * (1036 * mi + 2400 * ti) =
          158508 * (mi * mi) + 160000 * (mi * ti) - 480000 * (ti * ti) := by
        simp only [Int.sub_mul, Int.mul_add]
        have ha : 153 * mi * (1036 * mi) = 158508 * (mi * mi) := by
          rw [Int.mul_assoc 153 mi (1036 * mi), Int.mul_left_comm mi 1036 mi, ← Int.mul_assoc 153 1036 (mi * mi)]
          rfl
        have hb : 153 * mi * (2400 * ti) = 367200 * (mi * ti) := by
          rw [Int.mul_assoc 153 mi (2400 * ti), Int.mul_left_comm mi 2400 ti, ← Int.mul_assoc 153 2400 (mi * ti)]
          rfl
        have hc : 200 * ti * (1036 * mi) = 207200 * (mi * ti) := by
          rw [Int.mul_assoc 200 ti (1036 * mi), Int.mul_left_comm ti 1036 mi, ← Int.mul_assoc 200 1036 (ti * mi), Int.mul_comm ti mi]
          rfl
        have hd : 200 * ti * (2400 * ti) = 480000 * (ti * ti) := by
          rw [Int.mul_assoc 200 ti (2400 * ti), Int.mul_left_comm ti 2400 ti, ← Int.mul_assoc 200 2400 (ti * ti)]
          rfl
        rw [ha, hb, hc, hd]
        omega
      have hid2 : (mi - 675) * mi = mi * mi - 675 * mi := by rw [Int.sub_mul]
      rw [hid1] at h1
      rw [hid2] at h2
      omega
    · have hm_hi : m ≤ 674 := by omega
      have hpos := extract6B_652_674 hm652 hm_hi
      dsimp only at hpos
      let tmax : Int := (153 * mi) / 200
      have ht_le_max : ti ≤ tmax := by
        dsimp only [tmax, ti, mi]
        have hdiv : (200 * ti : Int) ≤ 153 * mi := by dsimp only [ti, mi]; omega
        omega
      have htmax_ge : 3 * mi < 4 * tmax := by
        dsimp only [tmax, mi]; omega
      have hdiff_nonneg : 0 ≤ (tmax - ti) * (48 * (ti + tmax) + (14 - 16 * mi)) :=
        Int.mul_nonneg (by omega) (by dsimp only [mi, ti]; omega)
      have hid_diff : (tmax - ti) * (48 * (ti + tmax) + (14 - 16 * mi)) =
          (16 * (mi * mi) + 16 * (mi * ti) - 48 * (ti * ti) - 90 * mi - 14 * ti + 41) -
          (16 * (mi * mi) + 16 * (mi * tmax) - 48 * (tmax * tmax) - 90 * mi - 14 * tmax + 41) := by
        have hsq : (tmax - ti) * (48 * (ti + tmax)) = 48 * (tmax * tmax) - 48 * (ti * ti) := by
          simp only [Int.sub_mul, Int.mul_add]
          have h1 : tmax * (48 * ti) = 48 * (ti * tmax) := by
            rw [Int.mul_left_comm, Int.mul_comm tmax ti]
          have h2 : tmax * (48 * tmax) = 48 * (tmax * tmax) := Int.mul_left_comm _ _ _
          have h3 : ti * (48 * ti) = 48 * (ti * ti) := Int.mul_left_comm _ _ _
          have h4 : ti * (48 * tmax) = 48 * (ti * tmax) := Int.mul_left_comm _ _ _
          rw [h1, h2, h3, h4]
          omega
        have hlin2 : (tmax - ti) * (14 - 16 * mi) = 14 * tmax - 14 * ti - 16 * (mi * tmax) + 16 * (mi * ti) := by
          simp only [Int.sub_mul, Int.mul_sub]
          have h1 : tmax * (16 * mi) = 16 * (mi * tmax) := by
            rw [Int.mul_left_comm, Int.mul_comm tmax mi]
          have h2 : ti * (16 * mi) = 16 * (mi * ti) := by
            rw [Int.mul_left_comm, Int.mul_comm ti mi]
          rw [h1, h2]
          omega
        rw [Int.mul_add, hsq, hlin2]
        omega
      rw [hid_diff] at hdiff_nonneg
      have h1' : 16 * mi * mi = 16 * (mi * mi) := Int.mul_assoc 16 mi mi
      have h2' : 16 * mi * tmax = 16 * (mi * tmax) := Int.mul_assoc 16 mi tmax
      have h3' : 48 * tmax * tmax = 48 * (tmax * tmax) := Int.mul_assoc 48 tmax tmax
      rw [h1', h2', h3'] at hpos
      omega

end StableRoommates
