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
public import FanelliMoscardelli.Problem2_Round5_Asymp
public import FanelliMoscardelli.Problem2_Round6_HmForcing
public import FanelliMoscardelli.Problem2_Round6_Endgame

/-!
# Problem 2 Round 7 — Breakthrough 7A: `M₁`-Reconfiguration Dichotomy & Full Closure of `t ≤ m - 3`

Formalizes in pure Lean 4 core (`Init` only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`):
1. **`relabel_M1`**: General `FinEquiv` transport for ANY `H_{m-1}[V₁]`-matching `M₁'` on `V₁`.
2. **`even_H_component_dichotomy`**: Every connected component `C` of `H_{m-1}[V₁]` is either
   a complete clique `K_{2q}` or a complete balanced bipartite graph `K_{q, q}`.
3. **`even_z_tail_forcing` & `even_nonH_din_tight`**: Unconditional `z`-tail forcing (`P'.rank y b + (m - 1) ≤ P'.rank y z`
   for all `b ∈ N_H(y)`) and all 5 tight class bounds on `d_{in}^{nonH}(y)`.
4. **`even_ultra_ib_all_s_ge_5`**: Closes ALL `4 ≤ m` and ALL `t ≤ m - 3` (`s = 2m - 2t - 1 ≥ 5`) unconditionally.
5. **`even_t_m_sub_2_rigidity`**: Extracts the exact forced structure at `t = m - 2, s = 3` (`7 ≤ m`).
-/

@[expose] public section

namespace StableRoommates

/-! ### 1. List, Arithmetic & `FinEquiv` `M₁`-Relabeling Transport Helpers -/

private theorem m1Partner_ne_self7 {m : Nat} (x : Fin (2 * m)) : m1Partner x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  by_cases he : x.val % 2 = 0 <;> simp [m1Partner, he] at hv <;> omega

private theorem m1Partner_pair_ranks7 {m t : Nat} (ht : 2 * t ≤ 2 * m) (P' : PrefProfile (2 * m))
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

private theorem nodup_v1List7 {m t : Nat} (ht : 2 * t ≤ 2 * m) : (v1List5 t ht).Nodup := by
  dsimp only [v1List5]
  apply nodup_map_inj_on _ (List.nodup_finRange (2 * t))
  intro a _ b _ h
  exact Fin.ext (by have := congrArg Fin.val h; simpa using this)

private theorem mem_v1List7 {m t : Nat} (ht : 2 * t ≤ 2 * m) (x : Fin (2 * m)) :
    x ∈ v1List5 t ht ↔ x.val < 2 * t := by
  dsimp only [v1List5]
  constructor
  · intro hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact i.isLt
  · intro hx; exact List.mem_map.mpr ⟨⟨x.val, hx⟩, List.mem_finRange _, Fin.ext rfl⟩

private theorem nodup_length_eq_of_mem_iff7 {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length :=
  Nat.le_antisymm
    (list_nodup_length_le h₁ (fun x hx => (hiff x).mp hx))
    (list_nodup_length_le h₂ (fun x hx => (hiff x).mpr hx))

private theorem surj_of_inj_fin {N : Nat} (f : Fin N → Fin N)
    (hinj : ∀ x y : Fin N, f x = f y → x = y) :
    ∀ y : Fin N, ∃ x : Fin N, f x = y := by
  intro y
  let L := List.finRange N
  have hnd : (L.map f).Nodup := nodup_map_inj_on f (List.nodup_finRange N) (fun a _ b _ => hinj a b)
  apply Classical.byContradiction
  intro hno
  have hnot_mem : y ∉ L.map f := fun hmem => by
    obtain ⟨x, _, hfx⟩ := List.mem_map.mp hmem
    exact hno ⟨x, hfx⟩
  have hnd2 : (y :: L.map f).Nodup := List.nodup_cons.mpr ⟨hnot_mem, hnd⟩
  have hsub : ∀ z ∈ y :: L.map f, z ∈ L := fun z _ => List.mem_finRange z
  have hle := list_nodup_length_le hnd2 hsub
  simp only [List.length_cons, List.length_map, L, List.length_finRange] at hle
  omega

/-- Construct a `FinEquiv N` from any injective `f : Fin N → Fin N`. -/
def finEquivOfInjective {N : Nat} (f : Fin N → Fin N)
    (hinj : ∀ x y : Fin N, f x = f y → x = y) : FinEquiv N where
  toFun := f
  invFun y := ((List.finRange N).find? (fun x => decide (f x = y))).getD y
  left_inv x := by
    have hsurj := surj_of_inj_fin f hinj
    cases hfind : (List.finRange N).find? (fun z => decide (f z = f x)) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind x (List.mem_finRange x)
      simp at hnone
    | some z =>
      have hpred : (fun w => decide (f w = f x)) z = true :=
        List.find?_some (p := fun w => decide (f w = f x)) hfind
      exact hinj z x (decide_eq_true_eq.mp hpred)
  right_inv y := by
    have hsurj := surj_of_inj_fin f hinj
    cases hfind : (List.finRange N).find? (fun z => decide (f z = y)) with
    | none =>
      exfalso
      obtain ⟨x, hfx⟩ := hsurj y
      have hnone := List.find?_eq_none.mp hfind x (List.mem_finRange x)
      simp [hfx] at hnone
    | some z =>
      have hpred : (fun w => decide (f w = y)) z = true :=
        List.find?_some (p := fun w => decide (f w = y)) hfind
      exact decide_eq_true_eq.mp hpred

private theorem mem_pairsVerts7 {n : Nat} :
    ∀ (ps : List (Fin n × Fin n)) (x : Fin n),
      x ∈ pairsVerts ps ↔ ∃ p ∈ ps, x = p.1 ∨ x = p.2
  | [], _ => by simp [pairsVerts]
  | q :: rest, x => by
    simp only [pairsVerts, List.mem_cons]
    constructor
    · rintro (rfl | rfl | h)
      · exact ⟨q, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨q, Or.inl rfl, Or.inr rfl⟩
      · obtain ⟨p, hp, hpx⟩ := (mem_pairsVerts7 rest x).mp h
        exact ⟨p, Or.inr hp, hpx⟩
    · rintro ⟨p, hp, hpx⟩
      rcases hp with rfl | hp'
      · rcases hpx with rfl | rfl <;> simp
      · exact Or.inr (Or.inr ((mem_pairsVerts7 rest x).mpr ⟨p, hp', hpx⟩))

def m1PairsList {m : Nat} (t : Nat) (ht : 2 * t ≤ 2 * m) (M1' : Matching (2 * m)) :
    List (Fin (2 * m) × Fin (2 * m)) :=
  ((v1List5 t ht).filter (fun x => decide (x.val < (M1'.partner x).val))).map
    (fun x => (x, M1'.partner x))

private theorem m1PairsList_spec {m t : Nat} (ht : 2 * t ≤ 2 * m) (M1' : Matching (2 * m))
    (hV1_cl : ∀ x : Fin (2 * m), x.val < 2 * t → (M1'.partner x).val < 2 * t ∧ M1'.partner x ≠ x) :
    (m1PairsList t ht M1').length = t ∧
    (pairsVerts (m1PairsList t ht M1')).Nodup ∧
    (∀ v : Fin (2 * m), v ∈ pairsVerts (m1PairsList t ht M1') ↔ v.val < 2 * t) ∧
    (∀ p ∈ m1PairsList t ht M1', p.1.val < 2 * t ∧ p.2 = M1'.partner p.1) := by
  let L := (v1List5 t ht).filter (fun x => decide (x.val < (M1'.partner x).val))
  have hL_nd : L.Nodup := (nodup_v1List7 ht).filter _
  let ps := m1PairsList t ht M1'
  have hps_eq : ps = L.map (fun x => (x, M1'.partner x)) := rfl
  have hverts_mem : ∀ v : Fin (2 * m), v ∈ pairsVerts ps ↔ v.val < 2 * t := by
    intro v
    constructor
    · intro hv
      obtain ⟨p, hp, hvp⟩ := (mem_pairsVerts7 ps v).mp hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      have hx_lt := (mem_v1List7 ht x).mp (List.mem_filter.mp hx).1
      rcases hvp with rfl | rfl
      · exact hx_lt
      · exact (hV1_cl x hx_lt).1
    · intro hv
      have hcl := hV1_cl v hv
      have hne : v.val ≠ (M1'.partner v).val := fun h => hcl.2 (Fin.ext h.symm)
      by_cases hlt : v.val < (M1'.partner v).val
      · have hvL : v ∈ L := List.mem_filter.mpr ⟨(mem_v1List7 ht v).mpr hv, decide_eq_true_eq.mpr hlt⟩
        exact (mem_pairsVerts7 ps v).mpr ⟨(v, M1'.partner v), List.mem_map_of_mem hvL, Or.inl rfl⟩
      · have hgt : (M1'.partner v).val < v.val := by omega
        have hmv_lt : (M1'.partner v).val < 2 * t := hcl.1
        have hmv_inv : M1'.partner (M1'.partner v) = v := M1'.involution v
        have hmvL : M1'.partner v ∈ L := List.mem_filter.mpr
          ⟨(mem_v1List7 ht _).mpr hmv_lt, decide_eq_true_eq.mpr (by rw [hmv_inv]; exact hgt)⟩
        exact (mem_pairsVerts7 ps v).mpr
          ⟨(M1'.partner v, M1'.partner (M1'.partner v)), List.mem_map_of_mem hmvL, Or.inr hmv_inv.symm⟩
  have hverts_nd_aux : ∀ l : List (Fin (2 * m)), l.Nodup →
      (∀ x ∈ l, ∀ y ∈ l, M1'.partner x ≠ y) →
      (pairsVerts (l.map (fun x => (x, M1'.partner x)))).Nodup := by
    intro l hnd hdisj
    induction l with
    | nil => simp [pairsVerts]
    | cons a as ih =>
      have hnd' := List.nodup_cons.mp hnd
      have hdisj' : ∀ x ∈ as, ∀ y ∈ as, M1'.partner x ≠ y := fun x hx y hy =>
        hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
      have ih' := ih hnd'.2 hdisj'
      simp only [List.map_cons, pairsVerts, List.nodup_cons]
      have hne_a_ma : a ≠ M1'.partner a := (hdisj a List.mem_cons_self a List.mem_cons_self).symm
      have ha_notin : a ∉ pairsVerts (as.map (fun x => (x, M1'.partner x))) := by
        intro hm
        obtain ⟨p, hp, hpa⟩ := (mem_pairsVerts7 _ a).mp hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        rcases hpa with h1 | h2
        · exact hnd'.1 (h1 ▸ hx)
        · exact hdisj x (List.mem_cons_of_mem _ hx) a List.mem_cons_self h2.symm
      have hma_notin : M1'.partner a ∉ pairsVerts (as.map (fun x => (x, M1'.partner x))) := by
        intro hm
        obtain ⟨p, hp, hpa⟩ := (mem_pairsVerts7 _ (M1'.partner a)).mp hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        rcases hpa with h1 | h2
        · exact hdisj a List.mem_cons_self x (List.mem_cons_of_mem _ hx) h1
        · have hxa : x = a := by
            have := congrArg M1'.partner h2
            rw [M1'.involution x, M1'.involution a] at this
            exact this.symm
          exact hnd'.1 (hxa ▸ hx)
      exact ⟨by simp [hne_a_ma, ha_notin], hma_notin, ih'⟩
  have hverts_nd : (pairsVerts ps).Nodup := by
    apply hverts_nd_aux L hL_nd
    intro x hx y hy heq
    have hx' := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
    have hy' := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
    rw [heq] at hx'
    rw [← heq, M1'.involution x] at hy'
    omega
  have hverts_len_eq : (pairsVerts ps).length = (v1List5 t ht).length :=
    nodup_length_eq_of_mem_iff7 hverts_nd (nodup_v1List7 ht)
      (fun v => by rw [hverts_mem, mem_v1List7 ht])
  have hps_len2 : (pairsVerts ps).length = 2 * ps.length := by
    have hgen : ∀ l : List (Fin (2 * m) × Fin (2 * m)), (pairsVerts l).length = 2 * l.length := by
      intro l; induction l with
      | nil => simp [pairsVerts]
      | cons _ _ ih => simp [pairsVerts, ih]; omega
    exact hgen ps
  have hv1_len : (v1List5 t ht).length = 2 * t := by simp [v1List5]
  have hps_len : ps.length = t := by omega
  refine ⟨hps_len, hverts_nd, hverts_mem, fun p hp => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  exact ⟨(mem_v1List7 ht x).mp (List.mem_filter.mp hx).1, rfl⟩

/-- **Relabeling Transport (`relabel_M1`)**:
    Given ANY `M1' : Matching (2 * m)` pairing `V₁` inside `H_{m-1}[V₁]`, there exists
    `e : FinEquiv (2 * m)` fixing `{2t, ..., 2m - 1}` pointwise, preserving `V₁`, and
    transporting `m1Partner` to `M1'.partner`, so `P'':= P'.reindex e` satisfies all
    Ultra-Rigid Case Ib hypotheses! -/
theorem relabel_M1 {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (M1' : Matching (2 * m))
    (hV1_cl : ∀ x : Fin (2 * m), x.val < 2 * t → (M1'.partner x).val < 2 * t ∧ M1'.partner x ≠ x)
    (hM1'_H : ∀ x : Fin (2 * m), x.val < 2 * t →
      P'.rank x (M1'.partner x) ≤ m - 1 ∧ P'.rank (M1'.partner x) x ≤ m - 1) :
    ∃ e : FinEquiv (2 * m),
      (∀ u : Fin (2 * m), 2 * t ≤ u.val → e.toFun u = u ∧ e.invFun u = u) ∧
      (∀ x : Fin (2 * m), x.val < 2 * t ↔ (e.toFun x).val < 2 * t) ∧
      (∀ x : Fin (2 * m), x.val < 2 * t → e.toFun (m1Partner x) = M1'.partner (e.toFun x)) ∧
      (∀ x : Fin (2 * m), x.val < 2 * t → m1Partner (e.invFun x) = e.invFun (M1'.partner x)) ∧
      (¬ admitsKStable (P'.reindex e) (m - 1)) ∧
      (∀ i : Nat, (hi : i < t) →
        (P'.reindex e).rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
        (P'.reindex e).rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1) ∧
      (∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
        ¬ ((P'.reindex e).rank u v ≤ m - 1 ∧ (P'.reindex e).rank v u ≤ m - 1)) ∧
      (∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
        ¬ ((P'.reindex e).rank u a ≤ m - 1 ∧ (P'.reindex e).rank a u ≤ m - 1)) ∧
      (∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
        (P'.reindex e).rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1) := by
  have htV : 2 * t ≤ 2 * m := by omega
  let ps := m1PairsList t htV M1'
  obtain ⟨hps_len, hverts_nd, hverts_mem, hps_prop⟩ := m1PairsList_spec htV M1' hV1_cl
  let f : Fin (2 * m) → Fin (2 * m) := fun x =>
    if hx : x.val < 2 * t then
      let p := ps[x.val / 2]'(by dsimp [ps]; rw [hps_len]; omega)
      if x.val % 2 = 0 then p.1 else p.2
    else x
  have hf_V1 : ∀ x : Fin (2 * m), x.val < 2 * t → f x ∈ pairsVerts ps := by
    intro x hx
    simp only [f, hx, ↓reduceDIte]
    have hdiv : x.val / 2 < ps.length := by dsimp [ps]; rw [hps_len]; omega
    have hmem : ps[x.val / 2]'hdiv ∈ ps := List.getElem_mem hdiv
    by_cases hev : x.val % 2 = 0
    · simp only [hev, ↓reduceIte]
      exact (mem_pairsVerts7 ps _).mpr ⟨_, hmem, Or.inl rfl⟩
    · simp only [hev, ↓reduceIte]
      exact (mem_pairsVerts7 ps _).mpr ⟨_, hmem, Or.inr rfl⟩
  have hf_lt : ∀ x : Fin (2 * m), x.val < 2 * t → (f x).val < 2 * t :=
    fun x hx => (hverts_mem (f x)).mp (hf_V1 x hx)
  have hf_ge : ∀ u : Fin (2 * m), 2 * t ≤ u.val → f u = u := by
    intro u hu
    have hnot : ¬ u.val < 2 * t := by omega
    simp [f, hnot]
  have h_get_eq : ∀ {l : List (Fin (2 * m) × Fin (2 * m))} (hnd : (pairsVerts l).Nodup)
      {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      (l[i]'hi).1 = (l[j]'hj).1 → i = j := by
    intro l
    induction l with
    | nil => intro _ i _ hi; cases hi
    | cons p rest ih =>
      intro hnd i j hi hj heq
      simp only [pairsVerts, List.nodup_cons] at hnd
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          exfalso
          have hmem : (rest[j']'(by simp at hj; omega)).1 ∈ pairsVerts rest :=
            (mem_pairsVerts7 rest _).mpr ⟨_, List.getElem_mem _, Or.inl rfl⟩
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact hnd.1 (List.mem_cons_of_mem _ (heq ▸ hmem))
      | succ i' =>
        cases j with
        | zero =>
          exfalso
          have hmem : (rest[i']'(by simp at hi; omega)).1 ∈ pairsVerts rest :=
            (mem_pairsVerts7 rest _).mpr ⟨_, List.getElem_mem _, Or.inl rfl⟩
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact hnd.1 (List.mem_cons_of_mem _ (heq.symm ▸ hmem))
        | succ j' =>
          congr 1
          exact ih hnd.2.2 (by simp at hi; omega) (by simp at hj; omega) heq
  have h_get_eq2 : ∀ {l : List (Fin (2 * m) × Fin (2 * m))} (hnd : (pairsVerts l).Nodup)
      {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      (l[i]'hi).2 = (l[j]'hj).2 → i = j := by
    intro l
    induction l with
    | nil => intro _ i _ hi; cases hi
    | cons p rest ih =>
      intro hnd i j hi hj heq
      simp only [pairsVerts, List.nodup_cons] at hnd
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          exfalso
          have hmem : (rest[j']'(by simp at hj; omega)).2 ∈ pairsVerts rest :=
            (mem_pairsVerts7 rest _).mpr ⟨_, List.getElem_mem _, Or.inr rfl⟩
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact hnd.2.1 (heq ▸ hmem)
      | succ i' =>
        cases j with
        | zero =>
          exfalso
          have hmem : (rest[i']'(by simp at hi; omega)).2 ∈ pairsVerts rest :=
            (mem_pairsVerts7 rest _).mpr ⟨_, List.getElem_mem _, Or.inr rfl⟩
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact hnd.2.1 (heq.symm ▸ hmem)
        | succ j' =>
          congr 1
          exact ih hnd.2.2 (by simp at hi; omega) (by simp at hj; omega) heq
  have h_get_12_ne : ∀ {l : List (Fin (2 * m) × Fin (2 * m))} (hnd : (pairsVerts l).Nodup)
      {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      (l[i]'hi).1 ≠ (l[j]'hj).2 := by
    intro l
    induction l with
    | nil => intro _ i _ hi; cases hi
    | cons p rest ih =>
      intro hnd i j hi hj heq
      simp only [pairsVerts, List.nodup_cons] at hnd
      cases i with
      | zero =>
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero] at heq
          exact hnd.1 (heq ▸ List.mem_cons_self)
        | succ j' =>
          have hmem : (rest[j']'(by simp at hj; omega)).2 ∈ pairsVerts rest :=
            (mem_pairsVerts7 rest _).mpr ⟨_, List.getElem_mem _, Or.inr rfl⟩
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact hnd.1 (List.mem_cons_of_mem _ (heq ▸ hmem))
      | succ i' =>
        cases j with
        | zero =>
          have hmem : (rest[i']'(by simp at hi; omega)).1 ∈ pairsVerts rest :=
            (mem_pairsVerts7 rest _).mpr ⟨_, List.getElem_mem _, Or.inl rfl⟩
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact hnd.2.1 (heq.symm ▸ hmem)
        | succ j' =>
          exact ih hnd.2.2 (by simp at hi; omega) (by simp at hj; omega) heq
  have hf_inj : ∀ x y : Fin (2 * m), f x = f y → x = y := by
    intro x y hxy
    by_cases hx : x.val < 2 * t
    · by_cases hy : y.val < 2 * t
      · simp only [f, hx, hy, ↓reduceDIte] at hxy
        by_cases hex : x.val % 2 = 0 <;> by_cases hey : y.val % 2 = 0
        · simp only [hex, hey, ↓reduceIte] at hxy
          have hdiv := h_get_eq hverts_nd (by rw [hps_len]; omega) (by rw [hps_len]; omega) hxy
          exact Fin.ext (by omega)
        · simp only [hex, hey, ↓reduceIte] at hxy
          exact absurd hxy (h_get_12_ne hverts_nd (by rw [hps_len]; omega) (by rw [hps_len]; omega))
        · simp only [hex, hey, ↓reduceIte] at hxy
          exact absurd hxy.symm (h_get_12_ne hverts_nd (by rw [hps_len]; omega) (by rw [hps_len]; omega))
        · simp only [hex, hey, ↓reduceIte] at hxy
          have hdiv := h_get_eq2 hverts_nd (by rw [hps_len]; omega) (by rw [hps_len]; omega) hxy
          exact Fin.ext (by omega)
      · have hfx := hf_lt x hx
        have hfy := hf_ge y (by omega)
        rw [hxy, hfy] at hfx
        omega
    · by_cases hy : y.val < 2 * t
      · have hfy := hf_lt y hy
        have hfx := hf_ge x (by omega)
        rw [← hxy, hfx] at hfy
        omega
      · rw [hf_ge x (by omega), hf_ge y (by omega)] at hxy
        exact hxy
  let e := finEquivOfInjective f hf_inj
  have he_ge : ∀ u : Fin (2 * m), 2 * t ≤ u.val → e.toFun u = u ∧ e.invFun u = u := by
    intro u hu
    have hto : e.toFun u = u := hf_ge u hu
    refine ⟨hto, ?_⟩
    have hto' := congrArg e.invFun hto
    rw [e.left_inv u] at hto'
    exact hto'.symm
  have he_lt_iff : ∀ x : Fin (2 * m), x.val < 2 * t ↔ (e.toFun x).val < 2 * t := by
    intro x
    constructor
    · exact hf_lt x
    · intro hfx
      apply Classical.byContradiction
      intro hnot
      have hge := (he_ge x (by omega)).1
      rw [hge] at hfx
      omega
  have he_m1 : ∀ x : Fin (2 * m), x.val < 2 * t →
      e.toFun (m1Partner x) = M1'.partner (e.toFun x) := by
    intro x hx
    have hmx_lt : (m1Partner x).val < 2 * t := m1Partner_lt hx
    change f (m1Partner x) = M1'.partner (f x)
    simp only [f, hx, hmx_lt, ↓reduceDIte]
    have hdiv_x : x.val / 2 < ps.length := by dsimp [ps]; rw [hps_len]; omega
    by_cases hev : x.val % 2 = 0
    · have hm_div : (m1Partner x).val / 2 = x.val / 2 := by
        simp [m1Partner, hev]; omega
      have hm_mod : (m1Partner x).val % 2 ≠ 0 := by
        simp [m1Partner, hev]; omega
      simp only [hev, ↓reduceIte, hm_div, hm_mod]
      have hpr := hps_prop (ps[x.val / 2]'hdiv_x) (List.getElem_mem hdiv_x)
      exact hpr.2
    · have hm_div : (m1Partner x).val / 2 = x.val / 2 := by
        simp [m1Partner, hev]; omega
      have hm_mod : (m1Partner x).val % 2 = 0 := by
        simp [m1Partner, hev]; omega
      simp only [hev, ↓reduceIte, hm_div, hm_mod]
      have hpr := hps_prop (ps[x.val / 2]'hdiv_x) (List.getElem_mem hdiv_x)
      rw [hpr.2, M1'.involution]
  have he_inv_m1 : ∀ x : Fin (2 * m), x.val < 2 * t →
      m1Partner (e.invFun x) = e.invFun (M1'.partner x) := by
    intro x hx
    have hinv_lt : (e.invFun x).val < 2 * t := by
      rw [he_lt_iff (e.invFun x), e.right_inv x]
      exact hx
    have h1 := he_m1 (e.invFun x) hinv_lt
    rw [e.right_inv x] at h1
    have h2 := congrArg e.invFun h1
    rwa [e.left_inv] at h2
  have hno'' : ¬ admitsKStable (P'.reindex e) (m - 1) := fun h =>
    hno ((admitsKStable_reindex P' e (m - 1)).mp h)
  have hM1'' : ∀ i : Nat, (hi : i < t) →
      (P'.reindex e).rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      (P'.reindex e).rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1 := by
    intro i hi
    let a : Fin (2 * m) := ⟨2 * i, by omega⟩
    let b : Fin (2 * m) := ⟨2 * i + 1, by omega⟩
    have ha_lt : a.val < 2 * t := by dsimp [a]; omega
    have hm1_a : m1Partner a = b := Fin.ext (by simp [m1Partner, a, b])
    have he_b : e.toFun b = M1'.partner (e.toFun a) := by
      rw [← hm1_a]; exact he_m1 a ha_lt
    have hea_lt : (e.toFun a).val < 2 * t := (he_lt_iff a).mp ha_lt
    change P'.rank (e.toFun a) (e.toFun b) ≤ m - 1 ∧ P'.rank (e.toFun b) (e.toFun a) ≤ m - 1
    rw [he_b]
    exact hM1'_H (e.toFun a) hea_lt
  have hUH'' : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ ((P'.reindex e).rank u v ≤ m - 1 ∧ (P'.reindex e).rank v u ≤ m - 1) := by
    intro u v hu huv
    have hgu := (he_ge u hu).1
    have hgv := (he_ge v (by omega)).1
    change ¬ (P'.rank (e.toFun u) (e.toFun v) ≤ m - 1 ∧ P'.rank (e.toFun v) (e.toFun u) ≤ m - 1)
    rw [hgu, hgv]
    exact hUH u v hu huv
  have hpiv'' : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ ((P'.reindex e).rank u a ≤ m - 1 ∧ (P'.reindex e).rank a u ≤ m - 1) := by
    intro u a hu ha
    have hgu := (he_ge u hu).1
    have hea := (he_lt_iff a).mp ha
    change ¬ (P'.rank (e.toFun u) (e.toFun a) ≤ m - 1 ∧ P'.rank (e.toFun a) (e.toFun u) ≤ m - 1)
    rw [hgu]
    exact hpiv u (e.toFun a) hu hea
  have hCaseIb'' : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      (P'.reindex e).rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1 := by
    intro u hu1 hu2
    have hgu := (he_ge u hu1).1
    have hgz := (he_ge ⟨2 * m - 1, by omega⟩ (by simp; omega)).1
    change P'.rank (e.toFun u) (e.toFun ⟨2 * m - 1, by omega⟩) = 2 * m - 1
    rw [hgu, hgz]
    exact hCaseIb u hu1 hu2
  exact ⟨e, he_ge, he_lt_iff, he_m1, he_inv_m1, hno'', hM1'', hUH'', hpiv'', hCaseIb''⟩

/-- Transported `even_H_square_forcing` for ANY `H_{m-1}[V₁]`-matching `M1'`. -/
theorem even_H_square_forcing_of_matching {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (M1' : Matching (2 * m))
    (hV1_cl : ∀ x : Fin (2 * m), x.val < 2 * t → (M1'.partner x).val < 2 * t ∧ M1'.partner x ≠ x)
    (hM1'_H : ∀ x : Fin (2 * m), x.val < 2 * t →
      P'.rank x (M1'.partner x) ≤ m - 1 ∧ P'.rank (M1'.partner x) x ≤ m - 1)
    (x y : Fin (2 * m)) (hx : x.val < 2 * t) (hy : y.val < 2 * t)
    (hne1 : x ≠ y) (hne2 : y ≠ M1'.partner x)
    (hxy : P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1) :
    P'.rank (M1'.partner x) (M1'.partner y) ≤ m - 1 ∧
    P'.rank (M1'.partner y) (M1'.partner x) ≤ m - 1 := by
  obtain ⟨e, _, he_lt, _, he_inv_m1, hno'', hM1'', hUH'', hpiv'', hCaseIb''⟩ :=
    relabel_M1 hm ht P' hno hUH hpiv hCaseIb M1' hV1_cl hM1'_H
  have hx' : (e.invFun x).val < 2 * t := by rw [he_lt, e.right_inv]; exact hx
  have hy' : (e.invFun y).val < 2 * t := by rw [he_lt, e.right_inv]; exact hy
  have hne1' : e.invFun x ≠ e.invFun y := fun h => hne1 (by
    have := congrArg e.toFun h; rwa [e.right_inv, e.right_inv] at this)
  have hne2' : e.invFun y ≠ m1Partner (e.invFun x) := fun h => hne2 (by
    rw [he_inv_m1 x hx] at h
    have := congrArg e.toFun h; rwa [e.right_inv, e.right_inv] at this)
  have hxy' : (P'.reindex e).rank (e.invFun x) (e.invFun y) ≤ m - 1 ∧
      (P'.reindex e).rank (e.invFun y) (e.invFun x) ≤ m - 1 := by
    change P'.rank (e.toFun (e.invFun x)) (e.toFun (e.invFun y)) ≤ m - 1 ∧
      P'.rank (e.toFun (e.invFun y)) (e.toFun (e.invFun x)) ≤ m - 1
    rw [e.right_inv, e.right_inv]
    exact hxy
  have hsq := even_H_square_forcing hm ht (P'.reindex e) hno'' hM1'' hUH'' hpiv'' hCaseIb''
    (e.invFun x) (e.invFun y) hx' hy' hne1' hne2' hxy'
  rw [he_inv_m1 x hx, he_inv_m1 y hy] at hsq
  change P'.rank (e.toFun (e.invFun (M1'.partner x))) (e.toFun (e.invFun (M1'.partner y))) ≤ m - 1 ∧
    P'.rank (e.toFun (e.invFun (M1'.partner y))) (e.toFun (e.invFun (M1'.partner x))) ≤ m - 1 at hsq
  rwa [e.right_inv, e.right_inv] at hsq

/-- Transported `even_no_zin` for ANY `H_{m-1}[V₁]`-matching `M1'`. -/
theorem even_no_zin_of_matching {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (M1' : Matching (2 * m))
    (hV1_cl : ∀ x : Fin (2 * m), x.val < 2 * t → (M1'.partner x).val < 2 * t ∧ M1'.partner x ≠ x)
    (hM1'_H : ∀ x : Fin (2 * m), x.val < 2 * t →
      P'.rank x (M1'.partner x) ≤ m - 1 ∧ P'.rank (M1'.partner x) x ≤ m - 1)
    (a : Fin (2 * m)) (ha : a.val < 2 * t) :
    m ≤ P'.rank a ⟨2 * m - 1, by omega⟩ := by
  obtain ⟨e, he_ge, he_lt, _, _, hno'', hM1'', hUH'', hpiv'', hCaseIb''⟩ :=
    relabel_M1 hm ht P' hno hUH hpiv hCaseIb M1' hV1_cl hM1'_H
  have ha' : (e.invFun a).val < 2 * t := by rw [he_lt, e.right_inv]; exact ha
  have hres := even_no_zin hm ht (P'.reindex e) hno'' hM1'' hUH'' hpiv'' hCaseIb'' (e.invFun a) ha'
  have hz : e.toFun ⟨2 * m - 1, by omega⟩ = ⟨2 * m - 1, by omega⟩ :=
    (he_ge ⟨2 * m - 1, by omega⟩ (by simp; omega)).1
  change m ≤ P'.rank (e.toFun (e.invFun a)) (e.toFun ⟨2 * m - 1, by omega⟩) at hres
  rwa [e.right_inv, hz] at hres

/-- Transported `even_Hm_bridge_forcing` for ANY `H_{m-1}[V₁]`-matching `M1'`. -/
theorem even_Hm_bridge_forcing_of_matching {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (M1' : Matching (2 * m))
    (hV1_cl : ∀ x : Fin (2 * m), x.val < 2 * t → (M1'.partner x).val < 2 * t ∧ M1'.partner x ≠ x)
    (hM1'_H : ∀ x : Fin (2 * m), x.val < 2 * t →
      P'.rank x (M1'.partner x) ≤ m - 1 ∧ P'.rank (M1'.partner x) x ≤ m - 1)
    (v1 u0 : Fin (2 * m)) (hv1 : v1.val < 2 * t) (hu0_1 : 2 * t ≤ u0.val) (hu0_2 : u0.val < 2 * m - 1)
    (hu0_v1 : P'.rank u0 v1 ≤ m - 1) (hv1_u0 : P'.rank v1 u0 = m) :
    P'.rank v1 (M1'.partner v1) = 1 ∧
    (∀ y : Fin (2 * m), y.val < 2 * t → y ≠ v1 → y ≠ M1'.partner v1 →
      ¬ (P'.rank (M1'.partner v1) y ≤ m - 1 ∧ P'.rank y (M1'.partner v1) ≤ m - 1)) := by
  obtain ⟨e, he_ge, he_lt, _, he_inv_m1, hno'', hM1'', hUH'', hpiv'', hCaseIb''⟩ :=
    relabel_M1 hm ht P' hno hUH hpiv hCaseIb M1' hV1_cl hM1'_H
  have hv1' : (e.invFun v1).val < 2 * t := by rw [he_lt, e.right_inv]; exact hv1
  have hu0_eq : e.invFun u0 = u0 := (he_ge u0 hu0_1).2
  have hu0_to : e.toFun u0 = u0 := (he_ge u0 hu0_1).1
  have hu0_v1' : (P'.reindex e).rank u0 (e.invFun v1) ≤ m - 1 := by
    change P'.rank (e.toFun u0) (e.toFun (e.invFun v1)) ≤ m - 1
    rwa [hu0_to, e.right_inv]
  have hv1_u0' : (P'.reindex e).rank (e.invFun v1) u0 = m := by
    change P'.rank (e.toFun (e.invFun v1)) (e.toFun u0) = m
    rwa [hu0_to, e.right_inv]
  have hres := even_Hm_bridge_forcing hm ht (P'.reindex e) hno'' hM1'' hUH'' hpiv'' hCaseIb''
    (e.invFun v1) u0 hv1' hu0_1 hu0_2 hu0_v1' hv1_u0'
  dsimp only at hres
  rw [he_inv_m1 v1 hv1] at hres
  refine ⟨?_, ?_⟩
  · have h1 := hres.1
    change P'.rank (e.toFun (e.invFun v1)) (e.toFun (e.invFun (M1'.partner v1))) = 1 at h1
    rwa [e.right_inv, e.right_inv] at h1
  · intro y hy hy1 hy2 ⟨hr1, hr2⟩
    have hy' : (e.invFun y).val < 2 * t := by rw [he_lt, e.right_inv]; exact hy
    have hy1' : e.invFun y ≠ e.invFun v1 := fun h => hy1 (by
      have := congrArg e.toFun h; rwa [e.right_inv, e.right_inv] at this)
    have hy2' : e.invFun y ≠ e.invFun (M1'.partner v1) := fun h => hy2 (by
      have := congrArg e.toFun h; rwa [e.right_inv, e.right_inv] at this)
    apply hres.2.1 (e.invFun y) hy' hy1' hy2'
    change P'.rank (e.toFun (e.invFun (M1'.partner v1))) (e.toFun (e.invFun y)) ≤ m - 1 ∧
      P'.rank (e.toFun (e.invFun y)) (e.toFun (e.invFun (M1'.partner v1))) ≤ m - 1
    rw [e.right_inv, e.right_inv]
    exact ⟨hr1, hr2⟩

/-- Transported `r = 1` `0-Asym` contradiction for ANY `H_{m-1}[V₁]`-matching `M1'`. -/
theorem even_r1_0asym_kill_of_matching {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (M1' : Matching (2 * m))
    (hV1_cl : ∀ x : Fin (2 * m), x.val < 2 * t → (M1'.partner x).val < 2 * t ∧ M1'.partner x ≠ x)
    (hM1'_H : ∀ x : Fin (2 * m), x.val < 2 * t →
      P'.rank x (M1'.partner x) ≤ m - 1 ∧ P'.rank (M1'.partner x) x ≤ m - 1)
    (u0 v1 : Fin (2 * m)) (hu0_1 : 2 * t ≤ u0.val) (hu0_2 : u0.val < 2 * m - 1)
    (hv1 : v1.val < 2 * t)
    (hv1_bd_u0 : P'.rank v1 u0 ≤ 2 * m - 2)
    (hno_u0_wr : ¬ (P'.rank u0 (M1'.partner v1) + (m - 1) ≤ P'.rank u0 v1 ∧
                    P'.rank (M1'.partner v1) u0 + (m - 1) ≤ P'.rank (M1'.partner v1) ⟨2 * m - 1, by omega⟩))
    (hno_v1_z : ¬ (P'.rank v1 ⟨2 * m - 1, by omega⟩ + (m - 1) ≤ P'.rank v1 u0 ∧
                   P'.rank ⟨2 * m - 1, by omega⟩ v1 + (m - 1) ≤ P'.rank ⟨2 * m - 1, by omega⟩ (M1'.partner v1)))
    (hno_v1_wr : ¬ (P'.rank v1 (M1'.partner v1) + (m - 1) ≤ P'.rank v1 u0 ∧
                    P'.rank (M1'.partner v1) v1 + (m - 1) ≤ P'.rank (M1'.partner v1) ⟨2 * m - 1, by omega⟩)) :
    False := by
  obtain ⟨e, he_ge, he_lt, _, he_inv_m1, hno'', hM1'', hUH'', hpiv'', hCaseIb''⟩ :=
    relabel_M1 hm ht P' hno hUH hpiv hCaseIb M1' hV1_cl hM1'_H
  obtain ⟨f, hf_prop, hf_inj, hf_surj⟩ :=
    caseIb_rank1_bijection5 hm ht (P'.reindex e) hno'' hM1'' hUH'' hpiv'' hCaseIb''
  have hv1' : (e.invFun v1).val < 2 * t := by rw [he_lt, e.right_inv]; exact hv1
  have hu0_to : e.toFun u0 = u0 := (he_ge u0 hu0_1).1
  have hz_to : e.toFun ⟨2 * m - 1, by omega⟩ = ⟨2 * m - 1, by omega⟩ :=
    (he_ge ⟨2 * m - 1, by omega⟩ (by simp; omega)).1
  have hm1_eq : m1Partner (e.invFun v1) = e.invFun (M1'.partner v1) := he_inv_m1 v1 hv1
  let v1' := e.invFun v1
  let b' := e.invFun (M1'.partner v1)
  have hr_ii : ∀ a b : Fin (2 * m), (P'.reindex e).rank (e.invFun a) (e.invFun b) = P'.rank a b := by
    intro a b; dsimp [PrefProfile.reindex]; rw [e.right_inv, e.right_inv]
  have hr_iu : ∀ a u : Fin (2 * m), 2 * t ≤ u.val →
      (P'.reindex e).rank (e.invFun a) u = P'.rank a u := by
    intro a u hu; dsimp [PrefProfile.reindex]; rw [e.right_inv, (he_ge u hu).1]
  have hr_ui : ∀ u a : Fin (2 * m), 2 * t ≤ u.val →
      (P'.reindex e).rank u (e.invFun a) = P'.rank u a := by
    intro u a hu; dsimp [PrefProfile.reindex]; rw [(he_ge u hu).1, e.right_inv]
  have hz_ge : 2 * t ≤ (⟨2 * m - 1, by omega⟩ : Fin (2 * m)).val := by simp; omega
  have hne : v1' ≠ b' := by
    dsimp only [v1', b']
    rw [← hm1_eq]
    exact (m1Partner_ne_self7 _).symm
  let p0' : Fin (2 * m) × Fin (2 * m) := (v1', b')
  have hno_u0_wr' : ¬ ((P'.reindex e).rank u0 (lastW p0' []) + (m - 1) ≤ (P'.reindex e).rank u0 p0'.1 ∧
      (P'.reindex e).rank (lastW p0' []) u0 + (m - 1) ≤
        (P'.reindex e).rank (lastW p0' []) ⟨2 * m - 1, by omega⟩) := by
    change ¬ ((P'.reindex e).rank u0 b' + (m - 1) ≤ (P'.reindex e).rank u0 v1' ∧
      (P'.reindex e).rank b' u0 + (m - 1) ≤ (P'.reindex e).rank b' ⟨2 * m - 1, by omega⟩)
    rw [hr_ui u0 (M1'.partner v1) hu0_1, hr_ui u0 v1 hu0_1,
        hr_iu (M1'.partner v1) u0 hu0_1, hr_iu (M1'.partner v1) ⟨2 * m - 1, by omega⟩ hz_ge]
    exact hno_u0_wr
  have hno_v1_z' : ¬ ((P'.reindex e).rank p0'.1 ⟨2 * m - 1, by omega⟩ + (m - 1) ≤ (P'.reindex e).rank p0'.1 u0 ∧
      (P'.reindex e).rank ⟨2 * m - 1, by omega⟩ p0'.1 + (m - 1) ≤
        (P'.reindex e).rank ⟨2 * m - 1, by omega⟩ (lastW p0' [])) := by
    change ¬ ((P'.reindex e).rank v1' ⟨2 * m - 1, by omega⟩ + (m - 1) ≤ (P'.reindex e).rank v1' u0 ∧
      (P'.reindex e).rank ⟨2 * m - 1, by omega⟩ v1' + (m - 1) ≤
        (P'.reindex e).rank ⟨2 * m - 1, by omega⟩ b')
    rw [hr_iu v1 ⟨2 * m - 1, by omega⟩ hz_ge, hr_iu v1 u0 hu0_1,
        hr_ui ⟨2 * m - 1, by omega⟩ v1 hz_ge, hr_ui ⟨2 * m - 1, by omega⟩ (M1'.partner v1) hz_ge]
    exact hno_v1_z
  have hno_v1_wr' : ¬ ((P'.reindex e).rank p0'.1 (lastW p0' []) + (m - 1) ≤ (P'.reindex e).rank p0'.1 u0 ∧
      (P'.reindex e).rank (lastW p0' []) p0'.1 + (m - 1) ≤
        (P'.reindex e).rank (lastW p0' []) ⟨2 * m - 1, by omega⟩) := by
    change ¬ ((P'.reindex e).rank v1' b' + (m - 1) ≤ (P'.reindex e).rank v1' u0 ∧
      (P'.reindex e).rank b' v1' + (m - 1) ≤ (P'.reindex e).rank b' ⟨2 * m - 1, by omega⟩)
    rw [hr_ii v1 (M1'.partner v1), hr_iu v1 u0 hu0_1,
        hr_ii (M1'.partner v1) v1, hr_iu (M1'.partner v1) ⟨2 * m - 1, by omega⟩ hz_ge]
    exact hno_v1_wr
  have hp0_mem' : ∀ p ∈ p0' :: [], p.1.val < 2 * t ∧ p.2 = m1Partner p.1 := fun p hp => by
    rw [List.mem_singleton.mp hp]; exact ⟨hv1', hm1_eq.symm⟩
  have hnd' : (pairsVerts (p0' :: [])).Nodup := by simp [pairsVerts, p0', hne]
  have hbr' : ∀ ab ∈ internalBridges p0' [],
      (P'.reindex e).rank ab.1 ab.2 ≤ m - 1 ∧ (P'.reindex e).rank ab.2 ab.1 ≤ m - 1 := fun ab hab => by
    simp [internalBridges] at hab
  have hbd_v1u0' : (P'.reindex e).rank p0'.1 u0 ≤ 2 * m - 2 := by
    change (P'.reindex e).rank v1' u0 ≤ 2 * m - 2
    rw [hr_iu v1 u0 hu0_1]; exact hv1_bd_u0
  apply hno''
  exact admitsKStable_of_zeroAsym_altPath_multicycle hm ht (P'.reindex e) hM1'' hpiv'' hCaseIb''
    f hf_prop hf_inj hf_surj u0 hu0_1 hu0_2 p0' []
    hp0_mem' hnd' hbr' hbd_v1u0' hno_u0_wr' hno_v1_z' hno_v1_wr'

private theorem even_r2_1asym_kill_std {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P'' : PrefProfile (2 * m)) (hno'' : ¬ admitsKStable P'' (m - 1))
    (hM1'' : ∀ i : Nat, (hi : i < t) →
      P''.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P''.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hpiv'' : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P''.rank u a ≤ m - 1 ∧ P''.rank a u ≤ m - 1))
    (hCaseIb'' : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P''.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (f : Fin (2 * m) → Fin (2 * m))
    (hf_prop : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      2 * t ≤ (f u).val ∧ (f u).val < 2 * m - 1 ∧ f u ≠ u ∧ f (f u) ≠ u ∧
      P''.rank u (f u) = m ∧ P''.rank (f u) u = 1 ∧
      ∀ w : Fin (2 * m), 2 * t ≤ w.val → w.val < 2 * m - 1 → w ≠ u → w ≠ f u →
        m ≤ P''.rank (f u) w)
    (hf_inj : ∀ u1 u2 : Fin (2 * m), 2 * t ≤ u1.val → u1.val < 2 * m - 1 →
      2 * t ≤ u2.val → u2.val < 2 * m - 1 → f u1 = f u2 → u1 = u2)
    (hf_surj : ∀ v : Fin (2 * m), 2 * t ≤ v.val → v.val < 2 * m - 1 →
      ∃ u : Fin (2 * m), 2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ f u = v)
    (u0 y' w' b' mw' : Fin (2 * m))
    (hu0_1 : 2 * t ≤ u0.val) (hu0_2 : u0.val < 2 * m - 1)
    (hy_lt' : y'.val < 2 * t) (hmw_lt' : mw'.val < 2 * t)
    (hm1_mw' : w' = m1Partner mw') (hm1_y' : b' = m1Partner y')
    (hnd' : (pairsVerts ((mw', w') :: [(y', b')])).Nodup)
    (hwy_le' : P''.rank w' y' ≤ m - 1) (hyw_bd' : P''.rank y' w' ≤ 2 * m - 2)
    (hmw_u0_bd' : P''.rank mw' u0 ≤ 2 * m - 2)
    (hno_u0_b' : ¬ (P''.rank u0 b' + (m - 1) ≤ P''.rank u0 mw' ∧
                    P''.rank b' u0 + (m - 1) ≤ P''.rank b' ⟨2 * m - 1, by omega⟩))
    (hno_mw_z' : ¬ (P''.rank mw' ⟨2 * m - 1, by omega⟩ + (m - 1) ≤ P''.rank mw' u0 ∧
                    P''.rank ⟨2 * m - 1, by omega⟩ mw' + (m - 1) ≤ P''.rank ⟨2 * m - 1, by omega⟩ b'))
    (hno_mw_b' : ¬ (P''.rank mw' b' + (m - 1) ≤ P''.rank mw' u0 ∧
                    P''.rank b' mw' + (m - 1) ≤ P''.rank b' ⟨2 * m - 1, by omega⟩))
    (hno_u0_y' : ¬ (P''.rank u0 y' + (m - 1) ≤ P''.rank u0 mw' ∧
                    P''.rank y' u0 + (m - 1) ≤ P''.rank y' w'))
    (hno_mw_y' : ¬ (P''.rank mw' y' + (m - 1) ≤ P''.rank mw' u0 ∧
                    P''.rank y' mw' + (m - 1) ≤ P''.rank y' w'))
    (hno_y_b' : ¬ (P''.rank y' b' + (m - 1) ≤ P''.rank y' w' ∧
                   P''.rank b' y' + (m - 1) ≤ P''.rank b' ⟨2 * m - 1, by omega⟩))
    (hno_y_z' : ¬ (P''.rank y' ⟨2 * m - 1, by omega⟩ + (m - 1) ≤ P''.rank y' w' ∧
                   P''.rank ⟨2 * m - 1, by omega⟩ y' + (m - 1) ≤ P''.rank ⟨2 * m - 1, by omega⟩ b')) :
    False := by
  apply hno''
  refine admitsKStable_of_oneAsym_altPath_multicycle hm ht P'' hM1'' hpiv'' hCaseIb''
    f hf_prop hf_inj hf_surj u0 hu0_1 hu0_2 (mw', w') [(y', b')] ?_ hnd' (some (y', w'))
    ?_ ?_ ?_ hmw_u0_bd' ?_ ?_ ?_ ?_
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨hmw_lt', hm1_mw'⟩
    · rw [List.mem_singleton.mp hp']; exact ⟨hy_lt', hm1_y'⟩
  · intro q p hqp
    rcases Option.some.inj hqp with ⟨rfl, rfl⟩
    right; simp [internalBridges]
  · intro q p hqp
    rcases Option.some.inj hqp with ⟨rfl, rfl⟩
    exact hyw_bd'
  · intro ab hab
    simp only [internalBridges, List.mem_singleton] at hab
    rw [hab]
    exact Or.inr ⟨y', w', rfl, Or.inr ⟨rfl, rfl, hwy_le'⟩⟩
  · simpa [lastW] using hno_u0_b'
  · simpa [lastW] using hno_mw_z'
  · simpa [lastW] using hno_mw_b'
  · intro q p hqp
    rcases Option.some.inj hqp with ⟨rfl, rfl⟩
    refine ⟨hno_u0_y', hno_mw_y', ?_, ?_⟩
    · simpa [lastW] using hno_y_b'
    · simpa [lastW] using hno_y_z'

private theorem lt_two_mul_sub1 {m : Nat} (hm : 3 ≤ m) : 2 * m - 1 < 2 * m := by
  omega

private theorem two_mul_t_le_sub1 {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2) :
    2 * t ≤ (⟨2 * m - 1, lt_two_mul_sub1 hm⟩ : Fin (2 * m)).val := by
  simp; omega

/-- Transported `r = 2` `1-Asym` contradiction for ANY `H_{m-1}[V₁]`-matching `M1'`
    with `p0 = (M1'.partner w, w)`, `ps = [(y, M1'.partner y)]`, `qOpt = some (y, w)`. -/
theorem even_r2_1asym_kill_of_matching {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (M1' : Matching (2 * m))
    (hV1_cl : ∀ x : Fin (2 * m), x.val < 2 * t → (M1'.partner x).val < 2 * t ∧ M1'.partner x ≠ x)
    (hM1'_H : ∀ x : Fin (2 * m), x.val < 2 * t →
      P'.rank x (M1'.partner x) ≤ m - 1 ∧ P'.rank (M1'.partner x) x ≤ m - 1)
    (u0 y w : Fin (2 * m)) (hu0_1 : 2 * t ≤ u0.val) (hu0_2 : u0.val < 2 * m - 1)
    (hy : y.val < 2 * t) (hw : w.val < 2 * t)
    (hwy_ne : w ≠ y) (hwb_ne : w ≠ M1'.partner y)
    (hwy_le : P'.rank w y ≤ m - 1) (hyw_bd : P'.rank y w ≤ 2 * m - 2)
    (hmw_u0_bd : P'.rank (M1'.partner w) u0 ≤ 2 * m - 2)
    (hno_u0_b : ¬ (P'.rank u0 (M1'.partner y) + (m - 1) ≤ P'.rank u0 (M1'.partner w) ∧
                   P'.rank (M1'.partner y) u0 + (m - 1) ≤ P'.rank (M1'.partner y) ⟨2 * m - 1, by omega⟩))
    (hno_mw_z : ¬ (P'.rank (M1'.partner w) ⟨2 * m - 1, by omega⟩ + (m - 1) ≤ P'.rank (M1'.partner w) u0 ∧
                   P'.rank ⟨2 * m - 1, by omega⟩ (M1'.partner w) + (m - 1) ≤
                     P'.rank ⟨2 * m - 1, by omega⟩ (M1'.partner y)))
    (hno_mw_b : ¬ (P'.rank (M1'.partner w) (M1'.partner y) + (m - 1) ≤ P'.rank (M1'.partner w) u0 ∧
                   P'.rank (M1'.partner y) (M1'.partner w) + (m - 1) ≤
                     P'.rank (M1'.partner y) ⟨2 * m - 1, by omega⟩))
    (hno_u0_y : ¬ (P'.rank u0 y + (m - 1) ≤ P'.rank u0 (M1'.partner w) ∧
                   P'.rank y u0 + (m - 1) ≤ P'.rank y w))
    (hno_mw_y : ¬ (P'.rank (M1'.partner w) y + (m - 1) ≤ P'.rank (M1'.partner w) u0 ∧
                   P'.rank y (M1'.partner w) + (m - 1) ≤ P'.rank y w))
    (hno_y_b : ¬ (P'.rank y (M1'.partner y) + (m - 1) ≤ P'.rank y w ∧
                  P'.rank (M1'.partner y) y + (m - 1) ≤ P'.rank (M1'.partner y) ⟨2 * m - 1, by omega⟩))
    (hno_y_z : ¬ (P'.rank y ⟨2 * m - 1, by omega⟩ + (m - 1) ≤ P'.rank y w ∧
                  P'.rank ⟨2 * m - 1, by omega⟩ y + (m - 1) ≤
                    P'.rank ⟨2 * m - 1, by omega⟩ (M1'.partner y))) :
    False := by
  obtain ⟨e, he_ge, he_lt, _, he_inv_m1, hno'', hM1'', hUH'', hpiv'', hCaseIb''⟩ :=
    relabel_M1 hm ht P' hno hUH hpiv hCaseIb M1' hV1_cl hM1'_H
  obtain ⟨P'', hP''⟩ : ∃ P'' : PrefProfile (2 * m), P'' = P'.reindex e := ⟨_, rfl⟩
  rw [← hP''] at hno'' hM1'' hUH'' hpiv'' hCaseIb''
  obtain ⟨f, hf_prop, hf_inj, hf_surj⟩ :=
    caseIb_rank1_bijection5 hm ht P'' hno'' hM1'' hUH'' hpiv'' hCaseIb''
  obtain ⟨y', hy'⟩ : ∃ y' : Fin (2 * m), y' = e.invFun y := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : Fin (2 * m), w' = e.invFun w := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : Fin (2 * m), b' = e.invFun (M1'.partner y) := ⟨_, rfl⟩
  obtain ⟨mw', hmw'⟩ : ∃ mw' : Fin (2 * m), mw' = e.invFun (M1'.partner w) := ⟨_, rfl⟩
  have hy_lt' : y'.val < 2 * t := by rw [hy', he_lt, e.right_inv]; exact hy
  have hw_lt' : w'.val < 2 * t := by rw [hw', he_lt, e.right_inv]; exact hw
  have hmw_lt' : mw'.val < 2 * t := by rw [hmw', he_lt, e.right_inv]; exact (hV1_cl w hw).1
  have hm1_w' : m1Partner w' = mw' := by rw [hw', hmw']; exact he_inv_m1 w hw
  have hm1_mw' : m1Partner mw' = w' := by rw [← hm1_w', m1Partner_involution]
  have hm1_y' : m1Partner y' = b' := by rw [hy', hb']; exact he_inv_m1 y hy
  have hwy'_ne : w' ≠ y' := fun h => hwy_ne (by
    have := congrArg e.toFun h; rw [hw', hy', e.right_inv, e.right_inv] at this; exact this)
  have hwb'_ne : w' ≠ b' := fun h => hwb_ne (by
    have := congrArg e.toFun h; rw [hw', hb', e.right_inv, e.right_inv] at this; exact this)
  have hmw_w'_ne : mw' ≠ w' := by rw [← hm1_w']; exact m1Partner_ne_self7 w'
  have hy_b'_ne : y' ≠ b' := by rw [← hm1_y']; exact (m1Partner_ne_self7 y').symm
  have hmw_y'_ne : mw' ≠ y' := fun h => hwb'_ne (by
    have := congrArg m1Partner h; rwa [hm1_mw', hm1_y'] at this)
  have hmw_b'_ne : mw' ≠ b' := fun h => hwy'_ne (by
    have := congrArg m1Partner h; rwa [hm1_mw', ← hm1_y', m1Partner_involution] at this)
  have hr_ii : ∀ a b : Fin (2 * m), P''.rank (e.invFun a) (e.invFun b) = P'.rank a b := by
    intro a b; rw [hP'']; dsimp [PrefProfile.reindex]; rw [e.right_inv, e.right_inv]
  have hr_iu : ∀ a u : Fin (2 * m), 2 * t ≤ u.val →
      P''.rank (e.invFun a) u = P'.rank a u := by
    intro a u hu; rw [hP'']; dsimp [PrefProfile.reindex]; rw [e.right_inv, (he_ge u hu).1]
  have hr_ui : ∀ u a : Fin (2 * m), 2 * t ≤ u.val →
      P''.rank u (e.invFun a) = P'.rank u a := by
    intro u a hu; rw [hP'']; dsimp [PrefProfile.reindex]; rw [(he_ge u hu).1, e.right_inv]
  have hz_ge := two_mul_t_le_sub1 hm ht
  have hno_u0_b' : ¬ (P''.rank u0 b' + (m - 1) ≤ P''.rank u0 mw' ∧
      P''.rank b' u0 + (m - 1) ≤ P''.rank b' ⟨2 * m - 1, lt_two_mul_sub1 hm⟩) := by
    rw [hb', hmw', hr_ui u0 (M1'.partner y) hu0_1, hr_ui u0 (M1'.partner w) hu0_1,
        hr_iu (M1'.partner y) u0 hu0_1, hr_iu (M1'.partner y) ⟨2 * m - 1, lt_two_mul_sub1 hm⟩ hz_ge]
    exact hno_u0_b
  have hno_mw_z' : ¬ (P''.rank mw' ⟨2 * m - 1, lt_two_mul_sub1 hm⟩ + (m - 1) ≤ P''.rank mw' u0 ∧
      P''.rank ⟨2 * m - 1, lt_two_mul_sub1 hm⟩ mw' + (m - 1) ≤ P''.rank ⟨2 * m - 1, lt_two_mul_sub1 hm⟩ b') := by
    rw [hmw', hb', hr_iu (M1'.partner w) ⟨2 * m - 1, lt_two_mul_sub1 hm⟩ hz_ge, hr_iu (M1'.partner w) u0 hu0_1,
        hr_ui ⟨2 * m - 1, lt_two_mul_sub1 hm⟩ (M1'.partner w) hz_ge, hr_ui ⟨2 * m - 1, lt_two_mul_sub1 hm⟩ (M1'.partner y) hz_ge]
    exact hno_mw_z
  have hno_mw_b' : ¬ (P''.rank mw' b' + (m - 1) ≤ P''.rank mw' u0 ∧
      P''.rank b' mw' + (m - 1) ≤ P''.rank b' ⟨2 * m - 1, lt_two_mul_sub1 hm⟩) := by
    rw [hmw', hb', hr_ii (M1'.partner w) (M1'.partner y), hr_iu (M1'.partner w) u0 hu0_1,
        hr_ii (M1'.partner y) (M1'.partner w), hr_iu (M1'.partner y) ⟨2 * m - 1, lt_two_mul_sub1 hm⟩ hz_ge]
    exact hno_mw_b
  have hwy_le' : P''.rank w' y' ≤ m - 1 := by
    rw [hw', hy', hr_ii w y]; exact hwy_le
  have hyw_bd' : P''.rank y' w' ≤ 2 * m - 2 := by
    rw [hy', hw', hr_ii y w]; exact hyw_bd
  have hmw_u0_bd' : P''.rank mw' u0 ≤ 2 * m - 2 := by
    rw [hmw', hr_iu (M1'.partner w) u0 hu0_1]; exact hmw_u0_bd
  have hnd' : (pairsVerts ((mw', w') :: [(y', b')])).Nodup := by
    simp only [pairsVerts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, and_true, List.nodup_nil]
    exact ⟨⟨hmw_w'_ne, hmw_y'_ne, hmw_b'_ne⟩, ⟨hwy'_ne, hwb'_ne⟩, hy_b'_ne⟩
  have hno_u0_y' : ¬ (P''.rank u0 y' + (m - 1) ≤ P''.rank u0 mw' ∧
      P''.rank y' u0 + (m - 1) ≤ P''.rank y' w') := by
    rw [hy', hmw', hw', hr_ui u0 y hu0_1, hr_ui u0 (M1'.partner w) hu0_1, hr_iu y u0 hu0_1, hr_ii y w]
    exact hno_u0_y
  have hno_mw_y' : ¬ (P''.rank mw' y' + (m - 1) ≤ P''.rank mw' u0 ∧
      P''.rank y' mw' + (m - 1) ≤ P''.rank y' w') := by
    rw [hmw', hy', hw', hr_ii (M1'.partner w) y, hr_iu (M1'.partner w) u0 hu0_1, hr_ii y (M1'.partner w), hr_ii y w]
    exact hno_mw_y
  have hno_y_b' : ¬ (P''.rank y' b' + (m - 1) ≤ P''.rank y' w' ∧
      P''.rank b' y' + (m - 1) ≤ P''.rank b' ⟨2 * m - 1, lt_two_mul_sub1 hm⟩) := by
    rw [hy', hb', hw', hr_ii y (M1'.partner y), hr_ii y w, hr_ii (M1'.partner y) y, hr_iu (M1'.partner y) ⟨2 * m - 1, lt_two_mul_sub1 hm⟩ hz_ge]
    exact hno_y_b
  have hno_y_z' : ¬ (P''.rank y' ⟨2 * m - 1, lt_two_mul_sub1 hm⟩ + (m - 1) ≤ P''.rank y' w' ∧
      P''.rank ⟨2 * m - 1, lt_two_mul_sub1 hm⟩ y' + (m - 1) ≤ P''.rank ⟨2 * m - 1, lt_two_mul_sub1 hm⟩ b') := by
    rw [hy', hw', hb', hr_iu y ⟨2 * m - 1, lt_two_mul_sub1 hm⟩ hz_ge, hr_ii y w,
        hr_ui ⟨2 * m - 1, lt_two_mul_sub1 hm⟩ y hz_ge, hr_ui ⟨2 * m - 1, lt_two_mul_sub1 hm⟩ (M1'.partner y) hz_ge]
    exact hno_y_z
  exact even_r2_1asym_kill_std hm ht P'' hno'' hM1'' hpiv'' hCaseIb''
    f hf_prop hf_inj hf_surj u0 y' w' b' mw' hu0_1 hu0_2 hy_lt' hmw_lt' hm1_mw'.symm hm1_y'.symm
    hnd' hwy_le' hyw_bd' hmw_u0_bd' hno_u0_b' hno_mw_z' hno_mw_b'
    hno_u0_y' hno_mw_y' hno_y_b' hno_y_z'

/-! ### 2. `swapM1` Helpers & Breakthrough 7A-1: `even_H_component_dichotomy` -/

private theorem rank_diag_gt_m_sub1 {m : Nat} (hm : 3 ≤ m) {P' : PrefProfile (2 * m)}
    {x : Fin (2 * m)} (hle : P'.rank x x ≤ m - 1) : False := by
  have h := P'.valid.1 x
  omega

def swapM1Fun {N : Nat} (M : Matching N) (x y : Fin N) (z : Fin N) : Fin N :=
  if z = x then y
  else if z = y then x
  else if z = M.partner x then M.partner y
  else if z = M.partner y then M.partner x
  else M.partner z

private theorem swapM1Fun_spec {N : Nat} (M : Matching N) (x y : Fin N) (hne1 : x ≠ y)
    (hne2 : y ≠ M.partner x) (hne3 : M.partner x ≠ x) (hne4 : M.partner y ≠ y) :
    swapM1Fun M x y x = y ∧
    swapM1Fun M x y y = x ∧
    swapM1Fun M x y (M.partner x) = M.partner y ∧
    swapM1Fun M x y (M.partner y) = M.partner x ∧
    (∀ z : Fin N, z ≠ x → z ≠ y → z ≠ M.partner x → z ≠ M.partner y →
      swapM1Fun M x y z = M.partner z) := by
  have hx_nmy : x ≠ M.partner y := fun h => hne2 (by
    have := congrArg M.partner h; rw [M.involution y] at this; exact this.symm)
  have hmx_nmy : M.partner x ≠ M.partner y := fun h => hne1 (by
    have := congrArg M.partner h; rw [M.involution x, M.involution y] at this; exact this)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [swapM1Fun]
  · simp [swapM1Fun, hne1.symm]
  · simp [swapM1Fun, hne3, hne2.symm]
  · simp only [swapM1Fun, hx_nmy.symm, hne4, hmx_nmy.symm, ↓reduceIte]
  · intro z h1 h2 h3 h4
    simp only [swapM1Fun, h1, h2, h3, h4, ↓reduceIte]

/-- Perform a 4-cycle swap on a matching `M`, replacing `{x, M x}` and `{y, M y}`
    with `{x, y}` and `{M x, M y}` when `x, y, M x, M y` are pairwise distinct. -/
def swapM1 {N : Nat} (M : Matching N) (x y : Fin N) (hne1 : x ≠ y) (hne2 : y ≠ M.partner x)
    (hne3 : M.partner x ≠ x) (hne4 : M.partner y ≠ y) : Matching N where
  partner := swapM1Fun M x y
  involution z := by
    have hsp := swapM1Fun_spec M x y hne1 hne2 hne3 hne4
    by_cases hzx : z = x
    · rw [hzx, hsp.1, hsp.2.1]
    · by_cases hzy : z = y
      · rw [hzy, hsp.2.1, hsp.1]
      · by_cases hzmx : z = M.partner x
        · rw [hzmx, hsp.2.2.1, hsp.2.2.2.1]
        · by_cases hzmy : z = M.partner y
          · rw [hzmy, hsp.2.2.2.1, hsp.2.2.1]
          · have hMz_x : M.partner z ≠ x := fun h => hzmx (by
              have := congrArg M.partner h; rw [M.involution z] at this; exact this)
            have hMz_y : M.partner z ≠ y := fun h => hzmy (by
              have := congrArg M.partner h; rw [M.involution z] at this; exact this)
            have hMz_mx : M.partner z ≠ M.partner x := fun h => hzx (by
              have := congrArg M.partner h; rw [M.involution z, M.involution x] at this; exact this)
            have hMz_my : M.partner z ≠ M.partner y := fun h => hzy (by
              have := congrArg M.partner h; rw [M.involution z, M.involution y] at this; exact this)
            rw [hsp.2.2.2.2 z hzx hzy hzmx hzmy, hsp.2.2.2.2 (M.partner z) hMz_x hMz_y hMz_mx hMz_my,
              M.involution z]

private theorem swapM1_spec {N : Nat} (M : Matching N) (x y : Fin N) (hne1 : x ≠ y)
    (hne2 : y ≠ M.partner x) (hne3 : M.partner x ≠ x) (hne4 : M.partner y ≠ y) :
    (swapM1 M x y hne1 hne2 hne3 hne4).partner x = y ∧
    (swapM1 M x y hne1 hne2 hne3 hne4).partner y = x ∧
    (swapM1 M x y hne1 hne2 hne3 hne4).partner (M.partner x) = M.partner y ∧
    (swapM1 M x y hne1 hne2 hne3 hne4).partner (M.partner y) = M.partner x ∧
    (∀ z : Fin N, z ≠ x → z ≠ y → z ≠ M.partner x → z ≠ M.partner y →
      (swapM1 M x y hne1 hne2 hne3 hne4).partner z = M.partner z) :=
  swapM1Fun_spec M x y hne1 hne2 hne3 hne4

/-- Standard matching `M₁` as a `Matching (2 * m)` (pairing `2i ↔ 2i + 1` on `V₁`, fixing `U`). -/
def stdM1Matching (m t : Nat) (_ht : 2 * t ≤ 2 * m) : Matching (2 * m) where
  partner x := if x.val < 2 * t then m1Partner x else x
  involution x := by
    by_cases hx : x.val < 2 * t
    · have hmx := m1Partner_lt hx
      simp [hx, hmx, m1Partner_involution x]
    · simp [hx]

private theorem stdM1Matching_V1_cl {m t : Nat} (ht : 2 * t ≤ 2 * m) :
    ∀ x : Fin (2 * m), x.val < 2 * t →
      ((stdM1Matching m t ht).partner x).val < 2 * t ∧ (stdM1Matching m t ht).partner x ≠ x := by
  intro x hx
  simp only [stdM1Matching, hx, ↓reduceIte]
  exact ⟨m1Partner_lt hx, m1Partner_ne_self7 x⟩

private theorem stdM1Matching_H {m t : Nat} (ht : 2 * t ≤ 2 * m) (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1) :
    ∀ x : Fin (2 * m), x.val < 2 * t →
      P'.rank x ((stdM1Matching m t ht).partner x) ≤ m - 1 ∧
      P'.rank ((stdM1Matching m t ht).partner x) x ≤ m - 1 := by
  intro x hx
  simp only [stdM1Matching, hx, ↓reduceIte]
  exact m1Partner_pair_ranks7 ht P' hM1 hx

/-- **2-Step Closure Law on `H_{m-1}[V₁]`**:
    For ANY `H_{m-1}[V₁]`-matching `M1'` and `x, y, w ∈ V₁`, if `x ~ y` and `y ~ w` in `H_{m-1}[V₁]`
    and `w ∉ {x, M1'.partner x}`, then `x ~ M1'.partner w` and `M1'.partner x ~ w` in `H_{m-1}[V₁]`. -/
theorem two_step_closure_of_matching {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (M1' : Matching (2 * m))
    (hV1_cl : ∀ x : Fin (2 * m), x.val < 2 * t → (M1'.partner x).val < 2 * t ∧ M1'.partner x ≠ x)
    (hM1'_H : ∀ x : Fin (2 * m), x.val < 2 * t →
      P'.rank x (M1'.partner x) ≤ m - 1 ∧ P'.rank (M1'.partner x) x ≤ m - 1)
    (x y w : Fin (2 * m)) (hx : x.val < 2 * t) (hy : y.val < 2 * t) (hw : w.val < 2 * t)
    (hxy_ne : x ≠ y) (hyw_ne : y ≠ w) (hw_nx : w ≠ x) (hw_nmx : w ≠ M1'.partner x)
    (hxy : P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1)
    (hyw : P'.rank y w ≤ m - 1 ∧ P'.rank w y ≤ m - 1) :
    (P'.rank x (M1'.partner w) ≤ m - 1 ∧ P'.rank (M1'.partner w) x ≤ m - 1) ∧
    (P'.rank (M1'.partner x) w ≤ m - 1 ∧ P'.rank w (M1'.partner x) ≤ m - 1) := by
  by_cases hy_mx : y = M1'.partner x
  · rw [hy_mx] at hy hyw_ne hyw
    have hsq := even_H_square_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hV1_cl hM1'_H
      (M1'.partner x) w hy hw hyw_ne (by rw [M1'.involution x]; exact hw_nx) hyw
    rw [M1'.involution x] at hsq
    exact ⟨hsq, hyw⟩
  · by_cases hw_my : w = M1'.partner y
    · subst hw_my
      have hsq := even_H_square_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hV1_cl hM1'_H
        x y hx hy hxy_ne hy_mx hxy
      rw [M1'.involution y]
      exact ⟨hxy, hsq⟩
    · have hmx_ne : M1'.partner x ≠ x := (hV1_cl x hx).2
      have hmy_ne : M1'.partner y ≠ y := (hV1_cl y hy).2
      let M1'' := swapM1 M1' x y hxy_ne hy_mx hmx_ne hmy_ne
      have hsp := swapM1_spec M1' x y hxy_ne hy_mx hmx_ne hmy_ne
      have hsq_xy := even_H_square_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hV1_cl hM1'_H
        x y hx hy hxy_ne hy_mx hxy
      have hV1_cl'' : ∀ z : Fin (2 * m), z.val < 2 * t →
          (M1''.partner z).val < 2 * t ∧ M1''.partner z ≠ z := by
        intro z hz
        by_cases hzx : z = x
        · rw [hzx, hsp.1]; exact ⟨hy, hxy_ne.symm⟩
        · by_cases hzy : z = y
          · rw [hzy, hsp.2.1]; exact ⟨hx, hxy_ne⟩
          · by_cases hzmx : z = M1'.partner x
            · rw [hzmx, hsp.2.2.1]
              exact ⟨(hV1_cl y hy).1, fun h => hxy_ne (by
                have := congrArg M1'.partner h; rw [M1'.involution y, M1'.involution x] at this; exact this.symm)⟩
            · by_cases hzmy : z = M1'.partner y
              · rw [hzmy, hsp.2.2.2.1]
                exact ⟨(hV1_cl x hx).1, fun h => hxy_ne (by
                  have := congrArg M1'.partner h; rw [M1'.involution x, M1'.involution y] at this; exact this)⟩
              · rw [hsp.2.2.2.2 z hzx hzy hzmx hzmy]
                exact hV1_cl z hz
      have hM1''_H : ∀ z : Fin (2 * m), z.val < 2 * t →
          P'.rank z (M1''.partner z) ≤ m - 1 ∧ P'.rank (M1''.partner z) z ≤ m - 1 := by
        intro z hz
        by_cases hzx : z = x
        · rw [hzx, hsp.1]; exact hxy
        · by_cases hzy : z = y
          · rw [hzy, hsp.2.1]; exact ⟨hxy.2, hxy.1⟩
          · by_cases hzmx : z = M1'.partner x
            · rw [hzmx, hsp.2.2.1]; exact hsq_xy
            · by_cases hzmy : z = M1'.partner y
              · rw [hzmy, hsp.2.2.2.1]; exact ⟨hsq_xy.2, hsq_xy.1⟩
              · rw [hsp.2.2.2.2 z hzx hzy hzmx hzmy]
                exact hM1'_H z hz
      have hw_nmy' : w ≠ M1''.partner y := by rw [hsp.2.1]; exact hw_nx
      have hw_M1'' : M1''.partner w = M1'.partner w := by
        apply hsp.2.2.2.2 w hw_nx hyw_ne.symm hw_nmx hw_my
      have h1 := even_H_square_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb M1'' hV1_cl'' hM1''_H
        y w hy hw hyw_ne hw_nmy' hyw
      rw [hsp.2.1, hw_M1''] at h1
      have hmw_lt : (M1'.partner w).val < 2 * t := (hV1_cl w hw).1
      have hx_nmw : M1'.partner w ≠ x := fun h => hw_nmx (by
        have := congrArg M1'.partner h; rwa [M1'.involution w] at this)
      have hx_nmw' : M1'.partner w ≠ M1'.partner x := fun h => hw_nx (by
        have := congrArg M1'.partner h; rwa [M1'.involution w, M1'.involution x] at this)
      have h2 := even_H_square_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hV1_cl hM1'_H
        x (M1'.partner w) hx hmw_lt hx_nmw.symm hx_nmw' h1
      rw [M1'.involution w] at h2
      exact ⟨h1, h2⟩

/-- Walk reachability in `H_{m-1}[V₁]`. -/
inductive ReachInH {m : Nat} (P' : PrefProfile (2 * m)) (t : Nat) :
    Fin (2 * m) → Fin (2 * m) → Prop where
  | refl (x : Fin (2 * m)) : x.val < 2 * t → ReachInH P' t x x
  | step {x y z : Fin (2 * m)} : ReachInH P' t x y → z.val < 2 * t →
      y ≠ z → P'.rank y z ≤ m - 1 → P'.rank z y ≤ m - 1 → ReachInH P' t x z

private theorem reachInH_left_lt {m t : Nat} {P' : PrefProfile (2 * m)} {x y : Fin (2 * m)}
    (h : ReachInH P' t x y) : x.val < 2 * t := by
  induction h with
  | refl hx => exact hx
  | step _ _ _ _ _ ih => exact ih

private theorem reachInH_right_lt {m t : Nat} {P' : PrefProfile (2 * m)} {x y : Fin (2 * m)}
    (h : ReachInH P' t x y) : y.val < 2 * t := by
  induction h with
  | refl hx => exact hx
  | step _ hz _ _ _ _ => exact hz

private theorem reachInH_trans {m t : Nat} {P' : PrefProfile (2 * m)} {x y z : Fin (2 * m)}
    (h1 : ReachInH P' t x y) (h2 : ReachInH P' t y z) : ReachInH P' t x z := by
  induction h2 with
  | refl _ => exact h1
  | step _ hz hne h1' h2' ih => exact ReachInH.step ih hz hne h1' h2'

private theorem reachInH_symm {m t : Nat} {P' : PrefProfile (2 * m)} {x y : Fin (2 * m)}
    (h : ReachInH P' t x y) : ReachInH P' t y x := by
  induction h with
  | refl hx => exact ReachInH.refl _ hx
  | @step y' z' hxy hz hne h1 h2 ih =>
    have hy : ReachInH P' t z' y' := ReachInH.step (ReachInH.refl z' hz) (reachInH_right_lt hxy) hne.symm h2 h1
    exact reachInH_trans hy ih

private theorem half_adj_of_reachInH {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    {x y : Fin (2 * m)} (hreach : ReachInH P' t x y) (hne : x ≠ y) :
    (P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1) ∨
    (P'.rank x (m1Partner y) ≤ m - 1 ∧ P'.rank (m1Partner y) x ≤ m - 1) := by
  have htV : 2 * t ≤ 2 * m := by omega
  let stdM := stdM1Matching m t htV
  have hcl := stdM1Matching_V1_cl htV
  have hMH := stdM1Matching_H htV P' hM1
  induction hreach with
  | refl _ => exact absurd rfl hne
  | @step y' z' hxy' hz' hyz' hr1 hr2 ih =>
    have hx_lt : x.val < 2 * t := reachInH_left_lt hxy'
    have hy'_lt : y'.val < 2 * t := reachInH_right_lt hxy'
    by_cases hxy'_eq : x = y'
    · subst hxy'_eq; exact Or.inl ⟨hr1, hr2⟩
    · rcases ih hxy'_eq with hxy'_adj | hxmy'_adj
      · by_cases hz_mx : z' = m1Partner x
        · subst hz_mx
          left
          exact m1Partner_pair_ranks7 htV P' hM1 hx_lt
        · right
          have h2 := two_step_closure_of_matching hm ht P' hno hUH hpiv hCaseIb stdM hcl hMH
            x y' z' hx_lt hy'_lt hz' hxy'_eq hyz' hne.symm (by simpa [stdM, stdM1Matching, hx_lt] using hz_mx)
            hxy'_adj ⟨hr1, hr2⟩
          simpa [stdM, stdM1Matching, hz'] using h2.1
      · by_cases hz_my' : z' = m1Partner y'
        · subst hz_my'; exact Or.inl hxmy'_adj
        · have hsq := even_H_square_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb stdM hcl hMH
            y' z' hy'_lt hz' hyz' (by simpa [stdM, stdM1Matching, hy'_lt] using hz_my') ⟨hr1, hr2⟩
          simp only [stdM, stdM1Matching, hy'_lt, hz', ↓reduceIte] at hsq
          have hmy'_lt : (m1Partner y').val < 2 * t := m1Partner_lt hy'_lt
          have hmz'_lt : (m1Partner z').val < 2 * t := m1Partner_lt hz'
          have hmy'_mz'_ne : m1Partner y' ≠ m1Partner z' := fun h => hyz' (by
            have := congrArg m1Partner h; rwa [m1Partner_involution y', m1Partner_involution z'] at this)
          by_cases hmz'_x : m1Partner z' = x
          · have hz'_mx : z' = m1Partner x := by
              have := congrArg m1Partner hmz'_x; rwa [m1Partner_involution z'] at this
            subst hz'_mx
            left; exact m1Partner_pair_ranks7 htV P' hM1 hx_lt
          · by_cases hmz'_mx : m1Partner z' = m1Partner x
            · have hz'_x : z' = x := by
                have := congrArg m1Partner hmz'_mx; rwa [m1Partner_involution z', m1Partner_involution x] at this
              exact absurd hz'_x.symm hne
            · by_cases hx_my' : x = m1Partner y'
              · rw [← hx_my'] at hsq
                exact Or.inr hsq
              · have h2 := two_step_closure_of_matching hm ht P' hno hUH hpiv hCaseIb stdM hcl hMH
                  x (m1Partner y') (m1Partner z') hx_lt hmy'_lt hmz'_lt hx_my' hmy'_mz'_ne
                  (fun h => hmz'_x h) (by simpa [stdM, stdM1Matching, hx_lt] using hmz'_mx)
                  hxmy'_adj hsq
                simp only [stdM, stdM1Matching, hmz'_lt, ↓reduceIte, m1Partner_involution] at h2
                exact Or.inl h2.1

/-- **Breakthrough 7A-1 (`even_H_component_dichotomy`)**:
    Every `ReachInH`-connected component `C` of `H_{m-1}[V₁]` (`x0 ∈ V₁`, `C = {y ∈ V₁ | ReachInH x0 y}`)
    is EITHER:
    1. A complete clique `K_{2q}` (`∀ x ∈ C, ∀ y ∈ C, x ≠ y → x ~ y`), OR
    2. A complete balanced bipartite graph `K_{q, q}` (`C = L ⊔ R`, `|L| = |R|`,
       `m1Partner` swaps `L ↔ R`, every `L × R` pair is an `H_{m-1}`-edge, and no `L × L` or `R × R` pair is). -/
theorem even_H_component_dichotomy {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (C : List (Fin (2 * m))) (hC_nd : C.Nodup) (x0 : Fin (2 * m)) (hx0 : x0.val < 2 * t)
    (hC_iff : ∀ y : Fin (2 * m), y ∈ C ↔ y.val < 2 * t ∧ ReachInH P' t x0 y) :
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1) ∨
    (∃ L R : List (Fin (2 * m)), L.Nodup ∧ R.Nodup ∧ L.length = R.length ∧
      (∀ x ∈ L, x ∈ C) ∧ (∀ x ∈ R, x ∈ C) ∧
      (∀ x, x ∈ C ↔ x ∈ L ∨ x ∈ R) ∧
      (∀ x ∈ L, x ∉ R) ∧
      (∀ x ∈ L, m1Partner x ∈ R) ∧ (∀ x ∈ R, m1Partner x ∈ L) ∧
      (∀ x ∈ L, ∀ y ∈ R, x ≠ y ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1) ∧
      (∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ (P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1)) ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬ (P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))) := by
  have htV : 2 * t ≤ 2 * m := by omega
  let stdM := stdM1Matching m t htV
  have hcl := stdM1Matching_V1_cl htV
  have hMH := stdM1Matching_H htV P' hM1
  have hC_lt : ∀ x ∈ C, x.val < 2 * t := fun x hx => ((hC_iff x).mp hx).1
  have hC_reach_all : ∀ x ∈ C, ∀ y ∈ C, ReachInH P' t x y := fun x hx y hy =>
    reachInH_trans (reachInH_symm ((hC_iff x).mp hx).2) ((hC_iff y).mp hy).2
  have hC_m1 : ∀ x ∈ C, m1Partner x ∈ C := by
    intro x hx
    have hx_i := (hC_iff x).mp hx
    have hr := m1Partner_pair_ranks7 htV P' hM1 hx_i.1
    exact (hC_iff _).mpr ⟨m1Partner_lt hx_i.1,
      ReachInH.step hx_i.2 (m1Partner_lt hx_i.1) (m1Partner_ne_self7 x).symm hr.1 hr.2⟩
  by_cases hboth : ∃ u ∈ C, ∃ v ∈ C, v ≠ u ∧ v ≠ m1Partner u ∧
      (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1) ∧
      (P'.rank u (m1Partner v) ≤ m - 1 ∧ P'.rank (m1Partner v) u ≤ m - 1)
  · left
    obtain ⟨u, huC, v, hvC, hvu, hvm, huv, humv⟩ := hboth
    have hu_lt := hC_lt u huC
    have hv_lt := hC_lt v hvC
    have hmu_lt : (m1Partner u).val < 2 * t := m1Partner_lt hu_lt
    have hmv_lt : (m1Partner v).val < 2 * t := m1Partner_lt hv_lt
    have hmu_v : (P'.rank (m1Partner u) v ≤ m - 1 ∧ P'.rank v (m1Partner u) ≤ m - 1) := by
      have hsq := even_H_square_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb stdM hcl hMH
        u (m1Partner v) hu_lt hmv_lt
        (fun h => hvm (by have := congrArg m1Partner h; rw [m1Partner_involution v] at this; exact this.symm))
        (by simp [stdM, stdM1Matching, hu_lt]; exact fun h => hvu (by
          have := congrArg m1Partner h; rw [m1Partner_involution v, m1Partner_involution u] at this; exact this))
        humv
      simpa [stdM, stdM1Matching, hu_lt, hmv_lt, m1Partner_involution] using hsq
    have h_all_u : ∀ z ∈ C, z ≠ u → z ≠ m1Partner u →
        (P'.rank u z ≤ m - 1 ∧ P'.rank z u ≤ m - 1) ∧
        (P'.rank u (m1Partner z) ≤ m - 1 ∧ P'.rank (m1Partner z) u ≤ m - 1) := by
      intro z hzC hzu hzmu
      have hz_lt := hC_lt z hzC
      have hmz_lt : (m1Partner z).val < 2 * t := m1Partner_lt hz_lt
      have hadj_or := half_adj_of_reachInH hm ht P' hno hM1 hUH hpiv hCaseIb
        (hC_reach_all u huC z hzC) hzu.symm
      have hcore : ∀ w : Fin (2 * m), w.val < 2 * t → w ≠ u → w ≠ m1Partner u →
          (P'.rank u w ≤ m - 1 ∧ P'.rank w u ≤ m - 1) →
          (P'.rank u (m1Partner w) ≤ m - 1 ∧ P'.rank (m1Partner w) u ≤ m - 1) := by
        intro w hw_lt hwu hwmu huw
        by_cases hwv : w = v
        · subst hwv; exact humv
        · by_cases hwmv : w = m1Partner v
          · subst hwmv; rw [m1Partner_involution]; exact huv
          · have hvw := two_step_closure_of_matching hm ht P' hno hUH hpiv hCaseIb stdM hcl hMH
              v u w hv_lt hu_lt hw_lt hvu hwu.symm hwv
              (by simp [stdM, stdM1Matching, hv_lt]; exact hwmv) ⟨huv.2, huv.1⟩ huw
            have hmv_w := two_step_closure_of_matching hm ht P' hno hUH hpiv hCaseIb stdM hcl hMH
              (m1Partner v) u w hmv_lt hu_lt hw_lt
              (fun h => hvm (by have := congrArg m1Partner h; rw [m1Partner_involution v] at this; exact this))
              hwu.symm hwmv
              (by simp [stdM, stdM1Matching, hmv_lt, m1Partner_involution]; exact hwv)
              ⟨humv.2, humv.1⟩ huw
            simp only [stdM, stdM1Matching, hv_lt, hmv_lt, hw_lt, ↓reduceIte, m1Partner_involution] at hvw hmv_w
            have hmw_lt : (m1Partner w).val < 2 * t := m1Partner_lt hw_lt
            have hv_mw_ne : m1Partner w ≠ v := fun h => hwmv (by
              have := congrArg m1Partner h; rw [m1Partner_involution w] at this; exact this)
            have hw_mw_mu : m1Partner u ≠ m1Partner w := fun h => hwu (by
              have := congrArg m1Partner h; rw [m1Partner_involution u, m1Partner_involution w] at this; exact this.symm)
            have h2 := two_step_closure_of_matching hm ht P' hno hUH hpiv hCaseIb stdM hcl hMH
              (m1Partner w) v (m1Partner u) hmw_lt hv_lt hmu_lt hv_mw_ne hvm
              hw_mw_mu
              (by simp [stdM, stdM1Matching, hmw_lt, m1Partner_involution]; exact fun h => hwmu h.symm)
              ⟨hvw.1.2, hvw.1.1⟩ ⟨hmu_v.2, hmu_v.1⟩
            simp only [stdM, stdM1Matching, hmw_lt, hmu_lt, ↓reduceIte, m1Partner_involution] at h2
            exact ⟨h2.1.2, h2.1.1⟩
      rcases hadj_or with huz | humz
      · exact ⟨huz, hcore z hz_lt hzu hzmu huz⟩
      · have hmz_u : m1Partner z ≠ u := fun h => hzmu (by
          have := congrArg m1Partner h; rwa [m1Partner_involution z] at this)
        have hmz_mu : m1Partner z ≠ m1Partner u := fun h => hzu (by
          have := congrArg m1Partner h; rwa [m1Partner_involution z, m1Partner_involution u] at this)
        have h1 := hcore (m1Partner z) hmz_lt hmz_u hmz_mu humz
        rw [m1Partner_involution z] at h1
        exact ⟨h1, humz⟩
    intro x hxC y hyC hxy_ne
    have hx_lt := hC_lt x hxC
    have hy_lt := hC_lt y hyC
    by_cases hymx : y = m1Partner x
    · subst hymx; exact m1Partner_pair_ranks7 htV P' hM1 hx_lt
    · by_cases hxu : x = u
      · subst hxu
        exact (h_all_u y hyC hxy_ne.symm hymx).1
      · by_cases hxmu : x = m1Partner u
        · have hyu : y ≠ u := fun h => hymx (by rw [h, hxmu, m1Partner_involution])
          have h1 := (h_all_u y hyC hyu (by rw [← hxmu]; exact hxy_ne.symm)).2
          have hy_mu : y ≠ m1Partner u := fun h => hxy_ne (hxmu.trans h.symm)
          have hsq := even_H_square_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb stdM hcl hMH
            u (m1Partner y) hu_lt (m1Partner_lt hy_lt)
            (fun h => hy_mu (by have := congrArg m1Partner h; rw [m1Partner_involution y] at this; exact this.symm))
            (by simp [stdM, stdM1Matching, hu_lt]; exact fun h => hyu (by
              have := congrArg m1Partner h; rw [m1Partner_involution y, m1Partner_involution u] at this; exact this)) h1
          simp only [stdM, stdM1Matching, hu_lt, m1Partner_lt hy_lt, ↓reduceIte, m1Partner_involution] at hsq
          rwa [← hxmu] at hsq
        · by_cases hyu : y = u
          · subst hyu
            have h1 := (h_all_u x hxC hxu hxmu).1
            exact ⟨h1.2, h1.1⟩
          · by_cases hymu : y = m1Partner u
            · have h1 := (h_all_u x hxC hxu hxmu).2
              have hx_nmy : x ≠ m1Partner y := fun h => hymx (by
                have := congrArg m1Partner h; rw [m1Partner_involution y] at this; exact this.symm)
              have hsq := even_H_square_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb stdM hcl hMH
                u (m1Partner x) hu_lt (m1Partner_lt hx_lt)
                (fun h => hxmu (by have := congrArg m1Partner h; rw [m1Partner_involution x] at this; exact this.symm))
                (by simp [stdM, stdM1Matching, hu_lt]; exact fun h => hxu (by
                  have := congrArg m1Partner h; rw [m1Partner_involution x, m1Partner_involution u] at this; exact this)) h1
              simp only [stdM, stdM1Matching, hu_lt, m1Partner_lt hx_lt, ↓reduceIte, m1Partner_involution] at hsq
              rw [← hymu] at hsq
              exact ⟨hsq.2, hsq.1⟩
            · have hxu' := (h_all_u x hxC hxu hxmu).1
              have humy := (h_all_u y hyC hyu hymu).2
              have h2 := two_step_closure_of_matching hm ht P' hno hUH hpiv hCaseIb stdM hcl hMH
                x u (m1Partner y) hx_lt hu_lt (m1Partner_lt hy_lt) hxu
                (fun h => hymu (by have := congrArg m1Partner h; rw [m1Partner_involution y] at this; exact this.symm))
                (fun h => hymx (by have := congrArg m1Partner h; rw [m1Partner_involution y] at this; exact this))
                (by simp [stdM, stdM1Matching, hx_lt]; exact fun h => hxy_ne (by
                  have := congrArg m1Partner h; rw [m1Partner_involution y, m1Partner_involution x] at this; exact this.symm))
                ⟨hxu'.2, hxu'.1⟩ humy
              simp only [stdM, stdM1Matching, m1Partner_lt hy_lt, ↓reduceIte, m1Partner_involution] at h2
              exact h2.1
  · right
    have hno_both : ∀ u ∈ C, ∀ v ∈ C, v ≠ u → v ≠ m1Partner u →
        ¬ ((P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1) ∧
           (P'.rank u (m1Partner v) ≤ m - 1 ∧ P'.rank (m1Partner v) u ≤ m - 1)) := by
      intro u hu v hv h1 h2 hpair
      exact hboth ⟨u, hu, v, hv, h1, h2, hpair⟩
    have hx0C : x0 ∈ C := (hC_iff x0).mpr ⟨hx0, ReachInH.refl x0 hx0⟩
    letI := Classical.propDecidable
    let R := C.filter (fun y => decide (P'.rank x0 y ≤ m - 1 ∧ P'.rank y x0 ≤ m - 1))
    let L := C.filter (fun y => decide (P'.rank x0 (m1Partner y) ≤ m - 1 ∧ P'.rank (m1Partner y) x0 ≤ m - 1))
    have hR_nd : R.Nodup := hC_nd.filter _
    have hL_nd : L.Nodup := hC_nd.filter _
    have hx0_nR : x0 ∉ R := fun h => by
      have h1 := decide_eq_true_eq.mp (List.mem_filter.mp h).2
      exact rank_diag_gt_m_sub1 hm h1.1
    have hx0_L : x0 ∈ L := List.mem_filter.mpr ⟨hx0C, decide_eq_true_eq.mpr (m1Partner_pair_ranks7 htV P' hM1 hx0)⟩
    have hmx0_R : m1Partner x0 ∈ R := List.mem_filter.mpr ⟨hC_m1 x0 hx0C,
      decide_eq_true_eq.mpr (m1Partner_pair_ranks7 htV P' hM1 hx0)⟩
    have hmx0_nL : m1Partner x0 ∉ L := fun h => by
      have h1 := decide_eq_true_eq.mp (List.mem_filter.mp h).2
      rw [m1Partner_involution] at h1
      exact rank_diag_gt_m_sub1 hm h1.1
    have hdisj : ∀ x ∈ L, x ∉ R := by
      intro x hxL hxR
      have hne1 : x ≠ x0 := fun h => hx0_nR (h ▸ hxR)
      have hne2 : x ≠ m1Partner x0 := fun h => hmx0_nL (h ▸ hxL)
      have h1 := decide_eq_true_eq.mp (List.mem_filter.mp hxR).2
      have h2 := decide_eq_true_eq.mp (List.mem_filter.mp hxL).2
      exact hno_both x0 hx0C x (List.mem_filter.mp hxR).1 hne1 hne2 ⟨h1, h2⟩
    have hcov : ∀ x, x ∈ C ↔ x ∈ L ∨ x ∈ R := by
      intro x
      constructor
      · intro hxC
        by_cases hxx0 : x = x0
        · subst hxx0; exact Or.inl hx0_L
        · rcases half_adj_of_reachInH hm ht P' hno hM1 hUH hpiv hCaseIb
              (hC_reach_all x0 hx0C x hxC) (fun h => hxx0 h.symm) with hR | hL
          · exact Or.inr (List.mem_filter.mpr ⟨hxC, decide_eq_true_eq.mpr hR⟩)
          · exact Or.inl (List.mem_filter.mpr ⟨hxC, decide_eq_true_eq.mpr hL⟩)
      · rintro (h | h) <;> exact (List.mem_filter.mp h).1
    have hL_m1 : ∀ x ∈ L, m1Partner x ∈ R := by
      intro x hxL
      have hxC := (List.mem_filter.mp hxL).1
      have h2 := decide_eq_true_eq.mp (List.mem_filter.mp hxL).2
      exact List.mem_filter.mpr ⟨hC_m1 x hxC, decide_eq_true_eq.mpr h2⟩
    have hR_m1 : ∀ x ∈ R, m1Partner x ∈ L := by
      intro x hxR
      have hxC := (List.mem_filter.mp hxR).1
      have h1 := decide_eq_true_eq.mp (List.mem_filter.mp hxR).2
      refine List.mem_filter.mpr ⟨hC_m1 x hxC, decide_eq_true_eq.mpr ?_⟩
      rwa [m1Partner_involution]
    have hlen_eq : L.length = R.length := by
      have h1 : L.length ≤ R.length := by
        have hsub : ∀ z ∈ L.map m1Partner, z ∈ R := fun z hz => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz; exact hL_m1 x hx
        have hnd : (L.map m1Partner).Nodup := nodup_map_inj_on m1Partner hL_nd (fun a _ b _ h => by
          have := congrArg m1Partner h; rwa [m1Partner_involution a, m1Partner_involution b] at this)
        have hle := list_nodup_length_le hnd hsub
        rwa [List.length_map] at hle
      have h2 : R.length ≤ L.length := by
        have hsub : ∀ z ∈ R.map m1Partner, z ∈ L := fun z hz => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz; exact hR_m1 x hx
        have hnd : (R.map m1Partner).Nodup := nodup_map_inj_on m1Partner hR_nd (fun a _ b _ h => by
          have := congrArg m1Partner h; rwa [m1Partner_involution a, m1Partner_involution b] at this)
        have hle := list_nodup_length_le hnd hsub
        rwa [List.length_map] at hle
      exact Nat.le_antisymm h1 h2
    have hRR_no : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬ (P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1) := by
      intro x hxR y hyR hxy hrx
      have hxC := (List.mem_filter.mp hxR).1
      have hyC := (List.mem_filter.mp hyR).1
      have hxr := decide_eq_true_eq.mp (List.mem_filter.mp hxR).2
      have hyr := decide_eq_true_eq.mp (List.mem_filter.mp hyR).2
      by_cases hx_mx0 : x = m1Partner x0
      · subst hx_mx0
        have hy_nx0 : y ≠ x0 := fun h => hx0_nR (h ▸ hyR)
        have hsq := even_H_square_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb stdM hcl hMH
          (m1Partner x0) y (m1Partner_lt hx0) (hC_lt y hyC) hxy
          (by simp [stdM, stdM1Matching, m1Partner_lt hx0, m1Partner_involution]; exact hy_nx0) hrx
        simp only [stdM, stdM1Matching, m1Partner_lt hx0, hC_lt y hyC, ↓reduceIte, m1Partner_involution] at hsq
        exact hdisj y (List.mem_filter.mpr ⟨hyC, decide_eq_true_eq.mpr hsq⟩) hyR
      · have hy_nx0 : y ≠ x0 := fun h => hx0_nR (h ▸ hyR)
        have hy_nmx0 : y ≠ m1Partner x0 := by
          intro h
          subst h
          have hsq := even_H_square_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb stdM hcl hMH
            (m1Partner x0) x (m1Partner_lt hx0) (hC_lt x hxC) hxy.symm
            (by simp [stdM, stdM1Matching, m1Partner_lt hx0, m1Partner_involution]; exact fun h => hx0_nR (h ▸ hxR))
            ⟨hrx.2, hrx.1⟩
          simp only [stdM, stdM1Matching, m1Partner_lt hx0, hC_lt x hxC, ↓reduceIte, m1Partner_involution] at hsq
          exact hdisj x (List.mem_filter.mpr ⟨hxC, decide_eq_true_eq.mpr hsq⟩) hxR
        have h2 := two_step_closure_of_matching hm ht P' hno hUH hpiv hCaseIb stdM hcl hMH
          x0 x y hx0 (hC_lt x hxC) (hC_lt y hyC) (fun h => hx0_nR (h ▸ hxR)) hxy
          hy_nx0 (by simp [stdM, stdM1Matching, hx0]; exact hy_nmx0) hxr hrx
        simp only [stdM, stdM1Matching, hC_lt y hyC, ↓reduceIte] at h2
        exact hdisj y (List.mem_filter.mpr ⟨hyC, decide_eq_true_eq.mpr h2.1⟩) hyR
    have hLL_no : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ (P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1) := by
      intro x hxL y hyL hxy hrx
      have hx_lt := hC_lt x (List.mem_filter.mp hxL).1
      have hy_lt := hC_lt y (List.mem_filter.mp hyL).1
      by_cases hy_mx : y = m1Partner x
      · exact hdisj y hyL (hy_mx ▸ hL_m1 x hxL)
      · have hsq := even_H_square_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb stdM hcl hMH
          x y hx_lt hy_lt hxy (by simp [stdM, stdM1Matching, hx_lt]; exact hy_mx) hrx
        simp only [stdM, stdM1Matching, hx_lt, hy_lt, ↓reduceIte] at hsq
        exact hRR_no (m1Partner x) (hL_m1 x hxL) (m1Partner y) (hL_m1 y hyL) (fun h => hxy (by
          have := congrArg m1Partner h; rwa [m1Partner_involution x, m1Partner_involution y] at this)) hsq
    have hLR_yes : ∀ x ∈ L, ∀ y ∈ R, x ≠ y ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1 := by
      intro x hxL y hyR
      have hne : x ≠ y := fun h => hdisj x hxL (h ▸ hyR)
      refine ⟨hne, ?_⟩
      have hxC := (List.mem_filter.mp hxL).1
      have hyC := (List.mem_filter.mp hyR).1
      rcases half_adj_of_reachInH hm ht P' hno hM1 hUH hpiv hCaseIb
          (hC_reach_all x hxC y hyC) hne with hxy | hxmy
      · exact hxy
      · by_cases hx_my : x = m1Partner y
        · rw [hx_my]
          have hr := m1Partner_pair_ranks7 htV P' hM1 (hC_lt y hyC)
          exact ⟨hr.2, hr.1⟩
        · exact absurd hxmy (hLL_no x hxL (m1Partner y) (hR_m1 y hyR) hx_my)
    exact ⟨L, R, hL_nd, hR_nd, hlen_eq, fun x hx => (List.mem_filter.mp hx).1,
      fun x hx => (List.mem_filter.mp hx).1, hcov, hdisj, hL_m1, hR_m1, hLR_yes, hLL_no, hRR_no⟩

/-- Swap any `H_{m-1}[V₁]`-matching `M` at `{y, M.partner y}` and `{b, M.partner b}`
    (or keep `M` if `b = M.partner y`) whenever `y ~ b` in `H_{m-1}[V₁]`,
    preserving `H_{m-1}[V₁]`-validity via `even_H_square_forcing_of_matching`. -/
theorem exists_H_matching_swap {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hpiv : ∀ (u a : Fin (2 * m)), 2 * t ≤ u.val → a.val < 2 * t →
      ¬ (P'.rank u a ≤ m - 1 ∧ P'.rank a u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (M : Matching (2 * m))
    (hV1_cl : ∀ x : Fin (2 * m), x.val < 2 * t → (M.partner x).val < 2 * t ∧ M.partner x ≠ x)
    (hM_H : ∀ x : Fin (2 * m), x.val < 2 * t →
      P'.rank x (M.partner x) ≤ m - 1 ∧ P'.rank (M.partner x) x ≤ m - 1)
    {y b : Fin (2 * m)} (hy : y.val < 2 * t) (hb : b.val < 2 * t) (hyb_ne : y ≠ b)
    (hyb : P'.rank y b ≤ m - 1 ∧ P'.rank b y ≤ m - 1) :
    ∃ M' : Matching (2 * m),
      (∀ x : Fin (2 * m), x.val < 2 * t → (M'.partner x).val < 2 * t ∧ M'.partner x ≠ x) ∧
      (∀ x : Fin (2 * m), x.val < 2 * t →
        P'.rank x (M'.partner x) ≤ m - 1 ∧ P'.rank (M'.partner x) x ≤ m - 1) ∧
      M'.partner y = b ∧
      (∀ x : Fin (2 * m), x ≠ y → x ≠ b → x ≠ M.partner y → x ≠ M.partner b →
        M'.partner x = M.partner x) ∧
      (M.partner y ≠ b → M'.partner (M.partner y) = M.partner b ∧ M'.partner (M.partner b) = M.partner y) := by
  by_cases hbm : b = M.partner y
  · refine ⟨M, hV1_cl, hM_H, hbm.symm, fun _ _ _ _ _ => rfl, fun h => absurd hbm.symm h⟩
  · have hmy_ne : M.partner y ≠ y := (hV1_cl y hy).2
    have hmb_ne : M.partner b ≠ b := (hV1_cl b hb).2
    let M' := swapM1 M y b hyb_ne hbm hmy_ne hmb_ne
    have hsp := swapM1_spec M y b hyb_ne hbm hmy_ne hmb_ne
    have hsq := even_H_square_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb M hV1_cl hM_H
      y b hy hb hyb_ne hbm hyb
    refine ⟨M', ?_, ?_, hsp.1, hsp.2.2.2.2, fun _ => ⟨hsp.2.2.1, hsp.2.2.2.1⟩⟩
    · intro x hx
      by_cases hxy : x = y
      · rw [hxy, hsp.1]; exact ⟨hb, hyb_ne.symm⟩
      · by_cases hxb : x = b
        · rw [hxb, hsp.2.1]; exact ⟨hy, hyb_ne⟩
        · by_cases hxmy : x = M.partner y
          · rw [hxmy, hsp.2.2.1]
            exact ⟨(hV1_cl b hb).1, fun h => hyb_ne (by
              have := congrArg M.partner h; rw [M.involution b, M.involution y] at this; exact this.symm)⟩
          · by_cases hxmb : x = M.partner b
            · rw [hxmb, hsp.2.2.2.1]
              exact ⟨(hV1_cl y hy).1, fun h => hyb_ne (by
                have := congrArg M.partner h; rwa [M.involution y, M.involution b] at this)⟩
            · rw [hsp.2.2.2.2 x hxy hxb hxmy hxmb]; exact hV1_cl x hx
    · intro x hx
      by_cases hxy : x = y
      · rw [hxy, hsp.1]; exact hyb
      · by_cases hxb : x = b
        · rw [hxb, hsp.2.1]; exact ⟨hyb.2, hyb.1⟩
        · by_cases hxmy : x = M.partner y
          · rw [hxmy, hsp.2.2.1]; exact hsq
          · by_cases hxmb : x = M.partner b
            · rw [hxmb, hsp.2.2.2.1]; exact ⟨hsq.2, hsq.1⟩
            · rw [hsp.2.2.2.2 x hxy hxb hxmy hxmb]; exact hM_H x hx

theorem exists_H_matching_pair {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    {y b : Fin (2 * m)} (hy : y.val < 2 * t) (hb : b.val < 2 * t) (hyb_ne : y ≠ b)
    (hyb : P'.rank y b ≤ m - 1 ∧ P'.rank b y ≤ m - 1) :
    ∃ M1' : Matching (2 * m),
      (∀ x : Fin (2 * m), x.val < 2 * t → (M1'.partner x).val < 2 * t ∧ M1'.partner x ≠ x) ∧
      (∀ x : Fin (2 * m), x.val < 2 * t →
        P'.rank x (M1'.partner x) ≤ m - 1 ∧ P'.rank (M1'.partner x) x ≤ m - 1) ∧
      M1'.partner y = b ∧
      (∀ x : Fin (2 * m), x ≠ y → x ≠ b → x ≠ m1Partner y → x ≠ m1Partner b →
        M1'.partner x = (stdM1Matching m t (by omega)).partner x) := by
  have htV : 2 * t ≤ 2 * m := by omega
  obtain ⟨M1', hcl, hMH, hyb', hout, _⟩ :=
    exists_H_matching_swap hm ht P' hno hUH hpiv hCaseIb (stdM1Matching m t htV)
      (stdM1Matching_V1_cl htV) (stdM1Matching_H htV P' hM1) hy hb hyb_ne hyb
  refine ⟨M1', hcl, hMH, hyb', fun x h1 h2 h3 h4 => hout x h1 h2 ?_ ?_⟩
  · simpa [stdM1Matching, hy] using h3
  · simpa [stdM1Matching, hb] using h4

/-- In a bipartite component `C = L ⊔ R`, for ANY `y ≠ w ∈ L` and `a' ≠ b ∈ R`,
    there exists an `H_{m-1}[V₁]`-matching `M1''` with `M1''.partner y = a'` and `M1''.partner w = b`,
    matching `stdM` outside `L ∪ R`. -/
theorem exists_H_matching_bipartite_two_pairs {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (L R : List (Fin (2 * m)))
    (hL_lt : ∀ x ∈ L, x.val < 2 * t) (hR_lt : ∀ x ∈ R, x.val < 2 * t)
    (hdisj : ∀ x ∈ L, x ∉ R)
    (hL_m1 : ∀ x ∈ L, m1Partner x ∈ R) (hR_m1 : ∀ x ∈ R, m1Partner x ∈ L)
    (hLR_yes : ∀ x ∈ L, ∀ y ∈ R, x ≠ y ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1)
    {y w a' b : Fin (2 * m)} (hy : y ∈ L) (hw : w ∈ L) (ha' : a' ∈ R) (hb : b ∈ R)
    (hyw : y ≠ w) (hab : a' ≠ b) :
    ∃ M1'' : Matching (2 * m),
      (∀ x : Fin (2 * m), x.val < 2 * t → (M1''.partner x).val < 2 * t ∧ M1''.partner x ≠ x) ∧
      (∀ x : Fin (2 * m), x.val < 2 * t →
        P'.rank x (M1''.partner x) ≤ m - 1 ∧ P'.rank (M1''.partner x) x ≤ m - 1) ∧
      M1''.partner y = a' ∧ M1''.partner w = b ∧
      (∀ x : Fin (2 * m), x ∉ L → x ∉ R →
        M1''.partner x = (stdM1Matching m t (by omega)).partner x) := by
  have htV : 2 * t ≤ 2 * m := by omega
  let stdM := stdM1Matching m t htV
  have hy_lt := hL_lt y hy
  have hw_lt := hL_lt w hw
  have ha'_lt := hR_lt a' ha'
  have hb_lt := hR_lt b hb
  have hy_a' := hLR_yes y hy a' ha'
  have hw_b := hLR_yes w hw b hb
  obtain ⟨M1', hcl1, hMH1, hya', hout1, hsw1⟩ :=
    exists_H_matching_swap hm ht P' hno hUH hpiv hCaseIb stdM
      (stdM1Matching_V1_cl htV) (stdM1Matching_H htV P' hM1) hy_lt ha'_lt hy_a'.1 hy_a'.2
  have hM1'_LR : (∀ x ∈ L, M1'.partner x ∈ R) ∧ (∀ x ∈ R, M1'.partner x ∈ L) := by
    have h_pres : ∀ x : Fin (2 * m),
        (x ∈ L → M1'.partner x ∈ R) ∧ (x ∈ R → M1'.partner x ∈ L) := by
      intro x
      by_cases hxy : x = y
      · exact ⟨fun _ => hxy ▸ hya' ▸ ha', fun hxR => absurd (hxy ▸ hy) (fun h => hdisj _ h hxR)⟩
      · by_cases hxa' : x = a'
        · have h1 : M1'.partner a' = y := by rw [← hya', M1'.involution y]
          exact ⟨fun hxL => absurd (hxa' ▸ ha') (hdisj x hxL), fun _ => hxa' ▸ h1 ▸ hy⟩
        · by_cases h_eq : stdM.partner y = a'
          · have hxmy : x ≠ stdM.partner y := by rwa [h_eq]
            have hxma' : x ≠ stdM.partner a' := by
              intro h; apply hxy; rw [h, ← h_eq, stdM.involution y]
            have he := hout1 x hxy hxa' hxmy hxma'
            rw [he]
            exact ⟨fun hxL => by simp [stdM, stdM1Matching, hL_lt x hxL]; exact hL_m1 x hxL,
              fun hxR => by simp [stdM, stdM1Matching, hR_lt x hxR]; exact hR_m1 x hxR⟩
          · have hsw := hsw1 h_eq
            by_cases hxmy : x = stdM.partner y
            · have hmy_R : stdM.partner y ∈ R := by
                simpa [stdM, stdM1Matching, hy_lt] using hL_m1 y hy
              have hma'_L : stdM.partner a' ∈ L := by
                simpa [stdM, stdM1Matching, ha'_lt] using hR_m1 a' ha'
              rw [hxmy, hsw.1]
              exact ⟨fun hxL => absurd hmy_R (hdisj _ (hxmy ▸ hxL)), fun _ => hma'_L⟩
            · by_cases hxma' : x = stdM.partner a'
              · have hmy_R : stdM.partner y ∈ R := by
                  simpa [stdM, stdM1Matching, hy_lt] using hL_m1 y hy
                have hma'_L : stdM.partner a' ∈ L := by
                  simpa [stdM, stdM1Matching, ha'_lt] using hR_m1 a' ha'
                rw [hxma', hsw.2]
                exact ⟨fun _ => hmy_R, fun hxR => absurd hma'_L (fun h => hdisj _ h (hxma' ▸ hxR))⟩
              · rw [hout1 x hxy hxa' hxmy hxma']
                exact ⟨fun hxL => by simp [stdM, stdM1Matching, hL_lt x hxL]; exact hL_m1 x hxL,
                  fun hxR => by simp [stdM, stdM1Matching, hR_lt x hxR]; exact hR_m1 x hxR⟩
    exact ⟨fun x hx => (h_pres x).1 hx, fun x hx => (h_pres x).2 hx⟩
  obtain ⟨M1'', hcl2, hMH2, hwb', hout2, _⟩ :=
    exists_H_matching_swap hm ht P' hno hUH hpiv hCaseIb M1' hcl1 hMH1 hw_lt hb_lt hw_b.1 hw_b.2
  have hy_nM1'w : y ≠ M1'.partner w := fun h => hdisj y hy (h ▸ hM1'_LR.1 w hw)
  have hy_nM1'b : y ≠ M1'.partner b := by
    intro h
    have hyb' : a' = b := by rw [← hya', h, M1'.involution b]
    exact hab hyb'
  have ha'_nM1'w : a' ≠ M1'.partner w := by
    intro h
    have hwy : w = y := by
      have := congrArg M1'.partner h
      rw [M1'.involution w, ← hya', M1'.involution y] at this
      exact this.symm
    exact hyw hwy.symm
  have ha'_nM1'b : a' ≠ M1'.partner b := fun h => hdisj _ (hM1'_LR.2 b hb) (h ▸ ha')
  have hya'' : M1''.partner y = a' := by
    rw [hout2 y hyw (fun h => hdisj y hy (h ▸ hb)) hy_nM1'w hy_nM1'b, hya']
  refine ⟨M1'', hcl2, hMH2, hya'', hwb', fun x hxL hxR => ?_⟩
  have h1 : x ≠ y := fun h => hxL (h ▸ hy)
  have h2 : x ≠ w := fun h => hxL (h ▸ hw)
  have h3 : x ≠ a' := fun h => hxR (h ▸ ha')
  have h4 : x ≠ b := fun h => hxR (h ▸ hb)
  have h5 : x ≠ stdM.partner y := fun h => hxR (by
    rw [h]; simpa [stdM, stdM1Matching, hy_lt] using hL_m1 y hy)
  have h6 : x ≠ stdM.partner a' := fun h => hxL (by
    rw [h]; simpa [stdM, stdM1Matching, ha'_lt] using hR_m1 a' ha')
  have h7 : x ≠ M1'.partner w := fun h => hxR (h ▸ hM1'_LR.1 w hw)
  have h8 : x ≠ M1'.partner b := fun h => hxL (h ▸ hM1'_LR.2 b hb)
  rw [hout2 x h2 h4 h7 h8, hout1 x h1 h3 h5 h6]

/-! ### 3. Breakthrough 7A-2: Tail Forcing & 5-Class `d_{in}^{nonH}` Bounds -/

private theorem exists_u0_rank_le_2m2_7 {m t : Nat} (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (a : Fin (2 * m)) (ha : a.val < 2 * t) :
    ∃ u0 : Fin (2 * m), 2 * t ≤ u0.val ∧ u0.val < 2 * m - 1 ∧ P'.rank a u0 ≤ 2 * m - 2 := by
  let u1 : Fin (2 * m) := ⟨2 * t, by omega⟩
  let u2 : Fin (2 * m) := ⟨2 * t + 1, by omega⟩
  have hu12 : u1 ≠ u2 := fun h => by have := congrArg Fin.val h; simp [u1, u2] at this
  have hau1 : u1 ≠ a := fun h => by have := congrArg Fin.val h; simp [u1] at this; omega
  have hau2 : u2 ≠ a := fun h => by have := congrArg Fin.val h; simp [u2] at this; omega
  by_cases h1 : P'.rank a u1 ≤ 2 * m - 2
  · exact ⟨u1, by simp [u1], by simp [u1]; omega, h1⟩
  · have hbd1 := (P'.valid.2.1 a u1 hau1).2
    have hbd2 := (P'.valid.2.1 a u2 hau2).2
    have heq1 : P'.rank a u1 = 2 * m - 1 := by omega
    have hne2 : P'.rank a u2 ≠ 2 * m - 1 := fun h => hu12 (P'.valid.2.2 a u1 u2 (heq1.trans h.symm))
    exact ⟨u2, by simp [u2], by simp [u2]; omega, by omega⟩

/-- **Unconditional `z`-Tail Forcing (`even_z_tail_forcing`)**:
    For EVERY `y ∈ V₁` and EVERY `H_{m-1}`-neighbor `b ∈ N_H(y)`:
    `P'.rank y b + (m - 1) ≤ P'.rank y z`. -/
theorem even_z_tail_forcing {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    {y b : Fin (2 * m)} (hy : y.val < 2 * t) (hb : b.val < 2 * t) (hyb_ne : y ≠ b)
    (hyb : P'.rank y b ≤ m - 1 ∧ P'.rank b y ≤ m - 1) :
    P'.rank y b + (m - 1) ≤ P'.rank y ⟨2 * m - 1, by omega⟩ := by
  apply Classical.byContradiction
  intro hnot
  obtain ⟨M1', hcl, hMH, hyb', _⟩ :=
    exists_H_matching_pair hm ht P' hno hM1 hUH hpiv hCaseIb hy hb hyb_ne hyb
  have hby' : M1'.partner b = y := by rw [← hyb', M1'.involution y]
  obtain ⟨u0, hu0_1, hu0_2, hbu0⟩ := exists_u0_rank_le_2m2_7 ht P' b hb
  have hno_z := even_no_zin_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hcl hMH b hb
  apply even_r1_0asym_kill_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hcl hMH
    u0 b hu0_1 hu0_2 hb hbu0 ?_ ?_ ?_
  · rintro ⟨h1, h2⟩
    simp only [hby'] at h1 h2
    have hbz_ne : b ≠ ⟨2 * m - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hu0b_ne : P'.rank u0 b ≠ P'.rank u0 ⟨2 * m - 1, by omega⟩ := fun h =>
      hbz_ne (P'.valid.2.2 u0 b _ h)
    have hbu0_ne : u0 ≠ b := fun h => by rw [h] at hu0_1; omega
    have hbd_ub := (P'.valid.2.1 u0 b hbu0_ne.symm).2
    have hrz := hCaseIb u0 hu0_1 hu0_2
    have hub_le : P'.rank u0 b ≤ 2 * m - 2 := by omega
    have huy_le : P'.rank u0 y ≤ m - 1 := by omega
    have hyu_ge : m ≤ P'.rank y u0 := by
      apply Classical.byContradiction
      intro hlt
      exact hpiv u0 y hu0_1 hy ⟨huy_le, by omega⟩
    have hyz_ne : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ y := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hyz_bd := (P'.valid.2.1 y ⟨2 * m - 1, by omega⟩ hyz_ne).2
    have hyu_eq : P'.rank y u0 = m := by omega
    have hyz_eq : P'.rank y ⟨2 * m - 1, by omega⟩ = 2 * m - 1 := by omega
    have h6a := even_Hm_bridge_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hcl hMH
      y u0 hy hu0_1 hu0_2 huy_le hyu_eq
    rw [hyb'] at h6a
    have hpos_yb : 1 ≤ P'.rank y b := by
      have := (P'.valid.2.1 y b hyb_ne.symm).1; omega
    omega
  · rintro ⟨h1, _⟩
    omega
  · rintro ⟨_, h2⟩
    simp only [hby'] at h2
    exact hnot h2

/-- **`U₀`-Tail Forcing (`even_u0_tail_forcing`)**:
    When `y ∈ V₁` has `deg_{H_{m-1}[V₁]}(y) ≥ 2` (`∃ w ≠ y, b` with `y ~ w`),
    for EVERY `b ∈ N_H(y)` and EVERY `u0 ∈ U₀`: `P'.rank y b + (m - 1) ≤ P'.rank y u0`. -/
theorem even_u0_tail_forcing {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    {y b : Fin (2 * m)} (hy : y.val < 2 * t) (hb : b.val < 2 * t) (hyb_ne : y ≠ b)
    (hyb : P'.rank y b ≤ m - 1 ∧ P'.rank b y ≤ m - 1)
    (hdeg_y : ∃ w : Fin (2 * m), w.val < 2 * t ∧ w ≠ y ∧ w ≠ b ∧
      P'.rank y w ≤ m - 1 ∧ P'.rank w y ≤ m - 1)
    {u0 : Fin (2 * m)} (hu0_1 : 2 * t ≤ u0.val) (hu0_2 : u0.val < 2 * m - 1) :
    P'.rank y b + (m - 1) ≤ P'.rank y u0 := by
  apply Classical.byContradiction
  intro hnot
  obtain ⟨M1', hcl, hMH, hyb', _⟩ :=
    exists_H_matching_pair hm ht P' hno hM1 hUH hpiv hCaseIb hy hb hyb_ne hyb
  have hby' : M1'.partner b = y := by rw [← hyb', M1'.involution y]
  have hno_z := even_no_zin_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hcl hMH y hy
  have hbz := even_z_tail_forcing hm ht P' hno hM1 hUH hpiv hCaseIb hb hy hyb_ne.symm ⟨hyb.2, hyb.1⟩
  have hyu_bd : P'.rank y u0 ≤ 2 * m - 2 := by omega
  apply even_r1_0asym_kill_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hcl hMH
    u0 y hu0_1 hu0_2 hy hyu_bd ?_ ?_ ?_
  · rintro ⟨h1, h2⟩
    simp only [hyb'] at h1 h2
    have hyz_ne : y ≠ ⟨2 * m - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hu0y_ne : P'.rank u0 y ≠ P'.rank u0 ⟨2 * m - 1, by omega⟩ := fun h =>
      hyz_ne (P'.valid.2.2 u0 y _ h)
    have hyu_ne : u0 ≠ y := fun h => by rw [h] at hu0_1; omega
    have hbd_uy := (P'.valid.2.1 u0 y hyu_ne.symm).2
    have hrz := hCaseIb u0 hu0_1 hu0_2
    have huy_le : P'.rank u0 y ≤ 2 * m - 2 := by omega
    have hub_le : P'.rank u0 b ≤ m - 1 := by omega
    have hbu_ge : m ≤ P'.rank b u0 := by
      apply Classical.byContradiction
      intro hlt
      exact hpiv u0 b hu0_1 hb ⟨hub_le, by omega⟩
    have hbz_ne : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ b := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hbz_bd := (P'.valid.2.1 b ⟨2 * m - 1, by omega⟩ hbz_ne).2
    have hbu_eq : P'.rank b u0 = m := by omega
    have h6a := even_Hm_bridge_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hcl hMH
      b u0 hb hu0_1 hu0_2 hub_le hbu_eq
    rw [hby'] at h6a
    obtain ⟨w, hw, hwy, hwb, hyw, hwy'⟩ := hdeg_y
    exact h6a.2 w hw hwb hwy ⟨hyw, hwy'⟩
  · rintro ⟨h1, _⟩
    omega
  · rintro ⟨h1, h2⟩
    simp only [hyb'] at h1 h2
    exact hnot h1

/-- **Cross-Exception Lemma (`even_cross_exception_le_one_core`)**:
    Under ANY `H_{m-1}[V₁]`-matching `M1'` with `M1'.partner y = b`, if `deg_H(y) ≥ 2` and
    `w ∈ V₁ \ {y, b}` satisfies `P'.rank w y ≤ m - 1`, `m ≤ P'.rank y w < P'.rank y b + (m - 1)`,
    and `¬ (M1'.partner w ~ y)`, then `P'.rank (M1'.partner w) b ≤ m - 1`,
    `P'.rank b (M1'.partner w) = m`, and `P'.rank b z = 2 * m - 1`. -/
theorem even_cross_exception_core {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (M1' : Matching (2 * m))
    (hV1_cl : ∀ x : Fin (2 * m), x.val < 2 * t → (M1'.partner x).val < 2 * t ∧ M1'.partner x ≠ x)
    (hM1'_H : ∀ x : Fin (2 * m), x.val < 2 * t →
      P'.rank x (M1'.partner x) ≤ m - 1 ∧ P'.rank (M1'.partner x) x ≤ m - 1)
    {y b w : Fin (2 * m)} (hy : y.val < 2 * t) (hb : b.val < 2 * t) (hw : w.val < 2 * t)
    (hyb_eq : M1'.partner y = b)
    (hdeg_y : ∃ v' : Fin (2 * m), v'.val < 2 * t ∧ v' ≠ y ∧ v' ≠ b ∧
      P'.rank y v' ≤ m - 1 ∧ P'.rank v' y ≤ m - 1)
    (hwy_ne : w ≠ y) (hwb_ne : w ≠ b)
    (hwy_le : P'.rank w y ≤ m - 1) (hyw_ge_m : m ≤ P'.rank y w)
    (hyw_lt : P'.rank y w < P'.rank y b + (m - 1))
    (hmw_not_H : ¬ (P'.rank (M1'.partner w) y ≤ m - 1 ∧ P'.rank y (M1'.partner w) ≤ m - 1)) :
    P'.rank (M1'.partner w) b ≤ m - 1 ∧
    P'.rank b (M1'.partner w) = m ∧
    P'.rank b ⟨2 * m - 1, by omega⟩ = 2 * m - 1 := by
  let mw := M1'.partner w
  have hmw_lt : mw.val < 2 * t := (hV1_cl w hw).1
  have hyb_r := hM1'_H y hy
  rw [hyb_eq] at hyb_r
  have hyb_ne : y ≠ b := by rw [← hyb_eq]; exact (hV1_cl y hy).2.symm
  have hby_eq : M1'.partner b = y := by rw [← hyb_eq, M1'.involution y]
  have hyw_bd : P'.rank y w ≤ 2 * m - 2 := by omega
  have hyz := even_z_tail_forcing hm ht P' hno hM1 hUH hpiv hCaseIb hy hb hyb_ne hyb_r
  have hbz := even_z_tail_forcing hm ht P' hno hM1 hUH hpiv hCaseIb hb hy hyb_ne.symm ⟨hyb_r.2, hyb_r.1⟩
  have hno_z_mw := even_no_zin_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hV1_cl hM1'_H mw hmw_lt
  obtain ⟨u0, hu0_1, hu0_2, hmw_u0⟩ := exists_u0_rank_le_2m2_7 ht P' mw hmw_lt
  have h_mw_b : P'.rank mw b + (m - 1) ≤ P'.rank mw u0 ∧
      P'.rank b mw + (m - 1) ≤ P'.rank b ⟨2 * m - 1, by omega⟩ := by
    apply Classical.byContradiction
    intro hnot
    apply even_r2_1asym_kill_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hV1_cl hM1'_H
      u0 y w hu0_1 hu0_2 hy hw hwy_ne (by rw [hyb_eq]; exact hwb_ne) hwy_le hyw_bd hmw_u0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro ⟨h1, h2⟩
      simp only [hyb_eq] at h1 h2
      have hbz_ne : b ≠ ⟨2 * m - 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hu0b_ne : P'.rank u0 b ≠ P'.rank u0 ⟨2 * m - 1, by omega⟩ := fun h =>
        hbz_ne (P'.valid.2.2 u0 b _ h)
      have hbd_umw : P'.rank u0 mw ≤ 2 * m - 2 := by
        have hmwz_ne : mw ≠ ⟨2 * m - 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        have h1' : P'.rank u0 mw ≠ P'.rank u0 ⟨2 * m - 1, by omega⟩ := fun h =>
          hmwz_ne (P'.valid.2.2 u0 mw _ h)
        have hne_u : mw ≠ u0 := fun h => by rw [h] at hmw_lt; omega
        have hbd := (P'.valid.2.1 u0 mw hne_u).2
        have hrz := hCaseIb u0 hu0_1 hu0_2
        omega
      dsimp only [mw] at hbd_umw
      have hub_le : P'.rank u0 b ≤ m - 1 := by omega
      have hbu_ge : m ≤ P'.rank b u0 := by
        apply Classical.byContradiction
        intro hlt
        exact hpiv u0 b hu0_1 hb ⟨hub_le, by omega⟩
      have hbz_ne' : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ b := hbz_ne.symm
      have hbz_bd := (P'.valid.2.1 b ⟨2 * m - 1, by omega⟩ hbz_ne').2
      have hbu_eq : P'.rank b u0 = m := by omega
      have h6a := even_Hm_bridge_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hV1_cl hM1'_H
        b u0 hb hu0_1 hu0_2 hub_le hbu_eq
      rw [hby_eq] at h6a
      obtain ⟨v', hv', hvy, hvb, hyv', hv'y⟩ := hdeg_y
      exact h6a.2 v' hv' hvb hvy ⟨hyv', hv'y⟩
    · rintro ⟨h1, _⟩
      dsimp only [mw] at hno_z_mw hmw_u0
      exact absurd h1 (by omega)
    · intro h12; simp only [hyb_eq] at h12; exact hnot h12
    · rintro ⟨h1, h2⟩
      have hbd_umw : P'.rank u0 mw ≤ 2 * m - 2 := by
        have hmwz_ne : mw ≠ ⟨2 * m - 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        have h1' : P'.rank u0 mw ≠ P'.rank u0 ⟨2 * m - 1, by omega⟩ := fun h =>
          hmwz_ne (P'.valid.2.2 u0 mw _ h)
        have hne_u : mw ≠ u0 := fun h => by rw [h] at hmw_lt; omega
        have hbd := (P'.valid.2.1 u0 mw hne_u).2
        have hrz := hCaseIb u0 hu0_1 hu0_2
        omega
      dsimp only [mw] at hbd_umw
      have huy_le : P'.rank u0 y ≤ m - 1 := by omega
      have hyu_le : P'.rank y u0 ≤ m - 1 := by omega
      exact hpiv u0 y hu0_1 hy ⟨huy_le, hyu_le⟩
    · rintro ⟨h1, h2⟩
      dsimp only [mw] at hmw_u0
      exact hmw_not_H ⟨by omega, by omega⟩
    · rintro ⟨h1, _⟩
      simp only [hyb_eq] at h1
      omega
    · rintro ⟨h1, _⟩
      omega
  have hmwb_le : P'.rank mw b ≤ m - 1 := by omega
  have hbmw_ge : m ≤ P'.rank b mw := by
    apply Classical.byContradiction
    intro hlt
    have hmw_b_ne : mw ≠ b := fun h => hwy_ne (by
      have := congrArg M1'.partner h; dsimp only [mw] at this
      rwa [M1'.involution w, hby_eq] at this)
    have hmw_y_ne : b ≠ M1'.partner mw := by
      dsimp only [mw]; rw [M1'.involution w]; exact hwb_ne.symm
    have hsq := even_H_square_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hV1_cl hM1'_H
      mw b hmw_lt hb hmw_b_ne hmw_y_ne ⟨hmwb_le, by omega⟩
    dsimp only [mw] at hsq
    rw [M1'.involution w, hby_eq] at hsq
    omega
  have hbz_ne : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ b := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  have hbz_bd := (P'.valid.2.1 b ⟨2 * m - 1, by omega⟩ hbz_ne).2
  dsimp only [mw] at h_mw_b hmwb_le hbmw_ge
  exact ⟨hmwb_le, by omega, by omega⟩

private theorem argmax_rank_ge7 {m : Nat} (P' : PrefProfile (2 * m)) (y : Fin (2 * m)) :
    ∀ S : List (Fin (2 * m)), S.Nodup → S ≠ [] →
      (∀ v ∈ S, v ≠ y ∧ P'.rank y v ≤ m - 1) →
      ∃ b ∈ S, S.length ≤ P'.rank y b ∧ P'.rank y b ≤ m - 1 ∧ ∀ v ∈ S, P'.rank y v ≤ P'.rank y b := by
  intro S hnd hne hS
  have hex_max : ∃ b ∈ S, ∀ v ∈ S, P'.rank y v ≤ P'.rank y b := by
    clear hnd hS
    induction S with
    | nil => exact absurd rfl hne
    | cons a as ih =>
      cases as with
      | nil => exact ⟨a, List.mem_cons_self, fun v hv => by rw [List.mem_singleton.mp hv]; exact Nat.le_refl _⟩
      | cons a2 as2 =>
        obtain ⟨b, hb, hmax⟩ := ih (by simp)
        by_cases hle : P'.rank y a ≤ P'.rank y b
        · refine ⟨b, List.mem_cons_of_mem _ hb, fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact hle
          · exact hmax v hv'
        · refine ⟨a, List.mem_cons_self, fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact Nat.le_refl _
          · exact Nat.le_trans (hmax v hv') (by omega)
  obtain ⟨b, hb, hmax⟩ := hex_max
  refine ⟨b, hb, ?_, (hS b hb).2, hmax⟩
  have hmap_nd : (S.map (P'.rank y)).Nodup := nodup_map_inj_on (P'.rank y) hnd
    (fun u _ v _ heq => P'.valid.2.2 y u v heq)
  have hsub : ∀ r ∈ S.map (P'.rank y), r ∈ List.range' 1 (P'.rank y b) := by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    have hpos := (P'.valid.2.1 y v (hS v hv).1).1
    have hle := hmax v hv
    exact List.mem_range'.mpr ⟨P'.rank y v - 1, by omega, by omega⟩
  have hle := list_nodup_length_le hmap_nd hsub
  simpa using hle

private theorem slot_pigeonhole_tail7 {m t : Nat} (P' : PrefProfile (2 * m))
    (y : Fin (2 * m)) (hy : y.val < 2 * t) (T : Nat) (hT : T ≤ 2 * m)
    (W U_tail : List (Fin (2 * m))) (hW_nd : W.Nodup) (hU_nd : U_tail.Nodup)
    (hW_spec : ∀ w ∈ W, w.val < 2 * t ∧ w ≠ y ∧ T ≤ P'.rank y w)
    (hU_spec : ∀ u ∈ U_tail, 2 * t ≤ u.val ∧ T ≤ P'.rank y u) :
    W.length + U_tail.length ≤ 2 * m - T := by
  have hdisj : ∀ w ∈ W, ∀ u ∈ U_tail, w ≠ u := fun w hw u hu heq => by
    have h1 := (hW_spec w hw).1
    have h2 := (hU_spec u hu).1
    omega
  have hWU_nd : (W ++ U_tail).Nodup := List.nodup_append.mpr ⟨hW_nd, hU_nd, hdisj⟩
  have hmap_nd : ((W ++ U_tail).map (P'.rank y)).Nodup :=
    nodup_map_inj_on (P'.rank y) hWU_nd (fun a _ b _ heq => P'.valid.2.2 y a b heq)
  have hsub : ∀ r ∈ (W ++ U_tail).map (P'.rank y), r ∈ List.range' T (2 * m - T) := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have hne : x ≠ y := by
      rcases List.mem_append.mp hx with hw | hu
      · exact (hW_spec x hw).2.1
      · intro h; have h1 := (hU_spec x hu).1; rw [h] at h1; omega
    have hge : T ≤ P'.rank y x := by
      rcases List.mem_append.mp hx with hw | hu
      · exact (hW_spec x hw).2.2
      · exact (hU_spec x hu).2
    have hbd := (P'.valid.2.1 y x hne).2
    exact List.mem_range'.mpr ⟨P'.rank y x - T, by omega, by omega⟩
  have hle := list_nodup_length_le hmap_nd hsub
  simpa [List.length_map, List.length_append, List.length_range'] using hle

/-! ### 3b. `H_{m-1}` Neighborhoods, Degrees, and Breakthrough 7A-2 (`even_nonH_din_tight`) -/

/-- Symmetric `H_{m-1}` adjacency on `Fin (2 * m)`. -/
def adjH7 {m : Nat} (P' : PrefProfile (2 * m)) (x y : Fin (2 * m)) : Prop :=
  x ≠ y ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1

instance instDecidableAdjH7 {m : Nat} (P' : PrefProfile (2 * m)) (x y : Fin (2 * m)) :
    Decidable (adjH7 P' x y) :=
  inferInstanceAs (Decidable (x ≠ y ∧ P'.rank x y ≤ m - 1 ∧ P'.rank y x ≤ m - 1))

private theorem adjH7_symm {m : Nat} {P' : PrefProfile (2 * m)} {x y : Fin (2 * m)}
    (h : adjH7 P' x y) : adjH7 P' y x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- `N_H(y) ⊆ V₁`: all vertices `b ∈ V₁ \ {y}` mutually in top `m - 1` with `y`. -/
def nhList7 {m t : Nat} (ht : 2 * t ≤ 2 * m) (P' : PrefProfile (2 * m)) (y : Fin (2 * m)) :
    List (Fin (2 * m)) :=
  (v1List5 t ht).filter (fun b => decide (adjH7 P' y b))

/-- Non-`M₁` `H_{m-1}`-neighbors of `y` in `V₁`. -/
def nhNonM1List7 {m t : Nat} (ht : 2 * t ≤ 2 * m) (P' : PrefProfile (2 * m)) (y : Fin (2 * m)) :
    List (Fin (2 * m)) :=
  (v1List5 t ht).filter (fun b => decide (b ≠ m1Partner y ∧ adjH7 P' y b))

/-- `U_y := {u ∈ U₀ : P'.rank y u ≤ m - 1}`. -/
def uyList7 {m t : Nat} (P' : PrefProfile (2 * m)) (y : Fin (2 * m)) :
    List (Fin (2 * m)) :=
  (u0List5 (m := m) t).filter (fun u => decide (P'.rank y u ≤ m - 1))

/-- Non-`H` in-neighbors of `y` inside `V₁`: `{w ∈ V₁ \ {y} : r_w(y) ≤ m - 1 ∧ m ≤ r_y(w)}`. -/
def dinV1NonH7 {m t : Nat} (ht : 2 * t ≤ 2 * m) (P' : PrefProfile (2 * m)) (y : Fin (2 * m)) :
    List (Fin (2 * m)) :=
  (v1List5 t ht).filter (fun w => decide (w ≠ y ∧ P'.rank w y ≤ m - 1 ∧ m ≤ P'.rank y w))

/-- Non-`H` out-neighbors of `y` inside `V₁`: `{w ∈ V₁ \ {y} : r_y(w) ≤ m - 1 ∧ m ≤ r_w(y)}`. -/
def doutV1NonH7 {m t : Nat} (ht : 2 * t ≤ 2 * m) (P' : PrefProfile (2 * m)) (y : Fin (2 * m)) :
    List (Fin (2 * m)) :=
  (v1List5 t ht).filter (fun w => decide (w ≠ y ∧ P'.rank y w ≤ m - 1 ∧ m ≤ P'.rank w y))

/-- Computable `H_{m-1}[V₁]`-connected component of `y` via `half_adj_of_reachInH`. -/
def reachList7 {m t : Nat} (ht : 2 * t ≤ 2 * m) (P' : PrefProfile (2 * m)) (y : Fin (2 * m)) :
    List (Fin (2 * m)) :=
  (v1List5 t ht).filter (fun z =>
    decide (z = y ∨ adjH7 P' y z ∨ adjH7 P' y (m1Partner z)))

private theorem list_filter_partition_len {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    cases h : p a <;> simp [h] <;> omega

private theorem list_filter_sub_len {α : Type} (L : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ L, p x = true → q x = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have ih' := ih (fun x hx => hpq x (List.mem_cons_of_mem _ hx))
    by_cases hp : p a = true
    · have hq : q a = true := hpq a List.mem_cons_self hp
      simp [hp, hq]
      omega
    · have hpf : p a = false := Bool.eq_false_iff.mpr hp
      cases hq : q a <;> simp [hpf, hq] <;> omega

private theorem list_filter_len_eq_of_iff {α : Type} (L : List α) (p q : α → Bool)
    (hiff : ∀ x ∈ L, p x = true ↔ q x = true) :
    (L.filter p).length = (L.filter q).length :=
  Nat.le_antisymm
    (list_filter_sub_len L p q (fun x hx => (hiff x hx).mp))
    (list_filter_sub_len L q p (fun x hx => (hiff x hx).mpr))

private theorem list_filter_disj_add_len {α : Type} (L : List α) (p q r : α → Bool)
    (hpq : ∀ x ∈ L, !(p x && q x) = true)
    (hiff : ∀ x ∈ L, r x = true ↔ (p x = true ∨ q x = true)) :
    (L.filter p).length + (L.filter q).length = (L.filter r).length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have ih' := ih (fun x hx => hpq x (List.mem_cons_of_mem _ hx))
      (fun x hx => hiff x (List.mem_cons_of_mem _ hx))
    have hdisj := hpq a List.mem_cons_self
    have ha := hiff a List.mem_cons_self
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;>
      simp [hp, hq, hr] at hdisj ha <;> simp [hp, hq, hr] <;> omega

private theorem list_filter_single_len {α : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (a : α) (ha : a ∈ L) :
    (L.filter (fun x => decide (x = a))).length = 1 := by
  induction L with
  | nil => cases ha
  | cons b bs ih =>
    have hnd' := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp ha with rfl | hbs
    · have hnone : bs.filter (fun x => decide (x = a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simp only [decide_eq_true_eq]
        intro heq
        exact hnd'.1 (heq ▸ hx)
      rw [List.filter_cons]
      simp [hnone]
    · have hne : b ≠ a := fun h => hnd'.1 (h ▸ hbs)
      simp [hne, ih hnd'.2 hbs]

private theorem nhList7_length_eq {m t : Nat} (ht : 2 * t ≤ 2 * m) (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    {y : Fin (2 * m)} (hy : y.val < 2 * t) :
    (nhList7 ht P' y).length = (nhNonM1List7 ht P' y).length + 1 := by
  let L := v1List5 t ht
  have hL_nd : L.Nodup := nodup_v1List7 ht
  have hm1_in : m1Partner y ∈ L := (mem_v1List7 ht _).mpr (m1Partner_lt hy)
  have hm1_adj : adjH7 P' y (m1Partner y) :=
    ⟨(m1Partner_ne_self7 y).symm, m1Partner_pair_ranks7 ht P' hM1 hy⟩
  have h1 := list_filter_single_len L hL_nd (m1Partner y) hm1_in
  have hsum := list_filter_disj_add_len L
    (fun b => decide (b ≠ m1Partner y ∧ adjH7 P' y b))
    (fun b => decide (b = m1Partner y))
    (fun b => decide (adjH7 P' y b))
    (fun b _ => by by_cases h : b = m1Partner y <;> simp [h])
    (fun b _ => by
      simp only [decide_eq_true_eq]
      constructor
      · intro h
        by_cases hbm : b = m1Partner y
        · right; exact hbm
        · left; exact ⟨hbm, h⟩
      · rintro (⟨_, h⟩ | rfl)
        · exact h
        · exact hm1_adj)
  dsimp only [nhList7, nhNonM1List7]
  rw [← hsum, h1]

private theorem mem_u0List7 {m t : Nat} (_ht : t ≤ m - 2) (_hm : 3 ≤ m) (u : Fin (2 * m)) :
    u ∈ u0List5 (m := m) t ↔ 2 * t ≤ u.val ∧ u.val < 2 * m - 1 := by
  simp only [u0List5, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

private theorem nodup_u0List7 {m t : Nat} : (u0List5 (m := m) t).Nodup :=
  (List.nodup_finRange (2 * m)).filter _

private theorem u0List7_length {m t : Nat} (hm : 1 ≤ m) (_ht : 2 * t ≤ 2 * m - 1) :
    (u0List5 (m := m) t).length = 2 * m - 2 * t - 1 := by
  have hm_pos : 0 < 2 * m := by omega
  have hnd : (u0List5 (m := m) t).Nodup := nodup_u0List7
  let R := (List.range (2 * m - 1 - 2 * t)).map
    (fun i => (⟨(2 * t + i) % (2 * m), Nat.mod_lt _ hm_pos⟩ : Fin (2 * m)))
  have hnd2 : R.Nodup := by
    apply nodup_map_inj_on _ List.nodup_range
    intro a ha b hb h
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    have hval : (2 * t + a) % (2 * m) = (2 * t + b) % (2 * m) := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hlen : (u0List5 (m := m) t).length = R.length := by
    apply nodup_length_eq_of_mem_iff7 hnd hnd2
    intro u
    simp only [u0List5, R, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      List.mem_map, List.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨u.val - 2 * t, by omega, Fin.ext ?_⟩
      change (2 * t + (u.val - 2 * t)) % (2 * m) = u.val
      rw [show 2 * t + (u.val - 2 * t) = u.val by omega, Nat.mod_eq_of_lt u.isLt]
    · rintro ⟨i, hi, rfl⟩
      have hmod : (2 * t + i) % (2 * m) = 2 * t + i := Nat.mod_eq_of_lt (by omega)
      change 2 * t ≤ (2 * t + i) % (2 * m) ∧ (2 * t + i) % (2 * m) < 2 * m - 1
      rw [hmod]
      omega
  have hR_len : R.length = 2 * m - 1 - 2 * t := by simp [R]
  omega

private theorem reachList7_iff {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    {y : Fin (2 * m)} (hy : y.val < 2 * t) (z : Fin (2 * m)) :
    z ∈ reachList7 (by omega : 2 * t ≤ 2 * m) P' y ↔
    z.val < 2 * t ∧ ReachInH P' t y z := by
  have htV : 2 * t ≤ 2 * m := by omega
  dsimp only [reachList7]
  rw [List.mem_filter, mem_v1List7 htV, decide_eq_true_eq]
  constructor
  · rintro ⟨hz, hdisj⟩
    refine ⟨hz, ?_⟩
    rcases hdisj with rfl | hadj | hadjm
    · exact ReachInH.refl z hz
    · exact ReachInH.step (ReachInH.refl y hy) hz hadj.1 hadj.2.1 hadj.2.2
    · have hmz_lt : (m1Partner z).val < 2 * t := m1Partner_lt hz
      have hmz_step := m1Partner_pair_ranks7 htV P' hM1 hz
      exact ReachInH.step
        (ReachInH.step (ReachInH.refl y hy) hmz_lt hadjm.1 hadjm.2.1 hadjm.2.2)
        hz (m1Partner_ne_self7 z) hmz_step.2 hmz_step.1
  · rintro ⟨hz, hreach⟩
    refine ⟨hz, ?_⟩
    by_cases hzy : z = y
    · exact Or.inl hzy
    · right
      rcases half_adj_of_reachInH hm ht P' hno hM1 hUH hpiv hCaseIb hreach (fun h => hzy h.symm) with
        h1 | h2
      · exact Or.inl ⟨fun h => hzy h.symm, h1⟩
      · exact Or.inr ⟨fun h => by rw [h] at h2; exact rank_diag_gt_m_sub1 hm h2.1, h2⟩

private theorem topKm1_filter_length_eq7 {m : Nat} (hm : 3 ≤ m) (P : PrefProfile (2 * m))
    (x0 : Fin (2 * m)) :
    ((List.finRange (2 * m)).filter (fun v => decide (v ≠ x0 ∧ P.rank x0 v ≤ m - 1))).length = m - 1 := by
  have hge := topKm1_filter_length hm P x0
  let L := (List.finRange (2 * m)).filter (fun v => decide (v ≠ x0 ∧ P.rank x0 v ≤ m - 1))
  have hnd : (L.map (P.rank x0)).Nodup :=
    nodup_map_inj_on (P.rank x0) ((List.nodup_finRange (2 * m)).filter _)
      (fun u _ v _ heq => P.valid.2.2 x0 u v heq)
  have hsub : ∀ r ∈ L.map (P.rank x0), r ∈ List.range' 1 (m - 1) := by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hv
    have hpos := (P.valid.2.1 x0 v hv.1).1
    exact List.mem_range'.mpr ⟨P.rank x0 v - 1, by omega, by omega⟩
  have hle : L.length ≤ m - 1 := by
    simpa [List.length_map, List.length_range'] using list_nodup_length_le hnd hsub
  dsimp only [L] at hle
  exact Nat.le_antisymm hle hge

private theorem doutV1NonH7_add_deg {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    {y : Fin (2 * m)} (hy : y.val < 2 * t) :
    (nhNonM1List7 (by omega : 2 * t ≤ 2 * m) P' y).length + 1 +
      (uyList7 (t := t) P' y).length + (doutV1NonH7 (by omega : 2 * t ≤ 2 * m) P' y).length = m - 1 := by
  have htV : 2 * t ≤ 2 * m := by omega
  have hno_z := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb y hy
  let topAll := (List.finRange (2 * m)).filter (fun w => decide (w ≠ y ∧ P'.rank y w ≤ m - 1))
  have htop_len : topAll.length = m - 1 := topKm1_filter_length_eq7 hm P' y
  let topV1 := (List.finRange (2 * m)).filter
    (fun w => decide (w.val < 2 * t ∧ w ≠ y ∧ P'.rank y w ≤ m - 1))
  let topU := (List.finRange (2 * m)).filter
    (fun w => decide (2 * t ≤ w.val ∧ w ≠ y ∧ P'.rank y w ≤ m - 1))
  have hsplit1 : topV1.length + topU.length = topAll.length := by
    apply list_filter_disj_add_len (List.finRange (2 * m))
    · intro w _
      by_cases hw : w.val < 2 * t
      · have h2 : ¬ 2 * t ≤ w.val := by omega
        simp [hw, h2]
      · simp [hw]
    · intro w _
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hw : w.val < 2 * t
        · exact Or.inl ⟨hw, h1, h2⟩
        · exact Or.inr ⟨by omega, h1, h2⟩
      · rintro (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) <;> exact ⟨h1, h2⟩
  have htopU_eq : topU.length = (uyList7 (t := t) P' y).length := by
    apply nodup_length_eq_of_mem_iff7 ((List.nodup_finRange (2 * m)).filter _) (nodup_u0List7.filter _)
    intro w
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, mem_u0List7 ht hm]
    constructor
    · rintro ⟨hw1, hwne, hle⟩
      have hne_z : w ≠ ⟨2 * m - 1, by omega⟩ := fun h => by rw [h] at hle; omega
      have hne_val : w.val ≠ 2 * m - 1 := fun h => hne_z (Fin.ext h)
      have hlt := w.isLt
      exact ⟨⟨hw1, by omega⟩, hle⟩
    · rintro ⟨⟨hw1, hw2⟩, hle⟩
      exact ⟨hw1, fun h => by rw [h] at hw1; omega, hle⟩
  have htopV1_eq : topV1.length =
      ((v1List5 t htV).filter (fun w => decide (w ≠ y ∧ P'.rank y w ≤ m - 1))).length := by
    apply nodup_length_eq_of_mem_iff7 ((List.nodup_finRange (2 * m)).filter _) ((nodup_v1List7 htV).filter _)
    intro w
    simp only [List.mem_filter, List.mem_finRange, true_and, mem_v1List7 htV, decide_eq_true_eq]
  have hsplit2 : (nhList7 htV P' y).length + (doutV1NonH7 htV P' y).length =
      ((v1List5 t htV).filter (fun w => decide (w ≠ y ∧ P'.rank y w ≤ m - 1))).length := by
    apply list_filter_disj_add_len (v1List5 t htV)
    · intro w _
      by_cases h1 : adjH7 P' y w
      · have h2 : ¬ m ≤ P'.rank w y := by have := h1.2.2; omega
        simp [h1, h2]
      · simp [h1]
    · intro w _
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨hne, hle⟩
        by_cases hwy : P'.rank w y ≤ m - 1
        · exact Or.inl ⟨hne.symm, hle, hwy⟩
        · exact Or.inr ⟨hne, hle, by omega⟩
      · rintro (⟨hne, hle, _⟩ | ⟨hne, hle, _⟩)
        · exact ⟨hne.symm, hle⟩
        · exact ⟨hne, hle⟩
  rw [nhList7_length_eq htV P' hM1 hy] at hsplit2
  omega

private theorem uyList7_eq_zero_of_h_ge_1 {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    {y : Fin (2 * m)} (hy : y.val < 2 * t)
    (hh : 1 ≤ (nhNonM1List7 (by omega : 2 * t ≤ 2 * m) P' y).length) :
    (uyList7 (t := t) P' y).length = 0 := by
  have htV : 2 * t ≤ 2 * m := by omega
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro u hu
  simp only [decide_eq_true_eq]
  intro hyu
  have hu' := (mem_u0List7 ht hm u).mp hu
  have h6a := even_Au_isolated_in_H hm ht P' hno hM1 hUH hpiv hCaseIb y u hy hu'.1 hu'.2 hyu
  have hnil : (nhNonM1List7 htV P' y) ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hnil
  rw [nhNonM1List7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hw
  exact h6a.2.1 w hw.1 hw.2.1 hw.2.2.1.symm ⟨hw.2.2.2.1, hw.2.2.2.2⟩

private theorem uyList7_le_one {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    {y : Fin (2 * m)} (hy : y.val < 2 * t) :
    (uyList7 (t := t) P' y).length ≤ 1 := by
  have hUa := even_Ua_card_le_one hm ht P' hno hM1 hUH hpiv hCaseIb y hy
  have hle : (uyList7 (t := t) P' y).length ≤
      ((List.finRange (2 * m)).filter (fun u => decide (2 * t ≤ u.val ∧ P'.rank y u ≤ m - 1))).length := by
    apply list_nodup_length_le (nodup_u0List7.filter _)
    intro u hu
    unfold uyList7 at hu
    simp only [List.mem_filter, mem_u0List7 ht hm, decide_eq_true_eq] at hu
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨hu.1.1, hu.2⟩
  omega

private theorem cross_exception_le_one7 {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    {y b : Fin (2 * m)} (hy : y.val < 2 * t)
    (hb : b ∈ nhList7 (by omega : 2 * t ≤ 2 * m) P' y)
    (hdeg : 1 ≤ (nhNonM1List7 (by omega : 2 * t ≤ 2 * m) P' y).length) :
    let htV : 2 * t ≤ 2 * m := by omega
    let C := reachList7 htV P' y
    let E_cross := (dinV1NonH7 htV P' y).filter
      (fun w => decide (w ∉ C ∧ P'.rank y w < P'.rank y b + (m - 1)))
    E_cross.length ≤ 1 ∧
    (∀ w ∈ E_cross, P'.rank (m1Partner w) b ≤ m - 1 ∧ P'.rank b (m1Partner w) = m ∧
      P'.rank b ⟨2 * m - 1, by omega⟩ = 2 * m - 1) := by
  intro htV C E_cross
  rw [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hb
  rcases hb with ⟨hb_lt, hby_ne, hyb_r, hby_r⟩
  obtain ⟨M1', hcl, hMH, hyb', hout⟩ :=
    exists_H_matching_pair hm ht P' hno hM1 hUH hpiv hCaseIb hy hb_lt hby_ne ⟨hyb_r, hby_r⟩
  have hdeg_y : ∃ v' : Fin (2 * m), v'.val < 2 * t ∧ v' ≠ y ∧ v' ≠ b ∧
      P'.rank y v' ≤ m - 1 ∧ P'.rank v' y ≤ m - 1 := by
    by_cases hbm1 : b = m1Partner y
    · have hne_nil : nhNonM1List7 htV P' y ≠ [] := List.length_pos_iff.mp (by omega)
      obtain ⟨v', hv'⟩ := List.exists_mem_of_ne_nil _ hne_nil
      rw [nhNonM1List7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hv'
      exact ⟨v', hv'.1, hv'.2.2.1.symm, hbm1 ▸ hv'.2.1, hv'.2.2.2⟩
    · refine ⟨m1Partner y, m1Partner_lt hy, m1Partner_ne_self7 y, ?_,
        m1Partner_pair_ranks7 htV P' hM1 hy⟩
      exact fun h => hbm1 h.symm
  have hprop : ∀ w ∈ E_cross,
      P'.rank (m1Partner w) b ≤ m - 1 ∧ P'.rank b (m1Partner w) = m ∧
      P'.rank b ⟨2 * m - 1, by omega⟩ = 2 * m - 1 := by
    intro w hw
    simp only [E_cross, dinV1NonH7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hw
    rcases hw with ⟨⟨hw_lt, hwy_ne, hwy_r, hyw_ge⟩, hwC, hw_lt_bd⟩
    have hwC_false : ¬ (w.val < 2 * t ∧ ReachInH P' t y w) :=
      mt (reachList7_iff hm ht P' hno hM1 hUH hpiv hCaseIb hy w).mpr hwC
    have hnot_adj : ¬ adjH7 P' y w := fun h => hwC_false ⟨hw_lt,
      ReachInH.step (ReachInH.refl y hy) hw_lt h.1 h.2.1 h.2.2⟩
    have hnot_adj_m : ¬ adjH7 P' y (m1Partner w) := fun h => hwC_false ⟨hw_lt, by
      have hm_lt : (m1Partner w).val < 2 * t := m1Partner_lt hw_lt
      have hm_r := m1Partner_pair_ranks7 htV P' hM1 hw_lt
      exact ReachInH.step (ReachInH.step (ReachInH.refl y hy) hm_lt h.1 h.2.1 h.2.2)
        hw_lt (m1Partner_ne_self7 w) hm_r.2 hm_r.1⟩
    have hwb_ne : w ≠ b := fun h => by rw [h] at hnot_adj; exact hnot_adj ⟨hby_ne, hyb_r, hby_r⟩
    have hwm_ne_y : m1Partner w ≠ y := fun h => by
      have := congrArg m1Partner h; rw [m1Partner_involution w] at this
      exact hnot_adj ⟨hwy_ne.symm, by rw [this]; exact (m1Partner_pair_ranks7 htV P' hM1 hy).1,
        by rw [this]; exact (m1Partner_pair_ranks7 htV P' hM1 hy).2⟩
    have hwm_ne_b : m1Partner w ≠ b := fun h => by
      apply hnot_adj_m
      rw [h]
      exact ⟨hby_ne, hyb_r, hby_r⟩
    have hw_ne_my : w ≠ m1Partner y := fun h => by
      have hm_r := m1Partner_pair_ranks7 htV P' hM1 hy
      rw [← h] at hm_r
      exact hnot_adj ⟨hwy_ne.symm, hm_r.1, hm_r.2⟩
    have hw_ne_mb : w ≠ m1Partner b := fun h => by
      have := congrArg m1Partner h; rw [m1Partner_involution b] at this
      exact hnot_adj_m ⟨by rw [this]; exact hby_ne, by rw [this]; exact hyb_r, by rw [this]; exact hby_r⟩
    have hM1w : M1'.partner w = m1Partner w := by
      have he := hout w hwy_ne hwb_ne hw_ne_my hw_ne_mb
      simpa [stdM1Matching, hw_lt] using he
    have hce := even_cross_exception_core hm ht P' hno hM1 hUH hpiv hCaseIb M1' hcl hMH
      hy hb_lt hw_lt hyb' hdeg_y hwy_ne hwb_ne hwy_r hyw_ge hw_lt_bd
      (by
        rw [hM1w]
        rintro ⟨h1, h2⟩
        exact hnot_adj_m ⟨hwm_ne_y.symm, h2, h1⟩)
    rwa [hM1w] at hce
  refine ⟨?_, hprop⟩
  have hE_nd : E_cross.Nodup := ((nodup_v1List7 htV).filter _).filter _
  apply Classical.byContradiction
  intro hgt
  have hge2 : 2 ≤ E_cross.length := by omega
  cases hE : E_cross with
  | nil => rw [hE] at hge2; simp at hge2
  | cons w1 rest =>
    cases hR : rest with
    | nil => rw [hE, hR] at hge2; simp at hge2
    | cons w2 rest2 =>
      rw [hE, hR] at hE_nd hprop
      have hw1 : w1 ∈ w1 :: w2 :: rest2 := List.mem_cons_self
      have hw2 : w2 ∈ w1 :: w2 :: rest2 := List.mem_cons_of_mem _ List.mem_cons_self
      have h12_ne : w1 ≠ w2 := fun h => (List.nodup_cons.mp hE_nd).1 (h ▸ List.mem_cons_self)
      have hp1 := hprop w1 hw1
      have hp2 := hprop w2 hw2
      have heq_m : m1Partner w1 = m1Partner w2 := P'.valid.2.2 b _ _ (hp1.2.1.trans hp2.2.1.symm)
      exact h12_ne (by
        have := congrArg m1Partner heq_m
        rwa [m1Partner_involution w1, m1Partner_involution w2] at this)

private theorem din_tail_bound7 {m t : Nat} (ht : 2 * t ≤ 2 * m) (P' : PrefProfile (2 * m))
    (y : Fin (2 * m)) (hy : y.val < 2 * t) (T : Nat) (hT : T ≤ 2 * m)
    (U_tail : List (Fin (2 * m))) (hU_nd : U_tail.Nodup)
    (hU_spec : ∀ u ∈ U_tail, 2 * t ≤ u.val ∧ T ≤ P'.rank y u) :
    ((dinV1NonH7 ht P' y).filter (fun w => decide (T ≤ P'.rank y w))).length +
      U_tail.length ≤ 2 * m - T := by
  apply slot_pigeonhole_tail7 P' y hy T hT _ U_tail (((nodup_v1List7 ht).filter _).filter _) hU_nd
  · intro w hw
    unfold dinV1NonH7 at hw
    simp only [List.mem_filter, mem_v1List7 ht, decide_eq_true_eq] at hw
    exact ⟨hw.1.1, hw.1.2.1, hw.2⟩
  · exact hU_spec

private theorem tail_slot_bound7 {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    {y b : Fin (2 * m)} (hy : y.val < 2 * t)
    (hb : b ∈ nhList7 (by omega : 2 * t ≤ 2 * m) P' y)
    (hdeg : 1 ≤ (nhNonM1List7 (by omega : 2 * t ≤ 2 * m) P' y).length)
    {T : Nat} (hT : T ≤ P'.rank y b + (m - 1)) :
    let htV : 2 * t ≤ 2 * m := by omega
    ((dinV1NonH7 htV P' y).filter (fun w => decide (T ≤ P'.rank y w))).length +
      (2 * m - 2 * t) ≤ 2 * m - T := by
  intro htV
  rw [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hb
  rcases hb with ⟨hb_lt, hyb_ne, hyb_r, hby_r⟩
  have hdeg_y : ∃ w : Fin (2 * m), w.val < 2 * t ∧ w ≠ y ∧ w ≠ b ∧
      P'.rank y w ≤ m - 1 ∧ P'.rank w y ≤ m - 1 := by
    by_cases hbm1 : b = m1Partner y
    · have hne_nil : nhNonM1List7 htV P' y ≠ [] := List.length_pos_iff.mp (by omega)
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne_nil
      rw [nhNonM1List7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hw
      exact ⟨w, hw.1, hw.2.2.1.symm, hbm1 ▸ hw.2.1, hw.2.2.2⟩
    · exact ⟨m1Partner y, m1Partner_lt hy, m1Partner_ne_self7 y, fun h => hbm1 h.symm,
        m1Partner_pair_ranks7 htV P' hM1 hy⟩
  let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  let U_tail := z :: u0List5 (m := m) t
  have hz_notin : z ∉ u0List5 (m := m) t := fun h => by
    have := (mem_u0List7 ht hm z).mp h
    dsimp [z] at this; omega
  have hU_nd : U_tail.Nodup := List.nodup_cons.mpr ⟨hz_notin, nodup_u0List7⟩
  have hU_len : U_tail.length = 2 * m - 2 * t := by
    have hu0 := u0List7_length (by omega : 1 ≤ m) (by omega : 2 * t ≤ 2 * m - 1)
    simp only [U_tail, List.length_cons, hu0]
    omega
  have hU_spec : ∀ u ∈ U_tail, 2 * t ≤ u.val ∧ T ≤ P'.rank y u := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu0
    · have hz := even_z_tail_forcing hm ht P' hno hM1 hUH hpiv hCaseIb hy hb_lt hyb_ne ⟨hyb_r, hby_r⟩
      dsimp only [z]
      exact ⟨by omega, by omega⟩
    · have hu0' := (mem_u0List7 ht hm u).mp hu0
      have hu0_r := even_u0_tail_forcing hm ht P' hno hM1 hUH hpiv hCaseIb hy hb_lt hyb_ne
        ⟨hyb_r, hby_r⟩ hdeg_y hu0'.1 hu0'.2
      exact ⟨hu0'.1, by omega⟩
  have hbd := din_tail_bound7 htV P' y hy T (by omega) U_tail hU_nd hU_spec
  omega

private theorem mate7_aux {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    {y : Fin (2 * m)} (hy : y.val < 2 * t)
    (hh1 : (nhNonM1List7 (by omega : 2 * t ≤ 2 * m) P' y).length = 1) :
    let htV : 2 * t ≤ 2 * m := by omega
    let v' := (nhNonM1List7 htV P' y)[0]'(by omega)
    let x := m1Partner v'
    x.val < 2 * t ∧ x ≠ y ∧ ¬ adjH7 P' y x ∧
    (∀ z : Fin (2 * m), z ∈ nhNonM1List7 htV P' x ↔ z = m1Partner y) := by
  intro htV v' x
  have hv'_mem : v' ∈ nhNonM1List7 htV P' y := List.getElem_mem (by omega)
  have hv'_spec := hv'_mem
  rw [nhNonM1List7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hv'_spec
  rcases hv'_spec with ⟨hv'_lt, hv'_nmy, hvy_ne, hyv_r, hvy_r⟩
  let stdM := stdM1Matching m t htV
  have hcl := stdM1Matching_V1_cl htV
  have hMH := stdM1Matching_H htV P' hM1
  have hsq := even_H_square_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb stdM hcl hMH
    y v' hy hv'_lt hvy_ne (by simpa [stdM, stdM1Matching, hy] using hv'_nmy) ⟨hyv_r, hvy_r⟩
  simp only [stdM, stdM1Matching, hy, hv'_lt, ↓reduceIte] at hsq
  have hx_lt : x.val < 2 * t := m1Partner_lt hv'_lt
  have hx_ne_y : x ≠ y := fun h => hv'_nmy (by
    have := congrArg m1Partner h; dsimp only [x] at this; rwa [m1Partner_involution v'] at this)
  have hnot_yx : ¬ adjH7 P' y x := by
    intro hyx
    have hx_mem : x ∈ nhNonM1List7 htV P' y := by
      rw [nhNonM1List7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq]
      refine ⟨hx_lt, ?_, hyx⟩
      intro hxm
      exact hvy_ne (by
        have := congrArg m1Partner hxm; dsimp only [x] at this
        rw [m1Partner_involution v', m1Partner_involution y] at this
        exact this.symm)
    have hv'_mem2 : v' ∈ nhNonM1List7 htV P' y := hv'_mem
    cases hL : nhNonM1List7 htV P' y with
    | nil => simp [hL] at hh1
    | cons a as =>
      cases as with
      | nil =>
        have h1 := hv'_mem2; have h2 := hx_mem; rw [hL] at h1 h2
        have h1a := List.mem_singleton.mp h1
        have h2a := List.mem_singleton.mp h2
        exact (m1Partner_ne_self7 v') (h1a.trans h2a.symm).symm
      | cons b bs => simp [hL] at hh1
  have hy_nmy_x : x ≠ m1Partner y := fun h => hvy_ne (by
    have := congrArg m1Partner h; dsimp only [x] at this
    rw [m1Partner_involution v', m1Partner_involution y] at this
    exact this.symm)
  refine ⟨hx_lt, hx_ne_y, hnot_yx, ?_⟩
  intro z
  constructor
  · intro hz
    rw [nhNonM1List7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hz
    rcases hz with ⟨hz_lt, hznv', hxz_ne, hxz_r, hzx_r⟩
    have hzv' : z ≠ v' := by simpa [x, m1Partner_involution] using hznv'
    by_cases hzy : z = y
    · exfalso; rw [hzy] at hxz_ne hxz_r hzx_r; exact hnot_yx ⟨hxz_ne.symm, hzx_r, hxz_r⟩
    · by_cases hzmy : z = m1Partner y
      · exact hzmy
      · exfalso
        have hmy_nx : m1Partner y ≠ x := fun h => hy_nmy_x h.symm
        have h3 := two_step_closure_of_matching hm ht P' hno hUH hpiv hCaseIb stdM hcl hMH
          (m1Partner y) x z (m1Partner_lt hy) hx_lt hz_lt hmy_nx hxz_ne hzmy
          (by simpa [stdM, stdM1Matching, m1Partner_lt hy, m1Partner_involution] using hzy)
          hsq ⟨hxz_r, hzx_r⟩
        simp only [stdM, stdM1Matching, m1Partner_lt hy, hz_lt, ↓reduceIte, m1Partner_involution] at h3
        have hz_in : z ∈ nhNonM1List7 htV P' y := by
          rw [nhNonM1List7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq]
          exact ⟨hz_lt, hzmy, fun h => hzy h.symm, h3.2⟩
        have hz_eq_v' : z = v' := by
          cases hL : nhNonM1List7 htV P' y with
          | nil => simp [hL] at hh1
          | cons a as =>
            cases as with
            | nil =>
              have ha1 := hv'_mem; have ha2 := hz_in; rw [hL] at ha1 ha2
              rw [List.mem_singleton.mp ha1, List.mem_singleton.mp ha2]
            | cons b bs => simp [hL] at hh1
        exact hzv' hz_eq_v'
  · rintro rfl
    rw [nhNonM1List7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq]
    refine ⟨m1Partner_lt hy, fun h => hv'_nmy (by
      dsimp only [x] at h; rw [m1Partner_involution v'] at h; exact h.symm),
      hy_nmy_x, hsq.2, hsq.1⟩

/-- **Mate Map (`mate7`)** on `K_{2,2}` (`h(y) = 1`): `m1Partner` of the unique non-`M₁` `H`-neighbor. -/
def mate7 {m t : Nat} (ht : 2 * t ≤ 2 * m) (P' : PrefProfile (2 * m)) (y : Fin (2 * m)) :
    Fin (2 * m) :=
  if h : (nhNonM1List7 ht P' y).length = 1 then
    m1Partner ((nhNonM1List7 ht P' y)[0]'(by omega))
  else y

private theorem mate7_spec {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    {y : Fin (2 * m)} (hy : y.val < 2 * t)
    (hh1 : (nhNonM1List7 (by omega : 2 * t ≤ 2 * m) P' y).length = 1) :
    let htV : 2 * t ≤ 2 * m := by omega
    let x := mate7 htV P' y
    x.val < 2 * t ∧ x ≠ y ∧ ¬ adjH7 P' y x ∧
    (nhNonM1List7 htV P' x).length = 1 ∧ mate7 htV P' x = y := by
  intro htV x
  have haux := mate7_aux hm ht P' hno hM1 hUH hpiv hCaseIb hy hh1
  have hx_eq : x = m1Partner ((nhNonM1List7 htV P' y)[0]'(by omega)) := by
    dsimp only [x, mate7]; simp [hh1]
  dsimp only [htV] at haux
  rw [← hx_eq] at haux
  have hnd_x : (nhNonM1List7 htV P' x).Nodup := (nodup_v1List7 htV).filter _
  have hlen1 : (nhNonM1List7 htV P' x).length = 1 := by
    apply nodup_length_eq_of_mem_iff7 hnd_x (by simp : ([m1Partner y] : List (Fin (2 * m))).Nodup)
    intro z
    exact (haux.2.2.2 z).trans List.mem_singleton.symm
  have hx0_mem : (nhNonM1List7 htV P' x)[0]'(by omega) ∈ nhNonM1List7 htV P' x :=
    List.getElem_mem (by omega)
  have hx0_eq : (nhNonM1List7 htV P' x)[0]'(by omega) = m1Partner y :=
    (haux.2.2.2 _).mp hx0_mem
  have hmx : mate7 htV P' x = y := by
    simp only [mate7, hlen1, ↓reduceDIte, hx0_eq, m1Partner_involution]
  exact ⟨haux.1, haux.2.1, haux.2.2.1, hlen1, hmx⟩

private theorem bipartite_intra_kill7 {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (L R : List (Fin (2 * m)))
    (hL_lt : ∀ v ∈ L, v.val < 2 * t) (hR_lt : ∀ v ∈ R, v.val < 2 * t)
    (hdisj : ∀ v ∈ L, v ∉ R)
    (hL_m1 : ∀ v ∈ L, m1Partner v ∈ R) (hR_m1 : ∀ v ∈ R, m1Partner v ∈ L)
    (hLR_yes : ∀ u ∈ L, ∀ v ∈ R, u ≠ v ∧ P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1)
    (hL_no : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    {y py pw w : Fin (2 * m)}
    (hyL : y ∈ L) (hwL : w ∈ L) (hpyR : py ∈ R) (hpwR : pw ∈ R)
    (hwy_ne : w ≠ y) (hpyw_ne : py ≠ pw)
    (hR_ge3 : 3 ≤ R.length) (hR_nd : R.Nodup)
    (hr_wy_le : P'.rank w y ≤ m - 1)
    (hyw_lt_py : P'.rank y w < P'.rank y py + (m - 1))
    (hyw_lt_pw : P'.rank y w < P'.rank y pw + (m - 1))
    (hno_pw_py : ∀ u0 : Fin (2 * m), 2 * t ≤ u0.val → u0.val < 2 * m - 1 →
      P'.rank pw u0 ≤ 2 * m - 2 →
      ¬ (P'.rank pw py + (m - 1) ≤ P'.rank pw u0 ∧
         P'.rank py pw + (m - 1) ≤ P'.rank py ⟨2 * m - 1, by omega⟩)) :
    False := by
  have hy_lt := hL_lt y hyL
  have hw_lt := hL_lt w hwL
  have hpy_lt := hR_lt py hpyR
  have hpw_lt := hR_lt pw hpwR
  obtain ⟨M1', hcl, hMH, hypy', hwpw', _⟩ :=
    exists_H_matching_bipartite_two_pairs hm ht P' hno hM1 hUH hpiv hCaseIb
      L R hL_lt hR_lt hdisj hL_m1 hR_m1 hLR_yes hyL hwL hpyR hpwR hwy_ne.symm hpyw_ne
  have hpy_y' : M1'.partner py = y := by rw [← hypy', M1'.involution y]
  have hyw_ge_m : m ≤ P'.rank y w := by
    apply Classical.byContradiction
    intro hlt
    exact hL_no y hyL w hwL hwy_ne.symm ⟨by omega, hr_wy_le⟩
  have hyw_bd : P'.rank y w ≤ 2 * m - 2 := by
    have := (hLR_yes y hyL py hpyR).2.1
    omega
  have hyz := even_z_tail_forcing hm ht P' hno hM1 hUH hpiv hCaseIb hy_lt hpy_lt
    (hLR_yes y hyL py hpyR).1 (hLR_yes y hyL py hpyR).2
  have hno_z_pw := even_no_zin_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hcl hMH pw hpw_lt
  obtain ⟨u0, hu0_1, hu0_2, hpw_u0⟩ := exists_u0_rank_le_2m2_7 ht P' pw hpw_lt
  have hR_ex : ∃ v' ∈ R, v' ≠ y ∧ v' ≠ py := by
    have ⟨v1, hv1, v2, hv2, h12⟩ : ∃ v1 ∈ R, ∃ v2 ∈ R, v1 ≠ v2 := by
      cases hR : R with
      | nil => simp [hR] at hR_ge3
      | cons a as =>
        cases as with
        | nil => simp [hR] at hR_ge3
        | cons b bs =>
          have hnd' := List.nodup_cons.mp (hR ▸ hR_nd)
          exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ List.mem_cons_self,
            fun h => hnd'.1 (h ▸ List.mem_cons_self)⟩
    by_cases h1 : v1 = py
    · exact ⟨v2, hv2, fun h => hdisj y hyL (h ▸ hv2), fun h => h12 (h1 ▸ h.symm)⟩
    · exact ⟨v1, hv1, fun h => hdisj y hyL (h ▸ hv1), h1⟩
  obtain ⟨v', hv'R, hv'y, hv'py⟩ := hR_ex
  have hwb_ne : w ≠ M1'.partner y := by
    rw [hypy']; exact fun h => hdisj w hwL (h ▸ hpyR)
  have hmw_u0_bd : P'.rank (M1'.partner w) u0 ≤ 2 * m - 2 := by rwa [hwpw']
  apply even_r2_1asym_kill_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hcl hMH
    u0 y w hu0_1 hu0_2 hy_lt hw_lt hwy_ne hwb_ne hr_wy_le hyw_bd hmw_u0_bd ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨h1, h2⟩
    simp only [hypy', hwpw'] at h1 h2
    have hpyz_ne : py ≠ ⟨2 * m - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hu0py_ne : P'.rank u0 py ≠ P'.rank u0 ⟨2 * m - 1, by omega⟩ := fun h =>
      hpyz_ne (P'.valid.2.2 u0 py _ h)
    have hpw_u0_ne : pw ≠ u0 := fun h => by rw [h] at hpw_lt; omega
    have hpw_z_ne : pw ≠ ⟨2 * m - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hu0pw_ne : P'.rank u0 pw ≠ P'.rank u0 ⟨2 * m - 1, by omega⟩ := fun h =>
      hpw_z_ne (P'.valid.2.2 u0 pw _ h)
    have hu0pw_bd := (P'.valid.2.1 u0 pw hpw_u0_ne).2
    have hrz := hCaseIb u0 hu0_1 hu0_2
    have hupw_le : P'.rank u0 pw ≤ 2 * m - 2 := by omega
    have hupy_le : P'.rank u0 py ≤ m - 1 := by omega
    have hpyu_ge : m ≤ P'.rank py u0 := by
      apply Classical.byContradiction
      intro hlt
      exact hpiv u0 py hu0_1 hpy_lt ⟨hupy_le, by omega⟩
    have hpyz_bd := (P'.valid.2.1 py ⟨2 * m - 1, by omega⟩ hpyz_ne.symm).2
    have hpyu_eq : P'.rank py u0 = m := by omega
    have h6a := even_Hm_bridge_forcing_of_matching hm ht P' hno hUH hpiv hCaseIb M1' hcl hMH
      py u0 hpy_lt hu0_1 hu0_2 hupy_le hpyu_eq
    rw [hpy_y'] at h6a
    have hvy := hLR_yes y hyL v' hv'R
    exact h6a.2 v' (hR_lt v' hv'R) hv'py hv'y hvy.2
  · rintro ⟨h1, _⟩
    simp only [hwpw'] at h1
    omega
  · simp only [hypy', hwpw']
    exact hno_pw_py u0 hu0_1 hu0_2 hpw_u0
  · rintro ⟨h1, h2⟩
    simp only [hwpw'] at h1
    have hpw_z_ne : pw ≠ ⟨2 * m - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hu0pw_ne : P'.rank u0 pw ≠ P'.rank u0 ⟨2 * m - 1, by omega⟩ := fun h =>
      hpw_z_ne (P'.valid.2.2 u0 pw _ h)
    have hpw_u0_ne : pw ≠ u0 := fun h => by rw [h] at hpw_lt; omega
    have hu0pw_bd := (P'.valid.2.1 u0 pw hpw_u0_ne).2
    have hrz := hCaseIb u0 hu0_1 hu0_2
    have hu0y_le : P'.rank u0 y ≤ m - 1 := by omega
    have hyu0_le : P'.rank y u0 ≤ m - 1 := by omega
    exact hpiv u0 y hu0_1 hy_lt ⟨hu0y_le, hyu0_le⟩
  · rintro ⟨h1, h2⟩
    simp only [hwpw'] at h1 h2
    omega
  · rintro ⟨h1, _⟩
    simp only [hypy'] at h1
    omega
  · rintro ⟨h1, _⟩
    omega

private theorem rank_add_m_sub1_ne_m {m r b_end : Nat} (hm : 3 ≤ m)
    (hge : m ≤ r) (hne : r ≠ m) (h2 : r + (m - 1) ≤ b_end) (hbd : b_end ≤ 2 * m - 1) : False := by
  omega

private theorem rank_m_add_m_sub1_kill {m r r_u0 : Nat} (hm : 3 ≤ m)
    (hr : r = m) (h1 : r + (m - 1) ≤ r_u0) (hbd : r_u0 ≤ 2 * m - 2) : False := by
  omega

private theorem dich_of_nh {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    {y : Fin (2 * m)} (hy : y.val < 2 * t) :
    let htV : 2 * t ≤ 2 * m := by omega
    (∀ a ∈ nhList7 htV P' y, ∀ b ∈ nhList7 htV P' y, a ≠ b → adjH7 P' a b) ∨
    (∃ L R : List (Fin (2 * m)), L.Nodup ∧ R.Nodup ∧ L.length = R.length ∧
      y ∈ L ∧ (∀ v ∈ L, v.val < 2 * t) ∧ (∀ v ∈ R, v.val < 2 * t) ∧
      (∀ v ∈ L, v ∉ R) ∧
      (∀ v ∈ L, m1Partner v ∈ R) ∧ (∀ v ∈ R, m1Partner v ∈ L) ∧
      (∀ u ∈ L, ∀ v ∈ R, u ≠ v ∧ P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1) ∧
      (∀ u ∈ L, ∀ v ∈ L, u ≠ v → ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1)) ∧
      (∀ u ∈ R, ∀ v ∈ R, u ≠ v → ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1)) ∧
      (∀ z : Fin (2 * m), z ∈ nhList7 htV P' y ↔ z ∈ R) ∧
      (∀ z : Fin (2 * m), z ∈ reachList7 htV P' y ↔ z ∈ L ∨ z ∈ R)) := by
  intro htV
  let C := reachList7 htV P' y
  have hC_nd : C.Nodup := (nodup_v1List7 htV).filter _
  have hC_iff := reachList7_iff hm ht P' hno hM1 hUH hpiv hCaseIb hy
  have hC_lt : ∀ z ∈ C, z.val < 2 * t := fun z hz => ((hC_iff z).mp hz).1
  have hyC : y ∈ C := (hC_iff y).mpr ⟨hy, ReachInH.refl y hy⟩
  have hnh_sub_C : ∀ z ∈ nhList7 htV P' y, z ∈ C := fun z hz => by
    simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hz
    dsimp only [adjH7] at hz
    exact (hC_iff z).mpr ⟨hz.1, ReachInH.step (ReachInH.refl y hy) hz.1 hz.2.1 hz.2.2.1 hz.2.2.2⟩
  rcases even_H_component_dichotomy hm ht P' hno hM1 hUH hpiv hCaseIb C hC_nd y hy hC_iff with
    hcl | ⟨L, R, hL_nd, hR_nd, hlen, hLC, hRC, hC_LR, hdisj, hL_m1, hR_m1, hLR, hLL, hRR⟩
  · left
    intro a ha b hb hab
    exact ⟨hab, hcl a (hnh_sub_C a ha) b (hnh_sub_C b hb) hab⟩
  · right
    rcases (hC_LR y).mp hyC with hyL | hyR
    · have hnhR : ∀ z : Fin (2 * m), z ∈ nhList7 htV P' y ↔ z ∈ R := fun z => by
        constructor
        · intro hz
          rcases (hC_LR z).mp (hnh_sub_C z hz) with hzL | hzR
          · simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hz
            dsimp only [adjH7] at hz
            exact absurd hz.2.2 (hLL y hyL z hzL hz.2.1)
          · exact hzR
        · intro hzR
          have hrel := hLR y hyL z hzR
          simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq]
          exact ⟨hC_lt z (hRC z hzR), hrel.1, hrel.2⟩
      exact ⟨L, R, hL_nd, hR_nd, hlen, hyL,
        fun v hv => hC_lt v (hLC v hv), fun v hv => hC_lt v (hRC v hv),
        hdisj, hL_m1, hR_m1, hLR, hLL, hRR, hnhR, hC_LR⟩
    · have hdisj' : ∀ v ∈ R, v ∉ L := fun v hvR hvL => hdisj v hvL hvR
      have hLR' : ∀ u ∈ R, ∀ v ∈ L, u ≠ v ∧ P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1 :=
        fun u hu v hv => ⟨(hLR v hv u hu).1.symm, (hLR v hv u hu).2.2, (hLR v hv u hu).2.1⟩
      have hnhL : ∀ z : Fin (2 * m), z ∈ nhList7 htV P' y ↔ z ∈ L := fun z => by
        constructor
        · intro hz
          rcases (hC_LR z).mp (hnh_sub_C z hz) with hzL | hzR
          · exact hzL
          · simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hz
            dsimp only [adjH7] at hz
            exact absurd hz.2.2 (hRR y hyR z hzR hz.2.1)
        · intro hzL
          have hrel := hLR' y hyR z hzL
          simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq]
          exact ⟨hC_lt z (hLC z hzL), hrel.1, hrel.2⟩
      exact ⟨R, L, hR_nd, hL_nd, hlen.symm, hyR,
        fun v hv => hC_lt v (hRC v hv), fun v hv => hC_lt v (hLC v hv),
        hdisj', hR_m1, hL_m1, hLR', hRR, hLL, hnhL,
        fun z => (hC_LR z).trans or_comm⟩

private theorem even_nonH_din_k22_7 {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    {y : Fin (2 * m)} (hy : y.val < 2 * t) :
    let htV : 2 * t ≤ 2 * m := by omega
    let s := 2 * m - 2 * t - 1
    let h := (nhNonM1List7 htV P' y).length
    let dout := (doutV1NonH7 htV P' y).length
    let uy := (uyList7 (t := t) P' y).length
    h = 1 → uy = 0 ∧
      let x := mate7 htV P' y
      x.val < 2 * t ∧ x ≠ y ∧ ¬ adjH7 P' y x ∧
      (nhNonM1List7 htV P' x).length = 1 ∧ mate7 htV P' x = y ∧
      2 * ((dinV1NonH7 htV P' y).filter (fun w => decide (w ≠ x))).length + 2 * s + 1 ≤
        2 * dout + 6 := by
  intro htV s h dout uy hh1
  dsimp only [h] at hh1
  have hdeg_eq := doutV1NonH7_add_deg hm ht P' hno hM1 hUH hpiv hCaseIb hy
  change (nhNonM1List7 htV P' y).length + 1 + uy + dout = m - 1 at hdeg_eq
  have hnh_len := nhList7_length_eq htV P' hM1 hy
  have hnh_nd : (nhList7 htV P' y).Nodup := (nodup_v1List7 htV).filter _
  have hnh_spec : ∀ v ∈ nhList7 htV P' y, v ≠ y ∧ P'.rank y v ≤ m - 1 := by
    intro v hv
    simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hv
    dsimp only [adjH7] at hv
    exact ⟨hv.2.1.symm, hv.2.2.1⟩
  have huy0 : uy = 0 := uyList7_eq_zero_of_h_ge_1 hm ht P' hno hM1 hUH hpiv hCaseIb hy (by omega)
  have hmate := mate7_spec hm ht P' hno hM1 hUH hpiv hCaseIb hy hh1
  refine ⟨huy0, hmate.1, hmate.2.1, hmate.2.2.1, hmate.2.2.2.1, hmate.2.2.2.2, ?_⟩
  have hnh_ne : nhList7 htV P' y ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨b, hb_mem, hrb_ge, hrb_le, _⟩ :=
    argmax_rank_ge7 P' y (nhList7 htV P' y) hnh_nd hnh_ne hnh_spec
  let T := P'.rank y b + (m - 1)
  have hh1_le : 1 ≤ (nhNonM1List7 (by omega : 2 * t ≤ 2 * m) P' y).length := Nat.le_of_eq hh1.symm
  have htail := tail_slot_bound7 hm ht P' hno hM1 hUH hpiv hCaseIb hy hb_mem hh1_le (Nat.le_refl T)
  have hcross := cross_exception_le_one7 hm ht P' hno hM1 hUH hpiv hCaseIb hy hb_mem hh1_le
  let x := mate7 htV P' y
  let C := reachList7 htV P' y
  change ((dinV1NonH7 htV P' y).filter (fun w => decide (T ≤ P'.rank y w))).length + (2 * m - 2 * t) ≤
    2 * m - T at htail
  change ((dinV1NonH7 htV P' y).filter (fun w => decide (w ∉ C ∧ P'.rank y w < P'.rank y b + (m - 1)))).length ≤
    1 ∧ _ at hcross
  have hC_only : ∀ w ∈ C, w ≠ y → w ∈ nhList7 htV P' y ∨ w = x := by
    intro w hw hwy
    have hw' := (reachList7_iff hm ht P' hno hM1 hUH hpiv hCaseIb hy w).mp hw
    rcases half_adj_of_reachInH hm ht P' hno hM1 hUH hpiv hCaseIb hw'.2 hwy.symm with h1 | h2
    · left
      simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq]
      exact ⟨hw'.1, hwy.symm, h1⟩
    · by_cases hwm : m1Partner w = m1Partner y
      · exfalso
        exact hwy (by have := congrArg m1Partner hwm; rwa [m1Partner_involution w, m1Partner_involution y] at this)
      · have hm_in : m1Partner w ∈ nhNonM1List7 htV P' y := by
          simp only [nhNonM1List7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq]
          exact ⟨m1Partner_lt hw'.1, hwm, fun h => by rw [h] at h2; exact rank_diag_gt_m_sub1 hm h2.1, h2⟩
        right
        have h0 : (nhNonM1List7 htV P' y)[0]'(by omega) = m1Partner w := by
          have h_eq_mem : ∀ u ∈ nhNonM1List7 htV P' y, ∀ v ∈ nhNonM1List7 htV P' y, u = v := by
            intro u hu v hv
            cases hL : nhNonM1List7 htV P' y with
            | nil => simp [hL] at hh1
            | cons a as =>
              cases as with
              | nil => rw [hL] at hu hv; exact (List.mem_singleton.mp hu).trans (List.mem_singleton.mp hv).symm
              | cons c cs => simp [hL] at hh1
          exact h_eq_mem _ (List.getElem_mem _) _ hm_in
        have hmate_eq : mate7 htV P' y = m1Partner ((nhNonM1List7 htV P' y)[0]'(by omega)) := by
          unfold mate7
          split
          · rfl
          · contradiction
        dsimp only [x]
        rw [hmate_eq, h0, m1Partner_involution]
  have hsub : ((dinV1NonH7 htV P' y).filter (fun w => decide (w ≠ x))).length ≤
      ((dinV1NonH7 htV P' y).filter (fun w => decide (T ≤ P'.rank y w))).length +
        ((dinV1NonH7 htV P' y).filter (fun w => decide (w ∉ C ∧ P'.rank y w < T))).length := by
    have hp := list_filter_partition_len ((dinV1NonH7 htV P' y).filter (fun w => decide (w ≠ x)))
      (fun w => decide (T ≤ P'.rank y w))
    have h1 : (((dinV1NonH7 htV P' y).filter (fun w => decide (w ≠ x))).filter
        (fun w => decide (T ≤ P'.rank y w))).length ≤
        ((dinV1NonH7 htV P' y).filter (fun w => decide (T ≤ P'.rank y w))).length := by
      rw [List.filter_filter]
      exact list_filter_sub_len _ _ _ (fun w _ hw => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        exact decide_eq_true hw.1)
    have h2 : (((dinV1NonH7 htV P' y).filter (fun w => decide (w ≠ x))).filter
        (fun w => !decide (T ≤ P'.rank y w))).length ≤
        ((dinV1NonH7 htV P' y).filter (fun w => decide (w ∉ C ∧ P'.rank y w < T))).length := by
      rw [List.filter_filter]
      apply list_filter_sub_len
      intro w hw hpred
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hpred ⊢
      refine ⟨fun hwC => ?_, by omega⟩
      simp only [dinV1NonH7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hw
      rcases hC_only w hwC hw.2.1 with hw_nh | rfl
      · simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hw_nh
        dsimp only [adjH7] at hw_nh
        omega
      · exact hpred.2 rfl
    omega
  dsimp only [T, s, dout, uy, x, C] at htail hcross hsub hdeg_eq huy0 ⊢
  rw [huy0] at hdeg_eq
  clear hno hM1 hUH hpiv hCaseIb hC_only hnh_nd hnh_spec hmate
  omega

private theorem even_nonH_din_h0_7 {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    {y : Fin (2 * m)} (hy : y.val < 2 * t) :
    let htV : 2 * t ≤ 2 * m := by omega
    let s := 2 * m - 2 * t - 1
    let h := (nhNonM1List7 htV P' y).length
    let din := (dinV1NonH7 htV P' y).length
    let dout := (doutV1NonH7 htV P' y).length
    let uy := (uyList7 (t := t) P' y).length
    h = 0 → (uy = 0 → din + s + 2 ≤ dout + 3) ∧ (uy ≠ 0 → uy = 1 ∧ din + s ≤ dout + 3) := by
  intro htV s h din dout uy hh0
  have hdeg_eq := doutV1NonH7_add_deg hm ht P' hno hM1 hUH hpiv hCaseIb hy
  change h + 1 + uy + dout = m - 1 at hdeg_eq
  have hno_z := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb y hy
  have hd_nd : (dinV1NonH7 htV P' y).Nodup := (nodup_v1List7 htV).filter _
  have hm2m : m ≤ 2 * m := Nat.le_mul_of_pos_left m (by decide)
  have hW_spec : ∀ w ∈ dinV1NonH7 htV P' y, w.val < 2 * t ∧ w ≠ y ∧ m ≤ P'.rank y w := by
    intro w hw
    simp only [dinV1NonH7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hw
    exact ⟨hw.1, hw.2.1, hw.2.2.2⟩
  constructor
  · intro huy0
    let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    let U_tail := z :: u0List5 (m := m) t
    have hz_notin : z ∉ u0List5 (m := m) t := fun h => by
      have := (mem_u0List7 ht hm z).mp h
      dsimp [z] at this; omega
    have hU_nd : U_tail.Nodup := List.nodup_cons.mpr ⟨hz_notin, nodup_u0List7⟩
    have hU_len : U_tail.length = 2 * m - 2 * t := by
      have hu0 := u0List7_length (by omega : 1 ≤ m) (by omega : 2 * t ≤ 2 * m - 1)
      simp only [U_tail, List.length_cons, hu0]
      omega
    have hU_spec : ∀ u ∈ U_tail, 2 * t ≤ u.val ∧ m ≤ P'.rank y u := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu0
      · exact ⟨by simp [z]; omega, hno_z⟩
      · have hu0' := (mem_u0List7 ht hm u).mp hu0
        have huy_eq0 : uyList7 (t := t) P' y = [] := List.length_eq_zero_iff.mp huy0
        have hnot : ¬ (P'.rank y u ≤ m - 1) := by
          have := List.filter_eq_nil_iff.mp huy_eq0 u hu0
          simpa using this
        exact ⟨hu0'.1, by omega⟩
    have hslot := slot_pigeonhole_tail7 P' y hy m hm2m (dinV1NonH7 htV P' y) U_tail hd_nd hU_nd hW_spec hU_spec
    dsimp only [s, din, dout, uy] at hdeg_eq hh0 huy0 hU_len hslot ⊢
    rw [hh0, huy0] at hdeg_eq
    clear hno hM1 hUH hpiv hCaseIb hd_nd hU_nd hU_spec hz_notin hW_spec hm2m
    omega
  · intro huy_ne
    have huy_le := uyList7_le_one hm ht P' hno hM1 hUH hpiv hCaseIb hy
    have huy1 : uy = 1 := by omega
    refine ⟨huy1, ?_⟩
    let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    let U_rest := (u0List5 (m := m) t).filter (fun u => !decide (P'.rank y u ≤ m - 1))
    have hpart := list_filter_partition_len (u0List5 (m := m) t) (fun u => decide (P'.rank y u ≤ m - 1))
    have hu0_len := u0List7_length (by omega : 1 ≤ m) (by omega : 2 * t ≤ 2 * m - 1)
    change uy + U_rest.length = (u0List5 (m := m) t).length at hpart
    have hrest_len : U_rest.length = 2 * m - 2 * t - 2 := by omega
    let U_tail := z :: U_rest
    have hz_notin : z ∉ U_rest := fun h => by
      have hm' := (mem_u0List7 ht hm z).mp (List.mem_filter.mp h).1
      dsimp [z] at hm'; omega
    have hU_nd : U_tail.Nodup := List.nodup_cons.mpr ⟨hz_notin, nodup_u0List7.filter _⟩
    have hU_spec : ∀ u ∈ U_tail, 2 * t ≤ u.val ∧ m ≤ P'.rank y u := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu0
      · exact ⟨by simp [z]; omega, hno_z⟩
      · have hf := List.mem_filter.mp hu0
        have hu0' := (mem_u0List7 ht hm u).mp hf.1
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hf
        exact ⟨hu0'.1, by omega⟩
    have hslot := slot_pigeonhole_tail7 P' y hy m hm2m (dinV1NonH7 htV P' y) U_tail hd_nd hU_nd hW_spec hU_spec
    simp only [U_tail, List.length_cons, hrest_len] at hslot
    dsimp only [s, din, dout, uy] at hdeg_eq hh0 huy1 hslot ⊢
    rw [hh0, huy1] at hdeg_eq
    clear hno hM1 hUH hpiv hCaseIb hd_nd hU_nd hU_spec hz_notin hpart hu0_len huy_le hW_spec hm2m
    omega

/-- **Breakthrough 7A-2 (`even_nonH_din_tight`)**:
    All 5 tight bounds on `dinV1NonH7(y)` for every `y ∈ V₁` (`s := 2 * m - 2 * t - 1`):
    1. Clique `K_{2q}` (`q ≥ 2`): `|U_y| = 0` and `din + s + 1 ≤ dout + 3`.
    2a. Bipartite `K_{q,q}` (`q ≥ 3`) Case 1: `|U_y| = 0` and `din + s ≤ dout + 3`.
    2b. Bipartite `K_{q,q}` (`q ≥ 3`) Case 2: `|U_y| = 0` and `din + s + 1 ≤ dout + 3`.
    3. `K_{2,2}` (`h = 1`): `|U_y| = 0`, `mate7` is an involution with non-edge `y ≁ mate7 y`,
       and `2 * dinCross + 2 * s + 1 ≤ 2 * dout + 6`.
    4. Isolated `h = 0, |U_y| = 0`: `din + s + 2 ≤ dout + 3`.
    5. Isolated `h = 0, |U_y| ≠ 0`: `|U_y| = 1` and `din + s ≤ dout + 3`. -/
theorem even_nonH_din_tight {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    {y : Fin (2 * m)} (hy : y.val < 2 * t) :
    let htV : 2 * t ≤ 2 * m := by omega
    let s := 2 * m - 2 * t - 1
    let h := (nhNonM1List7 htV P' y).length
    let din := (dinV1NonH7 htV P' y).length
    let dout := (doutV1NonH7 htV P' y).length
    let uy := (uyList7 (t := t) P' y).length
    (2 ≤ h → uy = 0 ∧
      ((∀ a ∈ nhList7 htV P' y, ∀ b ∈ nhList7 htV P' y, a ≠ b → adjH7 P' a b) →
        din + s + 1 ≤ dout + 3) ∧
      ((∃ a ∈ nhList7 htV P' y, ∃ b ∈ nhList7 htV P' y, a ≠ b ∧ ¬ adjH7 P' a b) →
        (din + s ≤ dout + 3) ∧
        (∀ b ∈ nhList7 htV P' y, (∀ v ∈ nhList7 htV P' y, P'.rank y v ≤ P'.rank y b) →
          (∃ a_bad ∈ nhList7 htV P' y, a_bad ≠ b ∧ P'.rank b a_bad = m) →
          din + s + 1 ≤ dout + 3))) ∧
    (h = 1 → uy = 0 ∧
      let x := mate7 htV P' y
      x.val < 2 * t ∧ x ≠ y ∧ ¬ adjH7 P' y x ∧
      (nhNonM1List7 htV P' x).length = 1 ∧ mate7 htV P' x = y ∧
      2 * ((dinV1NonH7 htV P' y).filter (fun w => decide (w ≠ x))).length + 2 * s + 1 ≤
        2 * dout + 6) ∧
    (h = 0 →
      (uy = 0 → din + s + 2 ≤ dout + 3) ∧
      (uy ≠ 0 → uy = 1 ∧ din + s ≤ dout + 3)) := by
  intro htV s h din dout uy
  have hdeg_eq := doutV1NonH7_add_deg hm ht P' hno hM1 hUH hpiv hCaseIb hy
  change h + 1 + uy + dout = m - 1 at hdeg_eq
  have hno_z := even_no_zin hm ht P' hno hM1 hUH hpiv hCaseIb y hy
  have hnh_len := nhList7_length_eq htV P' hM1 hy
  have hnh_nd : (nhList7 htV P' y).Nodup := (nodup_v1List7 htV).filter _
  have hnh_spec : ∀ v ∈ nhList7 htV P' y, v ≠ y ∧ P'.rank y v ≤ m - 1 := by
    intro v hv
    simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hv
    dsimp only [adjH7] at hv
    exact ⟨hv.2.1.symm, hv.2.2.1⟩
  have hd_nd : (dinV1NonH7 htV P' y).Nodup := (nodup_v1List7 htV).filter _
  refine ⟨?_, even_nonH_din_k22_7 hm ht P' hno hM1 hUH hpiv hCaseIb hy,
    even_nonH_din_h0_7 hm ht P' hno hM1 hUH hpiv hCaseIb hy⟩
  · -- Classes 1 & 2 (`2 ≤ h`)
    intro hh
    have huy0 : uy = 0 := uyList7_eq_zero_of_h_ge_1 hm ht P' hno hM1 hUH hpiv hCaseIb hy (by omega)
    refine ⟨huy0, ?_, ?_⟩
    · -- Class 1: Clique `K_{2q}` (`q ≥ 2`)
      intro hclique
      have hnh_ne : nhList7 htV P' y ≠ [] := List.length_pos_iff.mp (by omega)
      obtain ⟨b, hb_mem, hrb_ge, _, _⟩ :=
        argmax_rank_ge7 P' y (nhList7 htV P' y) hnh_nd hnh_ne hnh_spec
      let C := reachList7 htV P' y
      have hC_nd : C.Nodup := (nodup_v1List7 htV).filter _
      have hC_iff := reachList7_iff hm ht P' hno hM1 hUH hpiv hCaseIb hy
      have hC_sub_nh : ∀ w ∈ C, w ≠ y → w ∈ nhList7 htV P' y := by
        rcases even_H_component_dichotomy hm ht P' hno hM1 hUH hpiv hCaseIb C hC_nd y hy hC_iff with
          hC_cl | ⟨L, R, hL_nd, hR_nd, hlen, hLC, hRC, hC_LR, hdisj, hL_m1, hR_m1, hLR, hLL, hRR⟩
        · intro w hw hwy
          have hw_lt := ((hC_iff w).mp hw).1
          have hyC : y ∈ C := (hC_iff y).mpr ⟨hy, ReachInH.refl y hy⟩
          simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq]
          exact ⟨hw_lt, hwy.symm, hC_cl y hyC w hw hwy.symm⟩
        · exfalso
          have hnh_sub_C : ∀ z ∈ nhList7 htV P' y, z ∈ C := fun z hz => by
            simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hz
            dsimp only [adjH7] at hz
            exact (hC_iff z).mpr ⟨hz.1, ReachInH.step (ReachInH.refl y hy) hz.1 hz.2.1 hz.2.2.1 hz.2.2.2⟩
          have hyC : y ∈ C := (hC_iff y).mpr ⟨hy, ReachInH.refl y hy⟩
          rcases (hC_LR y).mp hyC with hyL | hyR
          · have hnh_R : ∀ z : Fin (2 * m), z ∈ nhList7 htV P' y ↔ z ∈ R := fun z => by
              constructor
              · intro hz
                rcases (hC_LR z).mp (hnh_sub_C z hz) with hzL | hzR
                · simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hz
                  dsimp only [adjH7] at hz
                  exact absurd hz.2.2 (hLL y hyL z hzL hz.2.1)
                · exact hzR
              · intro hzR
                have hrel := hLR y hyL z hzR
                simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq]
                exact ⟨((hC_iff z).mp (hRC z hzR)).1, hrel.1, hrel.2⟩
            have hR_len : 3 ≤ R.length := by
              have := nodup_length_eq_of_mem_iff7 hnh_nd hR_nd hnh_R; omega
            cases hRL : R with
            | nil => simp [hRL] at hR_len
            | cons r0 rs =>
              cases rs with
              | nil => simp [hRL] at hR_len
              | cons r1 rs2 =>
                have hr0 : r0 ∈ nhList7 htV P' y := (hnh_R r0).mpr (hRL ▸ List.mem_cons_self)
                have hr1 : r1 ∈ nhList7 htV P' y := (hnh_R r1).mpr (hRL ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                have hnd' := List.nodup_cons.mp (hRL ▸ hR_nd)
                have h01 : r0 ≠ r1 := fun h => hnd'.1 (h ▸ List.mem_cons_self)
                exact hRR r0 (hRL ▸ List.mem_cons_self) r1 (hRL ▸ List.mem_cons_of_mem _ List.mem_cons_self) h01
                  (hclique r0 hr0 r1 hr1 h01).2
          · have hnh_L : ∀ z : Fin (2 * m), z ∈ nhList7 htV P' y ↔ z ∈ L := fun z => by
              constructor
              · intro hz
                rcases (hC_LR z).mp (hnh_sub_C z hz) with hzL | hzR
                · exact hzL
                · simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hz
                  dsimp only [adjH7] at hz
                  exact absurd hz.2.2 (hRR y hyR z hzR hz.2.1)
              · intro hzL
                have hrel := hLR z hzL y hyR
                simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq]
                exact ⟨((hC_iff z).mp (hLC z hzL)).1, hrel.1.symm, hrel.2.2, hrel.2.1⟩
            have hL_len : 3 ≤ L.length := by
              have := nodup_length_eq_of_mem_iff7 hnh_nd hL_nd hnh_L; omega
            cases hLL_l : L with
            | nil => simp [hLL_l] at hL_len
            | cons l0 ls =>
              cases ls with
              | nil => simp [hLL_l] at hL_len
              | cons l1 ls2 =>
                have hl0 : l0 ∈ nhList7 htV P' y := (hnh_L l0).mpr (hLL_l ▸ List.mem_cons_self)
                have hl1 : l1 ∈ nhList7 htV P' y := (hnh_L l1).mpr (hLL_l ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                have hnd' := List.nodup_cons.mp (hLL_l ▸ hL_nd)
                have h01 : l0 ≠ l1 := fun h => hnd'.1 (h ▸ List.mem_cons_self)
                exact hLL l0 (hLL_l ▸ List.mem_cons_self) l1 (hLL_l ▸ List.mem_cons_of_mem _ List.mem_cons_self) h01
                  (hclique l0 hl0 l1 hl1 h01).2
      let T := P'.rank y b + (m - 1)
      have hh1_le : 1 ≤ (nhNonM1List7 (by omega : 2 * t ≤ 2 * m) P' y).length := Nat.le_trans (by decide) hh
      have htail := tail_slot_bound7 hm ht P' hno hM1 hUH hpiv hCaseIb hy hb_mem hh1_le (Nat.le_refl T)
      have hcross := cross_exception_le_one7 hm ht P' hno hM1 hUH hpiv hCaseIb hy hb_mem hh1_le
      change ((dinV1NonH7 htV P' y).filter (fun w => decide (T ≤ P'.rank y w))).length + (2 * m - 2 * t) ≤
        2 * m - T at htail
      change ((dinV1NonH7 htV P' y).filter (fun w => decide (w ∉ C ∧ P'.rank y w < P'.rank y b + (m - 1)))).length ≤
        1 ∧ _ at hcross
      have hpart := list_filter_partition_len (dinV1NonH7 htV P' y) (fun w => decide (T ≤ P'.rank y w))
      have hnot_in_C : ((dinV1NonH7 htV P' y).filter (fun w => !decide (T ≤ P'.rank y w))).length ≤
          ((dinV1NonH7 htV P' y).filter (fun w => decide (w ∉ C ∧ P'.rank y w < T))).length := by
        apply list_filter_sub_len
        intro w hw hpred
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hpred ⊢
        refine ⟨fun hwC => ?_, by omega⟩
        simp only [dinV1NonH7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hw
        have hwnh := hC_sub_nh w hwC hw.2.1
        simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hwnh
        dsimp only [adjH7] at hwnh
        omega
      dsimp only [T, s, din, dout, uy, C] at htail hcross hpart hnot_in_C hdeg_eq huy0 ⊢
      rw [huy0] at hdeg_eq
      clear hno hM1 hUH hpiv hCaseIb hC_sub_nh hC_iff hC_nd hnh_nd hnh_spec hd_nd hclique
      omega
    · -- Class 2: Bipartite `K_{q, q}` (`q ≥ 3`)
      intro hbipartite
      obtain ⟨a0, ha0, b0, hb0, hab0_ne, hnot_adj0⟩ := hbipartite
      rcases dich_of_nh hm ht P' hno hM1 hUH hpiv hCaseIb hy with
        hcl | ⟨L, R, hL_nd, hR_nd, hlen, hyL, hL_lt, hR_lt, hdisj, hL_m1, hR_m1, hLR, hLL, hRR, hnhR, hCR⟩
      · exact absurd (hcl a0 ha0 b0 hb0 hab0_ne) hnot_adj0
      have hR_len : 3 ≤ R.length := by
        have := nodup_length_eq_of_mem_iff7 hnh_nd hR_nd hnhR; omega
      have hnh_ne : nhList7 htV P' y ≠ [] := List.length_pos_iff.mp (by omega)
      have hcore : ∀ b ∈ nhList7 htV P' y,
          (∀ v ∈ nhList7 htV P' y, P'.rank y v ≤ P'.rank y b) →
          (din + s ≤ dout + 3) ∧
          ((∃ a_bad ∈ nhList7 htV P' y, a_bad ≠ b ∧ P'.rank b a_bad = m) →
            din + s + 1 ≤ dout + 3) := by
        intro b hb_mem hb_max
        have hR'_nd : ((nhList7 htV P' y).filter (fun v => decide (v ≠ b))).Nodup := hnh_nd.filter _
        have hR'_len : ((nhList7 htV P' y).filter (fun v => decide (v ≠ b))).length = (nhList7 htV P' y).length - 1 := by
          have h1 := list_filter_single_len (nhList7 htV P' y) hnh_nd b hb_mem
          have hpart := list_filter_partition_len (nhList7 htV P' y) (fun v => decide (v ≠ b))
          have heq_f : ((nhList7 htV P' y).filter (fun v => !decide (v ≠ b))).length =
              ((nhList7 htV P' y).filter (fun v => decide (v = b))).length := by
            apply list_filter_len_eq_of_iff
            intro v _; by_cases h : v = b <;> simp [h]
          omega
        have hR'_ne : (nhList7 htV P' y).filter (fun v => decide (v ≠ b)) ≠ [] :=
          List.length_pos_iff.mp (by omega)
        obtain ⟨a, ha_mem', hra_ge, hra_le, ha_max⟩ := argmax_rank_ge7 P' y
          ((nhList7 htV P' y).filter (fun v => decide (v ≠ b))) hR'_nd hR'_ne
          (fun v hv => hnh_spec v (List.mem_filter.mp hv).1)
        have ha_mem : a ∈ nhList7 htV P' y := (List.mem_filter.mp ha_mem').1
        have hab_ne : a ≠ b := decide_eq_true_eq.mp (List.mem_filter.mp ha_mem').2
        have hrb_gt_ra : P'.rank y a < P'.rank y b := by
          have h1 := hb_max a ha_mem
          have h2 : P'.rank y a ≠ P'.rank y b := fun h => hab_ne (P'.valid.2.2 y a b h)
          omega
        let T := P'.rank y a + (m - 1)
        have hT_lt : T < P'.rank y b + (m - 1) := by omega
        have hh1_le : 1 ≤ (nhNonM1List7 (by omega : 2 * t ≤ 2 * m) P' y).length := Nat.le_trans (by decide) hh
        have htail := tail_slot_bound7 hm ht P' hno hM1 hUH hpiv hCaseIb hy hb_mem hh1_le (Nat.le_of_lt hT_lt)
        have hcross := cross_exception_le_one7 hm ht P' hno hM1 hUH hpiv hCaseIb hy hb_mem hh1_le
        change ((dinV1NonH7 htV P' y).filter (fun w => decide (T ≤ P'.rank y w))).length + (2 * m - 2 * t) ≤
          2 * m - T at htail
        change ((dinV1NonH7 htV P' y).filter (fun w => decide (w ∉ reachList7 htV P' y ∧ P'.rank y w < P'.rank y b + (m - 1)))).length ≤
          1 ∧ _ at hcross
        have hpart := list_filter_partition_len (dinV1NonH7 htV P' y) (fun w => decide (T ≤ P'.rank y w))
        have hkill_b_a : P'.rank b a ≠ m →
            ∀ w ∈ L, w ≠ y → P'.rank w y ≤ m - 1 → ¬ (P'.rank y w < T) := by
          intro hba_ne_m w hwL hwy hwy_le hw_lt
          apply bipartite_intra_kill7 hm ht P' hno hM1 hUH hpiv hCaseIb
            L R hL_lt hR_lt hdisj hL_m1 hR_m1 hLR hLL hyL hwL ((hnhR b).mp hb_mem) ((hnhR a).mp ha_mem)
            hwy hab_ne.symm hR_len hR_nd hwy_le (by omega) (by omega)
          intro u0 hu0_1 hu0_2 _ ⟨h1, h2⟩
          have haR : a ∈ R := (hnhR a).mp ha_mem
          have hbR : b ∈ R := (hnhR b).mp hb_mem
          have hnotH := hRR a haR b hbR hab_ne
          have hba_ge : m ≤ P'.rank b a := by
            apply Classical.byContradiction
            intro hlt
            exact hnotH ⟨by omega, by omega⟩
          have hbz_ne : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ b := fun h => by
            have := congrArg Fin.val h; simp at this; have := hR_lt b hbR; omega
          have hbz_bd := (P'.valid.2.1 b ⟨2 * m - 1, by omega⟩ hbz_ne).2
          omega
        constructor
        · -- General Case 1+2 bound: `din + s ≤ dout + 3`
          by_cases hcase2 : ∃ a_bad ∈ nhList7 htV P' y, a_bad ≠ b ∧ P'.rank b a_bad = m
          · obtain ⟨a_bad, habad_mem, habad_ne, hr_bad⟩ := hcase2
            have hzero_lt : ((dinV1NonH7 htV P' y).filter (fun w => !decide (T ≤ P'.rank y w))).length = 0 := by
              apply List.length_eq_zero_iff.mpr
              apply List.filter_eq_nil_iff.mpr
              intro w hw
              simp only [Bool.not_eq_true', decide_eq_false_iff_not]
              intro hnotT
              simp only [dinV1NonH7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hw
              by_cases hwC : w ∈ reachList7 htV P' y
              · rcases (hCR w).mp hwC with hwL | hwR
                · by_cases ha_eq : a = a_bad
                  · apply bipartite_intra_kill7 hm ht P' hno hM1 hUH hpiv hCaseIb
                      L R hL_lt hR_lt hdisj hL_m1 hR_m1 hLR hLL hyL hwL
                      ((hnhR a_bad).mp habad_mem) ((hnhR b).mp hb_mem)
                      hw.2.1 habad_ne hR_len hR_nd hw.2.2.1 (by rw [← ha_eq]; omega) (by omega)
                    intro u0 hu0_1 hu0_2 hbu0 ⟨h1, _⟩
                    omega
                  · apply hkill_b_a (fun heq => ha_eq (P'.valid.2.2 b a a_bad (heq.trans hr_bad.symm)))
                      w hwL hw.2.1 hw.2.2.1 (by omega)
                · have hwb := hLR y hyL w hwR
                  omega
              · have hce := hcross.2 w (by
                  simp only [List.mem_filter, decide_eq_true_eq]
                  exact ⟨by simp only [dinV1NonH7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq]; exact hw,
                    hwC, by omega⟩)
                have hmeq : m1Partner w = a_bad := P'.valid.2.2 b _ _ (hce.2.1.trans hr_bad.symm)
                have hm_in : m1Partner w ∈ L ∨ m1Partner w ∈ R := Or.inr (hmeq ▸ (hnhR a_bad).mp habad_mem)
                have hw_in : w ∈ L ∨ w ∈ R := by
                  rcases hm_in with hL' | hR'
                  · right; simpa [m1Partner_involution] using hL_m1 _ hL'
                  · left; simpa [m1Partner_involution] using hR_m1 _ hR'
                exact hwC ((hCR w).mpr hw_in)
            dsimp only [T, s, din, dout, uy] at htail hcross hpart hzero_lt hdeg_eq huy0 ⊢
            rw [huy0] at hdeg_eq
            omega
          · have hsub_cross : ((dinV1NonH7 htV P' y).filter (fun w => !decide (T ≤ P'.rank y w))).length ≤
                ((dinV1NonH7 htV P' y).filter (fun w => decide (w ∉ reachList7 htV P' y ∧ P'.rank y w < P'.rank y b + (m - 1)))).length := by
              apply list_filter_sub_len
              intro w hw hpred
              simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hpred ⊢
              refine ⟨fun hwC => ?_, by omega⟩
              simp only [dinV1NonH7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hw
              rcases (hCR w).mp hwC with hwL | hwR
              · exact hkill_b_a (fun heq => hcase2 ⟨a, ha_mem, hab_ne, heq⟩)
                  w hwL hw.2.1 hw.2.2.1 (by omega)
              · have hwb := hLR y hyL w hwR
                omega
            dsimp only [T, s, din, dout, uy] at htail hcross hpart hsub_cross hdeg_eq huy0 ⊢
            rw [huy0] at hdeg_eq
            omega
        · -- Case 2 tightened bound: `din + s + 1 ≤ dout + 3`
          rintro ⟨a_bad, habad_mem, habad_ne, hr_bad⟩
          have hzero_lt : ((dinV1NonH7 htV P' y).filter (fun w => !decide (T ≤ P'.rank y w))).length = 0 := by
            apply List.length_eq_zero_iff.mpr
            apply List.filter_eq_nil_iff.mpr
            intro w hw
            simp only [Bool.not_eq_true', decide_eq_false_iff_not]
            intro hnotT
            simp only [dinV1NonH7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hw
            by_cases hwC : w ∈ reachList7 htV P' y
            · rcases (hCR w).mp hwC with hwL | hwR
              · by_cases ha_eq : a = a_bad
                · apply bipartite_intra_kill7 hm ht P' hno hM1 hUH hpiv hCaseIb
                    L R hL_lt hR_lt hdisj hL_m1 hR_m1 hLR hLL hyL hwL
                    ((hnhR a_bad).mp habad_mem) ((hnhR b).mp hb_mem)
                    hw.2.1 habad_ne hR_len hR_nd hw.2.2.1 (by rw [← ha_eq]; omega) (by omega)
                  intro u0 hu0_1 hu0_2 hbu0 ⟨h1, _⟩
                  exact rank_m_add_m_sub1_kill hm hr_bad h1 hbu0
                · apply bipartite_intra_kill7 hm ht P' hno hM1 hUH hpiv hCaseIb
                    L R hL_lt hR_lt hdisj hL_m1 hR_m1 hLR hLL hyL hwL
                    ((hnhR b).mp hb_mem) ((hnhR a).mp ha_mem)
                    hw.2.1 hab_ne.symm hR_len hR_nd hw.2.2.1 (by omega) (by omega)
                  intro u0 hu0_1 hu0_2 _ ⟨h1, h2⟩
                  have hnotH := hRR a ((hnhR a).mp ha_mem) b ((hnhR b).mp hb_mem) hab_ne
                  have hba_ge : m ≤ P'.rank b a := by
                    apply Classical.byContradiction
                    intro hlt; exact hnotH ⟨by omega, by omega⟩
                  have hba_ne_m : P'.rank b a ≠ m := fun heq =>
                    ha_eq (P'.valid.2.2 b a a_bad (heq.trans hr_bad.symm))
                  have hbz_ne : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ b := fun h => by
                    have := congrArg Fin.val h; simp at this; have := hR_lt b ((hnhR b).mp hb_mem); omega
                  have hbz_bd := (P'.valid.2.1 b ⟨2 * m - 1, by omega⟩ hbz_ne).2
                  exact rank_add_m_sub1_ne_m hm hba_ge hba_ne_m h2 hbz_bd
              · have hwb := hLR y hyL w hwR
                omega
            · have hce := hcross.2 w (by
                simp only [List.mem_filter, decide_eq_true_eq]
                exact ⟨by simp only [dinV1NonH7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq]; exact hw,
                  hwC, by omega⟩)
              have hmeq : m1Partner w = a_bad := P'.valid.2.2 b _ _ (hce.2.1.trans hr_bad.symm)
              have hm_in : m1Partner w ∈ L ∨ m1Partner w ∈ R := Or.inr (hmeq ▸ (hnhR a_bad).mp habad_mem)
              have hw_in : w ∈ L ∨ w ∈ R := by
                rcases hm_in with hL' | hR'
                · right; simpa [m1Partner_involution] using hL_m1 _ hL'
                · left; simpa [m1Partner_involution] using hR_m1 _ hR'
              exact hwC ((hCR w).mpr hw_in)
          clear hno hM1 hUH hpiv hCaseIb hcross hkill_b_a hLR hLL hRR hL_m1 hR_m1 hdisj hL_lt hR_lt hnhR hCR
          dsimp only [T, s, din, dout, uy] at htail hpart hzero_lt hdeg_eq huy0 ⊢
          rw [huy0] at hdeg_eq
          omega
      obtain ⟨b0', hb0'_mem, _, _, hb0'_max⟩ :=
        argmax_rank_ge7 P' y (nhList7 htV P' y) hnh_nd hnh_ne hnh_spec
      exact ⟨(hcore b0' hb0'_mem hb0'_max).1, fun b hb hb_max hbad => (hcore b hb hb_max).2 hbad⟩

/-! ### 4. Global Sum, Breakthrough 7A-3 (`even_ultra_ib_all_s_ge_5`), & 7B Rigidity -/

private theorem sum_filter_swap {α : Type} (A B : List α) (p : α → α → Bool) :
    (B.map (fun y => (A.filter (fun w => p w y)).length)).sum =
    (A.map (fun w => (B.filter (fun y => p w y)).length)).sum := by
  induction A with
  | nil =>
    have h0 : ∀ l : List α, (l.map (fun _ => 0)).sum = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
    simp [h0]
  | cons a as ih =>
    have hsplit : (B.map (fun y => ((a :: as).filter (fun w => p w y)).length)).sum =
        (B.filter (fun y => p a y)).length +
        (B.map (fun y => (as.filter (fun w => p w y)).length)).sum := by
      clear ih
      induction B with
      | nil => simp
      | cons b bs ihb =>
        have hhead : ((a :: as).filter (fun w => p w b)).length =
            (if p a b then 1 else 0) + (as.filter (fun w => p w b)).length := by
          by_cases h : p a b <;> simp [h] <;> omega
        have htail_f : ((b :: bs).filter (fun y => p a y)).length =
            (if p a b then 1 else 0) + (bs.filter (fun y => p a y)).length := by
          by_cases h : p a b <;> simp [h] <;> omega
        rw [List.map_cons, List.sum_cons, ihb, List.map_cons, List.sum_cons, hhead, htail_f]
        omega
    rw [hsplit, ih]
    simp

private theorem sum_din_eq_sum_dout7 {m t : Nat} (ht : 2 * t ≤ 2 * m) (P' : PrefProfile (2 * m)) :
    ((v1List5 t ht).map (fun y => (dinV1NonH7 ht P' y).length)).sum =
    ((v1List5 t ht).map (fun y => (doutV1NonH7 ht P' y).length)).sum := by
  let V1 := v1List5 t ht
  have h1 : (V1.map (fun y => (dinV1NonH7 ht P' y).length)).sum =
      (V1.map (fun w => (V1.filter (fun y => decide (w ≠ y ∧ P'.rank w y ≤ m - 1 ∧ m ≤ P'.rank y w))).length)).sum :=
    sum_filter_swap V1 V1 (fun w y => decide (w ≠ y ∧ P'.rank w y ≤ m - 1 ∧ m ≤ P'.rank y w))
  rw [h1]
  congr 1
  apply List.map_congr_left
  intro w _
  apply list_filter_len_eq_of_iff
  intro y _
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2, h3⟩⟩

private theorem sum_le_of_pointwise {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem sum_add_map {α : Type} (L : List α) (f g : α → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [ih]; omega

private theorem eq_of_le_of_sum_eq {α : Type} (L : List α) (f g : α → Nat)
    (hle : ∀ x ∈ L, f x ≤ g x) (heq : (L.map f).sum = (L.map g).sum) :
    ∀ x ∈ L, f x = g x := by
  induction L with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons] at heq
    have ha := hle a List.mem_cons_self
    have hsum_tail := sum_le_of_pointwise as f g (fun x hx => hle x (List.mem_cons_of_mem _ hx))
    have ha_eq : f a = g a := by omega
    have htail_eq : (as.map f).sum = (as.map g).sum := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact ha_eq
    · exact ih (fun z hz => hle z (List.mem_cons_of_mem _ hz)) htail_eq x hxs

private theorem sum_v1_doubled_ineq7 {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (w : Fin (2 * m) → Nat)
    (hw_bnd : ∀ y : Fin (2 * m), y.val < 2 * t →
      let htV : 2 * t ≤ 2 * m := by omega
      let h := (nhNonM1List7 htV P' y).length
      let uy := (uyList7 (t := t) P' y).length
      ((2 ≤ h ∧ ∀ a ∈ nhList7 htV P' y, ∀ b ∈ nhList7 htV P' y, a ≠ b → adjH7 P' a b) → w y ≤ 2) ∧
      ((2 ≤ h ∧ ∃ a ∈ nhList7 htV P' y, ∃ b ∈ nhList7 htV P' y, a ≠ b ∧ ¬ adjH7 P' a b) →
        ((∀ b ∈ nhList7 htV P' y, (∀ v ∈ nhList7 htV P' y, P'.rank y v ≤ P'.rank y b) →
          (∃ a_bad ∈ nhList7 htV P' y, a_bad ≠ b ∧ P'.rank b a_bad = m)) → w y ≤ 2) ∧
        (w y = 0 ∨ (∃ b ∈ nhList7 htV P' y, (∀ v ∈ nhList7 htV P' y, P'.rank y v ≤ P'.rank y b) ∧
          ∃ a_bad ∈ nhList7 htV P' y, a_bad ≠ b ∧ P'.rank b a_bad = m))) ∧
      (h = 1 → w y ≤ 1) ∧
      (h = 0 → uy = 0 → w y ≤ 4) ∧
      (h = 0 → uy ≠ 0 → w y = 0)) :
    let htV : 2 * t ≤ 2 * m := by omega
    let s := 2 * m - 2 * t - 1
    ((v1List5 t htV).map (fun y => 2 * s + w y)).sum ≤ 6 * (2 * t) := by
  intro htV s
  let V1 := v1List5 t htV
  have hV1_nd : V1.Nodup := nodup_v1List7 htV
  let S := V1.filter (fun y => decide ((nhNonM1List7 htV P' y).length = 1))
  have hS_nd : S.Nodup := hV1_nd.filter _
  let g := mate7 htV P'
  have hg_spec : ∀ y ∈ S, g y ∈ S ∧ g (g y) = y ∧ y ≠ g y ∧ ¬ adjH7 P' y (g y) := by
    intro y hy
    dsimp only [S, V1] at hy
    simp only [List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hy
    have hs := mate7_spec hm ht P' hno hM1 hUH hpiv hCaseIb hy.1 hy.2
    refine ⟨?_, hs.2.2.2.2, hs.2.1.symm, hs.2.2.1⟩
    dsimp only [S, V1]
    simp only [List.mem_filter, mem_v1List7 htV, decide_eq_true_eq]
    exact ⟨hs.1, hs.2.2.2.1⟩
  let intra (y : Fin (2 * m)) : Nat :=
    if (nhNonM1List7 htV P' y).length = 1 ∧ P'.rank (g y) y ≤ m - 1 then 1 else 0
  let dinC (y : Fin (2 * m)) : Nat :=
    if (nhNonM1List7 htV P' y).length = 1 then
      ((dinV1NonH7 htV P' y).filter (fun z => decide (z ≠ g y))).length
    else (dinV1NonH7 htV P' y).length
  have hdin_split : ∀ y ∈ V1, (dinV1NonH7 htV P' y).length ≤ dinC y + intra y := by
    intro y hy
    have hy_lt := (mem_v1List7 htV y).mp hy
    by_cases hh1 : (nhNonM1List7 htV P' y).length = 1
    · have hs := mate7_spec hm ht P' hno hM1 hUH hpiv hCaseIb hy_lt hh1
      have hpart := list_filter_partition_len (dinV1NonH7 htV P' y) (fun z => decide (z ≠ g y))
      have hsingle : ((dinV1NonH7 htV P' y).filter (fun z => !decide (z ≠ g y))).length ≤
          if P'.rank (g y) y ≤ m - 1 then 1 else 0 := by
        by_cases hr : P'.rank (g y) y ≤ m - 1
        · simp only [hr, ↓reduceIte]
          have hsub : ((dinV1NonH7 htV P' y).filter (fun z => !decide (z ≠ g y))).length ≤
              ((v1List5 t htV).filter (fun z => decide (z = g y))).length := by
            apply list_nodup_length_le (((nodup_v1List7 htV).filter _).filter _)
            intro z hz
            simp only [List.mem_filter, mem_v1List7 htV, Bool.not_eq_true',
              decide_eq_false_iff_not, decide_eq_true_eq] at hz ⊢
            exact ⟨hz.1.1, Classical.byContradiction (fun hne => hz.2 hne)⟩
          rw [list_filter_single_len (v1List5 t htV) hV1_nd (g y) ((mem_v1List7 htV _).mpr hs.1)] at hsub
          exact hsub
        · simp only [hr, ↓reduceIte]
          apply Nat.le_of_eq
          apply List.length_eq_zero_iff.mpr
          apply List.filter_eq_nil_iff.mpr
          intro z hz
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          intro hne
          have hzeq : z = g y := Classical.byContradiction (fun h => hne h)
          simp only [dinV1NonH7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hz
          rw [hzeq] at hz
          exact hr hz.2.2.1
      dsimp only [dinC, intra]
      simp only [hh1, true_and, ↓reduceIte] at hsingle ⊢
      omega
    · dsimp only [dinC, intra]
      simp [hh1]
  have hS_pair_sum : 2 * (V1.map intra).sum ≤ S.length := by
    have hV1_intra_eq : (V1.map intra).sum =
        (S.map (fun y => if P'.rank (g y) y ≤ m - 1 then 1 else 0)).sum := by
      have h1 : ∀ l : List (Fin (2 * m)),
          (l.map intra).sum =
          ((l.filter (fun y => decide ((nhNonM1List7 htV P' y).length = 1))).map
            (fun y => if P'.rank (g y) y ≤ m - 1 then 1 else 0)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a as ih =>
          by_cases ha : (nhNonM1List7 htV P' a).length = 1
          · simp [ha, intra, ih]
          · simp [ha, intra, ih]
      exact h1 V1
    let c (w y : Fin (2 * m)) : Bool := decide (P'.rank w y ≤ m - 1)
    have hswap := sum_filter_swap S S (fun w y => decide (w = g y) && c w y)
    have hlhs : (S.map (fun y => (S.filter (fun w => decide (w = g y) && c w y)).length)).sum =
        (S.map (fun y => if P'.rank (g y) y ≤ m - 1 then 1 else 0)).sum := by
      congr 1
      apply List.map_congr_left
      intro y hy
      by_cases hc : P'.rank (g y) y ≤ m - 1
      · simp only [hc, ↓reduceIte]
        have heq : (S.filter (fun w => decide (w = g y) && c w y)).length =
            (S.filter (fun w => decide (w = g y))).length := by
          apply list_filter_len_eq_of_iff
          intro w _; simp [c]; intro h; rw [h]; exact hc
        rw [heq]
        exact list_filter_single_len S hS_nd (g y) (hg_spec y hy).1
      · simp only [hc, ↓reduceIte]
        apply List.length_eq_zero_iff.mpr
        apply List.filter_eq_nil_iff.mpr
        intro w _; simp [c]; intro h; rw [h]; exact Nat.lt_of_not_ge hc
    have hrhs : (S.map (fun w => (S.filter (fun y => decide (w = g y) && c w y)).length)).sum =
        (S.map (fun w => if P'.rank w (g w) ≤ m - 1 then 1 else 0)).sum := by
      congr 1
      apply List.map_congr_left
      intro w hw
      have hgw := hg_spec w hw
      by_cases hc : P'.rank w (g w) ≤ m - 1
      · simp only [hc, ↓reduceIte]
        have heq : (S.filter (fun y => decide (w = g y) && c w y)).length =
            (S.filter (fun y => decide (y = g w))).length := by
          apply list_filter_len_eq_of_iff
          intro y hy
          simp only [Bool.and_eq_true, decide_eq_true_eq, c]
          constructor
          · rintro ⟨h1, _⟩
            have := congrArg g h1
            rw [(hg_spec y hy).2.1] at this
            exact this.symm
          · rintro rfl
            exact ⟨hgw.2.1.symm, hc⟩
        rw [heq]
        exact list_filter_single_len S hS_nd (g w) hgw.1
      · simp only [hc, ↓reduceIte]
        apply List.length_eq_zero_iff.mpr
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simp only [Bool.and_eq_true, decide_eq_true_eq, c]
        rintro ⟨rfl, hrank⟩
        rw [(hg_spec y hy).2.1] at hc
        exact hc hrank
    have hsum_le : (S.map (fun y => if P'.rank (g y) y ≤ m - 1 then 1 else 0)).sum +
        (S.map (fun w => if P'.rank w (g w) ≤ m - 1 then 1 else 0)).sum ≤ S.length := by
      rw [← sum_add_map S]
      have hS_ones : S.length = (S.map (fun _ => 1)).sum := by
        induction S with
        | nil => simp
        | cons _ _ ih => simp [ih]; omega
      rw [hS_ones]
      apply sum_le_of_pointwise
      intro y hy
      have hnot := (hg_spec y hy).2.2.2
      by_cases h1 : P'.rank (g y) y ≤ m - 1 <;> by_cases h2 : P'.rank y (g y) ≤ m - 1 <;>
        simp [h1, h2]
      exact hnot ⟨(hg_spec y hy).2.2.1, h2, h1⟩
    rw [hlhs, hrhs] at hswap
    omega
  have hpt : ∀ y ∈ V1,
      2 * dinC y + 2 * s + w y + (if (nhNonM1List7 htV P' y).length = 1 then 1 else 0) ≤
        2 * (doutV1NonH7 htV P' y).length + 6 := by
    intro y hy
    have hy_lt := (mem_v1List7 htV y).mp hy
    have htight := even_nonH_din_tight hm ht P' hno hM1 hUH hpiv hCaseIb hy_lt
    have hwb := hw_bnd y hy_lt
    dsimp only at htight hwb
    by_cases h2 : 2 ≤ (nhNonM1List7 htV P' y).length
    · have hc12 := htight.1 h2
      have hh1_f : ¬ (nhNonM1List7 htV P' y).length = 1 := by omega
      simp only [dinC, hh1_f, ↓reduceIte]
      by_cases hcl : ∀ a ∈ nhList7 htV P' y, ∀ b ∈ nhList7 htV P' y, a ≠ b → adjH7 P' a b
      · have := hc12.2.1 hcl
        have := hwb.1 ⟨h2, hcl⟩
        omega
      · have hex : ∃ a ∈ nhList7 htV P' y, ∃ b ∈ nhList7 htV P' y, a ≠ b ∧ ¬ adjH7 P' a b := by
          apply Classical.byContradiction
          intro hnoex
          apply hcl
          intro a ha b hb hab
          apply Classical.byContradiction
          intro hnot
          exact hnoex ⟨a, ha, b, hb, hab, hnot⟩
        have hbp := hc12.2.2 hex
        have hwbp := hwb.2.1 ⟨h2, hex⟩
        rcases hwbp.2 with hw0 | ⟨b, hb, hb_max, a_bad, hab_bad⟩
        · omega
        · have := hbp.2 b hb hb_max ⟨a_bad, hab_bad⟩
          have := hwbp.1 (fun b' hb' hb'_max => by
            --Wait: `b` might differ from `b'`? No, `argmax` is unique by strict rank!
            have hrb_eq : P'.rank y b' = P'.rank y b :=
              Nat.le_antisymm (hb_max b' hb') (hb'_max b hb)
            have hbeq : b' = b := P'.valid.2.2 y b' b hrb_eq
            subst hbeq; exact ⟨a_bad, hab_bad⟩)
          omega
    · by_cases h1 : (nhNonM1List7 htV P' y).length = 1
      · have hc3 := htight.2.1 h1
        have := hwb.2.2.1 h1
        simp only [dinC, h1, ↓reduceIte]
        have hg_eq : g y = mate7 htV P' y := rfl
        rw [hg_eq]
        omega
      · have h0 : (nhNonM1List7 htV P' y).length = 0 := by omega
        have hc45 := htight.2.2 h0
        have h0_ne1 : ¬ ((0 : Nat) = 1) := by decide
        simp only [dinC, h0, h0_ne1, ↓reduceIte]
        by_cases huy0 : (uyList7 (t := t) P' y).length = 0
        · have := hc45.1 huy0
          have := hwb.2.2.2.1 h0 huy0
          dsimp only [s] at *
          omega
        · have := (hc45.2 huy0).2
          have := hwb.2.2.2.2 h0 huy0
          dsimp only [s] at *
          omega
  have hsum_pt := sum_le_of_pointwise V1 _ _ hpt
  have hsum_din := sum_le_of_pointwise V1 (fun y => (dinV1NonH7 htV P' y).length)
    (fun y => dinC y + intra y) hdin_split
  have hdin_dout := sum_din_eq_sum_dout7 htV P'
  have hV1_len : V1.length = 2 * t := by simp [V1, v1List5]
  have hsum_const : ∀ c : Nat, (V1.map (fun _ => c)).sum = c * (2 * t) := by
    intro c
    have hgen : ∀ l : List (Fin (2 * m)), (l.map (fun _ => c)).sum = c * l.length := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ih => simp [ih, Nat.mul_succ]; omega
    rw [hgen, hV1_len]
  have hS_len_eq : S.length = (V1.map (fun y => if (nhNonM1List7 htV P' y).length = 1 then 1 else 0)).sum := by
    change (V1.filter (fun y => decide ((nhNonM1List7 htV P' y).length = 1))).length = _
    clear hpt hsum_pt hsum_din
    induction V1 with
    | nil => simp
    | cons a as ih =>
      by_cases h : (nhNonM1List7 htV P' a).length = 1 <;>
        simp [h, ih] <;> omega
  simp only [sum_add_map] at hsum_pt hsum_din
  have hmul2 : (V1.map (fun y => 2 * dinC y)).sum = 2 * (V1.map dinC).sum := by
    clear hpt hsum_pt; induction V1 with | nil => simp | cons _ _ ih => simp [ih]; omega
  have hmul2d : (V1.map (fun y => 2 * (doutV1NonH7 htV P' y).length)).sum =
      2 * (V1.map (fun y => (doutV1NonH7 htV P' y).length)).sum := by
    clear hpt hsum_pt; induction V1 with | nil => simp | cons _ _ ih => simp [ih]; omega
  rw [hmul2, hmul2d, hsum_const (2 * s), hsum_const 6, ← hS_len_eq] at hsum_pt
  dsimp only [V1] at *
  rw [sum_add_map, hsum_const (2 * s)]
  dsimp only [s] at *
  omega

/-- **Breakthrough 7A-3 (`even_ultra_ib_all_s_ge_5`)**:
    In Ultra-Rigid Case Ib, for **every `4 ≤ m`** and **every `t ≤ m - 3`** (`s = 2m - 2t - 1 ≥ 5`),
    `P'` unconditionally admits an `(m - 1)`-stable matching (`admitsKStable P' (m - 1)`). -/
theorem even_ultra_ib_all_s_ge_5 {m t : Nat} (hm : 4 ≤ m) (ht : t ≤ m - 3)
    (P' : PrefProfile (2 * m))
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
  have hm3 : 3 ≤ m := by omega
  have ht2 : t ≤ m - 2 := by omega
  have hdc := even_ultra_ib_double_counting hm3 ht2 P' hno hM1 hUH hpiv hCaseIb
  have h2t_pos : 1 ≤ 2 * t := by omega
  have hs_ge5 : 5 ≤ 2 * m - 2 * t - 1 := by omega
  have hineq := sum_v1_doubled_ineq7 hm3 ht2 P' hno hM1 hUH hpiv hCaseIb (fun _ => 0)
    (fun y _ => ⟨fun _ => Nat.zero_le 2, fun _ => ⟨fun _ => Nat.zero_le 2, Or.inl rfl⟩,
      fun _ => Nat.zero_le 1, fun _ _ => Nat.zero_le 4, fun _ _ => rfl⟩)
  have hsum_zero : ((v1List5 t (by omega : 2 * t ≤ 2 * m)).map
      (fun _ => 2 * (2 * m - 2 * t - 1) + 0)).sum =
      2 * (2 * m - 2 * t - 1) * (2 * t) := by
    have hlen : (v1List5 t (by omega : 2 * t ≤ 2 * m)).length = 2 * t := by simp [v1List5]
    have hgen : ∀ l : List (Fin (2 * m)), ∀ c : Nat, (l.map (fun _ => c)).sum = c * l.length := by
      intro l c; induction l with | nil => simp | cons _ _ ih => simp [ih, Nat.mul_succ]; omega
    simp only [Nat.add_zero]
    rw [hgen, hlen]
  dsimp only at hineq
  rw [hsum_zero] at hineq
  have h10 : 10 * (2 * t) ≤ 2 * (2 * m - 2 * t - 1) * (2 * t) := Nat.mul_le_mul_right (2 * t) (by omega)
  omega

/-- **7B Forced Structure at `t = m - 2, s = 3` (`even_t_m_sub_2_rigidity`)**:
    In any Ultra-Rigid Case Ib counterexample at `t = m - 2` with `7 ≤ m`:
    1. Every vertex `x ∈ V₁` lies either in `A` (`h(x) = 0, |U_x| = 1`) OR in a Case-1
       bipartite `K_{q_j, q_j}` (`q_j ≥ 3`) component (zero `K_{2q}`, zero `K_{2,2}`,
       zero Case-2 `K_{q,q}`, zero `n_{0,0}`).
    2. There exists a bipartite `K_{q_i, q_i}` (`3 ≤ q_i ≤ m - 3`) component `C_i = L ⊔ R`
       with `y ∈ L`, `a, b ∈ R` (`a ≠ b`, `P'.rank y a = q_i - 1 < P'.rank y b`),
       and cross-exception `w_y ∈ V₁ \ C_i` satisfying:
       `P'.rank w_y y ≤ m - 1`, `m ≤ P'.rank y w_y < P'.rank y a + (m - 1) ≤ 2 * m - 6`,
       `P'.rank (m1Partner w_y) b ≤ m - 1`, `P'.rank b (m1Partner w_y) = m`,
       and `P'.rank b ⟨2 * m - 1, _⟩ = 2 * m - 1`. -/
theorem even_t_m_sub_2_rigidity {m t : Nat} (hm : 7 ≤ m) (ht_eq : t = m - 2)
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
    (∀ x : Fin (2 * m), x.val < 2 * t →
      ((nhNonM1List7 htV P' x).length = 0 ∧ (uyList7 (t := t) P' x).length = 1) ∨
      (2 ≤ (nhNonM1List7 htV P' x).length ∧ (uyList7 (t := t) P' x).length = 0 ∧
        ∃ a b : Fin (2 * m), a ∈ nhList7 htV P' x ∧ b ∈ nhList7 htV P' x ∧ a ≠ b ∧ ¬ adjH7 P' a b)) ∧
    (∃ (L R : List (Fin (2 * m))) (y a b w_y : Fin (2 * m)),
      L.Nodup ∧ R.Nodup ∧ L.length = R.length ∧ 3 ≤ R.length ∧ R.length ≤ m - 3 ∧
      y ∈ L ∧ a ∈ R ∧ b ∈ R ∧ a ≠ b ∧
      (∀ v ∈ L, v.val < 2 * t) ∧ (∀ v ∈ R, v.val < 2 * t) ∧ (∀ v ∈ L, v ∉ R) ∧
      (∀ v ∈ L, m1Partner v ∈ R) ∧ (∀ v ∈ R, m1Partner v ∈ L) ∧
      (∀ u ∈ L, ∀ v ∈ R, adjH7 P' u v) ∧
      (∀ u ∈ L, ∀ v ∈ L, u ≠ v → ¬ adjH7 P' u v) ∧
      (∀ u ∈ R, ∀ v ∈ R, u ≠ v → ¬ adjH7 P' u v) ∧
      (∀ z : Fin (2 * m), z ∈ reachList7 htV P' y ↔ z ∈ L ∨ z ∈ R) ∧
      P'.rank y a = R.length - 1 ∧ P'.rank y a < P'.rank y b ∧
      (∀ v ∈ R, P'.rank y v ≤ P'.rank y b) ∧
      (∀ a' ∈ R, a' ≠ b → P'.rank b a' ≠ m) ∧
      w_y.val < 2 * t ∧ w_y ∉ L ∧ w_y ∉ R ∧
      P'.rank w_y y ≤ m - 1 ∧ m ≤ P'.rank y w_y ∧
      P'.rank y w_y < P'.rank y a + (m - 1) ∧ P'.rank y w_y ≤ 2 * m - 6 ∧
      P'.rank (m1Partner w_y) b ≤ m - 1 ∧ P'.rank b (m1Partner w_y) = m ∧
      P'.rank b ⟨2 * m - 1, by omega⟩ = 2 * m - 1) := by
  intro htV
  have hm3 : 3 ≤ m := by omega
  have ht2 : t ≤ m - 2 := by omega
  have hs3 : 2 * m - 2 * t - 1 = 3 := by omega
  let V1 := v1List5 t htV
  have hw_ex : ∃ w_bad : Fin (2 * m) → Nat, ∀ y : Fin (2 * m),
      (w_bad y = 0 ↔
        ((nhNonM1List7 htV P' y).length = 0 ∧ (uyList7 (t := t) P' y).length ≠ 0) ∨
        (2 ≤ (nhNonM1List7 htV P' y).length ∧
         ¬ (∀ a ∈ nhList7 htV P' y, ∀ b ∈ nhList7 htV P' y, a ≠ b → adjH7 P' a b) ∧
         ¬ (∀ b ∈ nhList7 htV P' y, (∀ v ∈ nhList7 htV P' y, P'.rank y v ≤ P'.rank y b) →
           ∃ a_bad ∈ nhList7 htV P' y, a_bad ≠ b ∧ P'.rank b a_bad = m))) ∧
      w_bad y ≤ 1 := by
    classical
    refine ⟨fun y =>
      if ((nhNonM1List7 htV P' y).length = 0 ∧ (uyList7 (t := t) P' y).length ≠ 0) ∨
         (2 ≤ (nhNonM1List7 htV P' y).length ∧
          ¬ (∀ a ∈ nhList7 htV P' y, ∀ b ∈ nhList7 htV P' y, a ≠ b → adjH7 P' a b) ∧
          ¬ (∀ b ∈ nhList7 htV P' y, (∀ v ∈ nhList7 htV P' y, P'.rank y v ≤ P'.rank y b) →
            ∃ a_bad ∈ nhList7 htV P' y, a_bad ≠ b ∧ P'.rank b a_bad = m))
      then 0 else 1, fun y => ?_⟩
    dsimp only
    split
    · rename_i hc
      exact ⟨⟨fun _ => hc, fun _ => rfl⟩, Nat.zero_le 1⟩
    · rename_i hc
      exact ⟨⟨fun h => False.elim (by omega), fun h => absurd h hc⟩, Nat.le_refl 1⟩
  obtain ⟨w_bad, hw_bad⟩ := hw_ex
  have hineq := sum_v1_doubled_ineq7 hm3 ht2 P' hno hM1 hUH hpiv hCaseIb w_bad (by
    intro y hy_lt
    have hle1 := (hw_bad y).2
    have hiff0 := (hw_bad y).1
    refine ⟨fun _ => by omega, fun ⟨h1, h2⟩ => ⟨fun _ => by omega, ?_⟩, fun _ => by omega, fun _ _ => by omega, fun h0 hu => ?_⟩
    · by_cases hc2 : ∀ b ∈ nhList7 htV P' y, (∀ v ∈ nhList7 htV P' y, P'.rank y v ≤ P'.rank y b) →
          ∃ a_bad ∈ nhList7 htV P' y, a_bad ≠ b ∧ P'.rank b a_bad = m
      · right
        have hnh_nd : (nhList7 htV P' y).Nodup := (nodup_v1List7 htV).filter _
        have hnh_len := nhList7_length_eq htV P' hM1 hy_lt
        have hnh_ne : nhList7 htV P' y ≠ [] := List.length_pos_iff.mp (by omega)
        obtain ⟨b, hb_mem, _, _, hb_max⟩ := argmax_rank_ge7 P' y (nhList7 htV P' y) hnh_nd hnh_ne
          (fun v hv => by
            simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hv
            dsimp only [adjH7] at hv
            exact ⟨hv.2.1.symm, hv.2.2.1⟩)
        obtain ⟨a_bad, hab_mem, hab_ne, hr_bad⟩ := hc2 b hb_mem hb_max
        exact ⟨b, hb_mem, hb_max, a_bad, hab_mem, hab_ne, hr_bad⟩
      · left
        exact hiff0.mpr (Or.inr ⟨h1, fun hcl => by obtain ⟨a, ha, b, hb, hab, hn⟩ := h2; exact hn (hcl a ha b hb hab), hc2⟩)
    · exact hiff0.mpr (Or.inl ⟨h0, hu⟩))
  have hsum_split : (V1.map (fun y => 2 * (2 * m - 2 * t - 1) + w_bad y)).sum =
      6 * (2 * t) + (V1.map w_bad).sum := by
    rw [sum_add_map]
    have hV1_len : V1.length = 2 * t := by simp [V1, v1List5]
    have hgen : ∀ l : List (Fin (2 * m)), ∀ c : Nat, (l.map (fun _ => c)).sum = c * l.length := by
      intro l c; induction l with | nil => simp | cons _ _ ih => simp [ih, Nat.mul_succ]; omega
    rw [hgen, hV1_len, hs3]
  change (V1.map (fun y => 2 * (2 * m - 2 * t - 1) + w_bad y)).sum ≤ 6 * (2 * t) at hineq
  rw [hsum_split] at hineq
  have hw_zero : ∀ x : Fin (2 * m), x.val < 2 * t → w_bad x = 0 := by
    intro x hx
    have hx_mem : x ∈ V1 := (mem_v1List7 htV x).mpr hx
    have hle0 : (V1.map w_bad).sum = 0 := by omega
    have hpos : ∀ y ∈ V1, w_bad y = 0 := by
      intro y hy
      have h0s : ∀ l : List (Fin (2 * m)), (l.map (fun _ => (0 : Nat))).sum = 0 := fun l => by
        induction l with | nil => simp | cons _ _ ih => simp [ih]
      exact (eq_of_le_of_sum_eq V1 (fun _ => 0) w_bad (fun _ _ => Nat.zero_le _)
        ((h0s V1).trans hle0.symm) y hy).symm
    exact hpos x hx_mem
  have hglobal : ∀ x : Fin (2 * m), x.val < 2 * t →
      ((nhNonM1List7 htV P' x).length = 0 ∧ (uyList7 (t := t) P' x).length = 1) ∨
      (2 ≤ (nhNonM1List7 htV P' x).length ∧ (uyList7 (t := t) P' x).length = 0 ∧
        ∃ a b : Fin (2 * m), a ∈ nhList7 htV P' x ∧ b ∈ nhList7 htV P' x ∧ a ≠ b ∧ ¬ adjH7 P' a b) := by
    intro x hx
    have hspec := (hw_bad x).1.mp (hw_zero x hx)
    have htight := even_nonH_din_tight hm3 ht2 P' hno hM1 hUH hpiv hCaseIb hx
    dsimp only at htight
    rcases hspec with ⟨h0, huy_ne⟩ | ⟨h2, hnot_cl, _⟩
    · left; exact ⟨h0, ((htight.2.2 h0).2 huy_ne).1⟩
    · right
      have hex : ∃ a b : Fin (2 * m), a ∈ nhList7 htV P' x ∧ b ∈ nhList7 htV P' x ∧ a ≠ b ∧ ¬ adjH7 P' a b := by
        apply Classical.byContradiction
        intro hnoex; apply hnot_cl; intro a ha b hb hab
        apply Classical.byContradiction; intro hnot; exact hnoex ⟨a, b, ha, hb, hab, hnot⟩
      exact ⟨h2, (htight.1 h2).1, hex⟩
  refine ⟨hglobal, ?_⟩
  have heH_lin := even_t_m_sub_2_eH_linear_13 hm3 ht_eq P' hno hM1 hUH hpiv hCaseIb
  dsimp only at heH_lin
  have heH_pos : 1 ≤ ((V1.map (fun a => (V1.filter (fun b =>
      decide (a.val < b.val) &&
      decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length))).sum := by
    have he2 := heH_lin.2
    dsimp only [V1] at he2 ⊢
    omega
  have hex_y : ∃ y ∈ V1, 1 ≤ (nhNonM1List7 htV P' y).length := by
    apply Classical.byContradiction
    intro hnoex
    have hall0 : ∀ a ∈ V1, (V1.filter (fun b => decide (a.val < b.val) &&
        decide (b ≠ a ∧ b ≠ m1Partner a ∧ P'.rank a b ≤ m - 1 ∧ P'.rank b a ≤ m - 1))).length = 0 := by
      intro a ha
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨_, hba, hbm, h1, h2⟩
      apply hnoex
      refine ⟨a, ha, ?_⟩
      have hpos : nhNonM1List7 htV P' a ≠ [] := by
        intro hnil
        have hfalse := List.filter_eq_nil_iff.mp hnil b hb
        simp only [decide_eq_true_eq] at hfalse
        exact hfalse ⟨hbm, hba.symm, h1, h2⟩
      exact List.length_pos_iff.mpr hpos
    have hzero_gen : ∀ (l : List (Fin (2 * m))) (g : Fin (2 * m) → Nat),
        (∀ z ∈ l, g z = 0) → (l.map g).sum = 0 := by
      intro l g hg
      induction l with
      | nil => simp
      | cons z zs ih =>
        simp [hg z List.mem_cons_self, ih (fun u hu => hg u (List.mem_cons_of_mem _ hu))]
    have hsum0 := hzero_gen V1 _ hall0
    omega
  obtain ⟨y, hy_mem, hy_deg1⟩ := hex_y
  have hy_lt := (mem_v1List7 htV y).mp hy_mem
  have hy_bip : 2 ≤ (nhNonM1List7 htV P' y).length ∧ (uyList7 (t := t) P' y).length = 0 ∧
      ∃ a b : Fin (2 * m), a ∈ nhList7 htV P' y ∧ b ∈ nhList7 htV P' y ∧ a ≠ b ∧ ¬ adjH7 P' a b := by
    rcases hglobal y hy_lt with hA | hB
    · omega
    · exact hB
  obtain ⟨hy_h2, hy_uy0, a0, b0, ha0, hb0, hab0, hnot_adj0⟩ := hy_bip
  rcases dich_of_nh hm3 ht2 P' hno hM1 hUH hpiv hCaseIb hy_lt with
    hcl | ⟨L, R, hL_nd, hR_nd, hlen, hyL, hL_lt, hR_lt, hdisj, hL_m1, hR_m1, hLR, hLL, hRR, hnhR, hCR⟩
  · exact absurd (hcl a0 ha0 b0 hb0 hab0) hnot_adj0
  have hnh_nd : (nhList7 htV P' y).Nodup := (nodup_v1List7 htV).filter _
  have hnh_len := nhList7_length_eq htV P' hM1 hy_lt
  have hR_len_eq : (nhList7 htV P' y).length = R.length :=
    nodup_length_eq_of_mem_iff7 hnh_nd hR_nd hnhR
  have hR_len : 3 ≤ R.length := by omega
  have hnh_ne : nhList7 htV P' y ≠ [] := List.length_pos_iff.mp (by omega)
  have hnh_spec : ∀ v ∈ nhList7 htV P' y, v ≠ y ∧ P'.rank y v ≤ m - 1 := fun v hv => by
    simp only [nhList7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hv
    dsimp only [adjH7] at hv
    exact ⟨hv.2.1.symm, hv.2.2.1⟩
  obtain ⟨b, hb_mem, _, _, hb_max⟩ := argmax_rank_ge7 P' y (nhList7 htV P' y) hnh_nd hnh_ne hnh_spec
  have hno_case2 : ∀ a' ∈ R, a' ≠ b → P'.rank b a' ≠ m := by
    intro a' ha'R ha'b heq
    rcases (hw_bad y).1.mp (hw_zero y hy_lt) with ⟨h0, _⟩ | ⟨_, _, hnot_c2⟩
    · omega
    · apply hnot_c2
      intro b' hb' hb'_max
      have hrb_eq : P'.rank y b' = P'.rank y b :=
        Nat.le_antisymm (hb_max b' hb') (hb'_max b hb_mem)
      have hbeq : b' = b := P'.valid.2.2 y b' b hrb_eq
      subst hbeq
      exact ⟨a', (hnhR a').mpr ha'R, ha'b, heq⟩
  have hR'_nd : ((nhList7 htV P' y).filter (fun v => decide (v ≠ b))).Nodup := hnh_nd.filter _
  have hR'_len : ((nhList7 htV P' y).filter (fun v => decide (v ≠ b))).length = R.length - 1 := by
    have h1 := list_filter_single_len (nhList7 htV P' y) hnh_nd b hb_mem
    have hpart := list_filter_partition_len (nhList7 htV P' y) (fun v => decide (v ≠ b))
    have heq_f : ((nhList7 htV P' y).filter (fun v => !decide (v ≠ b))).length =
        ((nhList7 htV P' y).filter (fun v => decide (v = b))).length := by
      apply list_filter_len_eq_of_iff; intro v _; by_cases h : v = b <;> simp [h]
    omega
  have hR'_ne : (nhList7 htV P' y).filter (fun v => decide (v ≠ b)) ≠ [] :=
    List.length_pos_iff.mp (by omega)
  obtain ⟨a, ha_mem', hra_ge, _, _⟩ := argmax_rank_ge7 P' y
    ((nhList7 htV P' y).filter (fun v => decide (v ≠ b))) hR'_nd hR'_ne
    (fun v hv => hnh_spec v (List.mem_filter.mp hv).1)
  have ha_mem : a ∈ nhList7 htV P' y := (List.mem_filter.mp ha_mem').1
  have hab_ne : a ≠ b := decide_eq_true_eq.mp (List.mem_filter.mp ha_mem').2
  have hra_lt_rb : P'.rank y a < P'.rank y b := by
    have h1 := hb_max a ha_mem
    have h2 : P'.rank y a ≠ P'.rank y b := fun h => hab_ne (P'.valid.2.2 y a b h)
    omega
  -- Exact equality `din(y) = dout(y)` via `sum_din_eq_sum_dout7`:
  have hdin_le_dout : ∀ x ∈ V1, (dinV1NonH7 htV P' x).length ≤ (doutV1NonH7 htV P' x).length := by
    intro x hx
    have hx_lt := (mem_v1List7 htV x).mp hx
    have htight := even_nonH_din_tight hm3 ht2 P' hno hM1 hUH hpiv hCaseIb hx_lt
    dsimp only at htight
    rcases hglobal x hx_lt with ⟨h0, huy1⟩ | ⟨hx_h2, _, ax, bx, hax, hbx, habx, hnotx⟩
    · have := ((htight.2.2 h0).2 (by omega)).2; omega
    · have := (htight.1 hx_h2).2.2 ⟨ax, hax, bx, hbx, habx, hnotx⟩ |>.1; omega
  have hdin_eq_dout : (dinV1NonH7 htV P' y).length = (doutV1NonH7 htV P' y).length :=
    eq_of_le_of_sum_eq V1 _ _ hdin_le_dout (sum_din_eq_sum_dout7 htV P') y hy_mem
  have hdout_val : (doutV1NonH7 htV P' y).length = m - R.length - 1 := by
    have hdeg := doutV1NonH7_add_deg hm3 ht2 P' hno hM1 hUH hpiv hCaseIb hy_lt
    change (nhNonM1List7 htV P' y).length + 1 + (uyList7 (t := t) P' y).length +
      (doutV1NonH7 htV P' y).length = m - 1 at hdeg
    rw [hy_uy0] at hdeg
    omega
  let T := P'.rank y a + (m - 1)
  have hT_lt : T < P'.rank y b + (m - 1) := by omega
  have htail := tail_slot_bound7 hm3 ht2 P' hno hM1 hUH hpiv hCaseIb hy_lt hb_mem hy_deg1 (Nat.le_of_lt hT_lt)
  have hcross := cross_exception_le_one7 hm3 ht2 P' hno hM1 hUH hpiv hCaseIb hy_lt hb_mem hy_deg1
  have hpart := list_filter_partition_len (dinV1NonH7 htV P' y) (fun w => decide (T ≤ P'.rank y w))
  have hsub_cross : ((dinV1NonH7 htV P' y).filter (fun w => !decide (T ≤ P'.rank y w))).length ≤
      ((dinV1NonH7 htV P' y).filter (fun w => decide (w ∉ reachList7 htV P' y ∧ P'.rank y w < P'.rank y b + (m - 1)))).length := by
    apply list_filter_sub_len
    intro w hw hpred
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hpred ⊢
    refine ⟨fun hwC => ?_, by omega⟩
    simp only [dinV1NonH7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hw
    rcases (hCR w).mp hwC with hwL | hwR
    · apply bipartite_intra_kill7 hm3 ht2 P' hno hM1 hUH hpiv hCaseIb
        L R hL_lt hR_lt hdisj hL_m1 hR_m1 hLR hLL hyL hwL ((hnhR b).mp hb_mem) ((hnhR a).mp ha_mem)
        hw.2.1 hab_ne.symm hR_len hR_nd hw.2.2.1 (by omega) (by omega)
      intro u0 hu0_1 hu0_2 _ ⟨h1, h2⟩
      have hnotH := hRR a ((hnhR a).mp ha_mem) b ((hnhR b).mp hb_mem) hab_ne
      have hba_ge : m ≤ P'.rank b a := by
        apply Classical.byContradiction
        intro hlt; exact hnotH ⟨by omega, by omega⟩
      have hba_ne_m := hno_case2 a ((hnhR a).mp ha_mem) hab_ne
      have hbz_ne : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ b := fun h => by
        have := congrArg Fin.val h; simp at this; have := hR_lt b ((hnhR b).mp hb_mem); omega
      have hbz_bd := (P'.valid.2.1 b ⟨2 * m - 1, by omega⟩ hbz_ne).2
      omega
    · have hwb := hLR y hyL w hwR
      omega
  have hra_eq : P'.rank y a = R.length - 1 := by omega
  have hE_len1 : ((dinV1NonH7 htV P' y).filter
      (fun w => decide (w ∉ reachList7 htV P' y ∧ P'.rank y w < P'.rank y b + (m - 1)))).length = 1 := by
    omega
  have hlt_len1 : ((dinV1NonH7 htV P' y).filter (fun w => !decide (T ≤ P'.rank y w))).length = 1 := by
    omega
  have hlt_ne : (dinV1NonH7 htV P' y).filter (fun w => !decide (T ≤ P'.rank y w)) ≠ [] :=
    List.length_pos_iff.mp (by omega)
  obtain ⟨w_y, hw_y_mem⟩ := List.exists_mem_of_ne_nil _ hlt_ne
  have hw_y_ltT : P'.rank y w_y < T := by
    have := (List.mem_filter.mp hw_y_mem).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    omega
  have hw_y_din := (List.mem_filter.mp hw_y_mem).1
  have hw_y_spec := hw_y_din
  simp only [dinV1NonH7, List.mem_filter, mem_v1List7 htV, decide_eq_true_eq] at hw_y_spec
  have hw_y_notC : w_y ∉ reachList7 htV P' y := by
    intro hwC
    rcases (hCR w_y).mp hwC with hwL | hwR
    · apply bipartite_intra_kill7 hm3 ht2 P' hno hM1 hUH hpiv hCaseIb
        L R hL_lt hR_lt hdisj hL_m1 hR_m1 hLR hLL hyL hwL ((hnhR b).mp hb_mem) ((hnhR a).mp ha_mem)
        hw_y_spec.2.1 hab_ne.symm hR_len hR_nd hw_y_spec.2.2.1 (by omega) (by omega)
      intro u0 hu0_1 hu0_2 _ ⟨h1, h2⟩
      have hnotH := hRR a ((hnhR a).mp ha_mem) b ((hnhR b).mp hb_mem) hab_ne
      have hba_ge : m ≤ P'.rank b a := by
        apply Classical.byContradiction
        intro hlt; exact hnotH ⟨by omega, by omega⟩
      have hba_ne_m := hno_case2 a ((hnhR a).mp ha_mem) hab_ne
      have hbz_ne : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ b := fun h => by
        have := congrArg Fin.val h; simp at this; have := hR_lt b ((hnhR b).mp hb_mem); omega
      have hbz_bd := (P'.valid.2.1 b ⟨2 * m - 1, by omega⟩ hbz_ne).2
      omega
    · have hwb := hLR y hyL w_y hwR
      omega
  have hw_y_nL : w_y ∉ L := fun h => hw_y_notC ((hCR w_y).mpr (Or.inl h))
  have hw_y_nR : w_y ∉ R := fun h => hw_y_notC ((hCR w_y).mpr (Or.inr h))
  have hmw_y_nL : m1Partner w_y ∉ L := fun h => hw_y_nR (by simpa [m1Partner_involution] using hL_m1 _ h)
  have hmw_y_nR : m1Partner w_y ∉ R := fun h => hw_y_nL (by simpa [m1Partner_involution] using hR_m1 _ h)
  have hR_le : R.length ≤ m - 3 := by
    have hsub_nd : (w_y :: m1Partner w_y :: (L ++ R)).Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, List.nodup_append.mpr ⟨hL_nd, hR_nd, fun u hu v hv heq => hdisj u hu (heq ▸ hv)⟩⟩
      · simp only [List.mem_cons, List.mem_append, not_or]
        exact ⟨(m1Partner_ne_self7 w_y).symm, hw_y_nL, hw_y_nR⟩
      · simp only [List.mem_append, not_or]
        exact ⟨hmw_y_nL, hmw_y_nR⟩
    have hsub_mem : ∀ z ∈ w_y :: m1Partner w_y :: (L ++ R), z ∈ V1 := by
      intro z hz
      apply (mem_v1List7 htV z).mpr
      rcases List.mem_cons.mp hz with rfl | hz1
      · exact hw_y_spec.1
      · rcases List.mem_cons.mp hz1 with rfl | hz2
        · exact m1Partner_lt hw_y_spec.1
        · rcases List.mem_append.mp hz2 with hL' | hR'
          · exact hL_lt z hL'
          · exact hR_lt z hR'
    have hlen_le := list_nodup_length_le hsub_nd hsub_mem
    have hV1_len : V1.length = 2 * t := by simp [V1, v1List5]
    simp only [List.length_cons, List.length_append] at hlen_le
    omega
  have hce := hcross.2 w_y (by
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨hw_y_din, hw_y_notC, by omega⟩)
  refine ⟨L, R, y, a, b, w_y, hL_nd, hR_nd, hlen, hR_len, hR_le, hyL,
    (hnhR a).mp ha_mem, (hnhR b).mp hb_mem, hab_ne,
    hL_lt, hR_lt, hdisj, hL_m1, hR_m1,
    fun u hu v hv => ⟨(hLR u hu v hv).1, (hLR u hu v hv).2.1, (hLR u hu v hv).2.2⟩,
    fun u hu v hv huv h => hLL u hu v hv huv ⟨h.2.1, h.2.2⟩,
    fun u hu v hv huv h => hRR u hu v hv huv ⟨h.2.1, h.2.2⟩,
    hCR, hra_eq, hra_lt_rb, fun v hv => hb_max v ((hnhR v).mpr hv), hno_case2,
    hw_y_spec.1, hw_y_nL, hw_y_nR, hw_y_spec.2.2.1, hw_y_spec.2.2.2, by omega, by omega,
    hce.1, hce.2.1, hce.2.2⟩

end StableRoommates





