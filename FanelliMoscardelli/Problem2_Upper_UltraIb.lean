module

public import FanelliMoscardelli.Problem2_Defs
public import FanelliMoscardelli.Problem2_Bounds
public import FanelliMoscardelli.Problem2_Upper_Tutte
public import FanelliMoscardelli.Problem2_Upper
public import FanelliMoscardelli.Problem2_Upper_CaseIb

/-!
# Problem 2 Ultra-Rigid Case Ib: Full Theorem 3 Bijection, Sharp Double-Counting, and Theorem 5

Formalizes in Lean 4 core (`Init` only, zero `sorry`, zero `native_decide`) the remaining
analytical components from `@tan-kernel` (`round2_attack/tan_kernel/PROOF_EVEN_N.md`):
1. **`even_caseIb_bijection` (Theorem 3 complete):** In Case Ib normal form (`3 ≤ m`,
   `¬ admitsKStable P' (m - 1)`), the rank-`m` map `f : U₀ → U₀` (`U₀ = {2t, ..., 2m - 2}`)
   is a **derangement bijection without 2-cycles**, and satisfies `Top_{m-1}(f u) ∩ U₀ = {u}`.
2. **`even_ultra_ib_double_counting` (Sharp Double-Counting Bound):** Under `even_ultra_ib_normal_form`,
   `(2 * m - 2 * t - 1) * (m - 2) ≤ 2 * t * m`, unconditionally forcing **`m - 1 ≤ 2 * t`**
   for odd `m ≥ 3` and **`m ≤ 2 * t`** for even `m ≥ 4` (tighter than `m - 2 ≤ 2 * t`).
3. **`even_rank1_forcing` & `even_rank1_inertness` (Theorem 5 Parts 1 & 2):**
   - Part 1: Any `u₁ = f(u₀)` with `r_{u₁}(u₀) ≥ 2` and a compatible pairing of `U₀ \ {u₀}`
     yields an `(m - 1)`-stable matching.
   - Part 2: When `r_v(f⁻¹ v) = 1` for all `v ∈ U₀`, vertices in `U₀ \ {u₀}` are inert against
     every `(m - 1)`-blocking pair whenever `M` satisfies the `f`-pairing invariant and
     `r_{u₀}(M(u₀)) ≤ 2 * m - 2`.
4. **`even_ultra_ib_cycle_normal_form` (1-to-1 SAT Normal Form for `|U₀| ∈ {3, 5}`):**
   Whenever `|U₀| = 2 * m - 2 * t - 1` is `3` or `5` (e.g., `N = 14, k = 6, t ∈ {4, 5}`),
   `f` is a single cycle `(2t → 2t+1 → ... → 2m-2 → 2t)` after `U₀`-relabeling, matching
   the exact static clauses of `solve_14_6_ultra_ib.py` 1-to-1 inside Lean 4.
-/

@[expose] public section

namespace StableRoommates

private def findPosU {α : Type} [DecidableEq α] : (l : List α) → (x : α) → x ∈ l → Nat
  | [], _, h => absurd h (by simp)
  | y :: ys, x, h =>
    if hxy : x = y then 0
    else findPosU ys x ((List.mem_cons.mp h).resolve_left hxy) + 1

private theorem findPosU_lt {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α) (hx : x ∈ l), findPosU l x hx < l.length
  | [], _, h => absurd h (by simp)
  | y :: ys, x, h => by
    dsimp only [findPosU]
    split
    · simp
    · next hxy =>
      simp only [List.length_cons]
      have hys := findPosU_lt ys x ((List.mem_cons.mp h).resolve_left hxy)
      omega

private theorem getElem_findPosU {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α) (hx : x ∈ l), l[findPosU l x hx]'(findPosU_lt l x hx) = x
  | [], _, h => absurd h (by simp)
  | y :: ys, x, h => by
    dsimp only [findPosU]
    split
    · next hxy => subst hxy; simp
    · next hxy =>
      exact getElem_findPosU ys x ((List.mem_cons.mp h).resolve_left hxy)

private theorem findPosU_getElem {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (i : Nat) (hi : i < l.length) (hm : l[i] ∈ l),
      findPosU l l[i] hm = i
  | [], _, i, hi, _ => by simp at hi
  | y :: ys, hnd, i, hi, hm => by
    have hnd' := List.nodup_cons.mp hnd
    cases i with
    | zero => simp [findPosU]
    | succ i' =>
      have hi' : i' < ys.length := by simp at hi; omega
      have hne : ys[i'] ≠ y := fun h => hnd'.1 (h ▸ List.getElem_mem hi')
      simp only [List.getElem_cons_succ, findPosU]
      split
      · next heq => exact absurd heq hne
      · have := findPosU_getElem ys hnd'.2 i' hi' (List.getElem_mem hi')
        omega

private noncomputable def finEquivOfList {N : Nat} (order : List (Fin N))
    (hnd : order.Nodup) (hlen : order.length = N) : FinEquiv N :=
  have hcov : ∀ x : Fin N, x ∈ order := fun x => by
    apply Classical.byContradiction
    intro hnx
    have hsub : ∀ y ∈ order, y ∈ (List.finRange N).erase x := fun y hy =>
      (List.Nodup.mem_erase_iff (List.nodup_finRange N)).mpr ⟨fun heq => hnx (heq ▸ hy), List.mem_finRange y⟩
    have hle := list_nodup_length_le hnd hsub
    rw [hlen, List.length_erase_of_mem (List.mem_finRange x), List.length_finRange] at hle
    have := x.isLt
    omega
  { toFun := fun i => order[i.val]'(by omega)
    invFun := fun x => ⟨findPosU order x (hcov x), by have := findPosU_lt order x (hcov x); omega⟩
    left_inv := fun i => Fin.ext (by simp only; exact findPosU_getElem order hnd i.val (by omega) _)
    right_inv := fun x => by simp only; exact getElem_findPosU order x (hcov x) }

/-- **Theorem 3 Complete (`even_caseIb_bijection`)**:
    In Case Ib normal form (`3 ≤ m`, `t ≤ m - 2`, `¬ admitsKStable P' (m - 1)`),
    there is a bijection `f : U₀ → U₀` (`U₀ = {u | 2 * t ≤ u.val ∧ u.val < 2 * m - 1}`)
    which is a **derangement with no 2-cycles**, satisfying `P'.rank u (f u) = m`,
    `P'.rank (f u) u ≤ m - 1`, and `∀ w ∈ U₀, w ≠ u → w ≠ f u → m ≤ P'.rank (f u) w`. -/
theorem even_caseIb_bijection {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m)) (hno : ¬ admitsKStable P' (m - 1))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1) :
    ∃ f : Fin (2 * m) → Fin (2 * m),
      (∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
        2 * t ≤ (f u).val ∧ (f u).val < 2 * m - 1 ∧ f u ≠ u ∧ f (f u) ≠ u ∧
        P'.rank u (f u) = m ∧ P'.rank (f u) u ≤ m - 1 ∧
        ∀ w : Fin (2 * m), 2 * t ≤ w.val → w.val < 2 * m - 1 → w ≠ u → w ≠ f u →
          m ≤ P'.rank (f u) w) ∧
      (∀ u1 u2 : Fin (2 * m), 2 * t ≤ u1.val → u1.val < 2 * m - 1 →
        2 * t ≤ u2.val → u2.val < 2 * m - 1 → f u1 = f u2 → u1 = u2) ∧
      (∀ v : Fin (2 * m), 2 * t ≤ v.val → v.val < 2 * m - 1 →
        ∃ u : Fin (2 * m), 2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ f u = v) := by
  let f : Fin (2 * m) → Fin (2 * m) := fun v =>
    if hv : 2 * t ≤ v.val ∧ v.val < 2 * m - 1 then
      (caseIb_partner_of_agent hm ht P' hno hM1 hUH hCaseIb v hv.1 hv.2).choose
    else v
  have hf_core : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      2 * t ≤ (f u).val ∧ (f u).val < 2 * m - 1 ∧ f u ≠ u ∧
      P'.rank u (f u) = m ∧ P'.rank (f u) u ≤ m - 1 ∧
      ∀ w : Fin (2 * m), 2 * t ≤ w.val → w.val < 2 * m - 1 → w ≠ u → w ≠ f u →
        m ≤ P'.rank (f u) w := by
    intro u hu1 hu2
    have hch := (caseIb_partner_of_agent hm ht P' hno hM1 hUH hCaseIb u hu1 hu2).choose_spec
    have hfeq : f u = (caseIb_partner_of_agent hm ht P' hno hM1 hUH hCaseIb u hu1 hu2).choose := by
      simp only [f, hu1, hu2, and_self, dite_true]
    rw [hfeq]
    exact ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2.1, hch.2.2.2.2.2.1⟩
  have hf_no2 : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 → f (f u) ≠ u := by
    intro u hu1 hu2 heq
    have h1 := hf_core u hu1 hu2
    have h2 := hf_core (f u) h1.1 h1.2.1
    rw [heq] at h2
    have hrm := h1.2.2.2.1
    have hrle := h2.2.2.2.2.1
    omega
  have hf_inj : ∀ u1 u2 : Fin (2 * m), 2 * t ≤ u1.val → u1.val < 2 * m - 1 →
      2 * t ≤ u2.val → u2.val < 2 * m - 1 → f u1 = f u2 → u1 = u2 := by
    intro u1 u2 h1a h1b h2a h2b heq
    have hs1 := hf_core u1 h1a h1b
    have hs2 := hf_core u2 h2a h2b
    apply Classical.byContradiction
    intro hne
    have hlt := hs2.2.2.2.2.2 u1 h1a h1b hne (heq ▸ hs1.2.2.1.symm)
    have hle := hs1.2.2.2.2.1
    rw [heq] at hle
    omega
  have hf_surj : ∀ v : Fin (2 * m), 2 * t ≤ v.val → v.val < 2 * m - 1 →
      ∃ u : Fin (2 * m), 2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ f u = v := by
    intro v hv1 hv2
    let u0List := uBaseList m t (by omega)
    have hu0_nd : u0List.Nodup := nodup_uBaseList m t (by omega)
    have hv_mem : v ∈ u0List := (mem_uBaseList m t (by omega) v).mpr ⟨hv1, hv2⟩
    apply Classical.byContradiction
    intro hnone
    have hsub_er : ∀ x ∈ u0List.map f, x ∈ u0List.erase v := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      have hu' := (mem_uBaseList m t (by omega) u).mp hu
      have hne : f u ≠ v := fun heq => hnone ⟨u, hu'.1, hu'.2, heq⟩
      have hfu := hf_core u hu'.1 hu'.2
      exact (List.Nodup.mem_erase_iff hu0_nd).mpr ⟨hne, (mem_uBaseList m t (by omega) _).mpr ⟨hfu.1, hfu.2.1⟩⟩
    have hnd_map : (u0List.map f).Nodup := nodup_map_inj_on f hu0_nd (fun a ha b hb => by
      have ha' := (mem_uBaseList m t (by omega) a).mp ha
      have hb' := (mem_uBaseList m t (by omega) b).mp hb
      exact hf_inj a b ha'.1 ha'.2 hb'.1 hb'.2)
    have hle := list_nodup_length_le hnd_map hsub_er
    rw [List.length_map, List.length_erase_of_mem hv_mem] at hle
    have hpos := List.length_pos_of_mem hv_mem
    omega
  refine ⟨f, fun u hu1 hu2 => ?_, hf_inj, hf_surj⟩
  have hc := hf_core u hu1 hu2
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hf_no2 u hu1 hu2, hc.2.2.2⟩

private theorem sum_length_map_ge {α β : Type} (l : List α) (g : α → List β) (k : Nat)
    (hk : ∀ x ∈ l, k ≤ (g x).length) :
    l.length * k ≤ (l.flatMap g).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hk x List.mem_cons_self
    have hih := ih (fun y hy => hk y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem flatMap_pair_nodup {α β : Type} (g : α → List (α × β))
    (hg_nd : ∀ x, (g x).Nodup) (hg_fst : ∀ x p, p ∈ g x → p.1 = x) :
    ∀ l : List α, l.Nodup → (l.flatMap g).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hg_nd x, flatMap_pair_nodup g hg_nd hg_fst xs hnd'.2, fun p hp q hq heq => ?_⟩
    obtain ⟨y, hy, hqy⟩ := List.mem_flatMap.mp hq
    have h1 := hg_fst x p hp
    have h2 := hg_fst y q hqy
    rw [heq] at h1
    exact hnd'.1 ((h1.symm.trans h2) ▸ hy)

private theorem filter_partition_len {α : Type} (l : List α) (p : α → Bool) :
    l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a <;> simp [List.filter_cons, hpa, ih] <;> omega

private theorem filter_sub_len {α : Type} (l : List α) (p q : α → Bool) :
    ((l.filter p).filter q).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a <;> cases hqa : q a <;>
      simp only [List.filter_cons, hpa, hqa, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
    · exact ih
    · exact Nat.le_trans ih (Nat.le_succ _)
    · exact ih
    · exact Nat.succ_le_succ ih

private theorem filter_sum_partition {α β : Type} [DecidableEq β]
    (E : List (α × β)) (B : List β) (k : Nat)
    (hcover : ∀ p ∈ E, p.2 ∈ B)
    (hbound : ∀ b ∈ B, (E.filter (fun p => decide (p.2 = b))).length ≤ k) :
    E.length ≤ B.length * k := by
  induction B generalizing E with
  | nil =>
    cases E with
    | nil => simp
    | cons p _ => exact absurd (hcover p List.mem_cons_self) (by simp)
  | cons b bs ih =>
    let Eb := E.filter (fun p => decide (p.2 = b))
    let Erest := E.filter (fun p => !decide (p.2 = b))
    have hsplit : E.length = Eb.length + Erest.length :=
      filter_partition_len E (fun p => decide (p.2 = b))
    have hrest_le : Erest.length ≤ bs.length * k := by
      apply ih Erest
      · intro p hp
        have hp' := List.mem_filter.mp hp
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hp'
        rcases List.mem_cons.mp (hcover p hp'.1) with heq | hmem
        · exact absurd heq hp'.2
        · exact hmem
      · intro b' hb'
        have hle_filt := filter_sub_len E (fun p => !decide (p.2 = b)) (fun p => decide (p.2 = b'))
        exact Nat.le_trans hle_filt (hbound b' (List.mem_cons_of_mem _ hb'))
    have h1 : Eb.length ≤ k := hbound b List.mem_cons_self
    have hle_sum : E.length ≤ k + bs.length * k := by omega
    have hlen_mul : (b :: bs).length * k = k + bs.length * k := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hlen_mul]
    exact hle_sum

/-- **Sharp Double-Counting Bound (`even_ultra_ib_double_counting`)**:
    In Ultra-Rigid Case Ib (`3 ≤ m`, `t ≤ m - 2`, zero `H_{m-1}`-edges inside `U` or across
    `U ↔ V(M₁)`), double-counting edges `(v, a) ∈ U₀ × V₁` with `P'.rank v a ≤ m - 1` gives:
    1. `(2 * m - 2 * t - 1) * (m - 2) ≤ 2 * t * m`;
    2. **`m - 1 ≤ 2 * t`** unconditionally (odd `m ≥ 3`), and **`m ≤ 2 * t`** for **even `m ≥ 4`**. -/
theorem even_ultra_ib_double_counting {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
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
    (2 * m - 2 * t - 1) * (m - 2) ≤ 2 * t * m ∧
    m - 1 ≤ 2 * t ∧
    (m % 2 = 0 → m ≤ 2 * t) := by
  obtain ⟨f, hf_prop, _, hf_surj⟩ := even_caseIb_bijection hm ht P' hno hM1 hUH hCaseIb
  have ht1 : t ≤ m - 1 := by omega
  let u0List := uBaseList m t ht1
  have hu0_nd : u0List.Nodup := nodup_uBaseList m t ht1
  have hu0_len : u0List.length = 2 * m - 2 * t - 1 := by
    have hlen := uBaseList_length m t ht1
    dsimp only [u0List]
    omega
  let v1List := List.finRange (2 * t)
  let adjV1 (v : Fin (2 * m)) : List (Fin (2 * m) × Fin (2 * t)) :=
    (v1List.filter (fun a => decide (P'.rank v ⟨a.val, by omega⟩ ≤ m - 1))).map (fun a => (v, a))
  let edges : List (Fin (2 * m) × Fin (2 * t)) := u0List.flatMap adjV1
  have hv_deg : ∀ v ∈ u0List, m - 2 ≤ (adjV1 v).length := by
    intro v hv
    have hv' := (mem_uBaseList m t ht1 v).mp hv
    obtain ⟨u_pre, hu_pre1, hu_pre2, hu_eq⟩ := hf_surj v hv'.1 hv'.2
    have hpre_prop := hf_prop u_pre hu_pre1 hu_pre2
    rw [hu_eq] at hpre_prop
    let topAgents := (List.finRange (2 * m)).filter (fun w => decide (w ≠ v ∧ P'.rank v w ≤ m - 1))
    have htop_ge : m - 1 ≤ topAgents.length := topKm1_filter_length hm P' v
    have htop_nd : topAgents.Nodup := (List.nodup_finRange (2 * m)).filter _
    let mappedV1 := (v1List.filter (fun a => decide (P'.rank v ⟨a.val, by omega⟩ ≤ m - 1))).map
      (fun a => (⟨a.val, by omega⟩ : Fin (2 * m)))
    let allowed := u_pre :: mappedV1
    have htop_sub : ∀ w ∈ topAgents, w ∈ allowed := by
      intro w hw
      simp only [topAgents, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hw
      by_cases hw_lt : w.val < 2 * t
      · apply List.mem_cons_of_mem
        simp only [mappedV1, List.mem_map, List.mem_filter, v1List, List.mem_finRange, true_and,
          decide_eq_true_eq]
        exact ⟨⟨w.val, hw_lt⟩, hw.2, Fin.ext rfl⟩
      · by_cases hwz : w = ⟨2 * m - 1, by omega⟩
        · rw [hwz] at hw
          have := hCaseIb v hv'.1 hv'.2
          omega
        · by_cases hwu : w = u_pre
          · rw [hwu]; exact List.mem_cons_self
          · have hw_lt' : w.val < 2 * m - 1 := by
              have : w.val ≠ 2 * m - 1 := fun h => hwz (Fin.ext (by simp only; exact h))
              omega
            have hge_m := hpre_prop.2.2.2.2.2.2 w (by omega) hw_lt' hwu hw.1
            omega
    have hle := list_nodup_length_le htop_nd htop_sub
    have hallow_len : allowed.length = 1 + (adjV1 v).length := by
      simp only [allowed, mappedV1, adjV1, List.length_cons, List.length_map]
      omega
    omega
  have hed_lb : (2 * m - 2 * t - 1) * (m - 2) ≤ edges.length := by
    rw [← hu0_len]
    exact sum_length_map_ge u0List adjV1 (m - 2) hv_deg
  have hed_nd : edges.Nodup := by
    apply flatMap_pair_nodup adjV1 (fun v => by
      dsimp only [adjV1]
      apply nodup_map_inj_on _ ((List.nodup_finRange (2 * t)).filter _)
      intro a _ b _ heq; exact congrArg Prod.snd heq)
      (fun v p hp => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
        rfl)
      u0List hu0_nd
  have hed_ub : edges.length ≤ 2 * t * m := by
    have hpart := filter_sum_partition edges v1List m (fun p _ => List.mem_finRange p.2) (fun a _ => by
      let Fa := edges.filter (fun p => decide (p.2 = a))
      have hFa_nd : Fa.Nodup := hed_nd.filter _
      let a' : Fin (2 * m) := ⟨a.val, by omega⟩
      let toRank (p : Fin (2 * m) × Fin (2 * t)) : Nat := P'.rank a' p.1 - m
      have hFa_prop : ∀ p ∈ Fa, 2 * t ≤ p.1.val ∧ p.2 = a ∧ P'.rank p.1 a' ≤ m - 1 := by
        intro p hp
        have hp' := List.mem_filter.mp hp
        simp only [decide_eq_true_eq] at hp'
        obtain ⟨v, hv, hp_adj⟩ := List.mem_flatMap.mp hp'.1
        have hv' := (mem_uBaseList m t (by omega) v).mp hv
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp_adj
        have hb' := (List.mem_filter.mp hb).2
        simp only [decide_eq_true_eq] at hb'
        have hba : b = a := hp'.2
        subst hba
        exact ⟨hv'.1, rfl, hb'⟩
      have htoRank_nd : (Fa.map toRank).Nodup := by
        apply nodup_map_inj_on _ hFa_nd
        intro p1 hp1 p2 hp2 heq
        have h1 := hFa_prop p1 hp1
        have h2 := hFa_prop p2 hp2
        have hge1 : m ≤ P'.rank a' p1.1 := by
          have := hpiv p1.1 a' h1.1 a.isLt
          have hne : p1.1 ≠ a' := fun h => by have := congrArg Fin.val h; simp [a'] at this; omega
          have hpos := (P'.valid.2.1 a' p1.1 hne).1
          omega
        have hge2 : m ≤ P'.rank a' p2.1 := by
          have := hpiv p2.1 a' h2.1 a.isLt
          have hne : p2.1 ≠ a' := fun h => by have := congrArg Fin.val h; simp [a'] at this; omega
          have hpos := (P'.valid.2.1 a' p2.1 hne).1
          omega
        have hreq : P'.rank a' p1.1 = P'.rank a' p2.1 := by dsimp only [toRank] at heq; omega
        have hfst : p1.1 = p2.1 := P'.valid.2.2 a' p1.1 p2.1 hreq
        exact Prod.ext hfst (h1.2.1.trans h2.2.1.symm)
      have htoRank_sub : ∀ r ∈ Fa.map toRank, r ∈ List.range m := by
        intro r hr
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        have hp' := hFa_prop p hp
        have hne : p.1 ≠ a' := fun h => by have := congrArg Fin.val h; simp [a'] at this; omega
        have hbd := (P'.valid.2.1 a' p.1 hne).2
        simp only [List.mem_range, toRank]
        omega
      have hle := list_nodup_length_le htoRank_nd htoRank_sub
      simp only [List.length_map, List.length_range] at hle
      exact hle)
    simp only [v1List, List.length_finRange] at hpart
    exact hpart
  have hdc : (2 * m - 2 * t - 1) * (m - 2) ≤ 2 * t * m := Nat.le_trans hed_lb hed_ub
  have hge_m1 : m - 1 ≤ 2 * t := by
    apply Classical.byContradiction
    intro hlt
    have h2t_le : 2 * t ≤ m - 2 := by omega
    have hlhs : m + 1 ≤ 2 * m - 2 * t - 1 := by omega
    have hmul1 : (m + 1) * (m - 2) ≤ (2 * m - 2 * t - 1) * (m - 2) :=
      Nat.mul_le_mul_right (m - 2) hlhs
    have hmul2 : 2 * t * m ≤ (m - 2) * m := Nat.mul_le_mul_right m h2t_le
    have hcomb : (m + 1) * (m - 2) ≤ m * (m - 2) := by
      rw [Nat.mul_comm m (m - 2)]
      exact Nat.le_trans hmul1 (Nat.le_trans hdc hmul2)
    rw [Nat.add_mul, Nat.one_mul] at hcomb
    omega
  exact ⟨hdc, hge_m1, fun hev => by omega⟩

/-- **Theorem 5 Part 1 (`even_rank1_forcing`)**:
    In Case Ib (`3 ≤ m`, `t ≤ m - 2`) with rank-`m` bijection `f : U₀ → U₀`,
    if some `u₀ ∈ U₀` has `u₁ := f u₀` satisfying `2 ≤ P'.rank u₁ u₀` AND `rest` (`= U₀ \ {u₀}`)
    admits an even-length pairing (`matchingOfList`) where every `v ∈ rest` gets a partner `w`
    with `P'.rank v w ≤ m - 1 ∨ w = f v`, then pairing `(u₀, z)` with `M₁` yields an
    `(m - 1)`-stable matching. -/
theorem even_rank1_forcing {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m))
    (hM1 : ∀ i : Nat, (hi : i < t) →
      P'.rank ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩ ≤ m - 1 ∧
      P'.rank ⟨2 * i + 1, by omega⟩ ⟨2 * i, by omega⟩ ≤ m - 1)
    (hUH : ∀ u v : Fin (2 * m), 2 * t ≤ u.val → u.val < v.val →
      ¬ (P'.rank u v ≤ m - 1 ∧ P'.rank v u ≤ m - 1))
    (hCaseIb : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u ⟨2 * m - 1, by omega⟩ = 2 * m - 1)
    (f : Fin (2 * m) → Fin (2 * m))
    (hf_prop : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      2 * t ≤ (f u).val ∧ (f u).val < 2 * m - 1 ∧ f u ≠ u ∧
      P'.rank u (f u) = m ∧
      ∀ w : Fin (2 * m), 2 * t ≤ w.val → w.val < 2 * m - 1 → w ≠ u → w ≠ f u →
        m ≤ P'.rank (f u) w)
    (hf_surj : ∀ v : Fin (2 * m), 2 * t ≤ v.val → v.val < 2 * m - 1 →
      ∃ u : Fin (2 * m), 2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ f u = v)
    (u0 : Fin (2 * m)) (hu0_ge : 2 * t ≤ u0.val) (hu0_lt : u0.val < 2 * m - 1)
    (hge2 : 2 ≤ P'.rank (f u0) u0)
    (rest : List (Fin (2 * m))) (hrest_nd : rest.Nodup) (hrest_ev : rest.length % 2 = 0)
    (hrest_mem : ∀ x : Fin (2 * m), x ∈ rest ↔ 2 * t ≤ x.val ∧ x.val < 2 * m - 1 ∧ x ≠ u0)
    (hrest_match : ∀ v ∈ rest,
      let M_rest := matchingOfList rest hrest_nd hrest_ev
      P'.rank v (M_rest.partner v) ≤ m - 1 ∨ M_rest.partner v = f v) :
    admitsKStable P' (m - 1) := by
  let z : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have hu0z_ne : u0 ≠ z := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
  have hu0_nmem : u0 ∉ rest := fun h => ((hrest_mem u0).mp h).2.2 rfl
  have hz_nmem : z ∉ rest := fun h => by have := ((hrest_mem z).mp h).2.1; simp [z] at this
  let rem := u0 :: z :: rest
  have hrem_nd : rem.Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨fun hm' => ?_, hz_nmem, hrest_nd⟩
    rcases List.mem_cons.mp hm' with heq | h
    · exact hu0z_ne heq
    · exact hu0_nmem h
  have hrem_ev : rem.length % 2 = 0 := by simp [rem]; omega
  have hrem_ge : ∀ x ∈ rem, 2 * t ≤ x.val := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu0_ge
    · rcases List.mem_cons.mp hx with rfl | hx
      · simp [z]; omega
      · exact ((hrest_mem x).mp hx).1
  have ht1 : t ≤ m - 1 := by omega
  let M := combineWithPrefix ht1 rem hrem_nd hrem_ev hrem_ge
  have hcov_rem : ∀ x : Fin (2 * m), 2 * t ≤ x.val → x ∈ rem := fun x hx => by
    by_cases hxz : x = z
    · rw [hxz]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · by_cases hxu : x = u0
      · rw [hxu]; exact List.mem_cons_self
      · have hxlt : x.val < 2 * m - 1 := by
          have : x.val ≠ 2 * m - 1 := fun h => hxz (Fin.ext (by simp [z]; exact h))
          omega
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((hrest_mem x).mpr ⟨hx, hxlt, hxu⟩))
  have hMz : M.partner z = u0 ∧ M.partner u0 = z := by
    have hM := matchingOfList_head_pair u0 z rest hrem_nd hrem_ev
    rw [combineWithPrefix_ge ht1 rem hrem_nd hrem_ev hrem_ge u0 hu0_ge,
      combineWithPrefix_ge ht1 rem hrem_nd hrem_ev hrem_ge z (by simp [z]; omega)]
    exact ⟨hM.2, hM.1⟩
  have hM_rest_eq : ∀ v ∈ rest, M.partner v = (matchingOfList rest hrest_nd hrest_ev).partner v := by
    intro v hv
    have hv_info := (hrest_mem v).mp hv
    rw [combineWithPrefix_ge ht1 rem hrem_nd hrem_ev hrem_ge v hv_info.1]
    exact matchingOfList_cons2_eq u0 z rest hrem_nd hrem_ev hrest_nd hrest_ev v hv
  have hrest_prop : ∀ v ∈ rest,
      (P'.rank v (M.partner v) ≤ m - 1 ∨ M.partner v = f v) ∧
      P'.rank v (M.partner v) ≤ m ∧
      P'.rank v z = 2 * m - 1 := by
    intro v hv
    have hv_info := (hrest_mem v).mp hv
    have hor := hrest_match v hv
    dsimp only at hor
    rw [← hM_rest_eq v hv] at hor
    have hle_m : P'.rank v (M.partner v) ≤ m := by
      rcases hor with h1 | h2
      · omega
      · rw [h2]; exact Nat.le_of_eq (hf_prop v hv_info.1 hv_info.2.1).2.2.2.1
    exact ⟨hor, hle_m, hCaseIb v hv_info.1 hv_info.2.1⟩
  have ⟨hno1, hno2⟩ := combineWithPrefix_no_bp_internal hm ht P' hM1 hUH rem hrem_nd hrem_ev hrem_ge
  have check_u0_rest : ∀ y ∈ rest, ¬ isKBlockingPair P' M (m - 1) u0 y := by
    intro y hy ⟨huy, _, h1, h2⟩
    have hy_p := hrest_prop y hy
    have hy_info := (hrest_mem y).mp hy
    rcases hy_p.1 with himm | hfy
    · have hpos := (P'.valid.2.1 y u0 huy).1; omega
    · have h1_le : P'.rank y u0 ≤ 1 := by omega
      obtain ⟨u_pre, hu_p1, hu_p2, hpre_eq⟩ := hf_surj y hy_info.1 hy_info.2.1
      have hpre_prop := hf_prop u_pre hu_p1 hu_p2
      rw [hpre_eq] at hpre_prop
      have hu0_eq : u0 = u_pre := by
        apply Classical.byContradiction
        intro hne
        have hlt := hpre_prop.2.2.2.2 u0 hu0_ge hu0_lt hne huy
        omega
      rw [hu0_eq, hpre_eq] at hge2
      rw [hu0_eq] at h1_le
      omega
  refine ⟨M, fun x y hbp => ?_⟩
  have hx_ge : 2 * t ≤ x.val := by
    apply Classical.byContradiction; intro hlt; exact hno1 x y (by omega) hbp
  have hy_ge : 2 * t ≤ y.val := by
    apply Classical.byContradiction; intro hlt
    exact hno1 y x (by omega) (isKBlockingPair_symm P' M (m - 1) hbp)
  have hx_rem := hcov_rem x hx_ge
  have hy_rem := hcov_rem y hy_ge
  rcases List.mem_cons.mp hx_rem with rfl | hx_rem <;>
    rcases List.mem_cons.mp hy_rem with rfl | hy_rem
  · exact hbp.1 rfl
  · rcases List.mem_cons.mp hy_rem with rfl | hy_rest
    · exact hbp.2.1 hMz.2
    · exact check_u0_rest y hy_rest hbp
  · rcases List.mem_cons.mp hx_rem with rfl | hx_rest
    · exact hbp.2.1 hMz.1
    · exact check_u0_rest x hx_rest (isKBlockingPair_symm P' M (m - 1) hbp)
  · rcases List.mem_cons.mp hx_rem with rfl | hx_rest <;>
      rcases List.mem_cons.mp hy_rem with rfl | hy_rest
    · exact hbp.1 rfl
    · have hy_p := hrest_prop y hy_rest
      have h2 := hbp.2.2.2; rw [hy_p.2.2] at h2; omega
    · have hx_p := hrest_prop x hx_rest
      have h1 := hbp.2.2.1; rw [hx_p.2.2] at h1; omega
    · have hx_p := hrest_prop x hx_rest
      have hy_p := hrest_prop y hy_rest
      exact hno2 x y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx_rest))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy_rest))
        hbp.1 (Nat.le_trans hx_p.2.1 (by omega : m ≤ 2 * m - 2))
        (Nat.le_trans hy_p.2.1 (by omega : m ≤ 2 * m - 2)) hbp

/-- **Theorem 5 Part 2 (`even_rank1_inertness`)**:
    When `P'.rank v (f⁻¹ v) = 1` for all `v ∈ U₀`, any matching `M` satisfying
    1. `V(M₁)` is `(m - 1)`-immune,
    2. `P'.rank u₀ (M.partner u₀) ≤ 2 * m - 2`,
    3. every `v ∈ U₀ \ {u₀}` satisfies `P'.rank v (M.partner v) ≤ m - 1 ∨ M.partner v = f v`,
    has **zero `(m - 1)`-blocking pairs touching `U₀ \ {u₀}`**. -/
theorem even_rank1_inertness {m t : Nat} (hm : 3 ≤ m) (_ht : t ≤ m - 2)
    (P' : PrefProfile (2 * m))
    (f : Fin (2 * m) → Fin (2 * m))
    (hf_prop : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      P'.rank u (f u) = m)
    (hf_surj : ∀ v : Fin (2 * m), 2 * t ≤ v.val → v.val < 2 * m - 1 →
      ∃ u : Fin (2 * m), 2 * t ≤ u.val ∧ u.val < 2 * m - 1 ∧ f u = v ∧ P'.rank v u = 1)
    (u0 : Fin (2 * m)) (M : Matching (2 * m))
    (hV1_imm : ∀ x : Fin (2 * m), x.val < 2 * t → P'.rank x (M.partner x) ≤ m - 1)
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
    by_cases hlt : b.val < 2 * t
    · have himm := hV1_imm b hlt
      have hpos := (P'.valid.2.1 b a hab).1
      omega
    · by_cases hbz : b = ⟨2 * m - 1, by omega⟩
      · have : b.val = 2 * m - 1 := congrArg Fin.val hbz
        omega
      · by_cases hbu0 : b = u0
        · rw [hbu0] at h2 hu'f hu'1 hu'2
          have := hf_prop u0 hu'1 hu'2
          rw [hu'f] at this
          omega
        · rcases hU_match b hu'1 hu'2 hbu0 with himm | hfb
          · have hpos := (P'.valid.2.1 b a hab).1; omega
          · apply hMab
            have : M.partner b = a := hfb.trans hu'f
            rw [← this, M.involution]

private def iterFun {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterFun f n x)

private theorem iter_step_mem_u0 {m t : Nat} (f : Fin (2 * m) → Fin (2 * m))
    (hf_in : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      2 * t ≤ (f u).val ∧ (f u).val < 2 * m - 1)
    (u0 : Fin (2 * m)) (hu0_1 : 2 * t ≤ u0.val) (hu0_2 : u0.val < 2 * m - 1) :
    ∀ n : Nat, 2 * t ≤ (iterFun f n u0).val ∧ (iterFun f n u0).val < 2 * m - 1
  | 0 => ⟨hu0_1, hu0_2⟩
  | n + 1 => by
    have ih := iter_step_mem_u0 f hf_in u0 hu0_1 hu0_2 n
    exact hf_in _ ih.1 ih.2

private theorem iter_succ_apply {α : Type} (f : α → α) (n : Nat) (x : α) :
    iterFun f (n + 1) x = f (iterFun f n x) :=
  rfl

set_option maxHeartbeats 800000 in
/-- **Ultra-Rigid Case Ib Single-Cycle Normal Form (`even_ultra_ib_cycle_normal_form`)**:
    When `3 ≤ m`, `¬ admitsKStable P (m - 1)`, and the `t` from `even_ultra_ib_normal_form`
    gives `L := 2 * m - 2 * t - 1 ∈ {3, 5}` (covering `N = 14, k = 6, t ∈ {4, 5}`),
    there exists a relabeling `e` (`P' := P.reindex e`) matching **every static clause** of
    `solve_14_6_ultra_ib.py` 1-to-1:
    1. `M₁ ⊆ H_{m-1}` and `H_{m-1}[U] = ∅` and zero `H_{m-1}` across `U ↔ V₁`;
    2. `P'.rank u z = 2 * m - 1` for all `u ∈ U₀`;
    3. `U₀` forms the canonical `L`-cycle `2t → 2t+1 → ... → 2m-2 → 2t` with:
       - `P'.rank u nxt = m` (`x[(u, nxt, m)]`),
       - `P'.rank u prv = 1` (`x[(u, prv, 1)]`),
       - `∀ w ∈ U₀, w ≠ u → w ≠ prv → ¬ (P'.rank u w ≤ m - 1)` (`-le[(u, w, k)]`);
    4. Exact tie-breakers: `r_z(2i) < r_z(2i+1)`, `r_z(2i) < r_z(2i+2)`, `r_z(2t) < r_z(u)` (`2t < u ≤ 2m - 2`). -/
theorem even_ultra_ib_cycle_normal_form {m : Nat} (hm : 3 ≤ m) (P : PrefProfile (2 * m))
    (hno : ¬ admitsKStable P (m - 1)) :
    ∃ (t : Nat) (_ht_lb : m - 2 ≤ 2 * t) (_ht_ub : t ≤ m - 2),
      ((2 * m - 2 * t - 1 = 3 ∨ 2 * m - 2 * t - 1 = 5) →
        ∃ e : FinEquiv (2 * m),
          let L := 2 * m - 2 * t - 1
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
          (∀ idx : Nat, (hidx : idx < L) →
            let u : Fin (2 * m) := ⟨2 * t + idx, by omega⟩
            let nxt : Fin (2 * m) := ⟨2 * t + (idx + 1) % L, by
              have := Nat.mod_lt (idx + 1) (by omega : 0 < L); omega⟩
            let prv : Fin (2 * m) := ⟨2 * t + (idx + L - 1) % L, by
              have := Nat.mod_lt (idx + L - 1) (by omega : 0 < L); omega⟩
            P'.rank u nxt = m ∧ P'.rank u prv = 1 ∧
            (∀ w : Fin (2 * m), 2 * t ≤ w.val → w.val < 2 * m - 1 →
              w ≠ u → w ≠ prv → ¬ (P'.rank u w ≤ m - 1))) ∧
          (∀ i : Nat, (hi : i < t) →
            P'.rank z ⟨2 * i, by omega⟩ < P'.rank z ⟨2 * i + 1, by omega⟩) ∧
          (∀ i : Nat, (hi : i + 1 < t) →
            P'.rank z ⟨2 * i, by omega⟩ < P'.rank z ⟨2 * i + 2, by omega⟩) ∧
          (∀ u : Nat, 2 * t < u → (hu : u < 2 * m - 1) →
            P'.rank z ⟨2 * t, by omega⟩ < P'.rank z ⟨u, by omega⟩)) := by
  obtain ⟨t, ht_lb, ht_ub, e0, hM1, hUH, hpiv, hIb, hsb1, hsb2, hsb3⟩ :=
    even_ultra_ib_normal_form hm P hno
  refine ⟨t, ht_lb, ht_ub, fun hL => ?_⟩
  let L := 2 * m - 2 * t - 1
  let P0 := P.reindex e0
  have hno0 : ¬ admitsKStable P0 (m - 1) := fun had =>
    hno ((admitsKStable_reindex P e0 (m - 1)).mp had)
  obtain ⟨f, hf_prop, hf_inj, hf_surj⟩ := even_caseIb_bijection hm ht_ub P0 hno0 hM1 hUH hIb
  let z0 : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  let u0 : Fin (2 * m) := ⟨2 * t, by omega⟩
  have hu0_1 : 2 * t ≤ u0.val := by simp [u0]
  have hu0_2 : u0.val < 2 * m - 1 := by simp [u0]; omega
  have ht1 : t ≤ m - 1 := by omega
  let u0List := uBaseList m t ht1
  have hu0_nd : u0List.Nodup := nodup_uBaseList m t ht1
  have hu0_len : u0List.length = L := by
    have hlen := uBaseList_length m t ht1
    dsimp only [u0List, L]
    omega
  have hmem_it : ∀ n : Nat, iterFun f n u0 ∈ u0List := fun n =>
    (mem_uBaseList m t ht1 _).mpr
      (iter_step_mem_u0 f (fun u h1 h2 => ⟨(hf_prop u h1 h2).1, (hf_prop u h1 h2).2.1⟩)
        u0 hu0_1 hu0_2 n)
  have hf_inj_u0 : ∀ a b : Fin (2 * m), a ∈ u0List → b ∈ u0List → f a = f b → a = b := by
    intro a b ha hb
    have ha' := (mem_uBaseList m t ht1 a).mp ha
    have hb' := (mem_uBaseList m t ht1 b).mp hb
    exact hf_inj a b ha'.1 ha'.2 hb'.1 hb'.2
  let c : Nat → Fin (2 * m) := fun j => iterFun f j u0
  have hc_step : ∀ j : Nat, c (j + 1) = f (c j) := fun j => rfl
  have hc01 : c 1 ≠ c 0 := (hf_prop u0 hu0_1 hu0_2).2.2.1
  have hc02 : c 2 ≠ c 0 := (hf_prop u0 hu0_1 hu0_2).2.2.2.1
  have hc12 : c 2 ≠ c 1 := fun h => by
    rw [hc_step 1, hc_step 0] at h
    exact hc01 (hf_inj_u0 _ _ (hmem_it 1) (hmem_it 0) h)
  have hc_cycle_L : (∀ j1 j2 : Nat, j1 < L → j2 < L → j1 ≠ j2 → c j1 ≠ c j2) ∧ c L = c 0 := by
    rcases hL with hL3 | hL5
    · have hL_eq : L = 3 := hL3
      have hc3 : c 3 = c 0 := by
        let s3 := [c 0, c 1, c 2]
        have hs3_nd : s3.Nodup := by simp [s3, hc01.symm, hc02.symm, hc12.symm]
        have hs3_cov : ∀ x ∈ u0List, x ∈ s3 := fun x hx => by
          apply Classical.byContradiction
          intro hnx
          have hsub : ∀ y ∈ s3, y ∈ u0List.erase x := fun y hy =>
            (List.Nodup.mem_erase_iff hu0_nd).mpr ⟨fun heq => hnx (heq ▸ hy), by
              simp only [s3, List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl <;> exact hmem_it _⟩
          have hle := list_nodup_length_le hs3_nd hsub
          rw [List.length_erase_of_mem hx, hu0_len, hL_eq] at hle
          simp [s3] at hle
        have hc3_mem := hs3_cov (c 3) (hmem_it 3)
        simp only [s3, List.mem_cons, List.not_mem_nil, or_false] at hc3_mem
        rcases hc3_mem with h | h | h
        · exact h
        · exfalso; rw [hc_step 2, hc_step 0] at h
          exact hc02 (hf_inj_u0 _ _ (hmem_it 2) (hmem_it 0) h)
        · exfalso; rw [hc_step 2] at h
          have hc2' := (mem_uBaseList m t ht1 (c 2)).mp (hmem_it 2)
          exact (hf_prop (c 2) hc2'.1 hc2'.2).2.2.1 h
      refine ⟨fun j1 j2 h1 h2 hne => ?_, hL_eq.symm ▸ hc3⟩
      have hj1 : j1 = 0 ∨ j1 = 1 ∨ j1 = 2 := by omega
      have hj2 : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 := by omega
      rcases hj1 with rfl | rfl | rfl <;> rcases hj2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hc01.symm
      · exact hc02.symm
      · exact hc01
      · exact absurd rfl hne
      · exact hc12.symm
      · exact hc02
      · exact hc12
      · exact absurd rfl hne
    · have hL_eq : L = 5 := hL5
      have hc3_0 : c 3 ≠ c 0 := by
        intro h30
        let rem2 := ((u0List.erase (c 0)).erase (c 1)).erase (c 2)
        have h1 := List.length_erase_of_mem (hmem_it 0)
        have h2 := List.length_erase_of_mem ((List.Nodup.mem_erase_iff hu0_nd).mpr ⟨hc01, hmem_it 1⟩)
        have h3 := List.length_erase_of_mem ((List.Nodup.mem_erase_iff (hu0_nd.erase (c 0))).mpr
          ⟨hc12, (List.Nodup.mem_erase_iff hu0_nd).mpr ⟨hc02, hmem_it 2⟩⟩)
        have hrem2_len : rem2.length = 2 := by
          dsimp only [rem2]; rw [h3, h2, h1, hu0_len, hL_eq]
        have hrem2_nd : rem2.Nodup := ((hu0_nd.erase _).erase _).erase _
        have hrem2_mem : ∀ x, x ∈ rem2 ↔ x ∈ u0List ∧ x ≠ c 0 ∧ x ≠ c 1 ∧ x ≠ c 2 := fun x => by
          dsimp only [rem2]
          rw [List.Nodup.mem_erase_iff ((hu0_nd.erase _).erase _),
            List.Nodup.mem_erase_iff (hu0_nd.erase _), List.Nodup.mem_erase_iff hu0_nd]
          constructor
          · rintro ⟨h2', h1', h0', hx⟩; exact ⟨hx, h0', h1', h2'⟩
          · rintro ⟨hx, h0', h1', h2'⟩; exact ⟨h2', h1', h0', hx⟩
        cases hrem2_eq : rem2 with
        | nil => simp [hrem2_eq] at hrem2_len
        | cons a rest1 =>
          cases rest1 with
          | nil => simp [hrem2_eq] at hrem2_len
          | cons b rest2 =>
            cases rest2 with
            | cons _ _ => simp [hrem2_eq] at hrem2_len
            | nil =>
              have ha_mem : a ∈ rem2 := by rw [hrem2_eq]; simp
              have hb_mem : b ∈ rem2 := by rw [hrem2_eq]; simp
              have ha_info := (hrem2_mem a).mp ha_mem
              have hb_info := (hrem2_mem b).mp hb_mem
              have hf_in_rem2 : ∀ x, x ∈ rem2 → f x ∈ rem2 := fun x hx => by
                have hx' := (hrem2_mem x).mp hx
                have hxu := (mem_uBaseList m t (by omega) x).mp hx'.1
                have hfx_u0 := (mem_uBaseList m t (by omega) (f x)).mpr
                  ⟨(hf_prop x hxu.1 hxu.2).1, (hf_prop x hxu.1 hxu.2).2.1⟩
                refine (hrem2_mem (f x)).mpr ⟨hfx_u0, ?_, ?_, ?_⟩
                · intro heq; rw [← h30, hc_step 2] at heq
                  exact hx'.2.2.2 (hf_inj_u0 x (c 2) hx'.1 (hmem_it 2) heq)
                · intro heq; rw [hc_step 0] at heq
                  exact hx'.2.1 (hf_inj_u0 x (c 0) hx'.1 (hmem_it 0) heq)
                · intro heq; rw [hc_step 1] at heq
                  exact hx'.2.2.1 (hf_inj_u0 x (c 1) hx'.1 (hmem_it 1) heq)
              have hfa := hf_in_rem2 a ha_mem
              have hfb := hf_in_rem2 b hb_mem
              rw [hrem2_eq] at hfa hfb
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hfa hfb
              have hau := (mem_uBaseList m t (by omega) a).mp ha_info.1
              have hbu := (mem_uBaseList m t (by omega) b).mp hb_info.1
              have hfa_ne : f a ≠ a := (hf_prop a hau.1 hau.2).2.2.1
              have hfb_ne : f b ≠ b := (hf_prop b hbu.1 hbu.2).2.2.1
              have hfa_b : f a = b := by rcases hfa with h | h; exact absurd h hfa_ne; exact h
              have hfb_a : f b = a := by rcases hfb with h | h; exact h; exact absurd h hfb_ne
              have hffa : f (f a) = a := by rw [hfa_b, hfb_a]
              exact (hf_prop a hau.1 hau.2).2.2.2.1 hffa
      have hc31 : c 3 ≠ c 1 := fun h => by
        rw [hc_step 2, hc_step 0] at h
        exact hc02 (hf_inj_u0 _ _ (hmem_it 2) (hmem_it 0) h)
      have hc32 : c 3 ≠ c 2 := fun h => by
        rw [hc_step 2] at h
        have h2' := (mem_uBaseList m t (by omega) (c 2)).mp (hmem_it 2)
        exact (hf_prop (c 2) h2'.1 h2'.2).2.2.1 h
      have hc4_0 : c 4 ≠ c 0 := by
        intro h40
        let rem1 := (((u0List.erase (c 0)).erase (c 1)).erase (c 2)).erase (c 3)
        have h1 := List.length_erase_of_mem (hmem_it 0)
        have h2 := List.length_erase_of_mem ((List.Nodup.mem_erase_iff hu0_nd).mpr ⟨hc01, hmem_it 1⟩)
        have h3 := List.length_erase_of_mem ((List.Nodup.mem_erase_iff (hu0_nd.erase (c 0))).mpr
          ⟨hc12, (List.Nodup.mem_erase_iff hu0_nd).mpr ⟨hc02, hmem_it 2⟩⟩)
        have h4 := List.length_erase_of_mem ((List.Nodup.mem_erase_iff ((hu0_nd.erase (c 0)).erase (c 1))).mpr
          ⟨hc32, (List.Nodup.mem_erase_iff (hu0_nd.erase (c 0))).mpr
            ⟨hc31, (List.Nodup.mem_erase_iff hu0_nd).mpr ⟨hc3_0, hmem_it 3⟩⟩⟩)
        have hrem1_len : rem1.length = 1 := by
          dsimp only [rem1]; rw [h4, h3, h2, h1, hu0_len, hL_eq]
        have hrem1_mem : ∀ x, x ∈ rem1 ↔ x ∈ u0List ∧ x ≠ c 0 ∧ x ≠ c 1 ∧ x ≠ c 2 ∧ x ≠ c 3 := fun x => by
          dsimp only [rem1]
          rw [List.Nodup.mem_erase_iff (((hu0_nd.erase _).erase _).erase _),
            List.Nodup.mem_erase_iff ((hu0_nd.erase _).erase _),
            List.Nodup.mem_erase_iff (hu0_nd.erase _), List.Nodup.mem_erase_iff hu0_nd]
          constructor
          · rintro ⟨h3', h2', h1', h0', hx⟩; exact ⟨hx, h0', h1', h2', h3'⟩
          · rintro ⟨hx, h0', h1', h2', h3'⟩; exact ⟨h3', h2', h1', h0', hx⟩
        cases hrem1_eq : rem1 with
        | nil => simp [hrem1_eq] at hrem1_len
        | cons x0 rest1 =>
          cases rest1 with
          | cons _ _ => simp [hrem1_eq] at hrem1_len
          | nil =>
            have hx0_mem : x0 ∈ rem1 := by rw [hrem1_eq]; simp
            have hx0_info := (hrem1_mem x0).mp hx0_mem
            have hx0u := (mem_uBaseList m t (by omega) x0).mp hx0_info.1
            have hfx0_u0 := (mem_uBaseList m t (by omega) (f x0)).mpr
              ⟨(hf_prop x0 hx0u.1 hx0u.2).1, (hf_prop x0 hx0u.1 hx0u.2).2.1⟩
            have hfx0_mem : f x0 ∈ rem1 := (hrem1_mem (f x0)).mpr ⟨hfx0_u0,
              fun heq => by rw [← h40, hc_step 3] at heq; exact hx0_info.2.2.2.2 (hf_inj_u0 _ _ hx0_info.1 (hmem_it 3) heq),
              fun heq => by rw [hc_step 0] at heq; exact hx0_info.2.1 (hf_inj_u0 _ _ hx0_info.1 (hmem_it 0) heq),
              fun heq => by rw [hc_step 1] at heq; exact hx0_info.2.2.1 (hf_inj_u0 _ _ hx0_info.1 (hmem_it 1) heq),
              fun heq => by rw [hc_step 2] at heq; exact hx0_info.2.2.2.1 (hf_inj_u0 _ _ hx0_info.1 (hmem_it 2) heq)⟩
            rw [hrem1_eq] at hfx0_mem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hfx0_mem
            exact (hf_prop x0 hx0u.1 hx0u.2).2.2.1 hfx0_mem
      have hc41 : c 4 ≠ c 1 := fun h => by
        rw [hc_step 3, hc_step 0] at h; exact hc3_0 (hf_inj_u0 _ _ (hmem_it 3) (hmem_it 0) h)
      have hc42 : c 4 ≠ c 2 := fun h => by
        rw [hc_step 3, hc_step 1] at h; exact hc31 (hf_inj_u0 _ _ (hmem_it 3) (hmem_it 1) h)
      have hc43 : c 4 ≠ c 3 := fun h => by
        rw [hc_step 3] at h
        have h3' := (mem_uBaseList m t (by omega) (c 3)).mp (hmem_it 3)
        exact (hf_prop (c 3) h3'.1 h3'.2).2.2.1 h
      have hc5 : c 5 = c 0 := by
        let s5 := [c 0, c 1, c 2, c 3, c 4]
        have hs5_nd : s5.Nodup := by
          simp [s5, hc01.symm, hc02.symm, hc3_0.symm, hc4_0.symm,
            hc12.symm, hc31.symm, hc41.symm, hc32.symm, hc42.symm, hc43.symm]
        have hs5_cov : ∀ x ∈ u0List, x ∈ s5 := fun x hx => by
          apply Classical.byContradiction
          intro hnx
          have hsub : ∀ y ∈ s5, y ∈ u0List.erase x := fun y hy =>
            (List.Nodup.mem_erase_iff hu0_nd).mpr ⟨fun heq => hnx (heq ▸ hy), by
              simp only [s5, List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl | rfl | rfl <;> exact hmem_it _⟩
          have hle := list_nodup_length_le hs5_nd hsub
          rw [List.length_erase_of_mem hx, hu0_len, hL_eq] at hle
          simp [s5] at hle
        have hc5_mem := hs5_cov (c 5) (hmem_it 5)
        simp only [s5, List.mem_cons, List.not_mem_nil, or_false] at hc5_mem
        rcases hc5_mem with h | h | h | h | h
        · exact h
        · exfalso; rw [hc_step 4, hc_step 0] at h; exact hc4_0 (hf_inj_u0 _ _ (hmem_it 4) (hmem_it 0) h)
        · exfalso; rw [hc_step 4, hc_step 1] at h; exact hc41 (hf_inj_u0 _ _ (hmem_it 4) (hmem_it 1) h)
        · exfalso; rw [hc_step 4, hc_step 2] at h; exact hc42 (hf_inj_u0 _ _ (hmem_it 4) (hmem_it 2) h)
        · exfalso; rw [hc_step 4] at h
          have h4' := (mem_uBaseList m t (by omega) (c 4)).mp (hmem_it 4)
          exact (hf_prop (c 4) h4'.1 h4'.2).2.2.1 h
      refine ⟨fun j1 j2 h1 h2 hne => ?_, hL_eq.symm ▸ hc5⟩
      have hj1 : j1 = 0 ∨ j1 = 1 ∨ j1 = 2 ∨ j1 = 3 ∨ j1 = 4 := by omega
      have hj2 : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 := by omega
      rcases hj1 with rfl | rfl | rfl | rfl | rfl <;>
        rcases hj2 with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hc01.symm
      · exact hc02.symm
      · exact hc3_0.symm
      · exact hc4_0.symm
      · exact hc01
      · exact absurd rfl hne
      · exact hc12.symm
      · exact hc31.symm
      · exact hc41.symm
      · exact hc02
      · exact hc12
      · exact absurd rfl hne
      · exact hc32.symm
      · exact hc42.symm
      · exact hc3_0
      · exact hc31
      · exact hc32
      · exact absurd rfl hne
      · exact hc43.symm
      · exact hc4_0
      · exact hc41
      · exact hc42
      · exact hc43
      · exact absurd rfl hne
  let v1Part : List (Fin (2 * m)) := (List.finRange (2 * t)).map (fun j => ⟨j.val, by omega⟩)
  let cycPart : List (Fin (2 * m)) := (List.range L).map c
  let order : List (Fin (2 * m)) := v1Part ++ (cycPart ++ [z0])
  have hv1_nd : v1Part.Nodup := by
    apply nodup_map_inj_on _ (List.nodup_finRange _)
    intro a _ b _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
  have hcyc_nd : cycPart.Nodup := by
    apply nodup_map_inj_on _ List.nodup_range
    intro j1 hj1 j2 hj2 heq
    rw [List.mem_range] at hj1 hj2
    apply Classical.byContradiction
    intro hne
    exact hc_cycle_L.1 j1 j2 hj1 hj2 hne heq
  have hcyc_sub_u0 : ∀ x ∈ cycPart, x ∈ u0List := fun x hx => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact hmem_it j
  have hord_nd : order.Nodup := by
    have hcz_nd : (cycPart ++ [z0]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hcyc_nd, by simp, fun a ha b hb heq => ?_⟩
      rw [List.mem_singleton] at hb
      subst hb
      have ha' := (mem_uBaseList m t ht1 a).mp (hcyc_sub_u0 a ha)
      have := congrArg Fin.val heq
      simp only [z0] at this
      omega
    rw [List.nodup_append]
    refine ⟨hv1_nd, hcz_nd, fun a ha b hb heq => ?_⟩
    simp only [v1Part, List.mem_map, List.mem_finRange, true_and] at ha
    obtain ⟨ja, rfl⟩ := ha
    have hlt_a : ja.val < 2 * t := ja.isLt
    have hge_b : 2 * t ≤ b.val := by
      rcases List.mem_append.mp hb with hb1 | hb2
      · exact ((mem_uBaseList m t ht1 b).mp (hcyc_sub_u0 b hb1)).1
      · rw [List.mem_singleton] at hb2; subst hb2; simp [z0]; omega
    have := congrArg Fin.val heq
    simp only at this
    omega
  have hord_len : order.length = 2 * m := by
    simp only [order, v1Part, cycPart, List.length_append, List.length_map, List.length_finRange,
      List.length_range, List.length_cons, List.length_nil]
    omega
  let e_cyc : FinEquiv (2 * m) := finEquivOfList order hord_nd hord_len
  let e : FinEquiv (2 * m) := FinEquiv.trans e_cyc e0
  have he_v1 : ∀ (k : Nat) (hk : k < 2 * t),
      e_cyc.toFun ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
    intro k hk
    dsimp only [e_cyc, finEquivOfList, order]
    have hlt1 : k < v1Part.length := by simp [v1Part]; exact hk
    rw [List.getElem_append_left hlt1]
    simp [v1Part]
  have he_z : e_cyc.toFun z0 = z0 := by
    dsimp only [e_cyc, finEquivOfList, order, z0]
    have hlen1 : v1Part.length = 2 * t := by simp [v1Part]
    have hlen2 : cycPart.length = L := by simp [cycPart]
    rw [List.getElem_append_right (by simp only [hlen1]; omega)]
    rw [List.getElem_append_right (by simp only [hlen1, hlen2]; omega)]
    have hidx : 2 * m - 1 - v1Part.length - cycPart.length = 0 := by
      simp only [hlen1, hlen2]; omega
    simp [hidx, z0]
  have he_cyc_idx : ∀ (idx : Nat) (hidx : idx < L),
      e_cyc.toFun ⟨2 * t + idx, by omega⟩ = c idx := by
    intro idx hidx
    dsimp only [e_cyc, finEquivOfList, order]
    have hlen1 : v1Part.length = 2 * t := by simp [v1Part]
    have hlen2 : cycPart.length = L := by simp [cycPart]
    rw [List.getElem_append_right (by simp only [hlen1]; omega)]
    rw [List.getElem_append_left (by simp only [hlen1, hlen2]; omega)]
    simp [cycPart, hlen1]
  have he_U_ge : ∀ u : Fin (2 * m), 2 * t ≤ u.val → 2 * t ≤ (e_cyc.toFun u).val := by
    intro u hu
    by_cases huz : u.val = 2 * m - 1
    · have hueq : u = z0 := Fin.ext (by simp [z0]; exact huz)
      rw [hueq, he_z]; simp [z0]; omega
    · have hidx : u.val - 2 * t < L := by omega
      have hueq : u = ⟨2 * t + (u.val - 2 * t), by omega⟩ := Fin.ext (by simp; omega)
      rw [hueq, he_cyc_idx _ hidx]
      exact ((mem_uBaseList m t ht1 _).mp (hmem_it _)).1
  have he_U0_mem : ∀ u : Fin (2 * m), 2 * t ≤ u.val → u.val < 2 * m - 1 →
      2 * t ≤ (e_cyc.toFun u).val ∧ (e_cyc.toFun u).val < 2 * m - 1 := by
    intro u hu1 hu2
    have hidx : u.val - 2 * t < L := by omega
    have hueq : u = ⟨2 * t + (u.val - 2 * t), by omega⟩ := Fin.ext (by simp; omega)
    rw [hueq, he_cyc_idx _ hidx]
    exact (mem_uBaseList m t ht1 _).mp (hmem_it _)
  have he_V1_lt : ∀ a : Fin (2 * m), a.val < 2 * t → (e_cyc.toFun a).val < 2 * t := by
    intro a ha
    have haeq : a = ⟨a.val, a.isLt⟩ := Fin.ext rfl
    rw [haeq, he_v1 a.val ha]
    exact ha
  have hP'_eq : ∀ x y : Fin (2 * m), (P.reindex e).rank x y = P0.rank (e_cyc.toFun x) (e_cyc.toFun y) :=
    fun x y => rfl
  have hc_mod : ∀ j : Nat, c (j % L) = c j := fun j => by
    have hLpos : 0 < L := by rcases hL with h | h <;> omega
    have hdiv := Nat.div_add_mod j L
    have h_add : ∀ k : Nat, c (L + k) = c k := fun k => by
      induction k with
      | zero => simp [hc_cycle_L.2]
      | succ k' ihk =>
        rw [show L + (k' + 1) = (L + k') + 1 by omega, hc_step (L + k'), ihk, ← hc_step k']
    have hstep_L : ∀ q : Nat, c (L * q + j % L) = c (j % L) := by
      intro q
      induction q with
      | zero => simp
      | succ q' ih =>
        have hsum : L * (q' + 1) + j % L = L + (L * q' + j % L) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [hsum, h_add, ih]
    exact (hstep_L (j / L)).symm.trans (congrArg c hdiv)
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hP'_eq, hP'_eq, he_v1 (2 * i) (by omega), he_v1 (2 * i + 1) (by omega)]
    exact hM1 i hi
  · intro u v hu huv hH
    rw [hP'_eq, hP'_eq] at hH
    have hu_ge := he_U_ge u hu
    have hv_ge := he_U_ge v (by omega)
    have hne : e_cyc.toFun u ≠ e_cyc.toFun v := fun h => by
      have := e_cyc.injective h; omega
    by_cases hlt : (e_cyc.toFun u).val < (e_cyc.toFun v).val
    · exact hUH (e_cyc.toFun u) (e_cyc.toFun v) hu_ge hlt hH
    · have hgt : (e_cyc.toFun v).val < (e_cyc.toFun u).val := by
        have hnev : (e_cyc.toFun u).val ≠ (e_cyc.toFun v).val := fun h => hne (Fin.ext h)
        omega
      exact hUH (e_cyc.toFun v) (e_cyc.toFun u) hv_ge hgt ⟨hH.2, hH.1⟩
  · intro u a hu ha hH
    rw [hP'_eq, hP'_eq] at hH
    exact hpiv (e_cyc.toFun u) (e_cyc.toFun a) (he_U_ge u hu) (he_V1_lt a ha) hH
  · intro u hu1 hu2
    rw [hP'_eq, he_z]
    have hu' := he_U0_mem u hu1 hu2
    exact hIb (e_cyc.toFun u) hu'.1 hu'.2
  · intro idx hidx
    let u : Fin (2 * m) := ⟨2 * t + idx, by omega⟩
    let nxt : Fin (2 * m) := ⟨2 * t + (idx + 1) % L, by
      have := Nat.mod_lt (idx + 1) (by omega : 0 < L); omega⟩
    let prv : Fin (2 * m) := ⟨2 * t + (idx + L - 1) % L, by
      have := Nat.mod_lt (idx + L - 1) (by omega : 0 < L); omega⟩
    have hu_e : e_cyc.toFun u = c idx := he_cyc_idx idx hidx
    have hnxt_e : e_cyc.toFun nxt = f (c idx) := by
      have h1 : (idx + 1) % L < L := Nat.mod_lt _ (by omega)
      rw [he_cyc_idx _ h1, hc_mod (idx + 1), hc_step]
    have hprv_e : e_cyc.toFun prv = c ((idx + L - 1) % L) := by
      have h1 : (idx + L - 1) % L < L := Nat.mod_lt _ (by omega)
      exact he_cyc_idx _ h1
    have hfprv_eq : f (e_cyc.toFun prv) = c idx := by
      rw [hprv_e, ← hc_step ((idx + L - 1) % L)]
      have h2 : ((idx + L - 1) % L + 1) % L = idx := by
        rcases hL with hL3 | hL5
        · have hL3' : L = 3 := hL3; simp only [hL3'] at hidx ⊢; omega
        · have hL5' : L = 5 := hL5; simp only [hL5'] at hidx ⊢; omega
      rw [← hc_mod ((idx + L - 1) % L + 1), h2]
    have hu_mem := (mem_uBaseList m t ht1 (c idx)).mp (hmem_it idx)
    have hprv_mem := (mem_uBaseList m t ht1 (e_cyc.toFun prv)).mp
      (by rw [hprv_e]; exact hmem_it _)
    have hprv_prop := hf_prop (e_cyc.toFun prv) hprv_mem.1 hprv_mem.2
    rw [hfprv_eq] at hprv_prop
    refine ⟨?_, ?_, ?_⟩
    · rw [hP'_eq, hu_e, hnxt_e]
      exact (hf_prop (c idx) hu_mem.1 hu_mem.2).2.2.2.2.1
    · rw [hP'_eq, hu_e]
      apply Classical.byContradiction
      intro hne1
      change ¬ P0.rank (c idx) (e_cyc.toFun prv) = 1 at hne1
      have hge2 : 2 ≤ P0.rank (f (e_cyc.toFun prv)) (e_cyc.toFun prv) := by
        rw [hfprv_eq]
        have hpos := (P0.valid.2.1 (c idx) (e_cyc.toFun prv) hprv_prop.2.2.1.symm).1
        omega
      let rest : List (Fin (2 * m)) :=
        (List.range (L - 1)).map (fun s => c ((idx + s) % L))
      have hrest_inj_aux : ∀ s1 s2 : Nat, s1 < L - 1 → s2 < L - 1 →
          c ((idx + s1) % L) = c ((idx + s2) % L) → s1 = s2 := by
        intro s1 s2 hs1 hs2 heq
        have hm1 : (idx + s1) % L < L := Nat.mod_lt _ (by omega)
        have hm2 : (idx + s2) % L < L := Nat.mod_lt _ (by omega)
        have hmod_eq : (idx + s1) % L = (idx + s2) % L := by
          apply Classical.byContradiction; intro hne
          exact hc_cycle_L.1 _ _ hm1 hm2 hne heq
        rcases hL with hL3 | hL5
        · have hL3' : L = 3 := hL3; simp only [hL3'] at hs1 hs2 hmod_eq; omega
        · have hL5' : L = 5 := hL5; simp only [hL5'] at hs1 hs2 hmod_eq; omega
      have hrest_nd : rest.Nodup := by
        apply nodup_map_inj_on _ List.nodup_range
        intro s1 hs1 s2 hs2 heq
        rw [List.mem_range] at hs1 hs2
        exact hrest_inj_aux s1 s2 hs1 hs2 heq
      have hrest_ev : rest.length % 2 = 0 := by
        simp only [rest, List.length_map, List.length_range]
        rcases hL with hL3 | hL5 <;> omega
      have hrest_mem : ∀ x : Fin (2 * m), x ∈ rest ↔
          2 * t ≤ x.val ∧ x.val < 2 * m - 1 ∧ x ≠ e_cyc.toFun prv := by
        intro x
        constructor
        · intro hx
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
          rw [List.mem_range] at hs
          have hxm := (mem_uBaseList m t ht1 _).mp (hmem_it ((idx + s) % L))
          refine ⟨hxm.1, hxm.2, fun heq => ?_⟩
          rw [hprv_e] at heq
          have hm1 : (idx + s) % L < L := Nat.mod_lt _ (by omega)
          have hm2 : (idx + L - 1) % L < L := Nat.mod_lt _ (by omega)
          have hmeq : (idx + s) % L = (idx + L - 1) % L := by
            apply Classical.byContradiction; intro hne
            exact hc_cycle_L.1 _ _ hm1 hm2 hne heq
          rcases hL with hL3 | hL5
          · have hL3' : L = 3 := hL3; simp only [hL3'] at hs hidx hmeq; omega
          · have hL5' : L = 5 := hL5; simp only [hL5'] at hs hidx hmeq; omega
        · intro ⟨hx1, hx2, hxne⟩
          have heq_pos : e_cyc.toFun (e_cyc.invFun x) = x := e_cyc.right_inv x
          let px := e_cyc.invFun x
          change e_cyc.toFun px = x at heq_pos
          have hpx_ge : 2 * t ≤ px.val := by
            apply Classical.byContradiction; intro hlt
            have := he_V1_lt px (by omega)
            rw [heq_pos] at this; omega
          have hpx_lt : px.val < 2 * m - 1 := by
            apply Classical.byContradiction; intro hge
            have hpxz : px = z0 := Fin.ext (by simp [z0]; omega)
            rw [hpxz, he_z] at heq_pos
            rw [← heq_pos] at hx2; simp [z0] at hx2
          have hpx_sub : px.val - 2 * t < L := by omega
          have hpx_eq : x = c (px.val - 2 * t) := by
            have h1 : px = ⟨2 * t + (px.val - 2 * t), by omega⟩ := Fin.ext (by simp; omega)
            calc x = e_cyc.toFun px := heq_pos.symm
              _ = e_cyc.toFun ⟨2 * t + (px.val - 2 * t), by omega⟩ := congrArg e_cyc.toFun h1
              _ = c (px.val - 2 * t) := he_cyc_idx _ hpx_sub
          let jx := px.val - 2 * t
          have hpx_eq' : x = c jx := hpx_eq
          have hjx_ne : jx ≠ (idx + L - 1) % L := fun heq => by
            apply hxne; rw [hpx_eq', hprv_e]; exact congrArg c heq
          have hs_ex : ∃ s < L - 1, (idx + s) % L = jx := by
            rcases hL with hL3 | hL5
            · have hL3' : L = 3 := hL3
              simp only [hL3'] at hidx hpx_sub hjx_ne ⊢
              exact ⟨(jx + 3 - idx) % 3, by omega, by omega⟩
            · have hL5' : L = 5 := hL5
              simp only [hL5'] at hidx hpx_sub hjx_ne ⊢
              exact ⟨(jx + 5 - idx) % 5, by omega, by omega⟩
          obtain ⟨s, hs, hs_eq⟩ := hs_ex
          rw [hpx_eq', ← hs_eq]
          exact List.mem_map_of_mem (List.mem_range.mpr hs)
      have hrest_match : ∀ v ∈ rest,
          let M_rest := matchingOfList rest hrest_nd hrest_ev
          P0.rank v (M_rest.partner v) ≤ m - 1 ∨ M_rest.partner v = f v := by
        intro v hv
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
        rw [List.mem_range] at hs
        have h_pair_step : ∀ (k : Nat) (hk : 2 * k + 1 < L - 1),
            (matchingOfList rest hrest_nd hrest_ev).partner (c ((idx + 2 * k) % L)) =
              c ((idx + (2 * k + 1)) % L) ∧
            (matchingOfList rest hrest_nd hrest_ev).partner (c ((idx + (2 * k + 1)) % L)) =
              c ((idx + 2 * k) % L) := by
          intro k hk
          rcases hL with hL3 | hL5
          · have hk0 : k = 0 := by omega
            subst hk0
            have hL3' : L = 3 := hL3
            have hrange2 : List.range (L - 1) = [0, 1] := by rw [hL3']; rfl
            have hrest_eq : rest = [c (idx % L), c ((idx + 1) % L)] := by
              dsimp only [rest]; rw [hrange2]; simp [Nat.add_zero]
            have hnd2 : [c (idx % L), c ((idx + 1) % L)].Nodup := by
              rw [← hrest_eq]; exact hrest_nd
            have hev2 : [c (idx % L), c ((idx + 1) % L)].length % 2 = 0 := by simp
            have hmp := matchingOfList_head_pair (c (idx % L)) (c ((idx + 1) % L)) [] hnd2 hev2
            simpa [hrest_eq] using hmp
          · have hk01 : k = 0 ∨ k = 1 := by omega
            have hL5' : L = 5 := hL5
            have hrange4 : List.range (L - 1) = [0, 1, 2, 3] := by rw [hL5']; rfl
            have hrest_eq : rest = [c (idx % L), c ((idx + 1) % L), c ((idx + 2) % L), c ((idx + 3) % L)] := by
              dsimp only [rest]; rw [hrange4]; simp [Nat.add_zero]
            have hnd4 : [c (idx % L), c ((idx + 1) % L), c ((idx + 2) % L), c ((idx + 3) % L)].Nodup := by
              rw [← hrest_eq]; exact hrest_nd
            have hev4 : [c (idx % L), c ((idx + 1) % L), c ((idx + 2) % L), c ((idx + 3) % L)].length % 2 = 0 := by simp
            rcases hk01 with rfl | rfl
            · have hmp := matchingOfList_head_pair (c (idx % L)) (c ((idx + 1) % L))
                [c ((idx + 2) % L), c ((idx + 3) % L)] hnd4 hev4
              simpa [hrest_eq] using hmp
            · have hmp := matchingOfList_pair2 (c (idx % L)) (c ((idx + 1) % L))
                (c ((idx + 2) % L)) (c ((idx + 3) % L)) [] hnd4 hev4
              simpa [hrest_eq] using hmp
        by_cases hev_s : s % 2 = 0
        · right
          have hk : 2 * (s / 2) + 1 < L - 1 := by rcases hL with hL3 | hL5 <;> omega
          have hpair := (h_pair_step (s / 2) hk).1
          have hse : 2 * (s / 2) = s := by omega
          rw [hse] at hpair
          calc (matchingOfList rest hrest_nd hrest_ev).partner (c ((idx + s) % L))
              = c ((idx + (s + 1)) % L) := hpair
            _ = c (idx + (s + 1)) := hc_mod _
            _ = c ((idx + s) + 1) := congrArg c (Nat.add_assoc idx s 1).symm
            _ = f (c (idx + s)) := hc_step _
            _ = f (c ((idx + s) % L)) := by rw [← hc_mod _]
        · left
          have hk : 2 * (s / 2) + 1 < L - 1 := by rcases hL with hL3 | hL5 <;> omega
          have hpair := (h_pair_step (s / 2) hk).2
          have hse : 2 * (s / 2) + 1 = s := by omega
          have hse_m1 : 2 * (s / 2) = s - 1 := by omega
          rw [hse, hse_m1] at hpair
          rw [hpair]
          have hmem_p := (mem_uBaseList m t ht1 (c (idx + (s - 1)))).mp (hmem_it _)
          have hfp := (hf_prop (c (idx + (s - 1))) hmem_p.1 hmem_p.2).2.2.2.2.2.1
          have hstep1 : f (c (idx + (s - 1))) = c (idx + s) := by
            rw [← hc_step (idx + (s - 1))]
            congr 1; omega
          rw [hstep1] at hfp
          rw [hc_mod (idx + s), hc_mod (idx + (s - 1))]
          exact hfp
      exact hno0 (even_rank1_forcing hm ht_ub P0 hM1 hUH hIb f
        (fun x hx1 hx2 => let hc := hf_prop x hx1 hx2; ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2⟩)
        hf_surj (e_cyc.toFun prv) hprv_mem.1 hprv_mem.2 hge2 rest hrest_nd hrest_ev hrest_mem hrest_match)
    · intro w hw1 hw2 hwu hwprv hle
      rw [hP'_eq, hu_e] at hle
      have hw' := he_U0_mem w hw1 hw2
      have hne1 : e_cyc.toFun w ≠ e_cyc.toFun prv := fun h => hwprv (e_cyc.injective h)
      have hne2 : e_cyc.toFun w ≠ c idx := fun h => by
        rw [← hu_e] at h
        exact hwu (e_cyc.injective h)
      have hge := hprv_prop.2.2.2.2.2.2 (e_cyc.toFun w) hw'.1 hw'.2 hne1 hne2
      exact Nat.not_lt.mpr (Nat.le_trans hge hle) (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm) Nat.zero_lt_one)
  · have he_z' : e_cyc.toFun ⟨2 * m - 1, by omega⟩ = z0 := he_z
    intro i hi
    rw [hP'_eq, hP'_eq, he_z', he_v1 (2 * i) (by omega), he_v1 (2 * i + 1) (by omega)]
    exact hsb1 i hi
  · have he_z' : e_cyc.toFun ⟨2 * m - 1, by omega⟩ = z0 := he_z
    intro i hi
    rw [hP'_eq, hP'_eq, he_z', he_v1 (2 * i) (by omega), he_v1 (2 * i + 2) (by omega)]
    exact hsb2 i hi
  · have he_z' : e_cyc.toFun ⟨2 * m - 1, by omega⟩ = z0 := he_z
    intro u_val hu_gt hu_lt
    rw [hP'_eq, hP'_eq, he_z']
    have h0 : e_cyc.toFun ⟨2 * t, by omega⟩ = u0 := by
      have hu0_eq : (⟨2 * t, by omega⟩ : Fin (2 * m)) = ⟨2 * t + 0, by omega⟩ := Fin.ext (by simp)
      rw [hu0_eq]
      exact he_cyc_idx 0 (by rcases hL with h | h <;> omega)
    have h1 := he_U0_mem ⟨u_val, by omega⟩ (by simp; omega) (by simp; omega)
    have hne : e_cyc.toFun ⟨u_val, by omega⟩ ≠ u0 := fun h => by
      rw [← h0] at h
      have := congrArg Fin.val (e_cyc.injective h)
      simp at this
      omega
    rw [h0]
    have hlt_val : 2 * t < (e_cyc.toFun ⟨u_val, by omega⟩).val := by
      have : (e_cyc.toFun ⟨u_val, by omega⟩).val ≠ 2 * t := fun h =>
        hne (Fin.ext (by simp [u0]; exact h))
      have := h1.1
      omega
    have h_chain : ∀ d : Nat, (hbd : 2 * t + 1 + d < 2 * m - 1) →
        P0.rank z0 ⟨2 * t, by omega⟩ < P0.rank z0 ⟨2 * t + 1 + d, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro hbd
        simpa using hsb3 (2 * t) (by omega) hbd
      | succ d' ih =>
        intro hbd
        have hstep := hsb3 (2 * t + 1 + d') (by omega) hbd
        have ih' := ih (by omega)
        exact Nat.lt_trans ih' hstep
    have hfin_eq : (⟨2 * t + 1 + ((e_cyc.toFun ⟨u_val, by omega⟩).val - (2 * t + 1)), by omega⟩ : Fin (2 * m)) =
        e_cyc.toFun ⟨u_val, by omega⟩ := Fin.ext (by simp; omega)
    exact Nat.lt_of_lt_of_eq (h_chain ((e_cyc.toFun ⟨u_val, by omega⟩).val - (2 * t + 1)) (by omega))
      (congrArg (P0.rank z0) hfin_eq)

end StableRoommates
