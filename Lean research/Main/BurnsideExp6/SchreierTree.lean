/-
  SchreierTree.lean - Unconditional Schreier spanning-tree transversal,
  rank bound `1 + (m - 1) * n`, unconditional metabelian Exp6 finiteness,
  unconditional Hall (1958) G^2/G^3 bounds, and the maximal normal
  2-subgroup `O2(G)` in pure Lean 4.37.0.
  (No Mathlib, zero sorry, zero native_decide, zero custom axioms.)
-/
import CoreGroup
import Exp2
import Exp3
import Exp3Bm3
import Exp6
import Schreier
import ExtFinite
import Quotient
import Exp6HallRed
import Exp6HallLemmas

namespace BurnsideExp6
open BurnsideFiniteness

/-! ## Pigeonhole / Nodup helpers for finite lists -/
section ListHelpers

/-- If every element of a `Nodup` list `T` maps to a distinct element of `qList`,
    then `T.length ≤ qList.length`. -/
theorem nodup_map_length_le {α : Type u} {β : Type v} [DecidableEq β]
    (f : α → β) (T : List α) (qList : List β)
    (hnd : T.Nodup)
    (hinj : ∀ {a b : α}, a ∈ T → b ∈ T → f a = f b → a = b)
    (hsub : ∀ a ∈ T, f a ∈ qList) :
    T.length ≤ qList.length := by
  have hmap_nd : (T.map f).Nodup := by
    induction T with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      have ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
      apply List.nodup_cons.mpr
      refine ⟨?_, ih has_nd (fun hx hy heq => hinj (List.Mem.tail _ hx) (List.Mem.tail _ hy) heq)
        (fun x hx => hsub x (List.Mem.tail _ hx))⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
      have heq : b = a := hinj (List.Mem.tail _ hb) (List.Mem.head _) hfb
      rw [heq] at hb
      exact ha_not hb
  have hmap_sub : ∀ b ∈ T.map f, b ∈ qList := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact hsub a ha
  have hle : ∀ (l₁ l₂ : List β), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
    intro l₁
    induction l₁ with
    | nil =>
      intro _ _ _
      exact Nat.zero_le _
    | cons x xs ih =>
      intro l₂ hnd' hsub'
      have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd'
      have hx_in : x ∈ l₂ := hsub' x (List.Mem.head _)
      have hxs_in_erase : ∀ y ∈ xs, y ∈ l₂.erase x := by
        intro y hy
        have hne : y ≠ x := fun heq => hx_not (heq ▸ hy)
        exact List.mem_erase_of_ne hne |>.mpr (hsub' y (List.Mem.tail _ hy))
      have hlen_xs : xs.length ≤ (l₂.erase x).length := ih (l₂.erase x) hxs_nd hxs_in_erase
      have hlen_er : (l₂.erase x).length + 1 = l₂.length := by
        have := List.length_erase_of_mem hx_in
        have hpos : 0 < l₂.length := List.length_pos_of_mem hx_in
        omega
      simp only [List.length_cons]
      omega
  have hres := hle (T.map f) qList hmap_nd hmap_sub
  rw [List.length_map] at hres
  exact hres

/-- A finite injective map `f : T → T` on a `Nodup` list `T` is surjective onto `T`. -/
theorem nodup_inj_surj {α : Type u} [DecidableEq α] (f : α → α) (T : List α)
    (hnd : T.Nodup)
    (hclosed : ∀ a ∈ T, f a ∈ T)
    (hinj : ∀ {a b : α}, a ∈ T → b ∈ T → f a = f b → a = b) :
    ∀ b ∈ T, ∃ a ∈ T, f a = b := by
  intro b hb
  apply Classical.byContradiction
  intro hnot
  have hsub : ∀ a ∈ T, f a ∈ T.erase b := by
    intro a ha
    have hne : f a ≠ b := fun heq => hnot ⟨a, ha, heq⟩
    exact (List.mem_erase_of_ne hne).mpr (hclosed a ha)
  have hle : T.length ≤ (T.erase b).length := nodup_map_length_le f T (T.erase b) hnd hinj hsub
  have hlen_er : (T.erase b).length = T.length - 1 := List.length_erase_of_mem hb
  have hpos : 0 < T.length := List.length_pos_of_mem hb
  omega

/-- Counting elements of a `Nodup` list satisfying a predicate gives a lower bound
    on the filter length. -/
theorem filter_length_ge_of_nodup_subset {α : Type u} (p : α → Bool)
    (l₁ l₂ : List α) (hnd : l₁.Nodup)
    (hsub : ∀ x ∈ l₁, x ∈ l₂)
    (hp : ∀ x ∈ l₁, p x = true) :
    l₁.length ≤ (l₂.filter p).length := by
  classical
  have hsub_filt : ∀ x ∈ l₁, x ∈ l₂.filter p := fun x hx =>
    List.mem_filter.mpr ⟨hsub x hx, hp x hx⟩
  have hle : ∀ (a b : List α), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
    intro a
    induction a with
    | nil => intros; exact Nat.zero_le _
    | cons x xs ih =>
      intro b hnd' hs'
      have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd'
      have hx_in : x ∈ b := hs' x (List.Mem.head _)
      have hxs_in : ∀ y ∈ xs, y ∈ b.erase x := by
        intro y hy
        have hne : y ≠ x := fun heq => hx_not (by rwa [← heq])
        exact (List.mem_erase_of_ne hne).mpr (hs' y (List.Mem.tail _ hy))
      have h1 := ih (b.erase x) hxs_nd hxs_in
      have h2 := List.length_erase_of_mem hx_in
      have h3 : 0 < b.length := List.length_pos_of_mem hx_in
      simp only [List.length_cons]
      omega
  exact hle l₁ (l₂.filter p) hnd hsub_filt

/-- Counting trivial Schreier generators via a parent-edge map on `T.erase 1`. -/
theorem ne_of_mem_erase_nodup {α : Type u} [DecidableEq α] {x y : α} {l : List α}
    (hnd : l.Nodup) (hy : y ∈ l.erase x) : y ≠ x := by
  induction l with
  | nil => simp at hy
  | cons a as ih =>
    have ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
    rw [List.erase_cons] at hy
    by_cases hax : a == x
    · simp only [hax, ite_true] at hy
      have hax' : a = x := eq_of_beq hax
      subst hax'
      intro heq
      rw [heq] at hy
      exact ha_not hy
    · simp only [hax] at hy
      cases hy with
      | head => exact fun heq => hax (beq_iff_eq.mpr heq)
      | tail _ h => exact ih has_nd h

theorem count_ones_ge_of_parents {α : Type u} (f : α → Nat)
    (parents : List α) (l : List α) (hnd : parents.Nodup)
    (hsub : ∀ x ∈ parents, x ∈ l)
    (hval : ∀ x ∈ parents, f x = 1) :
    parents.length ≤ (l.filter (fun x => decide (f x = 1))).length :=
  filter_length_ge_of_nodup_subset (fun x => decide (f x = 1)) parents l hnd hsub
    (fun x hx => by simp [hval x hx])

end ListHelpers

/-! ## Unconditional Schreier Spanning-Tree Construction -/
section SchreierTreeConstruction
variable {G : Type u} [MyGroup G]

/-- State of the spanning-tree transversal construction for `H ≤ G` with generators `gens`. -/
structure TreeState (H : Subgrp G) (gens : List G) where
  reps : List G
  one_mem : (1 : G) ∈ reps
  nodup : reps.Nodup
  distinct : ∀ {t₁ t₂ : G}, t₁ ∈ reps → t₂ ∈ reps → H.carrier (t₁ * t₂⁻¹) → t₁ = t₂
  parent : ∀ t ∈ reps, t ≠ 1 → ∃ t' ∈ reps, ∃ s ∈ gens, t' * s = t

/-- Starting state `[1]`. -/
def TreeState.init (H : Subgrp G) (gens : List G) : TreeState H gens where
  reps := [1]
  one_mem := List.Mem.head _
  nodup := List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  distinct := by
    intro t₁ t₂ h1 h2 _
    have ht1 : t₁ = 1 := by cases h1 with | head => rfl | tail _ h => cases h
    have ht2 : t₂ = 1 := by cases h2 with | head => rfl | tail _ h => cases h
    rw [ht1, ht2]
  parent := by
    intro t ht hne
    have : t = 1 := by cases ht with | head => rfl | tail _ h => cases h
    exact False.elim (hne this)

/-- Extending a `TreeState` by `t' * s` where `t' ∈ T`, `s ∈ gens`, and `t' * s` represents
    a coset not yet in `T`. -/
def TreeState.step {H : Subgrp G} {gens : List G} (st : TreeState H gens)
    (t' s : G) (ht' : t' ∈ st.reps) (hs : s ∈ gens)
    (hnew : ∀ t ∈ st.reps, ¬ H.carrier ((t' * s) * t⁻¹)) :
    TreeState H gens where
  reps := (t' * s) :: st.reps
  one_mem := List.Mem.tail _ st.one_mem
  nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, st.nodup⟩
    intro hmem
    exact hnew (t' * s) hmem (by rw [mul_right_inv]; exact H.one_mem)
  distinct := by
    intro a b ha hb hcos
    cases ha with
    | head =>
      cases hb with
      | head => rfl
      | tail _ hb' => exact False.elim (hnew b hb' hcos)
    | tail _ ha' =>
      cases hb with
      | head =>
        have hinv := H.inv_mem hcos
        rw [mul_inv_rev, inv_inv] at hinv
        exact False.elim (hnew a ha' hinv)
      | tail _ hb' => exact st.distinct ha' hb' hcos
  parent := by
    intro t ht hne
    cases ht with
    | head => exact ⟨t', List.Mem.tail _ ht', s, hs, rfl⟩
    | tail _ ht' =>
      rcases st.parent t ht' hne with ⟨p, hp, s', hs', heq⟩
      exact ⟨p, List.Mem.tail _ hp, s', hs', heq⟩

/-- Helper: every `TreeState` has `reps.length ≤ qList.length` when `qList` covers `G / H`. -/
theorem TreeState.length_le {H : Subgrp G} {gens : List G} (st : TreeState H gens)
    (qList : List G) (hq : ∀ g : G, ∃ q ∈ qList, H.carrier (g * q⁻¹)) :
    st.reps.length ≤ qList.length := by
  classical
  let f : G → G := fun g => Classical.choose (hq g)
  have hf_mem : ∀ g ∈ st.reps, f g ∈ qList := fun g _ => (Classical.choose_spec (hq g)).1
  have hf_inj : ∀ {a b : G}, a ∈ st.reps → b ∈ st.reps → f a = f b → a = b := by
    intro a b ha hb hfab
    have h1 : H.carrier (a * (f a)⁻¹) := (Classical.choose_spec (hq a)).2
    have h2 : H.carrier (b * (f b)⁻¹) := (Classical.choose_spec (hq b)).2
    rw [← hfab] at h2
    have h2i : H.carrier (f a * b⁻¹) := by
      have := H.inv_mem h2
      rw [mul_inv_rev, inv_inv] at this
      exact this
    have hprod : H.carrier ((a * (f a)⁻¹) * (f a * b⁻¹)) := H.mul_mem h1 h2i
    have heq : (a * (f a)⁻¹) * (f a * b⁻¹) = a * b⁻¹ := by
      simp only [mul_assoc]
      rw [← mul_assoc (f a)⁻¹ (f a) b⁻¹, mul_left_inv, one_mul]
    rw [heq] at hprod
    exact st.distinct ha hb hprod
  exact nodup_map_length_le f st.reps qList st.nodup hf_inj hf_mem

/-- Stronger terminating `growTree` proved by well-founded recursion on `qList.length - st.reps.length`. -/
theorem exists_closed_tree {H : Subgrp G} {gens : List G}
    (qList : List G) (hq : ∀ g : G, ∃ q ∈ qList, H.carrier (g * q⁻¹)) :
    ∃ st : TreeState H gens,
      ∀ t' ∈ st.reps, ∀ s ∈ gens, ∃ t ∈ st.reps, H.carrier ((t' * s) * t⁻¹) := by
  classical
  have aux : ∀ (k : Nat) (st : TreeState H gens),
      qList.length - st.reps.length ≤ k →
      ∃ st' : TreeState H gens,
        ∀ t' ∈ st'.reps, ∀ s ∈ gens, ∃ t ∈ st'.reps, H.carrier ((t' * s) * t⁻¹) := by
    intro k
    induction k with
    | zero =>
      intro st hk
      refine ⟨st, ?_⟩
      intro t' ht' s hs
      apply Classical.byContradiction
      intro hno
      have hnew : ∀ t ∈ st.reps, ¬ H.carrier ((t' * s) * t⁻¹) :=
        fun t ht hcos => hno ⟨t, ht, hcos⟩
      let st1 := st.step t' s ht' hs hnew
      have hle : st1.reps.length ≤ qList.length := st1.length_le qList hq
      have hgt : st1.reps.length = st.reps.length + 1 := rfl
      omega
    | succ k ih =>
      intro st hk
      by_cases h : ∃ t' ∈ st.reps, ∃ s ∈ gens, ∀ t ∈ st.reps, ¬ H.carrier ((t' * s) * t⁻¹)
      · rcases h with ⟨t', ht', s, hs, hnew⟩
        let st1 := st.step t' s ht' hs hnew
        have hle1 : st1.reps.length ≤ qList.length := st1.length_le qList hq
        have hgt : st1.reps.length = st.reps.length + 1 := rfl
        exact ih st1 (by omega)
      · refine ⟨st, ?_⟩
        intro t' ht' s hs
        apply Classical.byContradiction
        intro hno
        exact h ⟨t', ht', s, hs, fun t ht hcos => hno ⟨t, ht, hcos⟩⟩
  exact aux qList.length (TreeState.init H gens) (Nat.sub_le _ _)

/-- A closed `TreeState` for `⟨gens⟩ = G` covers **every** coset of `H`, yields a
    `RightTransversal H`, and has at least `reps.length - 1` trivial Schreier generators! -/
theorem schreier_tree_of_finite_cover {H : Subgrp G} (gens : List G)
    (hgen : ∀ g : G, InGen gens g)
    (qList : List G) (hq : ∀ g : G, ∃ q ∈ qList, H.carrier (g * q⁻¹)) :
    ∃ rt : RightTransversal H,
      rt.reps.length ≤ qList.length ∧
      ∀ [DecidableEq G],
        ((schreierGens rt gens).filter (fun x => decide (x = 1))).length ≥ rt.reps.length - 1 := by
  classical
  rcases exists_closed_tree (H := H) (gens := gens) qList hq with ⟨st, hclosed⟩
  -- Pick the unique coset representative in st.reps for any element reachable from st.reps
  let repIn : G → G := fun g =>
    if h : ∃ t ∈ st.reps, H.carrier (g * t⁻¹) then Classical.choose h else 1
  have hrepIn_spec : ∀ {g : G}, (∃ t ∈ st.reps, H.carrier (g * t⁻¹)) →
      repIn g ∈ st.reps ∧ H.carrier (g * (repIn g)⁻¹) := by
    intro g hex
    change (if h : ∃ t ∈ st.reps, H.carrier (g * t⁻¹) then Classical.choose h else 1) ∈ st.reps ∧
      H.carrier (g * (if h : ∃ t ∈ st.reps, H.carrier (g * t⁻¹) then Classical.choose h else 1)⁻¹)
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  -- Closure under right multiplication by s⁻¹ via injectivity on st.reps
  have hclosed_inv : ∀ t' ∈ st.reps, ∀ s ∈ gens, ∃ t ∈ st.reps, H.carrier ((t' * s⁻¹) * t⁻¹) := by
    intro t' ht' s hs
    let f : G → G := fun x => repIn (x * s)
    have hf_closed : ∀ a ∈ st.reps, f a ∈ st.reps := fun a ha =>
      (hrepIn_spec (hclosed a ha s hs)).1
    have hf_inj : ∀ {a b : G}, a ∈ st.reps → b ∈ st.reps → f a = f b → a = b := by
      intro a b ha hb hfab
      have ha_c : H.carrier ((a * s) * (f a)⁻¹) := (hrepIn_spec (hclosed a ha s hs)).2
      have hb_c : H.carrier ((b * s) * (f b)⁻¹) := (hrepIn_spec (hclosed b hb s hs)).2
      rw [← hfab] at hb_c
      have hb_i : H.carrier (f a * (b * s)⁻¹) := by
        have := H.inv_mem hb_c
        rw [mul_inv_rev, inv_inv] at this
        exact this
      have hprod : H.carrier (((a * s) * (f a)⁻¹) * (f a * (b * s)⁻¹)) := H.mul_mem ha_c hb_i
      have heq : ((a * s) * (f a)⁻¹) * (f a * (b * s)⁻¹) = a * b⁻¹ := by
        simp only [mul_inv_rev, mul_assoc]
        rw [← mul_assoc (f a)⁻¹ (f a), mul_left_inv, one_mul]
        rw [← mul_assoc s s⁻¹ b⁻¹, mul_right_inv, one_mul]
      rw [heq] at hprod
      exact st.distinct ha hb hprod
    rcases nodup_inj_surj f st.reps st.nodup hf_closed hf_inj t' ht' with ⟨a, ha, hfa⟩
    have ha_c : H.carrier ((a * s) * (f a)⁻¹) := (hrepIn_spec (hclosed a ha s hs)).2
    rw [hfa] at ha_c
    have hinv := H.inv_mem ha_c
    have heq : ((a * s) * t'⁻¹)⁻¹ = (t' * s⁻¹) * a⁻¹ := by
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [heq] at hinv
    exact ⟨a, ha, hinv⟩
  -- Every g ∈ G has a coset rep in st.reps (induction on InGen gens g)
  have hcov : ∀ g : G, ∃ t ∈ st.reps, H.carrier (g * t⁻¹) := by
    intro g
    have aux : ∀ {x : G}, InGen gens x →
        ∀ t ∈ st.reps, ∃ t' ∈ st.reps, H.carrier ((t * x) * t'⁻¹) := by
      intro x hx
      induction hx with
      | one =>
        intro t ht
        refine ⟨t, ht, ?_⟩
        rw [mul_one, mul_right_inv]
        exact H.one_mem
      | gen hs =>
        intro t ht
        exact hclosed t ht _ hs
      | inv hs =>
        intro t ht
        exact hclosed_inv t ht _ hs
      | mul _ _ ihx ihy =>
        intro t ht
        rcases ihx t ht with ⟨t₁, ht₁, hc1⟩
        rcases ihy t₁ ht₁ with ⟨t₂, ht₂, hc2⟩
        refine ⟨t₂, ht₂, ?_⟩
        have hprod := H.mul_mem hc1 hc2
        have hsimp : ∀ (a b c d : G), (a * b⁻¹) * (b * c * d⁻¹) = (a * c) * d⁻¹ := by
          intro a b c d
          simp only [mul_assoc]
          rw [← mul_assoc b⁻¹ b, mul_left_inv, one_mul]
        rw [hsimp] at hprod
        rw [← mul_assoc]
        exact hprod
    have hstep := aux (hgen g) 1 st.one_mem
    rw [one_mul] at hstep
    exact hstep
  have hrep_mem : ∀ g : G, repIn g ∈ st.reps := fun g => (hrepIn_spec (hcov g)).1
  have hrep_cos : ∀ g : G, H.carrier (g * (repIn g)⁻¹) := fun g => (hrepIn_spec (hcov g)).2
  have hrep_idem : ∀ t : G, t ∈ st.reps → repIn t = t := by
    intro t ht
    exact st.distinct (hrep_mem t) ht (by
      have h1 := H.inv_mem (hrep_cos t)
      rw [mul_inv_rev, inv_inv] at h1
      exact h1)
  have hrep_inv : ∀ g₁ g₂ : G, H.carrier (g₁ * g₂⁻¹) → repIn g₁ = repIn g₂ := by
    intro g₁ g₂ h12
    apply st.distinct (hrep_mem g₁) (hrep_mem g₂)
    have hr1 : H.carrier (repIn g₁ * g₁⁻¹) := by
      have := H.inv_mem (hrep_cos g₁)
      rw [mul_inv_rev, inv_inv] at this
      exact this
    have hr2 : H.carrier (g₂ * (repIn g₂)⁻¹) := hrep_cos g₂
    have hprod : H.carrier ((repIn g₁ * g₁⁻¹) * (g₁ * g₂⁻¹) * (g₂ * (repIn g₂)⁻¹)) :=
      H.mul_mem (H.mul_mem hr1 h12) hr2
    have heq : (repIn g₁ * g₁⁻¹) * (g₁ * g₂⁻¹) * (g₂ * (repIn g₂)⁻¹) =
        repIn g₁ * (repIn g₂)⁻¹ := by
      simp only [mul_assoc]
      rw [← mul_assoc g₁⁻¹ g₁, mul_left_inv, one_mul]
      rw [← mul_assoc g₂⁻¹ g₂, mul_left_inv, one_mul]
    rw [heq] at hprod
    exact hprod
  let rt : RightTransversal H := {
    reps := st.reps
    rep := repIn
    one_mem := st.one_mem
    rep_mem := hrep_mem
    rep_one := hrep_idem 1 st.one_mem
    rep_coset := hrep_cos
    rep_idem := hrep_idem
    rep_inv := hrep_inv
  }
  refine ⟨rt, st.length_le qList hq, ?_⟩
  intro _
  let parentOf : G → G × G := fun t =>
    if h : ∃ t' ∈ st.reps, ∃ s ∈ gens, t' * s = t then
      let t' := Classical.choose h
      let s := Classical.choose (Classical.choose_spec h).2
      (t', s)
    else (1, 1)
  have hparent_spec : ∀ {t : G}, t ∈ st.reps → t ≠ 1 →
      (parentOf t).1 ∈ st.reps ∧ (parentOf t).2 ∈ gens ∧ (parentOf t).1 * (parentOf t).2 = t := by
    intro t ht hne
    have hex : ∃ t' ∈ st.reps, ∃ s ∈ gens, t' * s = t := st.parent t ht hne
    have h1 := Classical.choose_spec hex
    have h2 := Classical.choose_spec h1.2
    have heq : parentOf t = (Classical.choose hex, Classical.choose h1.2) := by
      change (if h : ∃ t' ∈ st.reps, ∃ s ∈ gens, t' * s = t then
        (Classical.choose h, Classical.choose (Classical.choose_spec h).2) else (1, 1)) = _
      simp only [hex, ↓reduceDIte]
    rw [heq]
    exact ⟨h1.1, h2.1, h2.2⟩
  let nonOne := st.reps.erase 1
  have hnonOne_len : nonOne.length = st.reps.length - 1 := List.length_erase_of_mem st.one_mem
  have hnonOne_nd : nonOne.Nodup := st.nodup.erase 1
  let edgeList : List (G × G) := nonOne.map parentOf
  have hedge_nd : edgeList.Nodup := by
    have hinj : ∀ {a b : G}, a ∈ nonOne → b ∈ nonOne → parentOf a = parentOf b → a = b := by
      intro a b ha hb hpeq
      have ha_ne : a ≠ 1 := ne_of_mem_erase_nodup st.nodup ha
      have hb_ne : b ≠ 1 := ne_of_mem_erase_nodup st.nodup hb
      have ha_in : a ∈ st.reps := List.mem_of_mem_erase ha
      have hb_in : b ∈ st.reps := List.mem_of_mem_erase hb
      have hpa := (hparent_spec ha_in ha_ne).2.2
      have hpb := (hparent_spec hb_in hb_ne).2.2
      rw [← hpa, ← hpb, hpeq]
    have hmap_nd : ∀ (xs : List G), xs.Nodup → (∀ a ∈ xs, a ∈ nonOne) → (xs.map parentOf).Nodup := by
      intro xs
      induction xs with
      | nil => intros; exact List.nodup_nil
      | cons x xs ih =>
        intro hnd' hsub'
        have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd'
        apply List.nodup_cons.mpr
        refine ⟨?_, ih hxs_nd (fun y hy => hsub' y (List.Mem.tail _ hy))⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨y, hy, hpy⟩
        have heq := hinj (hsub' y (List.Mem.tail _ hy)) (hsub' x (List.Mem.head _)) hpy
        rw [heq] at hy
        exact hx_not hy
    exact hmap_nd nonOne hnonOne_nd (fun _ h => h)
  let allEdges : List (G × G) := st.reps.flatMap fun t' => gens.map fun s => (t', s)
  have hedge_sub : ∀ e ∈ edgeList, e ∈ allEdges := by
    intro e he
    rcases List.mem_map.mp he with ⟨t, ht, rfl⟩
    have ht_ne : t ≠ 1 := ne_of_mem_erase_nodup st.nodup ht
    have ht_in : t ∈ st.reps := List.mem_of_mem_erase ht
    have hp := hparent_spec ht_in ht_ne
    exact List.mem_flatMap.mpr ⟨(parentOf t).1, hp.1, List.mem_map.mpr ⟨(parentOf t).2, hp.2.1, rfl⟩⟩
  have hedge_one : ∀ e ∈ edgeList, schreierGen rt e.1 e.2 = 1 := by
    intro e he
    rcases List.mem_map.mp he with ⟨t, ht, rfl⟩
    have ht_ne : t ≠ 1 := ne_of_mem_erase_nodup st.nodup ht
    have ht_in : t ∈ st.reps := List.mem_of_mem_erase ht
    have hp := hparent_spec ht_in ht_ne
    unfold schreierGen
    change (parentOf t).1 * (parentOf t).2 * (repIn ((parentOf t).1 * (parentOf t).2))⁻¹ = 1
    rw [hp.2.2, hrep_idem t ht_in, mul_right_inv]
  have hcnt : edgeList.length ≤
      (allEdges.filter (fun e => decide (schreierGen rt e.1 e.2 = 1))).length :=
    filter_length_ge_of_nodup_subset (fun e => decide (schreierGen rt e.1 e.2 = 1))
      edgeList allEdges hedge_nd hedge_sub (fun e he => by simp [hedge_one e he])
  have hmap_filt : (schreierGens rt gens).filter (fun x => decide (x = 1)) =
      (allEdges.filter (fun e => decide (schreierGen rt e.1 e.2 = 1))).map
        (fun e => schreierGen rt e.1 e.2) := by
    have hsg : ∀ (rs : List G),
        rs.flatMap (fun t => gens.map fun s => schreierGen rt t s) =
        (rs.flatMap fun t' => gens.map fun s => (t', s)).map (fun e => schreierGen rt e.1 e.2) := by
      intro rs
      induction rs with
      | nil => simp
      | cons a as ih =>
        simp [List.flatMap_cons, List.map_append, List.map_map, ih]
    change (st.reps.flatMap (fun t => gens.map fun s => schreierGen rt t s)).filter
        (fun x => decide (x = 1)) = _
    rw [hsg st.reps, List.filter_map]
    rfl
  calc st.reps.length - 1
      = nonOne.length := hnonOne_len.symm
    _ = edgeList.length := (List.length_map _).symm
    _ ≤ (allEdges.filter (fun e => decide (schreierGen rt e.1 e.2 = 1))).length := hcnt
    _ = ((allEdges.filter (fun e => decide (schreierGen rt e.1 e.2 = 1))).map
          (fun e => schreierGen rt e.1 e.2)).length := (List.length_map _).symm
    _ = ((schreierGens rt gens).filter (fun x => decide (x = 1))).length := by rw [← hmap_filt]

/-- **Unconditional Schreier Rank Bound**:
    For ANY `m`-generated group `G` (`m ≥ 1`) and ANY subgroup `H` with a finite
    right-coset cover `qList` of length `N`, `H` is generated by a finite list `S`
    of length at most `1 + (m - 1) * N`! -/
theorem schreier_rank_bound_unconditional {H : Subgrp G} (gens : List G)
    (hm : gens.length ≥ 1) (hgen : ∀ g : G, InGen gens g)
    (qList : List G) (hq : ∀ g : G, ∃ q ∈ qList, H.carrier (g * q⁻¹)) :
    ∃ S : List G,
      S.length ≤ 1 + (gens.length - 1) * qList.length ∧
      (∀ x ∈ S, H.carrier x) ∧
      (∀ h : G, H.carrier h → InGen gens h → InGen S h) := by
  classical
  rcases schreier_tree_of_finite_cover gens hgen qList hq with ⟨rt, hrt_le, htree⟩
  have hn : rt.reps.length ≥ 1 := List.length_pos_of_mem rt.one_mem
  rcases schreier_rank_bound rt gens hm hn htree with ⟨S, hSlen, hSsub, hSgen⟩
  refine ⟨S, ?_, hSsub, hSgen⟩
  calc S.length
      ≤ 1 + (gens.length - 1) * rt.reps.length := hSlen
    _ ≤ 1 + (gens.length - 1) * qList.length :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hrt_le) 1

end SchreierTreeConstruction

/-! ## Unconditional Metabelian Exp6 Finiteness & Unconditional Hall `G^2`/`G^3` Bounds -/
section UnconditionalBounds
variable {G : Type u} [Exp6Group G]

attribute [local instance] quotMyGroup quotDerived_exp6Group

/-- **Unconditional Metabelian Exponent-6 Finiteness**:
    Every `m`-generated (`m ≥ 1`) metabelian exponent-6 group `G` is unconditionally
    finite with explicit order bound `≤ 6 ^ (1 + (m - 1) * 6 ^ m) * 6 ^ m`! -/
theorem exp6_metabelian_finite
    (gens : List G) (hm : gens.length ≥ 1) (hgen : ∀ g : G, InGen gens g)
    (hcomm : ∀ x y : G, (derivedSubgrp G).carrier x → (derivedSubgrp G).carrier y → x * y = y * x) :
    ∃ L : List G,
      L.length ≤ 6 ^ (1 + (gens.length - 1) * 6 ^ gens.length) * 6 ^ gens.length ∧
      ∀ g : G, g ∈ L := by
  let qgens := gens.map (mkQuot (derivedSubgrp G))
  rcases exp6_abelian_finite_bound quotDerived_comm qgens with ⟨qList, hqLen, hqMem⟩
  have hqAll : ∀ q : QuotGroup (derivedSubgrp G), q ∈ qList :=
    fun q => hqMem q (quot_gen_of_gen (derivedSubgrp G) gens hgen q)
  let rtQ := rightTransversalOfQuotCover (derivedSubgrp G) qList (hqAll 1) hqAll
  have hqCov : ∀ g : G, ∃ q ∈ rtQ.reps, (derivedSubgrp G).carrier (g * q⁻¹) :=
    fun g => ⟨rtQ.rep g, rtQ.rep_mem g, rtQ.rep_coset g⟩
  rcases schreier_rank_bound_unconditional gens hm hgen rtQ.reps hqCov with
    ⟨cgens, hclen, hcsub, hcgen⟩
  have hcle : cgens.length ≤ 1 + (gens.length - 1) * 6 ^ gens.length := by
    rw [rightTransversalOfQuotCover_length, hqLen] at hclen
    simp only [qgens, List.length_map] at hclen
    exact hclen
  rcases exp6_metabelian_finite_of_comm_fgen gens hgen hcomm cgens hcsub
      (fun x hx => hcgen x hx (hgen x)) with ⟨L, hLlen, hLmem⟩
  refine ⟨L, ?_, hLmem⟩
  rw [hLlen]
  exact Nat.mul_le_mul_right _ (pow_le_pow_of_le 6 (by omega) hcle)

/-- **Unconditional Hall (1958) Bound for `G^2` of Exponent 3**
    (spanning-tree hypothesis completely discharged!). -/
theorem exp6_hall_order_of_G2_exp3_uncond
    (gens : List G) (hm : gens.length ≥ 1) (hgen : ∀ g : G, InGen gens g)
    (hcb : ∀ x : G, (G2 G).carrier x → gpow x 3 = 1) :
    ∃ L : List G,
      L.length ≤ 3 ^ (hallExp3 gens.length) * 2 ^ gens.length ∧
      ∀ g : G, g ∈ L := by
  classical
  rcases G_mod_G2_finite_bound gens hgen with ⟨qList, hqLen, h1, hcov⟩
  let rt0 := rightTransversalOfQuotCover (G2 G) qList h1 hcov
  have hqCov : ∀ g : G, ∃ q ∈ rt0.reps, (G2 G).carrier (g * q⁻¹) :=
    fun g => ⟨rt0.rep g, rt0.rep_mem g, rt0.rep_coset g⟩
  rcases schreier_tree_of_finite_cover gens hgen rt0.reps hqCov with ⟨rt, hrt_le, htree⟩
  have hn : rt.reps.length ≥ 1 := List.length_pos_of_mem rt.one_mem
  have hrt_le_2m : rt.reps.length ≤ 2 ^ gens.length := by
    rw [rightTransversalOfQuotCover_length, hqLen] at hrt_le
    exact hrt_le
  rcases schreier_rank_bound rt gens hm hn htree with ⟨S, hSlen, hSsub, hSgen⟩
  have hS_le_b : S.length ≤ hallB gens.length := by
    unfold hallB
    calc S.length
        ≤ 1 + (gens.length - 1) * rt.reps.length := hSlen
      _ ≤ 1 + (gens.length - 1) * 2 ^ gens.length :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hrt_le_2m) 1
  letI : Exp3Group { x : G // (G2 G).carrier x } := subgrpExp3Group (G2 G).toSubgrp hcb
  let sSub : List { x : G // (G2 G).carrier x } :=
    S.attach.map fun p => (⟨p.val, hSsub p.val p.property⟩ : { x : G // (G2 G).carrier x })
  have hsLen : sSub.length = S.length := by
    simp [sSub, List.length_map, List.length_attach]
  let L₂ : List G := (b3Cover sSub).map Subtype.val
  have hL₂_mem : ∀ n : G, (G2 G).carrier n → n ∈ L₂ := by
    intro n hn2
    have hinSub : InGen sSub ⟨n, hn2⟩ :=
      InGen_lift_subgrp (G2 G).toSubgrp S hSsub (hSgen n hn2 (hgen n)) hn2
    rcases InGen_exists_evalGenWord sSub hinSub with ⟨w, hw⟩
    have hmemSub : (⟨n, hn2⟩ : { x : G // (G2 G).carrier x }) ∈ b3Cover sSub := by
      rw [← hw]
      exact B_m_3_finite_bound sSub w
    exact List.mem_map.mpr ⟨⟨n, hn2⟩, hmemSub, rfl⟩
  have hT : ∀ g : G, ∃ t ∈ rt.reps, (G2 G).carrier (g * t⁻¹) :=
    fun g => ⟨rt.rep g, rt.rep_mem g, rt.rep_coset g⟩
  rcases ext_finite_card_bound (N := (G2 G).toSubgrp) hL₂_mem hT with ⟨L, hLlen, hLmem⟩
  refine ⟨L, ?_, hLmem⟩
  rw [hLlen]
  have hL₂_len : L₂.length ≤ 3 ^ (hallExp3 gens.length) := by
    have hlen : L₂.length = 3 ^ (S.length + choose2 S.length + choose3 S.length) := by
      simp only [L₂, List.length_map, b3Cover_length, hsLen]
    rw [hlen, hallExp3_eq_choose]
    apply pow_le_pow_of_le 3 (by omega)
    have h2 := choose2_mono hS_le_b
    have h3 := choose3_mono hS_le_b
    omega
  exact Nat.mul_le_mul hL₂_len hrt_le_2m

/-- **Unconditional Hall (1958) Bound for `G^3` of Exponent 2**
    (spanning-tree hypothesis completely discharged!). -/
theorem exp6_hall_order_of_G3_exp2_uncond
    (gens : List G) (hm : gens.length ≥ 1) (hgen : ∀ g : G, InGen gens g)
    (hsq : ∀ x : G, (G3 G).carrier x → x * x = 1) :
    ∃ L : List G,
      L.length ≤ 2 ^ (hallA gens.length) *
                 3 ^ (gens.length + choose2 gens.length + choose3 gens.length) ∧
      ∀ g : G, g ∈ L := by
  classical
  rcases G_mod_G3_finite_bound gens hgen with ⟨qList, hqLen, h1, hcov⟩
  let rt0 := rightTransversalOfQuotCover (G3 G) qList h1 hcov
  have hqCov : ∀ g : G, ∃ q ∈ rt0.reps, (G3 G).carrier (g * q⁻¹) :=
    fun g => ⟨rt0.rep g, rt0.rep_mem g, rt0.rep_coset g⟩
  rcases schreier_tree_of_finite_cover gens hgen rt0.reps hqCov with ⟨rt, hrt_le, htree⟩
  have hn : rt.reps.length ≥ 1 := List.length_pos_of_mem rt.one_mem
  have hrt_le_3 : rt.reps.length ≤ 3 ^ (gens.length + choose2 gens.length + choose3 gens.length) := by
    rw [rightTransversalOfQuotCover_length, hqLen] at hrt_le
    exact hrt_le
  rcases schreier_rank_bound rt gens hm hn htree with ⟨S, hSlen, hSsub, hSgen⟩
  have hS_le_a : S.length ≤ hallA gens.length := by
    rw [hallA_eq_schreier]
    calc S.length
        ≤ 1 + (gens.length - 1) * rt.reps.length := hSlen
      _ ≤ 1 + (gens.length - 1) * 3 ^ (gens.length + choose2 gens.length + choose3 gens.length) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hrt_le_3) 1
  letI : Exp2Group { x : G // (G3 G).carrier x } := subgrpExp2Group (G3 G).toSubgrp hsq
  let sSub : List { x : G // (G3 G).carrier x } :=
    S.attach.map fun p => (⟨p.val, hSsub p.val p.property⟩ : { x : G // (G3 G).carrier x })
  have hsLen : sSub.length = S.length := by
    simp [sSub, List.length_map, List.length_attach]
  let L₃ : List G := ((allMasks sSub.length).map (evalMask sSub)).map Subtype.val
  have hL₃_mem : ∀ n : G, (G3 G).carrier n → n ∈ L₃ := by
    intro n hn3
    have hinSub : InGen sSub ⟨n, hn3⟩ :=
      InGen_lift_subgrp (G3 G).toSubgrp S hSsub (hSgen n hn3 (hgen n)) hn3
    rcases InGen_exists_evalGenList sSub hinSub with ⟨w, hw⟩
    have hmemSub : (⟨n, hn3⟩ : { x : G // (G3 G).carrier x }) ∈
        (allMasks sSub.length).map (evalMask sSub) := by
      rw [← hw]
      exact exp2_B_m_2_finite_bound sSub w
    exact List.mem_map.mpr ⟨⟨n, hn3⟩, hmemSub, rfl⟩
  have hT : ∀ g : G, ∃ t ∈ rt.reps, (G3 G).carrier (g * t⁻¹) :=
    fun g => ⟨rt.rep g, rt.rep_mem g, rt.rep_coset g⟩
  rcases ext_finite_card_bound (N := (G3 G).toSubgrp) hL₃_mem hT with ⟨L, hLlen, hLmem⟩
  refine ⟨L, ?_, hLmem⟩
  rw [hLlen]
  have hL₃_len : L₃.length ≤ 2 ^ (hallA gens.length) := by
    have hlen : L₃.length = 2 ^ S.length := by
      simp only [L₃, List.length_map, allMasks_length, hsLen]
    rw [hlen]
    exact pow_le_pow_of_le 2 (by omega) hS_le_a
  exact Nat.mul_le_mul hL₃_len hrt_le_3

end UnconditionalBounds

/-! ## Maximal Normal `2`-Subgroup `O2(G)` in Any Exponent-6 Group -/
section O2Core
variable {G : Type u} [Exp6Group G]

/-- Any two normal `2`-subgroups in an `Exp6Group` centralize each other!
    (Because `comm x y ∈ N₁` has order `| 2`, and by `exp6_involution_comm_order3`
    it also has order `| 3`, so `comm x y = 1`.) -/
theorem exp6_normal2_comm_eq_one
    (N₁ N₂ : NormalSubgrp G)
    (h1 : ∀ x : G, N₁.carrier x → x * x = 1)
    (h2 : ∀ x : G, N₂.carrier x → x * x = 1)
    {x y : G} (hx : N₁.carrier x) (hy : N₂.carrier y) :
    x * y = y * x := by
  have hcomm_in_N1 : N₁.carrier (comm x y) := by
    have hconj : N₁.carrier (conj y x⁻¹) := N₁.conj_mem_normal y (N₁.inv_mem hx)
    have hprod : N₁.carrier (x * conj y x⁻¹) := N₁.mul_mem hx hconj
    have heq : x * conj y x⁻¹ = comm x y := by
      unfold conj comm
      simp only [mul_assoc]
    rw [heq] at hprod
    exact hprod
  have hc2 : comm x y * comm x y = 1 := h1 _ hcomm_in_N1
  have hc3 : gpow (comm x y) 3 = 1 := exp6_involution_comm_order3 (h1 _ hx) (h2 _ hy)
  exact mul_comm_of_comm_eq_one (exp6_torsion_inter_trivial hc2 hc3)

/-- The maximal normal `2`-subgroup `O2(G)`: elements belonging to some normal `2`-subgroup. -/
def O2 (G : Type u) [Exp6Group G] : NormalSubgrp G where
  carrier x := ∃ N : NormalSubgrp G, (∀ z : G, N.carrier z → z * z = 1) ∧ N.carrier x
  one_mem := ⟨{
    carrier := fun x => x = 1
    one_mem := rfl
    mul_mem := fun ha hb => by rw [ha, hb, one_mul]
    inv_mem := fun ha => by rw [ha, inv_one]
    conj_mem_normal := fun g _ hx => by rw [hx, conj_one]
  }, fun _ hz => by rw [hz, one_mul], rfl⟩
  mul_mem := by
    intro a b ⟨N₁, h1, ha⟩ ⟨N₂, h2, hb⟩
    refine ⟨{
      carrier := fun z => ∃ x y : G, N₁.carrier x ∧ N₂.carrier y ∧ z = x * y
      one_mem := ⟨1, 1, N₁.one_mem, N₂.one_mem, (one_mul 1).symm⟩
      mul_mem := by
        intro u v ⟨x₁, y₁, hx₁, hy₁, hu⟩ ⟨x₂, y₂, hx₂, hy₂, hv⟩
        refine ⟨x₁ * x₂, y₁ * y₂, N₁.mul_mem hx₁ hx₂, N₂.mul_mem hy₁ hy₂, ?_⟩
        rw [hu, hv]
        have hswap : y₁ * x₂ = x₂ * y₁ := (exp6_normal2_comm_eq_one N₁ N₂ h1 h2 hx₂ hy₁).symm
        calc (x₁ * y₁) * (x₂ * y₂)
            = x₁ * (y₁ * x₂) * y₂ := by simp only [mul_assoc]
          _ = x₁ * (x₂ * y₁) * y₂ := by rw [hswap]
          _ = (x₁ * x₂) * (y₁ * y₂) := by simp only [mul_assoc]
      inv_mem := by
        intro u ⟨x, y, hx, hy, hu⟩
        refine ⟨x⁻¹, y⁻¹, N₁.inv_mem hx, N₂.inv_mem hy, ?_⟩
        rw [hu, mul_inv_rev]
        exact (exp6_normal2_comm_eq_one N₁ N₂ h1 h2 (N₁.inv_mem hx) (N₂.inv_mem hy)).symm
      conj_mem_normal := by
        intro g u ⟨x, y, hx, hy, hu⟩
        refine ⟨conj g x, conj g y, N₁.conj_mem_normal g hx, N₂.conj_mem_normal g hy, ?_⟩
        rw [hu, conj_mul]
    }, ?_, ⟨a, b, ha, hb, rfl⟩⟩
    intro z ⟨x, y, hx, hy, hz⟩
    rw [hz]
    exact exp6_comm_involution_sq (h1 _ hx) (h2 _ hy) (exp6_normal2_comm_eq_one N₁ N₂ h1 h2 hx hy)
  inv_mem := by
    intro a ⟨N, hN, ha⟩
    exact ⟨N, hN, N.inv_mem ha⟩
  conj_mem_normal := by
    intro g a ⟨N, hN, ha⟩
    exact ⟨N, hN, N.conj_mem_normal g ha⟩

/-- Every element of `O2(G)` has order dividing 2. -/
theorem O2_exp2 (x : G) (hx : (O2 G).carrier x) : x * x = 1 := by
  rcases hx with ⟨N, hN, hxN⟩
  exact hN x hxN

/-- **`O2(G)` is abelian!** -/
theorem O2_abelian {x y : G} (hx : (O2 G).carrier x) (hy : (O2 G).carrier y) :
    x * y = y * x :=
  exp6_normal2_comm_eq_one (O2 G) (O2 G) O2_exp2 O2_exp2 hx hy

/-- **`O2(G)` intersects every normal `3`-subgroup trivially!** -/
theorem O2_inter_normal3_trivial (N₃ : NormalSubgrp G)
    (h3 : ∀ x : G, N₃.carrier x → gpow x 3 = 1)
    {x : G} (hx2 : (O2 G).carrier x) (hx3 : N₃.carrier x) : x = 1 :=
  exp6_torsion_inter_trivial (O2_exp2 x hx2) (h3 x hx3)

end O2Core

end BurnsideExp6
