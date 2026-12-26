/-
  SanovIndex3.lean - Unconditional Sanov extension finiteness theorem for ANY
  finite subgroup H (of arbitrary order |H|) in an exponent-4 group G when
  a^2 ∈ H and the normalizer intersection N = H ∩ a⁻¹ H a has index ≤ 3 in H!

  Pure Lean 4.37.0 kernel-verified (no Mathlib, zero sorry, zero native_decide).

  Combines:
  - `sanov_coset_rep_reduce` (from `SanovCosetPush.lean`) with `reps = [r1, r2]`
  - `sanov_binary_word_step_down` (from `SanovSquareFree.lean`) using the general
    block-square collapse law `a * U * a * U * a = U⁻¹ * a⁻¹ * U⁻¹` (`d=1, 2`).

  Result:
    Every element of `⟨H, a⟩` equals `evalAlt a h0 hs` with `h0 ∈ H`, `hs.length ≤ 4`,
    `hs.dropLast ⊆ [r1, r2]`, and the last element (if any) in `H`.
    Explicit covering list size: `|H| + 15 * |H|^2` (finite whenever `H` is finite!).
-/
import CoreGroup
import Exp4
import SanovStep
import SanovNormalForm
import SanovAltWords
import SanovSubgrpChain
import SanovCosetPush
import SanovSquareFree

namespace BurnsideFiniteness

section Index3Extension
variable {G : Type u} [Exp4Group G]

/-- Index-≤-3 normalizer condition: every element of `H` lies in `N`, `N * r1`,
    or `N * r2`, where `N = normInter H a = H ∩ a⁻¹ H a`. -/
def NormIndexLe3 (H : Subgrp G) (a r1 r2 : G) : Prop :=
  H.carrier r1 ∧ H.carrier r2 ∧
  ∀ h : G, H.carrier h →
    (normInter H a).carrier h ∨
    ∃ n : G, (normInter H a).carrier n ∧ ∃ r ∈ [r1, r2], h = n * r

/-- **Sanov Index-≤-3 Bounded Normal Form**:
    If `[H : normInter H a] ≤ 3` and `a^2 ∈ H`, then EVERY alternating word
    `evalAlt a h0 hs` equals `evalAlt a h0' hs'` with `hs'.length ≤ 4`,
    all elements of `hs'.dropLast` in `[r1, r2]`, and all elements in `H`. -/
theorem sanov_index3_normal_form {H : Subgrp G} {a r1 r2 : G}
    (ha2 : H.carrier (a * a)) (hidx : NormIndexLe3 H a r1 r2)
    (h0 : G) (hs : List G)
    (hh0 : H.carrier h0) (hhs : ∀ h ∈ hs, H.carrier h) :
    ∃ (h0' : G) (hs' : List G),
      H.carrier h0' ∧
      (∀ h ∈ hs'.dropLast, h = r1 ∨ h = r2) ∧
      (∀ h ∈ hs', H.carrier h) ∧
      hs'.length ≤ 4 ∧
      evalAlt a h0 hs = evalAlt a h0' hs' := by
  have hreps_sub : ∀ r ∈ [r1, r2], H.carrier r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hidx.1
    · exact hidx.2.1
  have main : ∀ (n : Nat) (h0 : G) (l : List G), l.length ≤ n →
      H.carrier h0 → (∀ h ∈ l, H.carrier h) →
      ∃ (h0' : G) (hs' : List G),
        H.carrier h0' ∧
        (∀ h ∈ hs'.dropLast, h = r1 ∨ h = r2) ∧
        (∀ h ∈ hs', H.carrier h) ∧
        hs'.length ≤ 4 ∧
        evalAlt a h0 l = evalAlt a h0' hs' := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro h0 l hlen_n hh0 hhs
      rcases sanov_coset_rep_reduce ha2 [r1, r2] hreps_sub hidx.2.2 h0 l hh0 hhs
        with ⟨r0, rs, hr0, hdl, hsub, hlen, heq⟩
      have hdl' : ∀ h ∈ rs.dropLast, h = r1 ∨ h = r2 := by
        intro h hh
        have hm := hdl h hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hm
      match rs with
      | [] => exact ⟨r0, [], hr0, hdl', hsub, by simp, heq⟩
      | [_] => exact ⟨r0, _, hr0, hdl', hsub, by simp, heq⟩
      | [_, _] => exact ⟨r0, _, hr0, hdl', hsub, by simp, heq⟩
      | [_, _, _] => exact ⟨r0, _, hr0, hdl', hsub, by simp, heq⟩
      | [_, _, _, _] => exact ⟨r0, _, hr0, hdl', hsub, by simp, heq⟩
      | x1 :: x2 :: x3 :: x4 :: x5 :: rest =>
        have hx1 : x1 = r1 ∨ x1 = r2 := hdl' x1 (by simp [List.dropLast_cons_of_ne_nil])
        have hx2 : x2 = r1 ∨ x2 = r2 := hdl' x2 (by simp [List.dropLast_cons_of_ne_nil])
        have hx3 : x3 = r1 ∨ x3 = r2 := hdl' x3 (by simp [List.dropLast_cons_of_ne_nil])
        have hx4 : x4 = r1 ∨ x4 = r2 := hdl' x4 (by simp [List.dropLast_cons_of_ne_nil])
        have hx5 : H.carrier x5 := hsub x5 (by simp)
        have hrest : ∀ h ∈ rest, H.carrier h := fun h hm => hsub h (by simp [hm])
        rcases sanov_binary_word_step_down ha2 hidx.1 hidx.2.1 r0 x1 x2 x3 x4 x5 rest
          hr0 hx1 hx2 hx3 hx4 hx5 hrest
          with ⟨s0, ss, hs0, hss, hlen_drop, heq_drop⟩
        rcases ih ss.length (by simp at hlen_n hlen hlen_drop ⊢; omega)
          s0 ss (Nat.le_refl _) hs0 hss
          with ⟨t0, ts, ht0, hdl_t, hsub_t, hlen_t, heq_t⟩
        exact ⟨t0, ts, ht0, hdl_t, hsub_t, hlen_t, (heq.trans heq_drop).trans heq_t⟩
  exact main hs.length h0 hs (Nat.le_refl _) hh0 hhs

/-- Finite covering list for all `evalAlt a h0 hs` with `h0 ∈ L`, `hs.length ≤ 4`,
    `hs.dropLast ⊆ [r1, r2]`, and last element (if any) in `L`. -/
def index3Cover (a r1 r2 : G) (L : List G) : List G :=
  let reps : List G := [r1, r2]
  let l0 := L
  let l1 := L.flatMap fun h0 => L.map fun h1 => h0 * a * h1
  let l2 := L.flatMap fun h0 => reps.flatMap fun x1 => L.map fun h2 =>
    h0 * a * (x1 * a * h2)
  let l3 := L.flatMap fun h0 => reps.flatMap fun x1 => reps.flatMap fun x2 =>
    L.map fun h3 => h0 * a * (x1 * a * (x2 * a * h3))
  let l4 := L.flatMap fun h0 => reps.flatMap fun x1 => reps.flatMap fun x2 =>
    reps.flatMap fun x3 => L.map fun h4 =>
      h0 * a * (x1 * a * (x2 * a * (x3 * a * h4)))
  l0 ++ l1 ++ l2 ++ l3 ++ l4

private theorem list_flatMap_length_const {α : Type u} {β : Type v} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Exact length formula: `|index3Cover a r1 r2 L| = |L| + 15 * |L|^2`. -/
theorem index3Cover_length (a r1 r2 : G) (L : List G) :
    (index3Cover a r1 r2 L).length = L.length + 15 * (L.length * L.length) := by
  unfold index3Cover
  have hl1 : (L.flatMap fun h0 => L.map fun h1 => h0 * a * h1).length = L.length * L.length := by
    apply list_flatMap_length_const; intro _ _; simp
  have hl2 : (L.flatMap fun h0 => ([r1, r2] : List G).flatMap fun x1 => L.map fun h2 =>
      h0 * a * (x1 * a * h2)).length = L.length * (2 * L.length) := by
    apply list_flatMap_length_const; intro _ _
    rw [list_flatMap_length_const [r1, r2] _ L.length (fun _ _ => by simp)]; rfl
  have hl3 : (L.flatMap fun h0 => ([r1, r2] : List G).flatMap fun x1 =>
      ([r1, r2] : List G).flatMap fun x2 => L.map fun h3 =>
        h0 * a * (x1 * a * (x2 * a * h3))).length = L.length * (2 * (2 * L.length)) := by
    apply list_flatMap_length_const; intro _ _
    rw [list_flatMap_length_const [r1, r2] _ (2 * L.length) (fun _ _ => by
      rw [list_flatMap_length_const [r1, r2] _ L.length (fun _ _ => by simp)]; rfl)]; rfl
  have hl4 : (L.flatMap fun h0 => ([r1, r2] : List G).flatMap fun x1 =>
      ([r1, r2] : List G).flatMap fun x2 => ([r1, r2] : List G).flatMap fun x3 =>
        L.map fun h4 => h0 * a * (x1 * a * (x2 * a * (x3 * a * h4)))).length =
      L.length * (2 * (2 * (2 * L.length))) := by
    apply list_flatMap_length_const; intro _ _
    rw [list_flatMap_length_const [r1, r2] _ (2 * (2 * L.length)) (fun _ _ => by
      rw [list_flatMap_length_const [r1, r2] _ (2 * L.length) (fun _ _ => by
        rw [list_flatMap_length_const [r1, r2] _ L.length (fun _ _ => by simp)]; rfl)]; rfl)]; rfl
  simp only [List.length_append, hl1, hl2, hl3, hl4]
  have hsq : ∀ m : Nat, m + m * m + m * (2 * m) + m * (2 * (2 * m)) +
      m * (2 * (2 * (2 * m))) = m + 15 * (m * m) := by
    intro m
    have h4 : 2 * (2 * m) = 4 * m := by omega
    have h8 : 2 * (4 * m) = 8 * m := by omega
    rw [h4, h8]
    calc m + m * m + m * (2 * m) + m * (4 * m) + m * (8 * m)
        = m + 1 * (m * m) + 2 * (m * m) + 4 * (m * m) + 8 * (m * m) := by
            simp only [Nat.one_mul, Nat.mul_left_comm]
      _ = m + (1 + 2 + 4 + 8) * (m * m) := by
            simp only [Nat.add_mul, Nat.add_assoc]
      _ = m + 15 * (m * m) := rfl
  exact hsq L.length

/-- **Theorem (`sanov_ext_index_le_3`)**:
    In ANY exponent-4 group `G`, if `H` is a finite subgroup, `a² ∈ H`, and the
    normalizer intersection `N = H ∩ a⁻¹ H a` has index `≤ 3` in `H`, then
    the extension `⟨H, a⟩` is unconditionally **finite** (explicitly covered by
    `index3Cover a r1 r2 L` of size `|L| + 15 * |L|²`). -/
theorem sanov_ext_index_le_3 {H : Subgrp G} {a r1 r2 : G}
    (ha2 : H.carrier (a * a)) (hidx : NormIndexLe3 H a r1 r2)
    (hfin : IsFiniteSubgrp H) :
    IsFiniteSubgrp (sanovExtSubgroup H a ha2) := by
  rcases hfin with ⟨L, hL⟩
  refine ⟨index3Cover a r1 r2 L, fun x hx => ?_⟩
  rcases hx with ⟨h0, hs, hh0, hhs, rfl⟩
  rcases sanov_index3_normal_form ha2 hidx h0 hs hh0 hhs
    with ⟨r0, rs, hr0, hdl, hsub, hlen, heq⟩
  rw [heq]
  have hr0L : r0 ∈ L := hL r0 hr0
  have mem_reps : ∀ y, (y = r1 ∨ y = r2) → y ∈ ([r1, r2] : List G) := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hy
  unfold index3Cover
  match rs with
  | [] =>
    simp only [evalAlt, List.mem_append]; left; left; left; left; exact hr0L
  | [h1] =>
    have hh1L : h1 ∈ L := hL h1 (hsub h1 (by simp))
    simp only [evalAlt, List.mem_append]; left; left; left; right
    exact List.mem_flatMap.mpr ⟨r0, hr0L, List.mem_map.mpr ⟨h1, hh1L, rfl⟩⟩
  | [x1, h2] =>
    have hx1 : x1 ∈ ([r1, r2] : List G) := mem_reps x1 (hdl x1 (by simp))
    have hh2L : h2 ∈ L := hL h2 (hsub h2 (by simp))
    simp only [evalAlt, List.mem_append]; left; left; right
    exact List.mem_flatMap.mpr ⟨r0, hr0L,
      List.mem_flatMap.mpr ⟨x1, hx1, List.mem_map.mpr ⟨h2, hh2L, rfl⟩⟩⟩
  | [x1, x2, h3] =>
    have hx1 : x1 ∈ ([r1, r2] : List G) := mem_reps x1 (hdl x1 (by simp))
    have hx2 : x2 ∈ ([r1, r2] : List G) := mem_reps x2 (hdl x2 (by simp))
    have hh3L : h3 ∈ L := hL h3 (hsub h3 (by simp))
    simp only [evalAlt, List.mem_append]; left; right
    exact List.mem_flatMap.mpr ⟨r0, hr0L,
      List.mem_flatMap.mpr ⟨x1, hx1,
        List.mem_flatMap.mpr ⟨x2, hx2, List.mem_map.mpr ⟨h3, hh3L, rfl⟩⟩⟩⟩
  | [x1, x2, x3, h4] =>
    have hx1 : x1 ∈ ([r1, r2] : List G) := mem_reps x1 (hdl x1 (by simp))
    have hx2 : x2 ∈ ([r1, r2] : List G) := mem_reps x2 (hdl x2 (by simp))
    have hx3 : x3 ∈ ([r1, r2] : List G) := mem_reps x3 (hdl x3 (by simp))
    have hh4L : h4 ∈ L := hL h4 (hsub h4 (by simp))
    simp only [evalAlt, List.mem_append]; right
    exact List.mem_flatMap.mpr ⟨r0, hr0L,
      List.mem_flatMap.mpr ⟨x1, hx1,
        List.mem_flatMap.mpr ⟨x2, hx2,
          List.mem_flatMap.mpr ⟨x3, hx3, List.mem_map.mpr ⟨h4, hh4L, rfl⟩⟩⟩⟩⟩
  | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hlen

end Index3Extension

end BurnsideFiniteness
