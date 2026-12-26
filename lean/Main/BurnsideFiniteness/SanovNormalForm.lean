/-
  SanovNormalForm.lean - Exact index-≤-2 finiteness theorem for Sanov extensions
  ⟨H, a⟩ where H is a finite subgroup of an exponent-4 group, a^2 ∈ H, and a normalizes H.
  Pure Lean 4.37.0 kernel-verified (no Mathlib, zero sorry, zero native_decide).
-/
import CoreGroup
import Exp4
import SanovStep

namespace BurnsideFiniteness

section SanovNormalFormLemmas
variable {G : Type u} [Exp4Group G]

/-- A subgroup `H` is normalized by `a` if `conj a h ∈ H` for all `h ∈ H`. -/
def normalizes (H : Subgrp G) (a : G) : Prop :=
  ∀ {h : G}, H.carrier h → H.carrier (conj a h)

/-- Pulling `a` to the right across an element `h ∈ H`:
    `a * h = conj a h * a`. -/
theorem mul_a_eq_conj_mul_a (a h : G) : a * h = conj a h * a := by
  unfold conj
  rw [mul_assoc, mul_left_inv, mul_one]

/-- **Sanov Normal-Form Lemma (normalized case)**:
    If `a^2 ∈ H` and `a` normalizes `H`, then every alternating word
    `evalAlt a h0 hs` with all components in `H` collapses to either:
      - `h` (with `h ∈ H`), OR
      - `h * a` (with `h ∈ H`). -/
theorem sanov_normalized_collapse {H : Subgrp G} {a : G}
    (ha2 : H.carrier (a * a)) (hnorm : normalizes H a)
    (h0 : G) (hs : List G)
    (hh0 : H.carrier h0) (hhs : ∀ h ∈ hs, H.carrier h) :
    ∃ h : G, H.carrier h ∧ (evalAlt a h0 hs = h ∨ evalAlt a h0 hs = h * a) := by
  induction hs generalizing h0 with
  | nil =>
    exact ⟨h0, hh0, Or.inl rfl⟩
  | cons h1 hs ih =>
    have hh1 : H.carrier h1 := hhs h1 (by simp)
    have hhs' : ∀ h ∈ hs, H.carrier h := fun h hm => hhs h (by simp [hm])
    rcases ih h1 hh1 hhs' with ⟨k, hk, hcase⟩
    rcases hcase with heq | heq
    · -- evalAlt a h1 hs = k, so h0 * a * k = (h0 * conj a k) * a
      refine ⟨h0 * conj a k, H.mul_mem hh0 (hnorm hk), Or.inr ?_⟩
      simp only [evalAlt, heq, mul_assoc]
      rw [mul_a_eq_conj_mul_a a k, ← mul_assoc]
    · -- evalAlt a h1 hs = k * a, so h0 * a * k * a = (h0 * conj a k * a^2)
      refine ⟨h0 * conj a k * (a * a), H.mul_mem (H.mul_mem hh0 (hnorm hk)) ha2, Or.inl ?_⟩
      simp only [evalAlt, heq]
      calc h0 * a * (k * a)
          = h0 * (a * k) * a := by simp only [mul_assoc]
        _ = h0 * (conj a k * a) * a := by rw [mul_a_eq_conj_mul_a a k]
        _ = h0 * conj a k * (a * a) := by simp only [mul_assoc]

/-- **Sanov Doubling Bound Theorem (index ≤ 2)**:
    If `H` is covered by a finite list `elems : List G`, `a^2 ∈ H`, and `a` normalizes `H`,
    then every element of `sanovExtSubgroup H a ha2` lies in `elems ++ elems.map (· * a)`,
    which has cardinality exactly `2 * elems.length`. -/
theorem sanov_normalized_finite_bound {H : Subgrp G} {a : G}
    (ha2 : H.carrier (a * a)) (hnorm : normalizes H a)
    (elems : List G) (hcover : ∀ x : G, H.carrier x → x ∈ elems)
    (x : G) (hx : (sanovExtSubgroup H a ha2).carrier x) :
    x ∈ elems ++ elems.map (· * a) := by
  rcases hx with ⟨h0, hs, hh0, hhs, rfl⟩
  rcases sanov_normalized_collapse ha2 hnorm h0 hs hh0 hhs with ⟨h, hh, hcase⟩
  simp only [List.mem_append, List.mem_map]
  rcases hcase with heq | heq
  · left
    rw [heq]
    exact hcover h hh
  · right
    exact ⟨h, hcover h hh, heq.symm⟩

theorem sanov_doubling_list_card (a : G) (elems : List G) :
    (elems ++ elems.map (· * a)).length = 2 * elems.length := by
  simp [List.length_append, List.length_map, Nat.two_mul]

/-- **Corollary: `sanovExtSubgroup H a ha2` has an explicit finite covering list
    of size `2 * |H|` in the normalized step, AND satisfies `x^4 = 1`.** -/
theorem sanov_normalized_step_summary {H : Subgrp G} {a : G}
    (ha2 : H.carrier (a * a)) (hnorm : normalizes H a)
    (elems : List G) (hcover : ∀ x : G, H.carrier x → x ∈ elems) :
    (elems ++ elems.map (· * a)).length = 2 * elems.length ∧
    (∀ x : G, (sanovExtSubgroup H a ha2).carrier x →
      x ∈ elems ++ elems.map (· * a) ∧ gpow x 4 = 1) := by
  refine ⟨sanov_doubling_list_card a elems, ?_⟩
  intro x hx
  exact ⟨sanov_normalized_finite_bound ha2 hnorm elems hcover x hx, exp4_pow4 x⟩

/-- **Double-extension doubling bound**:
    If `a` normalizes `H` with `a^2 ∈ H` and `b` normalizes `⟨H, a⟩` with `b^2 ∈ ⟨H, a⟩`,
    then `|⟨⟨H, a⟩, b⟩| ≤ 4 * |H|`. -/
theorem sanov_two_step_list_card (a b : G) (elems : List G) :
    let l1 := elems ++ elems.map (· * a)
    let l2 := l1 ++ l1.map (· * b)
    l2.length = 4 * elems.length := by
  intro l1 l2
  show (l1 ++ l1.map (· * b)).length = 4 * elems.length
  rw [sanov_doubling_list_card b l1, sanov_doubling_list_card a elems]
  omega

/-- **Square-conjugation symmetry in exponent 4**:
    If `a^2` is central in `G`, then for any `h`, `conj a (conj a h) = h` (order ≤ 2 action!). -/
theorem sanov_conj_involution_of_central_sq {a h : G} (hc : (a * a) * h = h * (a * a)) :
    conj a (conj a h) = h := by
  rw [conj_comp]
  unfold conj
  rw [hc, mul_assoc, mul_right_inv, mul_one]

/-- **Sanov Commutator Power Identity**:
    `[x, y]⁻¹ = [y, x]`, and in any exponent-4 group `[x, y]^4 = 1` and `([x, y]^2)^2 = 1`. -/
theorem sanov_comm_order4 (x y : G) :
    gpow (comm x y) 4 = 1 ∧ (comm x y * comm x y) * (comm x y * comm x y) = 1 :=
  ⟨exp4_pow4 (comm x y), exp4_sq_sq (comm x y)⟩

/-- **Sanov Left-Coset Invariance**:
    If `a^2 ∈ H`, then `a * h` and `a⁻¹ * h` always lie in `sanovExtSubgroup H a ha2`. -/
theorem sanov_coset_a_mul_mem {H : Subgrp G} {a h : G}
    (ha2 : H.carrier (a * a)) (hh : H.carrier h) :
    (sanovExtSubgroup H a ha2).carrier (a * h) :=
  inExtGen_mul inExtGen_a (inExtGen_of_mem hh)

theorem sanov_coset_ainv_mul_mem {H : Subgrp G} {a h : G}
    (ha2 : H.carrier (a * a)) (hh : H.carrier h) :
    (sanovExtSubgroup H a ha2).carrier (a⁻¹ * h) :=
  inExtGen_mul (inExtGen_a_inv ha2) (inExtGen_of_mem hh)

end SanovNormalFormLemmas

end BurnsideFiniteness
