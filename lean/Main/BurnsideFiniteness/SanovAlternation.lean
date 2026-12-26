/-
  SanovAlternation.lean - Involution-commutator and un-normalized Sanov rewriting laws
  in arbitrary exponent-4 groups (pure Lean 4.37.0, zero sorry, zero native_decide).
-/
import CoreGroup
import Exp4

namespace BurnsideFiniteness

section AlternationLemmas
variable {G : Type u} [Exp4Group G]

/-- In an exponent-4 group, for any involution `t` and any element `h`,
    `(t * h)^3 = h⁻¹ * t`. -/
theorem sanov_involution_mul_cube {t h : G} (ht : t * t = 1) :
    (t * h) * (t * h) * (t * h) = h⁻¹ * t := by
  have hti : t⁻¹ = t := (inv_eq_of_mul_eq_one ht).symm
  have hinv : (t * h)⁻¹ = gpow (t * h) 3 := exp4_inv_eq_pow3 (t * h)
  rw [mul_inv_rev, hti, gpow_three] at hinv
  simpa only [mul_assoc] using hinv.symm

/-- For any involution `t` and any element `h`,
    `t * h * t = h⁻¹ * t * h⁻¹ * t * h⁻¹`. -/
theorem sanov_involution_sandwich {t h : G} (ht : t * t = 1) :
    t * h * t = h⁻¹ * t * h⁻¹ * t * h⁻¹ := by
  have hti : t⁻¹ = t := (inv_eq_of_mul_eq_one ht).symm
  rw [sanov_aba t h, hti]

/-- **Core Involution-Commutator Identity**:
    For ANY two involutions `u, v` in an exponent-4 group,
    `[u, v] = (u * v)^2`. -/
theorem comm_of_involutions_eq_mul_sq {u v : G} (hu : u * u = 1) (hv : v * v = 1) :
    comm u v = (u * v) * (u * v) := by
  have hui : u⁻¹ = u := (inv_eq_of_mul_eq_one hu).symm
  have hvi : v⁻¹ = v := (inv_eq_of_mul_eq_one hv).symm
  simp only [comm, hui, hvi, mul_assoc]

/-- **Every commutator of two involutions in an exponent-4 group is an involution!** -/
theorem comm_of_involutions_is_involution {u v : G} (hu : u * u = 1) (hv : v * v = 1) :
    comm u v * comm u v = 1 := by
  rw [comm_of_involutions_eq_mul_sq hu hv]
  exact exp4_sq_sq (u * v)

/-- **The commutator of two involutions is self-inverse.** -/
theorem comm_of_involutions_inv_self {u v : G} (hu : u * u = 1) (hv : v * v = 1) :
    (comm u v)⁻¹ = comm u v :=
  (inv_eq_of_mul_eq_one (comm_of_involutions_is_involution hu hv)).symm

/-- **Nilpotency Class ≤ 2 for any two involutions in an exponent-4 group**:
    `[u, v]` commutes with both `u` and `v`. -/
theorem comm_of_involutions_commutes_left {u v : G} (hu : u * u = 1) (hv : v * v = 1) :
    u * comm u v = comm u v * u := by
  rw [comm_of_involutions_eq_mul_sq hu hv]
  exact sanov_two_involutions_center_a hu hv

theorem comm_of_involutions_commutes_right {u v : G} (hu : u * u = 1) (hv : v * v = 1) :
    v * comm u v = comm u v * v := by
  rw [comm_of_involutions_eq_mul_sq hu hv]
  exact sanov_two_involutions_center_b hu hv

/-- **Hall-Sanov Conjugation Rule for Squares**:
    Conjugation by `a^2` preserves any subgroup containing `a^2`. -/
theorem sanov_conj_by_sq_mem {H : Subgrp G} {a h : G}
    (ha2 : H.carrier (a * a)) (hh : H.carrier h) :
    H.carrier (conj (a * a) h) :=
  H.conj_mem ha2 hh

/-- **Sanov `a * h * a⁻¹` rewrite via `a⁻¹ = a * a^2`**. -/
theorem sanov_a_h_ainv_eq (a h : G) :
    a * h * a⁻¹ = h⁻¹ * a⁻¹ * h⁻¹ * a⁻¹ * h⁻¹ * (a * a) := by
  calc a * h * a⁻¹
      = a * h * (a * (a * a)) := by rw [exp4_inv_mul_self_eq_sq a]
    _ = (a * h * a) * (a * a) := by simp only [mul_assoc]
    _ = (h⁻¹ * a⁻¹ * h⁻¹ * a⁻¹ * h⁻¹) * (a * a) := by rw [sanov_aba a h]

/-- **Sanov Square-Triple Identity**:
    For any `x, y` in an exponent-4 group, `[x^2, y^2]` is an involution that
    commutes with both `x^2` and `y^2`. -/
theorem sanov_sq_comm_is_central_involution (x y : G) :
    let u := x * x
    let v := y * y
    comm u v * comm u v = 1 ∧ u * comm u v = comm u v * u ∧ v * comm u v = comm u v * v := by
  intro u v
  have hu : u * u = 1 := exp4_sq_sq x
  have hv : v * v = 1 := exp4_sq_sq y
  exact ⟨comm_of_involutions_is_involution hu hv,
         comm_of_involutions_commutes_left hu hv,
         comm_of_involutions_commutes_right hu hv⟩

/-- **Double-commutator vanishing for two involutions**:
    `[[u, v], u] = 1` and `[[u, v], v] = 1` for all involutions `u, v` in exponent 4. -/
theorem sanov_double_comm_involutions_left {u v : G} (hu : u * u = 1) (hv : v * v = 1) :
    comm (comm u v) u = 1 :=
  comm_eq_one_of_mul_comm (comm_of_involutions_commutes_left hu hv).symm

theorem sanov_double_comm_involutions_right {u v : G} (hu : u * u = 1) (hv : v * v = 1) :
    comm (comm u v) v = 1 :=
  comm_eq_one_of_mul_comm (comm_of_involutions_commutes_right hu hv).symm

end AlternationLemmas

end BurnsideFiniteness
