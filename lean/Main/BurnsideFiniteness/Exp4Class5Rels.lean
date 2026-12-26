/-
  Exp4Class5Rels.lean - Exact Weight-5 Relations R1 & R4 of B(2,4) in Pure Lean 4.37.0!
  (No Mathlib, zero sorry, zero native_decide, zero custom axioms.)

  Key theorems:
  1. `exp4_sq_mul_eq_dyy_abstract`: for ANY `x, y` in ANY exponent-4 group
     with `d = comm y x`, `dx = comm d x` (central, order 2),
     `dy = comm d y` (commutes with `x, d, dx`, order 2),
     `dyy = comm dy y` (central, order 2), we have:
       `d * d = dyy`!
  2. **`exp4_caaa_eq_cabb_mod_lcs5`** (**`R1`**, universal for ALL `a, b : G`!):
     `[[[b, a], a], a, a] ≡ [[[b, a], a], b, b] (mod γ_6(G))`!
  3. **`exp4_cbbb_eq_cbaa_mod_lcs5`** (**`R4`**, universal by `a ↔ b` symmetry!):
     `[[[b, a], b], b, b] ≡ [[[b, a], b], a, a] (mod γ_6(G))`!
-/
import CoreGroup
import Exp4
import SanovNilpotent
import SanovLCS
import SanovLCSGen
import Exp4Engel
import Exp4Class3
import Exp4Class4

namespace BurnsideFiniteness

section Class5Rels
variable {G : Type u} [Exp4Group G]

private theorem mul_eq_comm_mul5 (a b : G) : a * b = comm a b * (b * a) := by
  unfold comm
  calc a * b
      = a * b * (1 : G) := (mul_one _).symm
    _ = a * b * (a⁻¹ * a) := by rw [mul_left_inv]
    _ = a * b * (a⁻¹ * (1 * a)) := by rw [one_mul]
    _ = a * b * (a⁻¹ * ((b⁻¹ * b) * a)) := by rw [mul_left_inv]
    _ = a * b * a⁻¹ * b⁻¹ * (b * a) := by simp only [mul_assoc]

/-- Helper: subgroup inclusion `lcs G d ⊆ lcs G e` whenever `e ≤ d`. -/
theorem lcs_le_of_le {d e : Nat} (hed : e ≤ d) {x : G} (hx : (lcs G d).carrier x) :
    (lcs G e).carrier x := by
  induction d generalizing e with
  | zero => exact (Nat.eq_zero_of_le_zero hed) ▸ hx
  | succ d ih =>
    by_cases h : e = d + 1
    · exact h ▸ hx
    · exact ih (by omega) (lcs_antitone d x hx)

/-- **Universal Abstract Lemma (`exp4_sq_mul_eq_dyy_abstract`)**:
    In ANY exponent-4 group `G`, if `d = comm y x` satisfies:
    - `dx = comm d x` is central and `dx^2 = 1`
    - `dy = comm d y` commutes with `x, d, dx` and `dy^2 = 1`
    - `dyy = comm dy y` is central and `dyy^2 = 1`
    then **`d * d = dyy`**! -/
theorem exp4_sq_mul_eq_dyy_abstract {x y : G}
    (hdx_x : comm (comm y x) x * x = x * comm (comm y x) x)
    (hdx_y : comm (comm y x) x * y = y * comm (comm y x) x)
    (hdx_d : comm (comm y x) x * comm y x = comm y x * comm (comm y x) x)
    (hdx_dy : comm (comm y x) x * comm (comm y x) y = comm (comm y x) y * comm (comm y x) x)
    (hdx_dyy : comm (comm y x) x * comm (comm (comm y x) y) y = comm (comm (comm y x) y) y * comm (comm y x) x)
    (hdx_sq : comm (comm y x) x * comm (comm y x) x = 1)
    (hdy_x : comm (comm y x) y * x = x * comm (comm y x) y)
    (hdy_d : comm (comm y x) y * comm y x = comm y x * comm (comm y x) y)
    (hdy_sq : comm (comm y x) y * comm (comm y x) y = 1)
    (hdyy_x : comm (comm (comm y x) y) y * x = x * comm (comm (comm y x) y) y)
    (hdyy_y : comm (comm (comm y x) y) y * y = y * comm (comm (comm y x) y) y)
    (hdyy_d : comm (comm (comm y x) y) y * comm y x = comm y x * comm (comm (comm y x) y) y)
    (hdyy_dy : comm (comm (comm y x) y) y * comm (comm y x) y = comm (comm y x) y * comm (comm (comm y x) y) y)
    (hdyy_sq : comm (comm (comm y x) y) y * comm (comm (comm y x) y) y = 1) :
    comm y x * comm y x = comm (comm (comm y x) y) y := by
  let d := comm y x
  let dx := comm d x
  let dy := comm d y
  let dyy := comm dy y
  have hdy_y : dy * y = y * dy * dyy := by
    calc dy * y = dyy * (y * dy) := mul_eq_comm_mul5 dy y
      _ = y * (dyy * dy) := by rw [← mul_assoc, hdyy_y, mul_assoc]
      _ = y * dy * dyy := by rw [hdyy_dy, ← mul_assoc]
  have hd_x : d * x = x * d * dx := by
    calc d * x = dx * (x * d) := mul_eq_comm_mul5 d x
      _ = x * (dx * d) := by rw [← mul_assoc, hdx_x, mul_assoc]
      _ = x * d * dx := by rw [hdx_d, ← mul_assoc]
  have hd_y : d * y = y * d * dy * dyy := by
    calc d * y = dy * (y * d) := mul_eq_comm_mul5 d y
      _ = (dy * y) * d := (mul_assoc _ _ _).symm
      _ = (y * dy * dyy) * d := by rw [hdy_y]
      _ = y * dy * (dyy * d) := by simp only [mul_assoc]
      _ = y * dy * (d * dyy) := by rw [hdyy_d]
      _ = y * (dy * d) * dyy := by simp only [mul_assoc]
      _ = y * (d * dy) * dyy := by rw [hdy_d]
      _ = y * d * dy * dyy := by simp only [mul_assoc]
  have hyx : y * x = x * y * d * dx * dy * dyy := by
    calc y * x = d * (x * y) := mul_eq_comm_mul5 y x
      _ = (d * x) * y := (mul_assoc _ _ _).symm
      _ = (x * d * dx) * y := by rw [hd_x]
      _ = x * d * (dx * y) := by simp only [mul_assoc]
      _ = x * d * (y * dx) := by rw [hdx_y]
      _ = x * (d * y) * dx := by simp only [mul_assoc]
      _ = x * (y * d * dy * dyy) * dx := by rw [hd_y]
      _ = x * y * d * dy * (dyy * dx) := by simp only [mul_assoc]
      _ = x * y * d * dy * (dx * dyy) := by rw [← hdx_dyy]
      _ = x * y * d * (dy * dx) * dyy := by simp only [mul_assoc]
      _ = x * y * d * (dx * dy) * dyy := by rw [← hdx_dy]
      _ = x * y * d * dx * dy * dyy := by simp only [mul_assoc]
  have hxy2 : (x * y) * (x * y) = ((x * x) * (y * y)) * (d * dx * dyy) := by
    calc (x * y) * (x * y)
        = x * (y * x) * y := by simp only [mul_assoc]
      _ = x * (x * y * d * dx * dy * dyy) * y := by rw [hyx]
      _ = (x * x) * y * d * dx * dy * (dyy * y) := by simp only [mul_assoc]
      _ = (x * x) * y * d * dx * dy * (y * dyy) := by rw [hdyy_y]
      _ = (x * x) * y * d * dx * (dy * y) * dyy := by simp only [mul_assoc]
      _ = (x * x) * y * d * dx * (y * dy * dyy) * dyy := by rw [hdy_y]
      _ = (x * x) * y * d * dx * y * dy * (dyy * dyy) := by simp only [mul_assoc]
      _ = (x * x) * y * d * (dx * y) * dy := by rw [hdyy_sq, mul_one]; simp only [mul_assoc]
      _ = (x * x) * y * d * (y * dx) * dy := by rw [hdx_y]
      _ = (x * x) * y * (d * y) * (dx * dy) := by simp only [mul_assoc]
      _ = (x * x) * y * (y * d * dy * dyy) * (dy * dx) := by rw [hd_y, hdx_dy]
      _ = (x * x) * (y * y) * d * dy * (dyy * dy) * dx := by simp only [mul_assoc]
      _ = (x * x) * (y * y) * d * dy * (dy * dyy) * dx := by rw [hdyy_dy]
      _ = (x * x) * (y * y) * d * (dy * dy) * dyy * dx := by simp only [mul_assoc]
      _ = (x * x) * (y * y) * d * (dyy * dx) := by rw [hdy_sq, mul_one]; simp only [mul_assoc]
      _ = (x * x) * (y * y) * d * (dx * dyy) := by rw [← hdx_dyy]
      _ = ((x * x) * (y * y)) * (d * dx * dyy) := by simp only [mul_assoc]
  have hd_x2 : d * (x * x) = (x * x) * d := by
    calc d * (x * x) = (d * x) * x := (mul_assoc _ _ _).symm
      _ = (x * d * dx) * x := by rw [hd_x]
      _ = x * d * (dx * x) := by simp only [mul_assoc]
      _ = x * d * (x * dx) := by rw [hdx_x]
      _ = x * (d * x) * dx := by simp only [mul_assoc]
      _ = x * (x * d * dx) * dx := by rw [hd_x]
      _ = (x * x) * d * (dx * dx) := by simp only [mul_assoc]
      _ = (x * x) * d := by rw [hdx_sq, mul_one]
  have hd_y2 : d * (y * y) = (y * y) * d * dyy := by
    calc d * (y * y) = (d * y) * y := (mul_assoc _ _ _).symm
      _ = (y * d * dy * dyy) * y := by rw [hd_y]
      _ = y * d * dy * (dyy * y) := by simp only [mul_assoc]
      _ = y * d * dy * (y * dyy) := by rw [hdyy_y]
      _ = y * d * (dy * y) * dyy := by simp only [mul_assoc]
      _ = y * d * (y * dy * dyy) * dyy := by rw [hdy_y]
      _ = y * (d * y) * dy * (dyy * dyy) := by simp only [mul_assoc]
      _ = y * (y * d * dy * dyy) * dy := by rw [hd_y, hdyy_sq, mul_one]
      _ = (y * y) * d * dy * (dyy * dy) := by simp only [mul_assoc]
      _ = (y * y) * d * dy * (dy * dyy) := by rw [hdyy_dy]
      _ = (y * y) * d * (dy * dy) * dyy := by simp only [mul_assoc]
      _ = (y * y) * d * dyy := by rw [hdy_sq, mul_one]
  have hd2_y : (d * d) * y = y * (d * d) := by
    calc (d * d) * y = d * (d * y) := mul_assoc _ _ _
      _ = d * (y * d * dy * dyy) := by rw [hd_y]
      _ = (d * y) * d * dy * dyy := by simp only [mul_assoc]
      _ = (y * d * dy * dyy) * d * dy * dyy := by rw [hd_y]
      _ = y * d * dy * (dyy * d) * dy * dyy := by simp only [mul_assoc]
      _ = y * d * dy * (d * dyy) * dy * dyy := by rw [hdyy_d]
      _ = y * d * (dy * d) * (dyy * dy) * dyy := by simp only [mul_assoc]
      _ = y * d * (d * dy) * (dy * dyy) * dyy := by rw [hdy_d, hdyy_dy]
      _ = y * (d * d) * (dy * dy) * (dyy * dyy) := by simp only [mul_assoc]
      _ = y * (d * d) := by rw [hdy_sq, hdyy_sq, mul_one, mul_one]
  have hy_x2 : y * (x * x) = (x * x) * y * (d * d) * dx := by
    calc y * (x * x) = (y * x) * x := (mul_assoc _ _ _).symm
      _ = (x * y * d * dx * dy * dyy) * x := by rw [hyx]
      _ = x * y * d * dx * dy * (dyy * x) := by simp only [mul_assoc]
      _ = x * y * d * dx * dy * (x * dyy) := by rw [hdyy_x]
      _ = x * y * d * dx * (dy * x) * dyy := by simp only [mul_assoc]
      _ = x * y * d * dx * (x * dy) * dyy := by rw [hdy_x]
      _ = x * y * d * (dx * x) * dy * dyy := by simp only [mul_assoc]
      _ = x * y * d * (x * dx) * dy * dyy := by rw [hdx_x]
      _ = x * y * (d * x) * dx * dy * dyy := by simp only [mul_assoc]
      _ = x * y * (x * d * dx) * dx * dy * dyy := by rw [hd_x]
      _ = x * (y * x) * d * (dx * dx) * dy * dyy := by simp only [mul_assoc]
      _ = x * (x * y * d * dx * dy * dyy) * d * dy * dyy := by rw [hyx, hdx_sq, mul_one]
      _ = (x * x) * y * d * dx * dy * (dyy * d) * dy * dyy := by simp only [mul_assoc]
      _ = (x * x) * y * d * dx * dy * (d * dyy) * dy * dyy := by rw [hdyy_d]
      _ = (x * x) * y * d * dx * (dy * d) * (dyy * dy) * dyy := by simp only [mul_assoc]
      _ = (x * x) * y * d * dx * (d * dy) * (dy * dyy) * dyy := by rw [hdy_d, hdyy_dy]
      _ = (x * x) * y * d * (dx * d) * (dy * dy) * (dyy * dyy) := by simp only [mul_assoc]
      _ = (x * x) * y * d * (d * dx) := by rw [hdx_d, hdy_sq, hdyy_sq, mul_one, mul_one]
      _ = (x * x) * y * (d * d) * dx := by simp only [mul_assoc]
  have hy2_x2 : (y * y) * (x * x) = (x * x) * (y * y) := by
    have hd2_dx : (d * d) * dx = dx * (d * d) := by
      rw [mul_assoc, ← hdx_d, ← mul_assoc, ← hdx_d, mul_assoc]
    calc (y * y) * (x * x) = y * (y * (x * x)) := mul_assoc _ _ _
      _ = y * ((x * x) * y * (d * d) * dx) := by rw [hy_x2]
      _ = (y * (x * x)) * y * (d * d) * dx := by simp only [mul_assoc]
      _ = ((x * x) * y * (d * d) * dx) * y * (d * d) * dx := by rw [hy_x2]
      _ = (x * x) * y * (d * d) * (dx * y) * (d * d) * dx := by simp only [mul_assoc]
      _ = (x * x) * y * (d * d) * (y * dx) * (d * d) * dx := by rw [hdx_y]
      _ = (x * x) * y * ((d * d) * y) * (dx * (d * d)) * dx := by simp only [mul_assoc]
      _ = (x * x) * y * (y * (d * d)) * ((d * d) * dx) * dx := by rw [hd2_y, ← hd2_dx]
      _ = (x * x) * (y * y) * ((d * d) * (d * d)) * (dx * dx) := by simp only [mul_assoc]
      _ = (x * x) * (y * y) := by rw [exp4_sq_sq d, hdx_sq, mul_one, mul_one]
  have hz2 : ((x * x) * (y * y)) * ((x * x) * (y * y)) = 1 := by
    calc ((x * x) * (y * y)) * ((x * x) * (y * y))
        = (x * x) * ((y * y) * (x * x)) * (y * y) := by simp only [mul_assoc]
      _ = (x * x) * ((x * x) * (y * y)) * (y * y) := by rw [hy2_x2]
      _ = ((x * x) * (x * x)) * ((y * y) * (y * y)) := by simp only [mul_assoc]
      _ = 1 * 1 := by rw [exp4_sq_sq x, exp4_sq_sq y]
      _ = 1 := one_mul 1
  have hw2 : (d * dx * dyy) * (d * dx * dyy) = d * d := by
    calc (d * dx * dyy) * (d * dx * dyy)
        = d * dx * (dyy * d) * dx * dyy := by simp only [mul_assoc]
      _ = d * dx * (d * dyy) * dx * dyy := by rw [hdyy_d]
      _ = d * (dx * d) * (dyy * dx) * dyy := by simp only [mul_assoc]
      _ = d * (d * dx) * (dx * dyy) * dyy := by rw [hdx_d, ← hdx_dyy]
      _ = (d * d) * (dx * dx) * (dyy * dyy) := by simp only [mul_assoc]
      _ = d * d := by rw [hdx_sq, hdyy_sq, mul_one, mul_one]
  have hdx_x2 : dx * (x * x) = (x * x) * dx := by
    rw [← mul_assoc, hdx_x, mul_assoc, hdx_x, ← mul_assoc]
  have hdx_y2 : dx * (y * y) = (y * y) * dx := by
    rw [← mul_assoc, hdx_y, mul_assoc, hdx_y, ← mul_assoc]
  have hdyy_x2 : dyy * (x * x) = (x * x) * dyy := by
    rw [← mul_assoc, hdyy_x, mul_assoc, hdyy_x, ← mul_assoc]
  have hdyy_y2 : dyy * (y * y) = (y * y) * dyy := by
    rw [← mul_assoc, hdyy_y, mul_assoc, hdyy_y, ← mul_assoc]
  have hw_z : (d * dx * dyy) * ((x * x) * (y * y)) =
      ((x * x) * (y * y)) * (d * dx * dyy) * dyy := by
    calc (d * dx * dyy) * ((x * x) * (y * y))
        = d * dx * (dyy * (x * x)) * (y * y) := by simp only [mul_assoc]
      _ = d * dx * ((x * x) * dyy) * (y * y) := by rw [hdyy_x2]
      _ = d * (dx * (x * x)) * (dyy * (y * y)) := by simp only [mul_assoc]
      _ = d * ((x * x) * dx) * ((y * y) * dyy) := by rw [hdx_x2, hdyy_y2]
      _ = (d * (x * x)) * (dx * (y * y)) * dyy := by simp only [mul_assoc]
      _ = ((x * x) * d) * ((y * y) * dx) * dyy := by rw [hd_x2, hdx_y2]
      _ = (x * x) * (d * (y * y)) * dx * dyy := by simp only [mul_assoc]
      _ = (x * x) * ((y * y) * d * dyy) * dx * dyy := by rw [hd_y2]
      _ = ((x * x) * (y * y)) * d * (dyy * dx) * dyy := by simp only [mul_assoc]
      _ = ((x * x) * (y * y)) * d * (dx * dyy) * dyy := by rw [← hdx_dyy]
      _ = ((x * x) * (y * y)) * (d * dx * dyy) * dyy := by simp only [mul_assoc]
  have h4 : (x * y) * (x * y) * ((x * y) * (x * y)) = (d * d) * dyy := by
    rw [hxy2]
    let z := (x * x) * (y * y)
    let w := d * dx * dyy
    have hdyy_w : dyy * w = w * dyy := by
      calc dyy * (d * dx * dyy)
          = (dyy * d) * dx * dyy := by simp only [mul_assoc]
        _ = (d * dyy) * dx * dyy := by rw [hdyy_d]
        _ = d * (dyy * dx) * dyy := by simp only [mul_assoc]
        _ = d * (dx * dyy) * dyy := by rw [← hdx_dyy]
        _ = (d * dx * dyy) * dyy := by simp only [mul_assoc]
    calc (z * w) * (z * w)
        = z * (w * z) * w := by simp only [mul_assoc]
      _ = z * (z * w * dyy) * w := by rw [hw_z]
      _ = (z * z) * w * (dyy * w) := by simp only [mul_assoc]
      _ = 1 * w * (w * dyy) := by rw [hz2, hdyy_w]
      _ = (w * w) * dyy := by rw [one_mul]; simp only [mul_assoc]
      _ = (d * d) * dyy := by rw [hw2]
  have hprod1 : (d * d) * dyy = 1 := h4.symm.trans (exp4_sq_sq (x * y))
  calc d * d
      = (d * d) * 1 := (mul_one _).symm
    _ = (d * d) * (dyy * dyy) := by rw [hdyy_sq]
    _ = ((d * d) * dyy) * dyy := (mul_assoc _ _ _).symm
    _ = 1 * dyy := by rw [hprod1]
    _ = dyy := one_mul dyy

/-- Helper: in ANY exponent-4 group `G`, `comm b (a * a) ∈ lcs G 2` (`γ_3`). -/
theorem exp4_comm_b_asq_mem_lcs2 (a b : G) :
    (lcs G 2).carrier (comm b (a * a)) := by
  let N := lcs G 2
  have hN : IsNormalSubgrp N := lcs_normal 2
  let π : G → QuotG N hN := quotMk hN
  have h : π (comm b (a * a)) = 1 := by
    rw [comm_mul_right b a a]
    change π (comm b a) * π (conj a (comm b a)) = 1
    have hba : (lcs G 1).carrier (comm b a) := lcs_comm_mem 0 trivial a
    have hconj : π (conj a (comm b a)) = π (comm b a) := by
      symm; rw [quotMk_eq_iff]
      have heq : (comm b a)⁻¹ * conj a (comm b a) = comm (comm b a)⁻¹ a := by
        unfold conj comm; rw [inv_inv]; simp only [mul_assoc]
      rw [heq]; exact lcs_comm_mem 1 ((lcs G 1).inv_mem hba) a
    rw [hconj]
    have hsq := exp4_comm_sq_mem_lcs2 b a
    have hm : N.carrier (1⁻¹ * (comm b a * comm b a)) := by rw [inv_one, one_mul]; exact hsq
    exact ((quotMk_eq_iff hN _ _).mpr hm).symm
  have hm := (quotMk_eq_iff hN 1 (comm b (a * a))).mp h.symm
  rw [inv_one, one_mul] at hm; exact hm

/-- Helper: `[b, a^2] ≡ [b, a, a] (mod γ_4)` in ANY exponent-4 group! -/
theorem exp4_b_asq_eq_ca_mod_lcs3 (a b : G) :
    quotMk (lcs_normal 3) (comm b (a * a)) =
      quotMk (lcs_normal 3) (comm (comm b a) a) := by
  let N := lcs G 3
  have hN : IsNormalSubgrp N := lcs_normal 3
  let π : G → QuotG N hN := quotMk hN
  let c := comm b a
  have hc_sq : π c * π c = 1 := by
    have hm : N.carrier (1⁻¹ * (c * c)) := by
      rw [inv_one, one_mul]; exact exp4_comm_sq_mem_lcs3 b a
    exact ((quotMk_eq_iff hN _ _).mpr hm).symm
  have hca_lcs : (lcs G 2).carrier (comm c a) := lcs_comm_mem 1 (lcs_comm_mem 0 trivial a) a
  have hca_c : π (comm c a) * π c = π c * π (comm c a) :=
    (lcs_quot_central 2 hca_lcs c).symm
  have hca_sq : π (comm c a) * π (comm c a) = 1 := by
    have hm : N.carrier (1⁻¹ * (comm c a * comm c a)) := by
      rw [inv_one, one_mul]; exact exp4_lcs_sq_mem_next 2 (by decide) _ hca_lcs
    exact ((quotMk_eq_iff hN _ _).mpr hm).symm
  have hconj : π (conj a c) = π (comm c a) * π c := by
    have heq : conj a c = comm a c * c := by
      unfold conj comm; simp only [mul_assoc, mul_left_inv, mul_one]
    rw [heq]
    change π (comm a c) * π c = π (comm c a) * π c
    have hinv : π (comm a c) = (π (comm c a))⁻¹ := by
      change π (comm a c) = π (comm c a)⁻¹; rw [comm_inv_swap c a]
    have hself : (π (comm c a))⁻¹ = π (comm c a) := (inv_eq_of_mul_eq_one hca_sq).symm
    rw [hinv, hself]
  change π (comm b (a * a)) = π (comm c a)
  rw [comm_mul_right b a a]
  change π c * π (conj a c) = π (comm c a)
  rw [hconj, hca_c, ← mul_assoc, hc_sq, one_mul]

/-- Helper: for ANY `u ∈ lcs G k` (`k ≥ 1`) and `a : G`, `[u, a^2] ∈ lcs G (k + 2)`. -/
theorem exp4_comm_asq_mem_add2 (k : Nat) (hk : 1 ≤ k) {u : G}
    (hu : (lcs G k).carrier u) (a : G) :
    (lcs G (k + 2)).carrier (comm u (a * a)) := by
  let N := lcs G (k + 2)
  have hN : IsNormalSubgrp N := lcs_normal (k + 2)
  have h : quotMk hN (comm u (a * a)) = 1 := by
    rw [lcs_comm_mul_right_mod k a a hu]
    have hsq := exp4_lcs_sq_mem_next (k + 1) (by omega) _ (lcs_comm_mem k hu a)
    have hm : N.carrier (1⁻¹ * (comm u a * comm u a)) := by rw [inv_one, one_mul]; exact hsq
    exact ((quotMk_eq_iff hN _ _).mpr hm).symm
  have hm := (quotMk_eq_iff hN 1 (comm u (a * a))).mp h.symm
  rw [inv_one, one_mul] at hm; exact hm

/-- **Universal Theorem `R1` (`exp4_caaa_eq_cabb_mod_lcs5`)**:
    In ANY exponent-4 group `G`, for ALL `a, b : G`:
    **`[[[b, a], a], a, a] ≡ [[[b, a], a], b, b] (mod lcs G 5)`** (`γ_6(G)`)! -/
theorem exp4_caaa_eq_cabb_mod_lcs5 (a b : G) :
    let c := comm b a
    quotMk (lcs_normal 5) (comm (comm (comm c a) a) a) =
      quotMk (lcs_normal 5) (comm (comm (comm c a) b) b) := by
  let N := lcs G 5
  have hN : IsNormalSubgrp N := lcs_normal 5
  let π : G → QuotG N hN := quotMk hN
  let x := a * a
  let c := comm b a
  let ca := comm c a
  let d := comm b x
  have hc_lcs1 : (lcs G 1).carrier c := lcs_comm_mem 0 trivial a
  have hca_lcs2 : (lcs G 2).carrier ca := lcs_comm_mem 1 hc_lcs1 a
  have hd_lcs2 : (lcs G 2).carrier d := exp4_comm_b_asq_mem_lcs2 a b
  have hdx_lcs4 : (lcs G 4).carrier (comm d x) := exp4_comm_asq_mem_add2 2 (by decide) hd_lcs2 a
  have hdy_lcs3 : (lcs G 3).carrier (comm d b) := lcs_comm_mem 2 hd_lcs2 b
  have hdyy_lcs4 : (lcs G 4).carrier (comm (comm d b) b) := lcs_comm_mem 3 hdy_lcs3 b
  have hsq1 : ∀ (z : G), (lcs G 5).carrier (z * z) → π z * π z = 1 := by
    intro z hz2
    have hm : N.carrier (1⁻¹ * (z * z)) := by rw [inv_one, one_mul]; exact hz2
    exact ((quotMk_eq_iff hN _ _).mpr hm).symm
  have hcomm1 : ∀ (i j : Nat) (_hi : 5 ≤ i + j + 1) (u v : G),
      (lcs G i).carrier u → (lcs G j).carrier v → π u * π v = π v * π u := by
    intro i j hi u v hu hv
    change π (u * v) = π (v * u)
    rw [quotMk_eq_iff]
    have hswap : (u * v)⁻¹ * (v * u) = comm v⁻¹ u⁻¹ := by
      unfold comm; rw [mul_inv_rev, inv_inv, inv_inv]; simp only [mul_assoc]
    rw [hswap]
    exact lcs_le_of_le (by omega)
      (lcs_comm_lcs_mem j i v⁻¹ u⁻¹ ((lcs G j).inv_mem hv) ((lcs G i).inv_mem hu))
  have hdy_x : π (comm d b) * π x = π x * π (comm d b) := by
    change π (comm d b * x) = π (x * comm d b)
    rw [quotMk_eq_iff]
    have hswap : (comm d b * x)⁻¹ * (x * comm d b) = comm x⁻¹ (comm d b)⁻¹ := by
      unfold comm; rw [mul_inv_rev, inv_inv, inv_inv]; simp only [mul_assoc]
    rw [hswap]
    have heq : comm x⁻¹ (comm d b)⁻¹ = (comm (comm d b)⁻¹ x⁻¹)⁻¹ := (comm_inv_swap _ _).symm
    rw [heq]
    apply N.inv_mem
    have hxinv : x⁻¹ = a * a := exp4_sq_inv a
    rw [hxinv]
    exact exp4_comm_asq_mem_add2 3 (by decide) ((lcs G 3).inv_mem hdy_lcs3) a
  -- Step 1: d * d = [d, b, b] in G / γ_6
  have hdd_eq_dyy : π (d * d) = π (comm (comm d b) b) :=
    exp4_sq_mul_eq_dyy_abstract (x := π x) (y := π b)
      (lcs_quot_central 4 hdx_lcs4 x).symm
      (lcs_quot_central 4 hdx_lcs4 b).symm
      (lcs_quot_central 4 hdx_lcs4 d).symm
      (lcs_quot_central 4 hdx_lcs4 (comm d b)).symm
      (lcs_quot_central 4 hdx_lcs4 (comm (comm d b) b)).symm
      (hsq1 _ (exp4_lcs_sq_mem_next 4 (by decide) _ hdx_lcs4))
      hdy_x
      (hcomm1 3 2 (by decide) _ _ hdy_lcs3 hd_lcs2)
      (hsq1 _ (exp4_lcs_sq_mem_add2 3 (by decide) _ hdy_lcs3))
      (lcs_quot_central 4 hdyy_lcs4 x).symm
      (lcs_quot_central 4 hdyy_lcs4 b).symm
      (lcs_quot_central 4 hdyy_lcs4 d).symm
      (lcs_quot_central 4 hdyy_lcs4 (comm d b)).symm
      (hsq1 _ (exp4_lcs_sq_mem_next 4 (by decide) _ hdyy_lcs4))
  -- Step 2: write d = ca * m with m ∈ lcs G 3
  let m := ca⁻¹ * d
  have hm_lcs3 : (lcs G 3).carrier m :=
    (quotMk_eq_iff (lcs_normal 3) ca d).mp (exp4_b_asq_eq_ca_mod_lcs3 a b).symm
  have hd_eq : d = ca * m := by
    change d = ca * (ca⁻¹ * d)
    rw [← mul_assoc, mul_right_inv, one_mul]
  -- Step 3: d * d = ca * ca in G / γ_6 (since [ca, m] ∈ γ_7 ⊆ γ_6 and m^2 ∈ γ_6)
  have hdd_eq_caca : π (d * d) = π (ca * ca) := by
    rw [hd_eq]
    have hcm : π m * π ca = π ca * π m := hcomm1 3 2 (by decide) m ca hm_lcs3 hca_lcs2
    have hm2 : π m * π m = 1 := hsq1 m (exp4_lcs_sq_mem_add2 3 (by decide) m hm_lcs3)
    change (π ca * π m) * (π ca * π m) = π ca * π ca
    calc (π ca * π m) * (π ca * π m)
        = π ca * (π m * π ca) * π m := by simp only [mul_assoc]
      _ = π ca * (π ca * π m) * π m := by rw [hcm]
      _ = (π ca * π ca) * (π m * π m) := by simp only [mul_assoc]
      _ = π ca * π ca := by rw [hm2, mul_one]
  -- Step 4: [d, b, b] = [ca, b, b] in G / γ_6
  have hdy_eq : quotMk (lcs_normal 4) (comm d b) = quotMk (lcs_normal 4) (comm ca b) := by
    rw [hd_eq]
    rw [lcs_comm_mul_left_mod 2 b hca_lcs2 (lcs_antitone 2 m hm_lcs3)]
    have hmb1 : quotMk (lcs_normal 4) (comm m b) = 1 := by
      have hm' : (lcs G 4).carrier (1⁻¹ * comm m b) := by
        rw [inv_one, one_mul]; exact lcs_comm_mem 3 hm_lcs3 b
      exact ((quotMk_eq_iff (lcs_normal 4) _ _).mpr hm').symm
    exact hmb1 ▸ mul_one _
  let m2 := (comm ca b)⁻¹ * comm d b
  have hm2_lcs4 : (lcs G 4).carrier m2 :=
    (quotMk_eq_iff (lcs_normal 4) (comm ca b) (comm d b)).mp hdy_eq.symm
  have hdb_eq : comm d b = comm ca b * m2 := by
    change comm d b = comm ca b * ((comm ca b)⁻¹ * comm d b)
    rw [← mul_assoc, mul_right_inv, one_mul]
  have hdyy_eq_cabb : π (comm (comm d b) b) = π (comm (comm ca b) b) := by
    rw [hdb_eq]
    dsimp only [π]
    rw [lcs_comm_mul_left_mod 3 b (lcs_comm_mem 2 hca_lcs2 b) (lcs_antitone 3 m2 hm2_lcs4)]
    have hm2b1 : π (comm m2 b) = 1 := by
      have hm' : N.carrier (1⁻¹ * comm m2 b) := by
        rw [inv_one, one_mul]; exact lcs_comm_mem 4 hm2_lcs4 b
      exact ((quotMk_eq_iff hN _ _).mpr hm').symm
    change π (comm (comm ca b) b) * π (comm m2 b) = π (comm (comm ca b) b)
    rw [hm2b1, mul_one]
  -- Step 5: chain caaa = ca^2 = d^2 = [d, b, b] = [ca, b, b]!
  have hcaaa_eq_caca : π (comm (comm ca a) a) = π (ca * ca) :=
    (exp4_ca_sq_eq_caaa_mod_lcs5 a b).symm
  exact hcaaa_eq_caca.trans (hdd_eq_caca.symm.trans (hdd_eq_dyy.trans hdyy_eq_cabb))

/-- **Universal Theorem `R4` (`exp4_cbbb_eq_cbaa_mod_lcs5`)**:
    In ANY exponent-4 group `G`, for ALL `a, b : G`:
    **`[[[b, a], b], b, b] ≡ [[[b, a], b], a, a] (mod lcs G 5)`** (by `a ↔ b` symmetry + `[a,b] = [b,a]⁻¹`)! -/
theorem exp4_cbbb_eq_cbaa_mod_lcs5 (a b : G) :
    let c := comm b a
    quotMk (lcs_normal 5) (comm (comm (comm c b) b) b) =
      quotMk (lcs_normal 5) (comm (comm (comm c b) a) a) := by
  have hswap := exp4_caaa_eq_cabb_mod_lcs5 b a
  -- comm a b = (comm b a)⁻¹; in G / γ_6 every weight-5 commutator is its own inverse
  have hinv_comm : ∀ (k : Nat) (hk : 1 ≤ k) (u v : G),
      (lcs G k).carrier u →
      quotMk (lcs_normal (k + 2)) (comm u⁻¹ v) =
        (quotMk (lcs_normal (k + 2)) (comm u v))⁻¹ :=
    fun k _ u v hu => lcs_comm_inv_left_mod k v hu
  have hself : ∀ (z : G), (lcs G 4).carrier z →
      (quotMk (lcs_normal 5) z)⁻¹ = quotMk (lcs_normal 5) z := by
    intro z hz
    have hsq : quotMk (lcs_normal 5) z * quotMk (lcs_normal 5) z = 1 := by
      have hm : (lcs G 5).carrier (1⁻¹ * (z * z)) := by
        rw [inv_one, one_mul]; exact exp4_lcs_sq_mem_next 4 (by decide) z hz
      exact ((quotMk_eq_iff (lcs_normal 5) _ _).mpr hm).symm
    exact (inv_eq_of_mul_eq_one hsq).symm
  let c := comm b a
  have hc_lcs1 : (lcs G 1).carrier c := lcs_comm_mem 0 trivial a
  have hcb_lcs2 : (lcs G 2).carrier (comm c b) := lcs_comm_mem 1 hc_lcs1 b
  have hcbb_lcs3 : (lcs G 3).carrier (comm (comm c b) b) := lcs_comm_mem 2 hcb_lcs2 b
  have hcba_lcs3 : (lcs G 3).carrier (comm (comm c b) a) := lcs_comm_mem 2 hcb_lcs2 a
  have hcomm_inv_eq : ∀ (k : Nat) (u u' v : G),
      (lcs G k).carrier u → (lcs G k).carrier u' →
      quotMk (lcs_normal (k + 1)) u' = (quotMk (lcs_normal (k + 1)) u)⁻¹ →
      quotMk (lcs_normal (k + 2)) (comm u' v) =
        (quotMk (lcs_normal (k + 2)) (comm u v))⁻¹ := by
    intro k u u' v hu hu' heq
    have hm : (lcs G (k + 1)).carrier (u⁻¹⁻¹ * u') := (quotMk_eq_iff (lcs_normal (k + 1)) u⁻¹ u').mp heq.symm
    let n := u⁻¹⁻¹ * u'
    have hu'_eq : u' = u⁻¹ * n := by
      change u' = u⁻¹ * (u⁻¹⁻¹ * u'); rw [← mul_assoc, mul_right_inv, one_mul]
    rw [hu'_eq, lcs_comm_mul_left_mod k v ((lcs G k).inv_mem hu) (lcs_antitone k n hm)]
    have hn1 : quotMk (lcs_normal (k + 2)) (comm n v) = 1 := by
      have hm' : (lcs G (k + 2)).carrier (1⁻¹ * comm n v) := by
        rw [inv_one, one_mul]; exact lcs_comm_mem (k + 1) hm v
      exact ((quotMk_eq_iff (lcs_normal (k + 2)) _ _).mpr hm').symm
    rw [hn1, mul_one, lcs_comm_inv_left_mod k v hu]
  have h1 : quotMk (lcs_normal 2) (comm a b) = (quotMk (lcs_normal 2) c)⁻¹ := by
    change quotMk (lcs_normal 2) (comm a b) = quotMk (lcs_normal 2) c⁻¹
    rw [comm_inv_swap b a]
  have h2 := hcomm_inv_eq 1 c (comm a b) b hc_lcs1 (lcs_comm_mem 0 trivial b) h1
  have h3 := hcomm_inv_eq 2 (comm c b) (comm (comm a b) b) b hcb_lcs2
    (lcs_comm_mem 1 (lcs_comm_mem 0 trivial b) b) h2
  have h4 := hcomm_inv_eq 3 (comm (comm c b) b) (comm (comm (comm a b) b) b) b hcbb_lcs3
    (lcs_comm_mem 2 (lcs_comm_mem 1 (lcs_comm_mem 0 trivial b) b) b) h3
  have h3' := hcomm_inv_eq 2 (comm c b) (comm (comm a b) b) a hcb_lcs2
    (lcs_comm_mem 1 (lcs_comm_mem 0 trivial b) b) h2
  have h4' := hcomm_inv_eq 3 (comm (comm c b) a) (comm (comm (comm a b) b) a) a hcba_lcs3
    (lcs_comm_mem 2 (lcs_comm_mem 1 (lcs_comm_mem 0 trivial b) b) a) h3'
  have hlhs : quotMk (lcs_normal 5) (comm (comm (comm (comm a b) b) b) b) =
      quotMk (lcs_normal 5) (comm (comm (comm c b) b) b) :=
    h4.trans (hself _ (lcs_comm_mem 3 hcbb_lcs3 b))
  have hrhs : quotMk (lcs_normal 5) (comm (comm (comm (comm a b) b) a) a) =
      quotMk (lcs_normal 5) (comm (comm (comm c b) a) a) :=
    h4'.trans (hself _ (lcs_comm_mem 3 hcba_lcs3 a))
  exact hlhs.symm.trans (hswap.trans hrhs)

end Class5Rels
end BurnsideFiniteness
