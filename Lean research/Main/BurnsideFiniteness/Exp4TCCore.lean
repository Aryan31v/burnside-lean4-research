/-
  Exp4TCCore.lean - Proof-Carrying Todd-Coxeter Engine for Exponent-4 Groups.
  Pure Lean 4.37.0 (no Mathlib, zero sorry, zero native_decide, zero custom axioms).

  Every generated edge/equality proof in a Todd-Coxeter certificate reduces to
  one of 8 O(1)-checked kernel lemmas:
    1. `edge_inv`   : u * g = v → v * g⁻¹ = u
    2. `edge_cong`  : u' = u → u * g = v → v = v' → u' * g = v'
    3. `eq_sym`     : u = v → v = u
    4. `eq_trans`   : u = v → v = w → u = w
    5. `col_eq`     : u1 = u2 → u1 * g = v1 → u2 * g = v2 → v1 = v2
    6. `col_inv_eq` : u1 * g = v1 → v2 * g⁻¹ = u2 → v1 = v2 → u1 = u2
    7. `rel_list`   : closed path along `base^4` implies `c = f` (list match is `rfl`!)
    8. `ded_list`   : forward+backward paths along `base^4` missing `g` imply `f * g = b` (list match is `rfl`!)
-/
import CoreGroup
import Exp4

namespace BurnsideFiniteness

/-- Four-letter generator alphabet for 2-generated groups `<a, b>`. -/
inductive TCGen where
  | a | A | b | B
  deriving DecidableEq, Repr

/-- Formal inverse of a generator letter. -/
def TCGen.inv : TCGen → TCGen
  | .a => .A
  | .A => .a
  | .b => .B
  | .B => .b

/-- Evaluate a generator letter in a group `G` with generators `a, b`. -/
def TCGen.eval {G : Type u} [MyGroup G] (a b : G) : TCGen → G
  | .a => a
  | .A => a⁻¹
  | .b => b
  | .B => b⁻¹

theorem TCGen.eval_inv {G : Type u} [MyGroup G] (a b : G) (g : TCGen) :
    g.inv.eval a b = (g.eval a b)⁻¹ := by
  cases g with
  | a => rfl
  | A => exact (inv_inv a).symm
  | b => rfl
  | B => exact (inv_inv b).symm

/-- Formal inverse of a word. -/
def invW (w : List TCGen) : List TCGen :=
  w.reverse.map TCGen.inv

/-- Evaluate a word in `G`. -/
def evalW {G : Type u} [MyGroup G] (a b : G) : List TCGen → G
  | [] => 1
  | g :: gs => g.eval a b * evalW a b gs

theorem evalW_nil {G : Type u} [MyGroup G] (a b : G) :
    evalW a b [] = 1 := rfl

theorem evalW_cons {G : Type u} [MyGroup G] (a b : G) (g : TCGen) (gs : List TCGen) :
    evalW a b (g :: gs) = g.eval a b * evalW a b gs := rfl

theorem evalW_singleton {G : Type u} [MyGroup G] (a b : G) (g : TCGen) :
    evalW a b [g] = g.eval a b := by
  simp only [evalW, mul_one]

theorem evalW_append {G : Type u} [MyGroup G] (a b : G) (u v : List TCGen) :
    evalW a b (u ++ v) = evalW a b u * evalW a b v := by
  induction u with
  | nil => simp only [List.nil_append, evalW, one_mul]
  | cons g gs ih =>
    simp only [List.cons_append, evalW, ih, mul_assoc]

theorem evalW_invW {G : Type u} [MyGroup G] (a b : G) (w : List TCGen) :
    evalW a b (invW w) = (evalW a b w)⁻¹ := by
  unfold invW
  induction w with
  | nil => simp only [List.reverse_nil, List.map_nil, evalW, inv_one]
  | cons g gs ih =>
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    rw [evalW_append, ih, evalW_singleton, TCGen.eval_inv]
    rw [evalW_cons, mul_inv_rev]

theorem evalW_four_eq_one {G : Type u} [Exp4Group G] (a b : G) (w : List TCGen) :
    evalW a b (w ++ w ++ w ++ w) = 1 := by
  rw [evalW_append, evalW_append, evalW_append]
  have h := exp4_sq_sq (evalW a b w)
  simpa only [mul_assoc] using h

/-! ### The 8 O(1)-checked Todd-Coxeter proof-step combinators -/

/-- Path base case: empty word stays at `c`. -/
theorem path_nil {G : Type u} [MyGroup G] (a b : G) (c : G) :
    c * evalW a b [] = c := by
  simp only [evalW, mul_one]

/-- Path step: extend `c * evalW p = m` by an edge `m * g = f`. -/
theorem path_step {G : Type u} [MyGroup G] (a b : G) {c m f : G} {p : List TCGen} {g : TCGen}
    (hp : c * evalW a b p = m) (he : m * g.eval a b = f) :
    c * evalW a b (p ++ [g]) = f := by
  rw [evalW_append, evalW_singleton, ← mul_assoc, hp, he]

/-- (1) Inverse edge: `u * g = v → v * g⁻¹ = u`. -/
theorem tc_inv {G : Type u} [MyGroup G] (a b : G) {u v : G} {g : TCGen}
    (he : u * g.eval a b = v) : v * g.inv.eval a b = u := by
  rw [TCGen.eval_inv, ← he, mul_assoc, mul_right_inv, mul_one]

/-- (2) Congruence edge: `u' = u → u * g = v → v = v' → u' * g = v'`. -/
theorem tc_cong {G : Type u} [MyGroup G] (a b : G) {u' u v v' : G} {g : TCGen}
    (hu : u' = u) (he : u * g.eval a b = v) (hv : v = v') : u' * g.eval a b = v' := by
  rw [hu, he, hv]

/-- (3) Symmetry. -/
theorem tc_sym {G : Type u} {u v : G} (h : u = v) : v = u := h.symm

/-- (4) Transitivity. -/
theorem tc_trans {G : Type u} {u v w : G} (h1 : u = v) (h2 : v = w) : u = w := h1.trans h2

/-- (5) Collision merge: `u1 = u2`, `u1 * g = v1`, `u2 * g = v2` ⇒ `v1 = v2`. -/
theorem tc_col {G : Type u} [MyGroup G] (a b : G) {u1 u2 v1 v2 : G} {g : TCGen}
    (hu : u1 = u2) (h1 : u1 * g.eval a b = v1) (h2 : u2 * g.eval a b = v2) : v1 = v2 := by
  rw [← h1, hu, h2]

/-- (6) Inverse collision merge: `u1 * g = v1`, `v2 * g⁻¹ = u2`, `v1 = v2` ⇒ `u1 = u2`. -/
theorem tc_col_i {G : Type u} [MyGroup G] (a b : G) {u1 u2 v1 v2 : G} {g : TCGen}
    (h1 : u1 * g.eval a b = v1) (h2 : v2 * g.inv.eval a b = u2) (hv : v1 = v2) : u1 = u2 := by
  rw [← h2, ← hv, TCGen.eval_inv, ← h1, mul_assoc, mul_right_inv, mul_one]

/-- (7) Relator merge: closed path along `base^4` from `c` to `f` implies `c = f`. -/
theorem tc_rel {G : Type u} [Exp4Group G] (a b : G) {c f : G}
    (p base : List TCGen)
    (hp : c * evalW a b p = f)
    (hm : p = base ++ base ++ base ++ base) : c = f := by
  rw [← hp, hm, evalW_four_eq_one, mul_one]

/-- (8) Relator deduction: forward path `p` to `f` and backward path `q` to `b_end`
    with `p ++ [g] ++ invW q = base^4` implies `f * g = b_end`. -/
theorem tc_ded {G : Type u} [Exp4Group G] (a b : G) {c f b_end : G}
    (p q base : List TCGen) (g : TCGen)
    (hp : c * evalW a b p = f)
    (hq : c * evalW a b q = b_end)
    (hm : p ++ [g] ++ invW q = base ++ base ++ base ++ base) :
    f * g.eval a b = b_end := by
  have h1 : evalW a b (p ++ [g] ++ invW q) = 1 := by
    rw [hm]; exact evalW_four_eq_one a b base
  rw [evalW_append, evalW_append, evalW_singleton, evalW_invW] at h1
  have hpg : evalW a b p * g.eval a b = evalW a b q := by
    calc evalW a b p * g.eval a b
        = (evalW a b p * g.eval a b) * ((evalW a b q)⁻¹ * evalW a b q) := by
            rw [mul_left_inv, mul_one]
      _ = ((evalW a b p * g.eval a b) * (evalW a b q)⁻¹) * evalW a b q := by
            simp only [mul_assoc]
      _ = evalW a b q := by rw [h1, one_mul]
  calc f * g.eval a b
      = (c * evalW a b p) * g.eval a b := by rw [← hp]
    _ = c * (evalW a b p * g.eval a b) := by simp only [mul_assoc]
    _ = c * evalW a b q := by rw [hpg]
    _ = b_end := hq

/-! ### Final Closure Theorem: a closed finite list contains the entire subgroup `<a, b>`. -/

/-- If `live` contains `1` and is closed under right multiplication by `a, a⁻¹, b, b⁻¹`,
    then EVERY word in `<a, b>` evaluates into `live`! -/
theorem tc_word_mem_live {G : Type u} [MyGroup G] (a b : G) (live : List G)
    (h1 : 1 ∈ live)
    (hclosed : ∀ x ∈ live, x * a ∈ live ∧ x * a⁻¹ ∈ live ∧ x * b ∈ live ∧ x * b⁻¹ ∈ live)
    (w : List TCGen) : evalW a b w ∈ live := by
  have aux : ∀ (acc : G), acc ∈ live → ∀ (u : List TCGen), acc * evalW a b u ∈ live := by
    intro acc hacc u
    induction u generalizing acc with
    | nil =>
      simp only [evalW, mul_one]; exact hacc
    | cons g gs ih =>
      simp only [evalW, ← mul_assoc]
      apply ih
      have hc := hclosed acc hacc
      cases g with
      | a => exact hc.1
      | A => exact hc.2.1
      | b => exact hc.2.2.1
      | B => exact hc.2.2.2
  have := aux 1 h1 w
  rwa [one_mul] at this

/-- Predicate: `g` lies in the subgroup generated by `{a, b}` (reachable via a word in `TCGen`). -/
def InGen2 {G : Type u} [MyGroup G] (a b g : G) : Prop :=
  ∃ w : List TCGen, evalW a b w = g

/-- **Unconditional finiteness from a closed Todd-Coxeter witness!** -/
theorem tc_gen2_covered_of_closed {G : Type u} [MyGroup G] (a b : G) (live : List G)
    (h1 : 1 ∈ live)
    (hclosed : ∀ x ∈ live, x * a ∈ live ∧ x * a⁻¹ ∈ live ∧ x * b ∈ live ∧ x * b⁻¹ ∈ live) :
    ∀ g : G, InGen2 a b g → g ∈ live := by
  intro g ⟨w, hw⟩
  rw [← hw]
  exact tc_word_mem_live a b live h1 hclosed w

end BurnsideFiniteness
