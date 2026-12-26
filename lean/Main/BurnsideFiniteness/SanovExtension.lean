/-
  SanovExtension.lean - Finite-index coset product cover (G/G^2 + G^2 => G finite)
  and complete proof that every m-generated abelian exponent-4 group is finite
  with explicit upper bound ≤ 4^m.
  Pure Lean 4.37.0 kernel-verified (no Mathlib, zero sorry, zero native_decide).
-/
import CoreGroup
import Exp2
import Exp4
import SanovQuotient

namespace BurnsideFiniteness

section FiniteIndexBridge
variable {G : Type u} [MyGroup G]

/-- Explicit Cartesian product cover `reps × subElems` mapped via group multiplication. -/
def productCover (reps subElems : List G) : List G :=
  reps.flatMap (fun r => subElems.map (fun n => r * n))

theorem productCover_length (reps subElems : List G) :
    (productCover reps subElems).length = reps.length * subElems.length := by
  induction reps with
  | nil => simp [productCover]
  | cons r rs ih =>
    change (subElems.map (fun n => r * n) ++ productCover rs subElems).length =
      (rs.length + 1) * subElems.length
    rw [List.length_append, List.length_map, ih, Nat.succ_mul, Nat.add_comm]

theorem mem_productCover {reps subElems : List G} {r n : G}
    (hr : r ∈ reps) (hn : n ∈ subElems) :
    r * n ∈ productCover reps subElems := by
  unfold productCover
  rw [List.mem_flatMap]
  exact ⟨r, hr, List.mem_map_of_mem hn⟩

/-- **Finite-Index Finiteness Bridge**:
    If `reps` covers every left coset of a subgroup `N` and `subElems` covers `N`,
    then `productCover reps subElems` (of size `reps.length * subElems.length`) covers `G`. -/
theorem finite_of_cosets_and_subgroup (N : Subgrp G) (reps subElems : List G)
    (hcosets : ∀ x : G, ∃ r ∈ reps, ∃ n : G, N.carrier n ∧ x = r * n)
    (hsub : ∀ n : G, N.carrier n → n ∈ subElems)
    (x : G) :
    x ∈ productCover reps subElems := by
  rcases hcosets x with ⟨r, hr, n, hn, rfl⟩
  exact mem_productCover hr (hsub n hn)

end FiniteIndexBridge

section SanovSqFiniteBridge
variable {G : Type u} [Exp4Group G]

/-- **Sanov Reduction Theorem (`G^2` finite ⇒ `G` finite)**:
    If `G^2` is covered by a finite list `sqElems` and `reps` represents the `G / G^2`
    cosets (of which there are at most `2^m` by `SanovQuotient.lean`), then every element
    of `G` lies in `productCover reps sqElems`, of cardinality `reps.length * sqElems.length`. -/
theorem sanov_finite_of_sqSubgrp_finite (reps sqElems : List G)
    (hreps : ∀ x : G, ∃ r ∈ reps, sqRel r x)
    (hsq : ∀ n : G, InSqSubgrp n → n ∈ sqElems)
    (x : G) :
    x ∈ productCover reps sqElems := by
  apply finite_of_cosets_and_subgroup (sqSubgrp G) reps sqElems
  · intro y
    rcases hreps y with ⟨r, hr, hrel⟩
    refine ⟨r, hr, r⁻¹ * y, ?_, ?_⟩
    · have hinv : InSqSubgrp (r * y⁻¹)⁻¹ := InSqSubgrp.inv hrel
      rw [mul_inv_rev, inv_inv] at hinv
      have hconj := InSqSubgrp.conj_mem r⁻¹ hinv
      have heq : conj r⁻¹ (y * r⁻¹) = r⁻¹ * y := by
        unfold conj
        simp only [inv_inv, mul_assoc, mul_left_inv, mul_one]
      rw [heq] at hconj
      exact hconj
    · rw [← mul_assoc, mul_right_inv, one_mul]
  · exact hsq

end SanovSqFiniteBridge

section AbelianExp4Bound
variable {G : Type u} [Exp4Group G]

/-- Evaluate a base-4 exponent vector `ds : List (Fin 4)` over a generator list. -/
def evalExp4 : List G → List (Fin 4) → G
  | [], _ => 1
  | _, [] => 1
  | g :: gs, d :: ds => gpow g d.val * evalExp4 gs ds

/-- Increment a single exponent entry modulo 4. -/
def incMod4 (idx : Nat) : List (Fin 4) → List (Fin 4)
  | [] => []
  | d :: ds =>
    if idx == 0 then ⟨(d.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ :: ds
    else d :: incMod4 (idx - 1) ds

theorem incMod4_length (idx : Nat) (ds : List (Fin 4)) :
    (incMod4 idx ds).length = ds.length := by
  induction ds generalizing idx with
  | nil => rfl
  | cons d ds ih =>
    cases idx with
    | zero => simp [incMod4]
    | succ k => simp [incMod4, ih k]

theorem evalExp4_incMod4 (hcomm : ∀ x y : G, x * y = y * x)
    (gs : List G) (ds : List (Fin 4)) (i : Fin gs.length)
    (hlen : ds.length = gs.length) :
    gs.get i * evalExp4 gs ds = evalExp4 gs (incMod4 i.val ds) := by
  induction gs generalizing ds with
  | nil => exact Fin.elim0 i
  | cons g gs ih =>
    cases ds with
    | nil => simp at hlen
    | cons d ds =>
      have hlen' : ds.length = gs.length := Nat.succ.inj hlen
      cases i using Fin.cases with
      | zero =>
        simp only [List.get_eq_getElem, List.getElem_cons_zero, Fin.val_zero, incMod4,
          beq_self_eq_true, ↓reduceIte, evalExp4]
        have hstep : g * gpow g d.val = gpow g ((d.val + 1) % 4) := by
          change gpow g (d.val + 1) = gpow g ((d.val + 1) % 4)
          exact exp4_gpow_mod4 g (d.val + 1)
        rw [← mul_assoc, hstep]
      | succ j =>
        simp only [List.get_eq_getElem, List.getElem_cons_succ, Fin.val_succ, incMod4, evalExp4]
        have hne : (j.val + 1 == 0) = false := rfl
        have hsub : j.val + 1 - 1 = j.val := Nat.add_sub_cancel j.val 1
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hsub, evalExp4]
        rw [← mul_assoc, hcomm gs[j.val] (gpow g d.val), mul_assoc]
        exact congrArg (gpow g d.val * ·) (ih ds j hlen')

/-- All base-4 digit lists of length `n` (total count = `4^n`). -/
def allExp4 : Nat → List (List (Fin 4))
  | 0 => [[]]
  | n + 1 =>
    let rest := allExp4 n
    rest.map (⟨0, by decide⟩ :: ·) ++
    rest.map (⟨1, by decide⟩ :: ·) ++
    rest.map (⟨2, by decide⟩ :: ·) ++
    rest.map (⟨3, by decide⟩ :: ·)

theorem allExp4_length (n : Nat) : (allExp4 n).length = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [allExp4, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem mem_allExp4_of_length (ds : List (Fin 4)) : ds ∈ allExp4 ds.length := by
  induction ds with
  | nil => simp [allExp4]
  | cons d ds ih =>
    have hlt := d.isLt
    have hcases : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3 := by omega
    simp only [List.length_cons, allExp4, List.mem_append, List.mem_map]
    rcases hcases with h0 | h1 | h2 | h3
    · left; left; left
      exact ⟨ds, ih, by cases d; simp_all⟩
    · left; left; right
      exact ⟨ds, ih, by cases d; simp_all⟩
    · left; right
      exact ⟨ds, ih, by cases d; simp_all⟩
    · right
      exact ⟨ds, ih, by cases d; simp_all⟩

/-- Evaluate a word over a generator list in any `Exp4Group`. -/
def evalGenList4 (gens : List G) (w : List (Fin gens.length)) : G :=
  w.foldr (fun i acc => gens.get i * acc) 1

theorem exp4_abelian_word_in_base4 (hcomm : ∀ x y : G, x * y = y * x)
    (gens : List G) (w : List (Fin gens.length)) :
    ∃ ds : List (Fin 4), ds.length = gens.length ∧ evalGenList4 gens w = evalExp4 gens ds := by
  induction w with
  | nil =>
    refine ⟨List.replicate gens.length ⟨0, by decide⟩, List.length_replicate, ?_⟩
    induction gens with
    | nil => rfl
    | cons g gs ih =>
      simp only [evalGenList4, List.foldr_nil, List.length_cons, List.replicate_succ,
        evalExp4, gpow_zero, one_mul] at ih ⊢
      exact ih
  | cons i ws ih =>
    rcases ih with ⟨ds, hlen, heq⟩
    refine ⟨incMod4 i.val ds, by rw [incMod4_length, hlen], ?_⟩
    change gens.get i * evalGenList4 gens ws = evalExp4 gens (incMod4 i.val ds)
    rw [heq]
    exact evalExp4_incMod4 hcomm gens ds i hlen

/-- **Theorem (Abelian Exponent-4 Finiteness Bound `≤ 4^m`)**:
    Every word in `m` generators of an abelian exponent-4 group lies in an
    explicit finite list of cardinality exactly `4^m`. -/
theorem exp4_abelian_finite_bound (hcomm : ∀ x y : G, x * y = y * x)
    (gens : List G) (w : List (Fin gens.length)) :
    evalGenList4 gens w ∈ (allExp4 gens.length).map (evalExp4 gens) := by
  rcases exp4_abelian_word_in_base4 hcomm gens w with ⟨ds, hlen, heq⟩
  rw [heq]
  apply List.mem_map_of_mem
  rw [← hlen]
  exact mem_allExp4_of_length ds

theorem exp4_abelian_list_card (gens : List G) :
    ((allExp4 gens.length).map (evalExp4 gens)).length = 4 ^ gens.length := by
  rw [List.length_map, allExp4_length]

end AbelianExp4Bound

end BurnsideFiniteness
