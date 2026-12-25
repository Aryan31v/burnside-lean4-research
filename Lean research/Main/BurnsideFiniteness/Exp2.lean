/-
  Exp2.lean - Complete proof that every group of exponent 2 is abelian
  and that every m-generated exponent-2 group B(m,2) is finite with order ≤ 2^m.
  Zero sorry, zero extra axioms, Lean 4.37.0 pure kernel check.
-/
import CoreGroup

namespace BurnsideFiniteness

/-- A group of exponent 2: every element satisfies x * x = 1. -/
class Exp2Group (G : Type u) extends MyGroup G where
  sq_eq_one : ∀ x : G, x * x = 1

section Exp2Lemmas
variable {G : Type u} [Exp2Group G]

theorem exp2_sq (x : G) : x * x = 1 := Exp2Group.sq_eq_one x

theorem exp2_inv_eq_self (x : G) : x⁻¹ = x := by
  symm
  exact inv_eq_of_mul_eq_one (exp2_sq x)

theorem exp2_mul_comm (x y : G) : x * y = y * x := by
  have h1 : (x * y)⁻¹ = x * y := exp2_inv_eq_self (x * y)
  rw [mul_inv_rev, exp2_inv_eq_self, exp2_inv_eq_self] at h1
  exact h1.symm

theorem exp2_comm_eq_one (x y : G) : comm x y = 1 :=
  comm_eq_one_of_mul_comm (exp2_mul_comm x y)

theorem exp2_conj_eq_self (g x : G) : conj g x = x := by
  simp only [conj, exp2_inv_eq_self]
  rw [exp2_mul_comm g x, mul_assoc, exp2_sq, mul_one]

/-- Fold a Boolean mask over a list of generators:
    each generator is included (true) or omitted (false). -/
def evalMask : List G → List Bool → G
  | [], _ => 1
  | _, [] => 1
  | g :: gs, b :: bs => (if b then g else 1) * evalMask gs bs

theorem evalMask_mul_singleton (gs : List G) (bs : List Bool) (g : G) (b : Bool)
    (hlen : bs.length = gs.length) :
    evalMask (gs ++ [g]) (bs ++ [b]) = evalMask gs bs * (if b then g else 1) := by
  induction gs generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [evalMask, one_mul, mul_one]
    | cons b' bs' => simp at hlen
  | cons x xs ih =>
    cases bs with
    | nil => simp at hlen
    | cons b' bs' =>
      have hlen' : bs'.length = xs.length := Nat.succ.inj hlen
      simp [evalMask, ih bs' hlen', mul_assoc]

/-- Evaluation of any word over a generator list (indices into `gens`). -/
def evalGenList (gens : List G) (w : List (Fin gens.length)) : G :=
  w.foldr (fun i acc => gens.get i * acc) 1

/-- Toggle membership of a single generator index in a Bool mask. -/
def flipBit (idx : Nat) : List Bool → List Bool
  | [] => []
  | b :: bs =>
    if idx == 0 then (!b) :: bs else b :: flipBit (idx - 1) bs

theorem flipBit_length (idx : Nat) (bs : List Bool) :
    (flipBit idx bs).length = bs.length := by
  induction bs generalizing idx with
  | nil => rfl
  | cons b bs ih =>
    cases idx with
    | zero => simp [flipBit]
    | succ k => simp [flipBit, ih k]

theorem evalMask_flipBit (gs : List G) (bs : List Bool) (i : Fin gs.length)
    (hlen : bs.length = gs.length) :
    gs.get i * evalMask gs bs = evalMask gs (flipBit i.val bs) := by
  induction gs generalizing bs with
  | nil => exact Fin.elim0 i
  | cons g gs ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : bs.length = gs.length := Nat.succ.inj hlen
      cases i using Fin.cases with
      | zero =>
        simp only [List.get_eq_getElem, List.getElem_cons_zero, Fin.val_zero, flipBit, beq_self_eq_true, ↓reduceIte, evalMask]
        cases b
        · simp [one_mul]
        · simp [← mul_assoc, exp2_sq, one_mul]
      | succ j =>
        simp only [List.get_eq_getElem, List.getElem_cons_succ, Fin.val_succ, flipBit, evalMask]
        have hne : (j.val + 1 == 0) = false := rfl
        have hsub : j.val + 1 - 1 = j.val := Nat.add_sub_cancel j.val 1
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hsub, evalMask]
        have hcomm : gs[j.val] * (if b then g else 1) = (if b then g else 1) * gs[j.val] :=
          exp2_mul_comm _ _
        rw [← mul_assoc, hcomm, mul_assoc]
        exact congrArg ((if b then g else 1) * ·) (ih bs j hlen')

/-- All Bool lists of length n. -/
def allMasks : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let rest := allMasks n
    rest.map (false :: ·) ++ rest.map (true :: ·)

theorem allMasks_length (n : Nat) : (allMasks n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [allMasks, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]

theorem mem_allMasks_of_length (bs : List Bool) : bs ∈ allMasks bs.length := by
  induction bs with
  | nil => simp [allMasks]
  | cons b bs ih =>
    simp only [List.length_cons, allMasks, List.mem_append, List.mem_map]
    cases b
    · left; exact ⟨bs, ih, rfl⟩
    · right; exact ⟨bs, ih, rfl⟩

/-- **Theorem (B(m,2) Finiteness & Exact Upper Bound ≤ 2^m)**:
    Every element expressible as a word in `gens` lies in the finite image of
    `allMasks gens.length`, which has cardinality exactly `2 ^ gens.length`. -/
theorem exp2_word_in_mask_image (gens : List G) (w : List (Fin gens.length)) :
    ∃ bs : List Bool, bs.length = gens.length ∧ evalGenList gens w = evalMask gens bs := by
  induction w with
  | nil =>
    refine ⟨List.replicate gens.length false, List.length_replicate, ?_⟩
    induction gens with
    | nil => rfl
    | cons g gs ih =>
      simp only [evalGenList, List.foldr_nil, List.length_cons, List.replicate_succ, evalMask, Bool.false_eq_true, ↓reduceIte, one_mul] at ih ⊢
      exact ih
  | cons i ws ih =>
    rcases ih with ⟨bs, hlen, heq⟩
    refine ⟨flipBit i.val bs, by rw [flipBit_length, hlen], ?_⟩
    change gens.get i * evalGenList gens ws = evalMask gens (flipBit i.val bs)
    rw [heq]
    exact evalMask_flipBit gens bs i hlen

theorem exp2_B_m_2_finite_bound (gens : List G) (w : List (Fin gens.length)) :
    evalGenList gens w ∈ (allMasks gens.length).map (evalMask gens) := by
  rcases exp2_word_in_mask_image gens w with ⟨bs, hlen, heq⟩
  rw [heq]
  apply List.mem_map_of_mem
  rw [← hlen]
  exact mem_allMasks_of_length bs

theorem exp2_B_m_2_list_card (gens : List G) :
    ((allMasks gens.length).map (evalMask gens)).length = 2 ^ gens.length := by
  rw [List.length_map, allMasks_length]

end Exp2Lemmas

end BurnsideFiniteness
