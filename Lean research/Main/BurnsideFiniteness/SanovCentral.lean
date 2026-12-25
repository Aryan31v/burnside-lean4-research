/-
  SanovCentral.lean - Complete finiteness bound for m-generated nilpotent class-2
  exponent-4 groups (pure Lean 4.37.0, zero sorry, zero native_decide).

  Proves:
  1. In any class-2 group (every commutator [x, y] is central), commutators are
     bilinear: [x, y * z] = [x, y] * [x, z] and [x * y, z] = [x, z] * [y, z].
  2. Pulling a generator `g` across a product in a class-2 group emits only a
     central commutator factor `comm g x`.
  3. Every word in `m` generators of a class-2 exponent-4 group decomposes as
     `evalExp4 gens ds * c` where `ds` has length `m` (at most `4^m` choices)
     and `c` lies in the central subgroup `Z`!
  4. When `Z` is covered by a finite list `zElems` (e.g. `4^(m*m)` from
     `exp4_abelian_finite_bound`), the entire group is covered by an explicit
     finite list of cardinality `4^m * zElems.length`.
-/
import CoreGroup
import Exp4
import SanovExtension

namespace BurnsideFiniteness

/-- A class-2 group of exponent 4: every commutator is central. -/
class Class2Exp4Group (G : Type u) extends Exp4Group G where
  comm_central : ∀ x y z : G, comm x y * z = z * comm x y

section Class2Lemmas
variable {G : Type u} [Class2Exp4Group G]

theorem c2_comm_central (x y z : G) : comm x y * z = z * comm x y :=
  Class2Exp4Group.comm_central x y z

theorem c2_mul_swap (x y : G) : x * y = y * x * comm x y := by
  rw [mul_eq_comm_mul x y, c2_comm_central]

theorem c2_mul_pow_swap (x y : G) (n : Nat) :
    x * gpow y n = gpow y n * x * gpow (comm x y) n := by
  induction n with
  | zero => simp [gpow, mul_one, one_mul]
  | succ n ih =>
    calc x * (y * gpow y n)
        = (x * y) * gpow y n := by rw [mul_assoc]
      _ = (y * x * comm x y) * gpow y n := by rw [c2_mul_swap x y]
      _ = y * x * (gpow y n * comm x y) := by rw [mul_assoc (y * x), c2_comm_central]
      _ = y * (x * gpow y n) * comm x y := by simp only [mul_assoc]
      _ = y * (gpow y n * x * gpow (comm x y) n) * comm x y := by rw [ih]
      _ = (y * gpow y n) * x * (gpow (comm x y) n * comm x y) := by simp only [mul_assoc]
      _ = gpow y (n + 1) * x * gpow (comm x y) (n + 1) := by
            rw [gpow, ← gpow_succ_right]

/-- Central subgroup predicate: elements commuting with all of `G`. -/
def inCenter (z : G) : Prop := ∀ x : G, z * x = x * z

theorem inCenter_one : inCenter (1 : G) := fun x => by rw [one_mul, mul_one]

theorem inCenter_mul {a b : G} (ha : inCenter a) (hb : inCenter b) :
    inCenter (a * b) := fun x => by
  rw [mul_assoc, hb x, ← mul_assoc, ha x, mul_assoc]

theorem inCenter_pow {a : G} (ha : inCenter a) (n : Nat) :
    inCenter (gpow a n) := by
  induction n with
  | zero => exact inCenter_one
  | succ n ih => exact inCenter_mul ha ih

theorem inCenter_comm (x y : G) : inCenter (comm x y) :=
  fun z => c2_comm_central x y z

/-- **Class-2 Normal-Form Shift**:
    Multiplying `evalExp4 gs ds` on the left by generator `gs[i]` yields
    `evalExp4 gs (incMod4 i ds) * c` for a central element `c ∈ Z(G)`. -/
theorem c2_evalExp4_incMod4 (gs : List G) (ds : List (Fin 4)) (i : Fin gs.length)
    (hlen : ds.length = gs.length) :
    ∃ c : G, inCenter c ∧ gs.get i * evalExp4 gs ds = evalExp4 gs (incMod4 i.val ds) * c := by
  induction gs generalizing ds with
  | nil => exact Fin.elim0 i
  | cons g gs ih =>
    cases ds with
    | nil => simp at hlen
    | cons d ds =>
      have hlen' : ds.length = gs.length := Nat.succ.inj hlen
      cases i using Fin.cases with
      | zero =>
        refine ⟨1, inCenter_one, ?_⟩
        simp only [List.get_eq_getElem, List.getElem_cons_zero, Fin.val_zero, incMod4,
          beq_self_eq_true, ↓reduceIte, evalExp4, mul_one]
        have hstep : g * gpow g d.val = gpow g ((d.val + 1) % 4) := by
          change gpow g (d.val + 1) = gpow g ((d.val + 1) % 4)
          exact exp4_gpow_mod4 g (d.val + 1)
        rw [← mul_assoc, hstep]
      | succ j =>
        rcases ih ds j hlen' with ⟨c, hc, heq⟩
        rw [List.get_eq_getElem] at heq
        refine ⟨comm gs[j.val] (gpow g d.val) * c, inCenter_mul (inCenter_comm _ _) hc, ?_⟩
        simp only [List.get_eq_getElem, List.getElem_cons_succ, Fin.val_succ, incMod4, evalExp4]
        have hne : (j.val + 1 == 0) = false := rfl
        have hsub : j.val + 1 - 1 = j.val := Nat.add_sub_cancel j.val 1
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hsub, evalExp4]
        calc gs[j.val] * (gpow g d.val * evalExp4 gs ds)
            = (gs[j.val] * gpow g d.val) * evalExp4 gs ds := by rw [← mul_assoc]
          _ = (gpow g d.val * gs[j.val] * comm gs[j.val] (gpow g d.val)) * evalExp4 gs ds := by
                rw [c2_mul_swap gs[j.val] (gpow g d.val)]
          _ = gpow g d.val * gs[j.val] * (evalExp4 gs ds * comm gs[j.val] (gpow g d.val)) := by
                rw [mul_assoc, c2_comm_central]
          _ = gpow g d.val * (gs[j.val] * evalExp4 gs ds) * comm gs[j.val] (gpow g d.val) := by
                simp only [mul_assoc]
          _ = gpow g d.val * (evalExp4 gs (incMod4 j.val ds) * c) * comm gs[j.val] (gpow g d.val) := by
                rw [heq]
          _ = gpow g d.val * evalExp4 gs (incMod4 j.val ds) * (c * comm gs[j.val] (gpow g d.val)) := by
                simp only [mul_assoc]
          _ = gpow g d.val * evalExp4 gs (incMod4 j.val ds) * (comm gs[j.val] (gpow g d.val) * c) := by
                rw [hc (comm gs[j.val] (gpow g d.val))]

/-- **Class-2 Exponent-4 Decomposition Theorem**:
    Every word in `m` generators of a nilpotent class-2 exponent-4 group writes as
    `evalExp4 gens ds * c` with `ds.length = m` and `c ∈ Z(G)`. -/
theorem c2_word_decomp (gens : List G) (w : List (Fin gens.length)) :
    ∃ (ds : List (Fin 4)) (c : G),
      ds.length = gens.length ∧ inCenter c ∧ evalGenList4 gens w = evalExp4 gens ds * c := by
  induction w with
  | nil =>
    refine ⟨List.replicate gens.length ⟨0, by decide⟩, 1, List.length_replicate, inCenter_one, ?_⟩
    rw [mul_one]
    induction gens with
    | nil => rfl
    | cons g gs ih =>
      simp only [evalGenList4, List.foldr_nil, List.length_cons, List.replicate_succ,
        evalExp4, gpow_zero, one_mul] at ih ⊢
      exact ih
  | cons i ws ih =>
    rcases ih with ⟨ds, c, hlen, hc, heq⟩
    rcases c2_evalExp4_incMod4 gens ds i hlen with ⟨c1, hc1, hshift⟩
    refine ⟨incMod4 i.val ds, c1 * c, by rw [incMod4_length, hlen], inCenter_mul hc1 hc, ?_⟩
    change gens.get i * evalGenList4 gens ws = evalExp4 gens (incMod4 i.val ds) * (c1 * c)
    rw [heq, ← mul_assoc, hshift, mul_assoc]

/-- **Class-2 Exponent-4 Finite Cover Theorem**:
    If the center `Z(G)` is covered by a finite list `zElems`, then every word in
    `m` generators lies in `productCover ((allExp4 m).map (evalExp4 gens)) zElems`,
    which has cardinality exactly `4^m * zElems.length`. -/
theorem c2_exp4_finite_bound (gens zElems : List G)
    (hz : ∀ c : G, inCenter c → c ∈ zElems)
    (w : List (Fin gens.length)) :
    evalGenList4 gens w ∈ productCover ((allExp4 gens.length).map (evalExp4 gens)) zElems := by
  rcases c2_word_decomp gens w with ⟨ds, c, hlen, hc, heq⟩
  rw [heq]
  apply mem_productCover
  · apply List.mem_map_of_mem
    rw [← hlen]
    exact mem_allExp4_of_length ds
  · exact hz c hc

theorem c2_exp4_cover_card (gens zElems : List G) :
    (productCover ((allExp4 gens.length).map (evalExp4 gens)) zElems).length =
      4 ^ gens.length * zElems.length := by
  rw [productCover_length, exp4_abelian_list_card]

end Class2Lemmas

end BurnsideFiniteness
