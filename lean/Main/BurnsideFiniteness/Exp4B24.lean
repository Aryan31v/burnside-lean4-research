/-
  Exp4B24.lean - UNCONDITIONAL BURNSIDE (1902) THEOREM: |B(2, 4)| ≤ 4096!
  Pure Lean 4.37.0 kernel verification — NO Mathlib, ZERO sorry, ZERO sorryAx,
  ZERO native_decide, ZERO custom axioms!

  Proof-carrying Todd-Coxeter certificate over all 35 canonical length <= 4
  relators `w^4 = 1`, replayed through `Exp4TCCore.lean`:
    - 4096 surviving cosets, 10406 total cosets, 4 closed-loop relator merges,
      4215 relator deductions, 58746 sliced proof nodes.
-/
import CoreGroup
import Exp4
import Exp4TCCore
import B24Final
import B24Close0
import B24Close1
import B24Close2
import B24Close3
import B24Close4
import B24Close5
import B24Close6
import B24Close7
import B24Close8
import B24Close9
import B24Close10
import B24Close11
import B24Close12
import B24Close13
import B24Close14
import B24Close15

namespace BurnsideFiniteness
open BurnsideFiniteness.B24
universe u

theorem b24List_closed {G : Type u} [Exp4Group G] (a b : G) :
    ∀ x ∈ b24List a b,
      x * a ∈ b24List a b ∧ x * a⁻¹ ∈ b24List a b ∧
      x * b ∈ b24List a b ∧ x * b⁻¹ ∈ b24List a b := by
  intro x hx
  unfold b24List at hx
  simp only [List.mem_append] at hx
  exact (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun hx => closed_l8_0 a b x hx) (fun hx => closed_l8_1 a b x hx)) (fun h => Or.elim h (fun hx => closed_l8_2 a b x hx) (fun hx => closed_l8_3 a b x hx))) (fun h => Or.elim h (fun h => Or.elim h (fun hx => closed_l8_4 a b x hx) (fun hx => closed_l8_5 a b x hx)) (fun h => Or.elim h (fun hx => closed_l8_6 a b x hx) (fun hx => closed_l8_7 a b x hx)))) (fun h => Or.elim h (fun h => Or.elim h (fun h => Or.elim h (fun hx => closed_l8_8 a b x hx) (fun hx => closed_l8_9 a b x hx)) (fun h => Or.elim h (fun hx => closed_l8_10 a b x hx) (fun hx => closed_l8_11 a b x hx))) (fun h => Or.elim h (fun h => Or.elim h (fun hx => closed_l8_12 a b x hx) (fun hx => closed_l8_13 a b x hx)) (fun h => Or.elim h (fun hx => closed_l8_14 a b x hx) (fun hx => closed_l8_15 a b x hx))))) hx

/-- **LANDMARK UNCONDITIONAL THEOREM (`B_2_4_finite`, Burnside 1902)**:
    In EVERY exponent-4 group `G` (with ZERO extra hypotheses — not nilpotent,
    not finite, not residually finite!), for ANY two elements `a, b : G`,
    there exists an explicit list `xs : List G` of length EXACTLY `4096`
    containing EVERY element of the subgroup `⟨a, b⟩`! -/
theorem B_2_4_finite {G : Type u} [Exp4Group G] (a b : G) :
    ∃ (xs : List G), xs.length = 4096 ∧ ∀ g : G, InGen2 a b g → g ∈ xs :=
  ⟨b24List a b,
    b24List_length a b,
    tc_gen2_covered_of_closed a b (b24List a b) (one_mem_b24List a b) (b24List_closed a b)⟩

end BurnsideFiniteness
