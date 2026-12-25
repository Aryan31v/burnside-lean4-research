/-
  AxiomAudit.lean - Machine-checks that every theorem in BurnsideFiniteness
  uses only standard Lean 4 axioms (no sorryAx, no native_decide/ofReduceBool).
-/
import CoreGroup
import Exp2
import Exp4
import SanovStep

#print axioms BurnsideFiniteness.mul_left_cancel
#print axioms BurnsideFiniteness.mul_inv_rev
#print axioms BurnsideFiniteness.conj_mul
#print axioms BurnsideFiniteness.comm_eq_one_iff
#print axioms BurnsideFiniteness.exp2_mul_comm
#print axioms BurnsideFiniteness.exp2_B_m_2_finite_bound
#print axioms BurnsideFiniteness.exp2_B_m_2_list_card
#print axioms BurnsideFiniteness.exp4_inv_eq_pow3
#print axioms BurnsideFiniteness.sanov_ab_sq_eq_inv_sq
#print axioms BurnsideFiniteness.sanov_aba
#print axioms BurnsideFiniteness.sanov_two_involutions_center_a
#print axioms BurnsideFiniteness.sanov_two_involutions_center_b
#print axioms BurnsideFiniteness.exp4_gpow_mod4
#print axioms BurnsideFiniteness.sanov_aha_via_sq_left
#print axioms BurnsideFiniteness.sanov_step_middle
#print axioms BurnsideFiniteness.sanovExtSubgroup
#print axioms BurnsideFiniteness.sanov_b24_involution_pair
