/-
  AxiomAuditExp6_8.lean - `#print axioms` audit for Phase 29 (`Exp6HallCore.lean`).
  Confirms zero `sorry`, zero `sorryAx`, zero `native_decide`, zero custom axioms.
-/
import Exp6HallCore

open BurnsideExp6

#print axioms exp6_involution_inverts_prod
#print axioms exp6_involution_inverts_gpow
#print axioms dihedral12Cover_length
#print axioms exp6_two_involutions_cover
#print axioms exp6_conj_involution_triple_eq_cube
#print axioms exp6_conj_involution_triple_sq
#print axioms exp6_triple_involutions_comm
#print axioms c2c3Cover_length
#print axioms exp6_C2_C3_finite_216
#print axioms O2_O3_prod_normal
#print axioms O2_O3_prod_class3
#print axioms exp6_finite_of_quot_O2_O3_prod_finite
#print axioms exp6_finite_of_normal_plus_one_gen
