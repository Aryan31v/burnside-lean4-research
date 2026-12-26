import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf11

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p39502 : (c1583 a b) = (c894 a b) := tc_sym (p39501 a b)
theorem p39503 : (c1584 a b) = (c2626 a b) := tc_sym (p39495 a b)
theorem p39504 : (c1584 a b) * TCGen.eval a b TCGen.A = (c2600 a b) := tc_cong a b (p39503 a b) (p20956 a b) rfl
theorem p39505 : (c2600 a b) * TCGen.eval a b TCGen.a = (c1584 a b) := tc_inv a b (p39504 a b)
theorem p39506 : (c1584 a b) = (c2626 a b) := tc_sym (p39495 a b)
theorem p39507 : (c1584 a b) * TCGen.eval a b TCGen.b = (c3000 a b) := tc_cong a b (p39506 a b) (p9837 a b) rfl
theorem p39508 : (c3000 a b) * TCGen.eval a b TCGen.B = (c1584 a b) := tc_inv a b (p39507 a b)
theorem p39509 : (c894 a b) = (c1583 a b) := tc_sym (p39502 a b)
theorem p39510 : (c894 a b) * TCGen.eval a b TCGen.A = (c1584 a b) := tc_cong a b (p39509 a b) (p4813 a b) rfl
theorem p39511 : (c1584 a b) * TCGen.eval a b TCGen.a = (c894 a b) := tc_inv a b (p39510 a b)
theorem p39512 : (c894 a b) = (c1583 a b) := tc_sym (p39502 a b)
theorem p39513 : (c790 a b) = (c1582 a b) := tc_col a b (p39512 a b) (p19108 a b) (p4812 a b)
theorem p39514 : (c1582 a b) = (c790 a b) := tc_sym (p39513 a b)
theorem p39515 : (c790 a b) = (c1582 a b) := tc_sym (p39514 a b)
theorem p39516 : (c791 a b) = (c1581 a b) := tc_col a b (p39515 a b) (p2323 a b) (p4810 a b)
theorem p39517 : (c1581 a b) = (c791 a b) := tc_sym (p39516 a b)
theorem p39518 : (c791 a b) = (c1581 a b) := tc_sym (p39517 a b)
theorem p39519 : (c2595 a b) = (c1580 a b) := tc_col a b (p39518 a b) (p22378 a b) (p4808 a b)
theorem p39520 : (c1580 a b) = (c2595 a b) := tc_sym (p39519 a b)
theorem p39521 : (c2595 a b) = (c1580 a b) := tc_sym (p39520 a b)
theorem p39522 : (c1580 a b) = (c2595 a b) := tc_sym (p39521 a b)
theorem p39523 : (c1579 a b) = (c3491 a b) := tc_col a b (p39522 a b) (p4806 a b) (p22368 a b)
theorem p39524 : (c3491 a b) = (c1579 a b) := tc_sym (p39523 a b)
theorem p39525 : (c1580 a b) = (c2595 a b) := tc_sym (p39521 a b)
theorem p39526 : (c1580 a b) * TCGen.eval a b TCGen.A = (c2448 a b) := tc_cong a b (p39525 a b) (p8474 a b) rfl
theorem p39527 : (c2448 a b) * TCGen.eval a b TCGen.a = (c1580 a b) := tc_inv a b (p39526 a b)
theorem p39528 : (c1580 a b) = (c2595 a b) := tc_sym (p39521 a b)
theorem p39529 : (c1580 a b) * TCGen.eval a b TCGen.b = (c4166 a b) := tc_cong a b (p39528 a b) (p31242 a b) rfl
theorem p39530 : (c4166 a b) * TCGen.eval a b TCGen.B = (c1580 a b) := tc_inv a b (p39529 a b)
theorem p39531 : (c1580 a b) = (c2595 a b) := tc_sym (p39521 a b)
theorem p39532 : (c1580 a b) * TCGen.eval a b TCGen.B = (c791 a b) := tc_cong a b (p39531 a b) (p22377 a b) rfl
theorem p39533 : (c791 a b) * TCGen.eval a b TCGen.b = (c1580 a b) := tc_inv a b (p39532 a b)
theorem p39534 : (c1579 a b) = (c3491 a b) := tc_sym (p39524 a b)
theorem p39535 : (c1578 a b) = (c3492 a b) := tc_col a b (p39534 a b) (p4804 a b) (p11250 a b)
theorem p39536 : (c3492 a b) = (c1578 a b) := tc_sym (p39535 a b)
theorem p39537 : (c1578 a b) = (c3492 a b) := tc_sym (p39536 a b)
theorem p39538 : (c5430 a b) = (c3493 a b) := tc_col a b (p39537 a b) (p21045 a b) (p11252 a b)
theorem p39539 : (c3493 a b) = (c5430 a b) := tc_sym (p39538 a b)
theorem p39540 : (c5430 a b) = (c3493 a b) := tc_sym (p39539 a b)
theorem p39541 : (c3493 a b) = (c5430 a b) := tc_sym (p39540 a b)
theorem p39542 : (c3493 a b) * TCGen.eval a b TCGen.a = (c5431 a b) := tc_cong a b (p39541 a b) (p21047 a b) rfl
theorem p39543 : (c5431 a b) * TCGen.eval a b TCGen.A = (c3493 a b) := tc_inv a b (p39542 a b)
theorem p39544 : (c3493 a b) = (c5430 a b) := tc_sym (p39540 a b)
theorem p39545 : (c3493 a b) * TCGen.eval a b TCGen.A = (c1578 a b) := tc_cong a b (p39544 a b) (p21046 a b) rfl
theorem p39546 : (c1578 a b) * TCGen.eval a b TCGen.a = (c3493 a b) := tc_inv a b (p39545 a b)
theorem p39547 : (c2386 a b) * TCGen.eval a b TCGen.a = (c7951 a b) := rfl
theorem p39549 : (c7951 a b) * TCGen.eval a b TCGen.B = (c7952 a b) := rfl
theorem p39551 : (c7952 a b) * TCGen.eval a b TCGen.a = (c7953 a b) := rfl
theorem p39553 : (c7953 a b) * TCGen.eval a b TCGen.b = (c5827 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c314 a b)) (p8569 a b)) (p8571 a b)) (p8573 a b)) (p884 a b)) (p7648 a b)) (p7650 a b)) (p39547 a b)) (p39549 a b)) (p39551 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c314 a b)) (p824 a b)) (p8585 a b)) (p36095 a b)) (p19341 a b)) (p36047 a b)) (p36109 a b)) rfl
theorem p39554 : (c5827 a b) * TCGen.eval a b TCGen.B = (c7953 a b) := tc_inv a b (p39553 a b)
theorem p39555 : (c7841 a b) * TCGen.eval a b TCGen.b = (c5610 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c314 a b)) (p8569 a b)) (p8571 a b)) (p30037 a b)) (p9516 a b)) (p16870 a b)) (p16872 a b)) (p37562 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c314 a b)) (p823 a b)) (p149 a b)) (p365 a b)) (p8524 a b)) (p2093 a b)) (p2095 a b)) (p21918 a b)) (p21920 a b)) rfl
theorem p39557 : (c2636 a b) * TCGen.eval a b TCGen.b = (c3344 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c314 a b)) (p8569 a b)) (p8571 a b)) (p8704 a b)) (p8702 a b)) (p8673 a b)) (p8675 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c314 a b)) (p823 a b)) (p486 a b)) (p4022 a b)) (p8585 a b)) (p36095 a b)) (p20755 a b)) (p36105 a b)) (p10812 a b)) (p10810 a b)) rfl
theorem p39558 : (c3344 a b) * TCGen.eval a b TCGen.B = (c2636 a b) := tc_inv a b (p39557 a b)
theorem p39559 : (c2635 a b) * TCGen.eval a b TCGen.a = (c7954 a b) := rfl
theorem p39560 : (c7954 a b) * TCGen.eval a b TCGen.A = (c2635 a b) := tc_inv a b (p39559 a b)
theorem p39561 : (c3008 a b) * TCGen.eval a b TCGen.a = (c7955 a b) := rfl
theorem p39562 : (c7955 a b) * TCGen.eval a b TCGen.A = (c3008 a b) := tc_inv a b (p39561 a b)
theorem p39564 : (c7931 a b) * TCGen.eval a b TCGen.a = (c7956 a b) := rfl
theorem p39565 : (c7956 a b) * TCGen.eval a b TCGen.A = (c7931 a b) := tc_inv a b (p39564 a b)
theorem p39566 : (c7956 a b) * TCGen.eval a b TCGen.b = (c7957 a b) := rfl
theorem p39568 : (c7957 a b) * TCGen.eval a b TCGen.a = (c6065 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c315 a b)) (p4133 a b)) (p36197 a b)) (p9950 a b)) (p38103 a b)) (p39564 a b)) (p39566 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c315 a b)) (p825 a b)) (p2605 a b)) (p39510 a b)) (p4815 a b)) (p39491 a b)) rfl
theorem p39569 : (c6065 a b) * TCGen.eval a b TCGen.A = (c7957 a b) := tc_inv a b (p39568 a b)
theorem p39570 : (c7955 a b) * TCGen.eval a b TCGen.a = (c7958 a b) := rfl
theorem p39572 : (c7958 a b) * TCGen.eval a b TCGen.a = (c7959 a b) := rfl
theorem p39574 : (c7959 a b) * TCGen.eval a b TCGen.b = (c7960 a b) := rfl
theorem p39575 : (c7960 a b) * TCGen.eval a b TCGen.B = (c7959 a b) := tc_inv a b (p39574 a b)
theorem p39576 : (c7960 a b) * TCGen.eval a b TCGen.a = (c1680 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c315 a b)) (p4133 a b)) (p36197 a b)) (p9918 a b)) (p9885 a b)) (p39561 a b)) (p39570 a b)) (p39572 a b)) (p39574 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c315 a b)) (p825 a b)) (p2605 a b)) (p39510 a b)) (p39504 a b)) (p8671 a b)) (p38314 a b)) (p5205 a b)) rfl
theorem p39578 : (c7931 a b) * TCGen.eval a b TCGen.b = (c7961 a b) := rfl
theorem p39579 : (c7961 a b) * TCGen.eval a b TCGen.B = (c7931 a b) := tc_inv a b (p39578 a b)
theorem p39580 : (c7961 a b) * TCGen.eval a b TCGen.A = (c7962 a b) := rfl
theorem p39581 : (c7962 a b) * TCGen.eval a b TCGen.a = (c7961 a b) := tc_inv a b (p39580 a b)
theorem p39582 : (c7961 a b) * TCGen.eval a b TCGen.a = (c2882 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c315 a b)) (p4133 a b)) (p36197 a b)) (p9950 a b)) (p39463 a b)) (p39462 a b)) (p38103 a b)) (p39578 a b)) (p39580 a b)) (p39581 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c315 a b)) (p4133 a b)) (p8597 a b)) (p9331 a b)) (p20894 a b)) (p20893 a b)) (p9471 a b)) rfl
theorem p39583 : (c2882 a b) * TCGen.eval a b TCGen.A = (c7961 a b) := tc_inv a b (p39582 a b)
theorem p39584 : (c6765 a b) * TCGen.eval a b TCGen.B = (c2871 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c315 a b)) (p4133 a b)) (p36197 a b)) (p9917 a b)) (p24752 a b)) (p24751 a b)) (p36244 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c315 a b)) (p4133 a b)) (p4135 a b)) (p19574 a b)) (p3939 a b)) (p3940 a b)) (p28695 a b)) (p28690 a b)) (p34221 a b)) (p34222 a b)) rfl
theorem p39585 : (c2871 a b) * TCGen.eval a b TCGen.b = (c6765 a b) := tc_inv a b (p39584 a b)
theorem p39586 : (c4988 a b) * TCGen.eval a b TCGen.a = (c7963 a b) := rfl
theorem p39587 : (c7963 a b) * TCGen.eval a b TCGen.A = (c4988 a b) := tc_inv a b (p39586 a b)
theorem p39588 : (c7963 a b) * TCGen.eval a b TCGen.B = (c7964 a b) := rfl
theorem p39589 : (c7964 a b) * TCGen.eval a b TCGen.b = (c7963 a b) := tc_inv a b (p39588 a b)
theorem p39590 : (c7964 a b) * TCGen.eval a b TCGen.a = (c1868 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c315 a b)) (p4133 a b)) (p4135 a b)) (p19551 a b)) (p14263 a b)) (p14261 a b)) (p34423 a b)) (p39586 a b)) (p39588 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c315 a b)) (p4021 a b)) (p488 a b)) (p987 a b)) (p8622 a b)) (p38898 a b)) (p5796 a b)) (p5794 a b)) rfl
theorem p39591 : (c1868 a b) * TCGen.eval a b TCGen.A = (c7964 a b) := tc_inv a b (p39590 a b)
theorem p39592 : (c7928 a b) * TCGen.eval a b TCGen.A = (c7965 a b) := rfl
theorem p39594 : (c7965 a b) * TCGen.eval a b TCGen.b = (c7966 a b) := rfl
theorem p39596 : (c7966 a b) * TCGen.eval a b TCGen.a = (c7967 a b) := rfl
theorem p39597 : (c7967 a b) * TCGen.eval a b TCGen.A = (c7966 a b) := tc_inv a b (p39596 a b)
theorem p39598 : (c7967 a b) * TCGen.eval a b TCGen.b = (c7968 a b) := rfl
theorem p39599 : (c7968 a b) * TCGen.eval a b TCGen.B = (c7967 a b) := tc_inv a b (p39598 a b)
theorem p39600 : (c7968 a b) * TCGen.eval a b TCGen.A = (c7950 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c315 a b)) (p4133 a b)) (p4135 a b)) (p19574 a b)) (p28695 a b)) (p4341 a b)) (p38078 a b)) (p39592 a b)) (p39594 a b)) (p39596 a b)) (p39598 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c315 a b)) (p825 a b)) (p8569 a b)) (p8671 a b)) (p38314 a b)) (p39467 a b)) rfl
theorem p39601 : (c7950 a b) * TCGen.eval a b TCGen.a = (c7968 a b) := tc_inv a b (p39600 a b)
theorem p39602 : (c4367 a b) * TCGen.eval a b TCGen.a = (c1544 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c318 a b)) (p4006 a b)) (p3849 a b)) (p4014 a b)) (p28359 a b)) (p14912 a b)) (p14910 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c318 a b)) (p832 a b)) (p785 a b)) (p22138 a b)) (p4710 a b)) (p4712 a b)) rfl
theorem p39603 : (c4367 a b) = (c4432 a b) := tc_col_i a b (p39602 a b) (p19214 a b) rfl
theorem p39604 : (c4432 a b) = (c4367 a b) := tc_sym (p39603 a b)
theorem p39605 : (c4367 a b) = (c4432 a b) := tc_sym (p39604 a b)
theorem p39606 : (c4367 a b) * TCGen.eval a b TCGen.a = (c1544 a b) := tc_cong a b (p39605 a b) (p19215 a b) rfl
theorem p39607 : (c1544 a b) * TCGen.eval a b TCGen.A = (c4367 a b) := tc_inv a b (p39606 a b)
theorem p39608 : (c4367 a b) = (c4432 a b) := tc_sym (p39604 a b)
theorem p39609 : (c4366 a b) = (c4226 a b) := tc_col a b (p39608 a b) (p14908 a b) (p35873 a b)
theorem p39610 : (c4226 a b) = (c4366 a b) := tc_sym (p39609 a b)
theorem p39611 : (c4366 a b) = (c4226 a b) := tc_sym (p39610 a b)
theorem p39612 : (c4367 a b) = (c4432 a b) := tc_sym (p39604 a b)
theorem p39613 : (c4368 a b) = (c7095 a b) := tc_col a b (p39612 a b) (p14909 a b) (p34340 a b)
theorem p39614 : (c7095 a b) = (c4368 a b) := tc_sym (p39613 a b)
theorem p39615 : (c4367 a b) = (c4432 a b) := tc_sym (p39604 a b)
theorem p39616 : (c4367 a b) * TCGen.eval a b TCGen.B = (c4431 a b) := tc_cong a b (p39615 a b) (p15129 a b) rfl
theorem p39617 : (c4431 a b) * TCGen.eval a b TCGen.b = (c4367 a b) := tc_inv a b (p39616 a b)
theorem p39618 : (c4226 a b) = (c4366 a b) := tc_sym (p39611 a b)
theorem p39619 : (c4226 a b) * TCGen.eval a b TCGen.a = (c4367 a b) := tc_cong a b (p39618 a b) (p14907 a b) rfl
theorem p39620 : (c4367 a b) * TCGen.eval a b TCGen.A = (c4226 a b) := tc_inv a b (p39619 a b)
theorem p39621 : (c4226 a b) = (c4366 a b) := tc_sym (p39611 a b)
theorem p39622 : (c4790 a b) = (c4365 a b) := tc_col a b (p39621 a b) (p35878 a b) (p14906 a b)
theorem p39623 : (c4365 a b) = (c4790 a b) := tc_sym (p39622 a b)
theorem p39624 : (c4790 a b) = (c4365 a b) := tc_sym (p39623 a b)
theorem p39625 : (c4368 a b) = (c7095 a b) := tc_sym (p39614 a b)
theorem p39626 : (c4368 a b) * TCGen.eval a b TCGen.a = (c7096 a b) := tc_cong a b (p39625 a b) (p28282 a b) rfl
theorem p39627 : (c7096 a b) * TCGen.eval a b TCGen.A = (c4368 a b) := tc_inv a b (p39626 a b)
theorem p39628 : (c4365 a b) = (c4790 a b) := tc_sym (p39624 a b)
theorem p39629 : (c4364 a b) = (c3351 a b) := tc_col a b (p39628 a b) (p14904 a b) (p28300 a b)
theorem p39630 : (c3351 a b) = (c4364 a b) := tc_sym (p39629 a b)
theorem p39631 : (c4364 a b) = (c3351 a b) := tc_sym (p39630 a b)
theorem p39632 : (c4365 a b) = (c4790 a b) := tc_sym (p39624 a b)
theorem p39633 : (c4365 a b) * TCGen.eval a b TCGen.A = (c5484 a b) := tc_cong a b (p39632 a b) (p32046 a b) rfl
theorem p39635 : (c4365 a b) = (c4790 a b) := tc_sym (p39624 a b)
theorem p39636 : (c4798 a b) = (c4791 a b) := tc_col a b (p39635 a b) (p28434 a b) (p16453 a b)
theorem p39637 : (c4791 a b) = (c4798 a b) := tc_sym (p39636 a b)
theorem p39638 : (c4798 a b) = (c4791 a b) := tc_sym (p39637 a b)
theorem p39639 : (c4365 a b) = (c4790 a b) := tc_sym (p39624 a b)
theorem p39640 : (c4365 a b) * TCGen.eval a b TCGen.B = (c4226 a b) := tc_cong a b (p39639 a b) (p35879 a b) rfl
theorem p39641 : (c4226 a b) * TCGen.eval a b TCGen.b = (c4365 a b) := tc_inv a b (p39640 a b)
theorem p39642 : (c3351 a b) = (c4364 a b) := tc_sym (p39631 a b)
theorem p39643 : (c3351 a b) * TCGen.eval a b TCGen.A = (c4365 a b) := tc_cong a b (p39642 a b) (p14903 a b) rfl
theorem p39644 : (c4365 a b) * TCGen.eval a b TCGen.a = (c3351 a b) := tc_inv a b (p39643 a b)
theorem p39645 : (c3351 a b) = (c4364 a b) := tc_sym (p39631 a b)
theorem p39646 : (c7110 a b) = (c4363 a b) := tc_col a b (p39645 a b) (p28412 a b) (p14902 a b)
theorem p39647 : (c4363 a b) = (c7110 a b) := tc_sym (p39646 a b)
theorem p39648 : (c7110 a b) = (c4363 a b) := tc_sym (p39647 a b)
theorem p39649 : (c4791 a b) = (c4798 a b) := tc_sym (p39638 a b)
theorem p39650 : (c4792 a b) = (c4799 a b) := tc_col a b (p39649 a b) (p16455 a b) (p16472 a b)
theorem p39651 : (c4799 a b) = (c4792 a b) := tc_sym (p39650 a b)
theorem p39652 : (c4791 a b) = (c4798 a b) := tc_sym (p39638 a b)
theorem p39653 : (c4791 a b) * TCGen.eval a b TCGen.b = (c4225 a b) := tc_cong a b (p39652 a b) (p35960 a b) rfl
theorem p39654 : (c4225 a b) * TCGen.eval a b TCGen.B = (c4791 a b) := tc_inv a b (p39653 a b)
theorem p39655 : (c4791 a b) = (c4798 a b) := tc_sym (p39638 a b)
theorem p39656 : (c4791 a b) * TCGen.eval a b TCGen.B = (c4365 a b) := tc_cong a b (p39655 a b) (p28435 a b) rfl
theorem p39657 : (c4365 a b) * TCGen.eval a b TCGen.b = (c4791 a b) := tc_inv a b (p39656 a b)
theorem p39658 : (c4363 a b) = (c7110 a b) := tc_sym (p39648 a b)
theorem p39659 : (c4362 a b) = (c7112 a b) := tc_col a b (p39658 a b) (p14900 a b) (p28420 a b)
theorem p39660 : (c7112 a b) = (c4362 a b) := tc_sym (p39659 a b)
theorem p39661 : (c4363 a b) = (c7110 a b) := tc_sym (p39648 a b)
theorem p39662 : (c4363 a b) * TCGen.eval a b TCGen.b = (c3351 a b) := tc_cong a b (p39661 a b) (p28413 a b) rfl
theorem p39663 : (c3351 a b) * TCGen.eval a b TCGen.B = (c4363 a b) := tc_inv a b (p39662 a b)
theorem p39664 : (c4792 a b) = (c4799 a b) := tc_sym (p39651 a b)
theorem p39665 : (c4793 a b) = (c4800 a b) := tc_col a b (p39664 a b) (p16457 a b) (p16474 a b)
theorem p39666 : (c4800 a b) = (c4793 a b) := tc_sym (p39665 a b)
theorem p39667 : (c4362 a b) = (c7112 a b) := tc_sym (p39660 a b)
theorem p39668 : (c4362 a b) * TCGen.eval a b TCGen.B = (c7111 a b) := tc_cong a b (p39667 a b) (p28418 a b) rfl
theorem p39669 : (c7111 a b) * TCGen.eval a b TCGen.b = (c4362 a b) := tc_inv a b (p39668 a b)
theorem p39670 : (c4793 a b) = (c4800 a b) := tc_sym (p39666 a b)
theorem p39671 : (c4793 a b) * TCGen.eval a b TCGen.B = (c1923 a b) := tc_cong a b (p39670 a b) (p38886 a b) rfl
theorem p39672 : (c1923 a b) * TCGen.eval a b TCGen.b = (c4793 a b) := tc_inv a b (p39671 a b)
theorem p39673 : (c6272 a b) * TCGen.eval a b TCGen.b = (c7969 a b) := rfl
theorem p39674 : (c7969 a b) * TCGen.eval a b TCGen.B = (c6272 a b) := tc_inv a b (p39673 a b)
theorem p39675 : (c7969 a b) * TCGen.eval a b TCGen.A = (c7970 a b) := rfl
theorem p39676 : (c7970 a b) * TCGen.eval a b TCGen.a = (c7969 a b) := tc_inv a b (p39675 a b)
theorem p39677 : (c7969 a b) * TCGen.eval a b TCGen.a = (c4475 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c318 a b)) (p4006 a b)) (p3849 a b)) (p3851 a b)) (p28353 a b)) (p28354 a b)) (p24861 a b)) (p39673 a b)) (p39675 a b)) (p39676 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c318 a b)) (p4006 a b)) (p4033 a b)) (p35676 a b)) (p15231 a b)) (p15230 a b)) (p35834 a b)) rfl
theorem p39678 : (c4475 a b) * TCGen.eval a b TCGen.A = (c7969 a b) := tc_inv a b (p39677 a b)
theorem p39679 : (c668 a b) * TCGen.eval a b TCGen.A = (c7971 a b) := rfl
theorem p39680 : (c7971 a b) * TCGen.eval a b TCGen.a = (c668 a b) := tc_inv a b (p39679 a b)
theorem p39682 : (c4279 a b) * TCGen.eval a b TCGen.A = (c7972 a b) := rfl
theorem p39683 : (c7972 a b) * TCGen.eval a b TCGen.a = (c4279 a b) := tc_inv a b (p39682 a b)
theorem p39684 : (c7972 a b) * TCGen.eval a b TCGen.b = (c7973 a b) := rfl
theorem p39685 : (c7973 a b) * TCGen.eval a b TCGen.B = (c7972 a b) := tc_inv a b (p39684 a b)
theorem p39686 : (c7973 a b) * TCGen.eval a b TCGen.a = (c7974 a b) := rfl
theorem p39688 : (c7974 a b) * TCGen.eval a b TCGen.b = (c5859 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c318 a b)) (p4006 a b)) (p35979 a b)) (p2340 a b)) (p14552 a b)) (p14675 a b)) (p14677 a b)) (p39682 a b)) (p39684 a b)) (p39686 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c318 a b)) (p4012 a b)) (p544 a b)) (p4101 a b)) (p9833 a b)) (p29870 a b)) (p23435 a b)) rfl
theorem p39690 : (c2722 a b) * TCGen.eval a b TCGen.a = (c7975 a b) := rfl
theorem p39691 : (c7975 a b) * TCGen.eval a b TCGen.A = (c2722 a b) := tc_inv a b (p39690 a b)
theorem p39692 : (c7975 a b) * TCGen.eval a b TCGen.a = (c5832 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c319 a b)) (p5610 a b)) (p17951 a b)) (p32782 a b)) (p39690 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c319 a b)) (p5306 a b)) (p446 a b)) (p8781 a b)) (p1933 a b)) (p1931 a b)) (p13558 a b)) (p23338 a b)) rfl
theorem p39694 : (c1874 a b) * TCGen.eval a b TCGen.a = (c7976 a b) := rfl
theorem p39695 : (c7976 a b) * TCGen.eval a b TCGen.A = (c1874 a b) := tc_inv a b (p39694 a b)
theorem p39696 : (c7976 a b) * TCGen.eval a b TCGen.a = (c1919 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c319 a b)) (p5610 a b)) (p17951 a b)) (p5808 a b)) (p39694 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c319 a b)) (p835 a b)) (p1005 a b)) (p8848 a b)) (p35394 a b)) (p35575 a b)) (p15138 a b)) (p32819 a b)) rfl
theorem p39697 : (c1919 a b) * TCGen.eval a b TCGen.A = (c7976 a b) := tc_inv a b (p39696 a b)
theorem p39698 : (c7975 a b) * TCGen.eval a b TCGen.b = (c6752 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c319 a b)) (p5610 a b)) (p17951 a b)) (p32782 a b)) (p32798 a b)) (p32797 a b)) (p39690 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c319 a b)) (p5610 a b)) (p5608 a b)) (p5606 a b)) (p18662 a b)) (p18661 a b)) (p20478 a b)) (p27249 a b)) (p29549 a b)) (p29548 a b)) rfl
theorem p39699 : (c7975 a b) = (c6751 a b) := tc_col_i a b (p39698 a b) (p27247 a b) rfl
theorem p39700 : (c6751 a b) = (c7975 a b) := tc_sym (p39699 a b)
theorem p39701 : (c7975 a b) = (c6751 a b) := tc_sym (p39700 a b)
theorem p39702 : (c6751 a b) = (c7975 a b) := tc_sym (p39701 a b)
theorem p39703 : (c6750 a b) = (c5832 a b) := tc_col a b (p39702 a b) (p27245 a b) (p39692 a b)
theorem p39704 : (c5832 a b) = (c6750 a b) := tc_sym (p39703 a b)
theorem p39705 : (c6750 a b) = (c5832 a b) := tc_sym (p39704 a b)
theorem p39706 : (c6751 a b) = (c7975 a b) := tc_sym (p39701 a b)
theorem p39707 : (c6751 a b) * TCGen.eval a b TCGen.A = (c2722 a b) := tc_cong a b (p39706 a b) (p39691 a b) rfl
theorem p39708 : (c2722 a b) * TCGen.eval a b TCGen.a = (c6751 a b) := tc_inv a b (p39707 a b)
theorem p39709 : (c5832 a b) = (c6750 a b) := tc_sym (p39705 a b)
theorem p39710 : (c5832 a b) * TCGen.eval a b TCGen.A = (c6751 a b) := tc_cong a b (p39709 a b) (p27244 a b) rfl
theorem p39711 : (c6751 a b) * TCGen.eval a b TCGen.a = (c5832 a b) := tc_inv a b (p39710 a b)
theorem p39712 : (c5832 a b) = (c6750 a b) := tc_sym (p39705 a b)
theorem p39713 : (c5832 a b) * TCGen.eval a b TCGen.B = (c6749 a b) := tc_cong a b (p39712 a b) (p27243 a b) rfl
theorem p39714 : (c6749 a b) * TCGen.eval a b TCGen.b = (c5832 a b) := tc_inv a b (p39713 a b)
theorem p39715 : (c7976 a b) * TCGen.eval a b TCGen.B = (c7977 a b) := rfl
theorem p39716 : (c7977 a b) * TCGen.eval a b TCGen.b = (c7976 a b) := tc_inv a b (p39715 a b)
theorem p39717 : (c7977 a b) * TCGen.eval a b TCGen.A = (c7978 a b) := rfl
theorem p39718 : (c7978 a b) * TCGen.eval a b TCGen.a = (c7977 a b) := tc_inv a b (p39717 a b)
theorem p39719 : (c7977 a b) * TCGen.eval a b TCGen.a = (c3182 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c319 a b)) (p5610 a b)) (p17951 a b)) (p5808 a b)) (p5806 a b)) (p5805 a b)) (p39694 a b)) (p39715 a b)) (p39717 a b)) (p39718 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c319 a b)) (p5610 a b)) (p8810 a b)) (p10212 a b)) (p15899 a b)) (p15898 a b)) (p10358 a b)) rfl
theorem p39720 : (c3182 a b) * TCGen.eval a b TCGen.A = (c7977 a b) := tc_inv a b (p39719 a b)
theorem p39721 : (c5893 a b) * TCGen.eval a b TCGen.a = (c7979 a b) := rfl
theorem p39722 : (c7979 a b) * TCGen.eval a b TCGen.A = (c5893 a b) := tc_inv a b (p39721 a b)
theorem p39723 : (c7979 a b) * TCGen.eval a b TCGen.b = (c7980 a b) := rfl
theorem p39724 : (c7980 a b) * TCGen.eval a b TCGen.B = (c7979 a b) := tc_inv a b (p39723 a b)
theorem p39725 : (c7980 a b) * TCGen.eval a b TCGen.a = (c7981 a b) := rfl
theorem p39726 : (c7981 a b) * TCGen.eval a b TCGen.A = (c7980 a b) := tc_inv a b (p39725 a b)
theorem p39727 : (c7981 a b) * TCGen.eval a b TCGen.B = (c2458 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c319 a b)) (p5610 a b)) (p8810 a b)) (p10359 a b)) (p23516 a b)) (p39721 a b)) (p39723 a b)) (p39725 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c319 a b)) (p835 a b)) (p1005 a b)) (p8851 a b)) (p3216 a b)) (p18121 a b)) (p7459 a b)) (p21644 a b)) (p21656 a b)) rfl
theorem p39728 : (c2458 a b) * TCGen.eval a b TCGen.b = (c7981 a b) := tc_inv a b (p39727 a b)
theorem p39729 : (c4591 a b) * TCGen.eval a b TCGen.A = (c7982 a b) := rfl
theorem p39730 : (c7982 a b) * TCGen.eval a b TCGen.a = (c4591 a b) := tc_inv a b (p39729 a b)
theorem p39731 : (c7982 a b) * TCGen.eval a b TCGen.b = (c7983 a b) := rfl
theorem p39732 : (c7983 a b) * TCGen.eval a b TCGen.B = (c7982 a b) := tc_inv a b (p39731 a b)
theorem p39733 : (c7983 a b) * TCGen.eval a b TCGen.a = (c3448 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c319 a b)) (p5610 a b)) (p8810 a b)) (p10212 a b)) (p10358 a b)) (p15704 a b)) (p15706 a b)) (p39729 a b)) (p39731 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c319 a b)) (p5306 a b)) (p448 a b)) (p5304 a b)) (p5313 a b)) (p3619 a b)) (p20141 a b)) (p20146 a b)) rfl
theorem p39734 : (c3448 a b) * TCGen.eval a b TCGen.A = (c7983 a b) := tc_inv a b (p39733 a b)
theorem p39735 : (c2676 a b) * TCGen.eval a b TCGen.b = (c2638 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c322 a b)) (p5144 a b)) (p5320 a b)) (p8881 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c322 a b)) (p842 a b)) (p20396 a b)) (p20401 a b)) (p8682 a b)) rfl
theorem p39736 : (c2638 a b) * TCGen.eval a b TCGen.B = (c2676 a b) := tc_inv a b (p39735 a b)
theorem p39737 : (c1660 a b) * TCGen.eval a b TCGen.a = (c7984 a b) := rfl
theorem p39738 : (c7984 a b) * TCGen.eval a b TCGen.A = (c1660 a b) := tc_inv a b (p39737 a b)
theorem p39739 : (c7984 a b) * TCGen.eval a b TCGen.a = (c4740 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c322 a b)) (p5144 a b)) (p5146 a b)) (p5148 a b)) (p39737 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c322 a b)) (p842 a b)) (p20396 a b)) (p30678 a b)) (p3004 a b)) (p3002 a b)) (p11261 a b)) (p30659 a b)) rfl
theorem p39741 : (c1711 a b) * TCGen.eval a b TCGen.A = (c7985 a b) := rfl
theorem p39742 : (c7985 a b) * TCGen.eval a b TCGen.a = (c1711 a b) := tc_inv a b (p39741 a b)
theorem p39743 : (c1712 a b) * TCGen.eval a b TCGen.A = (c7986 a b) := rfl
theorem p39744 : (c7986 a b) * TCGen.eval a b TCGen.a = (c1712 a b) := tc_inv a b (p39743 a b)
theorem p39746 : (c1660 a b) * TCGen.eval a b TCGen.A = (c7987 a b) := rfl
theorem p39747 : (c7987 a b) * TCGen.eval a b TCGen.a = (c1660 a b) := tc_inv a b (p39746 a b)
theorem p39748 : (c7984 a b) * TCGen.eval a b TCGen.b = (c7988 a b) := rfl
theorem p39749 : (c7988 a b) * TCGen.eval a b TCGen.B = (c7984 a b) := tc_inv a b (p39748 a b)
theorem p39750 : (c7988 a b) * TCGen.eval a b TCGen.A = (c7989 a b) := rfl
theorem p39751 : (c7989 a b) * TCGen.eval a b TCGen.a = (c7988 a b) := tc_inv a b (p39750 a b)
theorem p39752 : (c7989 a b) * TCGen.eval a b TCGen.a = (c958 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c322 a b)) (p5144 a b)) (p5146 a b)) (p5148 a b)) (p39746 a b)) (p39747 a b)) (p39737 a b)) (p39748 a b)) (p39750 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c322 a b)) (p5144 a b)) (p34823 a b)) (p3231 a b)) (p3060 a b)) (p3059 a b)) (p2886 a b)) (p2884 a b)) rfl
theorem p39753 : (c7988 a b) = (c958 a b) := tc_col a b rfl (p39751 a b) (p39752 a b)
theorem p39754 : (c958 a b) = (c7988 a b) := tc_sym (p39753 a b)
theorem p39755 : (c7988 a b) = (c958 a b) := tc_sym (p39754 a b)
theorem p39756 : (c958 a b) = (c7988 a b) := tc_sym (p39755 a b)
theorem p39757 : (c958 a b) * TCGen.eval a b TCGen.A = (c7989 a b) := tc_cong a b (p39756 a b) (p39750 a b) rfl
theorem p39758 : (c7989 a b) * TCGen.eval a b TCGen.a = (c958 a b) := tc_inv a b (p39757 a b)
theorem p39759 : (c958 a b) = (c7988 a b) := tc_sym (p39755 a b)
theorem p39760 : (c957 a b) = (c7984 a b) := tc_col a b (p39759 a b) (p2882 a b) (p39749 a b)
theorem p39761 : (c7984 a b) = (c957 a b) := tc_sym (p39760 a b)
theorem p39762 : (c957 a b) = (c7984 a b) := tc_sym (p39761 a b)
theorem p39763 : (c957 a b) * TCGen.eval a b TCGen.a = (c4740 a b) := tc_cong a b (p39762 a b) (p39739 a b) rfl
theorem p39764 : (c4740 a b) * TCGen.eval a b TCGen.A = (c957 a b) := tc_inv a b (p39763 a b)
theorem p39765 : (c957 a b) = (c7984 a b) := tc_sym (p39761 a b)
theorem p39766 : (c957 a b) * TCGen.eval a b TCGen.A = (c1660 a b) := tc_cong a b (p39765 a b) (p39738 a b) rfl
theorem p39767 : (c1660 a b) * TCGen.eval a b TCGen.a = (c957 a b) := tc_inv a b (p39766 a b)
theorem p39768 : (c5850 a b) * TCGen.eval a b TCGen.B = (c7990 a b) := rfl
theorem p39769 : (c7990 a b) * TCGen.eval a b TCGen.b = (c5850 a b) := tc_inv a b (p39768 a b)
theorem p39770 : (c7990 a b) * TCGen.eval a b TCGen.A = (c7991 a b) := rfl
theorem p39771 : (c7991 a b) * TCGen.eval a b TCGen.a = (c7990 a b) := tc_inv a b (p39770 a b)
theorem p39772 : (c7990 a b) * TCGen.eval a b TCGen.a = (c7992 a b) := rfl
theorem p39773 : (c7992 a b) * TCGen.eval a b TCGen.A = (c7990 a b) := tc_inv a b (p39772 a b)
theorem p39774 : (c7992 a b) * TCGen.eval a b TCGen.B = (c7993 a b) := rfl
theorem p39775 : (c7993 a b) * TCGen.eval a b TCGen.b = (c7992 a b) := tc_inv a b (p39774 a b)
theorem p39776 : (c7993 a b) * TCGen.eval a b TCGen.A = (c7994 a b) := rfl
theorem p39777 : (c7994 a b) * TCGen.eval a b TCGen.a = (c7993 a b) := tc_inv a b (p39776 a b)
theorem p39778 : (c7994 a b) * TCGen.eval a b TCGen.a = (c7985 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c322 a b)) (p5144 a b)) (p5146 a b)) (p5318 a b)) (p35402 a b)) (p35403 a b)) (p23410 a b)) (p39768 a b)) (p39770 a b)) (p39771 a b)) (p39772 a b)) (p39774 a b)) (p39776 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c322 a b)) (p5144 a b)) (p5320 a b)) (p39741 a b)) rfl
theorem p39779 : (c7993 a b) = (c7985 a b) := tc_col a b rfl (p39777 a b) (p39778 a b)
theorem p39780 : (c7985 a b) = (c7993 a b) := tc_sym (p39779 a b)
theorem p39781 : (c7993 a b) = (c7985 a b) := tc_sym (p39780 a b)
theorem p39782 : (c7985 a b) = (c7993 a b) := tc_sym (p39781 a b)
theorem p39783 : (c7985 a b) * TCGen.eval a b TCGen.A = (c7994 a b) := tc_cong a b (p39782 a b) (p39776 a b) rfl
theorem p39785 : (c7985 a b) = (c7993 a b) := tc_sym (p39781 a b)
theorem p39786 : (c7985 a b) * TCGen.eval a b TCGen.b = (c7992 a b) := tc_cong a b (p39785 a b) (p39775 a b) rfl
theorem p39787 : (c7992 a b) * TCGen.eval a b TCGen.B = (c7985 a b) := tc_inv a b (p39786 a b)
theorem p39788 : (c7992 a b) * TCGen.eval a b TCGen.a = (c5479 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c322 a b)) (p5144 a b)) (p5320 a b)) (p39741 a b)) (p39786 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c322 a b)) (p842 a b)) (p2820 a b)) (p2818 a b)) (p19438 a b)) (p19446 a b)) (p1941 a b)) (p1939 a b)) (p1937 a b)) (p2158 a b)) (p21254 a b)) (p21290 a b)) rfl
theorem p39789 : (c5479 a b) * TCGen.eval a b TCGen.A = (c7992 a b) := tc_inv a b (p39788 a b)
theorem p39790 : (c7985 a b) * TCGen.eval a b TCGen.B = (c7995 a b) := rfl
theorem p39791 : (c7995 a b) * TCGen.eval a b TCGen.b = (c7985 a b) := tc_inv a b (p39790 a b)
theorem p39792 : (c7995 a b) * TCGen.eval a b TCGen.a = (c7996 a b) := rfl
theorem p39793 : (c7996 a b) * TCGen.eval a b TCGen.A = (c7995 a b) := tc_inv a b (p39792 a b)
theorem p39794 : (c7996 a b) * TCGen.eval a b TCGen.b = (c7997 a b) := rfl
theorem p39795 : (c7997 a b) * TCGen.eval a b TCGen.B = (c7996 a b) := tc_inv a b (p39794 a b)
theorem p39796 : (c7997 a b) * TCGen.eval a b TCGen.A = (c7998 a b) := rfl
theorem p39797 : (c7998 a b) * TCGen.eval a b TCGen.a = (c7997 a b) := tc_inv a b (p39796 a b)
theorem p39798 : (c7998 a b) * TCGen.eval a b TCGen.B = (c7999 a b) := rfl
theorem p39799 : (c7999 a b) * TCGen.eval a b TCGen.b = (c7998 a b) := tc_inv a b (p39798 a b)
theorem p39800 : (c7999 a b) * TCGen.eval a b TCGen.a = (c8000 a b) := rfl
theorem p39801 : (c8000 a b) * TCGen.eval a b TCGen.A = (c7999 a b) := tc_inv a b (p39800 a b)
theorem p39802 : (c8000 a b) * TCGen.eval a b TCGen.b = (c8001 a b) := rfl
theorem p39803 : (c8001 a b) * TCGen.eval a b TCGen.B = (c8000 a b) := tc_inv a b (p39802 a b)
theorem p39804 : (c8001 a b) * TCGen.eval a b TCGen.A = (c8002 a b) := rfl
theorem p39805 : (c8002 a b) * TCGen.eval a b TCGen.a = (c8001 a b) := tc_inv a b (p39804 a b)
theorem p39806 : (c8002 a b) * TCGen.eval a b TCGen.B = (c643 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c322 a b)) (p5144 a b)) (p5320 a b)) (p39741 a b)) (p39790 a b)) (p39792 a b)) (p39794 a b)) (p39796 a b)) (p39798 a b)) (p39800 a b)) (p39802 a b)) (p39804 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c322 a b)) (p5303 a b)) (p846 a b)) (p1933 a b)) (p1931 a b)) rfl
theorem p39807 : (c643 a b) * TCGen.eval a b TCGen.b = (c8002 a b) := tc_inv a b (p39806 a b)
theorem p39808 : (c2677 a b) * TCGen.eval a b TCGen.B = (c2637 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c322 a b)) (p5144 a b)) (p34823 a b)) (p34825 a b)) (p5323 a b)) (p8881 a b)) (p8883 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c322 a b)) (p5303 a b)) (p463 a b)) (p845 a b)) (p20396 a b)) (p4960 a b)) (p20419 a b)) (p11425 a b)) (p8682 a b)) (p8680 a b)) rfl
theorem p39809 : (c2637 a b) * TCGen.eval a b TCGen.b = (c2677 a b) := tc_inv a b (p39808 a b)
theorem p39810 : (c2676 a b) * TCGen.eval a b TCGen.a = (c8003 a b) := rfl
theorem p39811 : (c8003 a b) * TCGen.eval a b TCGen.A = (c2676 a b) := tc_inv a b (p39810 a b)
theorem p39813 : (c3566 a b) * TCGen.eval a b TCGen.a = (c8004 a b) := rfl
theorem p39814 : (c8004 a b) * TCGen.eval a b TCGen.A = (c3566 a b) := tc_inv a b (p39813 a b)
theorem p39815 : (c8004 a b) * TCGen.eval a b TCGen.B = (c8005 a b) := rfl
theorem p39817 : (c8005 a b) * TCGen.eval a b TCGen.a = (c7987 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c323 a b)) (p2820 a b)) (p30709 a b)) (p3004 a b)) (p30669 a b)) (p39813 a b)) (p39815 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c323 a b)) (p843 a b)) (p5313 a b)) (p35209 a b)) (p5148 a b)) (p39746 a b)) rfl
theorem p39819 : (c3081 a b) * TCGen.eval a b TCGen.a = (c8006 a b) := rfl
theorem p39820 : (c8006 a b) * TCGen.eval a b TCGen.A = (c3081 a b) := tc_inv a b (p39819 a b)
theorem p39821 : (c8006 a b) * TCGen.eval a b TCGen.B = (c8007 a b) := rfl
theorem p39822 : (c8007 a b) * TCGen.eval a b TCGen.b = (c8006 a b) := tc_inv a b (p39821 a b)
theorem p39823 : (c8007 a b) * TCGen.eval a b TCGen.a = (c7994 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c323 a b)) (p2820 a b)) (p30709 a b)) (p30677 a b)) (p20401 a b)) (p5408 a b)) (p31211 a b)) (p39819 a b)) (p39821 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c323 a b)) (p843 a b)) (p5313 a b)) (p35209 a b)) (p5147 a b)) (p5320 a b)) (p39741 a b)) (p39783 a b)) rfl
theorem p39824 : (c7994 a b) * TCGen.eval a b TCGen.A = (c8007 a b) := tc_inv a b (p39823 a b)
theorem p39825 : (c6703 a b) * TCGen.eval a b TCGen.a = (c8008 a b) := rfl
theorem p39826 : (c8008 a b) * TCGen.eval a b TCGen.A = (c6703 a b) := tc_inv a b (p39825 a b)
theorem p39827 : (c8008 a b) * TCGen.eval a b TCGen.b = (c7194 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c323 a b)) (p2820 a b)) (p5136 a b)) (p5140 a b)) (p5902 a b)) (p5725 a b)) (p5914 a b)) (p17745 a b)) (p26831 a b)) (p39825 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c323 a b)) (p843 a b)) (p5313 a b)) (p3619 a b)) (p25599 a b)) (p25604 a b)) (p30530 a b)) rfl
theorem p39828 : (c7194 a b) * TCGen.eval a b TCGen.B = (c8008 a b) := tc_inv a b (p39827 a b)
theorem p39829 : (c5255 a b) * TCGen.eval a b TCGen.b = (c1083 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c323 a b)) (p2820 a b)) (p5136 a b)) (p18048 a b)) (p18080 a b)) (p30751 a b)) (p3011 a b)) (p30771 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c323 a b)) (p844 a b)) (p462 a b)) (p5304 a b)) (p5313 a b)) (p3619 a b)) (p3617 a b)) (p3622 a b)) (p19509 a b)) rfl
theorem p39830 : (c5255 a b) = (c4602 a b) := tc_col_i a b (p39829 a b) (p15733 a b) rfl
theorem p39831 : (c4602 a b) = (c5255 a b) := tc_sym (p39830 a b)
theorem p39832 : (c5255 a b) = (c4602 a b) := tc_sym (p39831 a b)
theorem p39833 : (c4602 a b) = (c5255 a b) := tc_sym (p39832 a b)
theorem p39834 : (c4601 a b) = (c5254 a b) := tc_col a b (p39833 a b) (p15731 a b) (p19735 a b)
theorem p39835 : (c5254 a b) = (c4601 a b) := tc_sym (p39834 a b)
theorem p39836 : (c4602 a b) = (c5255 a b) := tc_sym (p39832 a b)
theorem p39837 : (c4602 a b) * TCGen.eval a b TCGen.B = (c1010 a b) := tc_cong a b (p39836 a b) (p30772 a b) rfl
theorem p39838 : (c1010 a b) * TCGen.eval a b TCGen.b = (c4602 a b) := tc_inv a b (p39837 a b)
theorem p39839 : (c4601 a b) = (c5254 a b) := tc_sym (p39835 a b)
theorem p39840 : (c5250 a b) = (c5253 a b) := tc_col a b (p39839 a b) (p19664 a b) (p19733 a b)
theorem p39841 : (c5253 a b) = (c5250 a b) := tc_sym (p39840 a b)
theorem p39842 : (c5250 a b) = (c5253 a b) := tc_sym (p39841 a b)
theorem p39843 : (c5250 a b) * TCGen.eval a b TCGen.b = (c5252 a b) := tc_cong a b (p39842 a b) (p19731 a b) rfl
theorem p39845 : (c5415 a b) * TCGen.eval a b TCGen.b = (c8009 a b) := rfl
theorem p39846 : (c8009 a b) * TCGen.eval a b TCGen.B = (c5415 a b) := tc_inv a b (p39845 a b)
theorem p39847 : (c8009 a b) * TCGen.eval a b TCGen.b = (c8010 a b) := rfl
theorem p39848 : (c8010 a b) * TCGen.eval a b TCGen.B = (c8009 a b) := tc_inv a b (p39847 a b)
theorem p39849 : (c8010 a b) * TCGen.eval a b TCGen.a = (c8011 a b) := rfl
theorem p39850 : (c8011 a b) * TCGen.eval a b TCGen.A = (c8010 a b) := tc_inv a b (p39849 a b)
theorem p39851 : (c8011 a b) * TCGen.eval a b TCGen.b = (c8012 a b) := rfl
theorem p39852 : (c8012 a b) * TCGen.eval a b TCGen.B = (c8011 a b) := tc_inv a b (p39851 a b)
theorem p39853 : (c8012 a b) * TCGen.eval a b TCGen.b = (c3828 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c324 a b)) (p8782 a b)) (p2597 a b)) (p23399 a b)) (p28646 a b)) (p39845 a b)) (p39847 a b)) (p39849 a b)) (p39851 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c324 a b)) (p1933 a b)) (p23546 a b)) (p39088 a b)) rfl
theorem p39854 : (c3828 a b) * TCGen.eval a b TCGen.B = (c8012 a b) := tc_inv a b (p39853 a b)
theorem p39855 : (c5414 a b) * TCGen.eval a b TCGen.B = (c8013 a b) := rfl
theorem p39856 : (c8013 a b) * TCGen.eval a b TCGen.b = (c5414 a b) := tc_inv a b (p39855 a b)
theorem p39857 : (c8013 a b) * TCGen.eval a b TCGen.a = (c8014 a b) := rfl
theorem p39858 : (c8014 a b) * TCGen.eval a b TCGen.A = (c8013 a b) := tc_inv a b (p39857 a b)
theorem p39859 : (c8014 a b) * TCGen.eval a b TCGen.B = (c3829 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c324 a b)) (p8782 a b)) (p8784 a b)) (p9088 a b)) (p28646 a b)) (p21007 a b)) (p39855 a b)) (p39857 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c324 a b)) (p5426 a b)) (p5428 a b)) (p39088 a b)) (p12651 a b)) rfl
theorem p39860 : (c3829 a b) * TCGen.eval a b TCGen.b = (c8014 a b) := tc_inv a b (p39859 a b)
theorem p39861 : (c1186 a b) * TCGen.eval a b TCGen.a = (c8015 a b) := rfl
theorem p39862 : (c8015 a b) * TCGen.eval a b TCGen.A = (c1186 a b) := tc_inv a b (p39861 a b)
theorem p39863 : (c8015 a b) * TCGen.eval a b TCGen.b = (c7724 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c324 a b)) (p8782 a b)) (p2597 a b)) (p2599 a b)) (p37015 a b)) (p39861 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c324 a b)) (p5426 a b)) (p8923 a b)) (p28482 a b)) (p33967 a b)) (p11537 a b)) (p11539 a b)) (p11541 a b)) (p35089 a b)) (p35094 a b)) (p34453 a b)) rfl
theorem p39864 : (c7724 a b) * TCGen.eval a b TCGen.B = (c8015 a b) := tc_inv a b (p39863 a b)
theorem p39865 : (c1185 a b) * TCGen.eval a b TCGen.B = (c8016 a b) := rfl
theorem p39866 : (c8016 a b) * TCGen.eval a b TCGen.b = (c1185 a b) := tc_inv a b (p39865 a b)
theorem p39867 : (c8016 a b) * TCGen.eval a b TCGen.a = (c8017 a b) := rfl
theorem p39869 : (c8017 a b) * TCGen.eval a b TCGen.B = (c8018 a b) := rfl
theorem p39871 : (c8018 a b) * TCGen.eval a b TCGen.B = (c8002 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c324 a b)) (p8782 a b)) (p8784 a b)) (p9088 a b)) (p23400 a b)) (p2599 a b)) (p37015 a b)) (p3485 a b)) (p39865 a b)) (p39867 a b)) (p39869 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c324 a b)) (p5426 a b)) (p5428 a b)) (p23547 a b)) (p1931 a b)) (p39807 a b)) rfl
theorem p39873 : (c642 a b) * TCGen.eval a b TCGen.B = (c8019 a b) := rfl
theorem p39874 : (c8019 a b) * TCGen.eval a b TCGen.b = (c642 a b) := tc_inv a b (p39873 a b)
theorem p39876 : (c893 a b) * TCGen.eval a b TCGen.b = (c8020 a b) := rfl
theorem p39877 : (c8020 a b) * TCGen.eval a b TCGen.B = (c893 a b) := tc_inv a b (p39876 a b)
theorem p39879 : (c7346 a b) * TCGen.eval a b TCGen.b = (c3530 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c330 a b)) (p8525 a b)) (p366 a b)) (p4119 a b)) (p8575 a b)) (p8617 a b)) (p38898 a b)) (p38891 a b)) (p38870 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c330 a b)) (p2093 a b)) (p2159 a b)) (p22705 a b)) rfl
theorem p39880 : (c7346 a b) = (c5388 a b) := tc_col_i a b (p39879 a b) (p22707 a b) rfl
theorem p39881 : (c5388 a b) = (c7346 a b) := tc_sym (p39880 a b)
theorem p39882 : (c7346 a b) = (c5388 a b) := tc_sym (p39881 a b)
theorem p39883 : (c5388 a b) = (c7346 a b) := tc_sym (p39882 a b)
theorem p39884 : (c7351 a b) = (c7347 a b) := tc_col a b (p39883 a b) (p32198 a b) (p32188 a b)
theorem p39885 : (c7347 a b) = (c7351 a b) := tc_sym (p39884 a b)
theorem p39886 : (c7351 a b) = (c7347 a b) := tc_sym (p39885 a b)
theorem p39887 : (c5388 a b) = (c7346 a b) := tc_sym (p39882 a b)
theorem p39888 : (c5387 a b) = (c7386 a b) := tc_col a b (p39887 a b) (p20684 a b) (p32652 a b)
theorem p39889 : (c7386 a b) = (c5387 a b) := tc_sym (p39888 a b)
theorem p39890 : (c5388 a b) = (c7346 a b) := tc_sym (p39882 a b)
theorem p39891 : (c5388 a b) * TCGen.eval a b TCGen.B = (c6962 a b) := tc_cong a b (p39890 a b) (p38871 a b) rfl
theorem p39892 : (c6962 a b) * TCGen.eval a b TCGen.b = (c5388 a b) := tc_inv a b (p39891 a b)
theorem p39893 : (c7347 a b) = (c7351 a b) := tc_sym (p39886 a b)
theorem p39894 : (c7348 a b) = (c7352 a b) := tc_col a b (p39893 a b) (p32190 a b) (p32200 a b)
theorem p39895 : (c7352 a b) = (c7348 a b) := tc_sym (p39894 a b)
theorem p39896 : (c7347 a b) = (c7351 a b) := tc_sym (p39886 a b)
theorem p39897 : (c7347 a b) * TCGen.eval a b TCGen.A = (c5388 a b) := tc_cong a b (p39896 a b) (p32199 a b) rfl
theorem p39898 : (c5388 a b) * TCGen.eval a b TCGen.a = (c7347 a b) := tc_inv a b (p39897 a b)
theorem p39899 : (c5387 a b) = (c7386 a b) := tc_sym (p39889 a b)
theorem p39900 : (c7381 a b) = (c7385 a b) := tc_col a b (p39899 a b) (p32638 a b) (p32650 a b)
theorem p39901 : (c7385 a b) = (c7381 a b) := tc_sym (p39900 a b)
theorem p39902 : (c7348 a b) = (c7352 a b) := tc_sym (p39895 a b)
theorem p39903 : (c7348 a b) * TCGen.eval a b TCGen.B = (c7353 a b) := tc_cong a b (p39902 a b) (p32202 a b) rfl
theorem p39904 : (c7353 a b) * TCGen.eval a b TCGen.b = (c7348 a b) := tc_inv a b (p39903 a b)
theorem p39905 : (c7381 a b) = (c7385 a b) := tc_sym (p39901 a b)
theorem p39906 : (c7381 a b) * TCGen.eval a b TCGen.b = (c7384 a b) := tc_cong a b (p39905 a b) (p32648 a b) rfl
theorem p39908 : (c615 a b) * TCGen.eval a b TCGen.a = (c8021 a b) := rfl
theorem p39909 : (c8021 a b) * TCGen.eval a b TCGen.A = (c615 a b) := tc_inv a b (p39908 a b)
theorem p39910 : (c8021 a b) * TCGen.eval a b TCGen.b = (c8022 a b) := rfl
theorem p39912 : (c8022 a b) * TCGen.eval a b TCGen.a = (c8023 a b) := rfl
theorem p39914 : (c8023 a b) * TCGen.eval a b TCGen.a = (c5610 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c330 a b)) (p8525 a b)) (p367 a b)) (p369 a b)) (p1860 a b)) (p1862 a b)) (p1864 a b)) (p39908 a b)) (p39910 a b)) (p39912 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c330 a b)) (p2093 a b)) (p9903 a b)) (p9900 a b)) (p30294 a b)) (p21918 a b)) (p21920 a b)) rfl
theorem p39916 : (c5614 a b) * TCGen.eval a b TCGen.a = (c8024 a b) := rfl
theorem p39918 : (c8024 a b) * TCGen.eval a b TCGen.a = (c5612 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c330 a b)) (p8525 a b)) (p367 a b)) (p2076 a b)) (p18297 a b)) (p20857 a b)) (p7626 a b)) (p21935 a b)) (p21933 a b)) (p39916 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c330 a b)) (p2093 a b)) (p2159 a b)) (p22705 a b)) (p30151 a b)) (p21924 a b)) (p21926 a b)) rfl
theorem p39920 : (c5607 a b) * TCGen.eval a b TCGen.a = (c7739 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c330 a b)) (p8525 a b)) (p367 a b)) (p2131 a b)) (p18294 a b)) (p20857 a b)) (p7626 a b)) (p21917 a b)) (p21915 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c330 a b)) (p1840 a b)) (p4583 a b)) (p22705 a b)) (p30151 a b)) (p21906 a b)) (p21908 a b)) (p34301 a b)) rfl
theorem p39921 : (c7739 a b) * TCGen.eval a b TCGen.A = (c5607 a b) := tc_inv a b (p39920 a b)
theorem p39922 : (c921 a b) * TCGen.eval a b TCGen.a = (c8025 a b) := rfl
theorem p39924 : (c8025 a b) * TCGen.eval a b TCGen.B = (c8026 a b) := rfl
theorem p39926 : (c8026 a b) * TCGen.eval a b TCGen.a = (c8027 a b) := rfl
theorem p39928 : (c8027 a b) * TCGen.eval a b TCGen.a = (c2732 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c333 a b)) (p8751 a b)) (p359 a b)) (p361 a b)) (p1875 a b)) (p2869 a b)) (p2753 a b)) (p39922 a b)) (p39924 a b)) (p39926 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c333 a b)) (p3019 a b)) (p9024 a b)) (p9021 a b)) (p29854 a b)) (p9055 a b)) (p9057 a b)) rfl
theorem p39930 : (c5545 a b) * TCGen.eval a b TCGen.a = (c8028 a b) := rfl
theorem p39932 : (c8028 a b) * TCGen.eval a b TCGen.a = (c5543 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c333 a b)) (p8751 a b)) (p359 a b)) (p3219 a b)) (p18121 a b)) (p7460 a b)) (p15858 a b)) (p21703 a b)) (p21701 a b)) (p39930 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c333 a b)) (p2761 a b)) (p5860 a b)) (p30562 a b)) (p30580 a b)) (p21692 a b)) (p21694 a b)) rfl
theorem p39933 : (c5543 a b) * TCGen.eval a b TCGen.A = (c8028 a b) := tc_inv a b (p39932 a b)
theorem p39934 : (c5540 a b) * TCGen.eval a b TCGen.a = (c8029 a b) := rfl
theorem p39936 : (c8029 a b) * TCGen.eval a b TCGen.a = (c5538 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c333 a b)) (p8751 a b)) (p359 a b)) (p2920 a b)) (p18118 a b)) (p7460 a b)) (p15858 a b)) (p21691 a b)) (p21689 a b)) (p39934 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c333 a b)) (p3019 a b)) (p3021 a b)) (p30562 a b)) (p30580 a b)) (p21680 a b)) (p21682 a b)) rfl
theorem p39938 : (c4633 a b) * TCGen.eval a b TCGen.b = (c7730 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c333 a b)) (p8751 a b)) (p8937 a b)) (p8943 a b)) (p8963 a b)) (p38800 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c333 a b)) (p3019 a b)) (p9024 a b)) (p19535 a b)) (p3742 a b)) (p29596 a b)) (p29570 a b)) (p35611 a b)) (p35607 a b)) (p34283 a b)) (p34281 a b)) rfl
theorem p39939 : (c7730 a b) * TCGen.eval a b TCGen.B = (c4633 a b) := tc_inv a b (p39938 a b)
theorem p39940 : (c5523 a b) * TCGen.eval a b TCGen.b = (c8030 a b) := rfl
theorem p39941 : (c8030 a b) * TCGen.eval a b TCGen.B = (c5523 a b) := tc_inv a b (p39940 a b)
theorem p39942 : (c8030 a b) * TCGen.eval a b TCGen.A = (c7168 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c333 a b)) (p8751 a b)) (p8937 a b)) (p8636 a b)) (p9134 a b)) (p21591 a b)) (p39940 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c333 a b)) (p2761 a b)) (p2765 a b)) (p2780 a b)) (p2776 a b)) (p3134 a b)) (p31180 a b)) (p5252 a b)) (p31162 a b)) (p31164 a b)) rfl
theorem p39943 : (c7168 a b) * TCGen.eval a b TCGen.a = (c8030 a b) := tc_inv a b (p39942 a b)
theorem p39944 : (c2758 a b) * TCGen.eval a b TCGen.a = (c8031 a b) := rfl
theorem p39945 : (c8031 a b) * TCGen.eval a b TCGen.A = (c2758 a b) := tc_inv a b (p39944 a b)
theorem p39946 : (c8031 a b) * TCGen.eval a b TCGen.b = (c8032 a b) := rfl
theorem p39947 : (c8032 a b) * TCGen.eval a b TCGen.B = (c8031 a b) := tc_inv a b (p39946 a b)
theorem p39948 : (c8032 a b) * TCGen.eval a b TCGen.A = (c8033 a b) := rfl
theorem p39949 : (c8033 a b) * TCGen.eval a b TCGen.a = (c8032 a b) := tc_inv a b (p39948 a b)
theorem p39950 : (c8033 a b) * TCGen.eval a b TCGen.B = (c8034 a b) := rfl
theorem p39951 : (c8034 a b) * TCGen.eval a b TCGen.b = (c8033 a b) := tc_inv a b (p39950 a b)
theorem p39952 : (c8034 a b) * TCGen.eval a b TCGen.a = (c8035 a b) := rfl
theorem p39953 : (c8035 a b) * TCGen.eval a b TCGen.A = (c8034 a b) := tc_inv a b (p39952 a b)
theorem p39954 : (c8035 a b) * TCGen.eval a b TCGen.b = (c8036 a b) := rfl
theorem p39955 : (c8036 a b) * TCGen.eval a b TCGen.B = (c8035 a b) := tc_inv a b (p39954 a b)
theorem p39956 : (c8036 a b) * TCGen.eval a b TCGen.A = (c8037 a b) := rfl
theorem p39957 : (c8037 a b) * TCGen.eval a b TCGen.a = (c8036 a b) := tc_inv a b (p39956 a b)
theorem p39958 : (c8037 a b) * TCGen.eval a b TCGen.B = (c6604 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c333 a b)) (p8751 a b)) (p8937 a b)) (p8636 a b)) (p9126 a b)) (p39944 a b)) (p39946 a b)) (p39948 a b)) (p39950 a b)) (p39952 a b)) (p39954 a b)) (p39956 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c333 a b)) (p3019 a b)) (p9053 a b)) (p21747 a b)) (p37978 a b)) rfl
theorem p39959 : (c6604 a b) * TCGen.eval a b TCGen.b = (c8037 a b) := tc_inv a b (p39958 a b)
theorem p39960 : (c7773 a b) * TCGen.eval a b TCGen.B = (c2777 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c333 a b)) (p8751 a b)) (p358 a b)) (p8732 a b)) (p8638 a b)) (p8943 a b)) (p8963 a b)) (p33053 a b)) (p8956 a b)) (p21737 a b)) (p37248 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c333 a b)) (p3019 a b)) (p3021 a b)) (p5859 a b)) (p2763 a b)) (p9182 a b)) rfl
theorem p39961 : (c2777 a b) * TCGen.eval a b TCGen.b = (c7773 a b) := tc_inv a b (p39960 a b)
theorem p39962 : (c4545 a b) * TCGen.eval a b TCGen.B = (c486 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c335 a b)) (p15800 a b)) (p15805 a b)) (p1425 a b)) (p14778 a b)) (p15481 a b)) (path_step a b (path_step a b (path_nil a b (c335 a b)) (p879 a b)) (p1355 a b)) rfl
theorem p39963 : (c4545 a b) = (c2525 a b) := tc_col_i a b (p39962 a b) (p8305 a b) rfl
theorem p39964 : (c2525 a b) = (c4545 a b) := tc_sym (p39963 a b)
theorem p39965 : (c4545 a b) = (c2525 a b) := tc_sym (p39964 a b)
theorem p39966 : (c2525 a b) = (c4545 a b) := tc_sym (p39965 a b)
theorem p39967 : (c2525 a b) * TCGen.eval a b TCGen.A = (c4314 a b) := tc_cong a b (p39966 a b) (p15482 a b) rfl
theorem p39968 : (c4314 a b) * TCGen.eval a b TCGen.a = (c2525 a b) := tc_inv a b (p39967 a b)
theorem p39969 : (c2525 a b) = (c4545 a b) := tc_sym (p39965 a b)
theorem p39970 : (c2520 a b) = (c4546 a b) := tc_col a b (p39969 a b) (p12584 a b) (p15483 a b)
theorem p39971 : (c4546 a b) = (c2520 a b) := tc_sym (p39970 a b)
theorem p39972 : (c2520 a b) = (c4546 a b) := tc_sym (p39971 a b)
theorem p39973 : (c3769 a b) = (c4547 a b) := tc_col a b (p39972 a b) (p12447 a b) (p15485 a b)
theorem p39974 : (c4547 a b) = (c3769 a b) := tc_sym (p39973 a b)
theorem p39975 : (c3769 a b) = (c4547 a b) := tc_sym (p39974 a b)
theorem p39976 : (c3778 a b) = (c4548 a b) := tc_col a b (p39975 a b) (p12595 a b) (p15487 a b)
theorem p39977 : (c4548 a b) = (c3778 a b) := tc_sym (p39976 a b)
theorem p39978 : (c3778 a b) = (c4548 a b) := tc_sym (p39977 a b)
theorem p39979 : (c3778 a b) * TCGen.eval a b TCGen.a = (c4549 a b) := tc_cong a b (p39978 a b) (p15489 a b) rfl
theorem p39980 : (c4549 a b) * TCGen.eval a b TCGen.A = (c3778 a b) := tc_inv a b (p39979 a b)
theorem p39981 : (c7787 a b) * TCGen.eval a b TCGen.B = (c2291 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c335 a b)) (p15800 a b)) (p1152 a b)) (p15836 a b)) (p34675 a b)) (p5589 a b)) (p37143 a b)) (p37145 a b)) (p37284 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c335 a b)) (p879 a b)) (p1355 a b)) (p7271 a b)) rfl
theorem p39982 : (c7787 a b) = (c2297 a b) := tc_col_i a b (p39981 a b) (p7287 a b) rfl
theorem p39983 : (c2297 a b) = (c7787 a b) := tc_sym (p39982 a b)
theorem p39984 : (c7787 a b) = (c2297 a b) := tc_sym (p39983 a b)
theorem p39985 : (c2297 a b) = (c7787 a b) := tc_sym (p39984 a b)
theorem p39986 : (c2297 a b) * TCGen.eval a b TCGen.A = (c2894 a b) := tc_cong a b (p39985 a b) (p37285 a b) rfl
theorem p39987 : (c2894 a b) * TCGen.eval a b TCGen.a = (c2297 a b) := tc_inv a b (p39986 a b)
theorem p39988 : (c2297 a b) = (c7787 a b) := tc_sym (p39984 a b)
theorem p39989 : (c2289 a b) = (c7804 a b) := tc_col a b (p39988 a b) (p24033 a b) (p37365 a b)
theorem p39990 : (c7804 a b) = (c2289 a b) := tc_sym (p39989 a b)
theorem p39991 : (c2289 a b) = (c7804 a b) := tc_sym (p39990 a b)
theorem p39992 : (c2288 a b) = (c7805 a b) := tc_col a b (p39991 a b) (p7265 a b) (p37367 a b)
theorem p39993 : (c7805 a b) = (c2288 a b) := tc_sym (p39992 a b)
theorem p39994 : (c2288 a b) = (c7805 a b) := tc_sym (p39993 a b)
theorem p39995 : (c6138 a b) = (c7806 a b) := tc_col a b (p39994 a b) (p24458 a b) (p37369 a b)
theorem p39996 : (c7806 a b) = (c6138 a b) := tc_sym (p39995 a b)
theorem p39997 : (c6138 a b) = (c7806 a b) := tc_sym (p39996 a b)
theorem p39998 : (c6138 a b) * TCGen.eval a b TCGen.a = (c7807 a b) := tc_cong a b (p39997 a b) (p37371 a b) rfl
theorem p39999 : (c7807 a b) * TCGen.eval a b TCGen.A = (c6138 a b) := tc_inv a b (p39998 a b)
theorem p40000 : (c5942 a b) * TCGen.eval a b TCGen.a = (c336 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c335 a b)) (p15800 a b)) (p1152 a b)) (p1154 a b)) (p1453 a b)) (p1455 a b)) (p19499 a b)) (p4304 a b)) (p19628 a b)) (p30040 a b)) (p30036 a b)) (p8573 a b)) (p884 a b)) (p7648 a b)) (p23870 a b)) (path_step a b (path_nil a b (c335 a b)) (p879 a b)) rfl
theorem p40001 : (c5942 a b) = (c486 a b) := tc_col_i a b (p40000 a b) (p1355 a b) rfl
theorem p40002 : (c486 a b) = (c5942 a b) := tc_sym (p40001 a b)
theorem p40003 : (c5942 a b) = (c486 a b) := tc_sym (p40002 a b)
theorem p40004 : (c486 a b) = (c5942 a b) := tc_sym (p40003 a b)
theorem p40005 : (c2291 a b) = (c2385 a b) := tc_col a b (p40004 a b) (p7271 a b) (p23871 a b)
theorem p40006 : (c2385 a b) = (c2291 a b) := tc_sym (p40005 a b)
theorem p40007 : (c486 a b) = (c5942 a b) := tc_sym (p40003 a b)
theorem p40008 : (c2525 a b) = (c5943 a b) := tc_col a b (p40007 a b) (p8305 a b) (p23872 a b)
theorem p40009 : (c5943 a b) = (c2525 a b) := tc_sym (p40008 a b)
theorem p40013 : (c2291 a b) = (c2385 a b) := tc_sym (p40006 a b)
theorem p40014 : (c2291 a b) * TCGen.eval a b TCGen.A = (c337 a b) := tc_cong a b (p40013 a b) (p7649 a b) rfl
theorem p40015 : (c337 a b) * TCGen.eval a b TCGen.a = (c2291 a b) := tc_inv a b (p40014 a b)
theorem p40016 : (c2291 a b) = (c2385 a b) := tc_sym (p40006 a b)
theorem p40017 : (c2297 a b) = (c2386 a b) := tc_col a b (p40016 a b) (p7287 a b) (p7650 a b)
theorem p40018 : (c2386 a b) = (c2297 a b) := tc_sym (p40017 a b)
theorem p40022 : (c2525 a b) = (c5943 a b) := tc_sym (p40009 a b)
theorem p40023 : (c2520 a b) = (c5944 a b) := tc_col a b (p40022 a b) (p12584 a b) (p23874 a b)
theorem p40024 : (c5944 a b) = (c2520 a b) := tc_sym (p40023 a b)
theorem p40025 : (c2297 a b) = (c2386 a b) := tc_sym (p40018 a b)
theorem p40026 : (c2297 a b) * TCGen.eval a b TCGen.a = (c7951 a b) := tc_cong a b (p40025 a b) (p39547 a b) rfl
theorem p40027 : (c7951 a b) * TCGen.eval a b TCGen.A = (c2297 a b) := tc_inv a b (p40026 a b)
theorem p40028 : (c2297 a b) = (c2386 a b) := tc_sym (p40018 a b)
theorem p40029 : (c2289 a b) = (c2387 a b) := tc_col a b (p40028 a b) (p24033 a b) (p7652 a b)
theorem p40030 : (c2387 a b) = (c2289 a b) := tc_sym (p40029 a b)
theorem p40031 : (c2520 a b) = (c5944 a b) := tc_sym (p40024 a b)
theorem p40032 : (c3769 a b) = (c5945 a b) := tc_col a b (p40031 a b) (p12447 a b) (p23876 a b)
theorem p40033 : (c5945 a b) = (c3769 a b) := tc_sym (p40032 a b)
theorem p40034 : (c2289 a b) = (c2387 a b) := tc_sym (p40030 a b)
theorem p40035 : (c2289 a b) * TCGen.eval a b TCGen.a = (c2100 a b) := tc_cong a b (p40034 a b) (p7654 a b) rfl
theorem p40036 : (c2100 a b) * TCGen.eval a b TCGen.A = (c2289 a b) := tc_inv a b (p40035 a b)
theorem p40037 : (c3769 a b) = (c5945 a b) := tc_sym (p40033 a b)
theorem p40038 : (c3769 a b) * TCGen.eval a b TCGen.a = (c3591 a b) := tc_cong a b (p40037 a b) (p31727 a b) rfl
theorem p40039 : (c3591 a b) * TCGen.eval a b TCGen.A = (c3769 a b) := tc_inv a b (p40038 a b)
theorem p40040 : (c3769 a b) = (c5945 a b) := tc_sym (p40033 a b)
theorem p40041 : (c3770 a b) = (c6897 a b) := tc_col a b (p40040 a b) (p12449 a b) (p31733 a b)
theorem p40042 : (c6897 a b) = (c3770 a b) := tc_sym (p40041 a b)
theorem p40043 : (c3769 a b) = (c5945 a b) := tc_sym (p40033 a b)
theorem p40044 : (c3778 a b) = (c6500 a b) := tc_col a b (p40043 a b) (p12595 a b) (p31894 a b)
theorem p40045 : (c6500 a b) = (c3778 a b) := tc_sym (p40044 a b)
theorem p40046 : (c3770 a b) = (c6897 a b) := tc_sym (p40042 a b)
theorem p40047 : (c3770 a b) * TCGen.eval a b TCGen.a = (c6898 a b) := tc_cong a b (p40046 a b) (p27663 a b) rfl
theorem p40048 : (c6898 a b) * TCGen.eval a b TCGen.A = (c3770 a b) := tc_inv a b (p40047 a b)
theorem p40049 : (c3770 a b) = (c6897 a b) := tc_sym (p40042 a b)
theorem p40050 : (c3771 a b) = (c7408 a b) := tc_col a b (p40049 a b) (p12451 a b) (p32709 a b)
theorem p40051 : (c7408 a b) = (c3771 a b) := tc_sym (p40050 a b)
theorem p40052 : (c3778 a b) = (c6500 a b) := tc_sym (p40045 a b)
theorem p40053 : (c3778 a b) * TCGen.eval a b TCGen.A = (c6499 a b) := tc_cong a b (p40052 a b) (p26114 a b) rfl
theorem p40054 : (c6499 a b) * TCGen.eval a b TCGen.a = (c3778 a b) := tc_inv a b (p40053 a b)
theorem p40055 : (c3778 a b) = (c6500 a b) := tc_sym (p40045 a b)
theorem p40056 : (c3779 a b) = (c7406 a b) := tc_col a b (p40055 a b) (p12479 a b) (p32703 a b)
theorem p40057 : (c7406 a b) = (c3779 a b) := tc_sym (p40056 a b)
theorem p40058 : (c3771 a b) = (c7408 a b) := tc_sym (p40051 a b)
theorem p40059 : (c3771 a b) * TCGen.eval a b TCGen.A = (c7407 a b) := tc_cong a b (p40058 a b) (p32707 a b) rfl
theorem p40060 : (c7407 a b) * TCGen.eval a b TCGen.a = (c3771 a b) := tc_inv a b (p40059 a b)
theorem p40061 : (c3779 a b) = (c7406 a b) := tc_sym (p40057 a b)
theorem p40062 : (c3779 a b) * TCGen.eval a b TCGen.A = (c7405 a b) := tc_cong a b (p40061 a b) (p32701 a b) rfl
theorem p40063 : (c7405 a b) * TCGen.eval a b TCGen.a = (c3779 a b) := tc_inv a b (p40062 a b)
theorem p40064 : (c5546 a b) * TCGen.eval a b TCGen.A = (c8038 a b) := rfl
theorem p40065 : (c8038 a b) * TCGen.eval a b TCGen.a = (c5546 a b) := tc_inv a b (p40064 a b)
theorem p40066 : (c8038 a b) * TCGen.eval a b TCGen.a = (c4597 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c335 a b)) (p15800 a b)) (p1152 a b)) (p7463 a b)) (p7461 a b)) (p7460 a b)) (p15858 a b)) (p21703 a b)) (p40064 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c335 a b)) (p15800 a b)) (p15805 a b)) (p3268 a b)) (p35994 a b)) (p35993 a b)) (p3266 a b)) (p15721 a b)) rfl
theorem p40067 : (c5546 a b) = (c4597 a b) := tc_col a b rfl (p40065 a b) (p40066 a b)
theorem p40068 : (c4597 a b) = (c5546 a b) := tc_sym (p40067 a b)
theorem p40069 : (c5546 a b) = (c4597 a b) := tc_sym (p40068 a b)
theorem p40070 : (c4597 a b) = (c5546 a b) := tc_sym (p40069 a b)
theorem p40071 : (c4597 a b) * TCGen.eval a b TCGen.A = (c8038 a b) := tc_cong a b (p40070 a b) (p40064 a b) rfl
theorem p40072 : (c8038 a b) * TCGen.eval a b TCGen.a = (c4597 a b) := tc_inv a b (p40071 a b)
theorem p40073 : (c4597 a b) = (c5546 a b) := tc_sym (p40069 a b)
theorem p40074 : (c4596 a b) = (c5545 a b) := tc_col a b (p40073 a b) (p15719 a b) (p21701 a b)
theorem p40075 : (c5545 a b) = (c4596 a b) := tc_sym (p40074 a b)
theorem p40076 : (c4597 a b) = (c5546 a b) := tc_sym (p40069 a b)
theorem p40077 : (c4597 a b) * TCGen.eval a b TCGen.B = (c2345 a b) := tc_cong a b (p40076 a b) (p21702 a b) rfl
theorem p40078 : (c2345 a b) * TCGen.eval a b TCGen.b = (c4597 a b) := tc_inv a b (p40077 a b)
theorem p40079 : (c4596 a b) = (c5545 a b) := tc_sym (p40075 a b)
theorem p40080 : (c4596 a b) * TCGen.eval a b TCGen.a = (c8028 a b) := tc_cong a b (p40079 a b) (p39930 a b) rfl
theorem p40081 : (c8028 a b) * TCGen.eval a b TCGen.A = (c4596 a b) := tc_inv a b (p40080 a b)
theorem p40082 : (c4596 a b) = (c5545 a b) := tc_sym (p40075 a b)
theorem p40083 : (c4595 a b) = (c5544 a b) := tc_col a b (p40082 a b) (p15717 a b) (p21699 a b)
theorem p40084 : (c5544 a b) = (c4595 a b) := tc_sym (p40083 a b)
theorem p40085 : (c4595 a b) = (c5544 a b) := tc_sym (p40084 a b)
theorem p40086 : (c4595 a b) * TCGen.eval a b TCGen.A = (c5543 a b) := tc_cong a b (p40085 a b) (p21697 a b) rfl
theorem p40088 : (c7548 a b) * TCGen.eval a b TCGen.b = (c8039 a b) := rfl
theorem p40089 : (c8039 a b) * TCGen.eval a b TCGen.B = (c7548 a b) := tc_inv a b (p40088 a b)
theorem p40090 : (c8039 a b) * TCGen.eval a b TCGen.a = (c8040 a b) := rfl
theorem p40091 : (c8040 a b) * TCGen.eval a b TCGen.A = (c8039 a b) := tc_inv a b (p40090 a b)
theorem p40092 : (c8040 a b) * TCGen.eval a b TCGen.a = (c5575 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c335 a b)) (p15800 a b)) (p1152 a b)) (p7463 a b)) (p15861 a b)) (p21480 a b)) (p35355 a b)) (p33336 a b)) (p40088 a b)) (p40090 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c335 a b)) (p878 a b)) (p887 a b)) (p1275 a b)) (p1408 a b)) (p20860 a b)) (p21791 a b)) rfl
theorem p40093 : (c5575 a b) * TCGen.eval a b TCGen.A = (c8040 a b) := tc_inv a b (p40092 a b)
theorem p40094 : (c7547 a b) * TCGen.eval a b TCGen.B = (c8041 a b) := rfl
theorem p40095 : (c8041 a b) * TCGen.eval a b TCGen.b = (c7547 a b) := tc_inv a b (p40094 a b)
theorem p40096 : (c8041 a b) * TCGen.eval a b TCGen.B = (c8039 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c335 a b)) (p15800 a b)) (p1152 a b)) (p15836 a b)) (p21474 a b)) (p21480 a b)) (p35355 a b)) (p40094 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c335 a b)) (p879 a b)) (p1364 a b)) (p1275 a b)) (p1408 a b)) (p20854 a b)) (p21794 a b)) (p40093 a b)) (p40091 a b)) rfl
theorem p40097 : (c8039 a b) * TCGen.eval a b TCGen.b = (c8041 a b) := tc_inv a b (p40096 a b)
theorem p40098 : (c4636 a b) * TCGen.eval a b TCGen.b = (c7724 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c335 a b)) (p15800 a b)) (p15802 a b)) (p15783 a b)) (p15818 a b)) (p15327 a b)) (p16019 a b)) (p16021 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c335 a b)) (p878 a b)) (p1307 a b)) (p204 a b)) (p1413 a b)) (p12020 a b)) (p7640 a b)) (p28401 a b)) (p34453 a b)) rfl
theorem p40099 : (c4636 a b) = (c8015 a b) := tc_col_i a b (p40098 a b) (p39864 a b) rfl
theorem p40100 : (c8015 a b) = (c4636 a b) := tc_sym (p40099 a b)
theorem p40101 : (c4636 a b) = (c8015 a b) := tc_sym (p40100 a b)
theorem p40102 : (c4636 a b) * TCGen.eval a b TCGen.A = (c1186 a b) := tc_cong a b (p40101 a b) (p39862 a b) rfl
theorem p40103 : (c1186 a b) * TCGen.eval a b TCGen.a = (c4636 a b) := tc_inv a b (p40102 a b)
theorem p40104 : (c4636 a b) = (c8015 a b) := tc_sym (p40100 a b)
theorem p40105 : (c4636 a b) * TCGen.eval a b TCGen.b = (c7724 a b) := tc_cong a b (p40104 a b) (p39863 a b) rfl
theorem p40106 : (c7724 a b) * TCGen.eval a b TCGen.B = (c4636 a b) := tc_inv a b (p40105 a b)
theorem p40107 : (c2525 a b) * TCGen.eval a b TCGen.a = (c8042 a b) := rfl
theorem p40108 : (c8042 a b) * TCGen.eval a b TCGen.A = (c2525 a b) := tc_inv a b (p40107 a b)
theorem p40110 : (c7951 a b) * TCGen.eval a b TCGen.a = (c7752 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p881 a b)) (p40015 a b)) (p7287 a b)) (p40026 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p880 a b)) (p1319 a b)) (p1155 a b)) (p15836 a b)) (p6003 a b)) (p38882 a b)) (p37143 a b)) rfl
theorem p40111 : (c7951 a b) = (c7796 a b) := tc_col_i a b (p40110 a b) (p37344 a b) rfl
theorem p40112 : (c7796 a b) = (c7951 a b) := tc_sym (p40111 a b)
theorem p40113 : (c7951 a b) = (c7796 a b) := tc_sym (p40112 a b)
theorem p40114 : (c7796 a b) = (c7951 a b) := tc_sym (p40113 a b)
theorem p40115 : (c7796 a b) * TCGen.eval a b TCGen.A = (c2297 a b) := tc_cong a b (p40114 a b) (p40027 a b) rfl
theorem p40116 : (c2297 a b) * TCGen.eval a b TCGen.a = (c7796 a b) := tc_inv a b (p40115 a b)
theorem p40117 : (c7796 a b) = (c7951 a b) := tc_sym (p40113 a b)
theorem p40118 : (c7796 a b) * TCGen.eval a b TCGen.B = (c7952 a b) := tc_cong a b (p40117 a b) (p39549 a b) rfl
theorem p40120 : (c2290 a b) * TCGen.eval a b TCGen.a = (c8043 a b) := rfl
theorem p40121 : (c8043 a b) * TCGen.eval a b TCGen.A = (c2290 a b) := tc_inv a b (p40120 a b)
theorem p40122 : (c8043 a b) * TCGen.eval a b TCGen.a = (c8044 a b) := rfl
theorem p40123 : (c8044 a b) * TCGen.eval a b TCGen.A = (c8043 a b) := tc_inv a b (p40122 a b)
theorem p40124 : (c8044 a b) * TCGen.eval a b TCGen.B = (c8045 a b) := rfl
theorem p40125 : (c8045 a b) * TCGen.eval a b TCGen.b = (c8044 a b) := tc_inv a b (p40124 a b)
theorem p40126 : (c8045 a b) * TCGen.eval a b TCGen.a = (c1574 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p881 a b)) (p40015 a b)) (p7269 a b)) (p40120 a b)) (p40122 a b)) (p40124 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p1364 a b)) (p1275 a b)) (p1408 a b)) (p20854 a b)) (p4791 a b)) rfl
theorem p40127 : (c1574 a b) * TCGen.eval a b TCGen.A = (c8045 a b) := tc_inv a b (p40126 a b)
theorem p40128 : (c8042 a b) * TCGen.eval a b TCGen.a = (c4313 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p881 a b)) (p40015 a b)) (p7270 a b)) (p8305 a b)) (p40107 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p880 a b)) (p1319 a b)) (p1155 a b)) (p1153 a b)) (p15805 a b)) (p3268 a b)) (p35994 a b)) (p15157 a b)) (p14778 a b)) (p14776 a b)) rfl
theorem p40129 : (c4313 a b) * TCGen.eval a b TCGen.A = (c8042 a b) := tc_inv a b (p40128 a b)
theorem p40130 : (c2521 a b) * TCGen.eval a b TCGen.a = (c8046 a b) := rfl
theorem p40131 : (c8046 a b) * TCGen.eval a b TCGen.A = (c2521 a b) := tc_inv a b (p40130 a b)
theorem p40132 : (c8046 a b) * TCGen.eval a b TCGen.a = (c8047 a b) := rfl
theorem p40134 : (c8047 a b) * TCGen.eval a b TCGen.a = (c8048 a b) := rfl
theorem p40135 : (c8048 a b) * TCGen.eval a b TCGen.A = (c8047 a b) := tc_inv a b (p40134 a b)
theorem p40136 : (c8048 a b) * TCGen.eval a b TCGen.B = (c8049 a b) := rfl
theorem p40137 : (c8049 a b) * TCGen.eval a b TCGen.b = (c8048 a b) := tc_inv a b (p40136 a b)
theorem p40138 : (c8049 a b) * TCGen.eval a b TCGen.a = (c7077 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p881 a b)) (p40015 a b)) (p7270 a b)) (p8295 a b)) (p40130 a b)) (p40132 a b)) (p40134 a b)) (p40136 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p1364 a b)) (p1275 a b)) (p1408 a b)) (p20823 a b)) (p1471 a b)) (p2377 a b)) (p36318 a b)) rfl
theorem p40139 : (c7077 a b) * TCGen.eval a b TCGen.A = (c8049 a b) := tc_inv a b (p40138 a b)
theorem p40140 : (c7796 a b) * TCGen.eval a b TCGen.b = (c4468 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p881 a b)) (p40015 a b)) (p7287 a b)) (p39986 a b)) (p39987 a b)) (p40116 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p881 a b)) (p1367 a b)) (p8798 a b)) (p28989 a b)) (p28990 a b)) (p8908 a b)) (p35193 a b)) (p15246 a b)) (p15247 a b)) rfl
theorem p40141 : (c7796 a b) = (c7441 a b) := tc_col_i a b (p40140 a b) (p35198 a b) rfl
theorem p40142 : (c7441 a b) = (c7796 a b) := tc_sym (p40141 a b)
theorem p40143 : (c7796 a b) = (c7441 a b) := tc_sym (p40142 a b)
theorem p40144 : (c7441 a b) = (c7796 a b) := tc_sym (p40143 a b)
theorem p40145 : (c7441 a b) * TCGen.eval a b TCGen.a = (c7752 a b) := tc_cong a b (p40144 a b) (p37345 a b) rfl
theorem p40146 : (c7752 a b) * TCGen.eval a b TCGen.A = (c7441 a b) := tc_inv a b (p40145 a b)
theorem p40147 : (c7441 a b) = (c7796 a b) := tc_sym (p40143 a b)
theorem p40148 : (c7499 a b) = (c2297 a b) := tc_col a b (p40147 a b) (p33183 a b) (p40115 a b)
theorem p40149 : (c2297 a b) = (c7499 a b) := tc_sym (p40148 a b)
theorem p40150 : (c7499 a b) = (c2297 a b) := tc_sym (p40149 a b)
theorem p40151 : (c7441 a b) = (c7796 a b) := tc_sym (p40143 a b)
theorem p40152 : (c7440 a b) = (c7952 a b) := tc_col a b (p40151 a b) (p32943 a b) (p40118 a b)
theorem p40153 : (c7952 a b) = (c7440 a b) := tc_sym (p40152 a b)
theorem p40154 : (c2297 a b) = (c7499 a b) := tc_sym (p40150 a b)
theorem p40155 : (c2297 a b) * TCGen.eval a b TCGen.a = (c7441 a b) := tc_cong a b (p40154 a b) (p33182 a b) rfl
theorem p40156 : (c7441 a b) * TCGen.eval a b TCGen.A = (c2297 a b) := tc_inv a b (p40155 a b)
theorem p40157 : (c2297 a b) = (c7499 a b) := tc_sym (p40150 a b)
theorem p40158 : (c2289 a b) = (c7498 a b) := tc_col a b (p40157 a b) (p24033 a b) (p33181 a b)
theorem p40159 : (c7498 a b) = (c2289 a b) := tc_sym (p40158 a b)
theorem p40160 : (c7440 a b) = (c7952 a b) := tc_sym (p40153 a b)
theorem p40161 : (c7440 a b) * TCGen.eval a b TCGen.a = (c7953 a b) := tc_cong a b (p40160 a b) (p39551 a b) rfl
theorem p40162 : (c7953 a b) * TCGen.eval a b TCGen.A = (c7440 a b) := tc_inv a b (p40161 a b)
theorem p40163 : (c2289 a b) = (c7498 a b) := tc_sym (p40159 a b)
theorem p40164 : (c2288 a b) = (c7497 a b) := tc_col a b (p40163 a b) (p7265 a b) (p33179 a b)
theorem p40165 : (c7497 a b) = (c2288 a b) := tc_sym (p40164 a b)
theorem p40166 : (c2288 a b) = (c7497 a b) := tc_sym (p40165 a b)
theorem p40167 : (c6144 a b) = (c7496 a b) := tc_col a b (p40166 a b) (p24482 a b) (p33177 a b)
theorem p40168 : (c7496 a b) = (c6144 a b) := tc_sym (p40167 a b)
theorem p40169 : (c6144 a b) = (c7496 a b) := tc_sym (p40168 a b)
theorem p40170 : (c6144 a b) * TCGen.eval a b TCGen.A = (c7495 a b) := tc_cong a b (p40169 a b) (p33175 a b) rfl
theorem p40171 : (c7495 a b) * TCGen.eval a b TCGen.a = (c6144 a b) := tc_inv a b (p40170 a b)
theorem p40172 : (c2290 a b) * TCGen.eval a b TCGen.A = (c8050 a b) := rfl
theorem p40173 : (c8050 a b) * TCGen.eval a b TCGen.a = (c2290 a b) := tc_inv a b (p40172 a b)
theorem p40174 : (c8043 a b) * TCGen.eval a b TCGen.B = (c8051 a b) := rfl
theorem p40175 : (c8051 a b) * TCGen.eval a b TCGen.b = (c8043 a b) := tc_inv a b (p40174 a b)
theorem p40176 : (c8051 a b) * TCGen.eval a b TCGen.A = (c8052 a b) := rfl
theorem p40177 : (c8052 a b) * TCGen.eval a b TCGen.a = (c8051 a b) := tc_inv a b (p40176 a b)
theorem p40178 : (c8052 a b) * TCGen.eval a b TCGen.a = (c2679 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p881 a b)) (p40015 a b)) (p7269 a b)) (p40172 a b)) (p40173 a b)) (p40120 a b)) (p40174 a b)) (p40176 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p881 a b)) (p883 a b)) (p8574 a b)) (p30037 a b)) (p30036 a b)) (p8704 a b)) (p8890 a b)) rfl
theorem p40179 : (c8051 a b) = (c2679 a b) := tc_col a b rfl (p40177 a b) (p40178 a b)
theorem p40180 : (c2679 a b) = (c8051 a b) := tc_sym (p40179 a b)
theorem p40181 : (c8051 a b) = (c2679 a b) := tc_sym (p40180 a b)
theorem p40182 : (c2679 a b) = (c8051 a b) := tc_sym (p40181 a b)
theorem p40183 : (c2679 a b) * TCGen.eval a b TCGen.A = (c8052 a b) := tc_cong a b (p40182 a b) (p40176 a b) rfl
theorem p40184 : (c8052 a b) * TCGen.eval a b TCGen.a = (c2679 a b) := tc_inv a b (p40183 a b)
theorem p40185 : (c2679 a b) = (c8051 a b) := tc_sym (p40181 a b)
theorem p40186 : (c2679 a b) * TCGen.eval a b TCGen.b = (c8043 a b) := tc_cong a b (p40185 a b) (p40175 a b) rfl
theorem p40187 : (c8043 a b) * TCGen.eval a b TCGen.B = (c2679 a b) := tc_inv a b (p40186 a b)
theorem p40188 : (c6022 a b) * TCGen.eval a b TCGen.a = (c8053 a b) := rfl
theorem p40190 : (c8053 a b) * TCGen.eval a b TCGen.B = (c8054 a b) := rfl
theorem p40191 : (c8054 a b) * TCGen.eval a b TCGen.b = (c8053 a b) := tc_inv a b (p40190 a b)
theorem p40192 : (c8054 a b) * TCGen.eval a b TCGen.a = (c8055 a b) := rfl
theorem p40193 : (c8055 a b) * TCGen.eval a b TCGen.A = (c8054 a b) := tc_inv a b (p40192 a b)
theorem p40194 : (c8055 a b) * TCGen.eval a b TCGen.b = (c4092 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p881 a b)) (p883 a b)) (p8707 a b)) (p23886 a b)) (p23890 a b)) (p24125 a b)) (p40188 a b)) (p40190 a b)) (p40192 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p1364 a b)) (p1275 a b)) (p1411 a b)) (p1398 a b)) (p13952 a b)) (p13936 a b)) rfl
theorem p40195 : (c4092 a b) * TCGen.eval a b TCGen.B = (c8055 a b) := tc_inv a b (p40194 a b)
theorem p40196 : (c6275 a b) * TCGen.eval a b TCGen.A = (c8056 a b) := rfl
theorem p40197 : (c8056 a b) * TCGen.eval a b TCGen.a = (c6275 a b) := tc_inv a b (p40196 a b)
theorem p40198 : (c8056 a b) * TCGen.eval a b TCGen.b = (c8057 a b) := rfl
theorem p40199 : (c8057 a b) * TCGen.eval a b TCGen.B = (c8056 a b) := tc_inv a b (p40198 a b)
theorem p40200 : (c8057 a b) * TCGen.eval a b TCGen.a = (c8058 a b) := rfl
theorem p40201 : (c8058 a b) * TCGen.eval a b TCGen.A = (c8057 a b) := tc_inv a b (p40200 a b)
theorem p40202 : (c8058 a b) * TCGen.eval a b TCGen.b = (c4558 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p881 a b)) (p883 a b)) (p8574 a b)) (p8704 a b)) (p24867 a b)) (p24869 a b)) (p40196 a b)) (p40198 a b)) (p40200 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p880 a b)) (p15800 a b)) (p15805 a b)) (p3268 a b)) (p3266 a b)) (p15511 a b)) rfl
theorem p40203 : (c4558 a b) * TCGen.eval a b TCGen.B = (c8058 a b) := tc_inv a b (p40202 a b)
theorem p40204 : (c6021 a b) * TCGen.eval a b TCGen.b = (c3181 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p881 a b)) (p883 a b)) (p885 a b)) (p896 a b)) (p8911 a b)) (p9286 a b)) (p24122 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c336 a b)) (p880 a b)) (p878 a b)) (p887 a b)) (p1275 a b)) (p1411 a b)) (p13966 a b)) (p8372 a b)) (p18061 a b)) rfl
theorem p40205 : (c6021 a b) = (c3876 a b) := tc_col_i a b (p40204 a b) (p18066 a b) rfl
theorem p40206 : (c3876 a b) = (c6021 a b) := tc_sym (p40205 a b)
theorem p40207 : (c6021 a b) = (c3876 a b) := tc_sym (p40206 a b)
theorem p40208 : (c3876 a b) = (c6021 a b) := tc_sym (p40207 a b)
theorem p40209 : (c3875 a b) = (c6101 a b) := tc_col a b (p40208 a b) (p12814 a b) (p24366 a b)
theorem p40210 : (c6101 a b) = (c3875 a b) := tc_sym (p40209 a b)
theorem p40211 : (c3876 a b) = (c6021 a b) := tc_sym (p40207 a b)
theorem p40212 : (c5079 a b) = (c2818 a b) := tc_col a b (p40211 a b) (p17826 a b) (p24123 a b)
theorem p40213 : (c2818 a b) = (c5079 a b) := tc_sym (p40212 a b)
theorem p40214 : (c5079 a b) = (c2818 a b) := tc_sym (p40213 a b)
theorem p40215 : (c3875 a b) = (c6101 a b) := tc_sym (p40210 a b)
theorem p40216 : (c7482 a b) = (c7491 a b) := tc_col a b (p40215 a b) (p33143 a b) (p33165 a b)
theorem p40217 : (c7491 a b) = (c7482 a b) := tc_sym (p40216 a b)
theorem p40218 : (c3875 a b) = (c6101 a b) := tc_sym (p40210 a b)
theorem p40219 : (c6627 a b) = (c6100 a b) := tc_col a b (p40218 a b) (p29671 a b) (p24364 a b)
theorem p40220 : (c6100 a b) = (c6627 a b) := tc_sym (p40219 a b)
theorem p40221 : (c6627 a b) = (c6100 a b) := tc_sym (p40220 a b)
theorem p40222 : (c2818 a b) = (c5079 a b) := tc_sym (p40214 a b)
theorem p40223 : (c5941 a b) = (c6015 a b) := tc_col a b (p40222 a b) (p23866 a b) (p24105 a b)
theorem p40224 : (c6015 a b) = (c5941 a b) := tc_sym (p40223 a b)
theorem p40228 : (c2818 a b) = (c5079 a b) := tc_sym (p40214 a b)
theorem p40229 : (c2818 a b) * TCGen.eval a b TCGen.b = (c3876 a b) := tc_cong a b (p40228 a b) (p17827 a b) rfl
theorem p40230 : (c3876 a b) * TCGen.eval a b TCGen.B = (c2818 a b) := tc_inv a b (p40229 a b)
theorem p40231 : (c7482 a b) = (c7491 a b) := tc_sym (p40217 a b)
theorem p40232 : (c7482 a b) * TCGen.eval a b TCGen.b = (c7490 a b) := tc_cong a b (p40231 a b) (p33163 a b) rfl
theorem p40233 : (c7490 a b) * TCGen.eval a b TCGen.B = (c7482 a b) := tc_inv a b (p40232 a b)
theorem p40234 : (c6100 a b) = (c6627 a b) := tc_sym (p40221 a b)
theorem p40235 : (c6100 a b) * TCGen.eval a b TCGen.a = (c3677 a b) := tc_cong a b (p40234 a b) (p29600 a b) rfl
theorem p40237 : (c6100 a b) = (c6627 a b) := tc_sym (p40221 a b)
theorem p40238 : (c6099 a b) = (c6626 a b) := tc_col a b (p40237 a b) (p24362 a b) (p26517 a b)
theorem p40239 : (c6626 a b) = (c6099 a b) := tc_sym (p40238 a b)
theorem p40240 : (c6100 a b) = (c6627 a b) := tc_sym (p40221 a b)
theorem p40241 : (c6100 a b) * TCGen.eval a b TCGen.b = (c3875 a b) := tc_cong a b (p40240 a b) (p29670 a b) rfl
theorem p40243 : (c5941 a b) = (c6015 a b) := tc_sym (p40224 a b)
theorem p40244 : (c5083 a b) = (c5077 a b) := tc_col a b (p40243 a b) (p28955 a b) (p28949 a b)
theorem p40245 : (c5077 a b) = (c5083 a b) := tc_sym (p40244 a b)
theorem p40246 : (c5083 a b) = (c5077 a b) := tc_sym (p40245 a b)
theorem p40247 : (c5941 a b) = (c6015 a b) := tc_sym (p40224 a b)
theorem p40248 : (c6020 a b) = (c6016 a b) := tc_col a b (p40247 a b) (p24119 a b) (p24107 a b)
theorem p40249 : (c6016 a b) = (c6020 a b) := tc_sym (p40248 a b)
theorem p40250 : (c6020 a b) = (c6016 a b) := tc_sym (p40249 a b)
theorem p40251 : (c2819 a b) * TCGen.eval a b TCGen.A = (c5077 a b) := tc_cong a b rfl (p18093 a b) (p40246 a b)
theorem p40252 : (c5077 a b) * TCGen.eval a b TCGen.a = (c2819 a b) := tc_inv a b (p40251 a b)
theorem p40253 : (c6099 a b) = (c6626 a b) := tc_sym (p40239 a b)
theorem p40254 : (c6098 a b) = (c5273 a b) := tc_col a b (p40253 a b) (p24360 a b) (p36720 a b)
theorem p40255 : (c5273 a b) = (c6098 a b) := tc_sym (p40254 a b)
theorem p40256 : (c6098 a b) = (c5273 a b) := tc_sym (p40255 a b)
theorem p40257 : (c2819 a b) * TCGen.eval a b TCGen.A = (c5077 a b) := tc_inv a b (p40252 a b)
theorem p40258 : (c5077 a b) = (c5083 a b) := tc_sym (p40246 a b)
theorem p40259 : (c5077 a b) * TCGen.eval a b TCGen.A = (c5941 a b) := tc_cong a b (p40258 a b) (p28954 a b) rfl
theorem p40260 : (c5941 a b) * TCGen.eval a b TCGen.a = (c5077 a b) := tc_inv a b (p40259 a b)
theorem p40261 : (c5077 a b) = (c5083 a b) := tc_sym (p40246 a b)
theorem p40262 : (c5077 a b) * TCGen.eval a b TCGen.b = (c5082 a b) := tc_cong a b (p40261 a b) (p17337 a b) rfl
theorem p40263 : (c5082 a b) * TCGen.eval a b TCGen.B = (c5077 a b) := tc_inv a b (p40262 a b)
theorem p40264 : (c5077 a b) = (c5083 a b) := tc_sym (p40246 a b)
theorem p40265 : (c5076 a b) = (c7302 a b) := tc_col a b (p40264 a b) (p17323 a b) (p31790 a b)
theorem p40266 : (c7302 a b) = (c5076 a b) := tc_sym (p40265 a b)
theorem p40267 : (c6016 a b) = (c6020 a b) := tc_sym (p40250 a b)
theorem p40268 : (c6029 a b) = (c6027 a b) := tc_col a b (p40267 a b) (p24171 a b) (p24165 a b)
theorem p40269 : (c6027 a b) = (c6029 a b) := tc_sym (p40268 a b)
theorem p40270 : (c6029 a b) = (c6027 a b) := tc_sym (p40269 a b)
theorem p40271 : (c6016 a b) = (c6020 a b) := tc_sym (p40250 a b)
theorem p40272 : (c6016 a b) * TCGen.eval a b TCGen.b = (c5941 a b) := tc_cong a b (p40271 a b) (p24120 a b) rfl
theorem p40273 : (c5941 a b) * TCGen.eval a b TCGen.B = (c6016 a b) := tc_inv a b (p40272 a b)
theorem p40274 : (c6016 a b) = (c6020 a b) := tc_sym (p40250 a b)
theorem p40275 : (c3949 a b) = (c3940 a b) := tc_col a b (p40274 a b) (p32524 a b) (p32569 a b)
theorem p40276 : (c3940 a b) = (c3949 a b) := tc_sym (p40275 a b)
theorem p40277 : (c3949 a b) = (c3940 a b) := tc_sym (p40276 a b)
theorem p40278 : (c5273 a b) = (c6098 a b) := tc_sym (p40256 a b)
theorem p40279 : (c5272 a b) = (c6097 a b) := tc_col a b (p40278 a b) (p19847 a b) (p24358 a b)
theorem p40280 : (c6097 a b) = (c5272 a b) := tc_sym (p40279 a b)
theorem p40281 : (c5273 a b) = (c6098 a b) := tc_sym (p40256 a b)
theorem p40282 : (c5273 a b) * TCGen.eval a b TCGen.B = (c6099 a b) := tc_cong a b (p40281 a b) (p24359 a b) rfl
theorem p40284 : (c5076 a b) = (c7302 a b) := tc_sym (p40266 a b)
theorem p40285 : (c6731 a b) = (c7301 a b) := tc_col a b (p40284 a b) (p28929 a b) (p31788 a b)
theorem p40286 : (c7301 a b) = (c6731 a b) := tc_sym (p40285 a b)
theorem p40287 : (c6027 a b) = (c6029 a b) := tc_sym (p40270 a b)
theorem p40288 : (c6027 a b) * TCGen.eval a b TCGen.a = (c6016 a b) := tc_cong a b (p40287 a b) (p24170 a b) rfl
theorem p40289 : (c6016 a b) * TCGen.eval a b TCGen.A = (c6027 a b) := tc_inv a b (p40288 a b)
theorem p40290 : (c6027 a b) = (c6029 a b) := tc_sym (p40270 a b)
theorem p40291 : (c6027 a b) * TCGen.eval a b TCGen.b = (c6028 a b) := tc_cong a b (p40290 a b) (p24169 a b) rfl
theorem p40292 : (c6028 a b) * TCGen.eval a b TCGen.B = (c6027 a b) := tc_inv a b (p40291 a b)
theorem p40293 : (c3940 a b) = (c3949 a b) := tc_sym (p40277 a b)
theorem p40294 : (c3941 a b) = (c3950 a b) := tc_col a b (p40293 a b) (p13014 a b) (p13044 a b)
theorem p40295 : (c3950 a b) = (c3941 a b) := tc_sym (p40294 a b)
theorem p40296 : (c3940 a b) = (c3949 a b) := tc_sym (p40277 a b)
theorem p40297 : (c3939 a b) = (c3948 a b) := tc_col a b (p40296 a b) (p13013 a b) (p13043 a b)
theorem p40298 : (c3948 a b) = (c3939 a b) := tc_sym (p40297 a b)
theorem p40299 : (c3940 a b) = (c3949 a b) := tc_sym (p40277 a b)
theorem p40300 : (c3940 a b) * TCGen.eval a b TCGen.b = (c6016 a b) := tc_cong a b (p40299 a b) (p32523 a b) rfl
theorem p40301 : (c6016 a b) * TCGen.eval a b TCGen.B = (c3940 a b) := tc_inv a b (p40300 a b)
theorem p40302 : (c3940 a b) = (c3949 a b) := tc_sym (p40277 a b)
theorem p40303 : (c3940 a b) * TCGen.eval a b TCGen.B = (c2605 a b) := tc_cong a b (p40302 a b) (p32526 a b) rfl
theorem p40304 : (c2605 a b) * TCGen.eval a b TCGen.b = (c3940 a b) := tc_inv a b (p40303 a b)
theorem p40305 : (c5272 a b) = (c6097 a b) := tc_sym (p40280 a b)
theorem p40306 : (c3452 a b) = (c6096 a b) := tc_col a b (p40305 a b) (p19845 a b) (p24356 a b)
theorem p40307 : (c6096 a b) = (c3452 a b) := tc_sym (p40306 a b)
theorem p40308 : (c6731 a b) = (c7301 a b) := tc_sym (p40286 a b)
theorem p40309 : (c7244 a b) = (c7300 a b) := tc_col a b (p40308 a b) (p31270 a b) (p31786 a b)
theorem p40310 : (c7300 a b) = (c7244 a b) := tc_sym (p40309 a b)
theorem p40311 : (c3941 a b) = (c3950 a b) := tc_sym (p40295 a b)
theorem p40312 : (c4680 a b) = (c4675 a b) := tc_col a b (p40311 a b) (p30111 a b) (p30108 a b)
theorem p40313 : (c4675 a b) = (c4680 a b) := tc_sym (p40312 a b)
theorem p40314 : (c4680 a b) = (c4675 a b) := tc_sym (p40313 a b)
theorem p40315 : (c3941 a b) = (c3950 a b) := tc_sym (p40295 a b)
theorem p40316 : (c3941 a b) * TCGen.eval a b TCGen.B = (c1640 a b) := tc_cong a b (p40315 a b) (p13046 a b) rfl
theorem p40317 : (c1640 a b) * TCGen.eval a b TCGen.b = (c3941 a b) := tc_inv a b (p40316 a b)
theorem p40318 : (c3939 a b) = (c3948 a b) := tc_sym (p40298 a b)
theorem p40319 : (c3939 a b) * TCGen.eval a b TCGen.A = (c6158 a b) := tc_cong a b (p40318 a b) (p32532 a b) rfl
theorem p40320 : (c6158 a b) * TCGen.eval a b TCGen.a = (c3939 a b) := tc_inv a b (p40319 a b)
theorem p40321 : (c3939 a b) = (c3948 a b) := tc_sym (p40298 a b)
theorem p40322 : (c3939 a b) * TCGen.eval a b TCGen.b = (c3947 a b) := tc_cong a b (p40321 a b) (p13041 a b) rfl
theorem p40323 : (c3947 a b) * TCGen.eval a b TCGen.B = (c3939 a b) := tc_inv a b (p40322 a b)
theorem p40327 : (c3452 a b) = (c6096 a b) := tc_sym (p40307 a b)
theorem p40328 : (c6402 a b) = (c6095 a b) := tc_col a b (p40327 a b) (p25624 a b) (p24354 a b)
theorem p40329 : (c6095 a b) = (c6402 a b) := tc_sym (p40328 a b)
theorem p40330 : (c6402 a b) = (c6095 a b) := tc_sym (p40329 a b)
theorem p40331 : (c7244 a b) = (c7300 a b) := tc_sym (p40310 a b)
theorem p40332 : (c7244 a b) * TCGen.eval a b TCGen.a = (c6877 a b) := tc_cong a b (p40331 a b) (p31784 a b) rfl
theorem p40333 : (c6877 a b) * TCGen.eval a b TCGen.A = (c7244 a b) := tc_inv a b (p40332 a b)
theorem p40334 : (c4675 a b) = (c4680 a b) := tc_sym (p40314 a b)
theorem p40335 : (c4676 a b) = (c4681 a b) := tc_col a b (p40334 a b) (p16131 a b) (p16143 a b)
theorem p40336 : (c4681 a b) = (c4676 a b) := tc_sym (p40335 a b)
theorem p40337 : (c4675 a b) = (c4680 a b) := tc_sym (p40314 a b)
theorem p40338 : (c4675 a b) * TCGen.eval a b TCGen.A = (c3941 a b) := tc_cong a b (p40337 a b) (p30112 a b) rfl
theorem p40339 : (c3941 a b) * TCGen.eval a b TCGen.a = (c4675 a b) := tc_inv a b (p40338 a b)
theorem p40340 : (c6095 a b) = (c6402 a b) := tc_sym (p40330 a b)
theorem p40341 : (c6095 a b) * TCGen.eval a b TCGen.a = (c3452 a b) := tc_cong a b (p40340 a b) (p25623 a b) rfl
theorem p40343 : (c6095 a b) = (c6402 a b) := tc_sym (p40330 a b)
theorem p40344 : (c6032 a b) = (c6408 a b) := tc_col a b (p40343 a b) (p36366 a b) (p25648 a b)
theorem p40345 : (c6408 a b) = (c6032 a b) := tc_sym (p40344 a b)
theorem p40346 : (c6095 a b) = (c6402 a b) := tc_sym (p40330 a b)
theorem p40347 : (c6120 a b) = (c6401 a b) := tc_col a b (p40346 a b) (p24409 a b) (p25622 a b)
theorem p40348 : (c6401 a b) = (c6120 a b) := tc_sym (p40347 a b)
theorem p40349 : (c4676 a b) = (c4681 a b) := tc_sym (p40336 a b)
theorem p40350 : (c4676 a b) * TCGen.eval a b TCGen.B = (c4682 a b) := tc_cong a b (p40349 a b) (p16145 a b) rfl
theorem p40351 : (c4682 a b) * TCGen.eval a b TCGen.b = (c4676 a b) := tc_inv a b (p40350 a b)
theorem p40352 : (c6032 a b) = (c6408 a b) := tc_sym (p40345 a b)
theorem p40353 : (c6001 a b) = (c6400 a b) := tc_col a b (p40352 a b) (p36411 a b) (p25773 a b)
theorem p40354 : (c6400 a b) = (c6001 a b) := tc_sym (p40353 a b)
theorem p40355 : (c6120 a b) = (c6401 a b) := tc_sym (p40348 a b)
theorem p40356 : (c6121 a b) = (c6400 a b) := tc_col a b (p40355 a b) (p24411 a b) (p25620 a b)
theorem p40357 : (c6121 a b) = (c6001 a b) := tc_trans (p40356 a b) (p40354 a b)
theorem p40358 : (c6001 a b) = (c6121 a b) := tc_sym (p40357 a b)
theorem p40359 : (c6121 a b) = (c6001 a b) := tc_sym (p40358 a b)
theorem p40360 : (c6001 a b) = (c6400 a b) := tc_sym (p40354 a b)
theorem p40361 : (c6030 a b) = (c6399 a b) := tc_col a b (p40360 a b) (p36407 a b) (p25618 a b)
theorem p40362 : (c6399 a b) = (c6030 a b) := tc_sym (p40361 a b)
theorem p40363 : (c6001 a b) = (c6121 a b) := tc_sym (p40359 a b)
theorem p40364 : (c5972 a b) = (c6122 a b) := tc_col a b (p40363 a b) (p24071 a b) (p24413 a b)
theorem p40365 : (c6122 a b) = (c5972 a b) := tc_sym (p40364 a b)
theorem p40366 : (c6001 a b) = (c6121 a b) := tc_sym (p40359 a b)
theorem p40367 : (c6000 a b) = (c6120 a b) := tc_col a b (p40366 a b) (p24070 a b) (p24412 a b)
theorem p40368 : (c6120 a b) = (c6000 a b) := tc_sym (p40367 a b)
theorem p40369 : (c6030 a b) = (c6399 a b) := tc_sym (p40362 a b)
theorem p40370 : (c5973 a b) = (c3376 a b) := tc_col a b (p40369 a b) (p24175 a b) (p25766 a b)
theorem p40371 : (c3376 a b) = (c5973 a b) := tc_sym (p40370 a b)
theorem p40372 : (c5973 a b) = (c3376 a b) := tc_sym (p40371 a b)
theorem p40373 : (c6030 a b) = (c6399 a b) := tc_sym (p40362 a b)
theorem p40374 : (c6030 a b) * TCGen.eval a b TCGen.b = (c6426 a b) := tc_cong a b (p40373 a b) (p25777 a b) rfl
theorem p40375 : (c6426 a b) * TCGen.eval a b TCGen.B = (c6030 a b) := tc_inv a b (p40374 a b)
theorem p40376 : (c6030 a b) = (c6399 a b) := tc_sym (p40362 a b)
theorem p40377 : (c6030 a b) * TCGen.eval a b TCGen.B = (c6430 a b) := tc_cong a b (p40376 a b) (p25787 a b) rfl
theorem p40378 : (c6430 a b) * TCGen.eval a b TCGen.b = (c6030 a b) := tc_inv a b (p40377 a b)
theorem p40379 : (c5972 a b) = (c6122 a b) := tc_sym (p40365 a b)
theorem p40380 : (c6014 a b) = (c6022 a b) := tc_col a b (p40379 a b) (p24104 a b) (p24415 a b)
theorem p40381 : (c6022 a b) = (c6014 a b) := tc_sym (p40380 a b)
theorem p40382 : (c6000 a b) = (c6120 a b) := tc_sym (p40368 a b)
theorem p40383 : (c6000 a b) * TCGen.eval a b TCGen.b = (c6095 a b) := tc_cong a b (p40382 a b) (p24410 a b) rfl
theorem p40385 : (c3376 a b) = (c5973 a b) := tc_sym (p40372 a b)
theorem p40386 : (c3376 a b) * TCGen.eval a b TCGen.a = (c6030 a b) := tc_cong a b (p40385 a b) (p24174 a b) rfl
theorem p40387 : (c6030 a b) * TCGen.eval a b TCGen.A = (c3376 a b) := tc_inv a b (p40386 a b)
theorem p40388 : (c3376 a b) = (c5973 a b) := tc_sym (p40372 a b)
theorem p40389 : (c3375 a b) = (c5972 a b) := tc_col a b (p40388 a b) (p10913 a b) (p23943 a b)
theorem p40390 : (c5972 a b) = (c3375 a b) := tc_sym (p40389 a b)
theorem p40391 : (c3376 a b) = (c5973 a b) := tc_sym (p40372 a b)
theorem p40392 : (c1263 a b) = (c5974 a b) := tc_col a b (p40391 a b) (p10914 a b) (p23944 a b)
theorem p40393 : (c5974 a b) = (c1263 a b) := tc_sym (p40392 a b)
theorem p40394 : (c6014 a b) = (c6022 a b) := tc_sym (p40381 a b)
theorem p40395 : (c6014 a b) * TCGen.eval a b TCGen.a = (c8053 a b) := tc_cong a b (p40394 a b) (p40188 a b) rfl
theorem p40396 : (c8053 a b) * TCGen.eval a b TCGen.A = (c6014 a b) := tc_inv a b (p40395 a b)
theorem p40397 : (c6014 a b) = (c6022 a b) := tc_sym (p40381 a b)
theorem p40398 : (c6325 a b) = (c6327 a b) := tc_col a b (p40397 a b) (p25074 a b) (p25080 a b)
theorem p40399 : (c6327 a b) = (c6325 a b) := tc_sym (p40398 a b)
theorem p40400 : (c6014 a b) = (c6022 a b) := tc_sym (p40381 a b)
theorem p40401 : (c6013 a b) = (c5951 a b) := tc_col a b (p40400 a b) (p24102 a b) (p24126 a b)
theorem p40402 : (c5951 a b) = (c6013 a b) := tc_sym (p40401 a b)
theorem p40403 : (c6013 a b) = (c5951 a b) := tc_sym (p40402 a b)
theorem p40404 : (c3375 a b) = (c5972 a b) := tc_sym (p40390 a b)
theorem p40405 : (c3374 a b) = (c6001 a b) := tc_col a b (p40404 a b) (p10911 a b) (p24072 a b)
theorem p40406 : (c6001 a b) = (c3374 a b) := tc_sym (p40405 a b)
theorem p40407 : (c3375 a b) = (c5972 a b) := tc_sym (p40390 a b)
theorem p40408 : (c3375 a b) * TCGen.eval a b TCGen.b = (c2653 a b) := tc_cong a b (p40407 a b) (p23941 a b) rfl
theorem p40409 : (c2653 a b) * TCGen.eval a b TCGen.B = (c3375 a b) := tc_inv a b (p40408 a b)
theorem p40410 : (c3375 a b) = (c5972 a b) := tc_sym (p40390 a b)
theorem p40411 : (c3375 a b) * TCGen.eval a b TCGen.B = (c6014 a b) := tc_cong a b (p40410 a b) (p24104 a b) rfl
theorem p40412 : (c6014 a b) * TCGen.eval a b TCGen.b = (c3375 a b) := tc_inv a b (p40411 a b)
theorem p40413 : (c1263 a b) = (c5974 a b) := tc_sym (p40393 a b)
theorem p40414 : (c1262 a b) = (c5975 a b) := tc_col a b (p40413 a b) (p3769 a b) (p23946 a b)
theorem p40415 : (c5975 a b) = (c1262 a b) := tc_sym (p40414 a b)
theorem p40416 : (c6325 a b) = (c6327 a b) := tc_sym (p40399 a b)
theorem p40417 : (c6325 a b) * TCGen.eval a b TCGen.b = (c6326 a b) := tc_cong a b (p40416 a b) (p25078 a b) rfl
theorem p40418 : (c6326 a b) * TCGen.eval a b TCGen.B = (c6325 a b) := tc_inv a b (p40417 a b)
theorem p40419 : (c5951 a b) = (c6013 a b) := tc_sym (p40403 a b)
theorem p40420 : (c5949 a b) = (c6012 a b) := tc_col a b (p40419 a b) (p23891 a b) (p24100 a b)
theorem p40421 : (c6012 a b) = (c5949 a b) := tc_sym (p40420 a b)
theorem p40422 : (c5951 a b) = (c6013 a b) := tc_sym (p40403 a b)
theorem p40423 : (c5951 a b) * TCGen.eval a b TCGen.b = (c6014 a b) := tc_cong a b (p40422 a b) (p24101 a b) rfl
theorem p40424 : (c6014 a b) * TCGen.eval a b TCGen.B = (c5951 a b) := tc_inv a b (p40423 a b)
theorem p40425 : (c3374 a b) = (c6001 a b) := tc_sym (p40406 a b)
theorem p40426 : (c3374 a b) * TCGen.eval a b TCGen.A = (c6030 a b) := tc_cong a b (p40425 a b) (p36407 a b) rfl
theorem p40427 : (c6030 a b) * TCGen.eval a b TCGen.a = (c3374 a b) := tc_inv a b (p40426 a b)
theorem p40428 : (c3374 a b) = (c6001 a b) := tc_sym (p40406 a b)
theorem p40429 : (c3380 a b) = (c6000 a b) := tc_col a b (p40428 a b) (p25775 a b) (p24070 a b)
theorem p40430 : (c6000 a b) = (c3380 a b) := tc_sym (p40429 a b)
theorem p40431 : (c3374 a b) = (c6001 a b) := tc_sym (p40406 a b)
theorem p40432 : (c3373 a b) = (c6032 a b) := tc_col a b (p40431 a b) (p10909 a b) (p36410 a b)
theorem p40433 : (c6032 a b) = (c3373 a b) := tc_sym (p40432 a b)
theorem p40434 : (c1262 a b) = (c5975 a b) := tc_sym (p40415 a b)
theorem p40435 : (c2680 a b) = (c5976 a b) := tc_col a b (p40434 a b) (p28576 a b) (p23948 a b)
theorem p40436 : (c5976 a b) = (c2680 a b) := tc_sym (p40435 a b)
theorem p40437 : (c5949 a b) = (c6012 a b) := tc_sym (p40421 a b)
theorem p40438 : (c6019 a b) = (c1434 a b) := tc_col a b (p40437 a b) (p24116 a b) (p24098 a b)
theorem p40439 : (c1434 a b) = (c6019 a b) := tc_sym (p40438 a b)
theorem p40440 : (c6019 a b) = (c1434 a b) := tc_sym (p40439 a b)
theorem p40441 : (c3380 a b) = (c6000 a b) := tc_sym (p40430 a b)
theorem p40442 : (c3380 a b) * TCGen.eval a b TCGen.A = (c5999 a b) := tc_cong a b (p40441 a b) (p24068 a b) rfl
theorem p40443 : (c5999 a b) * TCGen.eval a b TCGen.a = (c3380 a b) := tc_inv a b (p40442 a b)
theorem p40444 : (c3380 a b) = (c6000 a b) := tc_sym (p40430 a b)
theorem p40445 : (c3372 a b) = (c6095 a b) := tc_col a b (p40444 a b) (p11142 a b) (p40383 a b)
theorem p40446 : (c6095 a b) = (c3372 a b) := tc_sym (p40445 a b)
theorem p40447 : (c3373 a b) = (c6032 a b) := tc_sym (p40433 a b)
theorem p40448 : (c3373 a b) * TCGen.eval a b TCGen.a = (c6033 a b) := tc_cong a b (p40447 a b) (p24180 a b) rfl
theorem p40449 : (c6033 a b) * TCGen.eval a b TCGen.A = (c3373 a b) := tc_inv a b (p40448 a b)
theorem p40450 : (c3373 a b) = (c6032 a b) := tc_sym (p40433 a b)
theorem p40451 : (c3373 a b) * TCGen.eval a b TCGen.A = (c5735 a b) := tc_cong a b (p40450 a b) (p36358 a b) rfl
theorem p40452 : (c5735 a b) * TCGen.eval a b TCGen.a = (c3373 a b) := tc_inv a b (p40451 a b)
theorem p40453 : (c2680 a b) = (c5976 a b) := tc_sym (p40436 a b)
theorem p40454 : (c3219 a b) = (c5977 a b) := tc_col a b (p40453 a b) (p38327 a b) (p23950 a b)
theorem p40455 : (c5977 a b) = (c3219 a b) := tc_sym (p40454 a b)
theorem p40456 : (c1434 a b) = (c6019 a b) := tc_sym (p40440 a b)
theorem p40457 : (c1435 a b) = (c7780 a b) := tc_col a b (p40456 a b) (p4308 a b) (p37266 a b)
theorem p40458 : (c7780 a b) = (c1435 a b) := tc_sym (p40457 a b)
theorem p40459 : (c1434 a b) = (c6019 a b) := tc_sym (p40440 a b)
theorem p40460 : (c2532 a b) = (c7813 a b) := tc_col a b (p40459 a b) (p15975 a b) (p37545 a b)
theorem p40461 : (c7813 a b) = (c2532 a b) := tc_sym (p40460 a b)
theorem p40462 : (c1434 a b) = (c6019 a b) := tc_sym (p40440 a b)
theorem p40463 : (c1434 a b) * TCGen.eval a b TCGen.b = (c5949 a b) := tc_cong a b (p40462 a b) (p24117 a b) rfl
theorem p40464 : (c5949 a b) * TCGen.eval a b TCGen.B = (c1434 a b) := tc_inv a b (p40463 a b)
theorem p40465 : (c3372 a b) = (c6095 a b) := tc_sym (p40446 a b)
theorem p40466 : (c3372 a b) * TCGen.eval a b TCGen.a = (c3452 a b) := tc_cong a b (p40465 a b) (p40341 a b) rfl
theorem p40467 : (c3452 a b) * TCGen.eval a b TCGen.A = (c3372 a b) := tc_inv a b (p40466 a b)
theorem p40468 : (c3372 a b) = (c6095 a b) := tc_sym (p40446 a b)
theorem p40469 : (c3371 a b) = (c6165 a b) := tc_col a b (p40468 a b) (p10905 a b) (p24533 a b)
theorem p40470 : (c6165 a b) = (c3371 a b) := tc_sym (p40469 a b)
theorem p40471 : (c3219 a b) = (c5977 a b) := tc_sym (p40455 a b)
theorem p40472 : (c3218 a b) = (c5978 a b) := tc_col a b (p40471 a b) (p10490 a b) (p23952 a b)
theorem p40473 : (c5978 a b) = (c3218 a b) := tc_sym (p40472 a b)
theorem p40474 : (c1435 a b) = (c7780 a b) := tc_sym (p40458 a b)
theorem p40475 : (c7427 a b) = (c7781 a b) := tc_col a b (p40474 a b) (p32998 a b) (p37268 a b)
theorem p40476 : (c7781 a b) = (c7427 a b) := tc_sym (p40475 a b)
theorem p40477 : (c2532 a b) = (c7813 a b) := tc_sym (p40461 a b)
theorem p40478 : (c3785 a b) = (c7812 a b) := tc_col a b (p40477 a b) (p37872 a b) (p37386 a b)
theorem p40479 : (c7812 a b) = (c3785 a b) := tc_sym (p40478 a b)
theorem p40480 : (c3371 a b) = (c6165 a b) := tc_sym (p40470 a b)
theorem p40481 : (c2426 a b) = (c6164 a b) := tc_col a b (p40480 a b) (p11143 a b) (p24531 a b)
theorem p40482 : (c6164 a b) = (c2426 a b) := tc_sym (p40481 a b)
theorem p40483 : (c3218 a b) = (c5978 a b) := tc_sym (p40473 a b)
theorem p40484 : (c3217 a b) = (c2842 a b) := tc_col a b (p40483 a b) (p10488 a b) (p23954 a b)
theorem p40485 : (c2842 a b) = (c3217 a b) := tc_sym (p40484 a b)
theorem p40486 : (c3217 a b) = (c2842 a b) := tc_sym (p40485 a b)
theorem p40487 : (c3218 a b) = (c5978 a b) := tc_sym (p40473 a b)
theorem p40488 : (c4491 a b) = (c7800 a b) := tc_col a b (p40487 a b) (p35728 a b) (p37355 a b)
theorem p40489 : (c7800 a b) = (c4491 a b) := tc_sym (p40488 a b)
theorem p40490 : (c7427 a b) = (c7781 a b) := tc_sym (p40476 a b)
theorem p40491 : (c7452 a b) = (c7782 a b) := tc_col a b (p40490 a b) (p32979 a b) (p37270 a b)
theorem p40492 : (c7782 a b) = (c7452 a b) := tc_sym (p40491 a b)
theorem p40493 : (c3785 a b) = (c7812 a b) := tc_sym (p40479 a b)
theorem p40494 : (c6669 a b) = (c7811 a b) := tc_col a b (p40493 a b) (p39206 a b) (p37384 a b)
theorem p40495 : (c7811 a b) = (c6669 a b) := tc_sym (p40494 a b)
theorem p40496 : (c2426 a b) = (c6164 a b) := tc_sym (p40482 a b)
theorem p40497 : (c2427 a b) = (c5223 a b) := tc_col a b (p40496 a b) (p7949 a b) (p38062 a b)
theorem p40498 : (c5223 a b) = (c2427 a b) := tc_sym (p40497 a b)
theorem p40499 : (c2426 a b) = (c6164 a b) := tc_sym (p40482 a b)
theorem p40500 : (c2239 a b) = (c7915 a b) := tc_col a b (p40499 a b) (p7948 a b) (p38065 a b)
theorem p40501 : (c7915 a b) = (c2239 a b) := tc_sym (p40500 a b)
theorem p40502 : (c2842 a b) = (c3217 a b) := tc_sym (p40486 a b)
theorem p40503 : (c2842 a b) * TCGen.eval a b TCGen.a = (c3218 a b) := tc_cong a b (p40502 a b) (p10487 a b) rfl
theorem p40504 : (c3218 a b) * TCGen.eval a b TCGen.A = (c2842 a b) := tc_inv a b (p40503 a b)
theorem p40505 : (c2842 a b) = (c3217 a b) := tc_sym (p40486 a b)
theorem p40506 : (c7783 a b) = (c7470 a b) := tc_col a b (p40505 a b) (p37275 a b) (p36185 a b)
theorem p40507 : (c7470 a b) = (c7783 a b) := tc_sym (p40506 a b)
theorem p40508 : (c7783 a b) = (c7470 a b) := tc_sym (p40507 a b)
theorem p40509 : (c2842 a b) = (c3217 a b) := tc_sym (p40486 a b)
theorem p40510 : (c2841 a b) = (c3216 a b) := tc_col a b (p40509 a b) (p11685 a b) (p10486 a b)
theorem p40511 : (c3216 a b) = (c2841 a b) := tc_sym (p40510 a b)
theorem p40512 : (c4491 a b) = (c7800 a b) := tc_sym (p40489 a b)
theorem p40513 : (c4492 a b) = (c7801 a b) := tc_col a b (p40512 a b) (p15306 a b) (p37357 a b)
theorem p40514 : (c7801 a b) = (c4492 a b) := tc_sym (p40513 a b)
theorem p40515 : (c7452 a b) = (c7782 a b) := tc_sym (p40492 a b)
theorem p40516 : (c7452 a b) * TCGen.eval a b TCGen.B = (c7470 a b) := tc_cong a b (p40515 a b) (p37272 a b) (p40508 a b)
theorem p40517 : (c7452 a b) = (c7469 a b) := tc_col_i a b (p40516 a b) (p33105 a b) rfl
theorem p40518 : (c7469 a b) = (c7452 a b) := tc_sym (p40517 a b)
theorem p40519 : (c6669 a b) = (c7811 a b) := tc_sym (p40495 a b)
theorem p40520 : (c6669 a b) * TCGen.eval a b TCGen.B = (c7810 a b) := tc_cong a b (p40519 a b) (p37382 a b) rfl
theorem p40521 : (c7810 a b) * TCGen.eval a b TCGen.b = (c6669 a b) := tc_inv a b (p40520 a b)
theorem p40522 : (c2427 a b) = (c5223 a b) := tc_sym (p40498 a b)
theorem p40523 : (c2427 a b) * TCGen.eval a b TCGen.a = (c5307 a b) := tc_cong a b (p40522 a b) (p30888 a b) rfl
theorem p40524 : (c5307 a b) * TCGen.eval a b TCGen.A = (c2427 a b) := tc_inv a b (p40523 a b)
theorem p40525 : (c2427 a b) = (c5223 a b) := tc_sym (p40498 a b)
theorem p40526 : (c2428 a b) = (c2142 a b) := tc_col a b (p40525 a b) (p7951 a b) (p26913 a b)
theorem p40527 : (c2142 a b) = (c2428 a b) := tc_sym (p40526 a b)
theorem p40528 : (c2428 a b) = (c2142 a b) := tc_sym (p40527 a b)
theorem p40529 : (c2427 a b) = (c5223 a b) := tc_sym (p40498 a b)
theorem p40530 : (c2427 a b) * TCGen.eval a b TCGen.B = (c4802 a b) := tc_cong a b (p40529 a b) (p36027 a b) rfl
theorem p40531 : (c4802 a b) * TCGen.eval a b TCGen.b = (c2427 a b) := tc_inv a b (p40530 a b)
theorem p40532 : (c2239 a b) = (c7915 a b) := tc_sym (p40501 a b)
theorem p40533 : (c2238 a b) = (c7914 a b) := tc_col a b (p40532 a b) (p7092 a b) (p37916 a b)
theorem p40534 : (c7914 a b) = (c2238 a b) := tc_sym (p40533 a b)
theorem p40535 : (c7470 a b) = (c7783 a b) := tc_sym (p40508 a b)
theorem p40536 : (c7470 a b) * TCGen.eval a b TCGen.a = (c2842 a b) := tc_cong a b (p40535 a b) (p37274 a b) rfl
theorem p40537 : (c2842 a b) * TCGen.eval a b TCGen.A = (c7470 a b) := tc_inv a b (p40536 a b)
theorem p40538 : (c2841 a b) = (c3216 a b) := tc_sym (p40511 a b)
theorem p40539 : (c7290 a b) = (c3215 a b) := tc_col a b (p40538 a b) (p31751 a b) (p10484 a b)
theorem p40540 : (c3215 a b) = (c7290 a b) := tc_sym (p40539 a b)
theorem p40541 : (c7290 a b) = (c3215 a b) := tc_sym (p40540 a b)
theorem p40542 : (c4492 a b) = (c7801 a b) := tc_sym (p40514 a b)
theorem p40543 : (c6067 a b) = (c7802 a b) := tc_col a b (p40542 a b) (p35857 a b) (p37359 a b)
theorem p40544 : (c7802 a b) = (c6067 a b) := tc_sym (p40543 a b)
theorem p40545 : (c7452 a b) = (c7469 a b) := tc_sym (p40518 a b)
theorem p40546 : (c7427 a b) = (c7943 a b) := tc_col a b (p40545 a b) (p32978 a b) (p39274 a b)
theorem p40547 : (c7943 a b) = (c7427 a b) := tc_sym (p40546 a b)
theorem p40548 : (c7452 a b) = (c7469 a b) := tc_sym (p40518 a b)
theorem p40549 : (c7452 a b) * TCGen.eval a b TCGen.A = (c4648 a b) := tc_cong a b (p40548 a b) (p34586 a b) rfl
theorem p40550 : (c4648 a b) * TCGen.eval a b TCGen.a = (c7452 a b) := tc_inv a b (p40549 a b)
theorem p40551 : (c7470 a b) * TCGen.eval a b TCGen.b = (c7452 a b) := tc_inv a b (p40516 a b)
theorem p40552 : (c2142 a b) = (c2428 a b) := tc_sym (p40528 a b)
theorem p40553 : (c647 a b) = (c2429 a b) := tc_col a b (p40552 a b) (p26919 a b) (p7953 a b)
theorem p40554 : (c2429 a b) = (c647 a b) := tc_sym (p40553 a b)
theorem p40555 : (c2142 a b) = (c2428 a b) := tc_sym (p40528 a b)
theorem p40556 : (c2142 a b) * TCGen.eval a b TCGen.B = (c2427 a b) := tc_cong a b (p40555 a b) (p7952 a b) rfl
theorem p40557 : (c2427 a b) * TCGen.eval a b TCGen.b = (c2142 a b) := tc_inv a b (p40556 a b)
theorem p40558 : (c2238 a b) = (c7914 a b) := tc_sym (p40534 a b)
theorem p40559 : (c2238 a b) * TCGen.eval a b TCGen.B = (c7913 a b) := tc_cong a b (p40558 a b) (p37914 a b) rfl
theorem p40560 : (c7913 a b) * TCGen.eval a b TCGen.b = (c2238 a b) := tc_inv a b (p40559 a b)
theorem p40561 : (c3215 a b) = (c7290 a b) := tc_sym (p40541 a b)
theorem p40562 : (c3215 a b) * TCGen.eval a b TCGen.a = (c2841 a b) := tc_cong a b (p40561 a b) (p31752 a b) rfl
theorem p40563 : (c2841 a b) * TCGen.eval a b TCGen.A = (c3215 a b) := tc_inv a b (p40562 a b)
theorem p40564 : (c3215 a b) = (c7290 a b) := tc_sym (p40541 a b)
theorem p40565 : (c3215 a b) * TCGen.eval a b TCGen.A = (c7313 a b) := tc_cong a b (p40564 a b) (p31854 a b) rfl
theorem p40566 : (c7313 a b) * TCGen.eval a b TCGen.a = (c3215 a b) := tc_inv a b (p40565 a b)
theorem p40567 : (c6067 a b) = (c7802 a b) := tc_sym (p40544 a b)
theorem p40568 : (c6067 a b) * TCGen.eval a b TCGen.a = (c7803 a b) := tc_cong a b (p40567 a b) (p37361 a b) rfl
theorem p40569 : (c7803 a b) * TCGen.eval a b TCGen.A = (c6067 a b) := tc_inv a b (p40568 a b)
theorem p40570 : (c7427 a b) = (c7943 a b) := tc_sym (p40547 a b)
theorem p40571 : (c1435 a b) = (c7944 a b) := tc_col a b (p40570 a b) (p32999 a b) (p39276 a b)
theorem p40572 : (c7944 a b) = (c1435 a b) := tc_sym (p40571 a b)
theorem p40573 : (c647 a b) = (c2429 a b) := tc_sym (p40554 a b)
theorem p40574 : (c646 a b) = (c2430 a b) := tc_col a b (p40573 a b) (p1939 a b) (p7955 a b)
theorem p40575 : (c2430 a b) = (c646 a b) := tc_sym (p40574 a b)
theorem p40576 : (c1435 a b) = (c7944 a b) := tc_sym (p40572 a b)
theorem p40577 : (c7531 a b) = (c7945 a b) := tc_col a b (p40576 a b) (p33288 a b) (p39278 a b)
theorem p40578 : (c7945 a b) = (c7531 a b) := tc_sym (p40577 a b)
theorem p40579 : (c646 a b) = (c2430 a b) := tc_sym (p40575 a b)
theorem p40580 : (c755 a b) = (c2431 a b) := tc_col a b (p40579 a b) (p2228 a b) (p7957 a b)
theorem p40581 : (c2431 a b) = (c755 a b) := tc_sym (p40580 a b)
theorem p40582 : (c7531 a b) = (c7945 a b) := tc_sym (p40578 a b)
theorem p40583 : (c7532 a b) = (c2532 a b) := tc_col a b (p40582 a b) (p33290 a b) (p39280 a b)
theorem p40584 : (c2532 a b) = (c7532 a b) := tc_sym (p40583 a b)
theorem p40585 : (c7532 a b) = (c2532 a b) := tc_sym (p40584 a b)
theorem p40586 : (c755 a b) = (c2431 a b) := tc_sym (p40581 a b)
theorem p40587 : (c2901 a b) = (c2432 a b) := tc_col a b (p40586 a b) (p9551 a b) (p7959 a b)
theorem p40588 : (c2432 a b) = (c2901 a b) := tc_sym (p40587 a b)
theorem p40589 : (c2901 a b) = (c2432 a b) := tc_sym (p40588 a b)
theorem p40590 : (c2532 a b) = (c7532 a b) := tc_sym (p40585 a b)
theorem p40591 : (c2532 a b) * TCGen.eval a b TCGen.A = (c7531 a b) := tc_cong a b (p40590 a b) (p33291 a b) rfl
theorem p40592 : (c7531 a b) * TCGen.eval a b TCGen.a = (c2532 a b) := tc_inv a b (p40591 a b)
theorem p40593 : (c2532 a b) = (c7532 a b) := tc_sym (p40585 a b)
theorem p40594 : (c3785 a b) = (c7533 a b) := tc_col a b (p40593 a b) (p37872 a b) (p33292 a b)
theorem p40595 : (c7533 a b) = (c3785 a b) := tc_sym (p40594 a b)
theorem p40596 : (c2532 a b) = (c7532 a b) := tc_sym (p40585 a b)
theorem p40597 : (c2531 a b) = (c7541 a b) := tc_col a b (p40596 a b) (p8319 a b) (p33320 a b)
theorem p40598 : (c7541 a b) = (c2531 a b) := tc_sym (p40597 a b)
theorem p40599 : (c2432 a b) = (c2901 a b) := tc_sym (p40589 a b)
theorem p40600 : (c6202 a b) = (c2902 a b) := tc_col a b (p40599 a b) (p24640 a b) (p9553 a b)
theorem p40601 : (c2902 a b) = (c6202 a b) := tc_sym (p40600 a b)
theorem p40602 : (c6202 a b) = (c2902 a b) := tc_sym (p40601 a b)
theorem p40603 : (c2432 a b) = (c2901 a b) := tc_sym (p40589 a b)
theorem p40604 : (c2433 a b) = (c2989 a b) := tc_col a b (p40603 a b) (p7961 a b) (p9806 a b)
theorem p40605 : (c2989 a b) = (c2433 a b) := tc_sym (p40604 a b)
theorem p40606 : (c2432 a b) = (c2901 a b) := tc_sym (p40589 a b)
theorem p40607 : (c2432 a b) * TCGen.eval a b TCGen.B = (c755 a b) := tc_cong a b (p40606 a b) (p9552 a b) rfl
theorem p40608 : (c755 a b) * TCGen.eval a b TCGen.b = (c2432 a b) := tc_inv a b (p40607 a b)
theorem p40609 : (c3785 a b) = (c7533 a b) := tc_sym (p40595 a b)
theorem p40610 : (c3786 a b) = (c7534 a b) := tc_col a b (p40609 a b) (p12495 a b) (p33294 a b)
theorem p40611 : (c7534 a b) = (c3786 a b) := tc_sym (p40610 a b)
theorem p40612 : (c2531 a b) = (c7541 a b) := tc_sym (p40598 a b)
theorem p40613 : (c3786 a b) = (c7542 a b) := tc_col a b (p40612 a b) (p37969 a b) (p33322 a b)
theorem p40614 : (c7542 a b) = (c3786 a b) := tc_sym (p40613 a b)
theorem p40615 : (c2902 a b) = (c6202 a b) := tc_sym (p40602 a b)
theorem p40616 : (c2903 a b) = (c6203 a b) := tc_col a b (p40615 a b) (p9555 a b) (p24642 a b)
theorem p40617 : (c6203 a b) = (c2903 a b) := tc_sym (p40616 a b)
theorem p40618 : (c2902 a b) = (c6202 a b) := tc_sym (p40602 a b)
theorem p40619 : (c2902 a b) * TCGen.eval a b TCGen.A = (c2432 a b) := tc_cong a b (p40618 a b) (p24641 a b) rfl
theorem p40620 : (c2432 a b) * TCGen.eval a b TCGen.a = (c2902 a b) := tc_inv a b (p40619 a b)
theorem p40621 : (c2433 a b) = (c2989 a b) := tc_sym (p40605 a b)
theorem p40622 : (c5768 a b) = (c2988 a b) := tc_col a b (p40621 a b) (p23137 a b) (p9804 a b)
theorem p40623 : (c2988 a b) = (c5768 a b) := tc_sym (p40622 a b)
theorem p40624 : (c5768 a b) = (c2988 a b) := tc_sym (p40623 a b)
theorem p40625 : (c3786 a b) = (c7534 a b) := tc_sym (p40611 a b)
theorem p40626 : (c3787 a b) = (c7535 a b) := tc_col a b (p40625 a b) (p12497 a b) (p33296 a b)
theorem p40627 : (c7535 a b) = (c3787 a b) := tc_sym (p40626 a b)
theorem p40628 : (c3786 a b) = (c7542 a b) := tc_sym (p40614 a b)
theorem p40629 : (c3787 a b) = (c7543 a b) := tc_col a b (p40628 a b) (p12497 a b) (p33324 a b)
theorem p40630 : (c7543 a b) = (c3787 a b) := tc_sym (p40629 a b)
theorem p40631 : (c2903 a b) = (c6203 a b) := tc_sym (p40617 a b)
theorem p40632 : (c2904 a b) = (c6204 a b) := tc_col a b (p40631 a b) (p9557 a b) (p24644 a b)
theorem p40633 : (c6204 a b) = (c2904 a b) := tc_sym (p40632 a b)
theorem p40634 : (c2988 a b) = (c5768 a b) := tc_sym (p40624 a b)
theorem p40635 : (c2988 a b) * TCGen.eval a b TCGen.a = (c2433 a b) := tc_cong a b (p40634 a b) (p23136 a b) rfl
theorem p40637 : (c2988 a b) = (c5768 a b) := tc_sym (p40624 a b)
theorem p40638 : (c2988 a b) * TCGen.eval a b TCGen.A = (c6143 a b) := tc_cong a b (p40637 a b) (p24477 a b) rfl
theorem p40640 : (c2988 a b) = (c5768 a b) := tc_sym (p40624 a b)
theorem p40641 : (c2987 a b) = (c6084 a b) := tc_col a b (p40640 a b) (p9802 a b) (p24480 a b)
theorem p40642 : (c6084 a b) = (c2987 a b) := tc_sym (p40641 a b)
theorem p40643 : (c2988 a b) = (c5768 a b) := tc_sym (p40624 a b)
theorem p40644 : (c2988 a b) * TCGen.eval a b TCGen.B = (c5767 a b) := tc_cong a b (p40643 a b) (p23135 a b) rfl
theorem p40645 : (c5767 a b) * TCGen.eval a b TCGen.b = (c2988 a b) := tc_inv a b (p40644 a b)
theorem p40646 : (c3787 a b) = (c7535 a b) := tc_sym (p40627 a b)
theorem p40647 : (c3787 a b) * TCGen.eval a b TCGen.a = (c7536 a b) := tc_cong a b (p40646 a b) (p33298 a b) rfl
theorem p40648 : (c7536 a b) * TCGen.eval a b TCGen.A = (c3787 a b) := tc_inv a b (p40647 a b)
theorem p40649 : (c3787 a b) = (c7543 a b) := tc_sym (p40630 a b)
theorem p40650 : (c7536 a b) = (c7544 a b) := tc_col a b (p40649 a b) (p40647 a b) (p33326 a b)
theorem p40651 : (c7544 a b) = (c7536 a b) := tc_sym (p40650 a b)
theorem p40652 : (c2904 a b) = (c6204 a b) := tc_sym (p40633 a b)
theorem p40653 : (c2904 a b) * TCGen.eval a b TCGen.a = (c6176 a b) := tc_cong a b (p40652 a b) (p24646 a b) rfl
theorem p40654 : (c6176 a b) * TCGen.eval a b TCGen.A = (c2904 a b) := tc_inv a b (p40653 a b)
theorem p40655 : (c2987 a b) = (c6084 a b) := tc_sym (p40642 a b)
theorem p40656 : (c2987 a b) * TCGen.eval a b TCGen.a = (c6085 a b) := tc_cong a b (p40655 a b) (p24317 a b) rfl
theorem p40658 : (c2987 a b) = (c6084 a b) := tc_sym (p40642 a b)
theorem p40659 : (c2987 a b) * TCGen.eval a b TCGen.A = (c2103 a b) := tc_cong a b (p40658 a b) (p24316 a b) rfl
theorem p40660 : (c2103 a b) * TCGen.eval a b TCGen.a = (c2987 a b) := tc_inv a b (p40659 a b)
theorem p40661 : (c2987 a b) = (c6084 a b) := tc_sym (p40642 a b)
theorem p40662 : (c2983 a b) = (c6196 a b) := tc_col a b (p40661 a b) (p9800 a b) (p24620 a b)
theorem p40663 : (c6196 a b) = (c2983 a b) := tc_sym (p40662 a b)
theorem p40664 : (c7536 a b) = (c7544 a b) := tc_sym (p40651 a b)
theorem p40665 : (c7536 a b) * TCGen.eval a b TCGen.B = (c7545 a b) := tc_cong a b (p40664 a b) (p33328 a b) rfl
theorem p40666 : (c7545 a b) * TCGen.eval a b TCGen.b = (c7536 a b) := tc_inv a b (p40665 a b)
theorem p40667 : (c2983 a b) = (c6196 a b) := tc_sym (p40663 a b)
theorem p40668 : (c2984 a b) = (c5767 a b) := tc_col a b (p40667 a b) (p9791 a b) (p24622 a b)
theorem p40669 : (c5767 a b) = (c2984 a b) := tc_sym (p40668 a b)
theorem p40670 : (c2984 a b) = (c5767 a b) := tc_sym (p40669 a b)
theorem p40671 : (c2984 a b) * TCGen.eval a b TCGen.A = (c5766 a b) := tc_cong a b (p40670 a b) (p23133 a b) rfl
theorem p40673 : (c2984 a b) = (c5767 a b) := tc_sym (p40669 a b)
theorem p40674 : (c2985 a b) = (c2988 a b) := tc_col a b (p40673 a b) (p9793 a b) (p40645 a b)
theorem p40675 : (c2988 a b) = (c2985 a b) := tc_sym (p40674 a b)
theorem p40676 : (c2985 a b) = (c2988 a b) := tc_sym (p40675 a b)
theorem p40677 : (c2986 a b) = (c2433 a b) := tc_col a b (p40676 a b) (p9795 a b) (p40635 a b)
theorem p40678 : (c2433 a b) = (c2986 a b) := tc_sym (p40677 a b)
theorem p40679 : (c2986 a b) = (c2433 a b) := tc_sym (p40678 a b)
theorem p40680 : (c2985 a b) = (c2988 a b) := tc_sym (p40675 a b)
theorem p40681 : (c2985 a b) * TCGen.eval a b TCGen.A = (c6143 a b) := tc_cong a b (p40680 a b) (p40638 a b) rfl
theorem p40682 : (c6143 a b) * TCGen.eval a b TCGen.a = (c2985 a b) := tc_inv a b (p40681 a b)
theorem p40683 : (c2985 a b) = (c2988 a b) := tc_sym (p40675 a b)
theorem p40684 : (c2985 a b) * TCGen.eval a b TCGen.b = (c2987 a b) := tc_cong a b (p40683 a b) (p9802 a b) rfl
theorem p40685 : (c2987 a b) * TCGen.eval a b TCGen.B = (c2985 a b) := tc_inv a b (p40684 a b)
theorem p40686 : (c2433 a b) = (c2986 a b) := tc_sym (p40679 a b)
theorem p40687 : (c2432 a b) = (c2907 a b) := tc_col a b (p40686 a b) (p7962 a b) (p9797 a b)
theorem p40688 : (c2907 a b) = (c2432 a b) := tc_sym (p40687 a b)
theorem p40689 : (c2433 a b) = (c2986 a b) := tc_sym (p40679 a b)
theorem p40690 : (c2433 a b) * TCGen.eval a b TCGen.A = (c2985 a b) := tc_cong a b (p40689 a b) (p9796 a b) rfl
theorem p40691 : (c2985 a b) * TCGen.eval a b TCGen.a = (c2433 a b) := tc_inv a b (p40690 a b)
theorem p40692 : (c2432 a b) = (c2907 a b) := tc_sym (p40688 a b)
theorem p40693 : (c2902 a b) = (c2908 a b) := tc_col a b (p40692 a b) (p40620 a b) (p9569 a b)
theorem p40694 : (c2908 a b) = (c2902 a b) := tc_sym (p40693 a b)
theorem p40695 : (c2432 a b) = (c2907 a b) := tc_sym (p40688 a b)
theorem p40696 : (c6152 a b) = (c2906 a b) := tc_col a b (p40695 a b) (p24502 a b) (p9568 a b)
theorem p40697 : (c2906 a b) = (c6152 a b) := tc_sym (p40696 a b)
theorem p40698 : (c6152 a b) = (c2906 a b) := tc_sym (p40697 a b)
theorem p40699 : (c2902 a b) = (c2908 a b) := tc_sym (p40694 a b)
theorem p40700 : (c2903 a b) = (c2909 a b) := tc_col a b (p40699 a b) (p9555 a b) (p9571 a b)
theorem p40701 : (c2909 a b) = (c2903 a b) := tc_sym (p40700 a b)
theorem p40702 : (c2906 a b) = (c6152 a b) := tc_sym (p40698 a b)
theorem p40703 : (c4123 a b) = (c6153 a b) := tc_col a b (p40702 a b) (p14046 a b) (p24504 a b)
theorem p40704 : (c6153 a b) = (c4123 a b) := tc_sym (p40703 a b)
theorem p40705 : (c2906 a b) = (c6152 a b) := tc_sym (p40698 a b)
theorem p40706 : (c2906 a b) * TCGen.eval a b TCGen.B = (c2432 a b) := tc_cong a b (p40705 a b) (p24503 a b) rfl
theorem p40707 : (c2432 a b) * TCGen.eval a b TCGen.b = (c2906 a b) := tc_inv a b (p40706 a b)
theorem p40708 : (c2903 a b) = (c2909 a b) := tc_sym (p40701 a b)
theorem p40709 : (c2903 a b) * TCGen.eval a b TCGen.B = (c2910 a b) := tc_cong a b (p40708 a b) (p9573 a b) rfl
theorem p40710 : (c2910 a b) * TCGen.eval a b TCGen.b = (c2903 a b) := tc_inv a b (p40709 a b)
theorem p40711 : (c4123 a b) = (c6153 a b) := tc_sym (p40704 a b)
theorem p40712 : (c4123 a b) * TCGen.eval a b TCGen.b = (c6154 a b) := tc_cong a b (p40711 a b) (p24506 a b) rfl
theorem p40713 : (c6154 a b) * TCGen.eval a b TCGen.B = (c4123 a b) := tc_inv a b (p40712 a b)
theorem p40714 : (c8047 a b) * TCGen.eval a b TCGen.B = (c4879 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c337 a b)) (p40015 a b)) (p7270 a b)) (p8295 a b)) (p40130 a b)) (p40132 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c337 a b)) (p883 a b)) (p8574 a b)) (p30037 a b)) (p9516 a b)) (p4442 a b)) (p16716 a b)) rfl
theorem p40716 : (c8042 a b) * TCGen.eval a b TCGen.b = (c8059 a b) := rfl
theorem p40718 : (c8059 a b) * TCGen.eval a b TCGen.A = (c8060 a b) := rfl
theorem p40719 : (c8060 a b) * TCGen.eval a b TCGen.a = (c8059 a b) := tc_inv a b (p40718 a b)
theorem p40720 : (c8059 a b) * TCGen.eval a b TCGen.a = (c8061 a b) := rfl
theorem p40722 : (c8061 a b) * TCGen.eval a b TCGen.b = (c8062 a b) := rfl
theorem p40723 : (c8062 a b) * TCGen.eval a b TCGen.B = (c8061 a b) := tc_inv a b (p40722 a b)
theorem p40724 : (c8062 a b) * TCGen.eval a b TCGen.A = (c8063 a b) := rfl
theorem p40725 : (c8063 a b) * TCGen.eval a b TCGen.a = (c8062 a b) := tc_inv a b (p40724 a b)
theorem p40726 : (c8063 a b) * TCGen.eval a b TCGen.a = (c8050 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c337 a b)) (p40015 a b)) (p7270 a b)) (p8305 a b)) (p39967 a b)) (p39968 a b)) (p40107 a b)) (p40716 a b)) (p40718 a b)) (p40719 a b)) (p40720 a b)) (p40722 a b)) (p40724 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c337 a b)) (p40015 a b)) (p7269 a b)) (p40172 a b)) rfl
theorem p40727 : (c8062 a b) = (c8050 a b) := tc_col a b rfl (p40725 a b) (p40726 a b)
theorem p40728 : (c8050 a b) = (c8062 a b) := tc_sym (p40727 a b)
theorem p40729 : (c8062 a b) = (c8050 a b) := tc_sym (p40728 a b)
theorem p40730 : (c8050 a b) = (c8062 a b) := tc_sym (p40729 a b)
theorem p40731 : (c8050 a b) * TCGen.eval a b TCGen.A = (c8063 a b) := tc_cong a b (p40730 a b) (p40724 a b) rfl
theorem p40733 : (c8050 a b) = (c8062 a b) := tc_sym (p40729 a b)
theorem p40734 : (c8050 a b) * TCGen.eval a b TCGen.B = (c8061 a b) := tc_cong a b (p40733 a b) (p40723 a b) rfl
theorem p40735 : (c8061 a b) * TCGen.eval a b TCGen.b = (c8050 a b) := tc_inv a b (p40734 a b)
theorem p40736 : (c8046 a b) * TCGen.eval a b TCGen.B = (c8064 a b) := rfl
theorem p40737 : (c8064 a b) * TCGen.eval a b TCGen.b = (c8046 a b) := tc_inv a b (p40736 a b)
theorem p40738 : (c8064 a b) * TCGen.eval a b TCGen.A = (c8065 a b) := rfl
theorem p40739 : (c8065 a b) * TCGen.eval a b TCGen.a = (c8064 a b) := tc_inv a b (p40738 a b)
theorem p40740 : (c8065 a b) * TCGen.eval a b TCGen.a = (c2892 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c337 a b)) (p40015 a b)) (p7270 a b)) (p8295 a b)) (p20621 a b)) (p20620 a b)) (p40130 a b)) (p40736 a b)) (p40738 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c337 a b)) (p40015 a b)) (p7287 a b)) (p39986 a b)) (p37146 a b)) (p37145 a b)) (p9534 a b)) (p9532 a b)) rfl
theorem p40741 : (c8064 a b) = (c2892 a b) := tc_col a b rfl (p40739 a b) (p40740 a b)
theorem p40742 : (c2892 a b) = (c8064 a b) := tc_sym (p40741 a b)
theorem p40743 : (c8064 a b) = (c2892 a b) := tc_sym (p40742 a b)
theorem p40744 : (c2892 a b) = (c8064 a b) := tc_sym (p40743 a b)
theorem p40745 : (c2892 a b) * TCGen.eval a b TCGen.A = (c8065 a b) := tc_cong a b (p40744 a b) (p40738 a b) rfl
theorem p40747 : (c2892 a b) = (c8064 a b) := tc_sym (p40743 a b)
theorem p40748 : (c2891 a b) = (c8046 a b) := tc_col a b (p40747 a b) (p9530 a b) (p40737 a b)
theorem p40749 : (c8046 a b) = (c2891 a b) := tc_sym (p40748 a b)
theorem p40750 : (c2891 a b) = (c8046 a b) := tc_sym (p40749 a b)
theorem p40751 : (c2891 a b) * TCGen.eval a b TCGen.a = (c8047 a b) := tc_cong a b (p40750 a b) (p40132 a b) rfl
theorem p40752 : (c8047 a b) * TCGen.eval a b TCGen.A = (c2891 a b) := tc_inv a b (p40751 a b)
theorem p40753 : (c2891 a b) = (c8046 a b) := tc_sym (p40749 a b)
theorem p40754 : (c4998 a b) = (c2521 a b) := tc_col a b (p40753 a b) (p39190 a b) (p40131 a b)
theorem p40755 : (c2521 a b) = (c4998 a b) := tc_sym (p40754 a b)
theorem p40756 : (c4998 a b) = (c2521 a b) := tc_sym (p40755 a b)
theorem p40757 : (c2521 a b) = (c4998 a b) := tc_sym (p40756 a b)
theorem p40758 : (c2521 a b) * TCGen.eval a b TCGen.a = (c2891 a b) := tc_cong a b (p40757 a b) (p39189 a b) rfl
theorem p40759 : (c2891 a b) * TCGen.eval a b TCGen.A = (c2521 a b) := tc_inv a b (p40758 a b)
theorem p40760 : (c2521 a b) = (c4998 a b) := tc_sym (p40756 a b)
theorem p40761 : (c5366 a b) = (c4997 a b) := tc_col a b (p40760 a b) (p20621 a b) (p17057 a b)
theorem p40762 : (c4997 a b) = (c5366 a b) := tc_sym (p40761 a b)
theorem p40763 : (c5366 a b) = (c4997 a b) := tc_sym (p40762 a b)
theorem p40764 : (c2521 a b) = (c4998 a b) := tc_sym (p40756 a b)
theorem p40765 : (c2520 a b) = (c5023 a b) := tc_col a b (p40764 a b) (p8293 a b) (p39192 a b)
theorem p40766 : (c5023 a b) = (c2520 a b) := tc_sym (p40765 a b)
theorem p40767 : (c4997 a b) = (c5366 a b) := tc_sym (p40763 a b)
theorem p40768 : (c4997 a b) * TCGen.eval a b TCGen.a = (c2521 a b) := tc_cong a b (p40767 a b) (p20620 a b) rfl
theorem p40769 : (c2521 a b) * TCGen.eval a b TCGen.A = (c4997 a b) := tc_inv a b (p40768 a b)
theorem p40770 : (c4997 a b) = (c5366 a b) := tc_sym (p40763 a b)
theorem p40771 : (c4997 a b) * TCGen.eval a b TCGen.b = (c5365 a b) := tc_cong a b (p40770 a b) (p20619 a b) rfl
theorem p40772 : (c5365 a b) * TCGen.eval a b TCGen.B = (c4997 a b) := tc_inv a b (p40771 a b)
theorem p40773 : (c2520 a b) = (c5023 a b) := tc_sym (p40766 a b)
theorem p40774 : (c3769 a b) = (c5022 a b) := tc_col a b (p40773 a b) (p12447 a b) (p17116 a b)
theorem p40775 : (c5022 a b) = (c3769 a b) := tc_sym (p40774 a b)
theorem p40776 : (c3769 a b) = (c5022 a b) := tc_sym (p40775 a b)
theorem p40777 : (c3778 a b) = (c5021 a b) := tc_col a b (p40776 a b) (p12595 a b) (p17114 a b)
theorem p40778 : (c5021 a b) = (c3778 a b) := tc_sym (p40777 a b)
theorem p40779 : (c3778 a b) = (c5021 a b) := tc_sym (p40778 a b)
theorem p40780 : (c6499 a b) = (c5020 a b) := tc_col a b (p40779 a b) (p40053 a b) (p17112 a b)
theorem p40781 : (c5020 a b) = (c6499 a b) := tc_sym (p40780 a b)
theorem p40782 : (c6499 a b) = (c5020 a b) := tc_sym (p40781 a b)
theorem p40783 : (c5020 a b) = (c6499 a b) := tc_sym (p40782 a b)
theorem p40784 : (c5020 a b) * TCGen.eval a b TCGen.a = (c3778 a b) := tc_cong a b (p40783 a b) (p40054 a b) rfl
theorem p40785 : (c3778 a b) * TCGen.eval a b TCGen.A = (c5020 a b) := tc_inv a b (p40784 a b)
theorem p40786 : (c5020 a b) = (c6499 a b) := tc_sym (p40782 a b)
theorem p40787 : (c5020 a b) * TCGen.eval a b TCGen.b = (c6498 a b) := tc_cong a b (p40786 a b) (p26112 a b) rfl
theorem p40788 : (c6498 a b) * TCGen.eval a b TCGen.B = (c5020 a b) := tc_inv a b (p40787 a b)
theorem p40789 : (c2893 a b) * TCGen.eval a b TCGen.a = (c8066 a b) := rfl
theorem p40791 : (c8066 a b) * TCGen.eval a b TCGen.b = (c8067 a b) := rfl
theorem p40792 : (c8067 a b) * TCGen.eval a b TCGen.B = (c8066 a b) := tc_inv a b (p40791 a b)
theorem p40793 : (c8067 a b) * TCGen.eval a b TCGen.A = (c7905 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c337 a b)) (p40015 a b)) (p7287 a b)) (p39986 a b)) (p9534 a b)) (p40789 a b)) (p40791 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c337 a b)) (p1367 a b)) (p8911 a b)) (p10354 a b)) (p18550 a b)) (p5493 a b)) (p5012 a b)) (p30091 a b)) (p5630 a b)) (p37783 a b)) rfl
theorem p40794 : (c7905 a b) * TCGen.eval a b TCGen.a = (c8067 a b) := tc_inv a b (p40793 a b)
theorem p40795 : (c3170 a b) * TCGen.eval a b TCGen.B = (c4807 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c337 a b)) (p40015 a b)) (p7287 a b)) (p39986 a b)) (p9535 a b)) (p9346 a b)) (p9198 a b)) (p8775 a b)) (p9399 a b)) (p9653 a b)) (p37176 a b)) (p10327 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c337 a b)) (p883 a b)) (p8707 a b)) (p23886 a b)) (p37533 a b)) rfl
theorem p40796 : (c3170 a b) = (c7863 a b) := tc_col_i a b (p40795 a b) (p37616 a b) rfl
theorem p40797 : (c7863 a b) = (c3170 a b) := tc_sym (p40796 a b)
theorem p40798 : (c3170 a b) = (c7863 a b) := tc_sym (p40797 a b)
theorem p40799 : (c3170 a b) * TCGen.eval a b TCGen.A = (c7873 a b) := tc_cong a b (p40798 a b) (p37701 a b) rfl
theorem p40800 : (c7873 a b) * TCGen.eval a b TCGen.a = (c3170 a b) := tc_inv a b (p40799 a b)
theorem p40801 : (c3170 a b) = (c7863 a b) := tc_sym (p40797 a b)
theorem p40802 : (c3171 a b) = (c7862 a b) := tc_col a b (p40801 a b) (p10329 a b) (p37614 a b)
theorem p40803 : (c7862 a b) = (c3171 a b) := tc_sym (p40802 a b)
theorem p40804 : (c3170 a b) = (c7863 a b) := tc_sym (p40797 a b)
theorem p40805 : (c3170 a b) * TCGen.eval a b TCGen.B = (c4807 a b) := tc_cong a b (p40804 a b) (p37615 a b) rfl
theorem p40806 : (c4807 a b) * TCGen.eval a b TCGen.b = (c3170 a b) := tc_inv a b (p40805 a b)
theorem p40807 : (c3171 a b) = (c7862 a b) := tc_sym (p40803 a b)
theorem p40808 : (c3171 a b) * TCGen.eval a b TCGen.A = (c7861 a b) := tc_cong a b (p40807 a b) (p37612 a b) rfl
theorem p40809 : (c7861 a b) * TCGen.eval a b TCGen.a = (c3171 a b) := tc_inv a b (p40808 a b)
theorem p40810 : (c8043 a b) * TCGen.eval a b TCGen.b = (c8068 a b) := rfl
theorem p40811 : (c8068 a b) * TCGen.eval a b TCGen.B = (c8043 a b) := tc_inv a b (p40810 a b)
theorem p40812 : (c8068 a b) * TCGen.eval a b TCGen.b = (c2678 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c337 a b)) (p40015 a b)) (p7287 a b)) (p24033 a b)) (p7266 a b)) (p40120 a b)) (p40810 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c337 a b)) (p1367 a b)) (p895 a b)) (p886 a b)) (p8574 a b)) (p8572 a b)) (p8671 a b)) (p8701 a b)) (p8890 a b)) (p8888 a b)) rfl
theorem p40813 : (c2678 a b) * TCGen.eval a b TCGen.B = (c8068 a b) := tc_inv a b (p40812 a b)
theorem p40814 : (c6274 a b) * TCGen.eval a b TCGen.a = (c8069 a b) := rfl
theorem p40815 : (c8069 a b) * TCGen.eval a b TCGen.A = (c6274 a b) := tc_inv a b (p40814 a b)
theorem p40816 : (c8069 a b) * TCGen.eval a b TCGen.a = (c8070 a b) := rfl
theorem p40817 : (c8070 a b) * TCGen.eval a b TCGen.A = (c8069 a b) := tc_inv a b (p40816 a b)
theorem p40818 : (c8070 a b) * TCGen.eval a b TCGen.b = (c8071 a b) := rfl
theorem p40819 : (c8071 a b) * TCGen.eval a b TCGen.B = (c8070 a b) := tc_inv a b (p40818 a b)
theorem p40820 : (c8071 a b) * TCGen.eval a b TCGen.a = (c8063 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c338 a b)) (p8707 a b)) (p30040 a b)) (p30036 a b)) (p8704 a b)) (p24867 a b)) (p40814 a b)) (p40816 a b)) (p40818 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c338 a b)) (p884 a b)) (p882 a b)) (p1355 a b)) (p7271 a b)) (p7269 a b)) (p40172 a b)) (p40731 a b)) rfl
theorem p40821 : (c8063 a b) * TCGen.eval a b TCGen.A = (c8071 a b) := tc_inv a b (p40820 a b)
theorem p40822 : (c4958 a b) * TCGen.eval a b TCGen.a = (c8072 a b) := rfl
theorem p40823 : (c8072 a b) * TCGen.eval a b TCGen.A = (c4958 a b) := tc_inv a b (p40822 a b)
theorem p40824 : (c8072 a b) * TCGen.eval a b TCGen.b = (c8073 a b) := rfl
theorem p40825 : (c8073 a b) * TCGen.eval a b TCGen.B = (c8072 a b) := tc_inv a b (p40824 a b)
theorem p40826 : (c8073 a b) * TCGen.eval a b TCGen.b = (c8074 a b) := rfl
theorem p40827 : (c8074 a b) * TCGen.eval a b TCGen.B = (c8073 a b) := tc_inv a b (p40826 a b)
theorem p40828 : (c8074 a b) * TCGen.eval a b TCGen.a = (c4502 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c338 a b)) (p8707 a b)) (p30040 a b)) (p9516 a b)) (p4443 a b)) (p16956 a b)) (p40822 a b)) (p40824 a b)) (p40826 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c338 a b)) (p884 a b)) (p1367 a b)) (p8798 a b)) (p28989 a b)) (p5700 a b)) (p10411 a b)) (p35076 a b)) rfl
theorem p40829 : (c4502 a b) * TCGen.eval a b TCGen.A = (c8074 a b) := tc_inv a b (p40828 a b)
theorem p40830 : (c8072 a b) * TCGen.eval a b TCGen.B = (c8075 a b) := rfl
theorem p40831 : (c8075 a b) * TCGen.eval a b TCGen.b = (c8072 a b) := tc_inv a b (p40830 a b)
theorem p40832 : (c8075 a b) * TCGen.eval a b TCGen.B = (c8074 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c338 a b)) (p8707 a b)) (p30040 a b)) (p4455 a b)) (p4446 a b)) (p16956 a b)) (p40822 a b)) (p40830 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c338 a b)) (p885 a b)) (p896 a b)) (p8798 a b)) (p28989 a b)) (p5701 a b)) (p5710 a b)) (p35076 a b)) (p40829 a b)) rfl
theorem p40833 : (c8074 a b) * TCGen.eval a b TCGen.b = (c8075 a b) := tc_inv a b (p40832 a b)
theorem p40834 : (c5030 a b) * TCGen.eval a b TCGen.a = (c8076 a b) := rfl
theorem p40835 : (c8076 a b) * TCGen.eval a b TCGen.A = (c5030 a b) := tc_inv a b (p40834 a b)
theorem p40836 : (c8076 a b) * TCGen.eval a b TCGen.B = (c8077 a b) := rfl
theorem p40837 : (c8077 a b) * TCGen.eval a b TCGen.b = (c8076 a b) := tc_inv a b (p40836 a b)
theorem p40838 : (c8077 a b) * TCGen.eval a b TCGen.a = (c3938 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c338 a b)) (p8707 a b)) (p19629 a b)) (p15969 a b)) (p8363 a b)) (p12729 a b)) (p31090 a b)) (p40834 a b)) (p40836 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c338 a b)) (p885 a b)) (p23746 a b)) (p652 a b)) (p23775 a b)) (p40304 a b)) (p13013 a b)) (p13011 a b)) rfl
theorem p40839 : (c3938 a b) * TCGen.eval a b TCGen.A = (c8077 a b) := tc_inv a b (p40838 a b)
theorem p40840 : (c6570 a b) * TCGen.eval a b TCGen.a = (c8078 a b) := rfl
theorem p40841 : (c8078 a b) * TCGen.eval a b TCGen.A = (c6570 a b) := tc_inv a b (p40840 a b)
theorem p40842 : (c8078 a b) * TCGen.eval a b TCGen.b = (c8079 a b) := rfl
theorem p40843 : (c8079 a b) * TCGen.eval a b TCGen.B = (c8078 a b) := tc_inv a b (p40842 a b)
theorem p40844 : (c8079 a b) * TCGen.eval a b TCGen.A = (c8061 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c338 a b)) (p8707 a b)) (p19629 a b)) (p4305 a b)) (p4217 a b)) (p3963 a b)) (p25453 a b)) (p4381 a b)) (p38092 a b)) (p40840 a b)) (p40842 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c338 a b)) (p884 a b)) (p40015 a b)) (p7269 a b)) (p40172 a b)) (p40734 a b)) rfl
theorem p40845 : (c8061 a b) * TCGen.eval a b TCGen.a = (c8079 a b) := tc_inv a b (p40844 a b)
theorem p40846 : (c1178 a b) * TCGen.eval a b TCGen.b = (c4997 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p1331 a b)) (p1471 a b)) (p3466 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p1365 a b)) (p1355 a b)) (p8295 a b)) (p40769 a b)) rfl
theorem p40847 : (c4997 a b) * TCGen.eval a b TCGen.B = (c1178 a b) := tc_inv a b (p40846 a b)
theorem p40848 : (c3103 a b) * TCGen.eval a b TCGen.a = (c8080 a b) := rfl
theorem p40849 : (c8080 a b) * TCGen.eval a b TCGen.A = (c3103 a b) := tc_inv a b (p40848 a b)
theorem p40850 : (c8080 a b) * TCGen.eval a b TCGen.b = (c8063 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p1331 a b)) (p20824 a b)) (p20854 a b)) (p21789 a b)) (p40848 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p1365 a b)) (p1355 a b)) (p7271 a b)) (p7269 a b)) (p40172 a b)) (p40731 a b)) rfl
theorem p40852 : (c1579 a b) * TCGen.eval a b TCGen.b = (c4583 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p1331 a b)) (p1471 a b)) (p1473 a b)) (p4801 a b)) (p4803 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p1365 a b)) (p880 a b)) (p1319 a b)) (p1453 a b)) (p8363 a b)) (p15687 a b)) rfl
theorem p40853 : (c4583 a b) * TCGen.eval a b TCGen.B = (c1579 a b) := tc_inv a b (p40852 a b)
theorem p40854 : (c1578 a b) * TCGen.eval a b TCGen.B = (c8081 a b) := rfl
theorem p40855 : (c8081 a b) * TCGen.eval a b TCGen.b = (c1578 a b) := tc_inv a b (p40854 a b)
theorem p40856 : (c8081 a b) * TCGen.eval a b TCGen.B = (c4583 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p1331 a b)) (p1333 a b)) (p1809 a b)) (p4801 a b)) (p40854 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p888 a b)) (p877 a b)) (p1319 a b)) (p1422 a b)) (p12733 a b)) (p15687 a b)) rfl
theorem p40857 : (c4583 a b) * TCGen.eval a b TCGen.b = (c8081 a b) := tc_inv a b (p40856 a b)
theorem p40858 : (c5575 a b) * TCGen.eval a b TCGen.a = (c8082 a b) := rfl
theorem p40859 : (c8082 a b) * TCGen.eval a b TCGen.A = (c5575 a b) := tc_inv a b (p40858 a b)
theorem p40860 : (c8082 a b) * TCGen.eval a b TCGen.a = (c8083 a b) := rfl
theorem p40861 : (c8083 a b) * TCGen.eval a b TCGen.A = (c8082 a b) := tc_inv a b (p40860 a b)
theorem p40862 : (c8083 a b) * TCGen.eval a b TCGen.b = (c8084 a b) := rfl
theorem p40864 : (c8084 a b) * TCGen.eval a b TCGen.b = (c7762 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p1331 a b)) (p20824 a b)) (p20854 a b)) (p21794 a b)) (p40858 a b)) (p40860 a b)) (p40862 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p1365 a b)) (p880 a b)) (p1319 a b)) (p1155 a b)) (p15836 a b)) (p21474 a b)) (p37211 a b)) (p37208 a b)) rfl
theorem p40866 : (c5608 a b) * TCGen.eval a b TCGen.A = (c8085 a b) := rfl
theorem p40867 : (c8085 a b) * TCGen.eval a b TCGen.a = (c5608 a b) := tc_inv a b (p40866 a b)
theorem p40868 : (c5608 a b) * TCGen.eval a b TCGen.a = (c805 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p1331 a b)) (p20824 a b)) (p20860 a b)) (p20856 a b)) (p20857 a b)) (p7626 a b)) (p21917 a b)) (p40866 a b)) (p40867 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p1331 a b)) (p1471 a b)) (p2377 a b)) (p36318 a b)) (p36319 a b)) (p2381 a b)) rfl
theorem p40869 : (c805 a b) * TCGen.eval a b TCGen.A = (c5608 a b) := tc_inv a b (p40868 a b)
theorem p40874 : (c805 a b) * TCGen.eval a b TCGen.a = (c8087 a b) := rfl
theorem p40875 : (c8087 a b) * TCGen.eval a b TCGen.A = (c805 a b) := tc_inv a b (p40874 a b)
theorem p40876 : (c8087 a b) * TCGen.eval a b TCGen.b = (c8088 a b) := rfl
theorem p40877 : (c8088 a b) * TCGen.eval a b TCGen.B = (c8087 a b) := tc_inv a b (p40876 a b)
theorem p40878 : (c8088 a b) * TCGen.eval a b TCGen.A = (c8089 a b) := rfl
theorem p40879 : (c8089 a b) * TCGen.eval a b TCGen.a = (c8088 a b) := tc_inv a b (p40878 a b)
theorem p40880 : (c8089 a b) * TCGen.eval a b TCGen.b = (c7511 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p1331 a b)) (p1471 a b)) (p2377 a b)) (p2381 a b)) (p40874 a b)) (p40876 a b)) (p40878 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p1365 a b)) (p881 a b)) (p1367 a b)) (p8798 a b)) (p8908 a b)) (p35184 a b)) (p35189 a b)) (p33211 a b)) rfl
theorem p40881 : (c7511 a b) * TCGen.eval a b TCGen.B = (c8089 a b) := tc_inv a b (p40880 a b)
theorem p40882 : (c6259 a b) * TCGen.eval a b TCGen.B = (c502 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p1331 a b)) (p1471 a b)) (p2377 a b)) (p2375 a b)) (p34113 a b)) (p36263 a b)) (p18187 a b)) (p1261 a b)) (p9834 a b)) (p24808 a b)) (p24806 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p888 a b)) (p1307 a b)) (p204 a b)) (p1413 a b)) rfl
theorem p40883 : (c6259 a b) = (c2363 a b) := tc_col_i a b (p40882 a b) (p7591 a b) rfl
theorem p40884 : (c2363 a b) = (c6259 a b) := tc_sym (p40883 a b)
theorem p40885 : (c6259 a b) = (c2363 a b) := tc_sym (p40884 a b)
theorem p40886 : (c2363 a b) = (c6259 a b) := tc_sym (p40885 a b)
theorem p40887 : (c3789 a b) = (c6260 a b) := tc_col a b (p40886 a b) (p12503 a b) (p24805 a b)
theorem p40888 : (c6260 a b) = (c3789 a b) := tc_sym (p40887 a b)
theorem p40889 : (c2363 a b) = (c6259 a b) := tc_sym (p40885 a b)
theorem p40890 : (c2362 a b) = (c6258 a b) := tc_col a b (p40889 a b) (p7589 a b) (p24804 a b)
theorem p40891 : (c6258 a b) = (c2362 a b) := tc_sym (p40890 a b)
theorem p40892 : (c3789 a b) = (c6260 a b) := tc_sym (p40888 a b)
theorem p40893 : (c3853 a b) = (c6779 a b) := tc_col a b (p40892 a b) (p12749 a b) (p27320 a b)
theorem p40894 : (c6779 a b) = (c3853 a b) := tc_sym (p40893 a b)
theorem p40895 : (c3789 a b) = (c6260 a b) := tc_sym (p40888 a b)
theorem p40896 : (c3789 a b) * TCGen.eval a b TCGen.B = (c3000 a b) := tc_cong a b (p40895 a b) (p24807 a b) rfl
theorem p40897 : (c3000 a b) * TCGen.eval a b TCGen.b = (c3789 a b) := tc_inv a b (p40896 a b)
theorem p40898 : (c2362 a b) = (c6258 a b) := tc_sym (p40891 a b)
theorem p40899 : (c3711 a b) = (c6257 a b) := tc_col a b (p40898 a b) (p12473 a b) (p24802 a b)
theorem p40900 : (c6257 a b) = (c3711 a b) := tc_sym (p40899 a b)
theorem p40901 : (c3853 a b) = (c6779 a b) := tc_sym (p40894 a b)
theorem p40902 : (c3854 a b) = (c6780 a b) := tc_col a b (p40901 a b) (p12751 a b) (p27322 a b)
theorem p40903 : (c6780 a b) = (c3854 a b) := tc_sym (p40902 a b)
theorem p40904 : (c3711 a b) = (c6257 a b) := tc_sym (p40900 a b)
theorem p40905 : (c3846 a b) = (c6248 a b) := tc_col a b (p40904 a b) (p12691 a b) (p24953 a b)
theorem p40906 : (c6248 a b) = (c3846 a b) := tc_sym (p40905 a b)
theorem p40907 : (c3854 a b) = (c6780 a b) := tc_sym (p40903 a b)
theorem p40908 : (c3855 a b) = (c6781 a b) := tc_col a b (p40907 a b) (p12753 a b) (p27324 a b)
theorem p40909 : (c6781 a b) = (c3855 a b) := tc_sym (p40908 a b)
theorem p40910 : (c3846 a b) = (c6248 a b) := tc_sym (p40906 a b)
theorem p40911 : (c3846 a b) * TCGen.eval a b TCGen.A = (c6247 a b) := tc_cong a b (p40910 a b) (p24770 a b) rfl
theorem p40912 : (c6247 a b) * TCGen.eval a b TCGen.a = (c3846 a b) := tc_inv a b (p40911 a b)
theorem p40913 : (c3846 a b) = (c6248 a b) := tc_sym (p40906 a b)
theorem p40914 : (c2361 a b) = (c6249 a b) := tc_col a b (p40913 a b) (p12693 a b) (p24771 a b)
theorem p40915 : (c6249 a b) = (c2361 a b) := tc_sym (p40914 a b)
theorem p40916 : (c3855 a b) = (c6781 a b) := tc_sym (p40909 a b)
theorem p40917 : (c3855 a b) * TCGen.eval a b TCGen.b = (c6782 a b) := tc_cong a b (p40916 a b) (p27326 a b) rfl
theorem p40918 : (c6782 a b) * TCGen.eval a b TCGen.B = (c3855 a b) := tc_inv a b (p40917 a b)
theorem p40919 : (c2361 a b) = (c6249 a b) := tc_sym (p40915 a b)
theorem p40920 : (c2362 a b) = (c6250 a b) := tc_col a b (p40919 a b) (p7586 a b) (p24773 a b)
theorem p40921 : (c6250 a b) = (c2362 a b) := tc_sym (p40920 a b)
theorem p40922 : (c2362 a b) = (c6250 a b) := tc_sym (p40921 a b)
theorem p40923 : (c2363 a b) = (c6251 a b) := tc_col a b (p40922 a b) (p7588 a b) (p24775 a b)
theorem p40924 : (c6251 a b) = (c2363 a b) := tc_sym (p40923 a b)
theorem p40925 : (c2363 a b) = (c6251 a b) := tc_sym (p40924 a b)
theorem p40926 : (c3789 a b) = (c6252 a b) := tc_col a b (p40925 a b) (p12503 a b) (p24777 a b)
theorem p40927 : (c6252 a b) = (c3789 a b) := tc_sym (p40926 a b)
theorem p40928 : (c3789 a b) = (c6252 a b) := tc_sym (p40927 a b)
theorem p40929 : (c3853 a b) = (c6783 a b) := tc_col a b (p40928 a b) (p12749 a b) (p27330 a b)
theorem p40930 : (c6783 a b) = (c3853 a b) := tc_sym (p40929 a b)
theorem p40931 : (c3789 a b) = (c6252 a b) := tc_sym (p40927 a b)
theorem p40932 : (c3790 a b) = (c1585 a b) := tc_col a b (p40931 a b) (p12505 a b) (p39498 a b)
theorem p40933 : (c1585 a b) = (c3790 a b) := tc_sym (p40932 a b)
theorem p40934 : (c3790 a b) = (c1585 a b) := tc_sym (p40933 a b)
theorem p40935 : (c3853 a b) = (c6783 a b) := tc_sym (p40930 a b)
theorem p40936 : (c3854 a b) = (c6784 a b) := tc_col a b (p40935 a b) (p12751 a b) (p27332 a b)
theorem p40937 : (c6784 a b) = (c3854 a b) := tc_sym (p40936 a b)
theorem p40938 : (c1585 a b) = (c3790 a b) := tc_sym (p40934 a b)
theorem p40939 : (c6065 a b) = (c3791 a b) := tc_col a b (p40938 a b) (p39491 a b) (p12507 a b)
theorem p40940 : (c3791 a b) = (c6065 a b) := tc_sym (p40939 a b)
theorem p40941 : (c6065 a b) = (c3791 a b) := tc_sym (p40940 a b)
theorem p40942 : (c1585 a b) = (c3790 a b) := tc_sym (p40934 a b)
theorem p40943 : (c1585 a b) * TCGen.eval a b TCGen.B = (c3789 a b) := tc_cong a b (p40942 a b) (p12506 a b) rfl
theorem p40944 : (c3789 a b) * TCGen.eval a b TCGen.b = (c1585 a b) := tc_inv a b (p40943 a b)
theorem p40945 : (c3854 a b) = (c6784 a b) := tc_sym (p40937 a b)
theorem p40946 : (c3854 a b) * TCGen.eval a b TCGen.B = (c6785 a b) := tc_cong a b (p40945 a b) (p27334 a b) rfl
theorem p40947 : (c6785 a b) * TCGen.eval a b TCGen.b = (c3854 a b) := tc_inv a b (p40946 a b)
theorem p40948 : (c3791 a b) = (c6065 a b) := tc_sym (p40941 a b)
theorem p40949 : (c3791 a b) * TCGen.eval a b TCGen.a = (c1585 a b) := tc_cong a b (p40948 a b) (p39492 a b) rfl
theorem p40950 : (c1585 a b) * TCGen.eval a b TCGen.A = (c3791 a b) := tc_inv a b (p40949 a b)
theorem p40951 : (c3791 a b) = (c6065 a b) := tc_sym (p40941 a b)
theorem p40952 : (c3791 a b) * TCGen.eval a b TCGen.A = (c7957 a b) := tc_cong a b (p40951 a b) (p39569 a b) rfl
theorem p40953 : (c7957 a b) * TCGen.eval a b TCGen.a = (c3791 a b) := tc_inv a b (p40952 a b)
theorem p40954 : (c3791 a b) = (c6065 a b) := tc_sym (p40941 a b)
theorem p40955 : (c3791 a b) * TCGen.eval a b TCGen.B = (c6064 a b) := tc_cong a b (p40954 a b) (p24265 a b) rfl
theorem p40956 : (c6064 a b) * TCGen.eval a b TCGen.b = (c3791 a b) := tc_inv a b (p40955 a b)
theorem p40957 : (c1179 a b) * TCGen.eval a b TCGen.B = (c5365 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p1331 a b)) (p1333 a b)) (p1809 a b)) (p1474 a b)) (p3466 a b)) (p3468 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c339 a b)) (p888 a b)) (p877 a b)) (p879 a b)) (p1355 a b)) (p8305 a b)) (p12584 a b)) (p8292 a b)) (p40769 a b)) (p40771 a b)) rfl
theorem p40958 : (c5365 a b) * TCGen.eval a b TCGen.b = (c1179 a b) := tc_inv a b (p40957 a b)
theorem p40959 : (c1178 a b) * TCGen.eval a b TCGen.a = (c8090 a b) := rfl
theorem p40960 : (c8090 a b) * TCGen.eval a b TCGen.A = (c1178 a b) := tc_inv a b (p40959 a b)
theorem p40962 : (c2735 a b) * TCGen.eval a b TCGen.a = (c3275 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c342 a b)) (p8911 a b)) (p18027 a b)) (p5700 a b)) (p28995 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c342 a b)) (p1368 a b)) (p882 a b)) (p1355 a b)) (p8305 a b)) (p39967 a b)) (p14776 a b)) (p20004 a b)) rfl
theorem p40963 : (c3275 a b) * TCGen.eval a b TCGen.A = (c2735 a b) := tc_inv a b (p40962 a b)
theorem p40964 : (c3876 a b) * TCGen.eval a b TCGen.a = (c8091 a b) := rfl
theorem p40965 : (c8091 a b) * TCGen.eval a b TCGen.A = (c3876 a b) := tc_inv a b (p40964 a b)
theorem p40966 : (c8091 a b) * TCGen.eval a b TCGen.b = (c7950 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c342 a b)) (p8911 a b)) (p9286 a b)) (p40229 a b)) (p40964 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c342 a b)) (p895 a b)) (p886 a b)) (p8574 a b)) (p8572 a b)) (p8671 a b)) (p38314 a b)) (p39467 a b)) rfl
theorem p40967 : (c7950 a b) * TCGen.eval a b TCGen.B = (c8091 a b) := tc_inv a b (p40966 a b)
theorem p40968 : (c8091 a b) * TCGen.eval a b TCGen.B = (c1682 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c342 a b)) (p8911 a b)) (p10354 a b)) (p18066 a b)) (p40964 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c342 a b)) (p1368 a b)) (p883 a b)) (p8574 a b)) (p8704 a b)) (p8702 a b)) (p38314 a b)) (p5206 a b)) rfl
theorem p40969 : (c1682 a b) * TCGen.eval a b TCGen.b = (c8091 a b) := tc_inv a b (p40968 a b)
theorem p40970 : (c1832 a b) * TCGen.eval a b TCGen.a = (c8092 a b) := rfl
theorem p40971 : (c8092 a b) * TCGen.eval a b TCGen.A = (c1832 a b) := tc_inv a b (p40970 a b)
theorem p40972 : (c8092 a b) * TCGen.eval a b TCGen.a = (c8093 a b) := rfl
theorem p40973 : (c8093 a b) * TCGen.eval a b TCGen.A = (c8092 a b) := tc_inv a b (p40972 a b)
theorem p40974 : (c8093 a b) * TCGen.eval a b TCGen.b = (c8094 a b) := rfl
theorem p40976 : (c8094 a b) * TCGen.eval a b TCGen.b = (c8095 a b) := rfl
theorem p40978 : (c8095 a b) * TCGen.eval a b TCGen.a = (c4957 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c342 a b)) (p8911 a b)) (p18027 a b)) (p5701 a b)) (p5710 a b)) (p40970 a b)) (p40972 a b)) (p40974 a b)) (p40976 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c342 a b)) (p895 a b)) (p886 a b)) (p8574 a b)) (p30037 a b)) (p4455 a b)) (p4446 a b)) (p16954 a b)) rfl
theorem p40980 : (c2734 a b) * TCGen.eval a b TCGen.a = (c2820 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c342 a b)) (p8911 a b)) (p18027 a b)) (p5700 a b)) (p5698 a b)) (p5697 a b)) (p28995 a b)) (p9064 a b)) (p9062 a b)) (p9061 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c342 a b)) (p8911 a b)) (p9286 a b)) (p9288 a b)) (p40257 a b)) (p40252 a b)) (p9290 a b)) rfl
theorem p40981 : (c2820 a b) * TCGen.eval a b TCGen.A = (c2734 a b) := tc_inv a b (p40980 a b)
theorem p40986 : (c6016 a b) * TCGen.eval a b TCGen.a = (c8097 a b) := rfl
theorem p40987 : (c8097 a b) * TCGen.eval a b TCGen.A = (c6016 a b) := tc_inv a b (p40986 a b)
theorem p40988 : (c8097 a b) * TCGen.eval a b TCGen.b = (c8098 a b) := rfl
theorem p40989 : (c8098 a b) * TCGen.eval a b TCGen.B = (c8097 a b) := tc_inv a b (p40988 a b)
theorem p40990 : (c8098 a b) * TCGen.eval a b TCGen.a = (c8099 a b) := rfl
theorem p40991 : (c8099 a b) * TCGen.eval a b TCGen.A = (c8098 a b) := tc_inv a b (p40990 a b)
theorem p40992 : (c8099 a b) * TCGen.eval a b TCGen.B = (c3848 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c342 a b)) (p8911 a b)) (p9286 a b)) (p23866 a b)) (p40273 a b)) (p40986 a b)) (p40988 a b)) (p40990 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c342 a b)) (p1368 a b)) (p882 a b)) (p880 a b)) (p1319 a b)) (p1422 a b)) (p1420 a b)) (p12715 a b)) (p12699 a b)) rfl
theorem p40993 : (c3848 a b) * TCGen.eval a b TCGen.b = (c8099 a b) := tc_inv a b (p40992 a b)
theorem p40994 : (c2819 a b) * TCGen.eval a b TCGen.B = (c8100 a b) := rfl
theorem p40995 : (c8100 a b) * TCGen.eval a b TCGen.b = (c2819 a b) := tc_inv a b (p40994 a b)
theorem p40996 : (c8100 a b) * TCGen.eval a b TCGen.a = (c8101 a b) := rfl
theorem p40997 : (c8101 a b) * TCGen.eval a b TCGen.A = (c8100 a b) := tc_inv a b (p40996 a b)
theorem p40998 : (c8101 a b) * TCGen.eval a b TCGen.b = (c8102 a b) := rfl
theorem p40999 : (c8102 a b) * TCGen.eval a b TCGen.B = (c8101 a b) := tc_inv a b (p40998 a b)
theorem p41000 : (c8102 a b) * TCGen.eval a b TCGen.A = (c8103 a b) := rfl
theorem p41001 : (c8103 a b) * TCGen.eval a b TCGen.a = (c8102 a b) := tc_inv a b (p41000 a b)
theorem p41002 : (c8103 a b) * TCGen.eval a b TCGen.B = (c8104 a b) := rfl
theorem p41003 : (c8104 a b) * TCGen.eval a b TCGen.b = (c8103 a b) := tc_inv a b (p41002 a b)
theorem p41004 : (c8104 a b) * TCGen.eval a b TCGen.a = (c8105 a b) := rfl
theorem p41005 : (c8105 a b) * TCGen.eval a b TCGen.A = (c8104 a b) := tc_inv a b (p41004 a b)
theorem p41006 : (c8105 a b) * TCGen.eval a b TCGen.b = (c8106 a b) := rfl
theorem p41007 : (c8106 a b) * TCGen.eval a b TCGen.B = (c8105 a b) := tc_inv a b (p41006 a b)
theorem p41008 : (c8106 a b) * TCGen.eval a b TCGen.A = (c8107 a b) := rfl
theorem p41009 : (c8107 a b) * TCGen.eval a b TCGen.a = (c8106 a b) := tc_inv a b (p41008 a b)
theorem p41010 : (c8107 a b) * TCGen.eval a b TCGen.B = (c8050 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c342 a b)) (p8911 a b)) (p9286 a b)) (p9288 a b)) (p40994 a b)) (p40996 a b)) (p40998 a b)) (p41000 a b)) (p41002 a b)) (p41004 a b)) (p41006 a b)) (p41008 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c342 a b)) (p1368 a b)) (p40015 a b)) (p7269 a b)) (p40172 a b)) rfl
theorem p41011 : (c8050 a b) * TCGen.eval a b TCGen.b = (c8107 a b) := tc_inv a b (p41010 a b)
theorem p41012 : (c6132 a b) * TCGen.eval a b TCGen.a = (c8108 a b) := rfl
theorem p41013 : (c8108 a b) * TCGen.eval a b TCGen.A = (c6132 a b) := tc_inv a b (p41012 a b)
theorem p41014 : (c8108 a b) * TCGen.eval a b TCGen.a = (c8109 a b) := rfl
theorem p41015 : (c8109 a b) * TCGen.eval a b TCGen.A = (c8108 a b) := tc_inv a b (p41014 a b)
theorem p41016 : (c8109 a b) * TCGen.eval a b TCGen.b = (c6176 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c359 a b)) (p23793 a b)) (p474 a b)) (p23027 a b)) (p40452 a b)) (p40448 a b)) (p24443 a b)) (p41012 a b)) (p41014 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c359 a b)) (p6643 a b)) (p38194 a b)) (p38196 a b)) rfl
theorem p41017 : (c6176 a b) * TCGen.eval a b TCGen.B = (c8109 a b) := tc_inv a b (p41016 a b)
theorem p41026 : (c6147 a b) * TCGen.eval a b TCGen.a = (c8113 a b) := rfl
theorem p41027 : (c8113 a b) * TCGen.eval a b TCGen.A = (c6147 a b) := tc_inv a b (p41026 a b)
theorem p41028 : (c8113 a b) * TCGen.eval a b TCGen.a = (c6145 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c359 a b)) (p23793 a b)) (p474 a b)) (p23027 a b)) (p23025 a b)) (p31718 a b)) (p11455 a b)) (p23009 a b)) (p24491 a b)) (p41026 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c359 a b)) (p6643 a b)) (p24001 a b)) (p40036 a b)) (p7265 a b)) (p24482 a b)) (p24484 a b)) rfl
theorem p41030 : (c6141 a b) * TCGen.eval a b TCGen.a = (c8114 a b) := rfl
theorem p41031 : (c8114 a b) * TCGen.eval a b TCGen.A = (c6141 a b) := tc_inv a b (p41030 a b)
theorem p41032 : (c8114 a b) * TCGen.eval a b TCGen.a = (c6139 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c359 a b)) (p23793 a b)) (p474 a b)) (p23023 a b)) (p23021 a b)) (p31718 a b)) (p11455 a b)) (p23012 a b)) (p24467 a b)) (p41030 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c359 a b)) (p6633 a b)) (p6635 a b)) (p40036 a b)) (p7265 a b)) (p24458 a b)) (p24460 a b)) rfl
theorem p41034 : (c1116 a b) * TCGen.eval a b TCGen.a = (c2099 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c359 a b)) (p23793 a b)) (p6631 a b)) (p10020 a b)) (p23815 a b)) (p29352 a b)) (p29360 a b)) (p32208 a b)) (p38763 a b)) (p35922 a b)) (p35937 a b)) (p35830 a b)) (p21165 a b)) (p3301 a b)) (p3303 a b)) (path_step a b (path_nil a b (c359 a b)) (p6633 a b)) rfl
theorem p41035 : (c1116 a b) = (c4644 a b) := tc_col_i a b (p41034 a b) (p34773 a b) rfl
theorem p41036 : (c4644 a b) = (c1116 a b) := tc_sym (p41035 a b)
theorem p41037 : (c1116 a b) = (c4644 a b) := tc_sym (p41036 a b)
theorem p41038 : (c1116 a b) * TCGen.eval a b TCGen.a = (c2099 a b) := tc_cong a b (p41037 a b) (p34772 a b) rfl
theorem p41039 : (c2099 a b) * TCGen.eval a b TCGen.A = (c1116 a b) := tc_inv a b (p41038 a b)
theorem p41040 : (c1116 a b) = (c4644 a b) := tc_sym (p41036 a b)
theorem p41041 : (c6081 a b) = (c6177 a b) := tc_col a b (p41040 a b) (p34778 a b) (p34775 a b)
theorem p41042 : (c6177 a b) = (c6081 a b) := tc_sym (p41041 a b)
theorem p41043 : (c1116 a b) = (c4644 a b) := tc_sym (p41036 a b)
theorem p41044 : (c1117 a b) = (c4638 a b) := tc_col a b (p41043 a b) (p3305 a b) (p16052 a b)
theorem p41045 : (c4638 a b) = (c1117 a b) := tc_sym (p41044 a b)
theorem p41046 : (c1116 a b) = (c4644 a b) := tc_sym (p41036 a b)
theorem p41047 : (c1115 a b) = (c4640 a b) := tc_col a b (p41046 a b) (p3304 a b) (p21157 a b)
theorem p41048 : (c4640 a b) = (c1115 a b) := tc_sym (p41047 a b)
theorem p41049 : (c6081 a b) = (c6177 a b) := tc_sym (p41042 a b)
theorem p41050 : (c3303 a b) = (c3210 a b) := tc_col a b (p41049 a b) (p27034 a b) (p27025 a b)
theorem p41051 : (c3210 a b) = (c3303 a b) := tc_sym (p41050 a b)
theorem p41052 : (c3303 a b) = (c3210 a b) := tc_sym (p41051 a b)
theorem p41056 : (c1117 a b) = (c4638 a b) := tc_sym (p41045 a b)
theorem p41057 : (c1118 a b) = (c6076 a b) := tc_col a b (p41056 a b) (p3307 a b) (p34718 a b)
theorem p41058 : (c6076 a b) = (c1118 a b) := tc_sym (p41057 a b)
theorem p41059 : (c1117 a b) = (c4638 a b) := tc_sym (p41045 a b)
theorem p41060 : (c1117 a b) * TCGen.eval a b TCGen.A = (c4637 a b) := tc_cong a b (p41059 a b) (p16028 a b) rfl
theorem p41061 : (c4637 a b) * TCGen.eval a b TCGen.a = (c1117 a b) := tc_inv a b (p41060 a b)
theorem p41062 : (c1117 a b) = (c4638 a b) := tc_sym (p41045 a b)
theorem p41063 : (c1127 a b) = (c4639 a b) := tc_col a b (p41062 a b) (p15769 a b) (p16029 a b)
theorem p41064 : (c4639 a b) = (c1127 a b) := tc_sym (p41063 a b)
theorem p41065 : (c1115 a b) = (c4640 a b) := tc_sym (p41048 a b)
theorem p41066 : (c7028 a b) = (c4641 a b) := tc_col a b (p41065 a b) (p28110 a b) (p16033 a b)
theorem p41067 : (c4641 a b) = (c7028 a b) := tc_sym (p41066 a b)
theorem p41068 : (c7028 a b) = (c4641 a b) := tc_sym (p41067 a b)
theorem p41069 : (c1115 a b) = (c4640 a b) := tc_sym (p41048 a b)
theorem p41070 : (c1114 a b) = (c7070 a b) := tc_col a b (p41069 a b) (p3302 a b) (p28219 a b)
theorem p41071 : (c7070 a b) = (c1114 a b) := tc_sym (p41070 a b)
theorem p41072 : (c3210 a b) = (c3303 a b) := tc_sym (p41052 a b)
theorem p41073 : (c3210 a b) * TCGen.eval a b TCGen.a = (c6081 a b) := tc_cong a b (p41072 a b) (p27033 a b) rfl
theorem p41074 : (c6081 a b) * TCGen.eval a b TCGen.A = (c3210 a b) := tc_inv a b (p41073 a b)
theorem p41075 : (c3210 a b) = (c3303 a b) := tc_sym (p41052 a b)
theorem p41076 : (c3210 a b) * TCGen.eval a b TCGen.A = (c2099 a b) := tc_cong a b (p41075 a b) (p27036 a b) rfl
theorem p41077 : (c2099 a b) * TCGen.eval a b TCGen.a = (c3210 a b) := tc_inv a b (p41076 a b)
theorem p41078 : (c3210 a b) = (c3303 a b) := tc_sym (p41052 a b)
theorem p41079 : (c3204 a b) = (c3304 a b) := tc_col a b (p41078 a b) (p19875 a b) (p10705 a b)
theorem p41080 : (c3304 a b) = (c3204 a b) := tc_sym (p41079 a b)
theorem p41081 : (c3210 a b) = (c3303 a b) := tc_sym (p41052 a b)
theorem p41082 : (c3206 a b) = (c3302 a b) := tc_col a b (p41081 a b) (p10471 a b) (p10704 a b)
theorem p41083 : (c3302 a b) = (c3206 a b) := tc_sym (p41082 a b)
theorem p41087 : (c1118 a b) = (c6076 a b) := tc_sym (p41058 a b)
theorem p41088 : (c1118 a b) * TCGen.eval a b TCGen.b = (c6183 a b) := tc_cong a b (p41087 a b) (p24590 a b) rfl
theorem p41089 : (c6183 a b) * TCGen.eval a b TCGen.B = (c1118 a b) := tc_inv a b (p41088 a b)
theorem p41090 : (c1127 a b) = (c4639 a b) := tc_sym (p41064 a b)
theorem p41091 : (c1127 a b) * TCGen.eval a b TCGen.a = (c5960 a b) := tc_cong a b (p41090 a b) (p34763 a b) rfl
theorem p41092 : (c5960 a b) * TCGen.eval a b TCGen.A = (c1127 a b) := tc_inv a b (p41091 a b)
theorem p41093 : (c1127 a b) = (c4639 a b) := tc_sym (p41064 a b)
theorem p41094 : (c1127 a b) * TCGen.eval a b TCGen.A = (c7069 a b) := tc_cong a b (p41093 a b) (p28215 a b) rfl
theorem p41095 : (c7069 a b) * TCGen.eval a b TCGen.a = (c1127 a b) := tc_inv a b (p41094 a b)
theorem p41096 : (c4641 a b) = (c7028 a b) := tc_sym (p41068 a b)
theorem p41097 : (c4641 a b) * TCGen.eval a b TCGen.A = (c1115 a b) := tc_cong a b (p41096 a b) (p28111 a b) rfl
theorem p41098 : (c1115 a b) * TCGen.eval a b TCGen.a = (c4641 a b) := tc_inv a b (p41097 a b)
theorem p41099 : (c4641 a b) = (c7028 a b) := tc_sym (p41068 a b)
theorem p41100 : (c5306 a b) = (c7029 a b) := tc_col a b (p41099 a b) (p20199 a b) (p28112 a b)
theorem p41101 : (c7029 a b) = (c5306 a b) := tc_sym (p41100 a b)
theorem p41102 : (c1114 a b) = (c7070 a b) := tc_sym (p41071 a b)
theorem p41103 : (c5456 a b) = (c2234 a b) := tc_col a b (p41102 a b) (p21174 a b) (p28217 a b)
theorem p41104 : (c2234 a b) = (c5456 a b) := tc_sym (p41103 a b)
theorem p41105 : (c5456 a b) = (c2234 a b) := tc_sym (p41104 a b)
theorem p41106 : (c3204 a b) = (c3304 a b) := tc_sym (p41080 a b)
theorem p41107 : (c3204 a b) * TCGen.eval a b TCGen.a = (c2137 a b) := tc_cong a b (p41106 a b) (p27009 a b) rfl
theorem p41108 : (c2137 a b) * TCGen.eval a b TCGen.A = (c3204 a b) := tc_inv a b (p41107 a b)
theorem p41112 : (c3204 a b) = (c3304 a b) := tc_sym (p41080 a b)
theorem p41113 : (c3205 a b) = (c3306 a b) := tc_col a b (p41112 a b) (p10457 a b) (p19877 a b)
theorem p41114 : (c3306 a b) = (c3205 a b) := tc_sym (p41113 a b)
theorem p41115 : (c3206 a b) = (c3302 a b) := tc_sym (p41083 a b)
theorem p41116 : (c3134 a b) = (c6179 a b) := tc_col a b (p41115 a b) (p10461 a b) (p27039 a b)
theorem p41117 : (c6179 a b) = (c3134 a b) := tc_sym (p41116 a b)
theorem p41118 : (c3206 a b) = (c3302 a b) := tc_sym (p41083 a b)
theorem p41119 : (c3206 a b) * TCGen.eval a b TCGen.A = (c3135 a b) := tc_cong a b (p41118 a b) (p10702 a b) rfl
theorem p41120 : (c3135 a b) * TCGen.eval a b TCGen.a = (c3206 a b) := tc_inv a b (p41119 a b)
theorem p41121 : (c5306 a b) = (c7029 a b) := tc_sym (p41101 a b)
theorem p41122 : (c7093 a b) = (c7030 a b) := tc_col a b (p41121 a b) (p28275 a b) (p28114 a b)
theorem p41123 : (c7030 a b) = (c7093 a b) := tc_sym (p41122 a b)
theorem p41124 : (c7093 a b) = (c7030 a b) := tc_sym (p41123 a b)
theorem p41125 : (c2234 a b) = (c5456 a b) := tc_sym (p41105 a b)
theorem p41126 : (c2102 a b) = (c7086 a b) := tc_col a b (p41125 a b) (p7082 a b) (p28260 a b)
theorem p41127 : (c7086 a b) = (c2102 a b) := tc_sym (p41126 a b)
theorem p41128 : (c2234 a b) = (c5456 a b) := tc_sym (p41105 a b)
theorem p41129 : (c2234 a b) * TCGen.eval a b TCGen.b = (c1114 a b) := tc_cong a b (p41128 a b) (p21175 a b) rfl
theorem p41130 : (c1114 a b) * TCGen.eval a b TCGen.B = (c2234 a b) := tc_inv a b (p41129 a b)
theorem p41131 : (c2234 a b) = (c5456 a b) := tc_sym (p41105 a b)
theorem p41132 : (c2292 a b) = (c5457 a b) := tc_col a b (p41131 a b) (p7272 a b) (p21176 a b)
theorem p41133 : (c5457 a b) = (c2292 a b) := tc_sym (p41132 a b)
theorem p41134 : (c3205 a b) = (c3306 a b) := tc_sym (p41114 a b)
theorem p41135 : (c3205 a b) * TCGen.eval a b TCGen.A = (c6233 a b) := tc_cong a b (p41134 a b) (p27027 a b) rfl
theorem p41136 : (c6233 a b) * TCGen.eval a b TCGen.a = (c3205 a b) := tc_inv a b (p41135 a b)
theorem p41137 : (c3134 a b) = (c6179 a b) := tc_sym (p41117 a b)
theorem p41138 : (c3194 a b) = (c6180 a b) := tc_col a b (p41137 a b) (p10432 a b) (p24582 a b)
theorem p41139 : (c6180 a b) = (c3194 a b) := tc_sym (p41138 a b)
theorem p41140 : (c7030 a b) = (c7093 a b) := tc_sym (p41124 a b)
theorem p41141 : (c7030 a b) * TCGen.eval a b TCGen.A = (c5306 a b) := tc_cong a b (p41140 a b) (p28276 a b) rfl
theorem p41143 : (c2102 a b) = (c7086 a b) := tc_sym (p41127 a b)
theorem p41144 : (c2101 a b) = (c7085 a b) := tc_col a b (p41143 a b) (p6640 a b) (p28258 a b)
theorem p41145 : (c7085 a b) = (c2101 a b) := tc_sym (p41144 a b)
theorem p41146 : (c2292 a b) = (c5457 a b) := tc_sym (p41133 a b)
theorem p41147 : (c2294 a b) = (c5458 a b) := tc_col a b (p41146 a b) (p7276 a b) (p21178 a b)
theorem p41148 : (c5458 a b) = (c2294 a b) := tc_sym (p41147 a b)
theorem p41149 : (c3194 a b) = (c6180 a b) := tc_sym (p41139 a b)
theorem p41150 : (c6618 a b) = (c6181 a b) := tc_col a b (p41149 a b) (p39359 a b) (p24584 a b)
theorem p41151 : (c6181 a b) = (c6618 a b) := tc_sym (p41150 a b)
theorem p41152 : (c6618 a b) = (c6181 a b) := tc_sym (p41151 a b)
theorem p41153 : (c2101 a b) = (c7085 a b) := tc_sym (p41145 a b)
theorem p41154 : (c2288 a b) = (c7084 a b) := tc_col a b (p41153 a b) (p24021 a b) (p28256 a b)
theorem p41155 : (c7084 a b) = (c2288 a b) := tc_sym (p41154 a b)
theorem p41156 : (c2294 a b) = (c5458 a b) := tc_sym (p41148 a b)
theorem p41157 : (c2164 a b) = (c5459 a b) := tc_col a b (p41156 a b) (p7278 a b) (p21180 a b)
theorem p41158 : (c5459 a b) = (c2164 a b) := tc_sym (p41157 a b)
theorem p41159 : (c6181 a b) = (c6618 a b) := tc_sym (p41152 a b)
theorem p41160 : (c6181 a b) * TCGen.eval a b TCGen.a = (c7710 a b) := tc_cong a b (p41159 a b) (p34115 a b) rfl
theorem p41161 : (c7710 a b) * TCGen.eval a b TCGen.A = (c6181 a b) := tc_inv a b (p41160 a b)
theorem p41162 : (c6181 a b) = (c6618 a b) := tc_sym (p41152 a b)
theorem p41163 : (c6181 a b) * TCGen.eval a b TCGen.A = (c3194 a b) := tc_cong a b (p41162 a b) (p39360 a b) rfl
theorem p41164 : (c3194 a b) * TCGen.eval a b TCGen.a = (c6181 a b) := tc_inv a b (p41163 a b)
theorem p41165 : (c6181 a b) = (c6618 a b) := tc_sym (p41152 a b)
theorem p41166 : (c6181 a b) * TCGen.eval a b TCGen.b = (c3439 a b) := tc_cong a b (p41165 a b) (p26488 a b) rfl
theorem p41167 : (c3439 a b) * TCGen.eval a b TCGen.B = (c6181 a b) := tc_inv a b (p41166 a b)
theorem p41168 : (c6181 a b) = (c6618 a b) := tc_sym (p41152 a b)
theorem p41169 : (c6182 a b) = (c6617 a b) := tc_col a b (p41168 a b) (p24586 a b) (p26487 a b)
theorem p41170 : (c6617 a b) = (c6182 a b) := tc_sym (p41169 a b)
theorem p41171 : (c2288 a b) = (c7084 a b) := tc_sym (p41155 a b)
theorem p41172 : (c6144 a b) = (c7083 a b) := tc_col a b (p41171 a b) (p24482 a b) (p28254 a b)
theorem p41173 : (c7083 a b) = (c6144 a b) := tc_sym (p41172 a b)
theorem p41174 : (c2164 a b) = (c5459 a b) := tc_sym (p41158 a b)
theorem p41175 : (c2311 a b) = (c1099 a b) := tc_col a b (p41174 a b) (p7318 a b) (p21182 a b)
theorem p41176 : (c1099 a b) = (c2311 a b) := tc_sym (p41175 a b)
theorem p41177 : (c2311 a b) = (c1099 a b) := tc_sym (p41176 a b)
theorem p41178 : (c6182 a b) = (c6617 a b) := tc_sym (p41170 a b)
theorem p41179 : (c6182 a b) * TCGen.eval a b TCGen.A = (c6616 a b) := tc_cong a b (p41178 a b) (p26485 a b) rfl
theorem p41180 : (c6616 a b) * TCGen.eval a b TCGen.a = (c6182 a b) := tc_inv a b (p41179 a b)
theorem p41181 : (c6144 a b) = (c7083 a b) := tc_sym (p41173 a b)
theorem p41182 : (c7495 a b) = (c7082 a b) := tc_col a b (p41181 a b) (p40170 a b) (p28252 a b)
theorem p41183 : (c7082 a b) = (c7495 a b) := tc_sym (p41182 a b)
theorem p41184 : (c7495 a b) = (c7082 a b) := tc_sym (p41183 a b)
theorem p41185 : (c1099 a b) = (c2311 a b) := tc_sym (p41177 a b)
theorem p41186 : (c1050 a b) = (c2312 a b) := tc_col a b (p41185 a b) (p3247 a b) (p7320 a b)
theorem p41187 : (c2312 a b) = (c1050 a b) := tc_sym (p41186 a b)
theorem p41188 : (c1099 a b) = (c2311 a b) := tc_sym (p41177 a b)
theorem p41189 : (c1099 a b) * TCGen.eval a b TCGen.b = (c2164 a b) := tc_cong a b (p41188 a b) (p7319 a b) rfl
theorem p41190 : (c2164 a b) * TCGen.eval a b TCGen.B = (c1099 a b) := tc_inv a b (p41189 a b)
theorem p41191 : (c7082 a b) = (c7495 a b) := tc_sym (p41184 a b)
theorem p41192 : (c7082 a b) * TCGen.eval a b TCGen.a = (c6144 a b) := tc_cong a b (p41191 a b) (p40171 a b) rfl
theorem p41193 : (c6144 a b) * TCGen.eval a b TCGen.A = (c7082 a b) := tc_inv a b (p41192 a b)
theorem p41194 : (c7082 a b) = (c7495 a b) := tc_sym (p41184 a b)
theorem p41195 : (c7082 a b) * TCGen.eval a b TCGen.b = (c7494 a b) := tc_cong a b (p41194 a b) (p33173 a b) rfl
theorem p41196 : (c7494 a b) * TCGen.eval a b TCGen.B = (c7082 a b) := tc_inv a b (p41195 a b)
theorem p41197 : (c1050 a b) = (c2312 a b) := tc_sym (p41187 a b)
theorem p41198 : (c953 a b) = (c2313 a b) := tc_col a b (p41197 a b) (p3255 a b) (p7322 a b)
theorem p41199 : (c2313 a b) = (c953 a b) := tc_sym (p41198 a b)
theorem p41200 : (c953 a b) = (c2313 a b) := tc_sym (p41199 a b)
theorem p41201 : (c952 a b) = (c2314 a b) := tc_col a b (p41200 a b) (p2839 a b) (p7324 a b)
theorem p41202 : (c2314 a b) = (c952 a b) := tc_sym (p41201 a b)
theorem p41203 : (c952 a b) = (c2314 a b) := tc_sym (p41202 a b)
theorem p41204 : (c826 a b) = (c2315 a b) := tc_col a b (p41203 a b) (p7770 a b) (p7326 a b)
theorem p41205 : (c2315 a b) = (c826 a b) := tc_sym (p41204 a b)
theorem p41206 : (c826 a b) = (c2315 a b) := tc_sym (p41205 a b)
theorem p41207 : (c842 a b) = (c2316 a b) := tc_col a b (p41206 a b) (p2474 a b) (p7328 a b)
theorem p41208 : (c2316 a b) = (c842 a b) := tc_sym (p41207 a b)
theorem p41209 : (c842 a b) = (c2316 a b) := tc_sym (p41208 a b)
theorem p41210 : (c843 a b) = (c2317 a b) := tc_col a b (p41209 a b) (p2476 a b) (p7330 a b)
theorem p41211 : (c2317 a b) = (c843 a b) := tc_sym (p41210 a b)
theorem p41212 : (c843 a b) = (c2317 a b) := tc_sym (p41211 a b)
theorem p41213 : (c844 a b) = (c2318 a b) := tc_col a b (p41212 a b) (p2478 a b) (p7332 a b)
theorem p41214 : (c2318 a b) = (c844 a b) := tc_sym (p41213 a b)
theorem p41215 : (c844 a b) = (c2318 a b) := tc_sym (p41214 a b)
theorem p41216 : (c844 a b) * TCGen.eval a b TCGen.B = (c2319 a b) := tc_cong a b (p41215 a b) (p7334 a b) rfl
theorem p41217 : (c2319 a b) * TCGen.eval a b TCGen.b = (c844 a b) := tc_inv a b (p41216 a b)
theorem p41218 : (c3687 a b) * TCGen.eval a b TCGen.b = (c8115 a b) := rfl
theorem p41219 : (c8115 a b) * TCGen.eval a b TCGen.B = (c3687 a b) := tc_inv a b (p41218 a b)
theorem p41220 : (c8115 a b) * TCGen.eval a b TCGen.a = (c8116 a b) := rfl
theorem p41221 : (c8116 a b) * TCGen.eval a b TCGen.A = (c8115 a b) := tc_inv a b (p41220 a b)
theorem p41222 : (c8116 a b) * TCGen.eval a b TCGen.b = (c8117 a b) := rfl
theorem p41224 : (c8117 a b) * TCGen.eval a b TCGen.A = (c8118 a b) := rfl
theorem p41226 : (c8118 a b) * TCGen.eval a b TCGen.b = (c6143 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c359 a b)) (p23793 a b)) (p6631 a b)) (p23775 a b)) (p40304 a b)) (p13014 a b)) (p13016 a b)) (p30081 a b)) (p41218 a b)) (p41220 a b)) (p41222 a b)) (p41224 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c359 a b)) (p6643 a b)) (p40660 a b)) (p40685 a b)) (p40681 a b)) rfl
theorem p41228 : (c5082 a b) * TCGen.eval a b TCGen.A = (c6194 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c359 a b)) (p23793 a b)) (p6631 a b)) (p23775 a b)) (p23869 a b)) (p40260 a b)) (p40262 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c359 a b)) (p6633 a b)) (p41077 a b)) (p10471 a b)) (p41119 a b)) (p10243 a b)) (p38351 a b)) (p38135 a b)) (p38122 a b)) (p36079 a b)) rfl
theorem p41229 : (c6194 a b) * TCGen.eval a b TCGen.a = (c5082 a b) := tc_inv a b (p41228 a b)
theorem p41230 : (c5872 a b) * TCGen.eval a b TCGen.B = (c5290 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c368 a b)) (p7804 a b)) (p1178 a b)) (p1180 a b)) (p1452 a b)) (p7834 a b)) (p6006 a b)) (p6008 a b)) (p37079 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c368 a b)) (p958 a b)) (p7503 a b)) (p20044 a b)) rfl
theorem p41231 : (c5290 a b) * TCGen.eval a b TCGen.b = (c5872 a b) := tc_inv a b (p41230 a b)
theorem p41232 : (c3203 a b) * TCGen.eval a b TCGen.b = (c8119 a b) := rfl
theorem p41233 : (c8119 a b) * TCGen.eval a b TCGen.B = (c3203 a b) := tc_inv a b (p41232 a b)
theorem p41234 : (c8119 a b) * TCGen.eval a b TCGen.b = (c8120 a b) := rfl
theorem p41235 : (c8120 a b) * TCGen.eval a b TCGen.B = (c8119 a b) := tc_inv a b (p41234 a b)
theorem p41236 : (c8120 a b) * TCGen.eval a b TCGen.a = (c2298 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c368 a b)) (p7804 a b)) (p10449 a b)) (p26973 a b)) (p26991 a b)) (p41232 a b)) (p41234 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c368 a b)) (p1090 a b)) (p6333 a b)) (p7102 a b)) (p7098 a b)) (p7288 a b)) rfl
theorem p41237 : (c2298 a b) * TCGen.eval a b TCGen.A = (c8120 a b) := tc_inv a b (p41236 a b)
theorem p41238 : (c6754 a b) * TCGen.eval a b TCGen.B = (c8120 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c368 a b)) (p7804 a b)) (p3237 a b)) (p26970 a b)) (p26991 a b)) (p28926 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c368 a b)) (p958 a b)) (p1276 a b)) (p7102 a b)) (p7345 a b)) (p7343 a b)) (p41237 a b)) rfl
theorem p41239 : (c8120 a b) * TCGen.eval a b TCGen.b = (c6754 a b) := tc_inv a b (p41238 a b)
theorem p41240 : (c3283 a b) * TCGen.eval a b TCGen.a = (c8121 a b) := rfl
theorem p41241 : (c8121 a b) * TCGen.eval a b TCGen.A = (c3283 a b) := tc_inv a b (p41240 a b)
theorem p41242 : (c8121 a b) * TCGen.eval a b TCGen.a = (c8122 a b) := rfl
theorem p41243 : (c8122 a b) * TCGen.eval a b TCGen.A = (c8121 a b) := tc_inv a b (p41242 a b)
theorem p41244 : (c8122 a b) * TCGen.eval a b TCGen.B = (c8123 a b) := rfl
theorem p41245 : (c8123 a b) * TCGen.eval a b TCGen.b = (c8122 a b) := tc_inv a b (p41244 a b)
theorem p41246 : (c8123 a b) * TCGen.eval a b TCGen.a = (c5290 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c368 a b)) (p7804 a b)) (p1178 a b)) (p307 a b)) (p1018 a b)) (p1132 a b)) (p3439 a b)) (p19767 a b)) (p8152 a b)) (p10651 a b)) (p41240 a b)) (p41242 a b)) (p41244 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c368 a b)) (p958 a b)) (p7503 a b)) (p20044 a b)) rfl
theorem p41247 : (c5290 a b) * TCGen.eval a b TCGen.A = (c8123 a b) := tc_inv a b (p41246 a b)
theorem p41248 : (c2450 a b) * TCGen.eval a b TCGen.a = (c470 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c368 a b)) (p7804 a b)) (p1178 a b)) (p306 a b)) (p6039 a b)) (p5976 a b)) (p19640 a b)) (p11412 a b)) (p11388 a b)) (p11399 a b)) (p22127 a b)) (p12381 a b)) (p19932 a b)) (p8056 a b)) (path_step a b (path_step a b (path_nil a b (c368 a b)) (p1090 a b)) (p6333 a b)) rfl
theorem p41249 : (c2450 a b) = (c2241 a b) := tc_col_i a b (p41248 a b) (p7102 a b) rfl
theorem p41250 : (c2241 a b) = (c2450 a b) := tc_sym (p41249 a b)
theorem p41251 : (c2450 a b) = (c2241 a b) := tc_sym (p41250 a b)
theorem p41252 : (c2241 a b) = (c2450 a b) := tc_sym (p41251 a b)
theorem p41253 : (c2242 a b) = (c2449 a b) := tc_col a b (p41252 a b) (p7099 a b) (p8057 a b)
theorem p41254 : (c2449 a b) = (c2242 a b) := tc_sym (p41253 a b)
theorem p41255 : (c2241 a b) = (c2450 a b) := tc_sym (p41251 a b)
theorem p41256 : (c2224 a b) = (c2451 a b) := tc_col a b (p41255 a b) (p7098 a b) (p8058 a b)
theorem p41257 : (c2451 a b) = (c2224 a b) := tc_sym (p41256 a b)
theorem p41258 : (c2242 a b) = (c2449 a b) := tc_sym (p41254 a b)
theorem p41259 : (c2242 a b) * TCGen.eval a b TCGen.A = (c2322 a b) := tc_cong a b (p41258 a b) (p8055 a b) rfl
theorem p41260 : (c2322 a b) * TCGen.eval a b TCGen.a = (c2242 a b) := tc_inv a b (p41259 a b)
theorem p41261 : (c2242 a b) = (c2449 a b) := tc_sym (p41254 a b)
theorem p41262 : (c2242 a b) * TCGen.eval a b TCGen.b = (c2916 a b) := tc_cong a b (p41261 a b) (p18426 a b) rfl
theorem p41263 : (c2916 a b) * TCGen.eval a b TCGen.B = (c2242 a b) := tc_inv a b (p41262 a b)
theorem p41264 : (c2242 a b) = (c2449 a b) := tc_sym (p41254 a b)
theorem p41265 : (c2242 a b) * TCGen.eval a b TCGen.B = (c3743 a b) := tc_cong a b (p41264 a b) (p19931 a b) rfl
theorem p41266 : (c3743 a b) * TCGen.eval a b TCGen.b = (c2242 a b) := tc_inv a b (p41265 a b)
theorem p41267 : (c2224 a b) = (c2451 a b) := tc_sym (p41257 a b)
theorem p41268 : (c2225 a b) = (c2163 a b) := tc_col a b (p41267 a b) (p7057 a b) (p8060 a b)
theorem p41269 : (c2163 a b) = (c2225 a b) := tc_sym (p41268 a b)
theorem p41270 : (c2225 a b) = (c2163 a b) := tc_sym (p41269 a b)
theorem p41271 : (c2163 a b) = (c2225 a b) := tc_sym (p41270 a b)
theorem p41272 : (c2163 a b) * TCGen.eval a b TCGen.A = (c2224 a b) := tc_cong a b (p41271 a b) (p7058 a b) rfl
theorem p41273 : (c2224 a b) * TCGen.eval a b TCGen.a = (c2163 a b) := tc_inv a b (p41272 a b)
theorem p41274 : (c2163 a b) = (c2225 a b) := tc_sym (p41270 a b)
theorem p41275 : (c1133 a b) = (c2226 a b) := tc_col a b (p41274 a b) (p17597 a b) (p7059 a b)
theorem p41276 : (c2226 a b) = (c1133 a b) := tc_sym (p41275 a b)
theorem p41277 : (c1133 a b) = (c2226 a b) := tc_sym (p41276 a b)
theorem p41278 : (c6887 a b) = (c2192 a b) := tc_col a b (p41277 a b) (p27708 a b) (p7061 a b)
theorem p41279 : (c2192 a b) = (c6887 a b) := tc_sym (p41278 a b)
theorem p41280 : (c6887 a b) = (c2192 a b) := tc_sym (p41279 a b)
theorem p41281 : (c1133 a b) = (c2226 a b) := tc_sym (p41276 a b)
theorem p41282 : (c1132 a b) = (c6762 a b) := tc_col a b (p41281 a b) (p3355 a b) (p27275 a b)
theorem p41283 : (c6762 a b) = (c1132 a b) := tc_sym (p41282 a b)
theorem p41284 : (c2192 a b) = (c6887 a b) := tc_sym (p41280 a b)
theorem p41285 : (c2192 a b) * TCGen.eval a b TCGen.A = (c1133 a b) := tc_cong a b (p41284 a b) (p27709 a b) rfl
theorem p41286 : (c1133 a b) * TCGen.eval a b TCGen.a = (c2192 a b) := tc_inv a b (p41285 a b)
theorem p41287 : (c2192 a b) = (c6887 a b) := tc_sym (p41280 a b)
theorem p41288 : (c2192 a b) * TCGen.eval a b TCGen.b = (c6886 a b) := tc_cong a b (p41287 a b) (p27638 a b) rfl
theorem p41289 : (c6886 a b) * TCGen.eval a b TCGen.B = (c2192 a b) := tc_inv a b (p41288 a b)
theorem p41290 : (c2192 a b) = (c6887 a b) := tc_sym (p41280 a b)
theorem p41291 : (c5643 a b) = (c6882 a b) := tc_col a b (p41290 a b) (p22017 a b) (p27639 a b)
theorem p41292 : (c6882 a b) = (c5643 a b) := tc_sym (p41291 a b)
theorem p41293 : (c1132 a b) = (c6762 a b) := tc_sym (p41283 a b)
theorem p41294 : (c1152 a b) = (c6761 a b) := tc_col a b (p41293 a b) (p3398 a b) (p27273 a b)
theorem p41295 : (c6761 a b) = (c1152 a b) := tc_sym (p41294 a b)
theorem p41296 : (c5643 a b) = (c6882 a b) := tc_sym (p41292 a b)
theorem p41297 : (c5642 a b) = (c6869 a b) := tc_col a b (p41296 a b) (p22015 a b) (p27626 a b)
theorem p41298 : (c6869 a b) = (c5642 a b) := tc_sym (p41297 a b)
theorem p41299 : (c5643 a b) = (c6882 a b) := tc_sym (p41292 a b)
theorem p41300 : (c5643 a b) * TCGen.eval a b TCGen.A = (c6925 a b) := tc_cong a b (p41299 a b) (p27769 a b) rfl
theorem p41301 : (c6925 a b) * TCGen.eval a b TCGen.a = (c5643 a b) := tc_inv a b (p41300 a b)
theorem p41302 : (c5643 a b) = (c6882 a b) := tc_sym (p41292 a b)
theorem p41303 : (c5643 a b) * TCGen.eval a b TCGen.B = (c6881 a b) := tc_cong a b (p41302 a b) (p27625 a b) rfl
theorem p41304 : (c6881 a b) * TCGen.eval a b TCGen.b = (c5643 a b) := tc_inv a b (p41303 a b)
theorem p41305 : (c1152 a b) = (c6761 a b) := tc_sym (p41295 a b)
theorem p41306 : (c2194 a b) = (c5033 a b) := tc_col a b (p41305 a b) (p17565 a b) (p27271 a b)
theorem p41307 : (c5033 a b) = (c2194 a b) := tc_sym (p41306 a b)
theorem p41308 : (c5642 a b) = (c6869 a b) := tc_sym (p41298 a b)
theorem p41309 : (c5642 a b) * TCGen.eval a b TCGen.a = (c2018 a b) := tc_cong a b (p41308 a b) (p31380 a b) rfl
theorem p41310 : (c2018 a b) * TCGen.eval a b TCGen.A = (c5642 a b) := tc_inv a b (p41309 a b)
theorem p41311 : (c5642 a b) = (c6869 a b) := tc_sym (p41298 a b)
theorem p41312 : (c5642 a b) * TCGen.eval a b TCGen.b = (c3960 a b) := tc_cong a b (p41311 a b) (p27594 a b) rfl
theorem p41313 : (c3960 a b) * TCGen.eval a b TCGen.B = (c5642 a b) := tc_inv a b (p41312 a b)
theorem p41314 : (c5642 a b) = (c6869 a b) := tc_sym (p41298 a b)
theorem p41315 : (c5577 a b) = (c6868 a b) := tc_col a b (p41314 a b) (p22013 a b) (p27590 a b)
theorem p41316 : (c6868 a b) = (c5577 a b) := tc_sym (p41315 a b)
theorem p41317 : (c2194 a b) = (c5033 a b) := tc_sym (p41307 a b)
theorem p41318 : (c2194 a b) * TCGen.eval a b TCGen.A = (c2211 a b) := tc_cong a b (p41317 a b) (p17154 a b) rfl
theorem p41319 : (c2211 a b) * TCGen.eval a b TCGen.a = (c2194 a b) := tc_inv a b (p41318 a b)
theorem p41320 : (c2194 a b) = (c5033 a b) := tc_sym (p41307 a b)
theorem p41321 : (c1858 a b) = (c5034 a b) := tc_col a b (p41320 a b) (p36897 a b) (p17155 a b)
theorem p41322 : (c5034 a b) = (c1858 a b) := tc_sym (p41321 a b)
theorem p41323 : (c5577 a b) = (c6868 a b) := tc_sym (p41316 a b)
theorem p41324 : (c5576 a b) = (c6947 a b) := tc_col a b (p41323 a b) (p21798 a b) (p27829 a b)
theorem p41325 : (c6947 a b) = (c5576 a b) := tc_sym (p41324 a b)
theorem p41326 : (c5577 a b) = (c6868 a b) := tc_sym (p41316 a b)
theorem p41327 : (c5577 a b) * TCGen.eval a b TCGen.B = (c3961 a b) := tc_cong a b (p41326 a b) (p27588 a b) rfl
theorem p41328 : (c3961 a b) * TCGen.eval a b TCGen.b = (c5577 a b) := tc_inv a b (p41327 a b)
theorem p41329 : (c1858 a b) = (c5034 a b) := tc_sym (p41322 a b)
theorem p41330 : (c1858 a b) * TCGen.eval a b TCGen.a = (c5035 a b) := tc_cong a b (p41329 a b) (p17157 a b) rfl
theorem p41331 : (c5035 a b) * TCGen.eval a b TCGen.A = (c1858 a b) := tc_inv a b (p41330 a b)
theorem p41332 : (c5576 a b) = (c6947 a b) := tc_sym (p41325 a b)
theorem p41333 : (c7135 a b) = (c6946 a b) := tc_col a b (p41332 a b) (p29690 a b) (p27827 a b)
theorem p41334 : (c6946 a b) = (c7135 a b) := tc_sym (p41333 a b)
theorem p41335 : (c7135 a b) = (c6946 a b) := tc_sym (p41334 a b)
theorem p41336 : (c6946 a b) = (c7135 a b) := tc_sym (p41335 a b)
theorem p41337 : (c6946 a b) * TCGen.eval a b TCGen.a = (c7930 a b) := tc_cong a b (p41336 a b) (p38099 a b) rfl
theorem p41338 : (c7930 a b) * TCGen.eval a b TCGen.A = (c6946 a b) := tc_inv a b (p41337 a b)
theorem p41339 : (c6946 a b) = (c7135 a b) := tc_sym (p41335 a b)
theorem p41340 : (c6945 a b) = (c6634 a b) := tc_col a b (p41339 a b) (p27825 a b) (p38004 a b)
theorem p41341 : (c6634 a b) = (c6945 a b) := tc_sym (p41340 a b)
theorem p41342 : (c6945 a b) = (c6634 a b) := tc_sym (p41341 a b)
theorem p41343 : (c6946 a b) = (c7135 a b) := tc_sym (p41335 a b)
theorem p41344 : (c6946 a b) * TCGen.eval a b TCGen.b = (c3167 a b) := tc_cong a b (p41343 a b) (p29684 a b) rfl
theorem p41345 : (c3167 a b) * TCGen.eval a b TCGen.B = (c6946 a b) := tc_inv a b (p41344 a b)
theorem p41346 : (c6946 a b) = (c7135 a b) := tc_sym (p41335 a b)
theorem p41347 : (c6946 a b) * TCGen.eval a b TCGen.B = (c5576 a b) := tc_cong a b (p41346 a b) (p29689 a b) rfl
theorem p41348 : (c5576 a b) * TCGen.eval a b TCGen.b = (c6946 a b) := tc_inv a b (p41347 a b)
theorem p41349 : (c6634 a b) = (c6945 a b) := tc_sym (p41342 a b)
theorem p41350 : (c6634 a b) * TCGen.eval a b TCGen.a = (c6946 a b) := tc_cong a b (p41349 a b) (p27824 a b) rfl
theorem p41351 : (c6946 a b) * TCGen.eval a b TCGen.A = (c6634 a b) := tc_inv a b (p41350 a b)
theorem p41352 : (c6634 a b) = (c6945 a b) := tc_sym (p41342 a b)
theorem p41353 : (c6633 a b) = (c6944 a b) := tc_col a b (p41352 a b) (p26533 a b) (p27823 a b)
theorem p41354 : (c6944 a b) = (c6633 a b) := tc_sym (p41353 a b)
theorem p41355 : (c6633 a b) = (c6944 a b) := tc_sym (p41354 a b)
theorem p41356 : (c6632 a b) = (c6943 a b) := tc_col a b (p41355 a b) (p26531 a b) (p27821 a b)
theorem p41357 : (c6943 a b) = (c6632 a b) := tc_sym (p41356 a b)
theorem p41358 : (c6632 a b) = (c6943 a b) := tc_sym (p41357 a b)
theorem p41359 : (c6632 a b) * TCGen.eval a b TCGen.b = (c6942 a b) := tc_cong a b (p41358 a b) (p27819 a b) rfl
theorem p41361 : (c4761 a b) * TCGen.eval a b TCGen.B = (c8124 a b) := rfl
theorem p41363 : (c8124 a b) * TCGen.eval a b TCGen.a = (c8125 a b) := rfl
theorem p41364 : (c8125 a b) * TCGen.eval a b TCGen.A = (c8124 a b) := tc_inv a b (p41363 a b)
theorem p41365 : (c8125 a b) * TCGen.eval a b TCGen.b = (c8126 a b) := rfl
theorem p41366 : (c8126 a b) * TCGen.eval a b TCGen.B = (c8125 a b) := tc_inv a b (p41365 a b)
theorem p41367 : (c8126 a b) * TCGen.eval a b TCGen.a = (c8127 a b) := rfl
theorem p41368 : (c8127 a b) * TCGen.eval a b TCGen.A = (c8126 a b) := tc_inv a b (p41367 a b)
theorem p41369 : (c8127 a b) * TCGen.eval a b TCGen.B = (c5133 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c368 a b)) (p7804 a b)) (p10449 a b)) (p21323 a b)) (p2148 a b)) (p1755 a b)) (p16316 a b)) (p16349 a b)) (p41361 a b)) (p41363 a b)) (p41365 a b)) (p41367 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c368 a b)) (p958 a b)) (p7503 a b)) (p7501 a b)) (p17507 a b)) rfl
theorem p41370 : (c5133 a b) * TCGen.eval a b TCGen.b = (c8127 a b) := tc_inv a b (p41369 a b)
theorem p41371 : (c6592 a b) * TCGen.eval a b TCGen.a = (c369 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p960 a b)) (p19879 a b)) (p36497 a b)) (path_nil a b (c369 a b)) rfl
theorem p41372 : (c6592 a b) = (c2330 a b) := tc_col_i a b (p41371 a b) (p7503 a b) rfl
theorem p41373 : (c2330 a b) = (c6592 a b) := tc_sym (p41372 a b)
theorem p41374 : (c6592 a b) = (c2330 a b) := tc_sym (p41373 a b)
theorem p41375 : (c2330 a b) = (c6592 a b) := tc_sym (p41374 a b)
theorem p41376 : (c5290 a b) = (c5274 a b) := tc_col a b (p41375 a b) (p20044 a b) (p36498 a b)
theorem p41377 : (c5274 a b) = (c5290 a b) := tc_sym (p41376 a b)
theorem p41378 : (c5290 a b) = (c5274 a b) := tc_sym (p41377 a b)
theorem p41379 : (c2330 a b) = (c6592 a b) := tc_sym (p41374 a b)
theorem p41380 : (c2331 a b) = (c6593 a b) := tc_col a b (p41379 a b) (p7507 a b) (p26396 a b)
theorem p41381 : (c6593 a b) = (c2331 a b) := tc_sym (p41380 a b)
theorem p41382 : (c5274 a b) = (c5290 a b) := tc_sym (p41378 a b)
theorem p41383 : (c5274 a b) * TCGen.eval a b TCGen.a = (c2330 a b) := tc_cong a b (p41382 a b) (p20045 a b) rfl
theorem p41384 : (c2330 a b) * TCGen.eval a b TCGen.A = (c5274 a b) := tc_inv a b (p41383 a b)
theorem p41385 : (c5274 a b) = (c5290 a b) := tc_sym (p41378 a b)
theorem p41386 : (c370 a b) = (c8123 a b) := tc_col a b (p41385 a b) (p19880 a b) (p41247 a b)
theorem p41387 : (c8123 a b) = (c370 a b) := tc_sym (p41386 a b)
theorem p41388 : (c5274 a b) = (c5290 a b) := tc_sym (p41378 a b)
theorem p41389 : (c5275 a b) = (c5872 a b) := tc_col a b (p41388 a b) (p19881 a b) (p41231 a b)
theorem p41390 : (c5872 a b) = (c5275 a b) := tc_sym (p41389 a b)
theorem p41391 : (c2331 a b) = (c6593 a b) := tc_sym (p41381 a b)
theorem p41392 : (c5291 a b) = (c6594 a b) := tc_col a b (p41391 a b) (p20052 a b) (p26398 a b)
theorem p41393 : (c6594 a b) = (c5291 a b) := tc_sym (p41392 a b)
theorem p41394 : (c370 a b) = (c8123 a b) := tc_sym (p41387 a b)
theorem p41395 : (c3312 a b) = (c8122 a b) := tc_col a b (p41394 a b) (p19912 a b) (p41245 a b)
theorem p41396 : (c8122 a b) = (c3312 a b) := tc_sym (p41395 a b)
theorem p41397 : (c5275 a b) = (c5872 a b) := tc_sym (p41390 a b)
theorem p41398 : (c6610 a b) = (c1926 a b) := tc_col a b (p41397 a b) (p36564 a b) (p37080 a b)
theorem p41399 : (c1926 a b) = (c6610 a b) := tc_sym (p41398 a b)
theorem p41400 : (c6610 a b) = (c1926 a b) := tc_sym (p41399 a b)
theorem p41401 : (c5275 a b) = (c5872 a b) := tc_sym (p41390 a b)
theorem p41402 : (c6699 a b) = (c5873 a b) := tc_col a b (p41401 a b) (p36567 a b) (p23470 a b)
theorem p41403 : (c5873 a b) = (c6699 a b) := tc_sym (p41402 a b)
theorem p41404 : (c6699 a b) = (c5873 a b) := tc_sym (p41403 a b)
theorem p41405 : (c5291 a b) = (c6594 a b) := tc_sym (p41393 a b)
theorem p41406 : (c5291 a b) * TCGen.eval a b TCGen.a = (c5287 a b) := tc_cong a b (p41405 a b) (p38025 a b) rfl
theorem p41407 : (c5287 a b) * TCGen.eval a b TCGen.A = (c5291 a b) := tc_inv a b (p41406 a b)
theorem p41408 : (c3312 a b) = (c8122 a b) := tc_sym (p41396 a b)
theorem p41409 : (c5283 a b) = (c8121 a b) := tc_col a b (p41408 a b) (p19908 a b) (p41243 a b)
theorem p41410 : (c8121 a b) = (c5283 a b) := tc_sym (p41409 a b)
theorem p41411 : (c1926 a b) = (c6610 a b) := tc_sym (p41400 a b)
theorem p41412 : (c1926 a b) * TCGen.eval a b TCGen.a = (c5275 a b) := tc_cong a b (p41411 a b) (p36565 a b) rfl
theorem p41413 : (c5275 a b) * TCGen.eval a b TCGen.A = (c1926 a b) := tc_inv a b (p41412 a b)
theorem p41414 : (c5873 a b) = (c6699 a b) := tc_sym (p41404 a b)
theorem p41415 : (c5873 a b) * TCGen.eval a b TCGen.b = (c6678 a b) := tc_cong a b (p41414 a b) (p26716 a b) rfl
theorem p41416 : (c6678 a b) * TCGen.eval a b TCGen.B = (c5873 a b) := tc_inv a b (p41415 a b)
theorem p41417 : (c5873 a b) = (c6699 a b) := tc_sym (p41404 a b)
theorem p41418 : (c5873 a b) * TCGen.eval a b TCGen.B = (c5275 a b) := tc_cong a b (p41417 a b) (p36568 a b) rfl
theorem p41419 : (c5275 a b) * TCGen.eval a b TCGen.b = (c5873 a b) := tc_inv a b (p41418 a b)
theorem p41420 : (c5283 a b) = (c8121 a b) := tc_sym (p41410 a b)
theorem p41421 : (c5283 a b) * TCGen.eval a b TCGen.A = (c3283 a b) := tc_cong a b (p41420 a b) (p41241 a b) rfl
theorem p41422 : (c3283 a b) * TCGen.eval a b TCGen.a = (c5283 a b) := tc_inv a b (p41421 a b)
theorem p41423 : (c6679 a b) * TCGen.eval a b TCGen.a = (c8128 a b) := rfl
theorem p41424 : (c8128 a b) * TCGen.eval a b TCGen.A = (c6679 a b) := tc_inv a b (p41423 a b)
theorem p41425 : (c8128 a b) * TCGen.eval a b TCGen.B = (c4064 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p960 a b)) (p19879 a b)) (p36503 a b)) (p26667 a b)) (p41423 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p1276 a b)) (p7102 a b)) (p7099 a b)) (p41262 a b)) (p19920 a b)) (p13857 a b)) rfl
theorem p41427 : (c6695 a b) * TCGen.eval a b TCGen.a = (c2344 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p960 a b)) (p19912 a b)) (p10726 a b)) (p36579 a b)) (p26703 a b)) (p26705 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p959 a b)) (p1090 a b)) (p7822 a b)) (p7830 a b)) (p7547 a b)) rfl
theorem p41428 : (c6695 a b) = (c2343 a b) := tc_col_i a b (p41427 a b) (p7545 a b) rfl
theorem p41429 : (c2343 a b) = (c6695 a b) := tc_sym (p41428 a b)
theorem p41430 : (c6695 a b) = (c2343 a b) := tc_sym (p41429 a b)
theorem p41431 : (c2343 a b) = (c6695 a b) := tc_sym (p41430 a b)
theorem p41432 : (c2343 a b) * TCGen.eval a b TCGen.b = (c6696 a b) := tc_cong a b (p41431 a b) (p26707 a b) rfl
theorem p41433 : (c6696 a b) * TCGen.eval a b TCGen.B = (c2343 a b) := tc_inv a b (p41432 a b)
theorem p41434 : (c2343 a b) = (c6695 a b) := tc_sym (p41430 a b)
theorem p41435 : (c2343 a b) * TCGen.eval a b TCGen.B = (c6694 a b) := tc_cong a b (p41434 a b) (p26706 a b) rfl
theorem p41436 : (c6694 a b) * TCGen.eval a b TCGen.b = (c2343 a b) := tc_inv a b (p41435 a b)
theorem p41437 : (c6704 a b) * TCGen.eval a b TCGen.a = (c2344 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p960 a b)) (p962 a b)) (p29253 a b)) (p36579 a b)) (p21838 a b)) (p26727 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p1276 a b)) (p6332 a b)) (p7822 a b)) (p7827 a b)) (p21878 a b)) rfl
theorem p41438 : (c6704 a b) = (c2343 a b) := tc_col_i a b (p41437 a b) (p7545 a b) rfl
theorem p41439 : (c2343 a b) = (c6704 a b) := tc_sym (p41438 a b)
theorem p41440 : (c6704 a b) = (c2343 a b) := tc_sym (p41439 a b)
theorem p41441 : (c2343 a b) = (c6704 a b) := tc_sym (p41440 a b)
theorem p41442 : (c6696 a b) = (c5588 a b) := tc_col a b (p41441 a b) (p41432 a b) (p26728 a b)
theorem p41443 : (c5588 a b) = (c6696 a b) := tc_sym (p41442 a b)
theorem p41444 : (c6696 a b) = (c5588 a b) := tc_sym (p41443 a b)
theorem p41445 : (c5588 a b) = (c6696 a b) := tc_sym (p41444 a b)
theorem p41446 : (c5059 a b) = (c6697 a b) := tc_col a b (p41445 a b) (p26775 a b) (p26709 a b)
theorem p41447 : (c6697 a b) = (c5059 a b) := tc_sym (p41446 a b)
theorem p41448 : (c5588 a b) = (c6696 a b) := tc_sym (p41444 a b)
theorem p41449 : (c5588 a b) * TCGen.eval a b TCGen.B = (c2343 a b) := tc_cong a b (p41448 a b) (p41433 a b) rfl
theorem p41450 : (c2343 a b) * TCGen.eval a b TCGen.b = (c5588 a b) := tc_inv a b (p41449 a b)
theorem p41451 : (c5059 a b) = (c6697 a b) := tc_sym (p41447 a b)
theorem p41452 : (c6310 a b) = (c6698 a b) := tc_col a b (p41451 a b) (p27179 a b) (p26711 a b)
theorem p41453 : (c6698 a b) = (c6310 a b) := tc_sym (p41452 a b)
theorem p41457 : (c6310 a b) = (c6698 a b) := tc_sym (p41453 a b)
theorem p41458 : (c6310 a b) * TCGen.eval a b TCGen.b = (c6637 a b) := tc_cong a b (p41457 a b) (p26713 a b) rfl
theorem p41459 : (c6637 a b) * TCGen.eval a b TCGen.B = (c6310 a b) := tc_inv a b (p41458 a b)
theorem p41466 : (c5874 a b) * TCGen.eval a b TCGen.a = (c8129 a b) := rfl
theorem p41467 : (c8129 a b) * TCGen.eval a b TCGen.A = (c5874 a b) := tc_inv a b (p41466 a b)
theorem p41468 : (c8129 a b) * TCGen.eval a b TCGen.b = (c8130 a b) := rfl
theorem p41469 : (c8130 a b) * TCGen.eval a b TCGen.B = (c8129 a b) := tc_inv a b (p41468 a b)
theorem p41470 : (c8130 a b) * TCGen.eval a b TCGen.b = (c8131 a b) := rfl
theorem p41472 : (c8131 a b) * TCGen.eval a b TCGen.a = (c2444 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p960 a b)) (p19879 a b)) (p19881 a b)) (p41419 a b)) (p23472 a b)) (p41466 a b)) (p41468 a b)) (p41470 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p959 a b)) (p1090 a b)) (p7822 a b)) (p1370 a b)) (p2505 a b)) (p8007 a b)) (p7994 a b)) rfl
theorem p41473 : (c2444 a b) * TCGen.eval a b TCGen.A = (c8131 a b) := tc_inv a b (p41472 a b)
theorem p41474 : (c6678 a b) * TCGen.eval a b TCGen.A = (c8132 a b) := rfl
theorem p41475 : (c8132 a b) * TCGen.eval a b TCGen.a = (c6678 a b) := tc_inv a b (p41474 a b)
theorem p41476 : (c6679 a b) * TCGen.eval a b TCGen.B = (c8133 a b) := rfl
theorem p41477 : (c8133 a b) * TCGen.eval a b TCGen.b = (c6679 a b) := tc_inv a b (p41476 a b)
theorem p41478 : (c8133 a b) * TCGen.eval a b TCGen.A = (c8134 a b) := rfl
theorem p41479 : (c8134 a b) * TCGen.eval a b TCGen.a = (c8133 a b) := tc_inv a b (p41478 a b)
theorem p41480 : (c8133 a b) * TCGen.eval a b TCGen.a = (c8135 a b) := rfl
theorem p41481 : (c8135 a b) * TCGen.eval a b TCGen.A = (c8133 a b) := tc_inv a b (p41480 a b)
theorem p41482 : (c8135 a b) * TCGen.eval a b TCGen.B = (c5283 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p960 a b)) (p19879 a b)) (p36503 a b)) (p41474 a b)) (p41475 a b)) (p26667 a b)) (p41476 a b)) (p41478 a b)) (p41479 a b)) (p41480 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p960 a b)) (p19912 a b)) (p19908 a b)) (p41421 a b)) (p41422 a b)) rfl
theorem p41483 : (c5283 a b) * TCGen.eval a b TCGen.b = (c8135 a b) := tc_inv a b (p41482 a b)
theorem p41484 : (c8129 a b) * TCGen.eval a b TCGen.B = (c8136 a b) := rfl
theorem p41485 : (c8136 a b) * TCGen.eval a b TCGen.b = (c8129 a b) := tc_inv a b (p41484 a b)
theorem p41486 : (c8136 a b) * TCGen.eval a b TCGen.B = (c8131 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p960 a b)) (p19879 a b)) (p36503 a b)) (p41416 a b)) (p23472 a b)) (p41466 a b)) (p41484 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p1276 a b)) (p6332 a b)) (p7822 a b)) (p1370 a b)) (p3476 a b)) (p7159 a b)) (p7994 a b)) (p41473 a b)) rfl
theorem p41487 : (c8131 a b) * TCGen.eval a b TCGen.b = (c8136 a b) := tc_inv a b (p41486 a b)
theorem p41488 : (c7181 a b) * TCGen.eval a b TCGen.a = (c8137 a b) := rfl
theorem p41489 : (c8137 a b) * TCGen.eval a b TCGen.A = (c7181 a b) := tc_inv a b (p41488 a b)
theorem p41490 : (c8137 a b) * TCGen.eval a b TCGen.B = (c7919 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p960 a b)) (p19912 a b)) (p10727 a b)) (p8150 a b)) (p36646 a b)) (p30474 a b)) (p41488 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p1276 a b)) (p7102 a b)) (p7098 a b)) (p7056 a b)) (p6484 a b)) (p7210 a b)) (p12460 a b)) (p37928 a b)) rfl
theorem p41491 : (c7919 a b) * TCGen.eval a b TCGen.b = (c8137 a b) := tc_inv a b (p41490 a b)
theorem p41492 : (c8135 a b) * TCGen.eval a b TCGen.a = (c3380 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p960 a b)) (p19912 a b)) (p19908 a b)) (p41483 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p959 a b)) (p7804 a b)) (p3237 a b)) (p3092 a b)) (p18752 a b)) (p26918 a b)) (p40556 a b)) (p7950 a b)) (p11144 a b)) (p10904 a b)) (p11141 a b)) rfl
theorem p41493 : (c8135 a b) = (c5999 a b) := tc_col_i a b (p41492 a b) (p40442 a b) rfl
theorem p41494 : (c5999 a b) = (c8135 a b) := tc_sym (p41493 a b)
theorem p41495 : (c8135 a b) = (c5999 a b) := tc_sym (p41494 a b)
theorem p41496 : (c5999 a b) = (c8135 a b) := tc_sym (p41495 a b)
theorem p41497 : (c5999 a b) * TCGen.eval a b TCGen.A = (c8133 a b) := tc_cong a b (p41496 a b) (p41481 a b) rfl
theorem p41498 : (c8133 a b) * TCGen.eval a b TCGen.a = (c5999 a b) := tc_inv a b (p41497 a b)
theorem p41499 : (c5999 a b) = (c8135 a b) := tc_sym (p41495 a b)
theorem p41500 : (c5998 a b) = (c5283 a b) := tc_col a b (p41499 a b) (p24066 a b) (p41482 a b)
theorem p41501 : (c5283 a b) = (c5998 a b) := tc_sym (p41500 a b)
theorem p41502 : (c5998 a b) = (c5283 a b) := tc_sym (p41501 a b)
theorem p41503 : (c5283 a b) = (c5998 a b) := tc_sym (p41502 a b)
theorem p41504 : (c3283 a b) = (c4540 a b) := tc_col a b (p41503 a b) (p41421 a b) (p24064 a b)
theorem p41505 : (c4540 a b) = (c3283 a b) := tc_sym (p41504 a b)
theorem p41506 : (c5283 a b) = (c5998 a b) := tc_sym (p41502 a b)
theorem p41507 : (c5283 a b) * TCGen.eval a b TCGen.b = (c5999 a b) := tc_cong a b (p41506 a b) (p24065 a b) rfl
theorem p41508 : (c5999 a b) * TCGen.eval a b TCGen.B = (c5283 a b) := tc_inv a b (p41507 a b)
theorem p41509 : (c3283 a b) = (c4540 a b) := tc_sym (p41505 a b)
theorem p41510 : (c3284 a b) = (c4114 a b) := tc_col a b (p41509 a b) (p10653 a b) (p15632 a b)
theorem p41511 : (c4114 a b) = (c3284 a b) := tc_sym (p41510 a b)
theorem p41512 : (c3283 a b) = (c4540 a b) := tc_sym (p41505 a b)
theorem p41513 : (c5273 a b) = (c4541 a b) := tc_col a b (p41512 a b) (p19849 a b) (p15471 a b)
theorem p41514 : (c4541 a b) = (c5273 a b) := tc_sym (p41513 a b)
theorem p41515 : (c5273 a b) = (c4541 a b) := tc_sym (p41514 a b)
theorem p41516 : (c3284 a b) = (c4114 a b) := tc_sym (p41511 a b)
theorem p41517 : (c3285 a b) = (c2554 a b) := tc_col a b (p41516 a b) (p10655 a b) (p14024 a b)
theorem p41518 : (c2554 a b) = (c3285 a b) := tc_sym (p41517 a b)
theorem p41519 : (c3285 a b) = (c2554 a b) := tc_sym (p41518 a b)
theorem p41520 : (c3284 a b) = (c4114 a b) := tc_sym (p41511 a b)
theorem p41521 : (c6615 a b) = (c4115 a b) := tc_col a b (p41520 a b) (p36716 a b) (p14025 a b)
theorem p41522 : (c4115 a b) = (c6615 a b) := tc_sym (p41521 a b)
theorem p41523 : (c6615 a b) = (c4115 a b) := tc_sym (p41522 a b)
theorem p41524 : (c4541 a b) = (c5273 a b) := tc_sym (p41515 a b)
theorem p41525 : (c4541 a b) * TCGen.eval a b TCGen.A = (c5272 a b) := tc_cong a b (p41524 a b) (p19847 a b) rfl
theorem p41526 : (c5272 a b) * TCGen.eval a b TCGen.a = (c4541 a b) := tc_inv a b (p41525 a b)
theorem p41527 : (c4541 a b) = (c5273 a b) := tc_sym (p41515 a b)
theorem p41528 : (c4541 a b) * TCGen.eval a b TCGen.b = (c3283 a b) := tc_cong a b (p41527 a b) (p19848 a b) rfl
theorem p41529 : (c3283 a b) * TCGen.eval a b TCGen.B = (c4541 a b) := tc_inv a b (p41528 a b)
theorem p41530 : (c4541 a b) = (c5273 a b) := tc_sym (p41515 a b)
theorem p41531 : (c4541 a b) * TCGen.eval a b TCGen.B = (c6099 a b) := tc_cong a b (p41530 a b) (p40282 a b) rfl
theorem p41533 : (c2554 a b) = (c3285 a b) := tc_sym (p41519 a b)
theorem p41534 : (c2554 a b) * TCGen.eval a b TCGen.a = (c3284 a b) := tc_cong a b (p41533 a b) (p10656 a b) rfl
theorem p41535 : (c3284 a b) * TCGen.eval a b TCGen.A = (c2554 a b) := tc_inv a b (p41534 a b)
theorem p41536 : (c2554 a b) = (c3285 a b) := tc_sym (p41519 a b)
theorem p41537 : (c468 a b) = (c3286 a b) := tc_col a b (p41536 a b) (p8372 a b) (p10657 a b)
theorem p41538 : (c3286 a b) = (c468 a b) := tc_sym (p41537 a b)
theorem p41539 : (c4115 a b) = (c6615 a b) := tc_sym (p41523 a b)
theorem p41540 : (c4116 a b) = (c6616 a b) := tc_col a b (p41539 a b) (p14027 a b) (p26482 a b)
theorem p41541 : (c6616 a b) = (c4116 a b) := tc_sym (p41540 a b)
theorem p41542 : (c4115 a b) = (c6615 a b) := tc_sym (p41523 a b)
theorem p41543 : (c4115 a b) * TCGen.eval a b TCGen.B = (c3284 a b) := tc_cong a b (p41542 a b) (p36717 a b) rfl
theorem p41544 : (c3284 a b) * TCGen.eval a b TCGen.b = (c4115 a b) := tc_inv a b (p41543 a b)
theorem p41545 : (c468 a b) = (c3286 a b) := tc_sym (p41538 a b)
theorem p41546 : (c467 a b) = (c3287 a b) := tc_col a b (p41545 a b) (p1271 a b) (p10659 a b)
theorem p41547 : (c3287 a b) = (c467 a b) := tc_sym (p41546 a b)
theorem p41548 : (c4116 a b) = (c6616 a b) := tc_sym (p41541 a b)
theorem p41549 : (c4116 a b) * TCGen.eval a b TCGen.a = (c6182 a b) := tc_cong a b (p41548 a b) (p41180 a b) rfl
theorem p41550 : (c6182 a b) * TCGen.eval a b TCGen.A = (c4116 a b) := tc_inv a b (p41549 a b)
theorem p41551 : (c467 a b) = (c3287 a b) := tc_sym (p41547 a b)
theorem p41552 : (c691 a b) = (c3288 a b) := tc_col a b (p41551 a b) (p17792 a b) (p10661 a b)
theorem p41553 : (c3288 a b) = (c691 a b) := tc_sym (p41552 a b)
theorem p41554 : (c691 a b) = (c3288 a b) := tc_sym (p41553 a b)
theorem p41555 : (c692 a b) = (c3289 a b) := tc_col a b (p41554 a b) (p2071 a b) (p10663 a b)
theorem p41556 : (c3289 a b) = (c692 a b) := tc_sym (p41555 a b)
theorem p41557 : (c692 a b) = (c3289 a b) := tc_sym (p41556 a b)
theorem p41558 : (c1990 a b) = (c3290 a b) := tc_col a b (p41557 a b) (p6173 a b) (p10665 a b)
theorem p41559 : (c3290 a b) = (c1990 a b) := tc_sym (p41558 a b)
theorem p41560 : (c1990 a b) = (c3290 a b) := tc_sym (p41559 a b)
theorem p41561 : (c1989 a b) = (c3211 a b) := tc_col a b (p41560 a b) (p6171 a b) (p10667 a b)
theorem p41562 : (c3211 a b) = (c1989 a b) := tc_sym (p41561 a b)
theorem p41563 : (c1989 a b) = (c3211 a b) := tc_sym (p41562 a b)
theorem p41564 : (c1989 a b) * TCGen.eval a b TCGen.a = (c3212 a b) := tc_cong a b (p41563 a b) (p10475 a b) rfl
theorem p41565 : (c3212 a b) * TCGen.eval a b TCGen.A = (c1989 a b) := tc_inv a b (p41564 a b)
theorem p41566 : (c1989 a b) = (c3211 a b) := tc_sym (p41562 a b)
theorem p41567 : (c1989 a b) * TCGen.eval a b TCGen.b = (c456 a b) := tc_cong a b (p41566 a b) (p10474 a b) rfl
theorem p41568 : (c456 a b) * TCGen.eval a b TCGen.B = (c1989 a b) := tc_inv a b (p41567 a b)
theorem p41569 : (c1989 a b) = (c3211 a b) := tc_sym (p41562 a b)
theorem p41570 : (c1988 a b) = (c3235 a b) := tc_col a b (p41569 a b) (p6169 a b) (p10529 a b)
theorem p41571 : (c3235 a b) = (c1988 a b) := tc_sym (p41570 a b)
theorem p41572 : (c1988 a b) = (c3235 a b) := tc_sym (p41571 a b)
theorem p41573 : (c1988 a b) * TCGen.eval a b TCGen.B = (c3236 a b) := tc_cong a b (p41572 a b) (p10531 a b) rfl
theorem p41574 : (c3236 a b) * TCGen.eval a b TCGen.b = (c1988 a b) := tc_inv a b (p41573 a b)
theorem p41575 : (c5283 a b) * TCGen.eval a b TCGen.B = (c8138 a b) := rfl
theorem p41576 : (c8138 a b) * TCGen.eval a b TCGen.b = (c5283 a b) := tc_inv a b (p41575 a b)
theorem p41577 : (c8138 a b) * TCGen.eval a b TCGen.a = (c8139 a b) := rfl
theorem p41578 : (c8139 a b) * TCGen.eval a b TCGen.A = (c8138 a b) := tc_inv a b (p41577 a b)
theorem p41579 : (c8139 a b) * TCGen.eval a b TCGen.b = (c8140 a b) := rfl
theorem p41581 : (c8140 a b) * TCGen.eval a b TCGen.A = (c8141 a b) := rfl
theorem p41583 : (c8141 a b) * TCGen.eval a b TCGen.B = (c8142 a b) := rfl
theorem p41585 : (c8142 a b) * TCGen.eval a b TCGen.a = (c8143 a b) := rfl
theorem p41587 : (c8143 a b) * TCGen.eval a b TCGen.b = (c8144 a b) := rfl
theorem p41589 : (c8144 a b) * TCGen.eval a b TCGen.A = (c8145 a b) := rfl
theorem p41591 : (c8145 a b) * TCGen.eval a b TCGen.B = (c2424 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p960 a b)) (p19912 a b)) (p19908 a b)) (p41575 a b)) (p41577 a b)) (p41579 a b)) (p41581 a b)) (p41583 a b)) (p41585 a b)) (p41587 a b)) (p41589 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c369 a b)) (p1276 a b)) (p7346 a b)) (p7946 a b)) (p7944 a b)) rfl
theorem p41593 : (c5873 a b) * TCGen.eval a b TCGen.A = (c8146 a b) := rfl
theorem p41594 : (c8146 a b) * TCGen.eval a b TCGen.a = (c5873 a b) := tc_inv a b (p41593 a b)
theorem p41596 : (c5874 a b) * TCGen.eval a b TCGen.b = (c8147 a b) := rfl
theorem p41597 : (c8147 a b) * TCGen.eval a b TCGen.B = (c5874 a b) := tc_inv a b (p41596 a b)
theorem p41598 : (c8147 a b) * TCGen.eval a b TCGen.b = (c7376 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p19879 a b)) (p19881 a b)) (p41419 a b)) (p23472 a b)) (p41596 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p962 a b)) (p29253 a b)) (p10724 a b)) (p10722 a b)) (p31652 a b)) (p32580 a b)) rfl
theorem p41599 : (c7376 a b) * TCGen.eval a b TCGen.B = (c8147 a b) := tc_inv a b (p41598 a b)
theorem p41600 : (c7312 a b) * TCGen.eval a b TCGen.B = (c7303 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p19879 a b)) (p36503 a b)) (p41416 a b)) (p23472 a b)) (p23474 a b)) (p39405 a b)) (p31849 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p19912 a b)) (p10726 a b)) (p10724 a b)) (p31791 a b)) rfl
theorem p41601 : (c7312 a b) = (c7284 a b) := tc_col_i a b (p41600 a b) (p31793 a b) rfl
theorem p41602 : (c7284 a b) = (c7312 a b) := tc_sym (p41601 a b)
theorem p41603 : (c7312 a b) = (c7284 a b) := tc_sym (p41602 a b)
theorem p41604 : (c7284 a b) = (c7312 a b) := tc_sym (p41603 a b)
theorem p41605 : (c7376 a b) = (c7311 a b) := tc_col a b (p41604 a b) (p32580 a b) (p31850 a b)
theorem p41606 : (c7311 a b) = (c7376 a b) := tc_sym (p41605 a b)
theorem p41607 : (c7376 a b) = (c7311 a b) := tc_sym (p41606 a b)
theorem p41608 : (c7284 a b) = (c7312 a b) := tc_sym (p41603 a b)
theorem p41609 : (c3309 a b) = (c7313 a b) := tc_col a b (p41608 a b) (p31653 a b) (p31851 a b)
theorem p41610 : (c7313 a b) = (c3309 a b) := tc_sym (p41609 a b)
theorem p41611 : (c7311 a b) = (c7376 a b) := tc_sym (p41607 a b)
theorem p41612 : (c7311 a b) * TCGen.eval a b TCGen.a = (c7284 a b) := tc_cong a b (p41611 a b) (p32579 a b) rfl
theorem p41613 : (c7284 a b) * TCGen.eval a b TCGen.A = (c7311 a b) := tc_inv a b (p41612 a b)
theorem p41614 : (c7311 a b) = (c7376 a b) := tc_sym (p41607 a b)
theorem p41615 : (c5875 a b) = (c7375 a b) := tc_col a b (p41614 a b) (p39406 a b) (p32578 a b)
theorem p41616 : (c7375 a b) = (c5875 a b) := tc_sym (p41615 a b)
theorem p41617 : (c7311 a b) = (c7376 a b) := tc_sym (p41607 a b)
theorem p41618 : (c7311 a b) * TCGen.eval a b TCGen.B = (c8147 a b) := tc_cong a b (p41617 a b) (p41599 a b) rfl
theorem p41619 : (c8147 a b) * TCGen.eval a b TCGen.b = (c7311 a b) := tc_inv a b (p41618 a b)
theorem p41620 : (c3309 a b) = (c7313 a b) := tc_sym (p41610 a b)
theorem p41621 : (c6725 a b) = (c3215 a b) := tc_col a b (p41620 a b) (p36817 a b) (p40566 a b)
theorem p41622 : (c3215 a b) = (c6725 a b) := tc_sym (p41621 a b)
theorem p41623 : (c6725 a b) = (c3215 a b) := tc_sym (p41622 a b)
theorem p41624 : (c5875 a b) = (c7375 a b) := tc_sym (p41616 a b)
theorem p41625 : (c5875 a b) * TCGen.eval a b TCGen.A = (c1314 a b) := tc_cong a b (p41624 a b) (p32576 a b) rfl
theorem p41626 : (c1314 a b) * TCGen.eval a b TCGen.a = (c5875 a b) := tc_inv a b (p41625 a b)
theorem p41627 : (c3215 a b) = (c6725 a b) := tc_sym (p41623 a b)
theorem p41628 : (c3215 a b) * TCGen.eval a b TCGen.A = (c3309 a b) := tc_cong a b (p41627 a b) (p36816 a b) rfl
theorem p41629 : (c3309 a b) * TCGen.eval a b TCGen.a = (c3215 a b) := tc_inv a b (p41628 a b)
theorem p41630 : (c3215 a b) = (c6725 a b) := tc_sym (p41623 a b)
theorem p41631 : (c3214 a b) = (c2215 a b) := tc_col a b (p41630 a b) (p10482 a b) (p38029 a b)
theorem p41632 : (c2215 a b) = (c3214 a b) := tc_sym (p41631 a b)
theorem p41633 : (c3214 a b) = (c2215 a b) := tc_sym (p41632 a b)
theorem p41634 : (c3215 a b) = (c6725 a b) := tc_sym (p41623 a b)
theorem p41635 : (c3215 a b) * TCGen.eval a b TCGen.B = (c6159 a b) := tc_cong a b (p41634 a b) (p38040 a b) rfl
theorem p41636 : (c6159 a b) * TCGen.eval a b TCGen.b = (c3215 a b) := tc_inv a b (p41635 a b)
theorem p41637 : (c2215 a b) = (c3214 a b) := tc_sym (p41633 a b)
theorem p41638 : (c2214 a b) = (c3213 a b) := tc_col a b (p41637 a b) (p6977 a b) (p10480 a b)
theorem p41639 : (c3213 a b) = (c2214 a b) := tc_sym (p41638 a b)
theorem p41640 : (c2215 a b) = (c3214 a b) := tc_sym (p41633 a b)
theorem p41641 : (c2215 a b) * TCGen.eval a b TCGen.B = (c3215 a b) := tc_cong a b (p41640 a b) (p10481 a b) rfl
theorem p41642 : (c3215 a b) * TCGen.eval a b TCGen.b = (c2215 a b) := tc_inv a b (p41641 a b)
theorem p41643 : (c2214 a b) = (c3213 a b) := tc_sym (p41639 a b)
theorem p41644 : (c2213 a b) = (c3212 a b) := tc_col a b (p41643 a b) (p6975 a b) (p10478 a b)
theorem p41645 : (c3212 a b) = (c2213 a b) := tc_sym (p41644 a b)
theorem p41646 : (c2213 a b) = (c3212 a b) := tc_sym (p41645 a b)
theorem p41647 : (c2213 a b) * TCGen.eval a b TCGen.A = (c1989 a b) := tc_cong a b (p41646 a b) (p41565 a b) rfl
theorem p41648 : (c1989 a b) * TCGen.eval a b TCGen.a = (c2213 a b) := tc_inv a b (p41647 a b)
theorem p41649 : (c5505 a b) * TCGen.eval a b TCGen.b = (c8148 a b) := rfl
theorem p41650 : (c8148 a b) * TCGen.eval a b TCGen.B = (c5505 a b) := tc_inv a b (p41649 a b)
theorem p41651 : (c8148 a b) * TCGen.eval a b TCGen.A = (c8149 a b) := rfl
theorem p41652 : (c8149 a b) * TCGen.eval a b TCGen.a = (c8148 a b) := tc_inv a b (p41651 a b)
theorem p41653 : (c8149 a b) * TCGen.eval a b TCGen.a = (c8132 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p19879 a b)) (p41383 a b)) (p7507 a b)) (p20050 a b)) (p20051 a b)) (p20052 a b)) (p20054 a b)) (p20056 a b)) (p20057 a b)) (p21547 a b)) (p41649 a b)) (p41651 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p19879 a b)) (p36503 a b)) (p41474 a b)) rfl
theorem p41654 : (c8148 a b) = (c8132 a b) := tc_col a b rfl (p41652 a b) (p41653 a b)
theorem p41655 : (c8132 a b) = (c8148 a b) := tc_sym (p41654 a b)
theorem p41656 : (c8148 a b) = (c8132 a b) := tc_sym (p41655 a b)
theorem p41657 : (c8132 a b) = (c8148 a b) := tc_sym (p41656 a b)
theorem p41658 : (c8132 a b) * TCGen.eval a b TCGen.A = (c8149 a b) := tc_cong a b (p41657 a b) (p41651 a b) rfl
theorem p41659 : (c8149 a b) * TCGen.eval a b TCGen.a = (c8132 a b) := tc_inv a b (p41658 a b)
theorem p41660 : (c8132 a b) = (c8148 a b) := tc_sym (p41656 a b)
theorem p41661 : (c8132 a b) * TCGen.eval a b TCGen.B = (c5505 a b) := tc_cong a b (p41660 a b) (p41650 a b) rfl
theorem p41662 : (c5505 a b) * TCGen.eval a b TCGen.b = (c8132 a b) := tc_inv a b (p41661 a b)
theorem p41663 : (c2328 a b) * TCGen.eval a b TCGen.a = (c8150 a b) := rfl
theorem p41664 : (c8150 a b) * TCGen.eval a b TCGen.A = (c2328 a b) := tc_inv a b (p41663 a b)
theorem p41665 : (c8150 a b) * TCGen.eval a b TCGen.a = (c8151 a b) := rfl
theorem p41667 : (c8151 a b) * TCGen.eval a b TCGen.b = (c8152 a b) := rfl
theorem p41669 : (c8152 a b) * TCGen.eval a b TCGen.b = (c8153 a b) := rfl
theorem p41671 : (c8153 a b) * TCGen.eval a b TCGen.a = (c8154 a b) := rfl
theorem p41673 : (c8154 a b) * TCGen.eval a b TCGen.a = (c8155 a b) := rfl
theorem p41675 : (c8155 a b) * TCGen.eval a b TCGen.b = (c5591 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p19879 a b)) (p41383 a b)) (p7507 a b)) (p7505 a b)) (p41663 a b)) (p41665 a b)) (p41667 a b)) (p41669 a b)) (p41671 a b)) (p41673 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p962 a b)) (p29253 a b)) (p10724 a b)) (p36652 a b)) (p21841 a b)) rfl
theorem p41677 : (c8151 a b) * TCGen.eval a b TCGen.B = (c8156 a b) := rfl
theorem p41679 : (c8156 a b) * TCGen.eval a b TCGen.B = (c8157 a b) := rfl
theorem p41681 : (c8157 a b) * TCGen.eval a b TCGen.a = (c8158 a b) := rfl
theorem p41683 : (c8158 a b) * TCGen.eval a b TCGen.a = (c8159 a b) := rfl
theorem p41685 : (c8159 a b) * TCGen.eval a b TCGen.B = (c8160 a b) := rfl
theorem p41687 : (c8160 a b) * TCGen.eval a b TCGen.B = (c5590 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p19879 a b)) (p41383 a b)) (p7501 a b)) (p7499 a b)) (p41663 a b)) (p41665 a b)) (p41677 a b)) (p41679 a b)) (p41681 a b)) (p41683 a b)) (p41685 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p19912 a b)) (p10726 a b)) (p10724 a b)) (p36652 a b)) rfl
theorem p41688 : (c5590 a b) * TCGen.eval a b TCGen.b = (c8160 a b) := tc_inv a b (p41687 a b)
theorem p41689 : (c2188 a b) * TCGen.eval a b TCGen.a = (c8161 a b) := rfl
theorem p41690 : (c8161 a b) * TCGen.eval a b TCGen.A = (c2188 a b) := tc_inv a b (p41689 a b)
theorem p41691 : (c8161 a b) * TCGen.eval a b TCGen.B = (c8162 a b) := rfl
theorem p41692 : (c8162 a b) * TCGen.eval a b TCGen.b = (c8161 a b) := tc_inv a b (p41691 a b)
theorem p41693 : (c8162 a b) * TCGen.eval a b TCGen.a = (c8163 a b) := rfl
theorem p41694 : (c8163 a b) * TCGen.eval a b TCGen.A = (c8162 a b) := tc_inv a b (p41693 a b)
theorem p41695 : (c8163 a b) * TCGen.eval a b TCGen.b = (c8164 a b) := rfl
theorem p41696 : (c8164 a b) * TCGen.eval a b TCGen.B = (c8163 a b) := tc_inv a b (p41695 a b)
theorem p41697 : (c8164 a b) * TCGen.eval a b TCGen.a = (c8165 a b) := rfl
theorem p41698 : (c8165 a b) * TCGen.eval a b TCGen.A = (c8164 a b) := tc_inv a b (p41697 a b)
theorem p41699 : (c8165 a b) * TCGen.eval a b TCGen.B = (c8166 a b) := rfl
theorem p41700 : (c8166 a b) * TCGen.eval a b TCGen.b = (c8165 a b) := tc_inv a b (p41699 a b)
theorem p41701 : (c8166 a b) * TCGen.eval a b TCGen.a = (c8138 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p19879 a b)) (p19881 a b)) (p19883 a b)) (p36631 a b)) (p6912 a b)) (p6914 a b)) (p41689 a b)) (p41691 a b)) (p41693 a b)) (p41695 a b)) (p41697 a b)) (p41699 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p19912 a b)) (p19908 a b)) (p41575 a b)) rfl
theorem p41702 : (c8138 a b) * TCGen.eval a b TCGen.A = (c8166 a b) := tc_inv a b (p41701 a b)
theorem p41703 : (c5157 a b) * TCGen.eval a b TCGen.A = (c7627 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p19879 a b)) (p19881 a b)) (p41413 a b)) (p6010 a b)) (p37064 a b)) (p18484 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p962 a b)) (p964 a b)) (p36591 a b)) (p36488 a b)) (p2464 a b)) (p2466 a b)) (p4546 a b)) (p39283 a b)) (p33590 a b)) rfl
theorem p41705 : (c5109 a b) * TCGen.eval a b TCGen.B = (c2211 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p19879 a b)) (p19881 a b)) (p41413 a b)) (p37082 a b)) (p17487 a b)) (p17403 a b)) (p17401 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p19912 a b)) (p10727 a b)) (p8150 a b)) (p29230 a b)) (p5862 a b)) (p5769 a b)) (p36896 a b)) (p41318 a b)) rfl
theorem p41706 : (c5109 a b) = (c2212 a b) := tc_col_i a b (p41705 a b) (p6970 a b) rfl
theorem p41707 : (c2212 a b) = (c5109 a b) := tc_sym (p41706 a b)
theorem p41708 : (c5109 a b) = (c2212 a b) := tc_sym (p41707 a b)
theorem p41709 : (c2212 a b) = (c5109 a b) := tc_sym (p41708 a b)
theorem p41710 : (c1990 a b) = (c5110 a b) := tc_col a b (p41709 a b) (p17178 a b) (p17400 a b)
theorem p41711 : (c5110 a b) = (c1990 a b) := tc_sym (p41710 a b)
theorem p41712 : (c2212 a b) = (c5109 a b) := tc_sym (p41708 a b)
theorem p41713 : (c5114 a b) = (c5108 a b) := tc_col a b (p41712 a b) (p17411 a b) (p17399 a b)
theorem p41714 : (c5108 a b) = (c5114 a b) := tc_sym (p41713 a b)
theorem p41715 : (c5114 a b) = (c5108 a b) := tc_sym (p41714 a b)
theorem p41716 : (c1990 a b) = (c5110 a b) := tc_sym (p41711 a b)
theorem p41717 : (c5113 a b) = (c5111 a b) := tc_col a b (p41716 a b) (p17408 a b) (p17402 a b)
theorem p41718 : (c5111 a b) = (c5113 a b) := tc_sym (p41717 a b)
theorem p41719 : (c5113 a b) = (c5111 a b) := tc_sym (p41718 a b)
theorem p41720 : (c5108 a b) = (c5114 a b) := tc_sym (p41715 a b)
theorem p41721 : (c5108 a b) * TCGen.eval a b TCGen.B = (c2212 a b) := tc_cong a b (p41720 a b) (p17412 a b) rfl
theorem p41722 : (c2212 a b) * TCGen.eval a b TCGen.b = (c5108 a b) := tc_inv a b (p41721 a b)
theorem p41723 : (c5111 a b) = (c5113 a b) := tc_sym (p41719 a b)
theorem p41724 : (c5125 a b) = (c5123 a b) := tc_col a b (p41723 a b) (p17488 a b) (p17482 a b)
theorem p41725 : (c5123 a b) = (c5125 a b) := tc_sym (p41724 a b)
theorem p41726 : (c5125 a b) = (c5123 a b) := tc_sym (p41725 a b)
theorem p41727 : (c5111 a b) = (c5113 a b) := tc_sym (p41719 a b)
theorem p41728 : (c5111 a b) * TCGen.eval a b TCGen.b = (c1990 a b) := tc_cong a b (p41727 a b) (p17409 a b) rfl
theorem p41729 : (c1990 a b) * TCGen.eval a b TCGen.B = (c5111 a b) := tc_inv a b (p41728 a b)
theorem p41730 : (c5123 a b) = (c5125 a b) := tc_sym (p41726 a b)
theorem p41731 : (c5123 a b) * TCGen.eval a b TCGen.a = (c5111 a b) := tc_cong a b (p41730 a b) (p17487 a b) rfl
theorem p41732 : (c5111 a b) * TCGen.eval a b TCGen.A = (c5123 a b) := tc_inv a b (p41731 a b)
theorem p41733 : (c5123 a b) = (c5125 a b) := tc_sym (p41726 a b)
theorem p41734 : (c5123 a b) * TCGen.eval a b TCGen.b = (c1926 a b) := tc_cong a b (p41733 a b) (p37083 a b) rfl
theorem p41735 : (c1926 a b) * TCGen.eval a b TCGen.B = (c5123 a b) := tc_inv a b (p41734 a b)
theorem p41736 : (c6680 a b) * TCGen.eval a b TCGen.b = (c8167 a b) := rfl
theorem p41737 : (c8167 a b) * TCGen.eval a b TCGen.B = (c6680 a b) := tc_inv a b (p41736 a b)
theorem p41738 : (c8167 a b) * TCGen.eval a b TCGen.b = (c8168 a b) := rfl
theorem p41739 : (c8168 a b) * TCGen.eval a b TCGen.B = (c8167 a b) := tc_inv a b (p41738 a b)
theorem p41740 : (c8168 a b) * TCGen.eval a b TCGen.a = (c8169 a b) := rfl
theorem p41741 : (c8169 a b) * TCGen.eval a b TCGen.A = (c8168 a b) := tc_inv a b (p41740 a b)
theorem p41742 : (c8169 a b) * TCGen.eval a b TCGen.b = (c8170 a b) := rfl
theorem p41743 : (c8170 a b) * TCGen.eval a b TCGen.B = (c8169 a b) := tc_inv a b (p41742 a b)
theorem p41744 : (c8170 a b) * TCGen.eval a b TCGen.b = (c8138 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p19879 a b)) (p19881 a b)) (p41419 a b)) (p41415 a b)) (p26667 a b)) (p26669 a b)) (p41736 a b)) (p41738 a b)) (p41740 a b)) (p41742 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c370 a b)) (p962 a b)) (p29253 a b)) (p10725 a b)) (p19908 a b)) (p41575 a b)) rfl
theorem p41745 : (c8138 a b) * TCGen.eval a b TCGen.B = (c8170 a b) := tc_inv a b (p41744 a b)
theorem p41746 : (c8133 a b) * TCGen.eval a b TCGen.B = (c8171 a b) := rfl
theorem p41747 : (c8171 a b) * TCGen.eval a b TCGen.b = (c8133 a b) := tc_inv a b (p41746 a b)
theorem p41749 : (c5999 a b) * TCGen.eval a b TCGen.b = (c8172 a b) := rfl
theorem p41750 : (c8172 a b) * TCGen.eval a b TCGen.B = (c5999 a b) := tc_inv a b (p41749 a b)
theorem p41752 : (c2529 a b) * TCGen.eval a b TCGen.b = (c8173 a b) := rfl
theorem p41753 : (c8173 a b) * TCGen.eval a b TCGen.B = (c2529 a b) := tc_inv a b (p41752 a b)
theorem p41754 : (c8173 a b) * TCGen.eval a b TCGen.a = (c8170 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c371 a b)) (p964 a b)) (p966 a b)) (p39262 a b)) (p39242 a b)) (p8315 a b)) (p41752 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c371 a b)) (p29253 a b)) (p10725 a b)) (p19908 a b)) (p41575 a b)) (p41745 a b)) rfl
theorem p41755 : (c8170 a b) * TCGen.eval a b TCGen.A = (c8173 a b) := tc_inv a b (p41754 a b)
theorem p41756 : (c2530 a b) * TCGen.eval a b TCGen.B = (c8174 a b) := rfl
theorem p41757 : (c8174 a b) * TCGen.eval a b TCGen.b = (c2530 a b) := tc_inv a b (p41756 a b)
theorem p41758 : (c8174 a b) * TCGen.eval a b TCGen.B = (c8175 a b) := rfl
theorem p41760 : (c8175 a b) * TCGen.eval a b TCGen.a = (c8172 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c371 a b)) (p964 a b)) (p36591 a b)) (p7669 a b)) (p39242 a b)) (p41756 a b)) (p41758 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c371 a b)) (p963 a b)) (p19912 a b)) (p19908 a b)) (p41507 a b)) (p41749 a b)) rfl
theorem p41762 : (c3678 a b) * TCGen.eval a b TCGen.a = (c6099 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c371 a b)) (p964 a b)) (p36585 a b)) (p533 a b)) (p25534 a b)) (p6356 a b)) (p11093 a b)) (p11095 a b)) (p29603 a b)) (p12212 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c371 a b)) (p29253 a b)) (p10725 a b)) (p19908 a b)) (p41421 a b)) (p41529 a b)) (p41531 a b)) rfl
theorem p41763 : (c6099 a b) * TCGen.eval a b TCGen.A = (c3678 a b) := tc_inv a b (p41762 a b)
theorem p41764 : (c5561 a b) * TCGen.eval a b TCGen.a = (c6603 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c371 a b)) (p964 a b)) (p36585 a b)) (p25971 a b)) (p6353 a b)) (p6352 a b)) (p37998 a b)) (p21752 a b)) (p21750 a b)) (p21749 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c371 a b)) (p964 a b)) (p966 a b)) (p39270 a b)) (p16066 a b)) (p16065 a b)) (p36956 a b)) rfl
theorem p41765 : (c6603 a b) * TCGen.eval a b TCGen.A = (c5561 a b) := tc_inv a b (p41764 a b)
theorem p41766 : (c8037 a b) * TCGen.eval a b TCGen.A = (c8176 a b) := rfl
theorem p41767 : (c8176 a b) * TCGen.eval a b TCGen.a = (c8037 a b) := tc_inv a b (p41766 a b)
theorem p41768 : (c8176 a b) * TCGen.eval a b TCGen.b = (c8177 a b) := rfl
theorem p41769 : (c8177 a b) * TCGen.eval a b TCGen.B = (c8176 a b) := tc_inv a b (p41768 a b)
theorem p41770 : (c8177 a b) * TCGen.eval a b TCGen.a = (c8178 a b) := rfl
theorem p41771 : (c8178 a b) * TCGen.eval a b TCGen.A = (c8177 a b) := tc_inv a b (p41770 a b)
theorem p41772 : (c8178 a b) * TCGen.eval a b TCGen.b = (c8179 a b) := rfl
theorem p41773 : (c8179 a b) * TCGen.eval a b TCGen.B = (c8178 a b) := tc_inv a b (p41772 a b)
theorem p41774 : (c8179 a b) * TCGen.eval a b TCGen.A = (c5138 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c371 a b)) (p964 a b)) (p966 a b)) (p39270 a b)) (p36956 a b)) (p26452 a b)) (p39959 a b)) (p41766 a b)) (p41768 a b)) (p41770 a b)) (p41772 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c371 a b)) (p29253 a b)) (p36579 a b)) (p21838 a b)) (p21836 a b)) (p17972 a b)) rfl
theorem p41775 : (c5138 a b) * TCGen.eval a b TCGen.a = (c8179 a b) := tc_inv a b (p41774 a b)
theorem p41776 : (c6393 a b) * TCGen.eval a b TCGen.B = (c8132 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c371 a b)) (p964 a b)) (p966 a b)) (p39270 a b)) (p16067 a b)) (p16069 a b)) (p17568 a b)) (p41318 a b)) (p17613 a b)) (p37034 a b)) (p37036 a b)) (p39366 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c371 a b)) (p963 a b)) (p19879 a b)) (p36503 a b)) (p41474 a b)) rfl
theorem p41777 : (c8132 a b) * TCGen.eval a b TCGen.b = (c6393 a b) := tc_inv a b (p41776 a b)
theorem p41778 : (c5911 a b) * TCGen.eval a b TCGen.a = (c1861 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c372 a b)) (p36585 a b)) (p534 a b)) (p25954 a b)) (p13054 a b)) (p36786 a b)) (p23705 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c372 a b)) (p966 a b)) (p39270 a b)) (p16066 a b)) (p36909 a b)) (p5778 a b)) rfl
theorem p41779 : (c1861 a b) * TCGen.eval a b TCGen.A = (c5911 a b) := tc_inv a b (p41778 a b)
theorem p41780 : (c6576 a b) * TCGen.eval a b TCGen.a = (c8180 a b) := rfl
theorem p41782 : (c8180 a b) * TCGen.eval a b TCGen.B = (c8181 a b) := rfl
theorem p41784 : (c8181 a b) * TCGen.eval a b TCGen.a = (c8182 a b) := rfl
theorem p41786 : (c8182 a b) * TCGen.eval a b TCGen.b = (c8183 a b) := rfl
theorem p41787 : (c8183 a b) * TCGen.eval a b TCGen.B = (c8182 a b) := tc_inv a b (p41786 a b)
theorem p41788 : (c8183 a b) * TCGen.eval a b TCGen.a = (c8184 a b) := rfl
theorem p41789 : (c8184 a b) * TCGen.eval a b TCGen.A = (c8183 a b) := tc_inv a b (p41788 a b)
theorem p41790 : (c8184 a b) * TCGen.eval a b TCGen.B = (c8185 a b) := rfl
theorem p41791 : (c8185 a b) * TCGen.eval a b TCGen.b = (c8184 a b) := tc_inv a b (p41790 a b)
theorem p41792 : (c8185 a b) * TCGen.eval a b TCGen.a = (c4651 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c372 a b)) (p36585 a b)) (p533 a b)) (p25946 a b)) (p25958 a b)) (p25960 a b)) (p26329 a b)) (p41780 a b)) (p41782 a b)) (p41784 a b)) (p41786 a b)) (p41788 a b)) (p41790 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c372 a b)) (p966 a b)) (p39270 a b)) (p16067 a b)) rfl
theorem p41793 : (c4651 a b) * TCGen.eval a b TCGen.A = (c8185 a b) := tc_inv a b (p41792 a b)
theorem p41794 : (c6603 a b) * TCGen.eval a b TCGen.b = (c8186 a b) := rfl
theorem p41796 : (c8186 a b) * TCGen.eval a b TCGen.b = (c4651 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c372 a b)) (p36585 a b)) (p533 a b)) (p25534 a b)) (p6355 a b)) (p37998 a b)) (p38000 a b)) (p26027 a b)) (p39446 a b)) (p41764 a b)) (p41794 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c372 a b)) (p36591 a b)) (p7669 a b)) (p39263 a b)) (p39270 a b)) (p16067 a b)) rfl
theorem p41798 : (c5441 a b) * TCGen.eval a b TCGen.b = (c838 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c373 a b)) (p968 a b)) (p9321 a b)) (p29778 a b)) (p30006 a b)) (p4228 a b)) (p4221 a b)) (p21075 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c373 a b)) (p967 a b)) (p36591 a b)) (p36488 a b)) (p2464 a b)) rfl
theorem p41799 : (c5441 a b) = (c6552 a b) := tc_col_i a b (p41798 a b) (p26275 a b) rfl
theorem p41800 : (c6552 a b) = (c5441 a b) := tc_sym (p41799 a b)
theorem p41801 : (c5441 a b) = (c6552 a b) := tc_sym (p41800 a b)
theorem p41802 : (c7291 a b) = (c6553 a b) := tc_col a b (p41801 a b) (p31759 a b) (p26277 a b)
theorem p41803 : (c6553 a b) = (c7291 a b) := tc_sym (p41802 a b)
theorem p41804 : (c7291 a b) = (c6553 a b) := tc_sym (p41803 a b)
theorem p41805 : (c5441 a b) = (c6552 a b) := tc_sym (p41800 a b)
theorem p41806 : (c5441 a b) * TCGen.eval a b TCGen.b = (c838 a b) := tc_cong a b (p41805 a b) (p26276 a b) rfl
theorem p41807 : (c838 a b) * TCGen.eval a b TCGen.B = (c5441 a b) := tc_inv a b (p41806 a b)
theorem p41808 : (c5441 a b) = (c6552 a b) := tc_sym (p41800 a b)
theorem p41809 : (c5442 a b) = (c6581 a b) := tc_col a b (p41808 a b) (p21077 a b) (p26341 a b)
theorem p41810 : (c6581 a b) = (c5442 a b) := tc_sym (p41809 a b)
theorem p41811 : (c6553 a b) = (c7291 a b) := tc_sym (p41804 a b)
theorem p41812 : (c6553 a b) * TCGen.eval a b TCGen.A = (c5441 a b) := tc_cong a b (p41811 a b) (p31760 a b) rfl
theorem p41813 : (c5441 a b) * TCGen.eval a b TCGen.a = (c6553 a b) := tc_inv a b (p41812 a b)
theorem p41814 : (c6553 a b) = (c7291 a b) := tc_sym (p41804 a b)
theorem p41815 : (c6554 a b) = (c7292 a b) := tc_col a b (p41814 a b) (p26279 a b) (p31761 a b)
theorem p41816 : (c7292 a b) = (c6554 a b) := tc_sym (p41815 a b)
theorem p41817 : (c6553 a b) = (c7291 a b) := tc_sym (p41804 a b)
theorem p41818 : (c6553 a b) * TCGen.eval a b TCGen.B = (c7295 a b) := tc_cong a b (p41817 a b) (p31769 a b) rfl
theorem p41819 : (c7295 a b) * TCGen.eval a b TCGen.b = (c6553 a b) := tc_inv a b (p41818 a b)
theorem p41820 : (c5442 a b) = (c6581 a b) := tc_sym (p41810 a b)
theorem p41821 : (c5442 a b) * TCGen.eval a b TCGen.B = (c837 a b) := tc_cong a b (p41820 a b) (p39272 a b) rfl
theorem p41822 : (c837 a b) * TCGen.eval a b TCGen.b = (c5442 a b) := tc_inv a b (p41821 a b)
theorem p41823 : (c6554 a b) = (c7292 a b) := tc_sym (p41816 a b)
theorem p41824 : (c6554 a b) * TCGen.eval a b TCGen.b = (c7293 a b) := tc_cong a b (p41823 a b) (p31763 a b) rfl
theorem p41825 : (c7293 a b) * TCGen.eval a b TCGen.B = (c6554 a b) := tc_inv a b (p41824 a b)
theorem p41826 : (c4652 a b) * TCGen.eval a b TCGen.a = (c8187 a b) := rfl
theorem p41827 : (c8187 a b) * TCGen.eval a b TCGen.A = (c4652 a b) := tc_inv a b (p41826 a b)
theorem p41828 : (c8187 a b) * TCGen.eval a b TCGen.a = (c8188 a b) := rfl
theorem p41829 : (c8188 a b) * TCGen.eval a b TCGen.A = (c8187 a b) := tc_inv a b (p41828 a b)
theorem p41830 : (c8188 a b) * TCGen.eval a b TCGen.B = (c7908 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c373 a b)) (p968 a b)) (p36915 a b)) (p16065 a b)) (p16067 a b)) (p16069 a b)) (p41826 a b)) (p41828 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c373 a b)) (p39262 a b)) (p7667 a b)) (p37009 a b)) (p8317 a b)) (p8315 a b)) (p8313 a b)) (p37795 a b)) (p37793 a b)) rfl
theorem p41831 : (c7908 a b) * TCGen.eval a b TCGen.b = (c8188 a b) := tc_inv a b (p41830 a b)
theorem p41832 : (c4408 a b) * TCGen.eval a b TCGen.b = (c8189 a b) := rfl
theorem p41834 : (c8189 a b) * TCGen.eval a b TCGen.a = (c5149 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c373 a b)) (p968 a b)) (p36915 a b)) (p36909 a b)) (p5779 a b)) (p5781 a b)) (p31826 a b)) (p36702 a b)) (p41832 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c373 a b)) (p967 a b)) (p36591 a b)) (p36488 a b)) (p2463 a b)) (p2461 a b)) (p18157 a b)) (p18155 a b)) rfl
theorem p41836 : (c7470 a b) * TCGen.eval a b TCGen.A = (c8190 a b) := rfl
theorem p41837 : (c8190 a b) * TCGen.eval a b TCGen.a = (c7470 a b) := tc_inv a b (p41836 a b)
theorem p41839 : (c3726 a b) * TCGen.eval a b TCGen.a = (c8191 a b) := rfl
theorem p41840 : (c8191 a b) * TCGen.eval a b TCGen.A = (c3726 a b) := tc_inv a b (p41839 a b)
theorem p41841 : (c8191 a b) * TCGen.eval a b TCGen.a = (c8192 a b) := rfl
theorem p41843 : (c8192 a b) * TCGen.eval a b TCGen.B = (c8193 a b) := rfl
theorem p41845 : (c8193 a b) * TCGen.eval a b TCGen.B = (c836 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c373 a b)) (p968 a b)) (p36915 a b)) (p16064 a b)) (p36862 a b)) (p5781 a b)) (p31826 a b)) (p11737 a b)) (p36555 a b)) (p41839 a b)) (p41841 a b)) (p41843 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c373 a b)) (p39262 a b)) (p7668 a b)) (p36488 a b)) (p2463 a b)) rfl
theorem p41846 : (c836 a b) * TCGen.eval a b TCGen.b = (c8193 a b) := tc_inv a b (p41845 a b)
theorem p41847 : (c4282 a b) * TCGen.eval a b TCGen.a = (c8194 a b) := rfl
theorem p41848 : (c8194 a b) * TCGen.eval a b TCGen.A = (c4282 a b) := tc_inv a b (p41847 a b)
theorem p41849 : (c8194 a b) * TCGen.eval a b TCGen.b = (c8195 a b) := rfl
theorem p41850 : (c8195 a b) * TCGen.eval a b TCGen.B = (c8194 a b) := tc_inv a b (p41849 a b)
theorem p41851 : (c8195 a b) * TCGen.eval a b TCGen.a = (c3433 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c373 a b)) (p968 a b)) (p9321 a b)) (p11662 a b)) (p31652 a b)) (p31703 a b)) (p11453 a b)) (p11455 a b)) (p23012 a b)) (p41847 a b)) (p41849 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c373 a b)) (p39262 a b)) (p7667 a b)) (p39337 a b)) (p7295 a b)) (p37135 a b)) rfl
theorem p41852 : (c3433 a b) * TCGen.eval a b TCGen.A = (c8195 a b) := tc_inv a b (p41851 a b)
theorem p41853 : (c8053 a b) * TCGen.eval a b TCGen.b = (c2530 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c373 a b)) (p968 a b)) (p9321 a b)) (p11682 a b)) (p9369 a b)) (p31929 a b)) (p37297 a b)) (p19929 a b)) (p11754 a b)) (p25460 a b)) (p25761 a b)) (p10913 a b)) (p40411 a b)) (p40395 a b)) (path_step a b (path_step a b (path_nil a b (c373 a b)) (p39262 a b)) (p39242 a b)) rfl
theorem p41854 : (c8053 a b) = (c8174 a b) := tc_col_i a b (p41853 a b) (p41756 a b) rfl
theorem p41855 : (c8174 a b) = (c8053 a b) := tc_sym (p41854 a b)
theorem p41856 : (c8053 a b) = (c8174 a b) := tc_sym (p41855 a b)
theorem p41857 : (c8053 a b) * TCGen.eval a b TCGen.b = (c2530 a b) := tc_cong a b (p41856 a b) (p41757 a b) rfl
theorem p41858 : (c2530 a b) * TCGen.eval a b TCGen.B = (c8053 a b) := tc_inv a b (p41857 a b)
theorem p41859 : (c8053 a b) = (c8174 a b) := tc_sym (p41855 a b)
theorem p41860 : (c8054 a b) = (c8175 a b) := tc_col a b (p41859 a b) (p40190 a b) (p41758 a b)
theorem p41861 : (c8175 a b) = (c8054 a b) := tc_sym (p41860 a b)
theorem p41862 : (c8054 a b) = (c8175 a b) := tc_sym (p41861 a b)
theorem p41863 : (c8055 a b) = (c8172 a b) := tc_col a b (p41862 a b) (p40192 a b) (p41760 a b)
theorem p41864 : (c8172 a b) = (c8055 a b) := tc_sym (p41863 a b)
theorem p41865 : (c8055 a b) = (c8172 a b) := tc_sym (p41864 a b)
theorem p41866 : (c8055 a b) * TCGen.eval a b TCGen.B = (c5999 a b) := tc_cong a b (p41865 a b) (p41750 a b) rfl
theorem p41867 : (c5999 a b) * TCGen.eval a b TCGen.b = (c8055 a b) := tc_inv a b (p41866 a b)
theorem p41868 : (c8187 a b) * TCGen.eval a b TCGen.B = (c8196 a b) := rfl
theorem p41869 : (c8196 a b) * TCGen.eval a b TCGen.b = (c8187 a b) := tc_inv a b (p41868 a b)
theorem p41870 : (c8196 a b) * TCGen.eval a b TCGen.a = (c2214 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p36915 a b)) (p16065 a b)) (p16067 a b)) (p16069 a b)) (p41826 a b)) (p41868 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p9321 a b)) (p11682 a b)) (p40563 a b)) (p41642 a b)) (p6977 a b)) rfl
theorem p41871 : (c2214 a b) * TCGen.eval a b TCGen.A = (c8196 a b) := tc_inv a b (p41870 a b)
theorem p41872 : (c8036 a b) * TCGen.eval a b TCGen.b = (c4647 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p36915 a b)) (p16065 a b)) (p36956 a b)) (p41765 a b)) (p41764 a b)) (p26452 a b)) (p39959 a b)) (p41766 a b)) (p41767 a b)) (p39957 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p36915 a b)) (p16064 a b)) (p16062 a b)) (p34576 a b)) (p34577 a b)) rfl
theorem p41873 : (c8036 a b) = (c1139 a b) := tc_col_i a b (p41872 a b) (p16087 a b) rfl
theorem p41874 : (c1139 a b) = (c8036 a b) := tc_sym (p41873 a b)
theorem p41875 : (c8036 a b) = (c1139 a b) := tc_sym (p41874 a b)
theorem p41876 : (c1139 a b) = (c8036 a b) := tc_sym (p41875 a b)
theorem p41877 : (c1138 a b) = (c8037 a b) := tc_col a b (p41876 a b) (p3367 a b) (p39956 a b)
theorem p41878 : (c8037 a b) = (c1138 a b) := tc_sym (p41877 a b)
theorem p41879 : (c1139 a b) = (c8036 a b) := tc_sym (p41875 a b)
theorem p41880 : (c1140 a b) = (c8035 a b) := tc_col a b (p41879 a b) (p3368 a b) (p39955 a b)
theorem p41881 : (c8035 a b) = (c1140 a b) := tc_sym (p41880 a b)
theorem p41882 : (c1138 a b) = (c8037 a b) := tc_sym (p41878 a b)
theorem p41883 : (c1138 a b) * TCGen.eval a b TCGen.A = (c8176 a b) := tc_cong a b (p41882 a b) (p41766 a b) rfl
theorem p41884 : (c8176 a b) * TCGen.eval a b TCGen.a = (c1138 a b) := tc_inv a b (p41883 a b)
theorem p41885 : (c1138 a b) = (c8037 a b) := tc_sym (p41878 a b)
theorem p41886 : (c1137 a b) = (c6604 a b) := tc_col a b (p41885 a b) (p3365 a b) (p39958 a b)
theorem p41887 : (c6604 a b) = (c1137 a b) := tc_sym (p41886 a b)
theorem p41888 : (c1140 a b) = (c8035 a b) := tc_sym (p41881 a b)
theorem p41889 : (c1205 a b) = (c8034 a b) := tc_col a b (p41888 a b) (p15940 a b) (p39953 a b)
theorem p41890 : (c8034 a b) = (c1205 a b) := tc_sym (p41889 a b)
theorem p41891 : (c1137 a b) = (c6604 a b) := tc_sym (p41887 a b)
theorem p41892 : (c1137 a b) * TCGen.eval a b TCGen.a = (c5560 a b) := tc_cong a b (p41891 a b) (p37979 a b) rfl
theorem p41893 : (c5560 a b) * TCGen.eval a b TCGen.A = (c1137 a b) := tc_inv a b (p41892 a b)
theorem p41894 : (c1137 a b) = (c6604 a b) := tc_sym (p41887 a b)
theorem p41895 : (c1136 a b) = (c6603 a b) := tc_col a b (p41894 a b) (p3363 a b) (p26453 a b)
theorem p41896 : (c6603 a b) = (c1136 a b) := tc_sym (p41895 a b)
theorem p41897 : (c1205 a b) = (c8034 a b) := tc_sym (p41890 a b)
theorem p41898 : (c1202 a b) = (c8033 a b) := tc_col a b (p41897 a b) (p3623 a b) (p39951 a b)
theorem p41899 : (c8033 a b) = (c1202 a b) := tc_sym (p41898 a b)
theorem p41900 : (c1136 a b) = (c6603 a b) := tc_sym (p41896 a b)
theorem p41901 : (c1136 a b) * TCGen.eval a b TCGen.A = (c5561 a b) := tc_cong a b (p41900 a b) (p41765 a b) rfl
theorem p41902 : (c5561 a b) * TCGen.eval a b TCGen.a = (c1136 a b) := tc_inv a b (p41901 a b)
theorem p41903 : (c1136 a b) = (c6603 a b) := tc_sym (p41896 a b)
theorem p41904 : (c1135 a b) = (c8186 a b) := tc_col a b (p41903 a b) (p3361 a b) (p41794 a b)
theorem p41905 : (c8186 a b) = (c1135 a b) := tc_sym (p41904 a b)
theorem p41906 : (c1136 a b) = (c6603 a b) := tc_sym (p41896 a b)
theorem p41907 : (c1136 a b) * TCGen.eval a b TCGen.B = (c4650 a b) := tc_cong a b (p41906 a b) (p36957 a b) rfl
theorem p41908 : (c4650 a b) * TCGen.eval a b TCGen.b = (c1136 a b) := tc_inv a b (p41907 a b)
theorem p41909 : (c1202 a b) = (c8033 a b) := tc_sym (p41899 a b)
theorem p41910 : (c1292 a b) = (c8032 a b) := tc_col a b (p41909 a b) (p25573 a b) (p39949 a b)
theorem p41911 : (c8032 a b) = (c1292 a b) := tc_sym (p41910 a b)
theorem p41912 : (c1135 a b) = (c8186 a b) := tc_sym (p41905 a b)
theorem p41913 : (c1135 a b) * TCGen.eval a b TCGen.b = (c4651 a b) := tc_cong a b (p41912 a b) (p41796 a b) rfl
theorem p41914 : (c4651 a b) * TCGen.eval a b TCGen.B = (c1135 a b) := tc_inv a b (p41913 a b)
theorem p41915 : (c1292 a b) = (c8032 a b) := tc_sym (p41911 a b)
theorem p41916 : (c1291 a b) = (c8031 a b) := tc_col a b (p41915 a b) (p3862 a b) (p39947 a b)
theorem p41917 : (c8031 a b) = (c1291 a b) := tc_sym (p41916 a b)
theorem p41918 : (c1291 a b) = (c8031 a b) := tc_sym (p41917 a b)
theorem p41919 : (c6395 a b) = (c2758 a b) := tc_col a b (p41918 a b) (p25545 a b) (p39945 a b)
theorem p41920 : (c2758 a b) = (c6395 a b) := tc_sym (p41919 a b)
theorem p41921 : (c6395 a b) = (c2758 a b) := tc_sym (p41920 a b)
theorem p41922 : (c2758 a b) = (c6395 a b) := tc_sym (p41921 a b)
theorem p41923 : (c2758 a b) * TCGen.eval a b TCGen.a = (c1291 a b) := tc_cong a b (p41922 a b) (p25544 a b) rfl
theorem p41924 : (c1291 a b) * TCGen.eval a b TCGen.A = (c2758 a b) := tc_inv a b (p41923 a b)
theorem p41925 : (c2758 a b) = (c6395 a b) := tc_sym (p41921 a b)
theorem p41926 : (c5506 a b) = (c6394 a b) := tc_col a b (p41925 a b) (p21552 a b) (p25543 a b)
theorem p41927 : (c6394 a b) = (c5506 a b) := tc_sym (p41926 a b)
theorem p41928 : (c5506 a b) = (c6394 a b) := tc_sym (p41927 a b)
theorem p41929 : (c5506 a b) * TCGen.eval a b TCGen.A = (c7192 a b) := tc_cong a b (p41928 a b) (p39387 a b) rfl
theorem p41930 : (c7192 a b) * TCGen.eval a b TCGen.a = (c5506 a b) := tc_inv a b (p41929 a b)
theorem p41931 : (c5506 a b) = (c6394 a b) := tc_sym (p41927 a b)
theorem p41932 : (c5506 a b) * TCGen.eval a b TCGen.B = (c6393 a b) := tc_cong a b (p41931 a b) (p25541 a b) rfl
theorem p41933 : (c6393 a b) * TCGen.eval a b TCGen.b = (c5506 a b) := tc_inv a b (p41932 a b)
theorem p41934 : (c1135 a b) * TCGen.eval a b TCGen.a = (c8197 a b) := rfl
theorem p41935 : (c8197 a b) * TCGen.eval a b TCGen.A = (c1135 a b) := tc_inv a b (p41934 a b)
theorem p41936 : (c8197 a b) * TCGen.eval a b TCGen.a = (c8198 a b) := rfl
theorem p41937 : (c8198 a b) * TCGen.eval a b TCGen.A = (c8197 a b) := tc_inv a b (p41936 a b)
theorem p41938 : (c8198 a b) * TCGen.eval a b TCGen.b = (c8199 a b) := rfl
theorem p41939 : (c8199 a b) * TCGen.eval a b TCGen.B = (c8198 a b) := tc_inv a b (p41938 a b)
theorem p41940 : (c8199 a b) * TCGen.eval a b TCGen.b = (c8200 a b) := rfl
theorem p41941 : (c8200 a b) * TCGen.eval a b TCGen.B = (c8199 a b) := tc_inv a b (p41940 a b)
theorem p41942 : (c8200 a b) * TCGen.eval a b TCGen.a = (c7364 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p36915 a b)) (p16065 a b)) (p41908 a b)) (p3361 a b)) (p41934 a b)) (p41936 a b)) (p41938 a b)) (p41940 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p970 a b)) (p29784 a b)) (p29770 a b)) (p23799 a b)) (p29337 a b)) (p14410 a b)) (p32237 a b)) rfl
theorem p41943 : (c7364 a b) * TCGen.eval a b TCGen.A = (c8200 a b) := tc_inv a b (p41942 a b)
theorem p41944 : (c4652 a b) * TCGen.eval a b TCGen.B = (c8201 a b) := rfl
theorem p41945 : (c8201 a b) * TCGen.eval a b TCGen.b = (c4652 a b) := tc_inv a b (p41944 a b)
theorem p41946 : (c8201 a b) * TCGen.eval a b TCGen.A = (c8202 a b) := rfl
theorem p41947 : (c8202 a b) * TCGen.eval a b TCGen.a = (c8201 a b) := tc_inv a b (p41946 a b)
theorem p41948 : (c8202 a b) * TCGen.eval a b TCGen.a = (c1859 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p36915 a b)) (p16065 a b)) (p16067 a b)) (p41793 a b)) (p41792 a b)) (p16069 a b)) (p41944 a b)) (p41946 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p36915 a b)) (p36909 a b)) (p5778 a b)) (p41779 a b)) (p41778 a b)) (p5776 a b)) (p5774 a b)) rfl
theorem p41949 : (c8201 a b) = (c1859 a b) := tc_col a b rfl (p41947 a b) (p41948 a b)
theorem p41950 : (c1859 a b) = (c8201 a b) := tc_sym (p41949 a b)
theorem p41951 : (c8201 a b) = (c1859 a b) := tc_sym (p41950 a b)
theorem p41952 : (c1859 a b) = (c8201 a b) := tc_sym (p41951 a b)
theorem p41953 : (c1859 a b) * TCGen.eval a b TCGen.A = (c8202 a b) := tc_cong a b (p41952 a b) (p41946 a b) rfl
theorem p41954 : (c8202 a b) * TCGen.eval a b TCGen.a = (c1859 a b) := tc_inv a b (p41953 a b)
theorem p41955 : (c1859 a b) = (c8201 a b) := tc_sym (p41951 a b)
theorem p41956 : (c1859 a b) * TCGen.eval a b TCGen.b = (c4652 a b) := tc_cong a b (p41955 a b) (p41945 a b) rfl
theorem p41957 : (c4652 a b) * TCGen.eval a b TCGen.B = (c1859 a b) := tc_inv a b (p41956 a b)
theorem p41958 : (c8198 a b) * TCGen.eval a b TCGen.B = (c8203 a b) := rfl
theorem p41960 : (c8203 a b) * TCGen.eval a b TCGen.B = (c8200 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p36915 a b)) (p16065 a b)) (p16067 a b)) (p41914 a b)) (p41934 a b)) (p41936 a b)) (p41958 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p9321 a b)) (p29778 a b)) (p29770 a b)) (p23799 a b)) (p29355 a b)) (p29360 a b)) (p32237 a b)) (p41943 a b)) rfl
theorem p41961 : (c8200 a b) * TCGen.eval a b TCGen.b = (c8203 a b) := tc_inv a b (p41960 a b)
theorem p41962 : (c7200 a b) * TCGen.eval a b TCGen.a = (c8204 a b) := rfl
theorem p41963 : (c8204 a b) * TCGen.eval a b TCGen.A = (c7200 a b) := tc_inv a b (p41962 a b)
theorem p41964 : (c8204 a b) * TCGen.eval a b TCGen.B = (c8205 a b) := rfl
theorem p41966 : (c8205 a b) * TCGen.eval a b TCGen.a = (c8206 a b) := rfl
theorem p41967 : (c8206 a b) * TCGen.eval a b TCGen.A = (c8205 a b) := tc_inv a b (p41966 a b)
theorem p41968 : (c8206 a b) * TCGen.eval a b TCGen.b = (c1492 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p36915 a b)) (p36909 a b)) (p36905 a b)) (p23726 a b)) (p30539 a b)) (p30541 a b)) (p41962 a b)) (p41964 a b)) (p41966 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p9321 a b)) (p11682 a b)) (p9369 a b)) (p31757 a b)) (p4506 a b)) (p4504 a b)) rfl
theorem p41969 : (c1492 a b) * TCGen.eval a b TCGen.B = (c8206 a b) := tc_inv a b (p41968 a b)
theorem p41970 : (c1860 a b) * TCGen.eval a b TCGen.a = (c8207 a b) := rfl
theorem p41971 : (c8207 a b) * TCGen.eval a b TCGen.A = (c1860 a b) := tc_inv a b (p41970 a b)
theorem p41972 : (c8207 a b) * TCGen.eval a b TCGen.b = (c746 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p36915 a b)) (p36909 a b)) (p5778 a b)) (p5776 a b)) (p41970 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p970 a b)) (p972 a b)) (p1017 a b)) (p28756 a b)) (p28764 a b)) (p19551 a b)) (p14263 a b)) (p19173 a b)) (p20666 a b)) (p20657 a b)) rfl
theorem p41973 : (c746 a b) * TCGen.eval a b TCGen.B = (c8207 a b) := tc_inv a b (p41972 a b)
theorem p41974 : (c1861 a b) * TCGen.eval a b TCGen.B = (c8208 a b) := rfl
theorem p41975 : (c8208 a b) * TCGen.eval a b TCGen.b = (c1861 a b) := tc_inv a b (p41974 a b)
theorem p41976 : (c8208 a b) * TCGen.eval a b TCGen.a = (c6430 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p36915 a b)) (p36909 a b)) (p5778 a b)) (p41974 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p9321 a b)) (p11662 a b)) (p31652 a b)) (p41613 a b)) (p39406 a b)) (p23476 a b)) (p9080 a b)) (p39378 a b)) (p25761 a b)) (p40386 a b)) (p40377 a b)) rfl
theorem p41977 : (c6430 a b) * TCGen.eval a b TCGen.A = (c8208 a b) := tc_inv a b (p41976 a b)
theorem p41978 : (c7451 a b) * TCGen.eval a b TCGen.b = (c8209 a b) := rfl
theorem p41979 : (c8209 a b) * TCGen.eval a b TCGen.B = (c7451 a b) := tc_inv a b (p41978 a b)
theorem p41980 : (c8209 a b) * TCGen.eval a b TCGen.b = (c7470 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p36915 a b)) (p36909 a b)) (p5779 a b)) (p36863 a b)) (p40550 a b)) (p32977 a b)) (p41978 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c374 a b)) (p970 a b)) (p29784 a b)) (p29777 a b)) (p11682 a b)) (p9369 a b)) (p9367 a b)) (p9372 a b)) (p40537 a b)) rfl
theorem p41981 : (c7470 a b) * TCGen.eval a b TCGen.B = (c8209 a b) := tc_inv a b (p41980 a b)
theorem p41982 : (c7055 a b) * TCGen.eval a b TCGen.a = (c8210 a b) := rfl
theorem p41984 : (c8210 a b) * TCGen.eval a b TCGen.B = (c8211 a b) := rfl
theorem p41986 : (c8211 a b) * TCGen.eval a b TCGen.a = (c8212 a b) := rfl
theorem p41987 : (c8212 a b) * TCGen.eval a b TCGen.A = (c8211 a b) := tc_inv a b (p41986 a b)
theorem p41988 : (c8212 a b) * TCGen.eval a b TCGen.a = (c5321 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p3061 a b)) (p3063 a b)) (p10734 a b)) (p28179 a b)) (p41982 a b)) (p41984 a b)) (p41986 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p3117 a b)) (p3246 a b)) (p20295 a b)) (p20313 a b)) rfl
theorem p41989 : (c5321 a b) * TCGen.eval a b TCGen.A = (c8212 a b) := tc_inv a b (p41988 a b)
theorem p41990 : (c5461 a b) * TCGen.eval a b TCGen.B = (c8213 a b) := rfl
theorem p41992 : (c8213 a b) * TCGen.eval a b TCGen.a = (c8214 a b) := rfl
theorem p41994 : (c8214 a b) * TCGen.eval a b TCGen.a = (c8215 a b) := rfl
theorem p41995 : (c8215 a b) * TCGen.eval a b TCGen.A = (c8214 a b) := tc_inv a b (p41994 a b)
theorem p41996 : (c8215 a b) * TCGen.eval a b TCGen.a = (c8216 a b) := rfl
theorem p41998 : (c8216 a b) * TCGen.eval a b TCGen.B = (c8217 a b) := rfl
theorem p42000 : (c8217 a b) * TCGen.eval a b TCGen.a = (c5314 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p3061 a b)) (p3063 a b)) (p13647 a b)) (p3372 a b)) (p3374 a b)) (p38524 a b)) (p29759 a b)) (p41990 a b)) (p41992 a b)) (p41994 a b)) (p41996 a b)) (p41998 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p3117 a b)) (p3246 a b)) (p20295 a b)) rfl
theorem p42002 : (c1032 a b) * TCGen.eval a b TCGen.b = (c2412 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p3061 a b)) (p3063 a b)) (p3065 a b)) (p20461 a b)) (p20460 a b)) (p3067 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p3061 a b)) (p3352 a b)) (p5919 a b)) (p17599 a b)) (p17600 a b)) (p5917 a b)) (p17649 a b)) (p7912 a b)) (p7911 a b)) rfl
theorem p42003 : (c2412 a b) * TCGen.eval a b TCGen.B = (c1032 a b) := tc_inv a b (p42002 a b)
theorem p42004 : (c1031 a b) * TCGen.eval a b TCGen.b = (c8218 a b) := rfl
theorem p42005 : (c8218 a b) * TCGen.eval a b TCGen.B = (c1031 a b) := tc_inv a b (p42004 a b)
theorem p42006 : (c8218 a b) * TCGen.eval a b TCGen.a = (c8219 a b) := rfl
theorem p42007 : (c8219 a b) * TCGen.eval a b TCGen.A = (c8218 a b) := tc_inv a b (p42006 a b)
theorem p42008 : (c8219 a b) * TCGen.eval a b TCGen.a = (c8220 a b) := rfl
theorem p42009 : (c8220 a b) * TCGen.eval a b TCGen.A = (c8219 a b) := tc_inv a b (p42008 a b)
theorem p42010 : (c8220 a b) * TCGen.eval a b TCGen.b = (c7204 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p3061 a b)) (p3063 a b)) (p3065 a b)) (p42004 a b)) (p42006 a b)) (p42008 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p975 a b)) (p2841 a b)) (p2839 a b)) (p2837 a b)) (p2835 a b)) (p7744 a b)) (p22281 a b)) (p4788 a b)) (p30945 a b)) rfl
theorem p42011 : (c7204 a b) * TCGen.eval a b TCGen.B = (c8220 a b) := tc_inv a b (p42010 a b)
theorem p42012 : (c7054 a b) * TCGen.eval a b TCGen.a = (c1788 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p3061 a b)) (p3063 a b)) (p10734 a b)) (p10732 a b)) (p10731 a b)) (p28179 a b)) (p28177 a b)) (p28175 a b)) (p28174 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p3061 a b)) (p3115 a b)) (p13608 a b)) (p1099 a b)) (p1098 a b)) (p5673 a b)) rfl
theorem p42013 : (c7054 a b) = (c3220 a b) := tc_col_i a b (p42012 a b) (p10493 a b) rfl
theorem p42014 : (c3220 a b) = (c7054 a b) := tc_sym (p42013 a b)
theorem p42015 : (c7054 a b) = (c3220 a b) := tc_sym (p42014 a b)
theorem p42016 : (c3220 a b) = (c7054 a b) := tc_sym (p42015 a b)
theorem p42017 : (c3871 a b) = (c7053 a b) := tc_col a b (p42016 a b) (p12804 a b) (p28175 a b)
theorem p42018 : (c7053 a b) = (c3871 a b) := tc_sym (p42017 a b)
theorem p42019 : (c3220 a b) = (c7054 a b) := tc_sym (p42015 a b)
theorem p42020 : (c3221 a b) = (c7055 a b) := tc_col a b (p42019 a b) (p10495 a b) (p28176 a b)
theorem p42021 : (c7055 a b) = (c3221 a b) := tc_sym (p42020 a b)
theorem p42022 : (c3871 a b) = (c7053 a b) := tc_sym (p42018 a b)
theorem p42023 : (c3871 a b) * TCGen.eval a b TCGen.B = (c7052 a b) := tc_cong a b (p42022 a b) (p28173 a b) rfl
theorem p42025 : (c3221 a b) = (c7055 a b) := tc_sym (p42021 a b)
theorem p42026 : (c3222 a b) = (c8210 a b) := tc_col a b (p42025 a b) (p10497 a b) (p41982 a b)
theorem p42027 : (c8210 a b) = (c3222 a b) := tc_sym (p42026 a b)
theorem p42028 : (c3221 a b) = (c7055 a b) := tc_sym (p42021 a b)
theorem p42029 : (c3221 a b) * TCGen.eval a b TCGen.A = (c3314 a b) := tc_cong a b (p42028 a b) (p28178 a b) rfl
theorem p42030 : (c3314 a b) * TCGen.eval a b TCGen.a = (c3221 a b) := tc_inv a b (p42029 a b)
theorem p42031 : (c3222 a b) = (c8210 a b) := tc_sym (p42027 a b)
theorem p42032 : (c3222 a b) * TCGen.eval a b TCGen.B = (c8211 a b) := tc_cong a b (p42031 a b) (p41984 a b) rfl
theorem p42033 : (c8211 a b) * TCGen.eval a b TCGen.b = (c3222 a b) := tc_inv a b (p42032 a b)
theorem p42034 : (c3314 a b) * TCGen.eval a b TCGen.B = (c8221 a b) := rfl
theorem p42035 : (c8221 a b) * TCGen.eval a b TCGen.b = (c3314 a b) := tc_inv a b (p42034 a b)
theorem p42036 : (c8221 a b) * TCGen.eval a b TCGen.a = (c8222 a b) := rfl
theorem p42038 : (c8222 a b) * TCGen.eval a b TCGen.a = (c8223 a b) := rfl
theorem p42040 : (c8223 a b) * TCGen.eval a b TCGen.B = (c1571 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p3061 a b)) (p3063 a b)) (p10734 a b)) (p42034 a b)) (p42036 a b)) (p42038 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p3117 a b)) (p3255 a b)) (p2839 a b)) (p2837 a b)) (p11034 a b)) (p22437 a b)) (p22281 a b)) (p4788 a b)) (p4786 a b)) rfl
theorem p42042 : (c1885 a b) * TCGen.eval a b TCGen.a = (c8224 a b) := rfl
theorem p42043 : (c8224 a b) * TCGen.eval a b TCGen.A = (c1885 a b) := tc_inv a b (p42042 a b)
theorem p42044 : (c8224 a b) * TCGen.eval a b TCGen.b = (c8225 a b) := rfl
theorem p42045 : (c8225 a b) * TCGen.eval a b TCGen.B = (c8224 a b) := tc_inv a b (p42044 a b)
theorem p42046 : (c8225 a b) * TCGen.eval a b TCGen.a = (c8226 a b) := rfl
theorem p42047 : (c8226 a b) * TCGen.eval a b TCGen.A = (c8225 a b) := tc_inv a b (p42046 a b)
theorem p42048 : (c8226 a b) * TCGen.eval a b TCGen.B = (c8227 a b) := rfl
theorem p42049 : (c8227 a b) * TCGen.eval a b TCGen.b = (c8226 a b) := tc_inv a b (p42048 a b)
theorem p42050 : (c8227 a b) * TCGen.eval a b TCGen.a = (c5455 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p3061 a b)) (p3115 a b)) (p1199 a b)) (p5671 a b)) (p1184 a b)) (p5531 a b)) (p5535 a b)) (p29256 a b)) (p42042 a b)) (p42044 a b)) (p42046 a b)) (p42048 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p3117 a b)) (p3246 a b)) (p21173 a b)) rfl
theorem p42051 : (c5455 a b) * TCGen.eval a b TCGen.A = (c8227 a b) := tc_inv a b (p42050 a b)
theorem p42052 : (c4101 a b) * TCGen.eval a b TCGen.b = (c8228 a b) := rfl
theorem p42053 : (c8228 a b) * TCGen.eval a b TCGen.B = (c4101 a b) := tc_inv a b (p42052 a b)
theorem p42054 : (c8228 a b) * TCGen.eval a b TCGen.A = (c8229 a b) := rfl
theorem p42055 : (c8229 a b) * TCGen.eval a b TCGen.a = (c8228 a b) := tc_inv a b (p42054 a b)
theorem p42056 : (c8229 a b) * TCGen.eval a b TCGen.b = (c6369 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p3061 a b)) (p3115 a b)) (p13608 a b)) (p5673 a b)) (p13991 a b)) (p42052 a b)) (p42054 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p975 a b)) (p1076 a b)) (p2659 a b)) (p2750 a b)) (p2746 a b)) (p2665 a b)) (p21535 a b)) (p25353 a b)) rfl
theorem p42057 : (c6369 a b) * TCGen.eval a b TCGen.B = (c8229 a b) := tc_inv a b (p42056 a b)
theorem p42058 : (c5133 a b) * TCGen.eval a b TCGen.B = (c4535 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p3061 a b)) (p3115 a b)) (p13608 a b)) (p1100 a b)) (p1102 a b)) (p7449 a b)) (p7122 a b)) (p38675 a b)) (p38668 a b)) (p7498 a b)) (p17507 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p3117 a b)) (p3119 a b)) (p3269 a b)) (p15462 a b)) rfl
theorem p42059 : (c5133 a b) = (c4516 a b) := tc_col_i a b (p42058 a b) (p15458 a b) rfl
theorem p42060 : (c4516 a b) = (c5133 a b) := tc_sym (p42059 a b)
theorem p42061 : (c5133 a b) = (c4516 a b) := tc_sym (p42060 a b)
theorem p42062 : (c4516 a b) = (c5133 a b) := tc_sym (p42061 a b)
theorem p42063 : (c4517 a b) = (c2329 a b) := tc_col a b (p42062 a b) (p15398 a b) (p17508 a b)
theorem p42064 : (c2329 a b) = (c4517 a b) := tc_sym (p42063 a b)
theorem p42065 : (c4517 a b) = (c2329 a b) := tc_sym (p42064 a b)
theorem p42066 : (c4516 a b) = (c5133 a b) := tc_sym (p42061 a b)
theorem p42067 : (c4610 a b) = (c8127 a b) := tc_col a b (p42066 a b) (p15750 a b) (p41370 a b)
theorem p42068 : (c8127 a b) = (c4610 a b) := tc_sym (p42067 a b)
theorem p42069 : (c2329 a b) = (c4517 a b) := tc_sym (p42065 a b)
theorem p42070 : (c2329 a b) * TCGen.eval a b TCGen.A = (c4516 a b) := tc_cong a b (p42069 a b) (p15399 a b) rfl
theorem p42071 : (c4516 a b) * TCGen.eval a b TCGen.a = (c2329 a b) := tc_inv a b (p42070 a b)
theorem p42072 : (c2329 a b) = (c4517 a b) := tc_sym (p42065 a b)
theorem p42073 : (c2328 a b) = (c4518 a b) := tc_col a b (p42072 a b) (p7499 a b) (p15400 a b)
theorem p42074 : (c4518 a b) = (c2328 a b) := tc_sym (p42073 a b)
theorem p42075 : (c4610 a b) = (c8127 a b) := tc_sym (p42068 a b)
theorem p42076 : (c4610 a b) * TCGen.eval a b TCGen.A = (c8126 a b) := tc_cong a b (p42075 a b) (p41368 a b) rfl
theorem p42077 : (c8126 a b) * TCGen.eval a b TCGen.a = (c4610 a b) := tc_inv a b (p42076 a b)
theorem p42078 : (c2328 a b) = (c4518 a b) := tc_sym (p42074 a b)
theorem p42079 : (c8150 a b) = (c4519 a b) := tc_col a b (p42078 a b) (p41663 a b) (p15402 a b)
theorem p42080 : (c4519 a b) = (c8150 a b) := tc_sym (p42079 a b)
theorem p42081 : (c8150 a b) = (c4519 a b) := tc_sym (p42080 a b)
theorem p42082 : (c4519 a b) = (c8150 a b) := tc_sym (p42081 a b)
theorem p42083 : (c1148 a b) = (c8151 a b) := tc_col a b (p42082 a b) (p15404 a b) (p41665 a b)
theorem p42084 : (c8151 a b) = (c1148 a b) := tc_sym (p42083 a b)
theorem p42085 : (c4519 a b) = (c8150 a b) := tc_sym (p42081 a b)
theorem p42086 : (c4519 a b) * TCGen.eval a b TCGen.A = (c2328 a b) := tc_cong a b (p42085 a b) (p41664 a b) rfl
theorem p42087 : (c2328 a b) * TCGen.eval a b TCGen.a = (c4519 a b) := tc_inv a b (p42086 a b)
theorem p42088 : (c1148 a b) = (c8151 a b) := tc_sym (p42084 a b)
theorem p42089 : (c4466 a b) = (c8152 a b) := tc_col a b (p42088 a b) (p35948 a b) (p41667 a b)
theorem p42090 : (c8152 a b) = (c4466 a b) := tc_sym (p42089 a b)
theorem p42091 : (c1148 a b) = (c8151 a b) := tc_sym (p42084 a b)
theorem p42092 : (c1149 a b) = (c8156 a b) := tc_col a b (p42091 a b) (p3388 a b) (p41677 a b)
theorem p42093 : (c8156 a b) = (c1149 a b) := tc_sym (p42092 a b)
theorem p42094 : (c4466 a b) = (c8152 a b) := tc_sym (p42090 a b)
theorem p42095 : (c4467 a b) = (c8153 a b) := tc_col a b (p42094 a b) (p15240 a b) (p41669 a b)
theorem p42096 : (c8153 a b) = (c4467 a b) := tc_sym (p42095 a b)
theorem p42097 : (c1149 a b) = (c8156 a b) := tc_sym (p42093 a b)
theorem p42098 : (c4467 a b) = (c8157 a b) := tc_col a b (p42097 a b) (p15243 a b) (p41679 a b)
theorem p42099 : (c8157 a b) = (c4467 a b) := tc_sym (p42098 a b)
theorem p42100 : (c4467 a b) = (c8153 a b) := tc_sym (p42096 a b)
theorem p42101 : (c4658 a b) = (c8154 a b) := tc_col a b (p42100 a b) (p16086 a b) (p41671 a b)
theorem p42102 : (c8154 a b) = (c4658 a b) := tc_sym (p42101 a b)
theorem p42103 : (c4467 a b) = (c8157 a b) := tc_sym (p42099 a b)
theorem p42104 : (c4658 a b) = (c8158 a b) := tc_col a b (p42103 a b) (p16086 a b) (p41681 a b)
theorem p42105 : (c8158 a b) = (c4658 a b) := tc_sym (p42104 a b)
theorem p42106 : (c4658 a b) = (c8154 a b) := tc_sym (p42102 a b)
theorem p42107 : (c4658 a b) * TCGen.eval a b TCGen.a = (c8155 a b) := tc_cong a b (p42106 a b) (p41673 a b) rfl
theorem p42108 : (c8155 a b) * TCGen.eval a b TCGen.A = (c4658 a b) := tc_inv a b (p42107 a b)
theorem p42109 : (c4658 a b) = (c8158 a b) := tc_sym (p42105 a b)
theorem p42110 : (c8155 a b) = (c8159 a b) := tc_col a b (p42109 a b) (p42107 a b) (p41683 a b)
theorem p42111 : (c8159 a b) = (c8155 a b) := tc_sym (p42110 a b)
theorem p42112 : (c8155 a b) = (c8159 a b) := tc_sym (p42111 a b)
theorem p42113 : (c8155 a b) * TCGen.eval a b TCGen.B = (c8160 a b) := tc_cong a b (p42112 a b) (p41685 a b) rfl
theorem p42115 : (c1134 a b) * TCGen.eval a b TCGen.b = (c8230 a b) := rfl
theorem p42116 : (c8230 a b) * TCGen.eval a b TCGen.B = (c1134 a b) := tc_inv a b (p42115 a b)
theorem p42117 : (c8230 a b) * TCGen.eval a b TCGen.b = (c8231 a b) := rfl
theorem p42118 : (c8231 a b) * TCGen.eval a b TCGen.B = (c8230 a b) := tc_inv a b (p42117 a b)
theorem p42119 : (c8231 a b) * TCGen.eval a b TCGen.a = (c8232 a b) := rfl
theorem p42120 : (c8232 a b) * TCGen.eval a b TCGen.A = (c8231 a b) := tc_inv a b (p42119 a b)
theorem p42121 : (c8232 a b) * TCGen.eval a b TCGen.b = (c5454 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p3061 a b)) (p3115 a b)) (p5677 a b)) (p3399 a b)) (p3354 a b)) (p3356 a b)) (p42115 a b)) (p42117 a b)) (p42119 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c376 a b)) (p975 a b)) (p2841 a b)) (p3256 a b)) (p3246 a b)) (p21173 a b)) (p21171 a b)) rfl
theorem p42122 : (c5454 a b) * TCGen.eval a b TCGen.B = (c8232 a b) := tc_inv a b (p42121 a b)
theorem p42123 : (c2163 a b) * TCGen.eval a b TCGen.B = (c8233 a b) := rfl
theorem p42124 : (c8233 a b) * TCGen.eval a b TCGen.b = (c2163 a b) := tc_inv a b (p42123 a b)
theorem p42126 : (c4559 a b) * TCGen.eval a b TCGen.a = (c1141 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b, TCGen.a, TCGen.b] [TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p977 a b)) (p3117 a b)) (p3119 a b)) (p3263 a b)) (p15511 a b)) (p15513 a b)) (path_step a b (path_nil a b (c377 a b)) (p3372 a b)) rfl
theorem p42127 : (c4559 a b) = (c5461 a b) := tc_col_i a b (p42126 a b) (p21189 a b) rfl
theorem p42128 : (c5461 a b) = (c4559 a b) := tc_sym (p42127 a b)
theorem p42129 : (c4559 a b) = (c5461 a b) := tc_sym (p42128 a b)
theorem p42130 : (c4559 a b) * TCGen.eval a b TCGen.a = (c1141 a b) := tc_cong a b (p42129 a b) (p21188 a b) rfl
theorem p42131 : (c1141 a b) * TCGen.eval a b TCGen.A = (c4559 a b) := tc_inv a b (p42130 a b)
theorem p42132 : (c4559 a b) = (c5461 a b) := tc_sym (p42128 a b)
theorem p42133 : (c4560 a b) = (c6002 a b) := tc_col a b (p42132 a b) (p15515 a b) (p29758 a b)
theorem p42134 : (c6002 a b) = (c4560 a b) := tc_sym (p42133 a b)
theorem p42135 : (c4559 a b) = (c5461 a b) := tc_sym (p42128 a b)
theorem p42136 : (c4559 a b) * TCGen.eval a b TCGen.b = (c5460 a b) := tc_cong a b (p42135 a b) (p21187 a b) rfl
theorem p42137 : (c5460 a b) * TCGen.eval a b TCGen.B = (c4559 a b) := tc_inv a b (p42136 a b)
theorem p42138 : (c4559 a b) = (c5461 a b) := tc_sym (p42128 a b)
theorem p42139 : (c4558 a b) = (c8213 a b) := tc_col a b (p42138 a b) (p15514 a b) (p41990 a b)
theorem p42140 : (c8213 a b) = (c4558 a b) := tc_sym (p42139 a b)
theorem p42141 : (c4560 a b) = (c6002 a b) := tc_sym (p42134 a b)
theorem p42142 : (c4560 a b) * TCGen.eval a b TCGen.A = (c1142 a b) := tc_cong a b (p42141 a b) (p38523 a b) rfl
theorem p42143 : (c1142 a b) * TCGen.eval a b TCGen.a = (c4560 a b) := tc_inv a b (p42142 a b)
theorem p42144 : (c4560 a b) = (c6002 a b) := tc_sym (p42134 a b)
theorem p42145 : (c4560 a b) * TCGen.eval a b TCGen.b = (c6104 a b) := tc_cong a b (p42144 a b) (p38526 a b) rfl
theorem p42146 : (c6104 a b) * TCGen.eval a b TCGen.B = (c4560 a b) := tc_inv a b (p42145 a b)
theorem p42147 : (c4560 a b) = (c6002 a b) := tc_sym (p42134 a b)
theorem p42148 : (c4561 a b) = (c4436 a b) := tc_col a b (p42147 a b) (p15517 a b) (p34374 a b)
theorem p42149 : (c4436 a b) = (c4561 a b) := tc_sym (p42148 a b)
theorem p42150 : (c4561 a b) = (c4436 a b) := tc_sym (p42149 a b)
theorem p42151 : (c4558 a b) = (c8213 a b) := tc_sym (p42140 a b)
theorem p42152 : (c4558 a b) * TCGen.eval a b TCGen.a = (c8214 a b) := tc_cong a b (p42151 a b) (p41992 a b) rfl
theorem p42153 : (c8214 a b) * TCGen.eval a b TCGen.A = (c4558 a b) := tc_inv a b (p42152 a b)
theorem p42154 : (c4436 a b) = (c4561 a b) := tc_sym (p42150 a b)
theorem p42155 : (c4496 a b) = (c4562 a b) := tc_col a b (p42154 a b) (p35574 a b) (p15519 a b)
theorem p42156 : (c4562 a b) = (c4496 a b) := tc_sym (p42155 a b)
theorem p42157 : (c4436 a b) = (c4561 a b) := tc_sym (p42150 a b)
theorem p42158 : (c4436 a b) * TCGen.eval a b TCGen.b = (c4560 a b) := tc_cong a b (p42157 a b) (p15518 a b) rfl
theorem p42159 : (c4560 a b) * TCGen.eval a b TCGen.B = (c4436 a b) := tc_inv a b (p42158 a b)
theorem p42160 : (c4496 a b) = (c4562 a b) := tc_sym (p42156 a b)
theorem p42161 : (c2540 a b) = (c4563 a b) := tc_col a b (p42160 a b) (p35390 a b) (p15521 a b)
theorem p42162 : (c4563 a b) = (c2540 a b) := tc_sym (p42161 a b)
theorem p42163 : (c2540 a b) = (c4563 a b) := tc_sym (p42162 a b)
theorem p42164 : (c2370 a b) = (c4564 a b) := tc_col a b (p42163 a b) (p8339 a b) (p15523 a b)
theorem p42165 : (c4564 a b) = (c2370 a b) := tc_sym (p42164 a b)
theorem p42166 : (c2370 a b) = (c4564 a b) := tc_sym (p42165 a b)
theorem p42167 : (c2248 a b) = (c4565 a b) := tc_col a b (p42166 a b) (p7607 a b) (p15525 a b)
theorem p42168 : (c4565 a b) = (c2248 a b) := tc_sym (p42167 a b)
theorem p42169 : (c2248 a b) = (c4565 a b) := tc_sym (p42168 a b)
theorem p42170 : (c2249 a b) = (c4392 a b) := tc_col a b (p42169 a b) (p7125 a b) (p15527 a b)
theorem p42171 : (c4392 a b) = (c2249 a b) := tc_sym (p42170 a b)
theorem p42172 : (c2249 a b) = (c4392 a b) := tc_sym (p42171 a b)
theorem p42173 : (c2249 a b) * TCGen.eval a b TCGen.b = (c2125 a b) := tc_cong a b (p42172 a b) (p38775 a b) rfl
theorem p42174 : (c2125 a b) * TCGen.eval a b TCGen.B = (c2249 a b) := tc_inv a b (p42173 a b)
theorem p42175 : (c2249 a b) = (c4392 a b) := tc_sym (p42171 a b)
theorem p42176 : (c2250 a b) = (c4393 a b) := tc_col a b (p42175 a b) (p7127 a b) (p15026 a b)
theorem p42177 : (c4393 a b) = (c2250 a b) := tc_sym (p42176 a b)
theorem p42178 : (c2250 a b) = (c4393 a b) := tc_sym (p42177 a b)
theorem p42179 : (c2251 a b) = (c4382 a b) := tc_col a b (p42178 a b) (p7129 a b) (p15028 a b)
theorem p42180 : (c4382 a b) = (c2251 a b) := tc_sym (p42179 a b)
theorem p42181 : (c2251 a b) = (c4382 a b) := tc_sym (p42180 a b)
theorem p42182 : (c2251 a b) * TCGen.eval a b TCGen.B = (c3899 a b) := tc_cong a b (p42181 a b) (p19721 a b) rfl
theorem p42183 : (c3899 a b) * TCGen.eval a b TCGen.b = (c2251 a b) := tc_inv a b (p42182 a b)
theorem p42184 : (c2994 a b) * TCGen.eval a b TCGen.b = (c5507 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p977 a b)) (p3117 a b)) (p3255 a b)) (p3071 a b)) (p3392 a b)) (p3394 a b)) (p9818 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p3372 a b)) (p21215 a b)) (p32616 a b)) (p21556 a b)) rfl
theorem p42185 : (c5507 a b) * TCGen.eval a b TCGen.B = (c2994 a b) := tc_inv a b (p42184 a b)
theorem p42186 : (c2993 a b) * TCGen.eval a b TCGen.B = (c5508 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p977 a b)) (p975 a b)) (p2841 a b)) (p3071 a b)) (p3135 a b)) (p3397 a b)) (p9818 a b)) (p9816 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p978 a b)) (p27743 a b)) (p32616 a b)) rfl
theorem p42187 : (c2993 a b) = (c6990 a b) := tc_col_i a b (p42186 a b) (p32618 a b) rfl
theorem p42188 : (c6990 a b) = (c2993 a b) := tc_sym (p42187 a b)
theorem p42189 : (c2993 a b) = (c6990 a b) := tc_sym (p42188 a b)
theorem p42190 : (c2993 a b) * TCGen.eval a b TCGen.a = (c7002 a b) := tc_cong a b (p42189 a b) (p27965 a b) rfl
theorem p42191 : (c7002 a b) * TCGen.eval a b TCGen.A = (c2993 a b) := tc_inv a b (p42190 a b)
theorem p42192 : (c2993 a b) = (c6990 a b) := tc_sym (p42188 a b)
theorem p42193 : (c2992 a b) = (c6988 a b) := tc_col a b (p42192 a b) (p9814 a b) (p27936 a b)
theorem p42194 : (c6988 a b) = (c2992 a b) := tc_sym (p42193 a b)
theorem p42195 : (c2993 a b) = (c6990 a b) := tc_sym (p42188 a b)
theorem p42196 : (c2993 a b) * TCGen.eval a b TCGen.B = (c5508 a b) := tc_cong a b (p42195 a b) (p32619 a b) rfl
theorem p42197 : (c5508 a b) * TCGen.eval a b TCGen.b = (c2993 a b) := tc_inv a b (p42196 a b)
theorem p42198 : (c2992 a b) = (c6988 a b) := tc_sym (p42194 a b)
theorem p42199 : (c2992 a b) * TCGen.eval a b TCGen.A = (c6989 a b) := tc_cong a b (p42198 a b) (p27933 a b) rfl
theorem p42200 : (c6989 a b) * TCGen.eval a b TCGen.a = (c2992 a b) := tc_inv a b (p42199 a b)
theorem p42201 : (c2992 a b) = (c6988 a b) := tc_sym (p42194 a b)
theorem p42202 : (c2992 a b) * TCGen.eval a b TCGen.b = (c6918 a b) := tc_cong a b (p42201 a b) (p27932 a b) rfl
theorem p42203 : (c6918 a b) * TCGen.eval a b TCGen.B = (c2992 a b) := tc_inv a b (p42202 a b)
theorem p42204 : (c5335 a b) * TCGen.eval a b TCGen.b = (c8234 a b) := rfl
theorem p42205 : (c8234 a b) * TCGen.eval a b TCGen.B = (c5335 a b) := tc_inv a b (p42204 a b)
theorem p42206 : (c8234 a b) * TCGen.eval a b TCGen.a = (c8235 a b) := rfl
theorem p42207 : (c8235 a b) * TCGen.eval a b TCGen.A = (c8234 a b) := tc_inv a b (p42206 a b)
theorem p42208 : (c8235 a b) * TCGen.eval a b TCGen.a = (c8236 a b) := rfl
theorem p42209 : (c8236 a b) * TCGen.eval a b TCGen.A = (c8235 a b) := tc_inv a b (p42208 a b)
theorem p42210 : (c8236 a b) * TCGen.eval a b TCGen.a = (c6968 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p977 a b)) (p3061 a b)) (p3063 a b)) (p3065 a b)) (p3067 a b)) (p3069 a b)) (p20458 a b)) (p42204 a b)) (p42206 a b)) (p42208 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p3372 a b)) (p42131 a b)) (p15515 a b)) (p42142 a b)) (p27884 a b)) rfl
theorem p42211 : (c6968 a b) * TCGen.eval a b TCGen.A = (c8236 a b) := tc_inv a b (p42210 a b)
theorem p42212 : (c3222 a b) * TCGen.eval a b TCGen.a = (c3313 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p977 a b)) (p3061 a b)) (p3063 a b)) (p10734 a b)) (p42030 a b)) (p10497 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p978 a b)) (p3334 a b)) (p553 a b)) (p23290 a b)) (p982 a b)) (p984 a b)) (p8622 a b)) (p8619 a b)) (p10729 a b)) rfl
theorem p42213 : (c3222 a b) = (c6979 a b) := tc_col_i a b (p42212 a b) (p27910 a b) rfl
theorem p42214 : (c6979 a b) = (c3222 a b) := tc_sym (p42213 a b)
theorem p42215 : (c3222 a b) = (c6979 a b) := tc_sym (p42214 a b)
theorem p42216 : (c3222 a b) * TCGen.eval a b TCGen.a = (c3313 a b) := tc_cong a b (p42215 a b) (p27911 a b) rfl
theorem p42217 : (c3313 a b) * TCGen.eval a b TCGen.A = (c3222 a b) := tc_inv a b (p42216 a b)
theorem p42218 : (c5108 a b) * TCGen.eval a b TCGen.a = (c8237 a b) := rfl
theorem p42219 : (c8237 a b) * TCGen.eval a b TCGen.A = (c5108 a b) := tc_inv a b (p42218 a b)
theorem p42220 : (c8237 a b) * TCGen.eval a b TCGen.a = (c8238 a b) := rfl
theorem p42221 : (c8238 a b) * TCGen.eval a b TCGen.A = (c8237 a b) := tc_inv a b (p42220 a b)
theorem p42222 : (c8238 a b) * TCGen.eval a b TCGen.b = (c8239 a b) := rfl
theorem p42223 : (c8239 a b) * TCGen.eval a b TCGen.B = (c8238 a b) := tc_inv a b (p42222 a b)
theorem p42224 : (c8239 a b) * TCGen.eval a b TCGen.b = (c5509 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p977 a b)) (p3061 a b)) (p3115 a b)) (p5677 a b)) (p17558 a b)) (p6968 a b)) (p6970 a b)) (p41722 a b)) (p42218 a b)) (p42220 a b)) (p42222 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p3372 a b)) (p21215 a b)) (p32616 a b)) (p21557 a b)) rfl
theorem p42225 : (c5509 a b) * TCGen.eval a b TCGen.B = (c8239 a b) := tc_inv a b (p42224 a b)
theorem p42226 : (c8238 a b) * TCGen.eval a b TCGen.B = (c5510 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p977 a b)) (p3061 a b)) (p3352 a b)) (p3398 a b)) (p17558 a b)) (p6968 a b)) (p17613 a b)) (p17615 a b)) (p42218 a b)) (p42220 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p978 a b)) (p27743 a b)) (p32616 a b)) (p21557 a b)) (p21559 a b)) rfl
theorem p42227 : (c5510 a b) * TCGen.eval a b TCGen.b = (c8238 a b) := tc_inv a b (p42226 a b)
theorem p42228 : (c4125 a b) * TCGen.eval a b TCGen.a = (c8240 a b) := rfl
theorem p42229 : (c8240 a b) * TCGen.eval a b TCGen.A = (c4125 a b) := tc_inv a b (p42228 a b)
theorem p42230 : (c8240 a b) * TCGen.eval a b TCGen.b = (c3561 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p977 a b)) (p3117 a b)) (p3119 a b)) (p3269 a b)) (p8351 a b)) (p35756 a b)) (p36219 a b)) (p36179 a b)) (p42228 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p978 a b)) (p3334 a b)) (p27729 a b)) (p38781 a b)) (p22077 a b)) (p30172 a b)) rfl
theorem p42231 : (c3561 a b) * TCGen.eval a b TCGen.B = (c8240 a b) := tc_inv a b (p42230 a b)
theorem p42232 : (c3782 a b) * TCGen.eval a b TCGen.a = (c8241 a b) := rfl
theorem p42233 : (c8241 a b) * TCGen.eval a b TCGen.A = (c3782 a b) := tc_inv a b (p42232 a b)
theorem p42234 : (c8241 a b) * TCGen.eval a b TCGen.b = (c8242 a b) := rfl
theorem p42235 : (c8242 a b) * TCGen.eval a b TCGen.B = (c8241 a b) := tc_inv a b (p42234 a b)
theorem p42236 : (c8242 a b) * TCGen.eval a b TCGen.A = (c8243 a b) := rfl
theorem p42237 : (c8243 a b) * TCGen.eval a b TCGen.a = (c8242 a b) := tc_inv a b (p42236 a b)
theorem p42238 : (c8243 a b) * TCGen.eval a b TCGen.b = (c8236 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p977 a b)) (p3117 a b)) (p3246 a b)) (p41189 a b)) (p7022 a b)) (p6484 a b)) (p7210 a b)) (p12488 a b)) (p42232 a b)) (p42234 a b)) (p42236 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p3372 a b)) (p3374 a b)) (p27884 a b)) (p42211 a b)) rfl
theorem p42239 : (c8236 a b) * TCGen.eval a b TCGen.B = (c8243 a b) := tc_inv a b (p42238 a b)
theorem p42240 : (c5455 a b) * TCGen.eval a b TCGen.a = (c8244 a b) := rfl
theorem p42241 : (c8244 a b) * TCGen.eval a b TCGen.A = (c5455 a b) := tc_inv a b (p42240 a b)
theorem p42242 : (c8244 a b) * TCGen.eval a b TCGen.b = (c7663 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p977 a b)) (p3117 a b)) (p3246 a b)) (p21173 a b)) (p42240 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p978 a b)) (p980 a b)) (p28027 a b)) (p7678 a b)) (p7531 a b)) (p7336 a b)) (p38675 a b)) (p3386 a b)) (p35948 a b)) (p35941 a b)) rfl
theorem p42243 : (c7663 a b) * TCGen.eval a b TCGen.B = (c8244 a b) := tc_inv a b (p42242 a b)
theorem p42244 : (c8058 a b) * TCGen.eval a b TCGen.B = (c5460 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p977 a b)) (p975 a b)) (p2841 a b)) (p3256 a b)) (p3119 a b)) (p3269 a b)) (p3271 a b)) (p3266 a b)) (p15511 a b)) (p40203 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c377 a b)) (p978 a b)) (p27743 a b)) (p21214 a b)) (p42131 a b)) (p42136 a b)) rfl
theorem p42245 : (c5460 a b) * TCGen.eval a b TCGen.b = (c8058 a b) := tc_inv a b (p42244 a b)
theorem p42246 : (c6972 a b) * TCGen.eval a b TCGen.b = (c2192 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c378 a b)) (p980 a b)) (p23289 a b)) (p31383 a b)) (p6363 a b)) (p31403 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c378 a b)) (p979 a b)) (p13648 a b)) (p3064 a b)) (p3352 a b)) (p5919 a b)) (p17599 a b)) rfl
theorem p42247 : (c6972 a b) = (c5643 a b) := tc_col_i a b (p42246 a b) (p22017 a b) rfl
theorem p42248 : (c5643 a b) = (c6972 a b) := tc_sym (p42247 a b)
theorem p42249 : (c6972 a b) = (c5643 a b) := tc_sym (p42248 a b)
theorem p42250 : (c5643 a b) = (c6972 a b) := tc_sym (p42249 a b)
theorem p42251 : (c5642 a b) = (c6973 a b) := tc_col a b (p42250 a b) (p22015 a b) (p27896 a b)
theorem p42252 : (c6973 a b) = (c5642 a b) := tc_sym (p42251 a b)
theorem p42253 : (c5643 a b) = (c6972 a b) := tc_sym (p42249 a b)
theorem p42254 : (c6925 a b) = (c2017 a b) := tc_col a b (p42253 a b) (p41300 a b) (p31404 a b)
theorem p42255 : (c2017 a b) = (c6925 a b) := tc_sym (p42254 a b)
theorem p42256 : (c6925 a b) = (c2017 a b) := tc_sym (p42255 a b)
theorem p42257 : (c5642 a b) = (c6973 a b) := tc_sym (p42252 a b)
theorem p42258 : (c3960 a b) = (c6974 a b) := tc_col a b (p42257 a b) (p41312 a b) (p27898 a b)
theorem p42259 : (c6974 a b) = (c3960 a b) := tc_sym (p42258 a b)
theorem p42260 : (c2017 a b) = (c6925 a b) := tc_sym (p42256 a b)
theorem p42261 : (c2017 a b) * TCGen.eval a b TCGen.a = (c5643 a b) := tc_cong a b (p42260 a b) (p41301 a b) rfl
theorem p42262 : (c5643 a b) * TCGen.eval a b TCGen.A = (c2017 a b) := tc_inv a b (p42261 a b)
theorem p42263 : (c2017 a b) = (c6925 a b) := tc_sym (p42256 a b)
theorem p42264 : (c2017 a b) * TCGen.eval a b TCGen.b = (c6924 a b) := tc_cong a b (p42263 a b) (p27767 a b) rfl
theorem p42265 : (c6924 a b) * TCGen.eval a b TCGen.B = (c2017 a b) := tc_inv a b (p42264 a b)
theorem p42266 : (c3960 a b) = (c6974 a b) := tc_sym (p42259 a b)
theorem p42267 : (c6960 a b) = (c6975 a b) := tc_col a b (p42266 a b) (p27860 a b) (p27900 a b)
theorem p42268 : (c6975 a b) = (c6960 a b) := tc_sym (p42267 a b)
theorem p42269 : (c6960 a b) = (c6975 a b) := tc_sym (p42268 a b)
theorem p42270 : (c6960 a b) * TCGen.eval a b TCGen.a = (c6976 a b) := tc_cong a b (p42269 a b) (p27902 a b) rfl
theorem p42271 : (c6976 a b) * TCGen.eval a b TCGen.A = (c6960 a b) := tc_inv a b (p42270 a b)
theorem p42272 : (c6980 a b) * TCGen.eval a b TCGen.b = (c8056 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c378 a b)) (p980 a b)) (p982 a b)) (p28039 a b)) (p28035 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c378 a b)) (p979 a b)) (p3372 a b)) (p42131 a b)) (p15514 a b)) (p40203 a b)) (p40201 a b)) (p40199 a b)) rfl
theorem p42274 : (c6980 a b) * TCGen.eval a b TCGen.B = (c8245 a b) := rfl
theorem p42276 : (c8245 a b) * TCGen.eval a b TCGen.B = (c8057 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c378 a b)) (p980 a b)) (p28027 a b)) (p7677 a b)) (p28035 a b)) (p42274 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c378 a b)) (p27743 a b)) (p21214 a b)) (p42131 a b)) (p42136 a b)) (p42245 a b)) (p40201 a b)) rfl
theorem p42278 : (c6959 a b) * TCGen.eval a b TCGen.a = (c8246 a b) := rfl
theorem p42280 : (c8246 a b) * TCGen.eval a b TCGen.B = (c8247 a b) := rfl
theorem p42282 : (c8247 a b) * TCGen.eval a b TCGen.a = (c8248 a b) := rfl
theorem p42284 : (c8248 a b) * TCGen.eval a b TCGen.a = (c6927 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c378 a b)) (p980 a b)) (p23289 a b)) (p552 a b)) (p27729 a b)) (p27716 a b)) (p27858 a b)) (p42278 a b)) (p42280 a b)) (p42282 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c378 a b)) (p27743 a b)) (p32616 a b)) (p21557 a b)) (p38433 a b)) (p38439 a b)) (p27772 a b)) rfl
theorem p42286 : (c6924 a b) * TCGen.eval a b TCGen.a = (c8249 a b) := rfl
theorem p42287 : (c8249 a b) * TCGen.eval a b TCGen.A = (c6924 a b) := tc_inv a b (p42286 a b)
theorem p42288 : (c8249 a b) * TCGen.eval a b TCGen.b = (c2335 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c378 a b)) (p980 a b)) (p23289 a b)) (p31383 a b)) (p41310 a b)) (p41309 a b)) (p6363 a b)) (p42264 a b)) (p27765 a b)) (p27764 a b)) (p42286 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c378 a b)) (p980 a b)) (p28027 a b)) (p7678 a b)) (p7517 a b)) (p7516 a b)) rfl
theorem p42289 : (c2335 a b) * TCGen.eval a b TCGen.B = (c8249 a b) := tc_inv a b (p42288 a b)
theorem p42290 : (c6292 a b) * TCGen.eval a b TCGen.b = (c8250 a b) := rfl
theorem p42292 : (c8250 a b) * TCGen.eval a b TCGen.a = (c8251 a b) := rfl
theorem p42294 : (c8251 a b) * TCGen.eval a b TCGen.B = (c8252 a b) := rfl
theorem p42295 : (c8252 a b) * TCGen.eval a b TCGen.b = (c8251 a b) := tc_inv a b (p42294 a b)
theorem p42296 : (c8252 a b) * TCGen.eval a b TCGen.a = (c4356 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c378 a b)) (p980 a b)) (p982 a b)) (p13810 a b)) (p24866 a b)) (p24918 a b)) (p42290 a b)) (p42292 a b)) (p42294 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c378 a b)) (p27743 a b)) (p32616 a b)) (p21556 a b)) (p29130 a b)) (p35565 a b)) (p14888 a b)) (p14886 a b)) rfl
theorem p42297 : (c4356 a b) * TCGen.eval a b TCGen.A = (c8252 a b) := tc_inv a b (p42296 a b)
theorem p42298 : (c6918 a b) * TCGen.eval a b TCGen.b = (c8253 a b) := rfl
theorem p42300 : (c8253 a b) * TCGen.eval a b TCGen.b = (c2991 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c378 a b)) (p980 a b)) (p982 a b)) (p28039 a b)) (p7676 a b)) (p28020 a b)) (p42298 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c378 a b)) (p979 a b)) (p3372 a b)) (p21215 a b)) (p32616 a b)) (p21556 a b)) (p42185 a b)) (p9816 a b)) (p9814 a b)) (p9812 a b)) rfl
theorem p42302 : (c6273 a b) * TCGen.eval a b TCGen.B = (c8254 a b) := rfl
theorem p42303 : (c8254 a b) * TCGen.eval a b TCGen.b = (c6273 a b) := tc_inv a b (p42302 a b)
theorem p42304 : (c8254 a b) * TCGen.eval a b TCGen.B = (c8255 a b) := rfl
theorem p42305 : (c8255 a b) * TCGen.eval a b TCGen.b = (c8254 a b) := tc_inv a b (p42304 a b)
theorem p42306 : (c8255 a b) * TCGen.eval a b TCGen.a = (c8256 a b) := rfl
theorem p42308 : (c8256 a b) * TCGen.eval a b TCGen.B = (c8218 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c378 a b)) (p980 a b)) (p28027 a b)) (p7677 a b)) (p28038 a b)) (p13810 a b)) (p24866 a b)) (p42302 a b)) (p42304 a b)) (p42306 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c378 a b)) (p27743 a b)) (p21214 a b)) (p3373 a b)) (p13648 a b)) (p3065 a b)) (p42004 a b)) rfl
theorem p42310 : (c3313 a b) * TCGen.eval a b TCGen.b = (c8257 a b) := rfl
theorem p42311 : (c8257 a b) * TCGen.eval a b TCGen.B = (c3313 a b) := tc_inv a b (p42310 a b)
theorem p42313 : (c6959 a b) * TCGen.eval a b TCGen.B = (c8258 a b) := rfl
theorem p42314 : (c8258 a b) * TCGen.eval a b TCGen.b = (c6959 a b) := tc_inv a b (p42313 a b)
theorem p42315 : (c8258 a b) * TCGen.eval a b TCGen.a = (c1869 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c379 a b)) (p23289 a b)) (p552 a b)) (p27729 a b)) (p27716 a b)) (p27858 a b)) (p42313 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c379 a b)) (p982 a b)) (p984 a b)) (p8622 a b)) (p38898 a b)) (p5796 a b)) rfl
theorem p42316 : (c1869 a b) * TCGen.eval a b TCGen.A = (c8258 a b) := tc_inv a b (p42315 a b)
theorem p42317 : (c6875 a b) * TCGen.eval a b TCGen.B = (c8259 a b) := rfl
theorem p42318 : (c8259 a b) * TCGen.eval a b TCGen.b = (c6875 a b) := tc_inv a b (p42317 a b)
theorem p42319 : (c8259 a b) * TCGen.eval a b TCGen.a = (c8260 a b) := rfl
theorem p42320 : (c8260 a b) * TCGen.eval a b TCGen.A = (c8259 a b) := tc_inv a b (p42319 a b)
theorem p42321 : (c8260 a b) * TCGen.eval a b TCGen.B = (c8261 a b) := rfl
theorem p42322 : (c8261 a b) * TCGen.eval a b TCGen.b = (c8260 a b) := tc_inv a b (p42321 a b)
theorem p42323 : (c8261 a b) * TCGen.eval a b TCGen.B = (c2394 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c379 a b)) (p23289 a b)) (p551 a b)) (p31352 a b)) (p6366 a b)) (p38469 a b)) (p42317 a b)) (p42319 a b)) (p42321 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c379 a b)) (p982 a b)) (p28039 a b)) (p7675 a b)) rfl
theorem p42324 : (c2394 a b) * TCGen.eval a b TCGen.b = (c8261 a b) := tc_inv a b (p42323 a b)
theorem p42325 : (c7002 a b) * TCGen.eval a b TCGen.a = (c8262 a b) := rfl
theorem p42326 : (c8262 a b) * TCGen.eval a b TCGen.A = (c7002 a b) := tc_inv a b (p42325 a b)
theorem p42327 : (c8262 a b) * TCGen.eval a b TCGen.a = (c8263 a b) := rfl
theorem p42328 : (c8263 a b) * TCGen.eval a b TCGen.A = (c8262 a b) := tc_inv a b (p42327 a b)
theorem p42329 : (c8263 a b) * TCGen.eval a b TCGen.b = (c1498 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c379 a b)) (p23289 a b)) (p552 a b)) (p3335 a b)) (p27743 a b)) (p38459 a b)) (p38432 a b)) (p21558 a b)) (p42197 a b)) (p42190 a b)) (p42325 a b)) (p42327 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c379 a b)) (p28027 a b)) (p7678 a b)) (p7517 a b)) (p4515 a b)) rfl
theorem p42330 : (c1498 a b) * TCGen.eval a b TCGen.B = (c8263 a b) := tc_inv a b (p42329 a b)
theorem p42331 : (c7092 a b) * TCGen.eval a b TCGen.b = (c8264 a b) := rfl
theorem p42333 : (c8264 a b) * TCGen.eval a b TCGen.b = (c8265 a b) := rfl
theorem p42335 : (c8265 a b) * TCGen.eval a b TCGen.a = (c8266 a b) := rfl
theorem p42336 : (c8266 a b) * TCGen.eval a b TCGen.A = (c8265 a b) := tc_inv a b (p42335 a b)
theorem p42337 : (c8266 a b) * TCGen.eval a b TCGen.a = (c8267 a b) := rfl
theorem p42338 : (c8267 a b) * TCGen.eval a b TCGen.A = (c8266 a b) := tc_inv a b (p42337 a b)
theorem p42339 : (c8267 a b) * TCGen.eval a b TCGen.b = (c7138 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c379 a b)) (p23289 a b)) (p552 a b)) (p554 a b)) (p21204 a b)) (p27744 a b)) (p28273 a b)) (p42331 a b)) (p42333 a b)) (p42335 a b)) (p42337 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c379 a b)) (p28027 a b)) (p7677 a b)) (p7675 a b)) (p21064 a b)) (p29696 a b)) rfl
theorem p42340 : (c7138 a b) * TCGen.eval a b TCGen.B = (c8267 a b) := tc_inv a b (p42339 a b)
theorem p42341 : (c7092 a b) * TCGen.eval a b TCGen.B = (c8268 a b) := rfl
theorem p42343 : (c8268 a b) * TCGen.eval a b TCGen.B = (c8269 a b) := rfl
theorem p42345 : (c8269 a b) * TCGen.eval a b TCGen.a = (c6351 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c379 a b)) (p23289 a b)) (p552 a b)) (p27729 a b)) (p21207 a b)) (p27744 a b)) (p28273 a b)) (p42341 a b)) (p42343 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c379 a b)) (p982 a b)) (p28039 a b)) (p7675 a b)) (p21064 a b)) (p8334 a b)) (p38283 a b)) (p25139 a b)) rfl
theorem p42347 : (c6960 a b) * TCGen.eval a b TCGen.b = (c8270 a b) := rfl
theorem p42349 : (c8270 a b) * TCGen.eval a b TCGen.A = (c8271 a b) := rfl
theorem p42350 : (c8271 a b) * TCGen.eval a b TCGen.a = (c8270 a b) := tc_inv a b (p42349 a b)
theorem p42351 : (c8271 a b) * TCGen.eval a b TCGen.b = (c8272 a b) := rfl
theorem p42352 : (c8272 a b) * TCGen.eval a b TCGen.B = (c8271 a b) := tc_inv a b (p42351 a b)
theorem p42353 : (c8272 a b) * TCGen.eval a b TCGen.a = (c8273 a b) := rfl
theorem p42354 : (c8273 a b) * TCGen.eval a b TCGen.A = (c8272 a b) := tc_inv a b (p42353 a b)
theorem p42355 : (c8273 a b) * TCGen.eval a b TCGen.b = (c8274 a b) := rfl
theorem p42356 : (c8274 a b) * TCGen.eval a b TCGen.B = (c8273 a b) := tc_inv a b (p42355 a b)
theorem p42357 : (c8274 a b) * TCGen.eval a b TCGen.A = (c8275 a b) := rfl
theorem p42358 : (c8275 a b) * TCGen.eval a b TCGen.a = (c8274 a b) := tc_inv a b (p42357 a b)
theorem p42359 : (c8275 a b) * TCGen.eval a b TCGen.b = (c6989 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c379 a b)) (p23289 a b)) (p31383 a b)) (p41310 a b)) (p41312 a b)) (p27860 a b)) (p42347 a b)) (p42349 a b)) (p42351 a b)) (p42353 a b)) (p42355 a b)) (p42357 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c379 a b)) (p28027 a b)) (p28020 a b)) (p42203 a b)) (p42199 a b)) rfl
theorem p42360 : (c6989 a b) * TCGen.eval a b TCGen.B = (c8275 a b) := tc_inv a b (p42359 a b)
theorem p42361 : (c5578 a b) * TCGen.eval a b TCGen.b = (c8276 a b) := rfl
theorem p42362 : (c8276 a b) * TCGen.eval a b TCGen.B = (c5578 a b) := tc_inv a b (p42361 a b)
theorem p42363 : (c8276 a b) * TCGen.eval a b TCGen.A = (c7355 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c379 a b)) (p23289 a b)) (p31383 a b)) (p41310 a b)) (p22013 a b)) (p21799 a b)) (p42361 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c379 a b)) (p982 a b)) (p13810 a b)) (p24866 a b)) (p24864 a b)) (p39673 a b)) (p39677 a b)) (p35938 a b)) (p35921 a b)) (p38762 a b)) rfl
theorem p42364 : (c7355 a b) * TCGen.eval a b TCGen.a = (c8276 a b) := tc_inv a b (p42363 a b)
theorem p42365 : (c2016 a b) * TCGen.eval a b TCGen.B = (c8277 a b) := rfl
theorem p42366 : (c8277 a b) * TCGen.eval a b TCGen.b = (c2016 a b) := tc_inv a b (p42365 a b)
theorem p42367 : (c8277 a b) * TCGen.eval a b TCGen.B = (c8278 a b) := rfl
theorem p42368 : (c8278 a b) * TCGen.eval a b TCGen.b = (c8277 a b) := tc_inv a b (p42367 a b)
theorem p42369 : (c8278 a b) * TCGen.eval a b TCGen.a = (c845 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c379 a b)) (p23289 a b)) (p551 a b)) (p31352 a b)) (p6365 a b)) (p6363 a b)) (p6361 a b)) (p42365 a b)) (p42367 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c379 a b)) (p982 a b)) (p28039 a b)) (p7676 a b)) (p7678 a b)) (p7531 a b)) (p41217 a b)) (p2480 a b)) rfl
theorem p42370 : (c845 a b) * TCGen.eval a b TCGen.A = (c8278 a b) := tc_inv a b (p42369 a b)
theorem p42374 : (c8249 a b) * TCGen.eval a b TCGen.B = (c8280 a b) := rfl
theorem p42377 : (c6924 a b) * TCGen.eval a b TCGen.b = (c8281 a b) := rfl
theorem p42378 : (c8281 a b) * TCGen.eval a b TCGen.B = (c6924 a b) := tc_inv a b (p42377 a b)
theorem p42380 : (c6292 a b) * TCGen.eval a b TCGen.B = (c8282 a b) := rfl
theorem p42382 : (c8282 a b) * TCGen.eval a b TCGen.a = (c8261 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p13810 a b)) (p24866 a b)) (p24918 a b)) (p42380 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p28039 a b)) (p7675 a b)) (p42324 a b)) rfl
theorem p42383 : (c8261 a b) * TCGen.eval a b TCGen.A = (c8282 a b) := tc_inv a b (p42382 a b)
theorem p42384 : (c8257 a b) * TCGen.eval a b TCGen.A = (c8283 a b) := rfl
theorem p42385 : (c8283 a b) * TCGen.eval a b TCGen.a = (c8257 a b) := tc_inv a b (p42384 a b)
theorem p42386 : (c8283 a b) * TCGen.eval a b TCGen.a = (c8254 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p13810 a b)) (p10729 a b)) (p42217 a b)) (p42216 a b)) (p42310 a b)) (p42384 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p13810 a b)) (p24866 a b)) (p24864 a b)) (p24863 a b)) (p42302 a b)) rfl
theorem p42387 : (c8257 a b) = (c8254 a b) := tc_col a b rfl (p42385 a b) (p42386 a b)
theorem p42388 : (c8254 a b) = (c8257 a b) := tc_sym (p42387 a b)
theorem p42389 : (c8257 a b) = (c8254 a b) := tc_sym (p42388 a b)
theorem p42390 : (c8254 a b) = (c8257 a b) := tc_sym (p42389 a b)
theorem p42391 : (c8254 a b) * TCGen.eval a b TCGen.A = (c8283 a b) := tc_cong a b (p42390 a b) (p42384 a b) rfl
theorem p42393 : (c8254 a b) = (c8257 a b) := tc_sym (p42389 a b)
theorem p42394 : (c8255 a b) = (c3313 a b) := tc_col a b (p42393 a b) (p42304 a b) (p42311 a b)
theorem p42395 : (c3313 a b) = (c8255 a b) := tc_sym (p42394 a b)
theorem p42396 : (c8255 a b) = (c3313 a b) := tc_sym (p42395 a b)
theorem p42397 : (c3313 a b) = (c8255 a b) := tc_sym (p42396 a b)
theorem p42398 : (c3314 a b) = (c8256 a b) := tc_col a b (p42397 a b) (p10731 a b) (p42306 a b)
theorem p42399 : (c8256 a b) = (c3314 a b) := tc_sym (p42398 a b)
theorem p42400 : (c3313 a b) = (c8255 a b) := tc_sym (p42396 a b)
theorem p42401 : (c3313 a b) * TCGen.eval a b TCGen.b = (c8254 a b) := tc_cong a b (p42400 a b) (p42305 a b) rfl
theorem p42402 : (c8254 a b) * TCGen.eval a b TCGen.B = (c3313 a b) := tc_inv a b (p42401 a b)
theorem p42403 : (c3314 a b) = (c8256 a b) := tc_sym (p42399 a b)
theorem p42404 : (c8221 a b) = (c8218 a b) := tc_col a b (p42403 a b) (p42034 a b) (p42308 a b)
theorem p42405 : (c8218 a b) = (c8221 a b) := tc_sym (p42404 a b)
theorem p42406 : (c8221 a b) = (c8218 a b) := tc_sym (p42405 a b)
theorem p42407 : (c8218 a b) = (c8221 a b) := tc_sym (p42406 a b)
theorem p42408 : (c8219 a b) = (c8222 a b) := tc_col a b (p42407 a b) (p42006 a b) (p42036 a b)
theorem p42409 : (c8222 a b) = (c8219 a b) := tc_sym (p42408 a b)
theorem p42410 : (c8218 a b) = (c8221 a b) := tc_sym (p42406 a b)
theorem p42411 : (c8218 a b) * TCGen.eval a b TCGen.b = (c3314 a b) := tc_cong a b (p42410 a b) (p42035 a b) rfl
theorem p42412 : (c3314 a b) * TCGen.eval a b TCGen.B = (c8218 a b) := tc_inv a b (p42411 a b)
theorem p42413 : (c8219 a b) = (c8222 a b) := tc_sym (p42409 a b)
theorem p42414 : (c8220 a b) = (c8223 a b) := tc_col a b (p42413 a b) (p42008 a b) (p42038 a b)
theorem p42415 : (c8223 a b) = (c8220 a b) := tc_sym (p42414 a b)
theorem p42416 : (c8220 a b) = (c8223 a b) := tc_sym (p42415 a b)
theorem p42417 : (c8220 a b) * TCGen.eval a b TCGen.B = (c1571 a b) := tc_cong a b (p42416 a b) (p42040 a b) rfl
theorem p42418 : (c1571 a b) * TCGen.eval a b TCGen.b = (c8220 a b) := tc_inv a b (p42417 a b)
theorem p42419 : (c8254 a b) * TCGen.eval a b TCGen.a = (c8284 a b) := rfl
theorem p42420 : (c8284 a b) * TCGen.eval a b TCGen.A = (c8254 a b) := tc_inv a b (p42419 a b)
theorem p42421 : (c8284 a b) * TCGen.eval a b TCGen.b = (c8285 a b) := rfl
theorem p42423 : (c8285 a b) * TCGen.eval a b TCGen.b = (c8286 a b) := rfl
theorem p42424 : (c8286 a b) * TCGen.eval a b TCGen.B = (c8285 a b) := tc_inv a b (p42423 a b)
theorem p42425 : (c8286 a b) * TCGen.eval a b TCGen.a = (c8280 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p13810 a b)) (p10729 a b)) (p42401 a b)) (p42419 a b)) (p42421 a b)) (p42423 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p983 a b)) (p28027 a b)) (p7678 a b)) (p42289 a b)) (p42374 a b)) rfl
theorem p42426 : (c8280 a b) * TCGen.eval a b TCGen.A = (c8286 a b) := tc_inv a b (p42425 a b)
theorem p42427 : (c8284 a b) * TCGen.eval a b TCGen.B = (c8287 a b) := rfl
theorem p42429 : (c8287 a b) * TCGen.eval a b TCGen.B = (c8288 a b) := rfl
theorem p42431 : (c8288 a b) * TCGen.eval a b TCGen.a = (c844 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p13810 a b)) (p24866 a b)) (p42302 a b)) (p42419 a b)) (p42427 a b)) (p42429 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p28039 a b)) (p7676 a b)) (p7678 a b)) (p7531 a b)) (p41217 a b)) rfl
theorem p42432 : (c844 a b) * TCGen.eval a b TCGen.A = (c8288 a b) := tc_inv a b (p42431 a b)
theorem p42433 : (c6275 a b) * TCGen.eval a b TCGen.a = (c8289 a b) := rfl
theorem p42434 : (c8289 a b) * TCGen.eval a b TCGen.A = (c6275 a b) := tc_inv a b (p42433 a b)
theorem p42435 : (c8289 a b) * TCGen.eval a b TCGen.a = (c8290 a b) := rfl
theorem p42437 : (c8290 a b) * TCGen.eval a b TCGen.a = (c8291 a b) := rfl
theorem p42438 : (c8291 a b) * TCGen.eval a b TCGen.A = (c8290 a b) := tc_inv a b (p42437 a b)
theorem p42439 : (c8291 a b) * TCGen.eval a b TCGen.B = (c2537 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p13810 a b)) (p8620 a b)) (p8621 a b)) (p24855 a b)) (p25835 a b)) (p36270 a b)) (p24383 a b)) (p25248 a b)) (p42433 a b)) (p42435 a b)) (p42437 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p28039 a b)) (p7675 a b)) (p21064 a b)) (p8333 a b)) rfl
theorem p42440 : (c2537 a b) * TCGen.eval a b TCGen.b = (c8291 a b) := tc_inv a b (p42439 a b)
theorem p42441 : (c7347 a b) * TCGen.eval a b TCGen.b = (c6272 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p13810 a b)) (p8620 a b)) (p38898 a b)) (p5796 a b)) (p5795 a b)) (p38891 a b)) (p39892 a b)) (p20684 a b)) (p20683 a b)) (p39898 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p13810 a b)) (p24866 a b)) (p24864 a b)) (p24862 a b)) (p24861 a b)) rfl
theorem p42442 : (c6272 a b) * TCGen.eval a b TCGen.B = (c7347 a b) := tc_inv a b (p42441 a b)
theorem p42443 : (c3032 a b) * TCGen.eval a b TCGen.a = (c8292 a b) := rfl
theorem p42444 : (c8292 a b) * TCGen.eval a b TCGen.A = (c3032 a b) := tc_inv a b (p42443 a b)
theorem p42445 : (c8292 a b) * TCGen.eval a b TCGen.b = (c8293 a b) := rfl
theorem p42446 : (c8293 a b) * TCGen.eval a b TCGen.B = (c8292 a b) := tc_inv a b (p42445 a b)
theorem p42447 : (c8293 a b) * TCGen.eval a b TCGen.b = (c8294 a b) := rfl
theorem p42448 : (c8294 a b) * TCGen.eval a b TCGen.B = (c8293 a b) := tc_inv a b (p42447 a b)
theorem p42449 : (c8294 a b) * TCGen.eval a b TCGen.a = (c8295 a b) := rfl
theorem p42450 : (c8295 a b) * TCGen.eval a b TCGen.A = (c8294 a b) := tc_inv a b (p42449 a b)
theorem p42451 : (c8295 a b) * TCGen.eval a b TCGen.a = (c8296 a b) := rfl
theorem p42452 : (c8296 a b) * TCGen.eval a b TCGen.A = (c8295 a b) := tc_inv a b (p42451 a b)
theorem p42453 : (c8296 a b) * TCGen.eval a b TCGen.b = (c1496 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p13810 a b)) (p8620 a b)) (p38898 a b)) (p5797 a b)) (p38940 a b)) (p42443 a b)) (p42445 a b)) (p42447 a b)) (p42449 a b)) (p42451 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p983 a b)) (p28027 a b)) (p7678 a b)) (p7517 a b)) (p4514 a b)) rfl
theorem p42454 : (c1496 a b) * TCGen.eval a b TCGen.B = (c8296 a b) := tc_inv a b (p42453 a b)
theorem p42455 : (c8292 a b) * TCGen.eval a b TCGen.B = (c8297 a b) := rfl
theorem p42457 : (c8297 a b) * TCGen.eval a b TCGen.B = (c8298 a b) := rfl
theorem p42459 : (c8298 a b) * TCGen.eval a b TCGen.a = (c8299 a b) := rfl
theorem p42461 : (c8299 a b) * TCGen.eval a b TCGen.a = (c8300 a b) := rfl
theorem p42463 : (c8300 a b) * TCGen.eval a b TCGen.B = (c8301 a b) := rfl
theorem p42465 : (c8301 a b) * TCGen.eval a b TCGen.B = (c1497 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p13810 a b)) (p8620 a b)) (p8618 a b)) (p38920 a b)) (p38940 a b)) (p42443 a b)) (p42455 a b)) (p42457 a b)) (p42459 a b)) (p42461 a b)) (p42463 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p28039 a b)) (p7676 a b)) (p7678 a b)) (p7517 a b)) rfl
theorem p42466 : (c1497 a b) * TCGen.eval a b TCGen.b = (c8301 a b) := tc_inv a b (p42465 a b)
theorem p42467 : (c8219 a b) * TCGen.eval a b TCGen.b = (c8302 a b) := rfl
theorem p42468 : (c8302 a b) * TCGen.eval a b TCGen.B = (c8219 a b) := tc_inv a b (p42467 a b)
theorem p42469 : (c8302 a b) * TCGen.eval a b TCGen.a = (c8303 a b) := rfl
theorem p42470 : (c8303 a b) * TCGen.eval a b TCGen.A = (c8302 a b) := tc_inv a b (p42469 a b)
theorem p42471 : (c8303 a b) * TCGen.eval a b TCGen.B = (c8304 a b) := rfl
theorem p42472 : (c8304 a b) * TCGen.eval a b TCGen.b = (c8303 a b) := tc_inv a b (p42471 a b)
theorem p42473 : (c8304 a b) * TCGen.eval a b TCGen.a = (c8305 a b) := rfl
theorem p42474 : (c8305 a b) * TCGen.eval a b TCGen.A = (c8304 a b) := tc_inv a b (p42473 a b)
theorem p42475 : (c8305 a b) * TCGen.eval a b TCGen.b = (c8306 a b) := rfl
theorem p42476 : (c8306 a b) * TCGen.eval a b TCGen.B = (c8305 a b) := tc_inv a b (p42475 a b)
theorem p42477 : (c8306 a b) * TCGen.eval a b TCGen.a = (c1302 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p13810 a b)) (p10729 a b)) (p10731 a b)) (p42412 a b)) (p42006 a b)) (p42467 a b)) (p42469 a b)) (p42471 a b)) (p42473 a b)) (p42475 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p28039 a b)) (p7675 a b)) (p20869 a b)) (p2549 a b)) (p3895 a b)) rfl
theorem p42478 : (c1302 a b) * TCGen.eval a b TCGen.A = (c8306 a b) := tc_inv a b (p42477 a b)
theorem p42479 : (c6338 a b) * TCGen.eval a b TCGen.b = (c8307 a b) := rfl
theorem p42481 : (c8307 a b) * TCGen.eval a b TCGen.A = (c8308 a b) := rfl
theorem p42482 : (c8308 a b) * TCGen.eval a b TCGen.a = (c8307 a b) := tc_inv a b (p42481 a b)
theorem p42483 : (c8308 a b) * TCGen.eval a b TCGen.b = (c4073 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p13810 a b)) (p10729 a b)) (p42217 a b)) (p10499 a b)) (p25109 a b)) (p42479 a b)) (p42481 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p983 a b)) (p23289 a b)) (p551 a b)) (p11884 a b)) (p10939 a b)) (p27415 a b)) (p27488 a b)) (p13884 a b)) rfl
theorem p42484 : (c4073 a b) * TCGen.eval a b TCGen.B = (c8308 a b) := tc_inv a b (p42483 a b)
theorem p42485 : (c8212 a b) * TCGen.eval a b TCGen.b = (c8309 a b) := rfl
theorem p42487 : (c8309 a b) * TCGen.eval a b TCGen.A = (c8310 a b) := rfl
theorem p42489 : (c8310 a b) * TCGen.eval a b TCGen.B = (c8311 a b) := rfl
theorem p42491 : (c8311 a b) * TCGen.eval a b TCGen.a = (c8312 a b) := rfl
theorem p42493 : (c8312 a b) * TCGen.eval a b TCGen.b = (c8313 a b) := rfl
theorem p42495 : (c8313 a b) * TCGen.eval a b TCGen.A = (c8314 a b) := rfl
theorem p42497 : (c8314 a b) * TCGen.eval a b TCGen.B = (c8315 a b) := rfl
theorem p42498 : (c8315 a b) * TCGen.eval a b TCGen.b = (c8314 a b) := tc_inv a b (p42497 a b)
theorem p42499 : (c8315 a b) * TCGen.eval a b TCGen.a = (c8245 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p13810 a b)) (p10729 a b)) (p42217 a b)) (p42032 a b)) (p41986 a b)) (p42485 a b)) (p42487 a b)) (p42489 a b)) (p42491 a b)) (p42493 a b)) (p42495 a b)) (p42497 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p28039 a b)) (p28035 a b)) (p42274 a b)) rfl
theorem p42500 : (c8245 a b) * TCGen.eval a b TCGen.A = (c8315 a b) := tc_inv a b (p42499 a b)
theorem p42501 : (c8250 a b) * TCGen.eval a b TCGen.b = (c8316 a b) := rfl
theorem p42503 : (c8316 a b) * TCGen.eval a b TCGen.b = (c8317 a b) := rfl
theorem p42505 : (c8317 a b) * TCGen.eval a b TCGen.a = (c2306 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p13810 a b)) (p10729 a b)) (p42401 a b)) (p42303 a b)) (p24918 a b)) (p42290 a b)) (p42501 a b)) (p42503 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c380 a b)) (p983 a b)) (p28027 a b)) (p7677 a b)) (p7675 a b)) (p20869 a b)) (p20871 a b)) (p36377 a b)) rfl
theorem p42506 : (c2306 a b) * TCGen.eval a b TCGen.A = (c8317 a b) := tc_inv a b (p42505 a b)
theorem p42507 : (c8261 a b) * TCGen.eval a b TCGen.a = (c8318 a b) := rfl
theorem p42510 : (c8282 a b) * TCGen.eval a b TCGen.B = (c8319 a b) := rfl
theorem p42511 : (c8319 a b) * TCGen.eval a b TCGen.b = (c8282 a b) := tc_inv a b (p42510 a b)
theorem p42513 : (c3221 a b) * TCGen.eval a b TCGen.b = (c4524 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c381 a b)) (p985 a b)) (p13810 a b)) (p10729 a b)) (p10731 a b)) (p42030 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c381 a b)) (p24855 a b)) (p25243 a b)) (p24384 a b)) (p24535 a b)) (p38832 a b)) (p15434 a b)) rfl
theorem p42514 : (c4524 a b) * TCGen.eval a b TCGen.B = (c3221 a b) := tc_inv a b (p42513 a b)
theorem p42515 : (c8284 a b) * TCGen.eval a b TCGen.a = (c5505 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c381 a b)) (p985 a b)) (p13810 a b)) (p10729 a b)) (p42401 a b)) (p42419 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c381 a b)) (p24855 a b)) (p10009 a b)) (p10764 a b)) (p25466 a b)) (p10915 a b)) (p25760 a b)) (p25461 a b)) (p39366 a b)) (p41776 a b)) (p41661 a b)) rfl
theorem p42516 : (c8284 a b) = (c5292 a b) := tc_col_i a b (p42515 a b) (p21548 a b) rfl
theorem p42517 : (c5292 a b) = (c8284 a b) := tc_sym (p42516 a b)
theorem p42518 : (c8284 a b) = (c5292 a b) := tc_sym (p42517 a b)
theorem p42519 : (c5292 a b) = (c8284 a b) := tc_sym (p42518 a b)
theorem p42520 : (c5293 a b) = (c8254 a b) := tc_col a b (p42519 a b) (p20056 a b) (p42420 a b)
theorem p42521 : (c8254 a b) = (c5293 a b) := tc_sym (p42520 a b)
theorem p42522 : (c5292 a b) = (c8284 a b) := tc_sym (p42518 a b)
theorem p42523 : (c5292 a b) * TCGen.eval a b TCGen.b = (c8285 a b) := tc_cong a b (p42522 a b) (p42421 a b) rfl
theorem p42524 : (c8285 a b) * TCGen.eval a b TCGen.B = (c5292 a b) := tc_inv a b (p42523 a b)
theorem p42525 : (c5292 a b) = (c8284 a b) := tc_sym (p42518 a b)
theorem p42526 : (c5291 a b) = (c8287 a b) := tc_col a b (p42525 a b) (p20055 a b) (p42427 a b)
theorem p42527 : (c8287 a b) = (c5291 a b) := tc_sym (p42526 a b)
theorem p42528 : (c5293 a b) = (c8254 a b) := tc_sym (p42521 a b)
theorem p42529 : (c5293 a b) * TCGen.eval a b TCGen.A = (c8283 a b) := tc_cong a b (p42528 a b) (p42391 a b) rfl
theorem p42530 : (c8283 a b) * TCGen.eval a b TCGen.a = (c5293 a b) := tc_inv a b (p42529 a b)
theorem p42531 : (c5293 a b) = (c8254 a b) := tc_sym (p42521 a b)
theorem p42532 : (c5294 a b) = (c6273 a b) := tc_col a b (p42531 a b) (p20058 a b) (p42303 a b)
theorem p42533 : (c6273 a b) = (c5294 a b) := tc_sym (p42532 a b)
theorem p42534 : (c5293 a b) = (c8254 a b) := tc_sym (p42521 a b)
theorem p42535 : (c5293 a b) * TCGen.eval a b TCGen.B = (c3313 a b) := tc_cong a b (p42534 a b) (p42402 a b) rfl
theorem p42536 : (c3313 a b) * TCGen.eval a b TCGen.b = (c5293 a b) := tc_inv a b (p42535 a b)
theorem p42537 : (c5291 a b) = (c8287 a b) := tc_sym (p42527 a b)
theorem p42538 : (c5291 a b) * TCGen.eval a b TCGen.B = (c8288 a b) := tc_cong a b (p42537 a b) (p42429 a b) rfl
theorem p42539 : (c8288 a b) * TCGen.eval a b TCGen.b = (c5291 a b) := tc_inv a b (p42538 a b)
theorem p42540 : (c5294 a b) = (c6273 a b) := tc_sym (p42533 a b)
theorem p42541 : (c5295 a b) = (c6292 a b) := tc_col a b (p42540 a b) (p20060 a b) (p24918 a b)
theorem p42542 : (c6292 a b) = (c5295 a b) := tc_sym (p42541 a b)
theorem p42543 : (c5294 a b) = (c6273 a b) := tc_sym (p42533 a b)
theorem p42544 : (c5294 a b) * TCGen.eval a b TCGen.A = (c6272 a b) := tc_cong a b (p42543 a b) (p24864 a b) rfl
theorem p42545 : (c6272 a b) * TCGen.eval a b TCGen.a = (c5294 a b) := tc_inv a b (p42544 a b)
theorem p42546 : (c5294 a b) = (c6273 a b) := tc_sym (p42533 a b)
theorem p42547 : (c5294 a b) * TCGen.eval a b TCGen.b = (c2616 a b) := tc_cong a b (p42546 a b) (p24865 a b) rfl
theorem p42548 : (c2616 a b) * TCGen.eval a b TCGen.B = (c5294 a b) := tc_inv a b (p42547 a b)
theorem p42549 : (c5295 a b) = (c6292 a b) := tc_sym (p42542 a b)
theorem p42550 : (c5295 a b) * TCGen.eval a b TCGen.a = (c1287 a b) := tc_cong a b (p42549 a b) (p28354 a b) rfl
theorem p42551 : (c1287 a b) * TCGen.eval a b TCGen.A = (c5295 a b) := tc_inv a b (p42550 a b)
theorem p42552 : (c5295 a b) = (c6292 a b) := tc_sym (p42542 a b)
theorem p42553 : (c5296 a b) = (c8250 a b) := tc_col a b (p42552 a b) (p20062 a b) (p42290 a b)
theorem p42554 : (c8250 a b) = (c5296 a b) := tc_sym (p42553 a b)
theorem p42555 : (c5295 a b) = (c6292 a b) := tc_sym (p42542 a b)
theorem p42556 : (c5295 a b) * TCGen.eval a b TCGen.B = (c8282 a b) := tc_cong a b (p42555 a b) (p42380 a b) rfl
theorem p42557 : (c8282 a b) * TCGen.eval a b TCGen.b = (c5295 a b) := tc_inv a b (p42556 a b)
theorem p42558 : (c5296 a b) = (c8250 a b) := tc_sym (p42554 a b)
theorem p42559 : (c5296 a b) * TCGen.eval a b TCGen.a = (c8251 a b) := tc_cong a b (p42558 a b) (p42292 a b) rfl
theorem p42560 : (c8251 a b) * TCGen.eval a b TCGen.A = (c5296 a b) := tc_inv a b (p42559 a b)
theorem p42561 : (c5296 a b) = (c8250 a b) := tc_sym (p42554 a b)
theorem p42562 : (c7165 a b) = (c8316 a b) := tc_col a b (p42561 a b) (p30432 a b) (p42501 a b)
theorem p42563 : (c8316 a b) = (c7165 a b) := tc_sym (p42562 a b)
theorem p42564 : (c7165 a b) = (c8316 a b) := tc_sym (p42563 a b)
theorem p42565 : (c7165 a b) * TCGen.eval a b TCGen.b = (c8317 a b) := tc_cong a b (p42564 a b) (p42503 a b) rfl
theorem p42566 : (c8317 a b) * TCGen.eval a b TCGen.B = (c7165 a b) := tc_inv a b (p42565 a b)
theorem p42567 : (c8282 a b) * TCGen.eval a b TCGen.A = (c8320 a b) := rfl
theorem p42568 : (c8320 a b) * TCGen.eval a b TCGen.a = (c8282 a b) := tc_inv a b (p42567 a b)
theorem p42570 : (c8245 a b) * TCGen.eval a b TCGen.a = (c8321 a b) := rfl
theorem p42572 : (c8321 a b) * TCGen.eval a b TCGen.b = (c5721 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c381 a b)) (p985 a b)) (p28039 a b)) (p28035 a b)) (p42274 a b)) (p42570 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c381 a b)) (p986 a b)) (p8552 a b)) (p4101 a b)) (p9833 a b)) (p10840 a b)) (p33967 a b)) (p33973 a b)) (p32466 a b)) (p23589 a b)) (p22878 a b)) rfl
theorem p42574 : (c8318 a b) * TCGen.eval a b TCGen.b = (c8322 a b) := rfl
theorem p42576 : (c8322 a b) * TCGen.eval a b TCGen.A = (c8323 a b) := rfl
theorem p42577 : (c8323 a b) * TCGen.eval a b TCGen.a = (c8322 a b) := tc_inv a b (p42576 a b)
theorem p42578 : (c8323 a b) * TCGen.eval a b TCGen.b = (c4281 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c381 a b)) (p985 a b)) (p28039 a b)) (p7675 a b)) (p42324 a b)) (p42507 a b)) (p42574 a b)) (p42576 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c381 a b)) (p24855 a b)) (p25835 a b)) (p27296 a b)) (p32152 a b)) (p23019 a b)) (p11455 a b)) (p23012 a b)) (p14684 a b)) rfl
theorem p42579 : (c4281 a b) * TCGen.eval a b TCGen.B = (c8323 a b) := tc_inv a b (p42578 a b)
theorem p42580 : (c7356 a b) * TCGen.eval a b TCGen.A = (c3008 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c381 a b)) (p985 a b)) (p28039 a b)) (p7675 a b)) (p20869 a b)) (p20862 a b)) (p2210 a b)) (p29318 a b)) (p14410 a b)) (p32208 a b)) (p32210 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c381 a b)) (p986 a b)) (p489 a b)) (p4022 a b)) (p8585 a b)) (p9885 a b)) rfl
theorem p42581 : (c7356 a b) = (c7955 a b) := tc_col_i a b (p42580 a b) (p39561 a b) rfl
theorem p42582 : (c7955 a b) = (c7356 a b) := tc_sym (p42581 a b)
theorem p42583 : (c7356 a b) = (c7955 a b) := tc_sym (p42582 a b)
theorem p42584 : (c7357 a b) = (c7958 a b) := tc_col a b (p42583 a b) (p32212 a b) (p39570 a b)
theorem p42585 : (c7958 a b) = (c7357 a b) := tc_sym (p42584 a b)
theorem p42586 : (c7356 a b) = (c7955 a b) := tc_sym (p42582 a b)
theorem p42587 : (c7356 a b) * TCGen.eval a b TCGen.A = (c3008 a b) := tc_cong a b (p42586 a b) (p39562 a b) rfl
theorem p42588 : (c3008 a b) * TCGen.eval a b TCGen.a = (c7356 a b) := tc_inv a b (p42587 a b)
theorem p42589 : (c7357 a b) = (c7958 a b) := tc_sym (p42585 a b)
theorem p42590 : (c7357 a b) * TCGen.eval a b TCGen.a = (c7959 a b) := tc_cong a b (p42589 a b) (p39572 a b) rfl
theorem p42591 : (c7959 a b) * TCGen.eval a b TCGen.A = (c7357 a b) := tc_inv a b (p42590 a b)
theorem p42592 : (c7797 a b) * TCGen.eval a b TCGen.B = (c8324 a b) := rfl
theorem p42593 : (c8324 a b) * TCGen.eval a b TCGen.b = (c7797 a b) := tc_inv a b (p42592 a b)
theorem p42594 : (c8324 a b) * TCGen.eval a b TCGen.a = (c8325 a b) := rfl
theorem p42595 : (c8325 a b) * TCGen.eval a b TCGen.A = (c8324 a b) := tc_inv a b (p42594 a b)
theorem p42596 : (c8325 a b) * TCGen.eval a b TCGen.B = (c2367 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c382 a b)) (p1146 a b)) (p15828 a b)) (p3312 a b)) (p15763 a b)) (p15327 a b)) (p15325 a b)) (p37347 a b)) (p42592 a b)) (p42594 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c382 a b)) (p990 a b)) (p3079 a b)) (p5833 a b)) (p15868 a b)) (p15873 a b)) (p35743 a b)) rfl
theorem p42597 : (c2367 a b) * TCGen.eval a b TCGen.b = (c8325 a b) := tc_inv a b (p42596 a b)
theorem p42598 : (c3425 a b) * TCGen.eval a b TCGen.b = (c8326 a b) := rfl
theorem p42599 : (c8326 a b) * TCGen.eval a b TCGen.B = (c3425 a b) := tc_inv a b (p42598 a b)
theorem p42600 : (c8326 a b) * TCGen.eval a b TCGen.b = (c7563 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c383 a b)) (p9071 a b)) (p15957 a b)) (p3369 a b)) (p15950 a b)) (p42598 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c383 a b)) (p991 a b)) (p3083 a b)) (p15868 a b)) (p15876 a b)) (p38802 a b)) (p33373 a b)) rfl
theorem p42602 : (c7564 a b) * TCGen.eval a b TCGen.B = (c1825 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c383 a b)) (p9071 a b)) (p16059 a b)) (p16087 a b)) (p15950 a b)) (p11063 a b)) (p34549 a b)) (p33372 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c383 a b)) (p3079 a b)) (p5833 a b)) (p15868 a b)) (p15873 a b)) rfl
theorem p42603 : (c7564 a b) = (c2367 a b) := tc_col_i a b (p42602 a b) (p35743 a b) rfl
theorem p42604 : (c2367 a b) = (c7564 a b) := tc_sym (p42603 a b)
theorem p42605 : (c7564 a b) = (c2367 a b) := tc_sym (p42604 a b)
theorem p42606 : (c2367 a b) = (c7564 a b) := tc_sym (p42605 a b)
theorem p42607 : (c2367 a b) * TCGen.eval a b TCGen.A = (c7563 a b) := tc_cong a b (p42606 a b) (p33373 a b) rfl
theorem p42608 : (c7563 a b) * TCGen.eval a b TCGen.a = (c2367 a b) := tc_inv a b (p42607 a b)
theorem p42609 : (c2367 a b) = (c7564 a b) := tc_sym (p42605 a b)
theorem p42610 : (c8325 a b) = (c1187 a b) := tc_col a b (p42609 a b) (p42597 a b) (p38803 a b)
theorem p42611 : (c1187 a b) = (c8325 a b) := tc_sym (p42610 a b)
theorem p42612 : (c8325 a b) = (c1187 a b) := tc_sym (p42611 a b)
theorem p42613 : (c1187 a b) = (c8325 a b) := tc_sym (p42612 a b)
theorem p42614 : (c4635 a b) = (c8324 a b) := tc_col a b (p42613 a b) (p16024 a b) (p42595 a b)
theorem p42615 : (c8324 a b) = (c4635 a b) := tc_sym (p42614 a b)
theorem p42616 : (c1187 a b) = (c8325 a b) := tc_sym (p42612 a b)
theorem p42617 : (c1187 a b) * TCGen.eval a b TCGen.B = (c2367 a b) := tc_cong a b (p42616 a b) (p42596 a b) rfl
theorem p42618 : (c2367 a b) * TCGen.eval a b TCGen.b = (c1187 a b) := tc_inv a b (p42617 a b)
theorem p42619 : (c4635 a b) = (c8324 a b) := tc_sym (p42615 a b)
theorem p42620 : (c7792 a b) = (c7797 a b) := tc_col a b (p42619 a b) (p37334 a b) (p42593 a b)
theorem p42621 : (c7797 a b) = (c7792 a b) := tc_sym (p42620 a b)
theorem p42622 : (c7792 a b) = (c7797 a b) := tc_sym (p42621 a b)
theorem p42623 : (c7793 a b) = (c7798 a b) := tc_col a b (p42622 a b) (p37336 a b) (p37349 a b)
theorem p42624 : (c7798 a b) = (c7793 a b) := tc_sym (p42623 a b)
theorem p42625 : (c7792 a b) = (c7797 a b) := tc_sym (p42621 a b)
theorem p42626 : (c7792 a b) * TCGen.eval a b TCGen.b = (c4499 a b) := tc_cong a b (p42625 a b) (p37348 a b) rfl
theorem p42627 : (c4499 a b) * TCGen.eval a b TCGen.B = (c7792 a b) := tc_inv a b (p42626 a b)
theorem p42628 : (c7793 a b) = (c7798 a b) := tc_sym (p42624 a b)
theorem p42629 : (c7794 a b) = (c7799 a b) := tc_col a b (p42628 a b) (p37338 a b) (p37351 a b)
theorem p42630 : (c7799 a b) = (c7794 a b) := tc_sym (p42629 a b)
theorem p42631 : (c7794 a b) = (c7799 a b) := tc_sym (p42630 a b)
theorem p42632 : (c7794 a b) * TCGen.eval a b TCGen.B = (c1444 a b) := tc_cong a b (p42631 a b) (p37353 a b) rfl
theorem p42633 : (c1444 a b) * TCGen.eval a b TCGen.b = (c7794 a b) := tc_inv a b (p42632 a b)
theorem p42634 : (c1510 a b) * TCGen.eval a b TCGen.a = (c8327 a b) := rfl
theorem p42635 : (c8327 a b) * TCGen.eval a b TCGen.A = (c1510 a b) := tc_inv a b (p42634 a b)
theorem p42636 : (c8327 a b) * TCGen.eval a b TCGen.a = (c1815 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c383 a b)) (p9071 a b)) (p15961 a b)) (p3962 a b)) (p4217 a b)) (p3963 a b)) (p25477 a b)) (p4287 a b)) (p39304 a b)) (p42634 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c383 a b)) (p991 a b)) (p3083 a b)) (p15868 a b)) (p3426 a b)) (p5567 a b)) (p5611 a b)) rfl
theorem p42637 : (c1815 a b) * TCGen.eval a b TCGen.A = (c8327 a b) := tc_inv a b (p42636 a b)
theorem p42638 : (c876 a b) * TCGen.eval a b TCGen.a = (c8328 a b) := rfl
theorem p42639 : (c8328 a b) * TCGen.eval a b TCGen.A = (c876 a b) := tc_inv a b (p42638 a b)
theorem p42640 : (c8328 a b) * TCGen.eval a b TCGen.B = (c8329 a b) := rfl
theorem p42641 : (c8329 a b) * TCGen.eval a b TCGen.b = (c8328 a b) := tc_inv a b (p42640 a b)
theorem p42642 : (c8329 a b) * TCGen.eval a b TCGen.a = (c8330 a b) := rfl
theorem p42643 : (c8330 a b) * TCGen.eval a b TCGen.A = (c8329 a b) := tc_inv a b (p42642 a b)
theorem p42644 : (c8330 a b) * TCGen.eval a b TCGen.b = (c3087 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c383 a b)) (p9071 a b)) (p15957 a b)) (p3370 a b)) (p1594 a b)) (p2559 a b)) (p2561 a b)) (p42638 a b)) (p42640 a b)) (p42642 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c383 a b)) (p3079 a b)) (p5830 a b)) (p28740 a b)) (p23854 a b)) (p5499 a b)) (p30315 a b)) rfl
theorem p42645 : (c3087 a b) * TCGen.eval a b TCGen.B = (c8330 a b) := tc_inv a b (p42644 a b)
theorem p42646 : (c3361 a b) * TCGen.eval a b TCGen.b = (c7707 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c383 a b)) (p9071 a b)) (p15957 a b)) (p15940 a b)) (p3623 a b)) (p25573 a b)) (p3894 a b)) (p10854 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c383 a b)) (p991 a b)) (p1146 a b)) (p15828 a b)) (p3414 a b)) (p10309 a b)) (p10311 a b)) (p35690 a b)) (p33915 a b)) rfl
theorem p42647 : (c7707 a b) * TCGen.eval a b TCGen.B = (c3361 a b) := tc_inv a b (p42646 a b)
theorem p42648 : (c8179 a b) * TCGen.eval a b TCGen.a = (c4358 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c388 a b)) (p18013 a b)) (p296 a b)) (p17817 a b)) (p17792 a b)) (p2073 a b)) (p2113 a b)) (p2115 a b)) (p29165 a b)) (p41775 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c388 a b)) (p1002 a b)) (p8851 a b)) (p3216 a b)) (p18109 a b)) (p18114 a b)) (p35562 a b)) rfl
theorem p42649 : (c8179 a b) = (c4357 a b) := tc_col_i a b (p42648 a b) (p14888 a b) rfl
theorem p42650 : (c4357 a b) = (c8179 a b) := tc_sym (p42649 a b)
theorem p42651 : (c8179 a b) = (c4357 a b) := tc_sym (p42650 a b)
theorem p42652 : (c4357 a b) = (c8179 a b) := tc_sym (p42651 a b)
theorem p42653 : (c4357 a b) * TCGen.eval a b TCGen.A = (c5138 a b) := tc_cong a b (p42652 a b) (p41774 a b) rfl
theorem p42654 : (c5138 a b) * TCGen.eval a b TCGen.a = (c4357 a b) := tc_inv a b (p42653 a b)
theorem p42655 : (c4357 a b) = (c8179 a b) := tc_sym (p42651 a b)
theorem p42656 : (c4356 a b) = (c8178 a b) := tc_col a b (p42655 a b) (p14886 a b) (p41773 a b)
theorem p42657 : (c8178 a b) = (c4356 a b) := tc_sym (p42656 a b)
theorem p42658 : (c4356 a b) = (c8178 a b) := tc_sym (p42657 a b)
theorem p42659 : (c8252 a b) = (c8177 a b) := tc_col a b (p42658 a b) (p42297 a b) (p41771 a b)
theorem p42660 : (c8177 a b) = (c8252 a b) := tc_sym (p42659 a b)
theorem p42661 : (c8252 a b) = (c8177 a b) := tc_sym (p42660 a b)
theorem p42662 : (c8177 a b) = (c8252 a b) := tc_sym (p42661 a b)
theorem p42663 : (c8177 a b) * TCGen.eval a b TCGen.a = (c4356 a b) := tc_cong a b (p42662 a b) (p42296 a b) rfl
theorem p42665 : (c8177 a b) = (c8252 a b) := tc_sym (p42661 a b)
theorem p42666 : (c8177 a b) * TCGen.eval a b TCGen.b = (c8251 a b) := tc_cong a b (p42665 a b) (p42295 a b) rfl
theorem p42667 : (c8251 a b) * TCGen.eval a b TCGen.B = (c8177 a b) := tc_inv a b (p42666 a b)
theorem p42668 : (c3853 a b) * TCGen.eval a b TCGen.B = (c8331 a b) := rfl
theorem p42670 : (c8331 a b) * TCGen.eval a b TCGen.a = (c6986 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c388 a b)) (p18013 a b)) (p17878 a b)) (p1263 a b)) (p1261 a b)) (p9834 a b)) (p40897 a b)) (p12749 a b)) (p42668 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c388 a b)) (p11305 a b)) (p3213 a b)) (p18047 a b)) (p5138 a b)) (p22069 a b)) (p38687 a b)) (p30706 a b)) rfl
theorem p42672 : (c567 a b) * TCGen.eval a b TCGen.B = (c2817 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c390 a b)) (p7375 a b)) (p7380 a b)) (p1653 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c390 a b)) (p1008 a b)) (p1569 a b)) (p8403 a b)) (p9285 a b)) rfl
theorem p42673 : (c2817 a b) * TCGen.eval a b TCGen.b = (c567 a b) := tc_inv a b (p42672 a b)
theorem p42674 : (c7273 a b) * TCGen.eval a b TCGen.a = (c8332 a b) := rfl
theorem p42676 : (c8332 a b) * TCGen.eval a b TCGen.B = (c8333 a b) := rfl
theorem p42678 : (c8333 a b) * TCGen.eval a b TCGen.a = (c8334 a b) := rfl
theorem p42679 : (c8334 a b) * TCGen.eval a b TCGen.A = (c8333 a b) := tc_inv a b (p42678 a b)
theorem p42680 : (c8334 a b) * TCGen.eval a b TCGen.a = (c876 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c390 a b)) (p7375 a b)) (p1385 a b)) (p9565 a b)) (p31575 a b)) (p42674 a b)) (p42676 a b)) (p42678 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c390 a b)) (p1008 a b)) (p1569 a b)) (p29168 a b)) (p2561 a b)) rfl
theorem p42681 : (c876 a b) * TCGen.eval a b TCGen.A = (c8334 a b) := tc_inv a b (p42680 a b)
theorem p42682 : (c708 a b) * TCGen.eval a b TCGen.a = (c2446 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c390 a b)) (p7375 a b)) (p1385 a b)) (p2354 a b)) (p2229 a b)) (p2228 a b)) (p7412 a b)) (p2110 a b)) (p2108 a b)) (p2107 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c390 a b)) (p7375 a b)) (p7380 a b)) (p8049 a b)) (p22404 a b)) (p22405 a b)) (p8047 a b)) rfl
theorem p42683 : (c2446 a b) * TCGen.eval a b TCGen.A = (c708 a b) := tc_inv a b (p42682 a b)
theorem p42684 : (c7272 a b) * TCGen.eval a b TCGen.a = (c1495 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c390 a b)) (p7375 a b)) (p1385 a b)) (p9565 a b)) (p14046 a b)) (p14045 a b)) (p31575 a b)) (p31573 a b)) (p31571 a b)) (p31570 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c390 a b)) (p7375 a b)) (p7377 a b)) (p7363 a b)) (p1380 a b)) (p1379 a b)) (p7368 a b)) rfl
theorem p42685 : (c7272 a b) = (c1018 a b) := tc_col_i a b (p42684 a b) (p21630 a b) rfl
theorem p42686 : (c1018 a b) = (c7272 a b) := tc_sym (p42685 a b)
theorem p42687 : (c7272 a b) = (c1018 a b) := tc_sym (p42686 a b)
theorem p42688 : (c1018 a b) = (c7272 a b) := tc_sym (p42687 a b)
theorem p42689 : (c2273 a b) = (c7271 a b) := tc_col a b (p42688 a b) (p21647 a b) (p31571 a b)
theorem p42690 : (c7271 a b) = (c2273 a b) := tc_sym (p42689 a b)
theorem p42691 : (c1018 a b) = (c7272 a b) := tc_sym (p42687 a b)
theorem p42692 : (c992 a b) = (c7273 a b) := tc_col a b (p42691 a b) (p3032 a b) (p31572 a b)
theorem p42693 : (c7273 a b) = (c992 a b) := tc_sym (p42692 a b)
theorem p42694 : (c2273 a b) = (c7271 a b) := tc_sym (p42690 a b)
theorem p42695 : (c5346 a b) = (c7270 a b) := tc_col a b (p42694 a b) (p21649 a b) (p31569 a b)
theorem p42696 : (c7270 a b) = (c5346 a b) := tc_sym (p42695 a b)
theorem p42697 : (c992 a b) = (c7273 a b) := tc_sym (p42693 a b)
theorem p42698 : (c993 a b) = (c8332 a b) := tc_col a b (p42697 a b) (p2973 a b) (p42674 a b)
theorem p42699 : (c8332 a b) = (c993 a b) := tc_sym (p42698 a b)
theorem p42700 : (c992 a b) = (c7273 a b) := tc_sym (p42693 a b)
theorem p42701 : (c3506 a b) = (c2906 a b) := tc_col a b (p42700 a b) (p11285 a b) (p31574 a b)
theorem p42702 : (c2906 a b) = (c3506 a b) := tc_sym (p42701 a b)
theorem p42703 : (c3506 a b) = (c2906 a b) := tc_sym (p42702 a b)
theorem p42704 : (c5346 a b) = (c7270 a b) := tc_sym (p42696 a b)
theorem p42705 : (c5346 a b) * TCGen.eval a b TCGen.a = (c7269 a b) := tc_cong a b (p42704 a b) (p31567 a b) rfl
theorem p42706 : (c7269 a b) * TCGen.eval a b TCGen.A = (c5346 a b) := tc_inv a b (p42705 a b)
theorem p42707 : (c993 a b) = (c8332 a b) := tc_sym (p42699 a b)
theorem p42708 : (c993 a b) * TCGen.eval a b TCGen.B = (c8333 a b) := tc_cong a b (p42707 a b) (p42676 a b) rfl
theorem p42709 : (c8333 a b) * TCGen.eval a b TCGen.b = (c993 a b) := tc_inv a b (p42708 a b)
theorem p42710 : (c2906 a b) = (c3506 a b) := tc_sym (p42703 a b)
theorem p42711 : (c2906 a b) * TCGen.eval a b TCGen.a = (c992 a b) := tc_cong a b (p42710 a b) (p11284 a b) rfl
theorem p42712 : (c992 a b) * TCGen.eval a b TCGen.A = (c2906 a b) := tc_inv a b (p42711 a b)
theorem p42713 : (c2906 a b) = (c3506 a b) := tc_sym (p42703 a b)
theorem p42714 : (c494 a b) = (c3505 a b) := tc_col a b (p42713 a b) (p9566 a b) (p11283 a b)
theorem p42715 : (c3505 a b) = (c494 a b) := tc_sym (p42714 a b)
theorem p42716 : (c494 a b) = (c3505 a b) := tc_sym (p42715 a b)
theorem p42717 : (c495 a b) = (c3504 a b) := tc_col a b (p42716 a b) (p1387 a b) (p11281 a b)
theorem p42718 : (c3504 a b) = (c495 a b) := tc_sym (p42717 a b)
theorem p42719 : (c495 a b) = (c3504 a b) := tc_sym (p42718 a b)
theorem p42720 : (c579 a b) = (c3503 a b) := tc_col a b (p42719 a b) (p1681 a b) (p11279 a b)
theorem p42721 : (c3503 a b) = (c579 a b) := tc_sym (p42720 a b)
theorem p42722 : (c579 a b) = (c3503 a b) := tc_sym (p42721 a b)
theorem p42723 : (c1009 a b) = (c3502 a b) := tc_col a b (p42722 a b) (p30748 a b) (p11277 a b)
theorem p42724 : (c3502 a b) = (c1009 a b) := tc_sym (p42723 a b)
theorem p42725 : (c1009 a b) = (c3502 a b) := tc_sym (p42724 a b)
theorem p42726 : (c1010 a b) = (c3501 a b) := tc_col a b (p42725 a b) (p3011 a b) (p11275 a b)
theorem p42727 : (c3501 a b) = (c1010 a b) := tc_sym (p42726 a b)
theorem p42728 : (c1010 a b) = (c3501 a b) := tc_sym (p42727 a b)
theorem p42729 : (c1730 a b) = (c2400 a b) := tc_col a b (p42728 a b) (p30765 a b) (p11273 a b)
theorem p42730 : (c2400 a b) = (c1730 a b) := tc_sym (p42729 a b)
theorem p42731 : (c1730 a b) = (c2400 a b) := tc_sym (p42730 a b)
theorem p42732 : (c1730 a b) * TCGen.eval a b TCGen.b = (c2401 a b) := tc_cong a b (p42731 a b) (p7881 a b) rfl
theorem p42733 : (c2401 a b) * TCGen.eval a b TCGen.B = (c1730 a b) := tc_inv a b (p42732 a b)
theorem p42734 : (c1730 a b) = (c2400 a b) := tc_sym (p42730 a b)

end BurnsideFiniteness.B24
