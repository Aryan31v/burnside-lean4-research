import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf16

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p55552 : (c8194 a b) = (c9451 a b) := tc_sym (p55541 a b)
theorem p55553 : (c9547 a b) = (c9452 a b) := tc_col a b (p55552 a b) (p53105 a b) (p52194 a b)
theorem p55554 : (c9452 a b) = (c9547 a b) := tc_sym (p55553 a b)
theorem p55555 : (c9547 a b) = (c9452 a b) := tc_sym (p55554 a b)
theorem p55556 : (c7181 a b) = (c8594 a b) := tc_sym (p55547 a b)
theorem p55557 : (c4812 a b) = (c8593 a b) := tc_col a b (p55556 a b) (p51387 a b) (p44981 a b)
theorem p55558 : (c8593 a b) = (c4812 a b) := tc_sym (p55557 a b)
theorem p55559 : (c8588 a b) = (c9245 a b) := tc_sym (p55551 a b)
theorem p55560 : (c8588 a b) * TCGen.eval a b TCGen.a = (c7303 a b) := tc_cong a b (p55559 a b) (p52931 a b) rfl
theorem p55562 : (c8588 a b) = (c9245 a b) := tc_sym (p55551 a b)
theorem p55563 : (c8588 a b) * TCGen.eval a b TCGen.A = (c9244 a b) := tc_cong a b (p55562 a b) (p50298 a b) rfl
theorem p55565 : (c8588 a b) = (c9245 a b) := tc_sym (p55551 a b)
theorem p55566 : (c8588 a b) * TCGen.eval a b TCGen.b = (c7180 a b) := tc_cong a b (p55565 a b) (p50299 a b) rfl
theorem p55567 : (c7180 a b) * TCGen.eval a b TCGen.B = (c8588 a b) := tc_inv a b (p55566 a b)
theorem p55568 : (c8588 a b) = (c9245 a b) := tc_sym (p55551 a b)
theorem p55569 : (c8587 a b) = (c9455 a b) := tc_col a b (p55568 a b) (p44965 a b) (p52218 a b)
theorem p55570 : (c9455 a b) = (c8587 a b) := tc_sym (p55569 a b)
theorem p55571 : (c9452 a b) = (c9547 a b) := tc_sym (p55555 a b)
theorem p55572 : (c9452 a b) * TCGen.eval a b TCGen.A = (c9532 a b) := tc_cong a b (p55571 a b) (p53090 a b) rfl
theorem p55574 : (c9452 a b) = (c9547 a b) := tc_sym (p55555 a b)
theorem p55575 : (c9452 a b) * TCGen.eval a b TCGen.b = (c8194 a b) := tc_cong a b (p55574 a b) (p53104 a b) rfl
theorem p55576 : (c8194 a b) * TCGen.eval a b TCGen.B = (c9452 a b) := tc_inv a b (p55575 a b)
theorem p55577 : (c4812 a b) = (c8593 a b) := tc_sym (p55558 a b)
theorem p55578 : (c4811 a b) = (c8592 a b) := tc_col a b (p55577 a b) (p16503 a b) (p44979 a b)
theorem p55579 : (c8592 a b) = (c4811 a b) := tc_sym (p55578 a b)
theorem p55580 : (c8587 a b) = (c9455 a b) := tc_sym (p55570 a b)
theorem p55581 : (c8587 a b) * TCGen.eval a b TCGen.a = (c9456 a b) := tc_cong a b (p55580 a b) (p52220 a b) rfl
theorem p55583 : (c4811 a b) = (c8592 a b) := tc_sym (p55579 a b)
theorem p55584 : (c4811 a b) * TCGen.eval a b TCGen.A = (c8591 a b) := tc_cong a b (p55583 a b) (p44977 a b) rfl
theorem p55585 : (c8591 a b) * TCGen.eval a b TCGen.a = (c4811 a b) := tc_inv a b (p55584 a b)
theorem p55586 : (c9136 a b) * TCGen.eval a b TCGen.a = (c9753 a b) := rfl
theorem p55587 : (c9753 a b) * TCGen.eval a b TCGen.A = (c9136 a b) := tc_inv a b (p55586 a b)
theorem p55588 : (c9753 a b) * TCGen.eval a b TCGen.b = (c9754 a b) := rfl
theorem p55589 : (c9754 a b) * TCGen.eval a b TCGen.B = (c9753 a b) := tc_inv a b (p55588 a b)
theorem p55590 : (c9754 a b) * TCGen.eval a b TCGen.A = (c9755 a b) := rfl
theorem p55591 : (c9755 a b) * TCGen.eval a b TCGen.a = (c9754 a b) := tc_inv a b (p55590 a b)
theorem p55592 : (c9755 a b) * TCGen.eval a b TCGen.a = (c9102 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c633 a b)) (p1908 a b)) (p48914 a b)) (p43973 a b)) (p8101 a b)) (p8100 a b)) (p48919 a b)) (p49359 a b)) (p54195 a b)) (p54194 a b)) (p55586 a b)) (p55588 a b)) (p55590 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c633 a b)) (p1908 a b)) (p1910 a b)) (p48889 a b)) rfl
theorem p55593 : (c9754 a b) = (c9102 a b) := tc_col a b rfl (p55591 a b) (p55592 a b)
theorem p55594 : (c9102 a b) = (c9754 a b) := tc_sym (p55593 a b)
theorem p55595 : (c9754 a b) = (c9102 a b) := tc_sym (p55594 a b)
theorem p55596 : (c9102 a b) = (c9754 a b) := tc_sym (p55595 a b)
theorem p55597 : (c9102 a b) * TCGen.eval a b TCGen.A = (c9755 a b) := tc_cong a b (p55596 a b) (p55590 a b) rfl
theorem p55598 : (c9755 a b) * TCGen.eval a b TCGen.a = (c9102 a b) := tc_inv a b (p55597 a b)
theorem p55599 : (c9102 a b) = (c9754 a b) := tc_sym (p55595 a b)
theorem p55600 : (c9101 a b) = (c9753 a b) := tc_col a b (p55599 a b) (p48887 a b) (p55589 a b)
theorem p55601 : (c9753 a b) = (c9101 a b) := tc_sym (p55600 a b)
theorem p55602 : (c9101 a b) = (c9753 a b) := tc_sym (p55601 a b)
theorem p55603 : (c9101 a b) * TCGen.eval a b TCGen.A = (c9136 a b) := tc_cong a b (p55602 a b) (p55587 a b) rfl
theorem p55604 : (c9136 a b) * TCGen.eval a b TCGen.a = (c9101 a b) := tc_inv a b (p55603 a b)
theorem p55605 : (c2469 a b) * TCGen.eval a b TCGen.a = (c7323 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c633 a b)) (p1908 a b)) (p48914 a b)) (p43973 a b)) (p8102 a b)) (p8104 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c633 a b)) (p1907 a b)) (p2184 a b)) (p20753 a b)) (p19341 a b)) (p35978 a b)) (p4033 a b)) (p35676 a b)) (p15231 a b)) (p38575 a b)) (p31914 a b)) rfl
theorem p55606 : (c7323 a b) * TCGen.eval a b TCGen.A = (c2469 a b) := tc_inv a b (p55605 a b)
theorem p55607 : (c6217 a b) * TCGen.eval a b TCGen.B = (c9756 a b) := rfl
theorem p55608 : (c9756 a b) * TCGen.eval a b TCGen.b = (c6217 a b) := tc_inv a b (p55607 a b)
theorem p55609 : (c9756 a b) * TCGen.eval a b TCGen.a = (c9757 a b) := rfl
theorem p55611 : (c9757 a b) * TCGen.eval a b TCGen.a = (c7592 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c633 a b)) (p1908 a b)) (p48914 a b)) (p50937 a b)) (p55607 a b)) (p55609 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c633 a b)) (p2329 a b)) (p14563 a b)) (p20753 a b)) (p19341 a b)) (p36047 a b)) (p34159 a b)) (p35676 a b)) (p15231 a b)) (p35489 a b)) (p33855 a b)) rfl
theorem p55613 : (c9620 a b) * TCGen.eval a b TCGen.A = (c9758 a b) := rfl
theorem p55614 : (c9758 a b) * TCGen.eval a b TCGen.a = (c9620 a b) := tc_inv a b (p55613 a b)
theorem p55615 : (c9758 a b) * TCGen.eval a b TCGen.B = (c2640 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c633 a b)) (p1908 a b)) (p20757 a b)) (p48907 a b)) (p48796 a b)) (p46340 a b)) (p53993 a b)) (p55613 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c633 a b)) (p2329 a b)) (p14567 a b)) (p4734 a b)) (p45457 a b)) (p39489 a b)) (p45520 a b)) (p45536 a b)) (p51837 a b)) rfl
theorem p55616 : (c2640 a b) * TCGen.eval a b TCGen.b = (c9758 a b) := tc_inv a b (p55615 a b)
theorem p55617 : (c8702 a b) * TCGen.eval a b TCGen.b = (c4280 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c633 a b)) (p1908 a b)) (p20757 a b)) (p2594 a b)) (p21035 a b)) (p1912 a b)) (p1914 a b)) (p22924 a b)) (p23080 a b)) (p51028 a b)) (p45610 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c633 a b)) (p1907 a b)) (p2184 a b)) (p14564 a b)) (p20775 a b)) (p51822 a b)) rfl
theorem p55618 : (c8702 a b) = (c4281 a b) := tc_col_i a b (p55617 a b) (p14681 a b) rfl
theorem p55619 : (c4281 a b) = (c8702 a b) := tc_sym (p55618 a b)
theorem p55620 : (c8702 a b) = (c4281 a b) := tc_sym (p55619 a b)
theorem p55621 : (c4281 a b) = (c8702 a b) := tc_sym (p55620 a b)
theorem p55622 : (c4282 a b) = (c9444 a b) := tc_col a b (p55621 a b) (p14683 a b) (p55530 a b)
theorem p55623 : (c9444 a b) = (c4282 a b) := tc_sym (p55622 a b)
theorem p55624 : (c4281 a b) = (c8702 a b) := tc_sym (p55620 a b)
theorem p55625 : (c8697 a b) = (c8701 a b) := tc_col a b (p55624 a b) (p51830 a b) (p45608 a b)
theorem p55626 : (c8701 a b) = (c8697 a b) := tc_sym (p55625 a b)
theorem p55627 : (c4281 a b) = (c8702 a b) := tc_sym (p55620 a b)
theorem p55628 : (c8323 a b) = (c8703 a b) := tc_col a b (p55627 a b) (p42579 a b) (p45609 a b)
theorem p55629 : (c8703 a b) = (c8323 a b) := tc_sym (p55628 a b)
theorem p55630 : (c4282 a b) = (c9444 a b) := tc_sym (p55623 a b)
theorem p55631 : (c8194 a b) = (c9445 a b) := tc_col a b (p55630 a b) (p41847 a b) (p52178 a b)
theorem p55632 : (c9445 a b) = (c8194 a b) := tc_sym (p55631 a b)
theorem p55633 : (c8697 a b) = (c8701 a b) := tc_sym (p55626 a b)
theorem p55634 : (c8696 a b) = (c8700 a b) := tc_col a b (p55633 a b) (p45596 a b) (p45606 a b)
theorem p55635 : (c8700 a b) = (c8696 a b) := tc_sym (p55634 a b)
theorem p55636 : (c8697 a b) = (c8701 a b) := tc_sym (p55626 a b)
theorem p55637 : (c8697 a b) * TCGen.eval a b TCGen.b = (c9743 a b) := tc_cong a b (p55636 a b) (p55434 a b) rfl
theorem p55638 : (c9743 a b) * TCGen.eval a b TCGen.B = (c8697 a b) := tc_inv a b (p55637 a b)
theorem p55639 : (c8323 a b) = (c8703 a b) := tc_sym (p55629 a b)
theorem p55640 : (c8323 a b) * TCGen.eval a b TCGen.A = (c5747 a b) := tc_cong a b (p55639 a b) (p51029 a b) rfl
theorem p55641 : (c5747 a b) * TCGen.eval a b TCGen.a = (c8323 a b) := tc_inv a b (p55640 a b)
theorem p55642 : (c8323 a b) = (c8703 a b) := tc_sym (p55629 a b)
theorem p55643 : (c8323 a b) * TCGen.eval a b TCGen.B = (c5405 a b) := tc_cong a b (p55642 a b) (p45611 a b) rfl
theorem p55644 : (c5405 a b) * TCGen.eval a b TCGen.b = (c8323 a b) := tc_inv a b (p55643 a b)
theorem p55645 : (c8194 a b) = (c9445 a b) := tc_sym (p55632 a b)
theorem p55646 : (c8195 a b) = (c9446 a b) := tc_col a b (p55645 a b) (p41849 a b) (p52180 a b)
theorem p55647 : (c9446 a b) = (c8195 a b) := tc_sym (p55646 a b)
theorem p55648 : (c8696 a b) = (c8700 a b) := tc_sym (p55635 a b)
theorem p55649 : (c4939 a b) = (c3477 a b) := tc_col a b (p55648 a b) (p54452 a b) (p45604 a b)
theorem p55650 : (c3477 a b) = (c4939 a b) := tc_sym (p55649 a b)
theorem p55651 : (c4939 a b) = (c3477 a b) := tc_sym (p55650 a b)
theorem p55652 : (c8195 a b) = (c9446 a b) := tc_sym (p55647 a b)
theorem p55653 : (c8195 a b) * TCGen.eval a b TCGen.b = (c9447 a b) := tc_cong a b (p55652 a b) (p52182 a b) rfl
theorem p55655 : (c3477 a b) = (c4939 a b) := tc_sym (p55651 a b)
theorem p55656 : (c8950 a b) = (c4841 a b) := tc_col a b (p55655 a b) (p47694 a b) (p51099 a b)
theorem p55657 : (c4841 a b) = (c8950 a b) := tc_sym (p55656 a b)
theorem p55658 : (c8950 a b) = (c4841 a b) := tc_sym (p55657 a b)
theorem p55659 : (c3477 a b) = (c4939 a b) := tc_sym (p55651 a b)
theorem p55660 : (c3476 a b) = (c4842 a b) := tc_col a b (p55659 a b) (p11208 a b) (p16858 a b)
theorem p55661 : (c4842 a b) = (c3476 a b) := tc_sym (p55660 a b)
theorem p55662 : (c3477 a b) = (c4939 a b) := tc_sym (p55651 a b)
theorem p55663 : (c3477 a b) * TCGen.eval a b TCGen.B = (c8696 a b) := tc_cong a b (p55662 a b) (p54453 a b) rfl
theorem p55664 : (c8696 a b) * TCGen.eval a b TCGen.b = (c3477 a b) := tc_inv a b (p55663 a b)
theorem p55665 : (c4841 a b) = (c8950 a b) := tc_sym (p55658 a b)
theorem p55666 : (c4841 a b) * TCGen.eval a b TCGen.A = (c3477 a b) := tc_cong a b (p55665 a b) (p47695 a b) rfl
theorem p55668 : (c4841 a b) = (c8950 a b) := tc_sym (p55658 a b)
theorem p55669 : (c4841 a b) * TCGen.eval a b TCGen.b = (c8951 a b) := tc_cong a b (p55668 a b) (p47696 a b) rfl
theorem p55671 : (c3476 a b) = (c4842 a b) := tc_sym (p55661 a b)
theorem p55672 : (c4936 a b) = (c4840 a b) := tc_col a b (p55671 a b) (p31148 a b) (p16614 a b)
theorem p55673 : (c4840 a b) = (c4936 a b) := tc_sym (p55672 a b)
theorem p55674 : (c4936 a b) = (c4840 a b) := tc_sym (p55673 a b)
theorem p55675 : (c3476 a b) = (c4842 a b) := tc_sym (p55661 a b)
theorem p55676 : (c3476 a b) * TCGen.eval a b TCGen.b = (c2063 a b) := tc_cong a b (p55675 a b) (p31101 a b) rfl
theorem p55677 : (c2063 a b) * TCGen.eval a b TCGen.B = (c3476 a b) := tc_inv a b (p55676 a b)
theorem p55678 : (c3476 a b) = (c4842 a b) := tc_sym (p55661 a b)
theorem p55679 : (c3475 a b) = (c4940 a b) := tc_col a b (p55678 a b) (p11206 a b) (p16860 a b)
theorem p55680 : (c4940 a b) = (c3475 a b) := tc_sym (p55679 a b)
theorem p55681 : (c4840 a b) = (c4936 a b) := tc_sym (p55674 a b)
theorem p55682 : (c4840 a b) * TCGen.eval a b TCGen.a = (c3476 a b) := tc_cong a b (p55681 a b) (p31149 a b) rfl
theorem p55684 : (c4840 a b) = (c4936 a b) := tc_sym (p55674 a b)
theorem p55685 : (c4941 a b) = (c4935 a b) := tc_col a b (p55684 a b) (p16863 a b) (p16850 a b)
theorem p55686 : (c4935 a b) = (c4941 a b) := tc_sym (p55685 a b)
theorem p55687 : (c4941 a b) = (c4935 a b) := tc_sym (p55686 a b)
theorem p55688 : (c3475 a b) = (c4940 a b) := tc_sym (p55680 a b)
theorem p55689 : (c4950 a b) = (c4948 a b) := tc_col a b (p55688 a b) (p31130 a b) (p16933 a b)
theorem p55690 : (c4948 a b) = (c4950 a b) := tc_sym (p55689 a b)
theorem p55691 : (c4950 a b) = (c4948 a b) := tc_sym (p55690 a b)
theorem p55692 : (c4935 a b) = (c4941 a b) := tc_sym (p55687 a b)
theorem p55693 : (c4935 a b) * TCGen.eval a b TCGen.B = (c4840 a b) := tc_cong a b (p55692 a b) (p16864 a b) rfl
theorem p55695 : (c4948 a b) = (c4950 a b) := tc_sym (p55691 a b)
theorem p55696 : (c4948 a b) * TCGen.eval a b TCGen.a = (c3475 a b) := tc_cong a b (p55695 a b) (p31131 a b) rfl
theorem p55697 : (c3475 a b) * TCGen.eval a b TCGen.A = (c4948 a b) := tc_inv a b (p55696 a b)
theorem p55698 : (c4948 a b) = (c4950 a b) := tc_sym (p55691 a b)
theorem p55699 : (c4948 a b) * TCGen.eval a b TCGen.A = (c9615 a b) := tc_cong a b (p55698 a b) (p53920 a b) rfl
theorem p55700 : (c9615 a b) * TCGen.eval a b TCGen.a = (c4948 a b) := tc_inv a b (p55699 a b)
theorem p55701 : (c4948 a b) = (c4950 a b) := tc_sym (p55691 a b)
theorem p55702 : (c4948 a b) * TCGen.eval a b TCGen.b = (c1916 a b) := tc_cong a b (p55701 a b) (p34408 a b) rfl
theorem p55703 : (c1916 a b) * TCGen.eval a b TCGen.B = (c4948 a b) := tc_inv a b (p55702 a b)
theorem p55704 : (c636 a b) * TCGen.eval a b TCGen.a = (c9759 a b) := rfl
theorem p55705 : (c9759 a b) * TCGen.eval a b TCGen.A = (c636 a b) := tc_inv a b (p55704 a b)
theorem p55707 : (c9525 a b) * TCGen.eval a b TCGen.a = (c9760 a b) := rfl
theorem p55708 : (c9760 a b) * TCGen.eval a b TCGen.A = (c9525 a b) := tc_inv a b (p55707 a b)
theorem p55709 : (c9760 a b) * TCGen.eval a b TCGen.b = (c9755 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p48914 a b)) (p21000 a b)) (p21002 a b)) (p21004 a b)) (p55480 a b)) (p55493 a b)) (p52911 a b)) (p55707 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p1910 a b)) (p48889 a b)) (p55597 a b)) rfl
theorem p55710 : (c9755 a b) * TCGen.eval a b TCGen.B = (c9760 a b) := tc_inv a b (p55709 a b)
theorem p55711 : (c9155 a b) * TCGen.eval a b TCGen.A = (c5871 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p48914 a b)) (p43973 a b)) (p8101 a b)) (p8100 a b)) (p8102 a b)) (p48386 a b)) (p48387 a b)) (p49409 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p48914 a b)) (p50937 a b)) (p30760 a b)) rfl
theorem p55712 : (c9155 a b) = (c6217 a b) := tc_col_i a b (p55711 a b) (p30759 a b) rfl
theorem p55713 : (c6217 a b) = (c9155 a b) := tc_sym (p55712 a b)
theorem p55714 : (c9155 a b) = (c6217 a b) := tc_sym (p55713 a b)
theorem p55715 : (c6217 a b) = (c9155 a b) := tc_sym (p55714 a b)
theorem p55716 : (c9158 a b) = (c9156 a b) := tc_col a b (p55715 a b) (p50933 a b) (p49411 a b)
theorem p55717 : (c9156 a b) = (c9158 a b) := tc_sym (p55716 a b)
theorem p55718 : (c9158 a b) = (c9156 a b) := tc_sym (p55717 a b)
theorem p55719 : (c6217 a b) = (c9155 a b) := tc_sym (p55714 a b)
theorem p55720 : (c9756 a b) = (c2468 a b) := tc_col a b (p55719 a b) (p55607 a b) (p49410 a b)
theorem p55721 : (c2468 a b) = (c9756 a b) := tc_sym (p55720 a b)
theorem p55722 : (c9756 a b) = (c2468 a b) := tc_sym (p55721 a b)
theorem p55723 : (c9156 a b) = (c9158 a b) := tc_sym (p55718 a b)
theorem p55724 : (c9156 a b) * TCGen.eval a b TCGen.a = (c9750 a b) := tc_cong a b (p55723 a b) (p55453 a b) rfl
theorem p55725 : (c9750 a b) * TCGen.eval a b TCGen.A = (c9156 a b) := tc_inv a b (p55724 a b)
theorem p55726 : (c9156 a b) = (c9158 a b) := tc_sym (p55718 a b)
theorem p55727 : (c9156 a b) * TCGen.eval a b TCGen.A = (c6217 a b) := tc_cong a b (p55726 a b) (p50934 a b) rfl
theorem p55728 : (c6217 a b) * TCGen.eval a b TCGen.a = (c9156 a b) := tc_inv a b (p55727 a b)
theorem p55729 : (c9156 a b) = (c9158 a b) := tc_sym (p55718 a b)
theorem p55730 : (c7779 a b) = (c9176 a b) := tc_col a b (p55729 a b) (p49413 a b) (p49636 a b)
theorem p55731 : (c9176 a b) = (c7779 a b) := tc_sym (p55730 a b)
theorem p55732 : (c9156 a b) = (c9158 a b) := tc_sym (p55718 a b)
theorem p55733 : (c9156 a b) * TCGen.eval a b TCGen.B = (c8743 a b) := tc_cong a b (p55732 a b) (p49419 a b) rfl
theorem p55734 : (c8743 a b) * TCGen.eval a b TCGen.b = (c9156 a b) := tc_inv a b (p55733 a b)
theorem p55735 : (c2468 a b) = (c9756 a b) := tc_sym (p55722 a b)
theorem p55736 : (c2469 a b) = (c9757 a b) := tc_col a b (p55735 a b) (p8104 a b) (p55609 a b)
theorem p55737 : (c9757 a b) = (c2469 a b) := tc_sym (p55736 a b)
theorem p55738 : (c2468 a b) = (c9756 a b) := tc_sym (p55722 a b)
theorem p55739 : (c2468 a b) * TCGen.eval a b TCGen.b = (c6217 a b) := tc_cong a b (p55738 a b) (p55608 a b) rfl
theorem p55740 : (c6217 a b) * TCGen.eval a b TCGen.B = (c2468 a b) := tc_inv a b (p55739 a b)
theorem p55741 : (c7779 a b) = (c9176 a b) := tc_sym (p55731 a b)
theorem p55742 : (c2584 a b) = (c9175 a b) := tc_col a b (p55741 a b) (p49460 a b) (p49634 a b)
theorem p55743 : (c9175 a b) = (c2584 a b) := tc_sym (p55742 a b)
theorem p55744 : (c2469 a b) = (c9757 a b) := tc_sym (p55737 a b)
theorem p55745 : (c7323 a b) = (c7592 a b) := tc_col a b (p55744 a b) (p55605 a b) (p55611 a b)
theorem p55746 : (c7592 a b) = (c7323 a b) := tc_sym (p55745 a b)
theorem p55747 : (c2584 a b) = (c9175 a b) := tc_sym (p55743 a b)
theorem p55748 : (c9177 a b) = (c8207 a b) := tc_col a b (p55747 a b) (p49637 a b) (p49632 a b)
theorem p55749 : (c8207 a b) = (c9177 a b) := tc_sym (p55748 a b)
theorem p55750 : (c9177 a b) = (c8207 a b) := tc_sym (p55749 a b)
theorem p55751 : (c7323 a b) = (c7592 a b) := tc_sym (p55746 a b)
theorem p55752 : (c7324 a b) = (c7574 a b) := tc_col a b (p55751 a b) (p31916 a b) (p33495 a b)
theorem p55753 : (c7574 a b) = (c7324 a b) := tc_sym (p55752 a b)
theorem p55754 : (c7323 a b) = (c7592 a b) := tc_sym (p55746 a b)
theorem p55755 : (c7323 a b) * TCGen.eval a b TCGen.B = (c5960 a b) := tc_cong a b (p55754 a b) (p33856 a b) rfl
theorem p55756 : (c5960 a b) * TCGen.eval a b TCGen.b = (c7323 a b) := tc_inv a b (p55755 a b)
theorem p55757 : (c8207 a b) = (c9177 a b) := tc_sym (p55750 a b)
theorem p55758 : (c8207 a b) * TCGen.eval a b TCGen.B = (c2584 a b) := tc_cong a b (p55757 a b) (p49638 a b) rfl
theorem p55759 : (c2584 a b) * TCGen.eval a b TCGen.b = (c8207 a b) := tc_inv a b (p55758 a b)
theorem p55760 : (c7324 a b) = (c7574 a b) := tc_sym (p55753 a b)
theorem p55761 : (c6024 a b) = (c7503 a b) := tc_col a b (p55760 a b) (p31918 a b) (p33396 a b)
theorem p55762 : (c7503 a b) = (c6024 a b) := tc_sym (p55761 a b)
theorem p55763 : (c7324 a b) = (c7574 a b) := tc_sym (p55753 a b)
theorem p55764 : (c3613 a b) = (c7573 a b) := tc_col a b (p55763 a b) (p38655 a b) (p33395 a b)
theorem p55765 : (c7573 a b) = (c3613 a b) := tc_sym (p55764 a b)
theorem p55766 : (c6024 a b) = (c7503 a b) := tc_sym (p55762 a b)
theorem p55767 : (c5984 a b) = (c7504 a b) := tc_col a b (p55766 a b) (p24140 a b) (p33194 a b)
theorem p55768 : (c7504 a b) = (c5984 a b) := tc_sym (p55767 a b)
theorem p55769 : (c6024 a b) = (c7503 a b) := tc_sym (p55762 a b)
theorem p55770 : (c6024 a b) * TCGen.eval a b TCGen.A = (c7554 a b) := tc_cong a b (p55769 a b) (p33351 a b) rfl
theorem p55771 : (c7554 a b) * TCGen.eval a b TCGen.a = (c6024 a b) := tc_inv a b (p55770 a b)
theorem p55772 : (c6024 a b) = (c7503 a b) := tc_sym (p55762 a b)
theorem p55773 : (c6024 a b) * TCGen.eval a b TCGen.b = (c3612 a b) := tc_cong a b (p55772 a b) (p36486 a b) rfl
theorem p55774 : (c3612 a b) * TCGen.eval a b TCGen.B = (c6024 a b) := tc_inv a b (p55773 a b)
theorem p55775 : (c3613 a b) = (c7573 a b) := tc_sym (p55765 a b)
theorem p55776 : (c7484 a b) = (c7572 a b) := tc_col a b (p55775 a b) (p36432 a b) (p33393 a b)
theorem p55777 : (c7572 a b) = (c7484 a b) := tc_sym (p55776 a b)
theorem p55778 : (c5984 a b) = (c7504 a b) := tc_sym (p55768 a b)
theorem p55779 : (c4637 a b) = (c7505 a b) := tc_col a b (p55778 a b) (p34687 a b) (p33196 a b)
theorem p55780 : (c7505 a b) = (c4637 a b) := tc_sym (p55779 a b)
theorem p55781 : (c7484 a b) = (c7572 a b) := tc_sym (p55777 a b)
theorem p55782 : (c7580 a b) = (c7571 a b) := tc_col a b (p55781 a b) (p33411 a b) (p33391 a b)
theorem p55783 : (c7571 a b) = (c7580 a b) := tc_sym (p55782 a b)
theorem p55784 : (c7580 a b) = (c7571 a b) := tc_sym (p55783 a b)
theorem p55785 : (c4637 a b) = (c7505 a b) := tc_sym (p55780 a b)
theorem p55786 : (c1119 a b) = (c7506 a b) := tc_col a b (p55785 a b) (p16026 a b) (p33198 a b)
theorem p55787 : (c7506 a b) = (c1119 a b) := tc_sym (p55786 a b)
theorem p55788 : (c7571 a b) = (c7580 a b) := tc_sym (p55784 a b)
theorem p55789 : (c7571 a b) * TCGen.eval a b TCGen.b = (c7484 a b) := tc_cong a b (p55788 a b) (p33412 a b) rfl
theorem p55790 : (c7484 a b) * TCGen.eval a b TCGen.B = (c7571 a b) := tc_inv a b (p55789 a b)
theorem p55791 : (c1119 a b) = (c7506 a b) := tc_sym (p55787 a b)
theorem p55792 : (c1131 a b) = (c7507 a b) := tc_col a b (p55791 a b) (p15763 a b) (p33200 a b)
theorem p55793 : (c7507 a b) = (c1131 a b) := tc_sym (p55792 a b)
theorem p55794 : (c1131 a b) = (c7507 a b) := tc_sym (p55793 a b)
theorem p55795 : (c4500 a b) = (c7508 a b) := tc_col a b (p55794 a b) (p15327 a b) (p33202 a b)
theorem p55796 : (c7508 a b) = (c4500 a b) := tc_sym (p55795 a b)
theorem p55797 : (c4500 a b) = (c7508 a b) := tc_sym (p55796 a b)
theorem p55798 : (c4635 a b) = (c7509 a b) := tc_col a b (p55797 a b) (p16019 a b) (p33204 a b)
theorem p55799 : (c7509 a b) = (c4635 a b) := tc_sym (p55798 a b)
theorem p55800 : (c4635 a b) = (c7509 a b) := tc_sym (p55799 a b)
theorem p55801 : (c4636 a b) = (c7510 a b) := tc_col a b (p55800 a b) (p16021 a b) (p33206 a b)
theorem p55802 : (c7510 a b) = (c4636 a b) := tc_sym (p55801 a b)
theorem p55803 : (c4636 a b) = (c7510 a b) := tc_sym (p55802 a b)
theorem p55804 : (c4636 a b) * TCGen.eval a b TCGen.B = (c7511 a b) := tc_cong a b (p55803 a b) (p33208 a b) rfl
theorem p55805 : (c7511 a b) * TCGen.eval a b TCGen.b = (c4636 a b) := tc_inv a b (p55804 a b)
theorem p55806 : (c2469 a b) * TCGen.eval a b TCGen.b = (c9761 a b) := rfl
theorem p55807 : (c9761 a b) * TCGen.eval a b TCGen.B = (c2469 a b) := tc_inv a b (p55806 a b)
theorem p55808 : (c9761 a b) * TCGen.eval a b TCGen.b = (c9762 a b) := rfl
theorem p55809 : (c9762 a b) * TCGen.eval a b TCGen.B = (c9761 a b) := tc_inv a b (p55808 a b)
theorem p55810 : (c9762 a b) * TCGen.eval a b TCGen.a = (c1181 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p48914 a b)) (p43973 a b)) (p8102 a b)) (p8104 a b)) (p55806 a b)) (p55808 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p1910 a b)) (p21034 a b)) (p2592 a b)) (p2590 a b)) (p20182 a b)) rfl
theorem p55811 : (c1181 a b) * TCGen.eval a b TCGen.A = (c9762 a b) := tc_inv a b (p55810 a b)
theorem p55812 : (c2470 a b) * TCGen.eval a b TCGen.B = (c9762 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p48914 a b)) (p50937 a b)) (p55740 a b)) (p8104 a b)) (p8106 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p20757 a b)) (p2594 a b)) (p2592 a b)) (p20445 a b)) (p3472 a b)) (p55811 a b)) rfl
theorem p55813 : (c9762 a b) * TCGen.eval a b TCGen.b = (c2470 a b) := tc_inv a b (p55812 a b)
theorem p55814 : (c9665 a b) * TCGen.eval a b TCGen.a = (c9763 a b) := rfl
theorem p55815 : (c9763 a b) * TCGen.eval a b TCGen.A = (c9665 a b) := tc_inv a b (p55814 a b)
theorem p55816 : (c9763 a b) * TCGen.eval a b TCGen.b = (c9764 a b) := rfl
theorem p55817 : (c9764 a b) * TCGen.eval a b TCGen.B = (c9763 a b) := tc_inv a b (p55816 a b)
theorem p55818 : (c9764 a b) * TCGen.eval a b TCGen.a = (c9755 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p48914 a b)) (p21000 a b)) (p20774 a b)) (p2329 a b)) (p14567 a b)) (p43746 a b)) (p55509 a b)) (p55644 a b)) (p42577 a b)) (p54356 a b)) (p55814 a b)) (p55816 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p1910 a b)) (p48889 a b)) (p55597 a b)) rfl
theorem p55819 : (c9755 a b) * TCGen.eval a b TCGen.A = (c9764 a b) := tc_inv a b (p55818 a b)
theorem p55820 : (c5871 a b) * TCGen.eval a b TCGen.A = (c9765 a b) := rfl
theorem p55821 : (c9765 a b) * TCGen.eval a b TCGen.a = (c5871 a b) := tc_inv a b (p55820 a b)
theorem p55823 : (c9409 a b) * TCGen.eval a b TCGen.a = (c889 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p48914 a b)) (p21000 a b)) (p21002 a b)) (p50847 a b)) (p50836 a b)) (p12344 a b)) (p12346 a b)) (p31950 a b)) (p55109 a b)) (p8881 a b)) (p39735 a b)) (p8680 a b)) (p55472 a b)) (path_step a b (path_step a b (path_nil a b (c634 a b)) (p1910 a b)) (p21034 a b)) rfl
theorem p55824 : (c9409 a b) = (c888 a b) := tc_col_i a b (p55823 a b) (p2592 a b) rfl
theorem p55825 : (c888 a b) = (c9409 a b) := tc_sym (p55824 a b)
theorem p55826 : (c9409 a b) = (c888 a b) := tc_sym (p55825 a b)
theorem p55827 : (c888 a b) = (c9409 a b) := tc_sym (p55826 a b)
theorem p55828 : (c888 a b) * TCGen.eval a b TCGen.A = (c2637 a b) := tc_cong a b (p55827 a b) (p55473 a b) rfl
theorem p55829 : (c2637 a b) * TCGen.eval a b TCGen.a = (c888 a b) := tc_inv a b (p55828 a b)
theorem p55830 : (c888 a b) = (c9409 a b) := tc_sym (p55826 a b)
theorem p55831 : (c1180 a b) = (c9410 a b) := tc_col a b (p55830 a b) (p20445 a b) (p51699 a b)
theorem p55832 : (c9410 a b) = (c1180 a b) := tc_sym (p55831 a b)
theorem p55833 : (c1180 a b) = (c9410 a b) := tc_sym (p55832 a b)
theorem p55834 : (c9405 a b) = (c2502 a b) := tc_col a b (p55833 a b) (p51686 a b) (p53205 a b)
theorem p55835 : (c2502 a b) = (c9405 a b) := tc_sym (p55834 a b)
theorem p55836 : (c9405 a b) = (c2502 a b) := tc_sym (p55835 a b)
theorem p55837 : (c2502 a b) = (c9405 a b) := tc_sym (p55836 a b)
theorem p55838 : (c2502 a b) * TCGen.eval a b TCGen.A = (c1180 a b) := tc_cong a b (p55837 a b) (p51687 a b) rfl
theorem p55839 : (c1180 a b) * TCGen.eval a b TCGen.a = (c2502 a b) := tc_inv a b (p55838 a b)
theorem p55840 : (c9142 a b) * TCGen.eval a b TCGen.a = (c9766 a b) := rfl
theorem p55842 : (c9766 a b) * TCGen.eval a b TCGen.b = (c9767 a b) := rfl
theorem p55844 : (c9767 a b) * TCGen.eval a b TCGen.a = (c9768 a b) := rfl
theorem p55845 : (c9768 a b) * TCGen.eval a b TCGen.A = (c9767 a b) := tc_inv a b (p55844 a b)
theorem p55846 : (c9768 a b) * TCGen.eval a b TCGen.B = (c9769 a b) := rfl
theorem p55847 : (c9769 a b) * TCGen.eval a b TCGen.b = (c9768 a b) := tc_inv a b (p55846 a b)
theorem p55848 : (c9769 a b) * TCGen.eval a b TCGen.a = (c9770 a b) := rfl
theorem p55849 : (c9770 a b) * TCGen.eval a b TCGen.A = (c9769 a b) := tc_inv a b (p55848 a b)
theorem p55850 : (c9770 a b) * TCGen.eval a b TCGen.b = (c9771 a b) := rfl
theorem p55851 : (c9771 a b) * TCGen.eval a b TCGen.B = (c9770 a b) := tc_inv a b (p55850 a b)
theorem p55852 : (c9771 a b) * TCGen.eval a b TCGen.a = (c9772 a b) := rfl
theorem p55853 : (c9772 a b) * TCGen.eval a b TCGen.A = (c9771 a b) := tc_inv a b (p55852 a b)
theorem p55854 : (c9772 a b) * TCGen.eval a b TCGen.B = (c1303 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p48914 a b)) (p43973 a b)) (p48919 a b)) (p49375 a b)) (p55840 a b)) (p55842 a b)) (p55844 a b)) (p55846 a b)) (p55848 a b)) (p55850 a b)) (p55852 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p20757 a b)) (p48907 a b)) (p48796 a b)) (p48963 a b)) rfl
theorem p55855 : (c1303 a b) * TCGen.eval a b TCGen.b = (c9772 a b) := tc_inv a b (p55854 a b)
theorem p55856 : (c3742 a b) * TCGen.eval a b TCGen.b = (c9773 a b) := rfl
theorem p55857 : (c9773 a b) * TCGen.eval a b TCGen.B = (c3742 a b) := tc_inv a b (p55856 a b)
theorem p55858 : (c9773 a b) * TCGen.eval a b TCGen.a = (c9774 a b) := rfl
theorem p55859 : (c9774 a b) * TCGen.eval a b TCGen.A = (c9773 a b) := tc_inv a b (p55858 a b)
theorem p55860 : (c9774 a b) * TCGen.eval a b TCGen.b = (c9775 a b) := rfl
theorem p55861 : (c9775 a b) * TCGen.eval a b TCGen.B = (c9774 a b) := tc_inv a b (p55860 a b)
theorem p55862 : (c9775 a b) * TCGen.eval a b TCGen.A = (c9776 a b) := rfl
theorem p55863 : (c9776 a b) * TCGen.eval a b TCGen.a = (c9775 a b) := tc_inv a b (p55862 a b)
theorem p55864 : (c9776 a b) * TCGen.eval a b TCGen.b = (c9777 a b) := rfl
theorem p55865 : (c9777 a b) * TCGen.eval a b TCGen.B = (c9776 a b) := tc_inv a b (p55864 a b)
theorem p55866 : (c9777 a b) * TCGen.eval a b TCGen.a = (c5747 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p48914 a b)) (p43973 a b)) (p8101 a b)) (p12023 a b)) (p7640 a b)) (p12521 a b)) (p35418 a b)) (p55856 a b)) (p55858 a b)) (p55860 a b)) (p55862 a b)) (p55864 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p1910 a b)) (p1912 a b)) (p23083 a b)) rfl
theorem p55867 : (c5747 a b) * TCGen.eval a b TCGen.A = (c9777 a b) := tc_inv a b (p55866 a b)
theorem p55868 : (c6063 a b) * TCGen.eval a b TCGen.b = (c8087 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p48914 a b)) (p43973 a b)) (p8101 a b)) (p8254 a b)) (p12503 a b)) (p40944 a b)) (p40950 a b)) (p45536 a b)) (p45532 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p20757 a b)) (p2595 a b)) (p1474 a b)) (p2377 a b)) (p2381 a b)) (p40874 a b)) rfl
theorem p55869 : (c8087 a b) * TCGen.eval a b TCGen.B = (c6063 a b) := tc_inv a b (p55868 a b)
theorem p55870 : (c9143 a b) * TCGen.eval a b TCGen.B = (c9136 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p48914 a b)) (p50937 a b)) (p55740 a b)) (p8103 a b)) (p48919 a b)) (p49375 a b)) (p49377 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c634 a b)) (p20757 a b)) (p2594 a b)) (p21035 a b)) (p48889 a b)) (p48893 a b)) (p48891 a b)) (p48884 a b)) (p55603 a b)) rfl
theorem p55871 : (c9143 a b) = (c9137 a b) := tc_col_i a b (p55870 a b) (p49361 a b) rfl
theorem p55872 : (c9137 a b) = (c9143 a b) := tc_sym (p55871 a b)
theorem p55873 : (c9143 a b) = (c9137 a b) := tc_sym (p55872 a b)
theorem p55874 : (c9137 a b) = (c9143 a b) := tc_sym (p55873 a b)
theorem p55875 : (c9138 a b) = (c9144 a b) := tc_col a b (p55874 a b) (p49363 a b) (p49379 a b)
theorem p55876 : (c9144 a b) = (c9138 a b) := tc_sym (p55875 a b)
theorem p55880 : (c9137 a b) = (c9143 a b) := tc_sym (p55873 a b)
theorem p55881 : (c9137 a b) * TCGen.eval a b TCGen.b = (c9142 a b) := tc_cong a b (p55880 a b) (p49378 a b) rfl
theorem p55882 : (c9142 a b) * TCGen.eval a b TCGen.B = (c9137 a b) := tc_inv a b (p55881 a b)
theorem p55883 : (c9138 a b) = (c9144 a b) := tc_sym (p55876 a b)
theorem p55884 : (c4925 a b) = (c9145 a b) := tc_col a b (p55883 a b) (p51060 a b) (p49381 a b)
theorem p55885 : (c9145 a b) = (c4925 a b) := tc_sym (p55884 a b)
theorem p55886 : (c4925 a b) = (c9145 a b) := tc_sym (p55885 a b)
theorem p55887 : (c4925 a b) * TCGen.eval a b TCGen.B = (c9146 a b) := tc_cong a b (p55886 a b) (p49383 a b) rfl
theorem p55888 : (c9146 a b) * TCGen.eval a b TCGen.b = (c4925 a b) := tc_inv a b (p55887 a b)
theorem p55889 : (c9101 a b) * TCGen.eval a b TCGen.a = (c9778 a b) := rfl
theorem p55890 : (c9778 a b) * TCGen.eval a b TCGen.A = (c9101 a b) := tc_inv a b (p55889 a b)
theorem p55892 : (c9759 a b) * TCGen.eval a b TCGen.a = (c9102 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1912 a b)) (p55704 a b)) (path_step a b (path_nil a b (c635 a b)) (p48889 a b)) rfl
theorem p55893 : (c9759 a b) = (c9755 a b) := tc_col_i a b (p55892 a b) (p55597 a b) rfl
theorem p55894 : (c9755 a b) = (c9759 a b) := tc_sym (p55893 a b)
theorem p55895 : (c9759 a b) = (c9755 a b) := tc_sym (p55894 a b)
theorem p55896 : (c9755 a b) = (c9759 a b) := tc_sym (p55895 a b)
theorem p55897 : (c9764 a b) = (c636 a b) := tc_col a b (p55896 a b) (p55819 a b) (p55705 a b)
theorem p55898 : (c636 a b) = (c9764 a b) := tc_sym (p55897 a b)
theorem p55899 : (c9764 a b) = (c636 a b) := tc_sym (p55898 a b)
theorem p55900 : (c636 a b) = (c9764 a b) := tc_sym (p55899 a b)
theorem p55901 : (c636 a b) * TCGen.eval a b TCGen.a = (c9755 a b) := tc_cong a b (p55900 a b) (p55818 a b) rfl
theorem p55902 : (c9755 a b) * TCGen.eval a b TCGen.A = (c636 a b) := tc_inv a b (p55901 a b)
theorem p55903 : (c636 a b) = (c9764 a b) := tc_sym (p55899 a b)
theorem p55904 : (c5747 a b) = (c9763 a b) := tc_col a b (p55903 a b) (p23083 a b) (p55817 a b)
theorem p55905 : (c9763 a b) = (c5747 a b) := tc_sym (p55904 a b)
theorem p55906 : (c5747 a b) = (c9763 a b) := tc_sym (p55905 a b)
theorem p55907 : (c9777 a b) = (c9665 a b) := tc_col a b (p55906 a b) (p55867 a b) (p55815 a b)
theorem p55908 : (c9665 a b) = (c9777 a b) := tc_sym (p55907 a b)
theorem p55909 : (c9777 a b) = (c9665 a b) := tc_sym (p55908 a b)
theorem p55910 : (c9665 a b) = (c9777 a b) := tc_sym (p55909 a b)
theorem p55911 : (c9665 a b) * TCGen.eval a b TCGen.a = (c5747 a b) := tc_cong a b (p55910 a b) (p55866 a b) rfl
theorem p55912 : (c5747 a b) * TCGen.eval a b TCGen.A = (c9665 a b) := tc_inv a b (p55911 a b)
theorem p55913 : (c9665 a b) = (c9777 a b) := tc_sym (p55909 a b)
theorem p55914 : (c9666 a b) = (c9776 a b) := tc_col a b (p55913 a b) (p54358 a b) (p55865 a b)
theorem p55915 : (c9776 a b) = (c9666 a b) := tc_sym (p55914 a b)
theorem p55916 : (c9666 a b) = (c9776 a b) := tc_sym (p55915 a b)
theorem p55917 : (c3436 a b) = (c9775 a b) := tc_col a b (p55916 a b) (p54360 a b) (p55863 a b)
theorem p55918 : (c9775 a b) = (c3436 a b) := tc_sym (p55917 a b)
theorem p55919 : (c3436 a b) = (c9775 a b) := tc_sym (p55918 a b)
theorem p55920 : (c3436 a b) * TCGen.eval a b TCGen.B = (c9774 a b) := tc_cong a b (p55919 a b) (p55861 a b) rfl
theorem p55921 : (c9774 a b) * TCGen.eval a b TCGen.b = (c3436 a b) := tc_inv a b (p55920 a b)
theorem p55922 : (c9755 a b) * TCGen.eval a b TCGen.b = (c9779 a b) := rfl
theorem p55923 : (c9779 a b) * TCGen.eval a b TCGen.B = (c9755 a b) := tc_inv a b (p55922 a b)
theorem p55924 : (c9779 a b) * TCGen.eval a b TCGen.a = (c9780 a b) := rfl
theorem p55926 : (c9780 a b) * TCGen.eval a b TCGen.a = (c9781 a b) := rfl
theorem p55927 : (c9781 a b) * TCGen.eval a b TCGen.A = (c9780 a b) := tc_inv a b (p55926 a b)
theorem p55928 : (c9781 a b) * TCGen.eval a b TCGen.b = (c9782 a b) := rfl
theorem p55929 : (c9782 a b) * TCGen.eval a b TCGen.B = (c9781 a b) := tc_inv a b (p55928 a b)
theorem p55930 : (c9782 a b) * TCGen.eval a b TCGen.a = (c9783 a b) := rfl
theorem p55931 : (c9783 a b) * TCGen.eval a b TCGen.A = (c9782 a b) := tc_inv a b (p55930 a b)
theorem p55932 : (c9783 a b) * TCGen.eval a b TCGen.a = (c2638 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1912 a b)) (p55901 a b)) (p55922 a b)) (p55924 a b)) (p55926 a b)) (p55928 a b)) (p55930 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p21034 a b)) (p2592 a b)) (p55828 a b)) (p8679 a b)) rfl
theorem p55933 : (c2638 a b) * TCGen.eval a b TCGen.A = (c9783 a b) := tc_inv a b (p55932 a b)
theorem p55934 : (c9760 a b) * TCGen.eval a b TCGen.a = (c9611 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1912 a b)) (p55901 a b)) (p55710 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1911 a b)) (p1909 a b)) (p20773 a b)) (p21002 a b)) (p20989 a b)) (p20986 a b)) (p55493 a b)) (p55489 a b)) rfl
theorem p55936 : (c8564 a b) * TCGen.eval a b TCGen.b = (c8571 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1912 a b)) (p1914 a b)) (p22924 a b)) (p22853 a b)) (p44797 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p21034 a b)) (p2593 a b)) (p48907 a b)) (p48796 a b)) (p45559 a b)) (p45407 a b)) rfl
theorem p55937 : (c8564 a b) = (c9051 a b) := tc_col_i a b (p55936 a b) (p48352 a b) rfl
theorem p55938 : (c9051 a b) = (c8564 a b) := tc_sym (p55937 a b)
theorem p55939 : (c8564 a b) = (c9051 a b) := tc_sym (p55938 a b)
theorem p55940 : (c8564 a b) * TCGen.eval a b TCGen.b = (c8571 a b) := tc_cong a b (p55939 a b) (p48353 a b) rfl
theorem p55941 : (c8571 a b) * TCGen.eval a b TCGen.B = (c8564 a b) := tc_inv a b (p55940 a b)
theorem p55942 : (c8564 a b) = (c9051 a b) := tc_sym (p55938 a b)
theorem p55943 : (c5712 a b) = (c9052 a b) := tc_col a b (p55942 a b) (p44798 a b) (p48354 a b)
theorem p55944 : (c9052 a b) = (c5712 a b) := tc_sym (p55943 a b)
theorem p55945 : (c5712 a b) = (c9052 a b) := tc_sym (p55944 a b)
theorem p55946 : (c5723 a b) = (c9053 a b) := tc_col a b (p55945 a b) (p48119 a b) (p48356 a b)
theorem p55947 : (c9053 a b) = (c5723 a b) := tc_sym (p55946 a b)
theorem p55948 : (c5723 a b) = (c9053 a b) := tc_sym (p55947 a b)
theorem p55949 : (c5738 a b) = (c7243 a b) := tc_col a b (p55948 a b) (p23046 a b) (p48358 a b)
theorem p55950 : (c7243 a b) = (c5738 a b) := tc_sym (p55949 a b)
theorem p55951 : (c5738 a b) = (c7243 a b) := tc_sym (p55950 a b)
theorem p55952 : (c5736 a b) = (c7242 a b) := tc_col a b (p55951 a b) (p23033 a b) (p31264 a b)
theorem p55953 : (c7242 a b) = (c5736 a b) := tc_sym (p55952 a b)
theorem p55954 : (c5738 a b) = (c7243 a b) := tc_sym (p55950 a b)
theorem p55955 : (c5738 a b) * TCGen.eval a b TCGen.B = (c5272 a b) := tc_cong a b (p55954 a b) (p31265 a b) rfl
theorem p55956 : (c5272 a b) * TCGen.eval a b TCGen.b = (c5738 a b) := tc_inv a b (p55955 a b)
theorem p55957 : (c5736 a b) = (c7242 a b) := tc_sym (p55953 a b)
theorem p55958 : (c5736 a b) * TCGen.eval a b TCGen.b = (c4118 a b) := tc_cong a b (p55957 a b) (p44446 a b) rfl
theorem p55959 : (c4118 a b) * TCGen.eval a b TCGen.B = (c5736 a b) := tc_inv a b (p55958 a b)
theorem p55960 : (c9749 a b) * TCGen.eval a b TCGen.a = (c9784 a b) := rfl
theorem p55962 : (c9784 a b) * TCGen.eval a b TCGen.a = (c9785 a b) := rfl
theorem p55964 : (c9785 a b) * TCGen.eval a b TCGen.b = (c1680 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1912 a b)) (p55901 a b)) (p55598 a b)) (p48893 a b)) (p55452 a b)) (p55960 a b)) (p55962 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p21034 a b)) (p2592 a b)) (p55828 a b)) (p8678 a b)) (p8676 a b)) (p8674 a b)) (p38314 a b)) (p5205 a b)) rfl
theorem p55966 : (c9778 a b) * TCGen.eval a b TCGen.a = (c9639 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1912 a b)) (p55901 a b)) (p55598 a b)) (p48887 a b)) (p55889 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1911 a b)) (p1909 a b)) (p20773 a b)) (p20999 a b)) (p43973 a b)) (p8101 a b)) (p13974 a b)) (p43955 a b)) (p49359 a b)) (p54195 a b)) rfl
theorem p55968 : (c9779 a b) * TCGen.eval a b TCGen.A = (c9786 a b) := rfl
theorem p55969 : (c9786 a b) * TCGen.eval a b TCGen.a = (c9779 a b) := tc_inv a b (p55968 a b)
theorem p55970 : (c9780 a b) * TCGen.eval a b TCGen.b = (c9787 a b) := rfl
theorem p55971 : (c9787 a b) * TCGen.eval a b TCGen.B = (c9780 a b) := tc_inv a b (p55970 a b)
theorem p55972 : (c9787 a b) * TCGen.eval a b TCGen.A = (c9788 a b) := rfl
theorem p55973 : (c9788 a b) * TCGen.eval a b TCGen.a = (c9787 a b) := tc_inv a b (p55972 a b)
theorem p55974 : (c9787 a b) * TCGen.eval a b TCGen.a = (c9666 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1912 a b)) (p55901 a b)) (p55922 a b)) (p55968 a b)) (p55969 a b)) (p55924 a b)) (p55970 a b)) (p55972 a b)) (p55973 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1912 a b)) (p23083 a b)) (p55912 a b)) (p54357 a b)) (p54356 a b)) (p54358 a b)) rfl
theorem p55975 : (c9666 a b) * TCGen.eval a b TCGen.A = (c9787 a b) := tc_inv a b (p55974 a b)
theorem p55976 : (c9779 a b) * TCGen.eval a b TCGen.b = (c4760 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1912 a b)) (p55901 a b)) (p55922 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p21034 a b)) (p2593 a b)) (p48907 a b)) (p39545 a b)) (p40854 a b)) (p40856 a b)) (p15685 a b)) (p45750 a b)) (p12491 a b)) (p31186 a b)) (p16515 a b)) (p16348 a b)) rfl
theorem p55977 : (c9779 a b) = (c4047 a b) := tc_col_i a b (p55976 a b) (p51954 a b) rfl
theorem p55978 : (c4047 a b) = (c9779 a b) := tc_sym (p55977 a b)
theorem p55979 : (c9779 a b) = (c4047 a b) := tc_sym (p55978 a b)
theorem p55980 : (c4047 a b) = (c9779 a b) := tc_sym (p55979 a b)
theorem p55981 : (c4047 a b) * TCGen.eval a b TCGen.a = (c9780 a b) := tc_cong a b (p55980 a b) (p55924 a b) rfl
theorem p55982 : (c9780 a b) * TCGen.eval a b TCGen.A = (c4047 a b) := tc_inv a b (p55981 a b)
theorem p55986 : (c4047 a b) = (c9779 a b) := tc_sym (p55979 a b)
theorem p55987 : (c4048 a b) = (c9755 a b) := tc_col a b (p55986 a b) (p13397 a b) (p55923 a b)
theorem p55988 : (c9755 a b) = (c4048 a b) := tc_sym (p55987 a b)
theorem p55989 : (c4048 a b) = (c9755 a b) := tc_sym (p55988 a b)
theorem p55990 : (c4049 a b) = (c9102 a b) := tc_col a b (p55989 a b) (p13399 a b) (p55598 a b)
theorem p55991 : (c9102 a b) = (c4049 a b) := tc_sym (p55990 a b)
theorem p55992 : (c4048 a b) = (c9755 a b) := tc_sym (p55988 a b)
theorem p55993 : (c4048 a b) * TCGen.eval a b TCGen.A = (c636 a b) := tc_cong a b (p55992 a b) (p55902 a b) rfl
theorem p55994 : (c636 a b) * TCGen.eval a b TCGen.a = (c4048 a b) := tc_inv a b (p55993 a b)
theorem p55995 : (c4048 a b) = (c9755 a b) := tc_sym (p55988 a b)
theorem p55996 : (c4048 a b) * TCGen.eval a b TCGen.B = (c9760 a b) := tc_cong a b (p55995 a b) (p55710 a b) rfl
theorem p55997 : (c9760 a b) * TCGen.eval a b TCGen.b = (c4048 a b) := tc_inv a b (p55996 a b)
theorem p55998 : (c4049 a b) = (c9102 a b) := tc_sym (p55991 a b)
theorem p55999 : (c4049 a b) * TCGen.eval a b TCGen.a = (c635 a b) := tc_cong a b (p55998 a b) (p48888 a b) rfl
theorem p56000 : (c635 a b) * TCGen.eval a b TCGen.A = (c4049 a b) := tc_inv a b (p55999 a b)
theorem p56001 : (c4049 a b) = (c9102 a b) := tc_sym (p55991 a b)
theorem p56002 : (c4050 a b) = (c9103 a b) := tc_col a b (p56001 a b) (p13401 a b) (p48893 a b)
theorem p56003 : (c9103 a b) = (c4050 a b) := tc_sym (p56002 a b)
theorem p56004 : (c4049 a b) = (c9102 a b) := tc_sym (p55991 a b)
theorem p56005 : (c4049 a b) * TCGen.eval a b TCGen.B = (c9101 a b) := tc_cong a b (p56004 a b) (p48887 a b) rfl
theorem p56006 : (c9101 a b) * TCGen.eval a b TCGen.b = (c4049 a b) := tc_inv a b (p56005 a b)
theorem p56007 : (c4050 a b) = (c9103 a b) := tc_sym (p56003 a b)
theorem p56008 : (c4051 a b) = (c9749 a b) := tc_col a b (p56007 a b) (p13403 a b) (p55452 a b)
theorem p56009 : (c9749 a b) = (c4051 a b) := tc_sym (p56008 a b)
theorem p56010 : (c4050 a b) = (c9103 a b) := tc_sym (p56003 a b)
theorem p56011 : (c4050 a b) * TCGen.eval a b TCGen.b = (c8082 a b) := tc_cong a b (p56010 a b) (p48891 a b) rfl
theorem p56012 : (c8082 a b) * TCGen.eval a b TCGen.B = (c4050 a b) := tc_inv a b (p56011 a b)
theorem p56013 : (c4051 a b) = (c9749 a b) := tc_sym (p56009 a b)
theorem p56014 : (c4051 a b) * TCGen.eval a b TCGen.a = (c9784 a b) := tc_cong a b (p56013 a b) (p55960 a b) rfl
theorem p56015 : (c9784 a b) * TCGen.eval a b TCGen.A = (c4051 a b) := tc_inv a b (p56014 a b)
theorem p56016 : (c4051 a b) = (c9749 a b) := tc_sym (p56009 a b)
theorem p56017 : (c2453 a b) = (c9748 a b) := tc_col a b (p56016 a b) (p18288 a b) (p55450 a b)
theorem p56018 : (c9748 a b) = (c2453 a b) := tc_sym (p56017 a b)
theorem p56019 : (c2453 a b) = (c9748 a b) := tc_sym (p56018 a b)
theorem p56020 : (c2309 a b) = (c9747 a b) := tc_col a b (p56019 a b) (p20972 a b) (p55448 a b)
theorem p56021 : (c9747 a b) = (c2309 a b) := tc_sym (p56020 a b)
theorem p56022 : (c2309 a b) = (c9747 a b) := tc_sym (p56021 a b)
theorem p56023 : (c2640 a b) = (c9746 a b) := tc_col a b (p56022 a b) (p18270 a b) (p55446 a b)
theorem p56024 : (c9746 a b) = (c2640 a b) := tc_sym (p56023 a b)
theorem p56025 : (c2640 a b) = (c9746 a b) := tc_sym (p56024 a b)
theorem p56026 : (c4964 a b) = (c9745 a b) := tc_col a b (p56025 a b) (p51838 a b) (p55444 a b)
theorem p56027 : (c9745 a b) = (c4964 a b) := tc_sym (p56026 a b)
theorem p56028 : (c4964 a b) = (c9745 a b) := tc_sym (p56027 a b)
theorem p56029 : (c4961 a b) = (c9744 a b) := tc_col a b (p56028 a b) (p51848 a b) (p55442 a b)
theorem p56030 : (c9744 a b) = (c4961 a b) := tc_sym (p56029 a b)
theorem p56031 : (c4961 a b) = (c9744 a b) := tc_sym (p56030 a b)
theorem p56032 : (c9430 a b) = (c8503 a b) := tc_col a b (p56031 a b) (p52135 a b) (p55440 a b)
theorem p56033 : (c8503 a b) = (c9430 a b) := tc_sym (p56032 a b)
theorem p56034 : (c9430 a b) = (c8503 a b) := tc_sym (p56033 a b)
theorem p56035 : (c8503 a b) = (c9430 a b) := tc_sym (p56034 a b)
theorem p56036 : (c8503 a b) * TCGen.eval a b TCGen.a = (c4961 a b) := tc_cong a b (p56035 a b) (p52134 a b) rfl
theorem p56037 : (c4961 a b) * TCGen.eval a b TCGen.A = (c8503 a b) := tc_inv a b (p56036 a b)
theorem p56038 : (c8503 a b) = (c9430 a b) := tc_sym (p56034 a b)
theorem p56039 : (c8503 a b) * TCGen.eval a b TCGen.A = (c4963 a b) := tc_cong a b (p56038 a b) (p52133 a b) rfl
theorem p56040 : (c4963 a b) * TCGen.eval a b TCGen.a = (c8503 a b) := tc_inv a b (p56039 a b)
theorem p56041 : (c9610 a b) * TCGen.eval a b TCGen.a = (c9789 a b) := rfl
theorem p56042 : (c9789 a b) * TCGen.eval a b TCGen.A = (c9610 a b) := tc_inv a b (p56041 a b)
theorem p56043 : (c9789 a b) * TCGen.eval a b TCGen.B = (c5725 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1912 a b)) (p55994 a b)) (p55996 a b)) (p55708 a b)) (p55707 a b)) (p55934 a b)) (p53865 a b)) (p53863 a b)) (p53862 a b)) (p56041 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1912 a b)) (p1914 a b)) (p22921 a b)) (p48131 a b)) (p48132 a b)) rfl
theorem p56044 : (c5725 a b) * TCGen.eval a b TCGen.b = (c9789 a b) := tc_inv a b (p56043 a b)
theorem p56045 : (c9760 a b) * TCGen.eval a b TCGen.B = (c4760 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1912 a b)) (p55994 a b)) (p55996 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1911 a b)) (p20757 a b)) (p48907 a b)) (p39545 a b)) (p4803 a b)) (p40852 a b)) (p15685 a b)) (p45750 a b)) (p44681 a b)) (p49987 a b)) (p16515 a b)) (p16348 a b)) rfl
theorem p56046 : (c9760 a b) = (c4759 a b) := tc_col_i a b (p56045 a b) (p16346 a b) rfl
theorem p56047 : (c4759 a b) = (c9760 a b) := tc_sym (p56046 a b)
theorem p56048 : (c9760 a b) = (c4759 a b) := tc_sym (p56047 a b)
theorem p56049 : (c4759 a b) = (c9760 a b) := tc_sym (p56048 a b)
theorem p56050 : (c4759 a b) * TCGen.eval a b TCGen.a = (c9611 a b) := tc_cong a b (p56049 a b) (p55934 a b) rfl
theorem p56051 : (c9611 a b) * TCGen.eval a b TCGen.A = (c4759 a b) := tc_inv a b (p56050 a b)
theorem p56052 : (c4759 a b) = (c9760 a b) := tc_sym (p56048 a b)
theorem p56053 : (c4758 a b) = (c9525 a b) := tc_col a b (p56052 a b) (p16344 a b) (p55708 a b)
theorem p56054 : (c9525 a b) = (c4758 a b) := tc_sym (p56053 a b)
theorem p56055 : (c4759 a b) = (c9760 a b) := tc_sym (p56048 a b)
theorem p56056 : (c4759 a b) * TCGen.eval a b TCGen.b = (c4048 a b) := tc_cong a b (p56055 a b) (p55997 a b) rfl
theorem p56057 : (c4048 a b) * TCGen.eval a b TCGen.B = (c4759 a b) := tc_inv a b (p56056 a b)
theorem p56058 : (c4758 a b) = (c9525 a b) := tc_sym (p56054 a b)
theorem p56059 : (c4758 a b) * TCGen.eval a b TCGen.A = (c9473 a b) := tc_cong a b (p56058 a b) (p52910 a b) rfl
theorem p56060 : (c9473 a b) * TCGen.eval a b TCGen.a = (c4758 a b) := tc_inv a b (p56059 a b)
theorem p56061 : (c4758 a b) = (c9525 a b) := tc_sym (p56054 a b)
theorem p56062 : (c4757 a b) = (c9524 a b) := tc_col a b (p56061 a b) (p16342 a b) (p52909 a b)
theorem p56063 : (c9524 a b) = (c4757 a b) := tc_sym (p56062 a b)
theorem p56064 : (c4757 a b) = (c9524 a b) := tc_sym (p56063 a b)
theorem p56065 : (c4756 a b) = (c9523 a b) := tc_col a b (p56064 a b) (p16340 a b) (p52907 a b)
theorem p56066 : (c9523 a b) = (c4756 a b) := tc_sym (p56065 a b)
theorem p56067 : (c4756 a b) = (c9523 a b) := tc_sym (p56066 a b)
theorem p56068 : (c4051 a b) = (c9522 a b) := tc_col a b (p56067 a b) (p21970 a b) (p52905 a b)
theorem p56069 : (c9522 a b) = (c4051 a b) := tc_sym (p56068 a b)
theorem p56070 : (c4051 a b) = (c9522 a b) := tc_sym (p56069 a b)
theorem p56071 : (c9784 a b) = (c7165 a b) := tc_col a b (p56070 a b) (p56014 a b) (p52903 a b)
theorem p56072 : (c7165 a b) = (c9784 a b) := tc_sym (p56071 a b)
theorem p56073 : (c9784 a b) = (c7165 a b) := tc_sym (p56072 a b)
theorem p56074 : (c7165 a b) = (c9784 a b) := tc_sym (p56073 a b)
theorem p56075 : (c7166 a b) = (c9785 a b) := tc_col a b (p56074 a b) (p30434 a b) (p55962 a b)
theorem p56076 : (c9785 a b) = (c7166 a b) := tc_sym (p56075 a b)
theorem p56077 : (c7165 a b) = (c9784 a b) := tc_sym (p56073 a b)
theorem p56078 : (c7165 a b) * TCGen.eval a b TCGen.A = (c4051 a b) := tc_cong a b (p56077 a b) (p56015 a b) rfl
theorem p56079 : (c4051 a b) * TCGen.eval a b TCGen.a = (c7165 a b) := tc_inv a b (p56078 a b)
theorem p56080 : (c7166 a b) = (c9785 a b) := tc_sym (p56076 a b)
theorem p56081 : (c7166 a b) * TCGen.eval a b TCGen.b = (c1680 a b) := tc_cong a b (p56080 a b) (p55964 a b) rfl
theorem p56082 : (c1680 a b) * TCGen.eval a b TCGen.B = (c7166 a b) := tc_inv a b (p56081 a b)
theorem p56083 : (c9789 a b) * TCGen.eval a b TCGen.a = (c6067 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1912 a b)) (p1914 a b)) (p22921 a b)) (p56044 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p21034 a b)) (p55470 a b)) (p8676 a b)) (p8674 a b)) (p8701 a b)) (p24867 a b)) (p25264 a b)) (p38130 a b)) (p38135 a b)) (p15306 a b)) (p35857 a b)) rfl
theorem p56084 : (c9789 a b) = (c6066 a b) := tc_col_i a b (p56083 a b) (p24271 a b) rfl
theorem p56085 : (c6066 a b) = (c9789 a b) := tc_sym (p56084 a b)
theorem p56086 : (c9789 a b) = (c6066 a b) := tc_sym (p56085 a b)
theorem p56087 : (c6066 a b) = (c9789 a b) := tc_sym (p56086 a b)
theorem p56088 : (c6066 a b) * TCGen.eval a b TCGen.A = (c9610 a b) := tc_cong a b (p56087 a b) (p56042 a b) rfl
theorem p56089 : (c9610 a b) * TCGen.eval a b TCGen.a = (c6066 a b) := tc_inv a b (p56088 a b)
theorem p56090 : (c6066 a b) = (c9789 a b) := tc_sym (p56086 a b)
theorem p56091 : (c6066 a b) * TCGen.eval a b TCGen.B = (c5725 a b) := tc_cong a b (p56090 a b) (p56043 a b) rfl
theorem p56092 : (c5725 a b) * TCGen.eval a b TCGen.b = (c6066 a b) := tc_inv a b (p56091 a b)
theorem p56093 : (c5725 a b) * TCGen.eval a b TCGen.B = (c6046 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1912 a b)) (p1914 a b)) (p22921 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c635 a b)) (p1911 a b)) (p48914 a b)) (p50937 a b)) (p30760 a b)) (p30813 a b)) (p44697 a b)) (p50361 a b)) (p16967 a b)) (p51847 a b)) (p45532 a b)) (p24261 a b)) (p24259 a b)) rfl
theorem p56094 : (c6046 a b) * TCGen.eval a b TCGen.b = (c5725 a b) := tc_inv a b (p56093 a b)
theorem p56095 : (c9638 a b) * TCGen.eval a b TCGen.a = (c5730 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c636 a b)) (p55994 a b)) (p13399 a b)) (p56005 a b)) (p55889 a b)) (p55966 a b)) (p54193 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c636 a b)) (p1914 a b)) (p22921 a b)) (p48131 a b)) (p20196 a b)) (p22936 a b)) rfl
theorem p56096 : (c9638 a b) = (c7031 a b) := tc_col_i a b (p56095 a b) (p49007 a b) rfl
theorem p56097 : (c7031 a b) = (c9638 a b) := tc_sym (p56096 a b)
theorem p56098 : (c9638 a b) = (c7031 a b) := tc_sym (p56097 a b)
theorem p56099 : (c7031 a b) = (c9638 a b) := tc_sym (p56098 a b)
theorem p56100 : (c7030 a b) = (c1852 a b) := tc_col a b (p56099 a b) (p28117 a b) (p54191 a b)
theorem p56101 : (c1852 a b) = (c7030 a b) := tc_sym (p56100 a b)
theorem p56102 : (c7030 a b) = (c1852 a b) := tc_sym (p56101 a b)
theorem p56103 : (c7031 a b) = (c9638 a b) := tc_sym (p56098 a b)
theorem p56104 : (c7031 a b) * TCGen.eval a b TCGen.b = (c9639 a b) := tc_cong a b (p56103 a b) (p54192 a b) rfl
theorem p56105 : (c9639 a b) * TCGen.eval a b TCGen.B = (c7031 a b) := tc_inv a b (p56104 a b)
theorem p56106 : (c1852 a b) = (c7030 a b) := tc_sym (p56102 a b)
theorem p56107 : (c1852 a b) * TCGen.eval a b TCGen.a = (c7031 a b) := tc_cong a b (p56106 a b) (p28116 a b) rfl
theorem p56108 : (c7031 a b) * TCGen.eval a b TCGen.A = (c1852 a b) := tc_inv a b (p56107 a b)
theorem p56109 : (c1852 a b) = (c7030 a b) := tc_sym (p56102 a b)
theorem p56110 : (c9651 a b) = (c5306 a b) := tc_col a b (p56109 a b) (p54248 a b) (p41141 a b)
theorem p56111 : (c5306 a b) = (c9651 a b) := tc_sym (p56110 a b)
theorem p56112 : (c9651 a b) = (c5306 a b) := tc_sym (p56111 a b)
theorem p56113 : (c5306 a b) = (c9651 a b) := tc_sym (p56112 a b)
theorem p56114 : (c5306 a b) * TCGen.eval a b TCGen.a = (c1852 a b) := tc_cong a b (p56113 a b) (p54247 a b) rfl
theorem p56115 : (c1852 a b) * TCGen.eval a b TCGen.A = (c5306 a b) := tc_inv a b (p56114 a b)
theorem p56116 : (c5306 a b) = (c9651 a b) := tc_sym (p56112 a b)
theorem p56117 : (c4641 a b) = (c9650 a b) := tc_col a b (p56116 a b) (p20198 a b) (p54246 a b)
theorem p56118 : (c9650 a b) = (c4641 a b) := tc_sym (p56117 a b)
theorem p56119 : (c4641 a b) = (c9650 a b) := tc_sym (p56118 a b)
theorem p56120 : (c1021 a b) = (c9649 a b) := tc_col a b (p56119 a b) (p21141 a b) (p54244 a b)
theorem p56121 : (c9649 a b) = (c1021 a b) := tc_sym (p56120 a b)
theorem p56122 : (c1021 a b) = (c9649 a b) := tc_sym (p56121 a b)
theorem p56123 : (c1022 a b) = (c9648 a b) := tc_col a b (p56122 a b) (p3039 a b) (p54242 a b)
theorem p56124 : (c9648 a b) = (c1022 a b) := tc_sym (p56123 a b)
theorem p56125 : (c1022 a b) = (c9648 a b) := tc_sym (p56124 a b)
theorem p56126 : (c1041 a b) = (c9647 a b) := tc_col a b (p56125 a b) (p7792 a b) (p54240 a b)
theorem p56127 : (c9647 a b) = (c1041 a b) := tc_sym (p56126 a b)
theorem p56128 : (c1041 a b) = (c9647 a b) := tc_sym (p56127 a b)
theorem p56129 : (c1042 a b) = (c9646 a b) := tc_col a b (p56128 a b) (p3095 a b) (p54238 a b)
theorem p56130 : (c9646 a b) = (c1042 a b) := tc_sym (p56129 a b)
theorem p56131 : (c1042 a b) = (c9646 a b) := tc_sym (p56130 a b)
theorem p56132 : (c1043 a b) = (c6199 a b) := tc_col a b (p56131 a b) (p3097 a b) (p54236 a b)
theorem p56133 : (c6199 a b) = (c1043 a b) := tc_sym (p56132 a b)
theorem p56134 : (c1043 a b) = (c6199 a b) := tc_sym (p56133 a b)
theorem p56135 : (c5462 a b) = (c6200 a b) := tc_col a b (p56134 a b) (p21190 a b) (p24632 a b)
theorem p56136 : (c6200 a b) = (c5462 a b) := tc_sym (p56135 a b)
theorem p56137 : (c1043 a b) = (c6199 a b) := tc_sym (p56133 a b)
theorem p56138 : (c4695 a b) = (c6198 a b) := tc_col a b (p56137 a b) (p20268 a b) (p24631 a b)
theorem p56139 : (c6198 a b) = (c4695 a b) := tc_sym (p56138 a b)
theorem p56140 : (c5462 a b) = (c6200 a b) := tc_sym (p56136 a b)
theorem p56141 : (c5462 a b) * TCGen.eval a b TCGen.a = (c5726 a b) := tc_cong a b (p56140 a b) (p24634 a b) rfl
theorem p56142 : (c5726 a b) * TCGen.eval a b TCGen.A = (c5462 a b) := tc_inv a b (p56141 a b)
theorem p56143 : (c5462 a b) = (c6200 a b) := tc_sym (p56136 a b)
theorem p56144 : (c5463 a b) = (c9618 a b) := tc_col a b (p56143 a b) (p21192 a b) (p53935 a b)
theorem p56145 : (c9618 a b) = (c5463 a b) := tc_sym (p56144 a b)
theorem p56146 : (c5462 a b) = (c6200 a b) := tc_sym (p56136 a b)
theorem p56147 : (c5462 a b) * TCGen.eval a b TCGen.b = (c6201 a b) := tc_cong a b (p56146 a b) (p24639 a b) rfl
theorem p56148 : (c6201 a b) * TCGen.eval a b TCGen.B = (c5462 a b) := tc_inv a b (p56147 a b)
theorem p56149 : (c4695 a b) = (c6198 a b) := tc_sym (p56139 a b)
theorem p56150 : (c4695 a b) * TCGen.eval a b TCGen.A = (c2147 a b) := tc_cong a b (p56149 a b) (p24629 a b) rfl
theorem p56151 : (c2147 a b) * TCGen.eval a b TCGen.a = (c4695 a b) := tc_inv a b (p56150 a b)
theorem p56152 : (c4695 a b) = (c6198 a b) := tc_sym (p56139 a b)
theorem p56153 : (c4695 a b) * TCGen.eval a b TCGen.B = (c6201 a b) := tc_cong a b (p56152 a b) (p24636 a b) rfl
theorem p56154 : (c6201 a b) * TCGen.eval a b TCGen.b = (c4695 a b) := tc_inv a b (p56153 a b)
theorem p56155 : (c5463 a b) = (c9618 a b) := tc_sym (p56145 a b)
theorem p56156 : (c4874 a b) = (c9619 a b) := tc_col a b (p56155 a b) (p50538 a b) (p53939 a b)
theorem p56157 : (c9619 a b) = (c4874 a b) := tc_sym (p56156 a b)
theorem p56158 : (c5463 a b) = (c9618 a b) := tc_sym (p56145 a b)
theorem p56159 : (c5463 a b) * TCGen.eval a b TCGen.B = (c9617 a b) := tc_cong a b (p56158 a b) (p53933 a b) rfl
theorem p56160 : (c9617 a b) * TCGen.eval a b TCGen.b = (c5463 a b) := tc_inv a b (p56159 a b)
theorem p56161 : (c4874 a b) = (c9619 a b) := tc_sym (p56157 a b)
theorem p56162 : (c7851 a b) = (c9616 a b) := tc_col a b (p56161 a b) (p37585 a b) (p53937 a b)
theorem p56163 : (c9616 a b) = (c7851 a b) := tc_sym (p56162 a b)
theorem p56164 : (c7851 a b) = (c9616 a b) := tc_sym (p56163 a b)
theorem p56165 : (c7852 a b) = (c9303 a b) := tc_col a b (p56164 a b) (p37587 a b) (p53929 a b)
theorem p56166 : (c9303 a b) = (c7852 a b) := tc_sym (p56165 a b)
theorem p56167 : (c7851 a b) = (c9616 a b) := tc_sym (p56163 a b)
theorem p56168 : (c7851 a b) * TCGen.eval a b TCGen.b = (c9617 a b) := tc_cong a b (p56167 a b) (p53930 a b) rfl
theorem p56169 : (c9617 a b) * TCGen.eval a b TCGen.B = (c7851 a b) := tc_inv a b (p56168 a b)
theorem p56170 : (c7852 a b) = (c9303 a b) := tc_sym (p56166 a b)
theorem p56171 : (c7852 a b) * TCGen.eval a b TCGen.A = (c8958 a b) := tc_cong a b (p56170 a b) (p54067 a b) rfl
theorem p56172 : (c8958 a b) * TCGen.eval a b TCGen.a = (c7852 a b) := tc_inv a b (p56171 a b)
theorem p56173 : (c7852 a b) = (c9303 a b) := tc_sym (p56166 a b)
theorem p56174 : (c7853 a b) = (c9304 a b) := tc_col a b (p56173 a b) (p37589 a b) (p50741 a b)
theorem p56175 : (c9304 a b) = (c7853 a b) := tc_sym (p56174 a b)
theorem p56176 : (c7853 a b) = (c9304 a b) := tc_sym (p56175 a b)
theorem p56177 : (c7854 a b) = (c9305 a b) := tc_col a b (p56176 a b) (p37591 a b) (p50743 a b)
theorem p56178 : (c9305 a b) = (c7854 a b) := tc_sym (p56177 a b)
theorem p56179 : (c7854 a b) = (c9305 a b) := tc_sym (p56178 a b)
theorem p56180 : (c7854 a b) * TCGen.eval a b TCGen.B = (c9306 a b) := tc_cong a b (p56179 a b) (p50745 a b) rfl
theorem p56181 : (c9306 a b) * TCGen.eval a b TCGen.b = (c7854 a b) := tc_inv a b (p56180 a b)
theorem p56182 : (c5331 a b) * TCGen.eval a b TCGen.a = (c1012 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c636 a b)) (p55994 a b)) (p13399 a b)) (p55999 a b)) (p21034 a b)) (p55470 a b)) (p8677 a b)) (p55829 a b)) (p2590 a b)) (p20447 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c636 a b)) (p1914 a b)) (p22921 a b)) (p48131 a b)) (p20195 a b)) (p6410 a b)) (p3018 a b)) rfl
theorem p56183 : (c5331 a b) = (c2579 a b) := tc_col_i a b (p56182 a b) (p30816 a b) rfl
theorem p56184 : (c2579 a b) = (c5331 a b) := tc_sym (p56183 a b)
theorem p56185 : (c5331 a b) = (c2579 a b) := tc_sym (p56184 a b)
theorem p56186 : (c2579 a b) = (c5331 a b) := tc_sym (p56185 a b)
theorem p56187 : (c5338 a b) = (c887 a b) := tc_col a b (p56186 a b) (p30818 a b) (p20448 a b)
theorem p56188 : (c887 a b) = (c5338 a b) := tc_sym (p56187 a b)
theorem p56189 : (c5338 a b) = (c887 a b) := tc_sym (p56188 a b)
theorem p56190 : (c887 a b) = (c5338 a b) := tc_sym (p56189 a b)
theorem p56191 : (c887 a b) * TCGen.eval a b TCGen.a = (c2579 a b) := tc_cong a b (p56190 a b) (p30819 a b) rfl
theorem p56192 : (c2579 a b) * TCGen.eval a b TCGen.A = (c887 a b) := tc_inv a b (p56191 a b)
theorem p56193 : (c887 a b) = (c5338 a b) := tc_sym (p56189 a b)
theorem p56194 : (c1181 a b) = (c5337 a b) := tc_col a b (p56193 a b) (p20182 a b) (p20467 a b)
theorem p56195 : (c5337 a b) = (c1181 a b) := tc_sym (p56194 a b)
theorem p56196 : (c1181 a b) = (c5337 a b) := tc_sym (p56195 a b)
theorem p56197 : (c9762 a b) = (c2359 a b) := tc_col a b (p56196 a b) (p55811 a b) (p38864 a b)
theorem p56198 : (c2359 a b) = (c9762 a b) := tc_sym (p56197 a b)
theorem p56199 : (c9762 a b) = (c2359 a b) := tc_sym (p56198 a b)
theorem p56200 : (c2359 a b) = (c9762 a b) := tc_sym (p56199 a b)
theorem p56201 : (c2359 a b) * TCGen.eval a b TCGen.a = (c1181 a b) := tc_cong a b (p56200 a b) (p55810 a b) rfl
theorem p56202 : (c1181 a b) * TCGen.eval a b TCGen.A = (c2359 a b) := tc_inv a b (p56201 a b)
theorem p56203 : (c2359 a b) = (c9762 a b) := tc_sym (p56199 a b)
theorem p56204 : (c2359 a b) * TCGen.eval a b TCGen.b = (c2470 a b) := tc_cong a b (p56203 a b) (p55813 a b) rfl
theorem p56205 : (c2470 a b) * TCGen.eval a b TCGen.B = (c2359 a b) := tc_inv a b (p56204 a b)
theorem p56206 : (c2359 a b) = (c9762 a b) := tc_sym (p56199 a b)
theorem p56207 : (c2360 a b) = (c9761 a b) := tc_col a b (p56206 a b) (p7582 a b) (p55809 a b)
theorem p56208 : (c9761 a b) = (c2360 a b) := tc_sym (p56207 a b)
theorem p56209 : (c2360 a b) = (c9761 a b) := tc_sym (p56208 a b)
theorem p56210 : (c2360 a b) * TCGen.eval a b TCGen.B = (c2469 a b) := tc_cong a b (p56209 a b) (p55807 a b) rfl
theorem p56211 : (c2469 a b) * TCGen.eval a b TCGen.b = (c2360 a b) := tc_inv a b (p56210 a b)
theorem p56212 : (c4050 a b) * TCGen.eval a b TCGen.A = (c9790 a b) := rfl
theorem p56213 : (c9790 a b) * TCGen.eval a b TCGen.a = (c4050 a b) := tc_inv a b (p56212 a b)
theorem p56215 : (c8083 a b) * TCGen.eval a b TCGen.a = (c8040 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c636 a b)) (p55994 a b)) (p13399 a b)) (p13401 a b)) (p56011 a b)) (p40860 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c636 a b)) (p23083 a b)) (p23081 a b)) (p22852 a b)) (p22910 a b)) (p23046 a b)) (p55955 a b)) (p43741 a b)) (p15452 a b)) (p35944 a b)) (p48084 a b)) rfl
theorem p56216 : (c8083 a b) = (c8039 a b) := tc_col_i a b (p56215 a b) (p40091 a b) rfl
theorem p56217 : (c8039 a b) = (c8083 a b) := tc_sym (p56216 a b)
theorem p56218 : (c8083 a b) = (c8039 a b) := tc_sym (p56217 a b)
theorem p56219 : (c8039 a b) = (c8083 a b) := tc_sym (p56218 a b)
theorem p56220 : (c8039 a b) * TCGen.eval a b TCGen.A = (c8082 a b) := tc_cong a b (p56219 a b) (p40861 a b) rfl
theorem p56221 : (c8082 a b) * TCGen.eval a b TCGen.a = (c8039 a b) := tc_inv a b (p56220 a b)
theorem p56222 : (c8039 a b) = (c8083 a b) := tc_sym (p56218 a b)
theorem p56223 : (c8041 a b) = (c8084 a b) := tc_col a b (p56222 a b) (p40097 a b) (p40862 a b)
theorem p56224 : (c8084 a b) = (c8041 a b) := tc_sym (p56223 a b)
theorem p56228 : (c8041 a b) = (c8084 a b) := tc_sym (p56224 a b)
theorem p56229 : (c7547 a b) = (c7762 a b) := tc_col a b (p56228 a b) (p40095 a b) (p40864 a b)
theorem p56230 : (c7762 a b) = (c7547 a b) := tc_sym (p56229 a b)
theorem p56231 : (c7547 a b) = (c7762 a b) := tc_sym (p56230 a b)
theorem p56232 : (c7547 a b) * TCGen.eval a b TCGen.a = (c7761 a b) := tc_cong a b (p56231 a b) (p37209 a b) rfl
theorem p56233 : (c7761 a b) * TCGen.eval a b TCGen.A = (c7547 a b) := tc_inv a b (p56232 a b)
theorem p56234 : (c9778 a b) * TCGen.eval a b TCGen.B = (c9791 a b) := rfl
theorem p56235 : (c9791 a b) * TCGen.eval a b TCGen.b = (c9778 a b) := tc_inv a b (p56234 a b)
theorem p56236 : (c9791 a b) * TCGen.eval a b TCGen.A = (c9792 a b) := rfl
theorem p56237 : (c9792 a b) * TCGen.eval a b TCGen.a = (c9791 a b) := tc_inv a b (p56236 a b)
theorem p56238 : (c9791 a b) * TCGen.eval a b TCGen.a = (c9793 a b) := rfl
theorem p56239 : (c9793 a b) * TCGen.eval a b TCGen.A = (c9791 a b) := tc_inv a b (p56238 a b)
theorem p56240 : (c9793 a b) * TCGen.eval a b TCGen.B = (c9794 a b) := rfl
theorem p56241 : (c9794 a b) * TCGen.eval a b TCGen.b = (c9793 a b) := tc_inv a b (p56240 a b)
theorem p56242 : (c9794 a b) * TCGen.eval a b TCGen.A = (c9795 a b) := rfl
theorem p56243 : (c9795 a b) * TCGen.eval a b TCGen.a = (c9794 a b) := tc_inv a b (p56242 a b)
theorem p56244 : (c9795 a b) * TCGen.eval a b TCGen.a = (c4038 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c636 a b)) (p55994 a b)) (p13399 a b)) (p56005 a b)) (p55603 a b)) (p55604 a b)) (p55889 a b)) (p56234 a b)) (p56236 a b)) (p56237 a b)) (p56238 a b)) (p56240 a b)) (p56242 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c636 a b)) (p55994 a b)) (p13398 a b)) (p13396 a b)) rfl
theorem p56245 : (c9794 a b) = (c4038 a b) := tc_col a b rfl (p56243 a b) (p56244 a b)
theorem p56246 : (c4038 a b) = (c9794 a b) := tc_sym (p56245 a b)
theorem p56247 : (c9794 a b) = (c4038 a b) := tc_sym (p56246 a b)
theorem p56248 : (c4038 a b) = (c9794 a b) := tc_sym (p56247 a b)
theorem p56249 : (c4038 a b) * TCGen.eval a b TCGen.A = (c9795 a b) := tc_cong a b (p56248 a b) (p56242 a b) rfl
theorem p56250 : (c9795 a b) * TCGen.eval a b TCGen.a = (c4038 a b) := tc_inv a b (p56249 a b)
theorem p56251 : (c4038 a b) = (c9794 a b) := tc_sym (p56247 a b)
theorem p56252 : (c1081 a b) = (c9793 a b) := tc_col a b (p56251 a b) (p13369 a b) (p56241 a b)
theorem p56253 : (c9793 a b) = (c1081 a b) := tc_sym (p56252 a b)
theorem p56254 : (c1081 a b) = (c9793 a b) := tc_sym (p56253 a b)
theorem p56255 : (c5339 a b) = (c9791 a b) := tc_col a b (p56254 a b) (p20475 a b) (p56239 a b)
theorem p56256 : (c9791 a b) = (c5339 a b) := tc_sym (p56255 a b)
theorem p56260 : (c5339 a b) = (c9791 a b) := tc_sym (p56256 a b)
theorem p56261 : (c9355 a b) = (c9778 a b) := tc_col a b (p56260 a b) (p53177 a b) (p56235 a b)
theorem p56262 : (c9778 a b) = (c9355 a b) := tc_sym (p56261 a b)
theorem p56263 : (c9355 a b) = (c9778 a b) := tc_sym (p56262 a b)
theorem p56264 : (c9355 a b) * TCGen.eval a b TCGen.a = (c9639 a b) := tc_cong a b (p56263 a b) (p55966 a b) rfl
theorem p56265 : (c9639 a b) * TCGen.eval a b TCGen.A = (c9355 a b) := tc_inv a b (p56264 a b)
theorem p56266 : (c9355 a b) = (c9778 a b) := tc_sym (p56262 a b)
theorem p56267 : (c9355 a b) * TCGen.eval a b TCGen.A = (c9101 a b) := tc_cong a b (p56266 a b) (p55890 a b) rfl
theorem p56268 : (c9101 a b) * TCGen.eval a b TCGen.a = (c9355 a b) := tc_inv a b (p56267 a b)
theorem p56269 : (c9780 a b) * TCGen.eval a b TCGen.B = (c9796 a b) := rfl
theorem p56270 : (c9796 a b) * TCGen.eval a b TCGen.b = (c9780 a b) := tc_inv a b (p56269 a b)
theorem p56271 : (c9796 a b) * TCGen.eval a b TCGen.a = (c7763 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c636 a b)) (p55994 a b)) (p13398 a b)) (p55981 a b)) (p56269 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c636 a b)) (p1914 a b)) (p22921 a b)) (p56093 a b)) (p24221 a b)) (p55368 a b)) (p55379 a b)) (p55381 a b)) (p37225 a b)) (p17010 a b)) (p17012 a b)) (p37681 a b)) rfl
theorem p56272 : (c7763 a b) * TCGen.eval a b TCGen.A = (c9796 a b) := tc_inv a b (p56271 a b)
theorem p56273 : (c9386 a b) * TCGen.eval a b TCGen.A = (c8462 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c636 a b)) (p55994 a b)) (p13398 a b)) (p13396 a b)) (p13369 a b)) (p3199 a b)) (p38964 a b)) (p5514 a b)) (p39005 a b)) (p38994 a b)) (p51523 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c636 a b)) (p23083 a b)) (p55641 a b)) (p55643 a b)) (p55510 a b)) (p43752 a b)) rfl
theorem p56274 : (c8462 a b) * TCGen.eval a b TCGen.a = (c9386 a b) := tc_inv a b (p56273 a b)
theorem p56275 : (c9611 a b) * TCGen.eval a b TCGen.b = (c9797 a b) := rfl
theorem p56276 : (c9797 a b) * TCGen.eval a b TCGen.B = (c9611 a b) := tc_inv a b (p56275 a b)
theorem p56277 : (c9797 a b) * TCGen.eval a b TCGen.b = (c9798 a b) := rfl
theorem p56278 : (c9798 a b) * TCGen.eval a b TCGen.B = (c9797 a b) := tc_inv a b (p56277 a b)
theorem p56279 : (c9798 a b) * TCGen.eval a b TCGen.b = (c9610 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c636 a b)) (p55994 a b)) (p13398 a b)) (p51953 a b)) (p16346 a b)) (p56050 a b)) (p56275 a b)) (p56277 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c636 a b)) (p23083 a b)) (p23081 a b)) (p22925 a b)) (p22921 a b)) (p56093 a b)) (p24222 a b)) (p24268 a b)) (p56088 a b)) rfl
theorem p56280 : (c9610 a b) * TCGen.eval a b TCGen.B = (c9798 a b) := tc_inv a b (p56279 a b)
theorem p56281 : (c9796 a b) * TCGen.eval a b TCGen.B = (c9799 a b) := rfl
theorem p56282 : (c9799 a b) * TCGen.eval a b TCGen.b = (c9796 a b) := tc_inv a b (p56281 a b)
theorem p56283 : (c9799 a b) * TCGen.eval a b TCGen.B = (c9800 a b) := rfl
theorem p56284 : (c9800 a b) * TCGen.eval a b TCGen.b = (c9799 a b) := tc_inv a b (p56283 a b)
theorem p56285 : (c9800 a b) * TCGen.eval a b TCGen.a = (c9801 a b) := rfl
theorem p56286 : (c9801 a b) * TCGen.eval a b TCGen.A = (c9800 a b) := tc_inv a b (p56285 a b)
theorem p56287 : (c9801 a b) * TCGen.eval a b TCGen.B = (c9802 a b) := rfl
theorem p56288 : (c9802 a b) * TCGen.eval a b TCGen.b = (c9801 a b) := tc_inv a b (p56287 a b)
theorem p56289 : (c9802 a b) * TCGen.eval a b TCGen.B = (c9803 a b) := rfl
theorem p56290 : (c9803 a b) * TCGen.eval a b TCGen.b = (c9802 a b) := tc_inv a b (p56289 a b)
theorem p56291 : (c9803 a b) * TCGen.eval a b TCGen.B = (c9665 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c636 a b)) (p55994 a b)) (p56057 a b)) (p16345 a b)) (p51954 a b)) (p55981 a b)) (p56269 a b)) (p56281 a b)) (p56283 a b)) (p56285 a b)) (p56287 a b)) (p56289 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c636 a b)) (p1914 a b)) (p22924 a b)) (p23080 a b)) (p55912 a b)) rfl
theorem p56292 : (c9665 a b) * TCGen.eval a b TCGen.b = (c9803 a b) := tc_inv a b (p56291 a b)
theorem p56293 : (c9666 a b) * TCGen.eval a b TCGen.B = (c9804 a b) := rfl
theorem p56294 : (c9804 a b) * TCGen.eval a b TCGen.b = (c9666 a b) := tc_inv a b (p56293 a b)
theorem p56296 : (c9787 a b) * TCGen.eval a b TCGen.b = (c9805 a b) := rfl
theorem p56297 : (c9805 a b) * TCGen.eval a b TCGen.B = (c9787 a b) := tc_inv a b (p56296 a b)
theorem p56299 : (c5307 a b) * TCGen.eval a b TCGen.a = (c9574 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c637 a b)) (p1916 a b)) (p20194 a b)) (p20200 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c637 a b)) (p22924 a b)) (p22852 a b)) (p22910 a b)) (p48181 a b)) (p40467 a b)) (p10905 a b)) (p11143 a b)) (p53317 a b)) rfl
theorem p56300 : (c9574 a b) * TCGen.eval a b TCGen.A = (c5307 a b) := tc_inv a b (p56299 a b)
theorem p56301 : (c3764 a b) * TCGen.eval a b TCGen.b = (c9666 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c637 a b)) (p1916 a b)) (p6410 a b)) (p2586 a b)) (p20097 a b)) (p2849 a b)) (p32034 a b)) (p32052 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c637 a b)) (p1915 a b)) (p23083 a b)) (p55912 a b)) (p54358 a b)) rfl
theorem p56302 : (c3764 a b) = (c9804 a b) := tc_col_i a b (p56301 a b) (p56293 a b) rfl
theorem p56303 : (c9804 a b) = (c3764 a b) := tc_sym (p56302 a b)
theorem p56304 : (c3764 a b) = (c9804 a b) := tc_sym (p56303 a b)
theorem p56305 : (c3764 a b) * TCGen.eval a b TCGen.b = (c9666 a b) := tc_cong a b (p56304 a b) (p56294 a b) rfl
theorem p56306 : (c9666 a b) * TCGen.eval a b TCGen.B = (c3764 a b) := tc_inv a b (p56305 a b)
theorem p56307 : (c3795 a b) * TCGen.eval a b TCGen.B = (c9665 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c637 a b)) (p1916 a b)) (p1918 a b)) (p2662 a b)) (p20097 a b)) (p3134 a b)) (p3132 a b)) (p32052 a b)) (p44397 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c637 a b)) (p22924 a b)) (p23080 a b)) (p55912 a b)) rfl
theorem p56308 : (c3795 a b) = (c9803 a b) := tc_col_i a b (p56307 a b) (p56292 a b) rfl
theorem p56309 : (c9803 a b) = (c3795 a b) := tc_sym (p56308 a b)
theorem p56310 : (c3795 a b) = (c9803 a b) := tc_sym (p56309 a b)
theorem p56311 : (c3764 a b) = (c9802 a b) := tc_col a b (p56310 a b) (p44396 a b) (p56290 a b)
theorem p56312 : (c9802 a b) = (c3764 a b) := tc_sym (p56311 a b)
theorem p56313 : (c3795 a b) = (c9803 a b) := tc_sym (p56309 a b)
theorem p56314 : (c3795 a b) * TCGen.eval a b TCGen.B = (c9665 a b) := tc_cong a b (p56313 a b) (p56291 a b) rfl
theorem p56315 : (c9665 a b) * TCGen.eval a b TCGen.b = (c3795 a b) := tc_inv a b (p56314 a b)
theorem p56316 : (c3764 a b) = (c9802 a b) := tc_sym (p56312 a b)
theorem p56317 : (c9666 a b) = (c9801 a b) := tc_col a b (p56316 a b) (p56305 a b) (p56288 a b)
theorem p56318 : (c9801 a b) = (c9666 a b) := tc_sym (p56317 a b)
theorem p56319 : (c9666 a b) = (c9801 a b) := tc_sym (p56318 a b)
theorem p56320 : (c9787 a b) = (c9800 a b) := tc_col a b (p56319 a b) (p55975 a b) (p56286 a b)
theorem p56321 : (c9800 a b) = (c9787 a b) := tc_sym (p56320 a b)
theorem p56322 : (c9787 a b) = (c9800 a b) := tc_sym (p56321 a b)
theorem p56323 : (c9805 a b) = (c9799 a b) := tc_col a b (p56322 a b) (p56296 a b) (p56284 a b)
theorem p56324 : (c9799 a b) = (c9805 a b) := tc_sym (p56323 a b)
theorem p56325 : (c9805 a b) = (c9799 a b) := tc_sym (p56324 a b)
theorem p56326 : (c9799 a b) = (c9805 a b) := tc_sym (p56325 a b)
theorem p56327 : (c9799 a b) * TCGen.eval a b TCGen.B = (c9787 a b) := tc_cong a b (p56326 a b) (p56297 a b) rfl
theorem p56328 : (c9787 a b) * TCGen.eval a b TCGen.b = (c9799 a b) := tc_inv a b (p56327 a b)
theorem p56329 : (c6062 a b) * TCGen.eval a b TCGen.a = (c9806 a b) := rfl
theorem p56330 : (c9806 a b) * TCGen.eval a b TCGen.A = (c6062 a b) := tc_inv a b (p56329 a b)
theorem p56331 : (c9806 a b) * TCGen.eval a b TCGen.a = (c9807 a b) := rfl
theorem p56332 : (c9807 a b) * TCGen.eval a b TCGen.A = (c9806 a b) := tc_inv a b (p56331 a b)
theorem p56333 : (c9807 a b) * TCGen.eval a b TCGen.B = (c9808 a b) := rfl
theorem p56335 : (c9808 a b) * TCGen.eval a b TCGen.a = (c9809 a b) := rfl
theorem p56336 : (c9809 a b) * TCGen.eval a b TCGen.A = (c9808 a b) := tc_inv a b (p56335 a b)
theorem p56337 : (c9809 a b) * TCGen.eval a b TCGen.a = (c8565 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c637 a b)) (p1916 a b)) (p20194 a b)) (p48132 a b)) (p56093 a b)) (p24258 a b)) (p56329 a b)) (p56331 a b)) (p56333 a b)) (p56335 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c637 a b)) (p22924 a b)) (p22852 a b)) (p22910 a b)) (p48120 a b)) (p44797 a b)) (p44799 a b)) rfl
theorem p56338 : (c8565 a b) * TCGen.eval a b TCGen.A = (c9809 a b) := tc_inv a b (p56337 a b)
theorem p56339 : (c2304 a b) * TCGen.eval a b TCGen.B = (c9810 a b) := rfl
theorem p56340 : (c9810 a b) * TCGen.eval a b TCGen.b = (c2304 a b) := tc_inv a b (p56339 a b)
theorem p56341 : (c9810 a b) * TCGen.eval a b TCGen.B = (c8322 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c637 a b)) (p1916 a b)) (p20194 a b)) (p20200 a b)) (p21148 a b)) (p21141 a b)) (p3299 a b)) (p41130 a b)) (p7272 a b)) (p7276 a b)) (p7302 a b)) (p56339 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c637 a b)) (p22924 a b)) (p23080 a b)) (p55912 a b)) (p54357 a b)) rfl
theorem p56342 : (c8322 a b) * TCGen.eval a b TCGen.b = (c9810 a b) := tc_inv a b (p56341 a b)
theorem p56343 : (c5918 a b) * TCGen.eval a b TCGen.a = (c9811 a b) := rfl
theorem p56345 : (c9811 a b) * TCGen.eval a b TCGen.b = (c8591 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c637 a b)) (p1916 a b)) (p6410 a b)) (p2587 a b)) (p20182 a b)) (p3474 a b)) (p15582 a b)) (p20612 a b)) (p35063 a b)) (p56343 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c637 a b)) (p22924 a b)) (p22852 a b)) (p11460 a b)) (p11458 a b)) (p23009 a b)) (p55584 a b)) rfl
theorem p56346 : (c8591 a b) * TCGen.eval a b TCGen.B = (c9811 a b) := tc_inv a b (p56345 a b)
theorem p56347 : (c8973 a b) * TCGen.eval a b TCGen.A = (c9812 a b) := rfl
theorem p56348 : (c9812 a b) * TCGen.eval a b TCGen.a = (c8973 a b) := tc_inv a b (p56347 a b)
theorem p56349 : (c9812 a b) * TCGen.eval a b TCGen.B = (c5259 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c637 a b)) (p1916 a b)) (p6410 a b)) (p3018 a b)) (p20284 a b)) (p20503 a b)) (p47822 a b)) (p56347 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c637 a b)) (p22924 a b)) (p22853 a b)) (p22855 a b)) (p48110 a b)) (p11217 a b)) (p3001 a b)) (p30851 a b)) (p19747 a b)) rfl
theorem p56350 : (c5259 a b) * TCGen.eval a b TCGen.b = (c9812 a b) := tc_inv a b (p56349 a b)
theorem p56351 : (c9806 a b) * TCGen.eval a b TCGen.B = (c9813 a b) := rfl
theorem p56353 : (c9813 a b) * TCGen.eval a b TCGen.a = (c2577 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c638 a b)) (p20194 a b)) (p48132 a b)) (p56093 a b)) (p24258 a b)) (p56329 a b)) (p56351 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c638 a b)) (p6410 a b)) (p3018 a b)) (p30816 a b)) (p8437 a b)) (p8435 a b)) rfl
theorem p56354 : (c2577 a b) * TCGen.eval a b TCGen.A = (c9813 a b) := tc_inv a b (p56353 a b)
theorem p56355 : (c6062 a b) * TCGen.eval a b TCGen.B = (c9814 a b) := rfl
theorem p56356 : (c9814 a b) * TCGen.eval a b TCGen.b = (c6062 a b) := tc_inv a b (p56355 a b)
theorem p56357 : (c9814 a b) * TCGen.eval a b TCGen.A = (c9815 a b) := rfl
theorem p56358 : (c9815 a b) * TCGen.eval a b TCGen.a = (c9814 a b) := tc_inv a b (p56357 a b)
theorem p56359 : (c9814 a b) * TCGen.eval a b TCGen.a = (c5731 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c638 a b)) (p20194 a b)) (p48132 a b)) (p56093 a b)) (p24221 a b)) (p24220 a b)) (p24258 a b)) (p56355 a b)) (p56357 a b)) (p56358 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c638 a b)) (p20194 a b)) (p20196 a b)) (p22936 a b)) (p49007 a b)) (p49008 a b)) (p22938 a b)) rfl
theorem p56360 : (c5731 a b) * TCGen.eval a b TCGen.A = (c9814 a b) := tc_inv a b (p56359 a b)
theorem p56361 : (c1843 a b) * TCGen.eval a b TCGen.b = (c9816 a b) := rfl
theorem p56362 : (c9816 a b) * TCGen.eval a b TCGen.B = (c1843 a b) := tc_inv a b (p56361 a b)
theorem p56363 : (c9816 a b) * TCGen.eval a b TCGen.a = (c9817 a b) := rfl
theorem p56365 : (c9817 a b) * TCGen.eval a b TCGen.B = (c9818 a b) := rfl
theorem p56366 : (c9818 a b) * TCGen.eval a b TCGen.b = (c9817 a b) := tc_inv a b (p56365 a b)
theorem p56367 : (c9818 a b) * TCGen.eval a b TCGen.a = (c7982 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c638 a b)) (p20194 a b)) (p20196 a b)) (p56114 a b)) (p54214 a b)) (p5733 a b)) (p56361 a b)) (p56363 a b)) (p56365 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c638 a b)) (p6410 a b)) (p3018 a b)) (p20284 a b)) (p20271 a b)) (p11116 a b)) (p39734 a b)) (p39732 a b)) rfl
theorem p56368 : (c7982 a b) * TCGen.eval a b TCGen.A = (c9818 a b) := tc_inv a b (p56367 a b)
theorem p56369 : (c9574 a b) * TCGen.eval a b TCGen.b = (c9819 a b) := rfl
theorem p56370 : (c9819 a b) * TCGen.eval a b TCGen.B = (c9574 a b) := tc_inv a b (p56369 a b)
theorem p56371 : (c9819 a b) * TCGen.eval a b TCGen.b = (c9820 a b) := rfl
theorem p56372 : (c9820 a b) * TCGen.eval a b TCGen.B = (c9819 a b) := tc_inv a b (p56371 a b)
theorem p56373 : (c9820 a b) * TCGen.eval a b TCGen.b = (c9571 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c638 a b)) (p20194 a b)) (p20196 a b)) (p20198 a b)) (p21147 a b)) (p56299 a b)) (p56369 a b)) (p56371 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c638 a b)) (p1918 a b)) (p2662 a b)) (p2585 a b)) (p3018 a b)) (p20284 a b)) (p23228 a b)) (p23229 a b)) (p54794 a b)) rfl
theorem p56374 : (c9571 a b) * TCGen.eval a b TCGen.B = (c9820 a b) := tc_inv a b (p56373 a b)
theorem p56375 : (c7879 a b) * TCGen.eval a b TCGen.a = (c1057 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c639 a b)) (p1920 a b)) (p2831 a b)) (p6250 a b)) (p31143 a b)) (p16707 a b)) (p51094 a b)) (p31161 a b)) (p5253 a b)) (p5196 a b)) (p37716 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c639 a b)) (p2662 a b)) (p2584 a b)) (p2673 a b)) (p2776 a b)) (p3134 a b)) rfl
theorem p56376 : (c7879 a b) = (c5315 a b) := tc_col_i a b (p56375 a b) (p20296 a b) rfl
theorem p56377 : (c5315 a b) = (c7879 a b) := tc_sym (p56376 a b)
theorem p56378 : (c7879 a b) = (c5315 a b) := tc_sym (p56377 a b)
theorem p56379 : (c5315 a b) = (c7879 a b) := tc_sym (p56378 a b)
theorem p56380 : (c5334 a b) = (c1677 a b) := tc_col a b (p56379 a b) (p20457 a b) (p37717 a b)
theorem p56381 : (c1677 a b) = (c5334 a b) := tc_sym (p56380 a b)
theorem p56382 : (c5334 a b) = (c1677 a b) := tc_sym (p56381 a b)
theorem p56383 : (c5315 a b) = (c7879 a b) := tc_sym (p56378 a b)
theorem p56384 : (c6222 a b) = (c7880 a b) := tc_col a b (p56383 a b) (p50343 a b) (p37718 a b)
theorem p56385 : (c7880 a b) = (c6222 a b) := tc_sym (p56384 a b)
theorem p56386 : (c5315 a b) = (c7879 a b) := tc_sym (p56378 a b)
theorem p56387 : (c6384 a b) = (c7884 a b) := tc_col a b (p56386 a b) (p25391 a b) (p37730 a b)
theorem p56388 : (c7884 a b) = (c6384 a b) := tc_sym (p56387 a b)
theorem p56389 : (c1677 a b) = (c5334 a b) := tc_sym (p56382 a b)
theorem p56390 : (c1677 a b) * TCGen.eval a b TCGen.a = (c5315 a b) := tc_cong a b (p56389 a b) (p20456 a b) rfl
theorem p56391 : (c5315 a b) * TCGen.eval a b TCGen.A = (c1677 a b) := tc_inv a b (p56390 a b)
theorem p56392 : (c1677 a b) = (c5334 a b) := tc_sym (p56382 a b)
theorem p56393 : (c5303 a b) = (c5333 a b) := tc_col a b (p56392 a b) (p31177 a b) (p20455 a b)
theorem p56394 : (c5333 a b) = (c5303 a b) := tc_sym (p56393 a b)
theorem p56395 : (c6222 a b) = (c7880 a b) := tc_sym (p56385 a b)
theorem p56396 : (c6223 a b) = (c7881 a b) := tc_col a b (p56395 a b) (p24694 a b) (p37720 a b)
theorem p56397 : (c7881 a b) = (c6223 a b) := tc_sym (p56396 a b)
theorem p56398 : (c6384 a b) = (c7884 a b) := tc_sym (p56388 a b)
theorem p56399 : (c6384 a b) * TCGen.eval a b TCGen.B = (c7885 a b) := tc_cong a b (p56398 a b) (p37732 a b) rfl
theorem p56400 : (c7885 a b) * TCGen.eval a b TCGen.b = (c6384 a b) := tc_inv a b (p56399 a b)
theorem p56401 : (c5303 a b) = (c5333 a b) := tc_sym (p56394 a b)
theorem p56402 : (c5303 a b) * TCGen.eval a b TCGen.A = (c5143 a b) := tc_cong a b (p56401 a b) (p20453 a b) rfl
theorem p56403 : (c5143 a b) * TCGen.eval a b TCGen.a = (c5303 a b) := tc_inv a b (p56402 a b)
theorem p56404 : (c6223 a b) = (c7881 a b) := tc_sym (p56397 a b)
theorem p56405 : (c6224 a b) = (c7882 a b) := tc_col a b (p56404 a b) (p24696 a b) (p37722 a b)
theorem p56406 : (c7882 a b) = (c6224 a b) := tc_sym (p56405 a b)
theorem p56407 : (c6224 a b) = (c7882 a b) := tc_sym (p56406 a b)
theorem p56408 : (c6224 a b) * TCGen.eval a b TCGen.a = (c7883 a b) := tc_cong a b (p56407 a b) (p37724 a b) rfl
theorem p56409 : (c7883 a b) * TCGen.eval a b TCGen.A = (c6224 a b) := tc_inv a b (p56408 a b)
theorem p56410 : (c8342 a b) * TCGen.eval a b TCGen.b = (c2579 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c639 a b)) (p1920 a b)) (p2831 a b)) (p19203 a b)) (p5978 a b)) (p5980 a b)) (p22716 a b)) (p54489 a b)) (p21940 a b)) (p54420 a b)) (p55157 a b)) (p42777 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c639 a b)) (p2662 a b)) (p2585 a b)) (p3018 a b)) (p30816 a b)) rfl
theorem p56411 : (c2579 a b) * TCGen.eval a b TCGen.B = (c8342 a b) := tc_inv a b (p56410 a b)
theorem p56412 : (c8343 a b) * TCGen.eval a b TCGen.B = (c2578 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c639 a b)) (p1920 a b)) (p2831 a b)) (p20175 a b)) (p22971 a b)) (p5980 a b)) (p22716 a b)) (p46322 a b)) (p52161 a b)) (p54420 a b)) (p55157 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c639 a b)) (p1919 a b)) (p6410 a b)) (p3018 a b)) (p30816 a b)) (p8437 a b)) rfl
theorem p56413 : (c2578 a b) * TCGen.eval a b TCGen.b = (c8343 a b) := tc_inv a b (p56412 a b)
theorem p56414 : (c7173 a b) * TCGen.eval a b TCGen.b = (c9821 a b) := rfl
theorem p56415 : (c9821 a b) * TCGen.eval a b TCGen.B = (c7173 a b) := tc_inv a b (p56414 a b)
theorem p56416 : (c9821 a b) * TCGen.eval a b TCGen.a = (c7390 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c640 a b)) (p13765 a b)) (p13767 a b)) (p44133 a b)) (p30448 a b)) (p30450 a b)) (p56414 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c640 a b)) (p23329 a b)) (p10822 a b)) (p10820 a b)) (p10818 a b)) (p32661 a b)) rfl
theorem p56417 : (c7390 a b) * TCGen.eval a b TCGen.A = (c9821 a b) := tc_inv a b (p56416 a b)
theorem p56418 : (c7172 a b) * TCGen.eval a b TCGen.B = (c9822 a b) := rfl
theorem p56419 : (c9822 a b) * TCGen.eval a b TCGen.b = (c7172 a b) := tc_inv a b (p56418 a b)
theorem p56420 : (c9822 a b) * TCGen.eval a b TCGen.B = (c9821 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c640 a b)) (p13765 a b)) (p5221 a b)) (p53842 a b)) (p30448 a b)) (p56418 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c640 a b)) (p1924 a b)) (p55035 a b)) (p10820 a b)) (p50717 a b)) (p50596 a b)) (p56417 a b)) rfl
theorem p56421 : (c9821 a b) * TCGen.eval a b TCGen.b = (c9822 a b) := tc_inv a b (p56420 a b)
theorem p56422 : (c9718 a b) * TCGen.eval a b TCGen.a = (c9576 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c640 a b)) (p13765 a b)) (p1881 a b)) (p1882 a b)) (p21265 a b)) (p21254 a b)) (p2416 a b)) (p49876 a b)) (p21259 a b)) (p54925 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c640 a b)) (p23329 a b)) (p10823 a b)) (p43508 a b)) (p14721 a b)) (p14723 a b)) (p53344 a b)) rfl
theorem p56423 : (c9718 a b) = (c1482 a b) := tc_col_i a b (p56422 a b) (p53342 a b) rfl
theorem p56424 : (c1482 a b) = (c9718 a b) := tc_sym (p56423 a b)
theorem p56425 : (c9718 a b) = (c1482 a b) := tc_sym (p56424 a b)
theorem p56426 : (c1482 a b) = (c9718 a b) := tc_sym (p56425 a b)
theorem p56427 : (c1482 a b) * TCGen.eval a b TCGen.A = (c4139 a b) := tc_cong a b (p56426 a b) (p54926 a b) rfl
theorem p56428 : (c4139 a b) * TCGen.eval a b TCGen.a = (c1482 a b) := tc_inv a b (p56427 a b)
theorem p56429 : (c1482 a b) = (c9718 a b) := tc_sym (p56425 a b)
theorem p56430 : (c1483 a b) = (c9719 a b) := tc_col a b (p56429 a b) (p4481 a b) (p54927 a b)
theorem p56431 : (c9719 a b) = (c1483 a b) := tc_sym (p56430 a b)
theorem p56432 : (c1483 a b) = (c9719 a b) := tc_sym (p56431 a b)
theorem p56433 : (c7268 a b) = (c9720 a b) := tc_col a b (p56432 a b) (p31561 a b) (p54929 a b)
theorem p56434 : (c9720 a b) = (c7268 a b) := tc_sym (p56433 a b)
theorem p56435 : (c7268 a b) = (c9720 a b) := tc_sym (p56434 a b)
theorem p56436 : (c7268 a b) * TCGen.eval a b TCGen.b = (c9721 a b) := tc_cong a b (p56435 a b) (p54931 a b) rfl
theorem p56438 : (c9659 a b) * TCGen.eval a b TCGen.a = (c9823 a b) := rfl
theorem p56439 : (c9823 a b) * TCGen.eval a b TCGen.A = (c9659 a b) := tc_inv a b (p56438 a b)
theorem p56440 : (c9823 a b) * TCGen.eval a b TCGen.b = (c9824 a b) := rfl
theorem p56441 : (c9824 a b) * TCGen.eval a b TCGen.B = (c9823 a b) := tc_inv a b (p56440 a b)
theorem p56442 : (c9824 a b) * TCGen.eval a b TCGen.a = (c9825 a b) := rfl
theorem p56443 : (c9825 a b) * TCGen.eval a b TCGen.A = (c9824 a b) := tc_inv a b (p56442 a b)
theorem p56444 : (c9825 a b) * TCGen.eval a b TCGen.B = (c9826 a b) := rfl
theorem p56445 : (c9826 a b) * TCGen.eval a b TCGen.b = (c9825 a b) := tc_inv a b (p56444 a b)
theorem p56446 : (c9826 a b) * TCGen.eval a b TCGen.a = (c935 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c640 a b)) (p13765 a b)) (p13767 a b)) (p2347 a b)) (p44146 a b)) (p19956 a b)) (p14881 a b)) (p44154 a b)) (p54323 a b)) (p56438 a b)) (p56440 a b)) (p56442 a b)) (p56444 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c640 a b)) (p1924 a b)) (p1926 a b)) (p55077 a b)) rfl
theorem p56447 : (c935 a b) * TCGen.eval a b TCGen.A = (c9826 a b) := tc_inv a b (p56446 a b)
theorem p56448 : (c2352 a b) * TCGen.eval a b TCGen.A = (c9827 a b) := rfl
theorem p56449 : (c9827 a b) * TCGen.eval a b TCGen.a = (c2352 a b) := tc_inv a b (p56448 a b)
theorem p56450 : (c9827 a b) * TCGen.eval a b TCGen.b = (c9828 a b) := rfl
theorem p56452 : (c9828 a b) * TCGen.eval a b TCGen.a = (c9829 a b) := rfl
theorem p56453 : (c9829 a b) * TCGen.eval a b TCGen.A = (c9828 a b) := tc_inv a b (p56452 a b)
theorem p56454 : (c9829 a b) * TCGen.eval a b TCGen.b = (c9830 a b) := rfl
theorem p56455 : (c9830 a b) * TCGen.eval a b TCGen.B = (c9829 a b) := tc_inv a b (p56454 a b)
theorem p56456 : (c9830 a b) * TCGen.eval a b TCGen.A = (c9831 a b) := rfl
theorem p56457 : (c9831 a b) * TCGen.eval a b TCGen.a = (c9830 a b) := tc_inv a b (p56456 a b)
theorem p56458 : (c9831 a b) * TCGen.eval a b TCGen.b = (c9576 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c640 a b)) (p13765 a b)) (p13767 a b)) (p20772 a b)) (p50945 a b)) (p54888 a b)) (p21892 a b)) (p56448 a b)) (p56450 a b)) (p56452 a b)) (p56454 a b)) (p56456 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c640 a b)) (p23329 a b)) (p43520 a b)) (p14723 a b)) (p53344 a b)) rfl
theorem p56459 : (c9576 a b) * TCGen.eval a b TCGen.B = (c9831 a b) := tc_inv a b (p56458 a b)
theorem p56460 : (c3089 a b) * TCGen.eval a b TCGen.a = (c2642 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c640 a b)) (p13765 a b)) (p13767 a b)) (p20772 a b)) (p20984 a b)) (p20988 a b)) (p50847 a b)) (p12658 a b)) (p50818 a b)) (p50779 a b)) (p50900 a b)) (p53446 a b)) (p10103 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c640 a b)) (p1924 a b)) (p2398 a b)) (p55046 a b)) rfl
theorem p56461 : (c2642 a b) * TCGen.eval a b TCGen.A = (c3089 a b) := tc_inv a b (p56460 a b)
theorem p56462 : (c1686 a b) * TCGen.eval a b TCGen.b = (c6749 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c640 a b)) (p13765 a b)) (p13767 a b)) (p44133 a b)) (p53841 a b)) (p5219 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c640 a b)) (p23329 a b)) (p10822 a b)) (p55036 a b)) (p1926 a b)) (p55077 a b)) (p2796 a b)) (p55085 a b)) (p13558 a b)) (p23338 a b)) (p39713 a b)) rfl
theorem p56463 : (c6749 a b) * TCGen.eval a b TCGen.B = (c1686 a b) := tc_inv a b (p56462 a b)
theorem p56464 : (c2643 a b) * TCGen.eval a b TCGen.B = (c9832 a b) := rfl
theorem p56465 : (c9832 a b) * TCGen.eval a b TCGen.b = (c2643 a b) := tc_inv a b (p56464 a b)
theorem p56466 : (c9832 a b) * TCGen.eval a b TCGen.a = (c7972 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c641 a b)) (p2398 a b)) (p55046 a b)) (p8691 a b)) (p56464 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c641 a b)) (p55035 a b)) (p10820 a b)) (p50717 a b)) rfl
theorem p56467 : (c7972 a b) * TCGen.eval a b TCGen.A = (c9832 a b) := tc_inv a b (p56466 a b)
theorem p56468 : (c9758 a b) * TCGen.eval a b TCGen.b = (c2308 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c641 a b)) (p2398 a b)) (p2413 a b)) (p50970 a b)) (p8688 a b)) (p55616 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c641 a b)) (p1925 a b)) (p23329 a b)) (p10823 a b)) (p39663 a b)) (p28428 a b)) (p36334 a b)) rfl
theorem p56469 : (c2308 a b) * TCGen.eval a b TCGen.B = (c9758 a b) := tc_inv a b (p56468 a b)
theorem p56470 : (c936 a b) * TCGen.eval a b TCGen.a = (c9833 a b) := rfl
theorem p56471 : (c9833 a b) * TCGen.eval a b TCGen.A = (c936 a b) := tc_inv a b (p56470 a b)
theorem p56472 : (c9833 a b) * TCGen.eval a b TCGen.a = (c9834 a b) := rfl
theorem p56474 : (c9834 a b) * TCGen.eval a b TCGen.B = (c9835 a b) := rfl
theorem p56476 : (c9835 a b) * TCGen.eval a b TCGen.a = (c4351 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c641 a b)) (p2398 a b)) (p2604 a b)) (p23293 a b)) (p55077 a b)) (p2797 a b)) (p56470 a b)) (p56472 a b)) (p56474 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c641 a b)) (p55035 a b)) (p10820 a b)) (p32640 a b)) (p3920 a b)) (p55060 a b)) (p54060 a b)) (p14874 a b)) rfl
theorem p56478 : (c2460 a b) * TCGen.eval a b TCGen.b = (c9836 a b) := rfl
theorem p56479 : (c9836 a b) * TCGen.eval a b TCGen.B = (c2460 a b) := tc_inv a b (p56478 a b)
theorem p56480 : (c9836 a b) * TCGen.eval a b TCGen.A = (c9837 a b) := rfl
theorem p56481 : (c9837 a b) * TCGen.eval a b TCGen.a = (c9836 a b) := tc_inv a b (p56480 a b)
theorem p56482 : (c9836 a b) * TCGen.eval a b TCGen.a = (c9838 a b) := rfl
theorem p56483 : (c9838 a b) * TCGen.eval a b TCGen.A = (c9836 a b) := tc_inv a b (p56482 a b)
theorem p56484 : (c9838 a b) * TCGen.eval a b TCGen.b = (c3089 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c641 a b)) (p2398 a b)) (p2604 a b)) (p54873 a b)) (p3483 a b)) (p3482 a b)) (p49688 a b)) (p56478 a b)) (p56480 a b)) (p56481 a b)) (p56482 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c641 a b)) (p2398 a b)) (p55046 a b)) (p56461 a b)) (p10101 a b)) (p10100 a b)) rfl
theorem p56485 : (c3089 a b) * TCGen.eval a b TCGen.B = (c9838 a b) := tc_inv a b (p56484 a b)
theorem p56486 : (c2644 a b) * TCGen.eval a b TCGen.b = (c9839 a b) := rfl
theorem p56487 : (c9839 a b) * TCGen.eval a b TCGen.B = (c2644 a b) := tc_inv a b (p56486 a b)
theorem p56488 : (c9839 a b) * TCGen.eval a b TCGen.b = (c9832 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c641 a b)) (p2398 a b)) (p2413 a b)) (p50970 a b)) (p8689 a b)) (p8691 a b)) (p8693 a b)) (p56486 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c641 a b)) (p1925 a b)) (p23329 a b)) (p10822 a b)) (p10820 a b)) (p10818 a b)) (p32661 a b)) (p50595 a b)) (p56467 a b)) rfl
theorem p56489 : (c9832 a b) * TCGen.eval a b TCGen.B = (c9839 a b) := tc_inv a b (p56488 a b)
theorem p56490 : (c2643 a b) * TCGen.eval a b TCGen.a = (c9840 a b) := rfl
theorem p56491 : (c9840 a b) * TCGen.eval a b TCGen.A = (c2643 a b) := tc_inv a b (p56490 a b)
theorem p56493 : (c7200 a b) * TCGen.eval a b TCGen.b = (c9826 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c642 a b)) (p1927 a b)) (p55035 a b)) (p55058 a b)) (p55060 a b)) (p30544 a b)) (path_step a b (path_step a b (path_nil a b (c642 a b)) (p55077 a b)) (p56447 a b)) rfl
theorem p56494 : (c9826 a b) * TCGen.eval a b TCGen.B = (c7200 a b) := tc_inv a b (p56493 a b)
theorem p56495 : (c3498 a b) * TCGen.eval a b TCGen.a = (c935 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c642 a b)) (p1927 a b)) (p2398 a b)) (p2413 a b)) (p2284 a b)) (p2198 a b)) (p2506 a b)) (p47461 a b)) (p7069 a b)) (p11262 a b)) (p11264 a b)) (path_step a b (path_nil a b (c642 a b)) (p55077 a b)) rfl
theorem p56496 : (c3498 a b) = (c9826 a b) := tc_col_i a b (p56495 a b) (p56447 a b) rfl
theorem p56497 : (c9826 a b) = (c3498 a b) := tc_sym (p56496 a b)
theorem p56498 : (c3498 a b) = (c9826 a b) := tc_sym (p56497 a b)
theorem p56499 : (c3498 a b) * TCGen.eval a b TCGen.a = (c935 a b) := tc_cong a b (p56498 a b) (p56446 a b) rfl
theorem p56500 : (c935 a b) * TCGen.eval a b TCGen.A = (c3498 a b) := tc_inv a b (p56499 a b)
theorem p56501 : (c3498 a b) = (c9826 a b) := tc_sym (p56497 a b)
theorem p56502 : (c3499 a b) = (c9825 a b) := tc_col a b (p56501 a b) (p11266 a b) (p56445 a b)
theorem p56503 : (c9825 a b) = (c3499 a b) := tc_sym (p56502 a b)
theorem p56504 : (c3498 a b) = (c9826 a b) := tc_sym (p56497 a b)
theorem p56505 : (c3498 a b) * TCGen.eval a b TCGen.B = (c7200 a b) := tc_cong a b (p56504 a b) (p56494 a b) rfl
theorem p56506 : (c7200 a b) * TCGen.eval a b TCGen.b = (c3498 a b) := tc_inv a b (p56505 a b)
theorem p56507 : (c3499 a b) = (c9825 a b) := tc_sym (p56503 a b)
theorem p56508 : (c3500 a b) = (c9824 a b) := tc_col a b (p56507 a b) (p11268 a b) (p56443 a b)
theorem p56509 : (c9824 a b) = (c3500 a b) := tc_sym (p56508 a b)
theorem p56510 : (c3500 a b) = (c9824 a b) := tc_sym (p56509 a b)
theorem p56511 : (c7773 a b) = (c9823 a b) := tc_col a b (p56510 a b) (p37248 a b) (p56441 a b)
theorem p56512 : (c9823 a b) = (c7773 a b) := tc_sym (p56511 a b)
theorem p56513 : (c7773 a b) = (c9823 a b) := tc_sym (p56512 a b)
theorem p56514 : (c7773 a b) * TCGen.eval a b TCGen.A = (c9659 a b) := tc_cong a b (p56513 a b) (p56439 a b) rfl
theorem p56515 : (c9659 a b) * TCGen.eval a b TCGen.a = (c7773 a b) := tc_inv a b (p56514 a b)
theorem p56516 : (c9840 a b) * TCGen.eval a b TCGen.B = (c3087 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c642 a b)) (p1927 a b)) (p2398 a b)) (p55046 a b)) (p8691 a b)) (p56490 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c642 a b)) (p1928 a b)) (p13558 a b)) (p5215 a b)) (p23563 a b)) (p5502 a b)) (p30315 a b)) rfl
theorem p56517 : (c9840 a b) = (c3088 a b) := tc_col_i a b (p56516 a b) (p10098 a b) rfl
theorem p56518 : (c3088 a b) = (c9840 a b) := tc_sym (p56517 a b)
theorem p56519 : (c9840 a b) = (c3088 a b) := tc_sym (p56518 a b)
theorem p56520 : (c3088 a b) = (c9840 a b) := tc_sym (p56519 a b)
theorem p56521 : (c3088 a b) * TCGen.eval a b TCGen.A = (c2643 a b) := tc_cong a b (p56520 a b) (p56491 a b) rfl
theorem p56522 : (c2643 a b) * TCGen.eval a b TCGen.a = (c3088 a b) := tc_inv a b (p56521 a b)
theorem p56523 : (c9286 a b) * TCGen.eval a b TCGen.b = (c9841 a b) := rfl
theorem p56524 : (c9841 a b) * TCGen.eval a b TCGen.B = (c9286 a b) := tc_inv a b (p56523 a b)
theorem p56525 : (c9841 a b) * TCGen.eval a b TCGen.a = (c934 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c642 a b)) (p1927 a b)) (p55035 a b)) (p10821 a b)) (p43520 a b)) (p43522 a b)) (p55132 a b)) (p23197 a b)) (p55134 a b)) (p56523 a b)) (path_step a b (path_step a b (path_nil a b (c642 a b)) (p55077 a b)) (p2796 a b)) rfl
theorem p56526 : (c934 a b) * TCGen.eval a b TCGen.A = (c9841 a b) := tc_inv a b (p56525 a b)
theorem p56527 : (c5786 a b) * TCGen.eval a b TCGen.B = (c9841 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c642 a b)) (p1927 a b)) (p1925 a b)) (p23329 a b)) (p43520 a b)) (p14723 a b)) (p23199 a b)) (p23197 a b)) (p23195 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c642 a b)) (p1928 a b)) (p55086 a b)) (p56526 a b)) rfl
theorem p56528 : (c9841 a b) * TCGen.eval a b TCGen.b = (c5786 a b) := tc_inv a b (p56527 a b)
theorem p56529 : (c7494 a b) * TCGen.eval a b TCGen.a = (c9842 a b) := rfl
theorem p56530 : (c9842 a b) * TCGen.eval a b TCGen.A = (c7494 a b) := tc_inv a b (p56529 a b)
theorem p56531 : (c9842 a b) * TCGen.eval a b TCGen.b = (c9843 a b) := rfl
theorem p56532 : (c9843 a b) * TCGen.eval a b TCGen.B = (c9842 a b) := tc_inv a b (p56531 a b)
theorem p56533 : (c9843 a b) * TCGen.eval a b TCGen.a = (c3497 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c642 a b)) (p1927 a b)) (p2398 a b)) (p2604 a b)) (p54873 a b)) (p49688 a b)) (p8083 a b)) (p8084 a b)) (p53682 a b)) (p20627 a b)) (p34784 a b)) (p56529 a b)) (p56531 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c642 a b)) (p55077 a b)) (p56500 a b)) (p11265 a b)) rfl
theorem p56535 : (c7940 a b) * TCGen.eval a b TCGen.a = (c9841 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c642 a b)) (p1927 a b)) (p2398 a b)) (p2413 a b)) (p50970 a b)) (p8688 a b)) (p51838 a b)) (p45535 a b)) (p12509 a b)) (p12511 a b)) (p52077 a b)) (p24694 a b)) (p49938 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c642 a b)) (p55077 a b)) (p2796 a b)) (p56526 a b)) rfl
theorem p56536 : (c9841 a b) * TCGen.eval a b TCGen.A = (c7940 a b) := tc_inv a b (p56535 a b)
theorem p56537 : (c9832 a b) * TCGen.eval a b TCGen.A = (c9844 a b) := rfl
theorem p56538 : (c9844 a b) * TCGen.eval a b TCGen.a = (c9832 a b) := tc_inv a b (p56537 a b)
theorem p56540 : (c6383 a b) * TCGen.eval a b TCGen.a = (c934 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c642 a b)) (p1927 a b)) (p2398 a b)) (p55046 a b)) (p8690 a b)) (p8688 a b)) (p51838 a b)) (p51848 a b)) (p45530 a b)) (p12511 a b)) (p52077 a b)) (p50342 a b)) (p25391 a b)) (p25389 a b)) (path_step a b (path_step a b (path_nil a b (c642 a b)) (p1928 a b)) (p55086 a b)) rfl
theorem p56541 : (c6383 a b) = (c9841 a b) := tc_col_i a b (p56540 a b) (p56526 a b) rfl
theorem p56542 : (c9841 a b) = (c6383 a b) := tc_sym (p56541 a b)
theorem p56543 : (c6383 a b) = (c9841 a b) := tc_sym (p56542 a b)
theorem p56544 : (c6383 a b) * TCGen.eval a b TCGen.a = (c934 a b) := tc_cong a b (p56543 a b) (p56525 a b) rfl
theorem p56545 : (c934 a b) * TCGen.eval a b TCGen.A = (c6383 a b) := tc_inv a b (p56544 a b)
theorem p56546 : (c6383 a b) = (c9841 a b) := tc_sym (p56542 a b)
theorem p56547 : (c6384 a b) = (c7940 a b) := tc_col a b (p56546 a b) (p25388 a b) (p56536 a b)
theorem p56548 : (c7940 a b) = (c6384 a b) := tc_sym (p56547 a b)
theorem p56549 : (c6383 a b) = (c9841 a b) := tc_sym (p56542 a b)
theorem p56550 : (c6383 a b) * TCGen.eval a b TCGen.b = (c5786 a b) := tc_cong a b (p56549 a b) (p56528 a b) rfl
theorem p56551 : (c5786 a b) * TCGen.eval a b TCGen.B = (c6383 a b) := tc_inv a b (p56550 a b)
theorem p56552 : (c6383 a b) = (c9841 a b) := tc_sym (p56542 a b)
theorem p56553 : (c6382 a b) = (c9286 a b) := tc_col a b (p56552 a b) (p25387 a b) (p56524 a b)
theorem p56554 : (c9286 a b) = (c6382 a b) := tc_sym (p56553 a b)
theorem p56555 : (c6384 a b) = (c7940 a b) := tc_sym (p56548 a b)
theorem p56556 : (c6384 a b) * TCGen.eval a b TCGen.A = (c933 a b) := tc_cong a b (p56555 a b) (p39051 a b) rfl
theorem p56557 : (c933 a b) * TCGen.eval a b TCGen.a = (c6384 a b) := tc_inv a b (p56556 a b)
theorem p56558 : (c6384 a b) = (c7940 a b) := tc_sym (p56548 a b)
theorem p56559 : (c7885 a b) = (c6223 a b) := tc_col a b (p56558 a b) (p56399 a b) (p49939 a b)
theorem p56560 : (c6223 a b) = (c7885 a b) := tc_sym (p56559 a b)
theorem p56561 : (c7885 a b) = (c6223 a b) := tc_sym (p56560 a b)
theorem p56562 : (c6382 a b) = (c9286 a b) := tc_sym (p56554 a b)
theorem p56563 : (c6372 a b) = (c9287 a b) := tc_col a b (p56562 a b) (p25385 a b) (p50658 a b)
theorem p56564 : (c9287 a b) = (c6372 a b) := tc_sym (p56563 a b)
theorem p56565 : (c6382 a b) = (c9286 a b) := tc_sym (p56554 a b)
theorem p56566 : (c6382 a b) * TCGen.eval a b TCGen.B = (c5787 a b) := tc_cong a b (p56565 a b) (p55135 a b) rfl
theorem p56567 : (c5787 a b) * TCGen.eval a b TCGen.b = (c6382 a b) := tc_inv a b (p56566 a b)
theorem p56568 : (c6223 a b) = (c7885 a b) := tc_sym (p56561 a b)
theorem p56569 : (c6224 a b) = (c7886 a b) := tc_col a b (p56568 a b) (p24696 a b) (p37734 a b)
theorem p56570 : (c7886 a b) = (c6224 a b) := tc_sym (p56569 a b)
theorem p56571 : (c6223 a b) = (c7885 a b) := tc_sym (p56561 a b)
theorem p56572 : (c6223 a b) * TCGen.eval a b TCGen.b = (c6384 a b) := tc_cong a b (p56571 a b) (p56400 a b) rfl
theorem p56573 : (c6384 a b) * TCGen.eval a b TCGen.B = (c6223 a b) := tc_inv a b (p56572 a b)
theorem p56574 : (c6372 a b) = (c9287 a b) := tc_sym (p56564 a b)
theorem p56575 : (c6372 a b) * TCGen.eval a b TCGen.b = (c8052 a b) := tc_cong a b (p56574 a b) (p50660 a b) rfl
theorem p56576 : (c8052 a b) * TCGen.eval a b TCGen.B = (c6372 a b) := tc_inv a b (p56575 a b)
theorem p56577 : (c6224 a b) = (c7886 a b) := tc_sym (p56570 a b)
theorem p56578 : (c7883 a b) = (c7887 a b) := tc_col a b (p56577 a b) (p56408 a b) (p37736 a b)
theorem p56579 : (c7887 a b) = (c7883 a b) := tc_sym (p56578 a b)
theorem p56580 : (c7883 a b) = (c7887 a b) := tc_sym (p56579 a b)
theorem p56581 : (c9180 a b) = (c7888 a b) := tc_col a b (p56580 a b) (p49650 a b) (p37738 a b)
theorem p56582 : (c7888 a b) = (c9180 a b) := tc_sym (p56581 a b)
theorem p56583 : (c9180 a b) = (c7888 a b) := tc_sym (p56582 a b)
theorem p56584 : (c7888 a b) = (c9180 a b) := tc_sym (p56583 a b)
theorem p56585 : (c9178 a b) = (c9181 a b) := tc_col a b (p56584 a b) (p49644 a b) (p49652 a b)
theorem p56586 : (c9181 a b) = (c9178 a b) := tc_sym (p56585 a b)
theorem p56587 : (c7888 a b) = (c9180 a b) := tc_sym (p56583 a b)
theorem p56588 : (c9418 a b) = (c9417 a b) := tc_col a b (p56587 a b) (p51864 a b) (p51860 a b)
theorem p56589 : (c9417 a b) = (c9418 a b) := tc_sym (p56588 a b)
theorem p56590 : (c9418 a b) = (c9417 a b) := tc_sym (p56589 a b)
theorem p56591 : (c7888 a b) = (c9180 a b) := tc_sym (p56583 a b)
theorem p56592 : (c7888 a b) * TCGen.eval a b TCGen.b = (c7883 a b) := tc_cong a b (p56591 a b) (p49651 a b) rfl
theorem p56593 : (c7883 a b) * TCGen.eval a b TCGen.B = (c7888 a b) := tc_inv a b (p56592 a b)
theorem p56594 : (c9178 a b) = (c9181 a b) := tc_sym (p56586 a b)
theorem p56595 : (c9179 a b) = (c9182 a b) := tc_col a b (p56594 a b) (p49646 a b) (p49654 a b)
theorem p56596 : (c9182 a b) = (c9179 a b) := tc_sym (p56595 a b)
theorem p56597 : (c9417 a b) = (c9418 a b) := tc_sym (p56590 a b)
theorem p56598 : (c9417 a b) * TCGen.eval a b TCGen.a = (c7888 a b) := tc_cong a b (p56597 a b) (p51863 a b) rfl
theorem p56599 : (c7888 a b) * TCGen.eval a b TCGen.A = (c9417 a b) := tc_inv a b (p56598 a b)
theorem p56600 : (c9417 a b) * TCGen.eval a b TCGen.A = (c9179 a b) := tc_cong a b rfl (p51858 a b) (p56596 a b)
theorem p56601 : (c9179 a b) * TCGen.eval a b TCGen.a = (c9417 a b) := tc_inv a b (p56600 a b)
theorem p56602 : (c9417 a b) * TCGen.eval a b TCGen.A = (c9179 a b) := tc_inv a b (p56601 a b)
theorem p56603 : (c9179 a b) = (c9182 a b) := tc_sym (p56596 a b)
theorem p56604 : (c9179 a b) * TCGen.eval a b TCGen.B = (c3497 a b) := tc_cong a b (p56603 a b) (p49656 a b) rfl
theorem p56605 : (c3497 a b) * TCGen.eval a b TCGen.b = (c9179 a b) := tc_inv a b (p56604 a b)
theorem p56606 : (c3772 a b) * TCGen.eval a b TCGen.b = (c9845 a b) := rfl
theorem p56607 : (c9845 a b) * TCGen.eval a b TCGen.B = (c3772 a b) := tc_inv a b (p56606 a b)
theorem p56608 : (c9845 a b) * TCGen.eval a b TCGen.A = (c9846 a b) := rfl
theorem p56610 : (c9846 a b) * TCGen.eval a b TCGen.b = (c9847 a b) := rfl
theorem p56612 : (c9847 a b) * TCGen.eval a b TCGen.a = (c9848 a b) := rfl
theorem p56614 : (c9848 a b) * TCGen.eval a b TCGen.b = (c936 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c642 a b)) (p1927 a b)) (p55035 a b)) (p10820 a b)) (p50717 a b)) (p39683 a b)) (p51815 a b)) (p40048 a b)) (p12451 a b)) (p12453 a b)) (p56606 a b)) (p56608 a b)) (p56610 a b)) (p56612 a b)) (path_step a b (path_step a b (path_nil a b (c642 a b)) (p55077 a b)) (p2797 a b)) rfl
theorem p56616 : (c7199 a b) * TCGen.eval a b TCGen.B = (c3499 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c642 a b)) (p1927 a b)) (p1925 a b)) (p23329 a b)) (p10822 a b)) (p55058 a b)) (p3918 a b)) (p54020 a b)) (p30546 a b)) (p30544 a b)) (p30542 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c642 a b)) (p1928 a b)) (p55086 a b)) (p2795 a b)) (p56500 a b)) (p11266 a b)) rfl
theorem p56617 : (c3499 a b) * TCGen.eval a b TCGen.b = (c7199 a b) := tc_inv a b (p56616 a b)
theorem p56618 : (c6751 a b) * TCGen.eval a b TCGen.B = (c9849 a b) := rfl
theorem p56619 : (c9849 a b) * TCGen.eval a b TCGen.b = (c6751 a b) := tc_inv a b (p56618 a b)
theorem p56620 : (c9849 a b) * TCGen.eval a b TCGen.a = (c9850 a b) := rfl
theorem p56622 : (c9850 a b) * TCGen.eval a b TCGen.a = (c9851 a b) := rfl
theorem p56623 : (c9851 a b) * TCGen.eval a b TCGen.A = (c9850 a b) := tc_inv a b (p56622 a b)
theorem p56624 : (c9851 a b) * TCGen.eval a b TCGen.a = (c9852 a b) := rfl
theorem p56625 : (c9852 a b) * TCGen.eval a b TCGen.A = (c9851 a b) := tc_inv a b (p56624 a b)
theorem p56626 : (c9852 a b) * TCGen.eval a b TCGen.B = (c933 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c643 a b)) (p1930 a b)) (p5162 a b)) (p5214 a b)) (p23338 a b)) (p32801 a b)) (p32797 a b)) (p39708 a b)) (p56618 a b)) (p56620 a b)) (p56622 a b)) (p56624 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c643 a b)) (p55086 a b)) (p56545 a b)) (p25388 a b)) (p56556 a b)) rfl
theorem p56627 : (c933 a b) * TCGen.eval a b TCGen.b = (c9852 a b) := tc_inv a b (p56626 a b)
theorem p56628 : (c5786 a b) * TCGen.eval a b TCGen.a = (c9853 a b) := rfl
theorem p56629 : (c9853 a b) * TCGen.eval a b TCGen.A = (c5786 a b) := tc_inv a b (p56628 a b)
theorem p56631 : (c9853 a b) * TCGen.eval a b TCGen.a = (c5542 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c644 a b)) (p5162 a b)) (p5214 a b)) (p13557 a b)) (p55086 a b)) (p2794 a b)) (p56557 a b)) (p25389 a b)) (p56550 a b)) (p56628 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c644 a b)) (p23546 a b)) (p39088 a b)) (p12650 a b)) (p19726 a b)) (p23664 a b)) (p30601 a b)) rfl
theorem p56632 : (c9853 a b) = (c5781 a b) := tc_col_i a b (p56631 a b) (p30603 a b) rfl
theorem p56633 : (c5781 a b) = (c9853 a b) := tc_sym (p56632 a b)
theorem p56634 : (c9853 a b) = (c5781 a b) := tc_sym (p56633 a b)
theorem p56635 : (c5781 a b) = (c9853 a b) := tc_sym (p56634 a b)
theorem p56636 : (c5781 a b) * TCGen.eval a b TCGen.A = (c5786 a b) := tc_cong a b (p56635 a b) (p56629 a b) rfl
theorem p56637 : (c5786 a b) * TCGen.eval a b TCGen.a = (c5781 a b) := tc_inv a b (p56636 a b)
theorem p56638 : (c6749 a b) * TCGen.eval a b TCGen.a = (c6738 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c644 a b)) (p5162 a b)) (p5214 a b)) (p5216 a b)) (p56462 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c644 a b)) (p23546 a b)) (p5429 a b)) (p8923 a b)) (p8921 a b)) (p29839 a b)) (p29851 a b)) (p29806 a b)) (p12154 a b)) (p28310 a b)) (p27210 a b)) (p27212 a b)) rfl
theorem p56639 : (c6738 a b) * TCGen.eval a b TCGen.A = (c6749 a b) := tc_inv a b (p56638 a b)
theorem p56640 : (c5148 a b) * TCGen.eval a b TCGen.B = (c7294 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c644 a b)) (p5162 a b)) (p5214 a b)) (p23338 a b)) (p39710 a b)) (p39711 a b)) (p32801 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c644 a b)) (p5162 a b)) (p23563 a b)) (p5502 a b)) (p30315 a b)) (p30316 a b)) (p23568 a b)) (p31768 a b)) (p31766 a b)) (p31765 a b)) rfl
theorem p56641 : (c7294 a b) * TCGen.eval a b TCGen.b = (c5148 a b) := tc_inv a b (p56640 a b)
theorem p56642 : (c8850 a b) * TCGen.eval a b TCGen.a = (c4594 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c644 a b)) (p5162 a b)) (p23563 a b)) (p5502 a b)) (p23568 a b)) (p32489 a b)) (p52034 a b)) (p46553 a b)) (p52822 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c644 a b)) (p23546 a b)) (p23364 a b)) (p23664 a b)) (p30601 a b)) (p44300 a b)) (p44293 a b)) (p15715 a b)) rfl
theorem p56643 : (c8850 a b) = (c4593 a b) := tc_col_i a b (p56642 a b) (p15713 a b) rfl
theorem p56644 : (c4593 a b) = (c8850 a b) := tc_sym (p56643 a b)
theorem p56645 : (c8850 a b) = (c4593 a b) := tc_sym (p56644 a b)
theorem p56646 : (c4593 a b) = (c8850 a b) := tc_sym (p56645 a b)
theorem p56647 : (c4593 a b) * TCGen.eval a b TCGen.A = (c9505 a b) := tc_cong a b (p56646 a b) (p52818 a b) rfl
theorem p56648 : (c9505 a b) * TCGen.eval a b TCGen.a = (c4593 a b) := tc_inv a b (p56647 a b)
theorem p56649 : (c4593 a b) = (c8850 a b) := tc_sym (p56645 a b)
theorem p56650 : (c4592 a b) = (c8831 a b) := tc_col a b (p56649 a b) (p15711 a b) (p46928 a b)
theorem p56651 : (c8831 a b) = (c4592 a b) := tc_sym (p56650 a b)
theorem p56652 : (c4593 a b) = (c8850 a b) := tc_sym (p56645 a b)
theorem p56653 : (c4593 a b) * TCGen.eval a b TCGen.B = (c8527 a b) := tc_cong a b (p56652 a b) (p52821 a b) rfl
theorem p56654 : (c8527 a b) * TCGen.eval a b TCGen.b = (c4593 a b) := tc_inv a b (p56653 a b)
theorem p56655 : (c4592 a b) = (c8831 a b) := tc_sym (p56651 a b)
theorem p56656 : (c4592 a b) * TCGen.eval a b TCGen.a = (c8832 a b) := tc_cong a b (p56655 a b) (p46883 a b) rfl
theorem p56657 : (c8832 a b) * TCGen.eval a b TCGen.A = (c4592 a b) := tc_inv a b (p56656 a b)
theorem p56658 : (c4592 a b) = (c8831 a b) := tc_sym (p56651 a b)
theorem p56659 : (c4592 a b) * TCGen.eval a b TCGen.b = (c8528 a b) := tc_cong a b (p56658 a b) (p46882 a b) rfl
theorem p56660 : (c8528 a b) * TCGen.eval a b TCGen.B = (c4592 a b) := tc_inv a b (p56659 a b)
theorem p56661 : (c9233 a b) * TCGen.eval a b TCGen.B = (c9854 a b) := rfl
theorem p56662 : (c9854 a b) * TCGen.eval a b TCGen.b = (c9233 a b) := tc_inv a b (p56661 a b)
theorem p56663 : (c9854 a b) * TCGen.eval a b TCGen.a = (c9855 a b) := rfl
theorem p56664 : (c9855 a b) * TCGen.eval a b TCGen.A = (c9854 a b) := tc_inv a b (p56663 a b)
theorem p56665 : (c9855 a b) * TCGen.eval a b TCGen.B = (c8014 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c644 a b)) (p5162 a b)) (p5177 a b)) (p5222 a b)) (p5437 a b)) (p50284 a b)) (p54419 a b)) (p50161 a b)) (p56661 a b)) (p56663 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c644 a b)) (p1932 a b)) (p5426 a b)) (p5428 a b)) (p39088 a b)) (p12651 a b)) (p39860 a b)) rfl
theorem p56666 : (c8014 a b) * TCGen.eval a b TCGen.b = (c9855 a b) := tc_inv a b (p56665 a b)
theorem p56667 : (c707 a b) * TCGen.eval a b TCGen.b = (c7991 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c645 a b)) (p1936 a b)) (p2228 a b)) (p7412 a b)) (p2110 a b)) (p42682 a b)) (p42789 a b)) (p49953 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c645 a b)) (p2158 a b)) (p14185 a b)) (p49877 a b)) (p2417 a b)) (p21290 a b)) (p49930 a b)) (p49932 a b)) (p39770 a b)) rfl
theorem p56668 : (c7991 a b) * TCGen.eval a b TCGen.B = (c707 a b) := tc_inv a b (p56667 a b)
theorem p56669 : (c8693 a b) * TCGen.eval a b TCGen.b = (c9856 a b) := rfl
theorem p56670 : (c9856 a b) * TCGen.eval a b TCGen.B = (c8693 a b) := tc_inv a b (p56669 a b)
theorem p56671 : (c9856 a b) * TCGen.eval a b TCGen.b = (c9453 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c646 a b)) (p2228 a b)) (p7412 a b)) (p2110 a b)) (p21247 a b)) (p20675 a b)) (p53998 a b)) (p56669 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c646 a b)) (p2432 a b)) (p7783 a b)) (p3090 a b)) (p7792 a b)) (p20029 a b)) (p21162 a b)) (p13064 a b)) (p52572 a b)) rfl
theorem p56672 : (c9453 a b) * TCGen.eval a b TCGen.B = (c9856 a b) := tc_inv a b (p56671 a b)
theorem p56673 : (c8693 a b) * TCGen.eval a b TCGen.B = (c9857 a b) := rfl
theorem p56674 : (c9857 a b) * TCGen.eval a b TCGen.b = (c8693 a b) := tc_inv a b (p56673 a b)
theorem p56675 : (c9857 a b) * TCGen.eval a b TCGen.B = (c9453 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c646 a b)) (p2228 a b)) (p7412 a b)) (p7414 a b)) (p20673 a b)) (p20675 a b)) (p53998 a b)) (p56673 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c646 a b)) (p1938 a b)) (p18751 a b)) (p3090 a b)) (p7792 a b)) (p3095 a b)) (p20357 a b)) (p13064 a b)) (p52572 a b)) rfl
theorem p56676 : (c9453 a b) * TCGen.eval a b TCGen.b = (c9857 a b) := tc_inv a b (p56675 a b)
theorem p56677 : (c5811 a b) * TCGen.eval a b TCGen.A = (c8055 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c646 a b)) (p2228 a b)) (p40608 a b)) (p7961 a b)) (p23288 a b)) (p23261 a b)) (p23263 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c646 a b)) (p2432 a b)) (p2436 a b)) (p2438 a b)) (p1981 a b)) (p17633 a b)) (p12331 a b)) (p8364 a b)) (p13936 a b)) (p40195 a b)) rfl
theorem p56678 : (c5811 a b) = (c9237 a b) := tc_col_i a b (p56677 a b) (p50173 a b) rfl
theorem p56679 : (c9237 a b) = (c5811 a b) := tc_sym (p56678 a b)
theorem p56680 : (c5811 a b) = (c9237 a b) := tc_sym (p56679 a b)
theorem p56681 : (c5811 a b) * TCGen.eval a b TCGen.A = (c8055 a b) := tc_cong a b (p56680 a b) (p50174 a b) rfl
theorem p56682 : (c8055 a b) * TCGen.eval a b TCGen.a = (c5811 a b) := tc_inv a b (p56681 a b)
theorem p56683 : (c5811 a b) = (c9237 a b) := tc_sym (p56679 a b)
theorem p56684 : (c5811 a b) * TCGen.eval a b TCGen.b = (c4076 a b) := tc_cong a b (p56683 a b) (p50175 a b) rfl
theorem p56685 : (c4076 a b) * TCGen.eval a b TCGen.B = (c5811 a b) := tc_inv a b (p56684 a b)
theorem p56686 : (c8841 a b) * TCGen.eval a b TCGen.B = (c9069 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c646 a b)) (p2228 a b)) (p2353 a b)) (p9565 a b)) (p40706 a b)) (p40620 a b)) (p19834 a b)) (p51333 a b)) (p44899 a b)) (p44901 a b)) (p51385 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c646 a b)) (p1938 a b)) (p18751 a b)) (p7782 a b)) (p2434 a b)) (p48417 a b)) rfl
theorem p56687 : (c8841 a b) = (c9070 a b) := tc_col_i a b (p56686 a b) (p48419 a b) rfl
theorem p56688 : (c9070 a b) = (c8841 a b) := tc_sym (p56687 a b)
theorem p56689 : (c8841 a b) = (c9070 a b) := tc_sym (p56688 a b)
theorem p56690 : (c9074 a b) = (c9071 a b) := tc_col a b (p56689 a b) (p51381 a b) (p48421 a b)
theorem p56691 : (c9071 a b) = (c9074 a b) := tc_sym (p56690 a b)
theorem p56692 : (c9074 a b) = (c9071 a b) := tc_sym (p56691 a b)
theorem p56693 : (c8841 a b) = (c9070 a b) := tc_sym (p56688 a b)
theorem p56694 : (c8841 a b) * TCGen.eval a b TCGen.B = (c9069 a b) := tc_cong a b (p56693 a b) (p48420 a b) rfl
theorem p56695 : (c9069 a b) * TCGen.eval a b TCGen.b = (c8841 a b) := tc_inv a b (p56694 a b)
theorem p56696 : (c9071 a b) = (c9074 a b) := tc_sym (p56692 a b)
theorem p56697 : (c9072 a b) = (c9075 a b) := tc_col a b (p56696 a b) (p48423 a b) (p48431 a b)
theorem p56698 : (c9075 a b) = (c9072 a b) := tc_sym (p56697 a b)
theorem p56699 : (c9071 a b) = (c9074 a b) := tc_sym (p56692 a b)
theorem p56700 : (c9071 a b) * TCGen.eval a b TCGen.A = (c8841 a b) := tc_cong a b (p56699 a b) (p51382 a b) rfl
theorem p56701 : (c8841 a b) * TCGen.eval a b TCGen.a = (c9071 a b) := tc_inv a b (p56700 a b)
theorem p56702 : (c9071 a b) = (c9074 a b) := tc_sym (p56692 a b)
theorem p56703 : (c9071 a b) * TCGen.eval a b TCGen.b = (c9540 a b) := tc_cong a b (p56702 a b) (p53026 a b) rfl
theorem p56704 : (c9540 a b) * TCGen.eval a b TCGen.B = (c9071 a b) := tc_inv a b (p56703 a b)
theorem p56705 : (c9072 a b) = (c9075 a b) := tc_sym (p56698 a b)
theorem p56706 : (c9072 a b) * TCGen.eval a b TCGen.a = (c8840 a b) := tc_cong a b (p56705 a b) (p51407 a b) rfl
theorem p56707 : (c8840 a b) * TCGen.eval a b TCGen.A = (c9072 a b) := tc_inv a b (p56706 a b)
theorem p56708 : (c9072 a b) = (c9075 a b) := tc_sym (p56698 a b)
theorem p56709 : (c9072 a b) * TCGen.eval a b TCGen.B = (c3169 a b) := tc_cong a b (p56708 a b) (p48433 a b) rfl
theorem p56710 : (c3169 a b) * TCGen.eval a b TCGen.b = (c9072 a b) := tc_inv a b (p56709 a b)
theorem p56711 : (c4804 a b) * TCGen.eval a b TCGen.B = (c8840 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c647 a b)) (p26918 a b)) (p40556 a b)) (p40530 a b)) (p16482 a b)) (p16484 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c647 a b)) (p18751 a b)) (p7782 a b)) (p2434 a b)) (p48417 a b)) (p56695 a b)) (p46904 a b)) rfl
theorem p56712 : (c8840 a b) * TCGen.eval a b TCGen.b = (c4804 a b) := tc_inv a b (p56711 a b)
theorem p56713 : (c3405 a b) * TCGen.eval a b TCGen.b = (c9858 a b) := rfl
theorem p56714 : (c9858 a b) * TCGen.eval a b TCGen.B = (c3405 a b) := tc_inv a b (p56713 a b)
theorem p56715 : (c9858 a b) * TCGen.eval a b TCGen.b = (c9859 a b) := rfl
theorem p56716 : (c9859 a b) * TCGen.eval a b TCGen.B = (c9858 a b) := tc_inv a b (p56715 a b)
theorem p56717 : (c9859 a b) * TCGen.eval a b TCGen.a = (c9860 a b) := rfl
theorem p56719 : (c9860 a b) * TCGen.eval a b TCGen.a = (c9861 a b) := rfl
theorem p56720 : (c9861 a b) * TCGen.eval a b TCGen.A = (c9860 a b) := tc_inv a b (p56719 a b)
theorem p56721 : (c9861 a b) * TCGen.eval a b TCGen.b = (c2472 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c647 a b)) (p26918 a b)) (p26905 a b)) (p19129 a b)) (p22185 a b)) (p11010 a b)) (p11012 a b)) (p56713 a b)) (p56715 a b)) (p56717 a b)) (p56719 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c647 a b)) (p1939 a b)) (p2432 a b)) (p2434 a b)) (p23292 a b)) (p49620 a b)) rfl
theorem p56722 : (c2472 a b) * TCGen.eval a b TCGen.B = (c9861 a b) := tc_inv a b (p56721 a b)
theorem p56723 : (c9774 a b) * TCGen.eval a b TCGen.a = (c9862 a b) := rfl
theorem p56724 : (c9862 a b) * TCGen.eval a b TCGen.A = (c9774 a b) := tc_inv a b (p56723 a b)
theorem p56725 : (c9862 a b) * TCGen.eval a b TCGen.a = (c9863 a b) := rfl
theorem p56727 : (c9863 a b) * TCGen.eval a b TCGen.B = (c843 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c647 a b)) (p26918 a b)) (p26905 a b)) (p6186 a b)) (p22800 a b)) (p11010 a b)) (p11012 a b)) (p20165 a b)) (p55920 a b)) (p56723 a b)) (p56725 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c647 a b)) (p18751 a b)) (p7782 a b)) (p2434 a b)) (p23292 a b)) (p2476 a b)) rfl
theorem p56729 : (c8119 a b) * TCGen.eval a b TCGen.a = (c6878 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c648 a b)) (p1941 a b)) (p18751 a b)) (p3091 a b)) (p26970 a b)) (p26991 a b)) (p41232 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c648 a b)) (p19447 a b)) (p1684 a b)) (p4725 a b)) (p19515 a b)) (p19536 a b)) (p9021 a b)) (p9299 a b)) (p46697 a b)) (p46702 a b)) rfl
theorem p56730 : (c6878 a b) * TCGen.eval a b TCGen.A = (c8119 a b) := tc_inv a b (p56729 a b)
theorem p56731 : (c8052 a b) * TCGen.eval a b TCGen.b = (c6385 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c652 a b)) (p1949 a b)) (p18251 a b)) (p19111 a b)) (p19107 a b)) (p2606 a b)) (p8569 a b)) (p8571 a b)) (p8704 a b)) (p24867 a b)) (p49139 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c652 a b)) (p1950 a b)) (p2804 a b)) (p6339 a b)) (p6336 a b)) (p25392 a b)) rfl
theorem p56732 : (c6385 a b) * TCGen.eval a b TCGen.B = (c8052 a b) := tc_inv a b (p56731 a b)
theorem p56733 : (c9280 a b) * TCGen.eval a b TCGen.a = (c2292 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c652 a b)) (p1949 a b)) (p19085 a b)) (p3874 a b)) (p22175 a b)) (p4370 a b)) (p51754 a b)) (p27607 a b)) (p51769 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c652 a b)) (p1950 a b)) (p1952 a b)) (p6291 a b)) (p6281 a b)) (p6642 a b)) (p7081 a b)) (p7272 a b)) rfl
theorem p56734 : (c9280 a b) = (c2293 a b) := tc_col_i a b (p56733 a b) (p7274 a b) rfl
theorem p56735 : (c2293 a b) = (c9280 a b) := tc_sym (p56734 a b)
theorem p56736 : (c9280 a b) = (c2293 a b) := tc_sym (p56735 a b)
theorem p56737 : (c2293 a b) = (c9280 a b) := tc_sym (p56736 a b)
theorem p56738 : (c2293 a b) * TCGen.eval a b TCGen.A = (c2304 a b) := tc_cong a b (p56737 a b) (p50639 a b) rfl
theorem p56739 : (c2304 a b) * TCGen.eval a b TCGen.a = (c2293 a b) := tc_inv a b (p56738 a b)
theorem p56740 : (c2293 a b) = (c9280 a b) := tc_sym (p56736 a b)
theorem p56741 : (c2293 a b) * TCGen.eval a b TCGen.b = (c9281 a b) := tc_cong a b (p56740 a b) (p50640 a b) rfl
theorem p56742 : (c9281 a b) * TCGen.eval a b TCGen.B = (c2293 a b) := tc_inv a b (p56741 a b)
theorem p56743 : (c2293 a b) = (c9280 a b) := tc_sym (p56736 a b)
theorem p56744 : (c2293 a b) * TCGen.eval a b TCGen.B = (c6874 a b) := tc_cong a b (p56743 a b) (p51770 a b) rfl
theorem p56745 : (c6874 a b) * TCGen.eval a b TCGen.b = (c2293 a b) := tc_inv a b (p56744 a b)
theorem p56746 : (c4805 a b) * TCGen.eval a b TCGen.a = (c9864 a b) := rfl
theorem p56747 : (c9864 a b) * TCGen.eval a b TCGen.A = (c4805 a b) := tc_inv a b (p56746 a b)
theorem p56748 : (c9864 a b) * TCGen.eval a b TCGen.a = (c6385 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c653 a b)) (p1952 a b)) (p7702 a b)) (p7727 a b)) (p6150 a b)) (p48760 a b)) (p51554 a b)) (p56746 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c653 a b)) (p2804 a b)) (p6339 a b)) (p6336 a b)) (p25392 a b)) rfl
theorem p56749 : (c6385 a b) * TCGen.eval a b TCGen.A = (c9864 a b) := tc_inv a b (p56748 a b)
theorem p56750 : (c5460 a b) * TCGen.eval a b TCGen.a = (c4243 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c654 a b)) (p14178 a b)) (p25290 a b)) (p14421 a b)) (p21184 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c654 a b)) (p1955 a b)) (p14175 a b)) (p14235 a b)) (p14511 a b)) (p14649 a b)) (p53801 a b)) (p14517 a b)) rfl
theorem p56751 : (c4243 a b) * TCGen.eval a b TCGen.A = (c5460 a b) := tc_inv a b (p56750 a b)
theorem p56752 : (c6760 a b) * TCGen.eval a b TCGen.a = (c9865 a b) := rfl
theorem p56753 : (c9865 a b) * TCGen.eval a b TCGen.A = (c6760 a b) := tc_inv a b (p56752 a b)
theorem p56754 : (c9865 a b) * TCGen.eval a b TCGen.b = (c9866 a b) := rfl
theorem p56755 : (c9866 a b) * TCGen.eval a b TCGen.B = (c9865 a b) := tc_inv a b (p56754 a b)
theorem p56756 : (c9866 a b) * TCGen.eval a b TCGen.a = (c9867 a b) := rfl
theorem p56757 : (c9867 a b) * TCGen.eval a b TCGen.A = (c9866 a b) := tc_inv a b (p56756 a b)
theorem p56758 : (c9867 a b) * TCGen.eval a b TCGen.B = (c9001 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c654 a b)) (p14178 a b)) (p14180 a b)) (p54943 a b)) (p27269 a b)) (p56752 a b)) (p56754 a b)) (p56756 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c654 a b)) (p6429 a b)) (p14116 a b)) (p14125 a b)) (p31276 a b)) (p10977 a b)) (p3680 a b)) (p4132 a b)) (p47919 a b)) rfl
theorem p56759 : (c9001 a b) * TCGen.eval a b TCGen.b = (c9867 a b) := tc_inv a b (p56758 a b)
theorem p56760 : (c1483 a b) * TCGen.eval a b TCGen.b = (c1490 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c654 a b)) (p14178 a b)) (p14180 a b)) (p14182 a b)) (p21259 a b)) (p56428 a b)) (p4481 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c654 a b)) (p1955 a b)) (p252 a b)) (p1747 a b)) (p14116 a b)) (p14125 a b)) (p31365 a b)) (p22210 a b)) (p22206 a b)) (p4624 a b)) rfl
theorem p56761 : (c1483 a b) = (c1491 a b) := tc_col_i a b (p56760 a b) (p4499 a b) rfl
theorem p56762 : (c1491 a b) = (c1483 a b) := tc_sym (p56761 a b)
theorem p56763 : (c1483 a b) = (c1491 a b) := tc_sym (p56762 a b)
theorem p56764 : (c1484 a b) = (c1492 a b) := tc_col a b (p56763 a b) (p4483 a b) (p4501 a b)
theorem p56765 : (c1492 a b) = (c1484 a b) := tc_sym (p56764 a b)
theorem p56766 : (c1483 a b) = (c1491 a b) := tc_sym (p56762 a b)
theorem p56767 : (c7268 a b) = (c7265 a b) := tc_col a b (p56766 a b) (p31561 a b) (p31553 a b)
theorem p56768 : (c7265 a b) = (c7268 a b) := tc_sym (p56767 a b)
theorem p56769 : (c7268 a b) = (c7265 a b) := tc_sym (p56768 a b)
theorem p56770 : (c1483 a b) = (c1491 a b) := tc_sym (p56762 a b)
theorem p56771 : (c1483 a b) * TCGen.eval a b TCGen.b = (c1490 a b) := tc_cong a b (p56770 a b) (p4500 a b) rfl
theorem p56772 : (c1490 a b) * TCGen.eval a b TCGen.B = (c1483 a b) := tc_inv a b (p56771 a b)
theorem p56773 : (c1484 a b) = (c1492 a b) := tc_sym (p56765 a b)
theorem p56774 : (c1485 a b) = (c1493 a b) := tc_col a b (p56773 a b) (p4485 a b) (p4503 a b)
theorem p56775 : (c1493 a b) = (c1485 a b) := tc_sym (p56774 a b)
theorem p56776 : (c1484 a b) = (c1492 a b) := tc_sym (p56765 a b)
theorem p56777 : (c1484 a b) * TCGen.eval a b TCGen.B = (c8206 a b) := tc_cong a b (p56776 a b) (p41969 a b) rfl
theorem p56778 : (c8206 a b) * TCGen.eval a b TCGen.b = (c1484 a b) := tc_inv a b (p56777 a b)
theorem p56779 : (c7265 a b) = (c7268 a b) := tc_sym (p56769 a b)
theorem p56780 : (c7265 a b) * TCGen.eval a b TCGen.a = (c1483 a b) := tc_cong a b (p56779 a b) (p31560 a b) rfl
theorem p56782 : (c7265 a b) * TCGen.eval a b TCGen.A = (c1485 a b) := tc_cong a b rfl (p31615 a b) (p56775 a b)
theorem p56783 : (c1485 a b) * TCGen.eval a b TCGen.a = (c7265 a b) := tc_inv a b (p56782 a b)
theorem p56784 : (c7265 a b) = (c7268 a b) := tc_sym (p56769 a b)
theorem p56785 : (c7265 a b) * TCGen.eval a b TCGen.b = (c9721 a b) := tc_cong a b (p56784 a b) (p56436 a b) rfl
theorem p56786 : (c9721 a b) * TCGen.eval a b TCGen.B = (c7265 a b) := tc_inv a b (p56785 a b)
theorem p56787 : (c7265 a b) * TCGen.eval a b TCGen.A = (c1485 a b) := tc_inv a b (p56783 a b)
theorem p56788 : (c1485 a b) = (c1493 a b) := tc_sym (p56775 a b)
theorem p56789 : (c1485 a b) * TCGen.eval a b TCGen.B = (c1494 a b) := tc_cong a b (p56788 a b) (p4505 a b) rfl
theorem p56790 : (c1494 a b) * TCGen.eval a b TCGen.b = (c1485 a b) := tc_inv a b (p56789 a b)
theorem p56791 : (c8461 a b) * TCGen.eval a b TCGen.a = (c9868 a b) := rfl
theorem p56792 : (c9868 a b) * TCGen.eval a b TCGen.A = (c8461 a b) := tc_inv a b (p56791 a b)
theorem p56793 : (c9868 a b) * TCGen.eval a b TCGen.B = (c8973 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c658 a b)) (p6247 a b)) (p22213 a b)) (p4606 a b)) (p4622 a b)) (p3911 a b)) (p3913 a b)) (p4471 a b)) (p14576 a b)) (p43746 a b)) (p43748 a b)) (p56791 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c658 a b)) (p6160 a b)) (p6162 a b)) (p23269 a b)) (p47825 a b)) rfl
theorem p56794 : (c8973 a b) * TCGen.eval a b TCGen.b = (c9868 a b) := tc_inv a b (p56793 a b)
theorem p56795 : (c9576 a b) * TCGen.eval a b TCGen.b = (c9869 a b) := rfl
theorem p56796 : (c9869 a b) * TCGen.eval a b TCGen.B = (c9576 a b) := tc_inv a b (p56795 a b)
theorem p56797 : (c9869 a b) * TCGen.eval a b TCGen.A = (c9870 a b) := rfl
theorem p56798 : (c9870 a b) * TCGen.eval a b TCGen.a = (c9869 a b) := tc_inv a b (p56797 a b)
theorem p56799 : (c9870 a b) * TCGen.eval a b TCGen.b = (c5781 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c658 a b)) (p6247 a b)) (p22213 a b)) (p22206 a b)) (p4479 a b)) (p53341 a b)) (p56795 a b)) (p56797 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c658 a b)) (p6535 a b)) (p22827 a b)) (p3744 a b)) (p11373 a b)) (p11434 a b)) (p30583 a b)) (p21692 a b)) (p30603 a b)) rfl
theorem p56800 : (c5781 a b) * TCGen.eval a b TCGen.B = (c9870 a b) := tc_inv a b (p56799 a b)
theorem p56801 : (c8976 a b) * TCGen.eval a b TCGen.b = (c1986 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c658 a b)) (p6247 a b)) (p22213 a b)) (p22209 a b)) (p31364 a b)) (p2126 a b)) (p48075 a b)) (p45891 a b)) (p48062 a b)) (p23245 a b)) (p47835 a b)) (p47833 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c658 a b)) (p6535 a b)) (p22838 a b)) (p22954 a b)) (p6162 a b)) rfl
theorem p56802 : (c8976 a b) = (c5813 a b) := tc_col_i a b (p56801 a b) (p23269 a b) rfl
theorem p56803 : (c5813 a b) = (c8976 a b) := tc_sym (p56802 a b)
theorem p56804 : (c8976 a b) = (c5813 a b) := tc_sym (p56803 a b)
theorem p56805 : (c5813 a b) = (c8976 a b) := tc_sym (p56804 a b)
theorem p56806 : (c8973 a b) = (c8975 a b) := tc_col a b (p56805 a b) (p47825 a b) (p47831 a b)
theorem p56807 : (c8975 a b) = (c8973 a b) := tc_sym (p56806 a b)
theorem p56808 : (c5813 a b) = (c8976 a b) := tc_sym (p56804 a b)
theorem p56809 : (c7182 a b) = (c8977 a b) := tc_col a b (p56808 a b) (p48223 a b) (p47832 a b)
theorem p56810 : (c8977 a b) = (c7182 a b) := tc_sym (p56809 a b)
theorem p56811 : (c8973 a b) = (c8975 a b) := tc_sym (p56807 a b)
theorem p56812 : (c9868 a b) = (c8974 a b) := tc_col a b (p56811 a b) (p56794 a b) (p47829 a b)
theorem p56813 : (c8974 a b) = (c9868 a b) := tc_sym (p56812 a b)
theorem p56814 : (c9868 a b) = (c8974 a b) := tc_sym (p56813 a b)
theorem p56815 : (c7182 a b) = (c8977 a b) := tc_sym (p56810 a b)
theorem p56816 : (c7181 a b) = (c9009 a b) := tc_col a b (p56815 a b) (p30477 a b) (p47942 a b)
theorem p56817 : (c9009 a b) = (c7181 a b) := tc_sym (p56816 a b)
theorem p56818 : (c7182 a b) = (c8977 a b) := tc_sym (p56810 a b)
theorem p56819 : (c9006 a b) = (c8989 a b) := tc_col a b (p56818 a b) (p48219 a b) (p47889 a b)
theorem p56820 : (c8989 a b) = (c9006 a b) := tc_sym (p56819 a b)
theorem p56821 : (c9006 a b) = (c8989 a b) := tc_sym (p56820 a b)
theorem p56822 : (c7182 a b) = (c8977 a b) := tc_sym (p56810 a b)
theorem p56823 : (c7182 a b) * TCGen.eval a b TCGen.B = (c1987 a b) := tc_cong a b (p56822 a b) (p47834 a b) rfl
theorem p56824 : (c1987 a b) * TCGen.eval a b TCGen.b = (c7182 a b) := tc_inv a b (p56823 a b)
theorem p56825 : (c8974 a b) = (c9868 a b) := tc_sym (p56814 a b)
theorem p56826 : (c8974 a b) * TCGen.eval a b TCGen.A = (c8461 a b) := tc_cong a b (p56825 a b) (p56792 a b) rfl
theorem p56827 : (c8461 a b) * TCGen.eval a b TCGen.a = (c8974 a b) := tc_inv a b (p56826 a b)
theorem p56828 : (c8974 a b) = (c9868 a b) := tc_sym (p56814 a b)
theorem p56829 : (c8974 a b) * TCGen.eval a b TCGen.B = (c8973 a b) := tc_cong a b (p56828 a b) (p56793 a b) rfl
theorem p56830 : (c8973 a b) * TCGen.eval a b TCGen.b = (c8974 a b) := tc_inv a b (p56829 a b)
theorem p56831 : (c7181 a b) = (c9009 a b) := tc_sym (p56817 a b)
theorem p56832 : (c4812 a b) = (c9026 a b) := tc_col a b (p56831 a b) (p51387 a b) (p48085 a b)
theorem p56833 : (c9026 a b) = (c4812 a b) := tc_sym (p56832 a b)
theorem p56834 : (c8989 a b) = (c9006 a b) := tc_sym (p56821 a b)
theorem p56835 : (c8989 a b) * TCGen.eval a b TCGen.a = (c7182 a b) := tc_cong a b (p56834 a b) (p48220 a b) rfl
theorem p56836 : (c7182 a b) * TCGen.eval a b TCGen.A = (c8989 a b) := tc_inv a b (p56835 a b)
theorem p56837 : (c8989 a b) = (c9006 a b) := tc_sym (p56821 a b)
theorem p56838 : (c9010 a b) = (c9005 a b) := tc_col a b (p56837 a b) (p47945 a b) (p47935 a b)
theorem p56839 : (c9005 a b) = (c9010 a b) := tc_sym (p56838 a b)
theorem p56840 : (c9010 a b) = (c9005 a b) := tc_sym (p56839 a b)
theorem p56841 : (c4812 a b) = (c9026 a b) := tc_sym (p56833 a b)
theorem p56842 : (c4811 a b) = (c9027 a b) := tc_col a b (p56841 a b) (p16503 a b) (p48087 a b)
theorem p56843 : (c9027 a b) = (c4811 a b) := tc_sym (p56842 a b)
theorem p56844 : (c9005 a b) = (c9010 a b) := tc_sym (p56840 a b)
theorem p56845 : (c9005 a b) * TCGen.eval a b TCGen.b = (c8989 a b) := tc_cong a b (p56844 a b) (p47946 a b) rfl
theorem p56846 : (c8989 a b) * TCGen.eval a b TCGen.B = (c9005 a b) := tc_inv a b (p56845 a b)
theorem p56847 : (c4811 a b) = (c9027 a b) := tc_sym (p56843 a b)
theorem p56848 : (c6147 a b) = (c7405 a b) := tc_col a b (p56847 a b) (p24491 a b) (p50253 a b)
theorem p56849 : (c7405 a b) = (c6147 a b) := tc_sym (p56848 a b)
theorem p56850 : (c6147 a b) = (c7405 a b) := tc_sym (p56849 a b)
theorem p56851 : (c8113 a b) = (c3779 a b) := tc_col a b (p56850 a b) (p41026 a b) (p40063 a b)
theorem p56852 : (c3779 a b) = (c8113 a b) := tc_sym (p56851 a b)
theorem p56853 : (c8113 a b) = (c3779 a b) := tc_sym (p56852 a b)
theorem p56854 : (c6147 a b) = (c7405 a b) := tc_sym (p56849 a b)
theorem p56855 : (c6146 a b) = (c3781 a b) := tc_col a b (p56854 a b) (p24489 a b) (p32699 a b)
theorem p56856 : (c3781 a b) = (c6146 a b) := tc_sym (p56855 a b)
theorem p56857 : (c6146 a b) = (c3781 a b) := tc_sym (p56856 a b)
theorem p56858 : (c3779 a b) = (c8113 a b) := tc_sym (p56853 a b)
theorem p56859 : (c3780 a b) = (c6145 a b) := tc_col a b (p56858 a b) (p12481 a b) (p41028 a b)
theorem p56860 : (c6145 a b) = (c3780 a b) := tc_sym (p56859 a b)
theorem p56861 : (c3779 a b) = (c8113 a b) := tc_sym (p56853 a b)
theorem p56862 : (c3779 a b) * TCGen.eval a b TCGen.A = (c6147 a b) := tc_cong a b (p56861 a b) (p41027 a b) rfl
theorem p56863 : (c6147 a b) * TCGen.eval a b TCGen.a = (c3779 a b) := tc_inv a b (p56862 a b)
theorem p56864 : (c3781 a b) = (c6146 a b) := tc_sym (p56857 a b)
theorem p56865 : (c3781 a b) * TCGen.eval a b TCGen.a = (c6147 a b) := tc_cong a b (p56864 a b) (p24488 a b) rfl
theorem p56866 : (c6147 a b) * TCGen.eval a b TCGen.A = (c3781 a b) := tc_inv a b (p56865 a b)
theorem p56867 : (c3780 a b) = (c6145 a b) := tc_sym (p56860 a b)
theorem p56868 : (c3780 a b) * TCGen.eval a b TCGen.b = (c6144 a b) := tc_cong a b (p56867 a b) (p24485 a b) rfl
theorem p56870 : (c1439 a b) * TCGen.eval a b TCGen.a = (c7868 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c660 a b)) (p1972 a b)) (p1974 a b)) (p1976 a b)) (p2304 a b)) (p31295 a b)) (p31305 a b)) (p34265 a b)) (p4319 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c660 a b)) (p4888 a b)) (p801 a b)) (p4977 a b)) (p4974 a b)) (p13126 a b)) (p38619 a b)) (p38580 a b)) rfl
theorem p56871 : (c7868 a b) * TCGen.eval a b TCGen.A = (c1439 a b) := tc_inv a b (p56870 a b)
theorem p56872 : (c4186 a b) * TCGen.eval a b TCGen.a = (c9858 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c660 a b)) (p1972 a b)) (p1974 a b)) (p2282 a b)) (p2280 a b)) (p2279 a b)) (p34045 a b)) (p34050 a b)) (p34561 a b)) (p34562 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c660 a b)) (p1972 a b)) (p22794 a b)) (p11015 a b)) (p11013 a b)) (p11012 a b)) (p56713 a b)) rfl
theorem p56873 : (c9858 a b) * TCGen.eval a b TCGen.A = (c4186 a b) := tc_inv a b (p56872 a b)
theorem p56874 : (c9858 a b) * TCGen.eval a b TCGen.a = (c9871 a b) := rfl
theorem p56875 : (c9871 a b) * TCGen.eval a b TCGen.A = (c9858 a b) := tc_inv a b (p56874 a b)
theorem p56876 : (c9871 a b) * TCGen.eval a b TCGen.b = (c9872 a b) := rfl
theorem p56877 : (c9872 a b) * TCGen.eval a b TCGen.B = (c9871 a b) := tc_inv a b (p56876 a b)
theorem p56878 : (c9872 a b) * TCGen.eval a b TCGen.A = (c8137 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c660 a b)) (p1972 a b)) (p22794 a b)) (p11015 a b)) (p56713 a b)) (p56874 a b)) (p56876 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c660 a b)) (p4888 a b)) (p212 a b)) (p4918 a b)) (p4905 a b)) (p5111 a b)) (p36807 a b)) (p29212 a b)) (p42940 a b)) (p51379 a b)) rfl
theorem p56879 : (c8137 a b) * TCGen.eval a b TCGen.a = (c9872 a b) := tc_inv a b (p56878 a b)
theorem p56880 : (c3435 a b) * TCGen.eval a b TCGen.b = (c3516 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c660 a b)) (p1972 a b)) (p22794 a b)) (p11015 a b)) (p20165 a b)) (p11086 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c660 a b)) (p5261 a b)) (p37820 a b)) (p37825 a b)) (p23066 a b)) (p6492 a b)) (p6494 a b)) (p393 a b)) (p11371 a b)) (p11388 a b)) (p11399 a b)) rfl
theorem p56881 : (c3435 a b) = (c4935 a b) := tc_col_i a b (p56880 a b) (p36386 a b) rfl
theorem p56882 : (c4935 a b) = (c3435 a b) := tc_sym (p56881 a b)
theorem p56883 : (c3435 a b) = (c4935 a b) := tc_sym (p56882 a b)
theorem p56884 : (c3435 a b) * TCGen.eval a b TCGen.a = (c9661 a b) := tc_cong a b (p56883 a b) (p54328 a b) rfl
theorem p56885 : (c9661 a b) * TCGen.eval a b TCGen.A = (c3435 a b) := tc_inv a b (p56884 a b)
theorem p56886 : (c3435 a b) = (c4935 a b) := tc_sym (p56882 a b)
theorem p56887 : (c3435 a b) * TCGen.eval a b TCGen.b = (c3516 a b) := tc_cong a b (p56886 a b) (p36387 a b) rfl
theorem p56888 : (c3516 a b) * TCGen.eval a b TCGen.B = (c3435 a b) := tc_inv a b (p56887 a b)
theorem p56889 : (c3435 a b) = (c4935 a b) := tc_sym (p56882 a b)
theorem p56890 : (c3434 a b) = (c4840 a b) := tc_col a b (p56889 a b) (p11084 a b) (p55693 a b)
theorem p56891 : (c4840 a b) = (c3434 a b) := tc_sym (p56890 a b)
theorem p56892 : (c3434 a b) = (c4840 a b) := tc_sym (p56891 a b)
theorem p56893 : (c3434 a b) * TCGen.eval a b TCGen.a = (c3476 a b) := tc_cong a b (p56892 a b) (p55682 a b) rfl
theorem p56894 : (c3476 a b) * TCGen.eval a b TCGen.A = (c3434 a b) := tc_inv a b (p56893 a b)
theorem p56895 : (c3434 a b) = (c4840 a b) := tc_sym (p56891 a b)
theorem p56896 : (c3433 a b) = (c4841 a b) := tc_col a b (p56895 a b) (p11082 a b) (p16611 a b)
theorem p56897 : (c4841 a b) = (c3433 a b) := tc_sym (p56896 a b)
theorem p56898 : (c3434 a b) = (c4840 a b) := tc_sym (p56891 a b)
theorem p56899 : (c3434 a b) * TCGen.eval a b TCGen.B = (c3517 a b) := tc_cong a b (p56898 a b) (p36430 a b) rfl
theorem p56900 : (c3517 a b) * TCGen.eval a b TCGen.b = (c3434 a b) := tc_inv a b (p56899 a b)
theorem p56901 : (c3433 a b) = (c4841 a b) := tc_sym (p56897 a b)
theorem p56902 : (c8195 a b) = (c3477 a b) := tc_col a b (p56901 a b) (p41852 a b) (p55666 a b)
theorem p56903 : (c3477 a b) = (c8195 a b) := tc_sym (p56902 a b)
theorem p56904 : (c8195 a b) = (c3477 a b) := tc_sym (p56903 a b)
theorem p56905 : (c3433 a b) = (c4841 a b) := tc_sym (p56897 a b)
theorem p56906 : (c3433 a b) * TCGen.eval a b TCGen.b = (c8951 a b) := tc_cong a b (p56905 a b) (p55669 a b) rfl
theorem p56907 : (c8951 a b) * TCGen.eval a b TCGen.B = (c3433 a b) := tc_inv a b (p56906 a b)
theorem p56908 : (c3477 a b) = (c8195 a b) := tc_sym (p56904 a b)
theorem p56909 : (c3477 a b) * TCGen.eval a b TCGen.a = (c3433 a b) := tc_cong a b (p56908 a b) (p41851 a b) rfl
theorem p56910 : (c3433 a b) * TCGen.eval a b TCGen.A = (c3477 a b) := tc_inv a b (p56909 a b)
theorem p56911 : (c3477 a b) = (c8195 a b) := tc_sym (p56904 a b)
theorem p56912 : (c3478 a b) = (c9447 a b) := tc_col a b (p56911 a b) (p11209 a b) (p55653 a b)
theorem p56913 : (c9447 a b) = (c3478 a b) := tc_sym (p56912 a b)
theorem p56914 : (c3477 a b) = (c8195 a b) := tc_sym (p56904 a b)
theorem p56915 : (c8696 a b) = (c8194 a b) := tc_col a b (p56914 a b) (p55663 a b) (p41850 a b)
theorem p56916 : (c8194 a b) = (c8696 a b) := tc_sym (p56915 a b)
theorem p56917 : (c8696 a b) = (c8194 a b) := tc_sym (p56916 a b)
theorem p56918 : (c3478 a b) = (c9447 a b) := tc_sym (p56913 a b)
theorem p56919 : (c9425 a b) = (c7209 a b) := tc_col a b (p56918 a b) (p51885 a b) (p52184 a b)
theorem p56920 : (c7209 a b) = (c9425 a b) := tc_sym (p56919 a b)
theorem p56921 : (c9425 a b) = (c7209 a b) := tc_sym (p56920 a b)
theorem p56922 : (c3478 a b) = (c9447 a b) := tc_sym (p56913 a b)
theorem p56923 : (c7297 a b) = (c9452 a b) := tc_col a b (p56922 a b) (p37126 a b) (p52197 a b)
theorem p56924 : (c9452 a b) = (c7297 a b) := tc_sym (p56923 a b)
theorem p56925 : (c8194 a b) = (c8696 a b) := tc_sym (p56917 a b)
theorem p56926 : (c8194 a b) * TCGen.eval a b TCGen.a = (c8697 a b) := tc_cong a b (p56925 a b) (p45595 a b) rfl
theorem p56927 : (c8697 a b) * TCGen.eval a b TCGen.A = (c8194 a b) := tc_inv a b (p56926 a b)
theorem p56928 : (c8194 a b) = (c8696 a b) := tc_sym (p56917 a b)
theorem p56929 : (c4282 a b) = (c9367 a b) := tc_col a b (p56928 a b) (p41848 a b) (p54449 a b)
theorem p56930 : (c9367 a b) = (c4282 a b) := tc_sym (p56929 a b)
theorem p56931 : (c8194 a b) = (c8696 a b) := tc_sym (p56917 a b)
theorem p56932 : (c8194 a b) * TCGen.eval a b TCGen.b = (c3477 a b) := tc_cong a b (p56931 a b) (p55664 a b) rfl
theorem p56933 : (c3477 a b) * TCGen.eval a b TCGen.B = (c8194 a b) := tc_inv a b (p56932 a b)
theorem p56934 : (c8194 a b) * TCGen.eval a b TCGen.B = (c7297 a b) := tc_cong a b rfl (p55576 a b) (p56924 a b)
theorem p56935 : (c7297 a b) * TCGen.eval a b TCGen.b = (c8194 a b) := tc_inv a b (p56934 a b)
theorem p56936 : (c7209 a b) = (c9425 a b) := tc_sym (p56921 a b)
theorem p56937 : (c7209 a b) * TCGen.eval a b TCGen.A = (c3478 a b) := tc_cong a b (p56936 a b) (p51886 a b) rfl
theorem p56938 : (c3478 a b) * TCGen.eval a b TCGen.a = (c7209 a b) := tc_inv a b (p56937 a b)
theorem p56939 : (c7209 a b) = (c9425 a b) := tc_sym (p56921 a b)
theorem p56940 : (c8627 a b) = (c9426 a b) := tc_col a b (p56939 a b) (p45067 a b) (p51887 a b)
theorem p56941 : (c9426 a b) = (c8627 a b) := tc_sym (p56940 a b)
theorem p56945 : (c7297 a b) = (c9452 a b) := tc_sym (p56924 a b)
theorem p56946 : (c7297 a b) * TCGen.eval a b TCGen.A = (c9532 a b) := tc_cong a b (p56945 a b) (p55572 a b) rfl
theorem p56947 : (c9532 a b) * TCGen.eval a b TCGen.a = (c7297 a b) := tc_inv a b (p56946 a b)
theorem p56948 : (c8194 a b) * TCGen.eval a b TCGen.B = (c7297 a b) := tc_inv a b (p56935 a b)
theorem p56949 : (c4282 a b) = (c9367 a b) := tc_sym (p56930 a b)
theorem p56950 : (c6141 a b) = (c7407 a b) := tc_col a b (p56949 a b) (p24467 a b) (p54446 a b)
theorem p56951 : (c7407 a b) = (c6141 a b) := tc_sym (p56950 a b)
theorem p56952 : (c8627 a b) = (c9426 a b) := tc_sym (p56941 a b)
theorem p56953 : (c8582 a b) = (c9427 a b) := tc_col a b (p56952 a b) (p45065 a b) (p51889 a b)
theorem p56954 : (c9427 a b) = (c8582 a b) := tc_sym (p56953 a b)
theorem p56955 : (c6141 a b) = (c7407 a b) := tc_sym (p56951 a b)
theorem p56956 : (c8114 a b) = (c3771 a b) := tc_col a b (p56955 a b) (p41030 a b) (p40060 a b)
theorem p56957 : (c3771 a b) = (c8114 a b) := tc_sym (p56956 a b)
theorem p56958 : (c8114 a b) = (c3771 a b) := tc_sym (p56957 a b)
theorem p56959 : (c6141 a b) = (c7407 a b) := tc_sym (p56951 a b)
theorem p56960 : (c6140 a b) = (c3773 a b) := tc_col a b (p56959 a b) (p24465 a b) (p32705 a b)
theorem p56961 : (c3773 a b) = (c6140 a b) := tc_sym (p56960 a b)
theorem p56962 : (c6140 a b) = (c3773 a b) := tc_sym (p56961 a b)
theorem p56963 : (c6141 a b) = (c7407 a b) := tc_sym (p56951 a b)
theorem p56964 : (c6141 a b) * TCGen.eval a b TCGen.B = (c9294 a b) := tc_cong a b (p56963 a b) (p51827 a b) rfl
theorem p56965 : (c9294 a b) * TCGen.eval a b TCGen.b = (c6141 a b) := tc_inv a b (p56964 a b)
theorem p56966 : (c8582 a b) = (c9427 a b) := tc_sym (p56954 a b)
theorem p56967 : (c8583 a b) = (c4552 a b) := tc_col a b (p56966 a b) (p44954 a b) (p51891 a b)
theorem p56968 : (c4552 a b) = (c8583 a b) := tc_sym (p56967 a b)
theorem p56969 : (c8583 a b) = (c4552 a b) := tc_sym (p56968 a b)
theorem p56970 : (c3771 a b) = (c8114 a b) := tc_sym (p56958 a b)
theorem p56971 : (c3772 a b) = (c6139 a b) := tc_col a b (p56970 a b) (p12453 a b) (p41032 a b)
theorem p56972 : (c6139 a b) = (c3772 a b) := tc_sym (p56971 a b)
theorem p56973 : (c3771 a b) = (c8114 a b) := tc_sym (p56958 a b)
theorem p56974 : (c3771 a b) * TCGen.eval a b TCGen.A = (c6141 a b) := tc_cong a b (p56973 a b) (p41031 a b) rfl
theorem p56975 : (c6141 a b) * TCGen.eval a b TCGen.a = (c3771 a b) := tc_inv a b (p56974 a b)
theorem p56976 : (c3773 a b) = (c6140 a b) := tc_sym (p56962 a b)
theorem p56977 : (c3773 a b) * TCGen.eval a b TCGen.a = (c6141 a b) := tc_cong a b (p56976 a b) (p24464 a b) rfl
theorem p56978 : (c6141 a b) * TCGen.eval a b TCGen.A = (c3773 a b) := tc_inv a b (p56977 a b)
theorem p56979 : (c4552 a b) = (c8583 a b) := tc_sym (p56969 a b)
theorem p56980 : (c4552 a b) * TCGen.eval a b TCGen.A = (c8582 a b) := tc_cong a b (p56979 a b) (p44955 a b) rfl
theorem p56981 : (c8582 a b) * TCGen.eval a b TCGen.a = (c4552 a b) := tc_inv a b (p56980 a b)
theorem p56982 : (c4552 a b) = (c8583 a b) := tc_sym (p56969 a b)
theorem p56983 : (c4551 a b) = (c8584 a b) := tc_col a b (p56982 a b) (p15496 a b) (p44956 a b)
theorem p56984 : (c8584 a b) = (c4551 a b) := tc_sym (p56983 a b)
theorem p56985 : (c4552 a b) = (c8583 a b) := tc_sym (p56969 a b)
theorem p56986 : (c5325 a b) = (c8590 a b) := tc_col a b (p56985 a b) (p20323 a b) (p44972 a b)
theorem p56987 : (c8590 a b) = (c5325 a b) := tc_sym (p56986 a b)
theorem p56988 : (c3772 a b) = (c6139 a b) := tc_sym (p56972 a b)
theorem p56989 : (c3772 a b) * TCGen.eval a b TCGen.B = (c6138 a b) := tc_cong a b (p56988 a b) (p24461 a b) rfl
theorem p56990 : (c6138 a b) * TCGen.eval a b TCGen.b = (c3772 a b) := tc_inv a b (p56989 a b)
theorem p56991 : (c4551 a b) = (c8584 a b) := tc_sym (p56984 a b)
theorem p56992 : (c9457 a b) = (c8585 a b) := tc_col a b (p56991 a b) (p52225 a b) (p44958 a b)
theorem p56993 : (c8585 a b) = (c9457 a b) := tc_sym (p56992 a b)
theorem p56994 : (c9457 a b) = (c8585 a b) := tc_sym (p56993 a b)
theorem p56995 : (c5325 a b) = (c8590 a b) := tc_sym (p56987 a b)
theorem p56996 : (c9293 a b) = (c8591 a b) := tc_col a b (p56995 a b) (p50694 a b) (p44974 a b)
theorem p56997 : (c8591 a b) = (c9293 a b) := tc_sym (p56996 a b)
theorem p56998 : (c9293 a b) = (c8591 a b) := tc_sym (p56997 a b)
theorem p56999 : (c8585 a b) = (c9457 a b) := tc_sym (p56994 a b)
theorem p57000 : (c8585 a b) * TCGen.eval a b TCGen.A = (c9456 a b) := tc_cong a b (p56999 a b) (p52223 a b) rfl
theorem p57001 : (c9456 a b) * TCGen.eval a b TCGen.a = (c8585 a b) := tc_inv a b (p57000 a b)
theorem p57002 : (c8585 a b) = (c9457 a b) := tc_sym (p56994 a b)
theorem p57003 : (c8585 a b) * TCGen.eval a b TCGen.B = (c4551 a b) := tc_cong a b (p57002 a b) (p52224 a b) rfl
theorem p57004 : (c4551 a b) * TCGen.eval a b TCGen.b = (c8585 a b) := tc_inv a b (p57003 a b)
theorem p57005 : (c8591 a b) = (c9293 a b) := tc_sym (p56998 a b)
theorem p57006 : (c4811 a b) = (c9294 a b) := tc_col a b (p57005 a b) (p55585 a b) (p50696 a b)
theorem p57007 : (c9294 a b) = (c4811 a b) := tc_sym (p57006 a b)
theorem p57008 : (c8591 a b) = (c9293 a b) := tc_sym (p56998 a b)
theorem p57009 : (c8591 a b) * TCGen.eval a b TCGen.A = (c9454 a b) := tc_cong a b (p57008 a b) (p52217 a b) rfl
theorem p57011 : (c8591 a b) = (c9293 a b) := tc_sym (p56998 a b)
theorem p57012 : (c8591 a b) * TCGen.eval a b TCGen.b = (c5325 a b) := tc_cong a b (p57011 a b) (p50695 a b) rfl
theorem p57013 : (c5325 a b) * TCGen.eval a b TCGen.B = (c8591 a b) := tc_inv a b (p57012 a b)
theorem p57014 : (c4811 a b) = (c9294 a b) := tc_sym (p57007 a b)
theorem p57015 : (c6147 a b) = (c6141 a b) := tc_col a b (p57014 a b) (p24491 a b) (p56965 a b)
theorem p57016 : (c6141 a b) = (c6147 a b) := tc_sym (p57015 a b)
theorem p57017 : (c6147 a b) = (c6141 a b) := tc_sym (p57016 a b)
theorem p57018 : (c6141 a b) = (c6147 a b) := tc_sym (p57017 a b)
theorem p57019 : (c3771 a b) = (c3779 a b) := tc_col a b (p57018 a b) (p56975 a b) (p56863 a b)
theorem p57020 : (c3779 a b) = (c3771 a b) := tc_sym (p57019 a b)
theorem p57021 : (c6141 a b) = (c6147 a b) := tc_sym (p57017 a b)
theorem p57022 : (c3773 a b) = (c3781 a b) := tc_col a b (p57021 a b) (p56978 a b) (p56866 a b)
theorem p57023 : (c3781 a b) = (c3773 a b) := tc_sym (p57022 a b)
theorem p57024 : (c6141 a b) = (c6147 a b) := tc_sym (p57017 a b)
theorem p57025 : (c6141 a b) * TCGen.eval a b TCGen.B = (c4811 a b) := tc_cong a b (p57024 a b) (p24490 a b) rfl
theorem p57026 : (c4811 a b) * TCGen.eval a b TCGen.b = (c6141 a b) := tc_inv a b (p57025 a b)
theorem p57027 : (c3771 a b) = (c3779 a b) := tc_sym (p57020 a b)
theorem p57028 : (c3772 a b) = (c3780 a b) := tc_col a b (p57027 a b) (p12453 a b) (p12481 a b)
theorem p57029 : (c3780 a b) = (c3772 a b) := tc_sym (p57028 a b)
theorem p57030 : (c3771 a b) = (c3779 a b) := tc_sym (p57020 a b)
theorem p57031 : (c3771 a b) * TCGen.eval a b TCGen.b = (c3778 a b) := tc_cong a b (p57030 a b) (p12480 a b) rfl
theorem p57032 : (c3778 a b) * TCGen.eval a b TCGen.B = (c3771 a b) := tc_inv a b (p57031 a b)
theorem p57033 : (c3773 a b) = (c3781 a b) := tc_sym (p57023 a b)
theorem p57034 : (c3773 a b) * TCGen.eval a b TCGen.B = (c3782 a b) := tc_cong a b (p57033 a b) (p12485 a b) rfl
theorem p57035 : (c3782 a b) * TCGen.eval a b TCGen.b = (c3773 a b) := tc_inv a b (p57034 a b)
theorem p57036 : (c3772 a b) = (c3780 a b) := tc_sym (p57029 a b)
theorem p57037 : (c9845 a b) = (c6144 a b) := tc_col a b (p57036 a b) (p56606 a b) (p56868 a b)
theorem p57038 : (c6144 a b) = (c9845 a b) := tc_sym (p57037 a b)
theorem p57039 : (c9845 a b) = (c6144 a b) := tc_sym (p57038 a b)
theorem p57040 : (c6144 a b) = (c9845 a b) := tc_sym (p57039 a b)
theorem p57041 : (c7082 a b) = (c9846 a b) := tc_col a b (p57040 a b) (p41193 a b) (p56608 a b)
theorem p57042 : (c9846 a b) = (c7082 a b) := tc_sym (p57041 a b)
theorem p57043 : (c6144 a b) = (c9845 a b) := tc_sym (p57039 a b)
theorem p57044 : (c6144 a b) * TCGen.eval a b TCGen.B = (c3772 a b) := tc_cong a b (p57043 a b) (p56607 a b) rfl
theorem p57045 : (c3772 a b) * TCGen.eval a b TCGen.b = (c6144 a b) := tc_inv a b (p57044 a b)
theorem p57046 : (c7082 a b) = (c9846 a b) := tc_sym (p57042 a b)
theorem p57047 : (c7494 a b) = (c9847 a b) := tc_col a b (p57046 a b) (p41195 a b) (p56610 a b)
theorem p57048 : (c9847 a b) = (c7494 a b) := tc_sym (p57047 a b)
theorem p57049 : (c7494 a b) = (c9847 a b) := tc_sym (p57048 a b)
theorem p57050 : (c9842 a b) = (c9848 a b) := tc_col a b (p57049 a b) (p56529 a b) (p56612 a b)
theorem p57051 : (c9848 a b) = (c9842 a b) := tc_sym (p57050 a b)
theorem p57052 : (c9842 a b) = (c9848 a b) := tc_sym (p57051 a b)
theorem p57053 : (c9843 a b) = (c936 a b) := tc_col a b (p57052 a b) (p56531 a b) (p56614 a b)
theorem p57054 : (c936 a b) = (c9843 a b) := tc_sym (p57053 a b)
theorem p57055 : (c9843 a b) = (c936 a b) := tc_sym (p57054 a b)
theorem p57056 : (c936 a b) = (c9843 a b) := tc_sym (p57055 a b)
theorem p57057 : (c9833 a b) = (c3497 a b) := tc_col a b (p57056 a b) (p56470 a b) (p56533 a b)
theorem p57058 : (c3497 a b) = (c9833 a b) := tc_sym (p57057 a b)
theorem p57059 : (c9833 a b) = (c3497 a b) := tc_sym (p57058 a b)
theorem p57060 : (c936 a b) = (c9843 a b) := tc_sym (p57055 a b)
theorem p57061 : (c936 a b) * TCGen.eval a b TCGen.B = (c9842 a b) := tc_cong a b (p57060 a b) (p56532 a b) rfl
theorem p57062 : (c9842 a b) * TCGen.eval a b TCGen.b = (c936 a b) := tc_inv a b (p57061 a b)
theorem p57063 : (c3497 a b) = (c9833 a b) := tc_sym (p57059 a b)
theorem p57064 : (c3498 a b) = (c9834 a b) := tc_col a b (p57063 a b) (p11264 a b) (p56472 a b)
theorem p57065 : (c9834 a b) = (c3498 a b) := tc_sym (p57064 a b)
theorem p57066 : (c3497 a b) = (c9833 a b) := tc_sym (p57059 a b)
theorem p57067 : (c3497 a b) * TCGen.eval a b TCGen.A = (c936 a b) := tc_cong a b (p57066 a b) (p56471 a b) rfl
theorem p57068 : (c936 a b) * TCGen.eval a b TCGen.a = (c3497 a b) := tc_inv a b (p57067 a b)
theorem p57069 : (c3498 a b) = (c9834 a b) := tc_sym (p57065 a b)
theorem p57070 : (c7200 a b) = (c9835 a b) := tc_col a b (p57069 a b) (p56505 a b) (p56474 a b)
theorem p57071 : (c9835 a b) = (c7200 a b) := tc_sym (p57070 a b)
theorem p57072 : (c7200 a b) = (c9835 a b) := tc_sym (p57071 a b)
theorem p57073 : (c8204 a b) = (c4351 a b) := tc_col a b (p57072 a b) (p41962 a b) (p56476 a b)
theorem p57074 : (c4351 a b) = (c8204 a b) := tc_sym (p57073 a b)
theorem p57075 : (c8204 a b) = (c4351 a b) := tc_sym (p57074 a b)
theorem p57076 : (c4351 a b) = (c8204 a b) := tc_sym (p57075 a b)
theorem p57077 : (c4351 a b) * TCGen.eval a b TCGen.A = (c7200 a b) := tc_cong a b (p57076 a b) (p41963 a b) rfl
theorem p57078 : (c7200 a b) * TCGen.eval a b TCGen.a = (c4351 a b) := tc_inv a b (p57077 a b)
theorem p57079 : (c4351 a b) = (c8204 a b) := tc_sym (p57075 a b)
theorem p57080 : (c4350 a b) = (c8205 a b) := tc_col a b (p57079 a b) (p14872 a b) (p41964 a b)
theorem p57081 : (c8205 a b) = (c4350 a b) := tc_sym (p57080 a b)
theorem p57082 : (c4350 a b) = (c8205 a b) := tc_sym (p57081 a b)
theorem p57083 : (c4350 a b) * TCGen.eval a b TCGen.a = (c8206 a b) := tc_cong a b (p57082 a b) (p41966 a b) rfl
theorem p57084 : (c8206 a b) * TCGen.eval a b TCGen.A = (c4350 a b) := tc_inv a b (p57083 a b)
theorem p57085 : (c4350 a b) = (c8205 a b) := tc_sym (p57081 a b)
theorem p57086 : (c4350 a b) * TCGen.eval a b TCGen.B = (c9050 a b) := tc_cong a b (p57085 a b) (p48351 a b) rfl
theorem p57087 : (c9050 a b) * TCGen.eval a b TCGen.b = (c4350 a b) := tc_inv a b (p57086 a b)
theorem p57088 : (c3738 a b) * TCGen.eval a b TCGen.a = (c9873 a b) := rfl
theorem p57089 : (c9873 a b) * TCGen.eval a b TCGen.A = (c3738 a b) := tc_inv a b (p57088 a b)
theorem p57091 : (c9873 a b) * TCGen.eval a b TCGen.a = (c4289 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c661 a b)) (p1974 a b)) (p14105 a b)) (p5581 a b)) (p5261 a b)) (p37820 a b)) (p12501 a b)) (p12366 a b)) (p12368 a b)) (p57088 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c661 a b)) (p19230 a b)) (p3734 a b)) (p28467 a b)) (p33967 a b)) (p33973 a b)) (p32466 a b)) rfl
theorem p57092 : (c4289 a b) * TCGen.eval a b TCGen.A = (c9873 a b) := tc_inv a b (p57091 a b)
theorem p57093 : (c4690 a b) * TCGen.eval a b TCGen.a = (c3631 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c661 a b)) (p1974 a b)) (p14105 a b)) (p14138 a b)) (p14131 a b)) (p14132 a b)) (p12992 a b)) (p16165 a b)) (p16167 a b)) (p16168 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c661 a b)) (p1974 a b)) (p2282 a b)) (p2280 a b)) (p2278 a b)) (p2277 a b)) (p34059 a b)) rfl
theorem p57094 : (c4690 a b) = (c4057 a b) := tc_col_i a b (p57093 a b) (p13840 a b) rfl
theorem p57095 : (c4057 a b) = (c4690 a b) := tc_sym (p57094 a b)
theorem p57096 : (c4690 a b) = (c4057 a b) := tc_sym (p57095 a b)
theorem p57097 : (c4057 a b) = (c4690 a b) := tc_sym (p57096 a b)
theorem p57098 : (c4057 a b) * TCGen.eval a b TCGen.A = (c4691 a b) := tc_cong a b (p57097 a b) (p16167 a b) rfl
theorem p57099 : (c4691 a b) * TCGen.eval a b TCGen.a = (c4057 a b) := tc_inv a b (p57098 a b)
theorem p57100 : (c4057 a b) = (c4690 a b) := tc_sym (p57096 a b)
theorem p57101 : (c4058 a b) = (c8492 a b) := tc_col a b (p57100 a b) (p32099 a b) (p44055 a b)
theorem p57102 : (c8492 a b) = (c4058 a b) := tc_sym (p57101 a b)
theorem p57103 : (c4057 a b) = (c4690 a b) := tc_sym (p57096 a b)
theorem p57104 : (c4056 a b) = (c3931 a b) := tc_col a b (p57103 a b) (p13838 a b) (p16166 a b)
theorem p57105 : (c3931 a b) = (c4056 a b) := tc_sym (p57104 a b)
theorem p57106 : (c4056 a b) = (c3931 a b) := tc_sym (p57105 a b)
theorem p57107 : (c4058 a b) = (c8492 a b) := tc_sym (p57102 a b)
theorem p57108 : (c4058 a b) * TCGen.eval a b TCGen.a = (c8516 a b) := tc_cong a b (p57107 a b) (p44181 a b) rfl
theorem p57109 : (c8516 a b) * TCGen.eval a b TCGen.A = (c4058 a b) := tc_inv a b (p57108 a b)
theorem p57110 : (c4058 a b) = (c8492 a b) := tc_sym (p57102 a b)
theorem p57111 : (c4058 a b) * TCGen.eval a b TCGen.A = (c8491 a b) := tc_cong a b (p57110 a b) (p43942 a b) rfl
theorem p57112 : (c8491 a b) * TCGen.eval a b TCGen.a = (c4058 a b) := tc_inv a b (p57111 a b)
theorem p57113 : (c4058 a b) = (c8492 a b) := tc_sym (p57102 a b)
theorem p57114 : (c4055 a b) = (c6797 a b) := tc_col a b (p57113 a b) (p13842 a b) (p43943 a b)
theorem p57115 : (c6797 a b) = (c4055 a b) := tc_sym (p57114 a b)
theorem p57116 : (c3931 a b) = (c4056 a b) := tc_sym (p57106 a b)
theorem p57117 : (c3931 a b) * TCGen.eval a b TCGen.b = (c4057 a b) := tc_cong a b (p57116 a b) (p13837 a b) rfl
theorem p57118 : (c4057 a b) * TCGen.eval a b TCGen.B = (c3931 a b) := tc_inv a b (p57117 a b)
theorem p57119 : (c3931 a b) * TCGen.eval a b TCGen.B = (c4055 a b) := tc_cong a b rfl (p30263 a b) (p57115 a b)
theorem p57120 : (c4055 a b) * TCGen.eval a b TCGen.b = (c3931 a b) := tc_inv a b (p57119 a b)
theorem p57121 : (c4055 a b) = (c6797 a b) := tc_sym (p57115 a b)
theorem p57122 : (c4055 a b) * TCGen.eval a b TCGen.a = (c6796 a b) := tc_cong a b (p57121 a b) (p27363 a b) rfl
theorem p57123 : (c6796 a b) * TCGen.eval a b TCGen.A = (c4055 a b) := tc_inv a b (p57122 a b)
theorem p57124 : (c3931 a b) * TCGen.eval a b TCGen.B = (c4055 a b) := tc_inv a b (p57120 a b)
theorem p57125 : (c9670 a b) * TCGen.eval a b TCGen.a = (c9874 a b) := rfl
theorem p57126 : (c9874 a b) * TCGen.eval a b TCGen.A = (c9670 a b) := tc_inv a b (p57125 a b)
theorem p57127 : (c9874 a b) * TCGen.eval a b TCGen.b = (c9875 a b) := rfl
theorem p57128 : (c9875 a b) * TCGen.eval a b TCGen.B = (c9874 a b) := tc_inv a b (p57127 a b)
theorem p57129 : (c9875 a b) * TCGen.eval a b TCGen.b = (c9876 a b) := rfl
theorem p57130 : (c9876 a b) * TCGen.eval a b TCGen.B = (c9875 a b) := tc_inv a b (p57129 a b)
theorem p57131 : (c9876 a b) * TCGen.eval a b TCGen.a = (c7983 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c661 a b)) (p1974 a b)) (p14105 a b)) (p14138 a b)) (p14134 a b)) (p54387 a b)) (p57125 a b)) (p57127 a b)) (p57129 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c661 a b)) (p19230 a b)) (p3733 a b)) (p2845 a b)) (p3910 a b)) (p20144 a b)) (p20146 a b)) (p39734 a b)) rfl
theorem p57132 : (c7983 a b) * TCGen.eval a b TCGen.A = (c9876 a b) := tc_inv a b (p57131 a b)
theorem p57133 : (c9874 a b) * TCGen.eval a b TCGen.B = (c9877 a b) := rfl
theorem p57134 : (c9877 a b) * TCGen.eval a b TCGen.b = (c9874 a b) := tc_inv a b (p57133 a b)
theorem p57135 : (c9877 a b) * TCGen.eval a b TCGen.B = (c9876 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c661 a b)) (p1974 a b)) (p14105 a b)) (p5580 a b)) (p13198 a b)) (p54387 a b)) (p57125 a b)) (p57133 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c661 a b)) (p22794 a b)) (p20155 a b)) (p2845 a b)) (p3910 a b)) (p3908 a b)) (p11116 a b)) (p39734 a b)) (p57132 a b)) rfl
theorem p57136 : (c9876 a b) * TCGen.eval a b TCGen.b = (c9877 a b) := tc_inv a b (p57135 a b)
theorem p57137 : (c9859 a b) * TCGen.eval a b TCGen.b = (c3436 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c661 a b)) (p1974 a b)) (p1976 a b)) (p2304 a b)) (p14316 a b)) (p34045 a b)) (p34047 a b)) (p14334 a b)) (p15014 a b)) (p56872 a b)) (p56715 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c661 a b)) (p19230 a b)) (p3733 a b)) (p20156 a b)) (p11015 a b)) (p20165 a b)) rfl
theorem p57138 : (c9859 a b) = (c9774 a b) := tc_col_i a b (p57137 a b) (p55920 a b) rfl
theorem p57139 : (c9774 a b) = (c9859 a b) := tc_sym (p57138 a b)
theorem p57140 : (c9859 a b) = (c9774 a b) := tc_sym (p57139 a b)
theorem p57141 : (c9774 a b) = (c9859 a b) := tc_sym (p57140 a b)
theorem p57142 : (c9862 a b) = (c9860 a b) := tc_col a b (p57141 a b) (p56723 a b) (p56717 a b)
theorem p57143 : (c9860 a b) = (c9862 a b) := tc_sym (p57142 a b)
theorem p57144 : (c9862 a b) = (c9860 a b) := tc_sym (p57143 a b)
theorem p57145 : (c9774 a b) = (c9859 a b) := tc_sym (p57140 a b)
theorem p57146 : (c9774 a b) * TCGen.eval a b TCGen.B = (c9858 a b) := tc_cong a b (p57145 a b) (p56716 a b) rfl
theorem p57147 : (c9858 a b) * TCGen.eval a b TCGen.b = (c9774 a b) := tc_inv a b (p57146 a b)
theorem p57148 : (c9860 a b) = (c9862 a b) := tc_sym (p57144 a b)
theorem p57149 : (c9861 a b) = (c9863 a b) := tc_col a b (p57148 a b) (p56719 a b) (p56725 a b)
theorem p57150 : (c9863 a b) = (c9861 a b) := tc_sym (p57149 a b)
theorem p57151 : (c9860 a b) = (c9862 a b) := tc_sym (p57144 a b)
theorem p57152 : (c9860 a b) * TCGen.eval a b TCGen.A = (c9774 a b) := tc_cong a b (p57151 a b) (p56724 a b) rfl
theorem p57153 : (c9774 a b) * TCGen.eval a b TCGen.a = (c9860 a b) := tc_inv a b (p57152 a b)
theorem p57154 : (c9861 a b) = (c9863 a b) := tc_sym (p57150 a b)
theorem p57155 : (c9861 a b) * TCGen.eval a b TCGen.B = (c843 a b) := tc_cong a b (p57154 a b) (p56727 a b) rfl
theorem p57156 : (c843 a b) * TCGen.eval a b TCGen.b = (c9861 a b) := tc_inv a b (p57155 a b)
theorem p57157 : (c9606 a b) * TCGen.eval a b TCGen.a = (c6184 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c662 a b)) (p14105 a b)) (p14138 a b)) (p14134 a b)) (p54387 a b)) (p54389 a b)) (p53734 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c662 a b)) (p2282 a b)) (p14315 a b)) (p14206 a b)) (p14450 a b)) (p36016 a b)) rfl
theorem p57158 : (c6184 a b) * TCGen.eval a b TCGen.A = (c9606 a b) := tc_inv a b (p57157 a b)
theorem p57159 : (c9670 a b) * TCGen.eval a b TCGen.B = (c9878 a b) := rfl
theorem p57160 : (c9878 a b) * TCGen.eval a b TCGen.b = (c9670 a b) := tc_inv a b (p57159 a b)
theorem p57161 : (c9878 a b) * TCGen.eval a b TCGen.B = (c9606 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c662 a b)) (p14105 a b)) (p5580 a b)) (p13198 a b)) (p54387 a b)) (p57159 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c662 a b)) (p1976 a b)) (p2304 a b)) (p14206 a b)) (p14408 a b)) (p38706 a b)) (p57158 a b)) rfl
theorem p57162 : (c9606 a b) * TCGen.eval a b TCGen.b = (c9878 a b) := tc_inv a b (p57161 a b)
theorem p57163 : (c9871 a b) * TCGen.eval a b TCGen.a = (c7744 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c662 a b)) (p14105 a b)) (p5581 a b)) (p1972 a b)) (p22794 a b)) (p22182 a b)) (p11010 a b)) (p11012 a b)) (p56713 a b)) (p56874 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c662 a b)) (p2282 a b)) (p2280 a b)) (p2278 a b)) (p37886 a b)) (p34050 a b)) (p34561 a b)) rfl
theorem p57165 : (c6796 a b) * TCGen.eval a b TCGen.b = (c9537 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c662 a b)) (p14105 a b)) (p14138 a b)) (p12992 a b)) (p57124 a b)) (p57122 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c662 a b)) (p1976 a b)) (p14085 a b)) (p1747 a b)) (p14116 a b)) (p22213 a b)) (p22206 a b)) (p4624 a b)) (p22234 a b)) (p53013 a b)) (p53015 a b)) rfl
theorem p57166 : (c9537 a b) * TCGen.eval a b TCGen.B = (c6796 a b) := tc_inv a b (p57165 a b)
theorem p57167 : (c8785 a b) * TCGen.eval a b TCGen.b = (c7744 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c662 a b)) (p14105 a b)) (p14138 a b)) (p14131 a b)) (p4953 a b)) (p30304 a b)) (p5193 a b)) (p54595 a b)) (p29200 a b)) (p48482 a b)) (p46468 a b)) (p46533 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c662 a b)) (p2282 a b)) (p34045 a b)) (p34050 a b)) (p34561 a b)) rfl
theorem p57168 : (c7744 a b) * TCGen.eval a b TCGen.B = (c8785 a b) := tc_inv a b (p57167 a b)
theorem p57169 : (c8207 a b) * TCGen.eval a b TCGen.a = (c8202 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c663 a b)) (p1980 a b)) (p1982 a b)) (p2267 a b)) (p2364 a b)) (p2198 a b)) (p2200 a b)) (p8448 a b)) (p55759 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c663 a b)) (p17633 a b)) (p17590 a b)) (p17557 a b)) (p17565 a b)) (p17567 a b)) (p41957 a b)) (p41953 a b)) rfl
theorem p57170 : (c8202 a b) * TCGen.eval a b TCGen.A = (c8207 a b) := tc_inv a b (p57169 a b)
theorem p57171 : (c9343 a b) * TCGen.eval a b TCGen.B = (c9879 a b) := rfl
theorem p57172 : (c9879 a b) * TCGen.eval a b TCGen.b = (c9343 a b) := tc_inv a b (p57171 a b)
theorem p57173 : (c9879 a b) * TCGen.eval a b TCGen.a = (c8805 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c663 a b)) (p1980 a b)) (p2439 a b)) (p2474 a b)) (p49620 a b)) (p49213 a b)) (p50451 a b)) (p51138 a b)) (p57171 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c663 a b)) (p1979 a b)) (p1825 a b)) (p2069 a b)) (p2071 a b)) (p17407 a b)) (p37043 a b)) (p54621 a b)) rfl
theorem p57174 : (c8805 a b) * TCGen.eval a b TCGen.A = (c9879 a b) := tc_inv a b (p57173 a b)
theorem p57175 : (c6754 a b) * TCGen.eval a b TCGen.a = (c9069 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c664 a b)) (p1982 a b)) (p2188 a b)) (p2456 a b)) (p2458 a b)) (p26805 a b)) (p27250 a b)) (p27252 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c664 a b)) (p2439 a b)) (p2437 a b)) (p2434 a b)) (p48417 a b)) rfl
theorem p57176 : (c6754 a b) = (c9205 a b) := tc_col_i a b (p57175 a b) (p49962 a b) rfl
theorem p57177 : (c9205 a b) = (c6754 a b) := tc_sym (p57176 a b)
theorem p57178 : (c6754 a b) = (c9205 a b) := tc_sym (p57177 a b)
theorem p57179 : (c6754 a b) * TCGen.eval a b TCGen.a = (c9069 a b) := tc_cong a b (p57178 a b) (p49961 a b) rfl
theorem p57180 : (c9069 a b) * TCGen.eval a b TCGen.A = (c6754 a b) := tc_inv a b (p57179 a b)
theorem p57181 : (c6754 a b) = (c9205 a b) := tc_sym (p57177 a b)
theorem p57182 : (c8120 a b) = (c9204 a b) := tc_col a b (p57181 a b) (p41238 a b) (p49960 a b)
theorem p57183 : (c9204 a b) = (c8120 a b) := tc_sym (p57182 a b)
theorem p57184 : (c8120 a b) = (c9204 a b) := tc_sym (p57183 a b)
theorem p57185 : (c8120 a b) * TCGen.eval a b TCGen.A = (c9203 a b) := tc_cong a b (p57184 a b) (p49958 a b) rfl
theorem p57186 : (c9203 a b) * TCGen.eval a b TCGen.a = (c8120 a b) := tc_inv a b (p57185 a b)
theorem p57187 : (c8355 a b) * TCGen.eval a b TCGen.b = (c9880 a b) := rfl
theorem p57188 : (c9880 a b) * TCGen.eval a b TCGen.B = (c8355 a b) := tc_inv a b (p57187 a b)
theorem p57189 : (c9880 a b) * TCGen.eval a b TCGen.b = (c8341 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c664 a b)) (p1982 a b)) (p2188 a b)) (p2244 a b)) (p2519 a b)) (p27226 a b)) (p43916 a b)) (p57187 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c664 a b)) (p2492 a b)) (p17254 a b)) (p2837 a b)) (p7753 a b)) (p3135 a b)) (p3397 a b)) (p42771 a b)) (p42768 a b)) rfl
theorem p57190 : (c8341 a b) * TCGen.eval a b TCGen.B = (c9880 a b) := tc_inv a b (p57189 a b)
theorem p57191 : (c5150 a b) * TCGen.eval a b TCGen.a = (c3725 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c664 a b)) (p1982 a b)) (p2188 a b)) (p2456 a b)) (p17319 a b)) (p17318 a b)) (p2458 a b)) (p18157 a b)) (p18155 a b)) (p18154 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c664 a b)) (p1982 a b)) (p2267 a b)) (p2355 a b)) (p37888 a b)) (p37889 a b)) (p37899 a b)) rfl
theorem p57192 : (c5150 a b) = (c8901 a b) := tc_col_i a b (p57191 a b) (p54968 a b) rfl
theorem p57193 : (c8901 a b) = (c5150 a b) := tc_sym (p57192 a b)
theorem p57194 : (c5150 a b) = (c8901 a b) := tc_sym (p57193 a b)
theorem p57195 : (c5150 a b) * TCGen.eval a b TCGen.a = (c3725 a b) := tc_cong a b (p57194 a b) (p54967 a b) rfl
theorem p57196 : (c3725 a b) * TCGen.eval a b TCGen.A = (c5150 a b) := tc_inv a b (p57195 a b)
theorem p57197 : (c5150 a b) = (c8901 a b) := tc_sym (p57193 a b)
theorem p57198 : (c5149 a b) = (c8900 a b) := tc_col a b (p57197 a b) (p18155 a b) (p47303 a b)
theorem p57199 : (c8900 a b) = (c5149 a b) := tc_sym (p57198 a b)
theorem p57200 : (c5150 a b) = (c8901 a b) := tc_sym (p57193 a b)
theorem p57201 : (c8193 a b) = (c9184 a b) := tc_col a b (p57200 a b) (p50863 a b) (p54973 a b)
theorem p57202 : (c9184 a b) = (c8193 a b) := tc_sym (p57201 a b)
theorem p57203 : (c5149 a b) = (c8900 a b) := tc_sym (p57199 a b)
theorem p57204 : (c5149 a b) * TCGen.eval a b TCGen.b = (c8910 a b) := tc_cong a b (p57203 a b) (p54976 a b) rfl
theorem p57205 : (c8910 a b) * TCGen.eval a b TCGen.B = (c5149 a b) := tc_inv a b (p57204 a b)
theorem p57206 : (c5149 a b) = (c8900 a b) := tc_sym (p57199 a b)
theorem p57207 : (c5148 a b) = (c8899 a b) := tc_col a b (p57206 a b) (p18153 a b) (p47301 a b)
theorem p57208 : (c8899 a b) = (c5148 a b) := tc_sym (p57207 a b)
theorem p57209 : (c8193 a b) = (c9184 a b) := tc_sym (p57202 a b)
theorem p57210 : (c8193 a b) * TCGen.eval a b TCGen.A = (c9183 a b) := tc_cong a b (p57209 a b) (p49661 a b) rfl
theorem p57211 : (c9183 a b) * TCGen.eval a b TCGen.a = (c8193 a b) := tc_inv a b (p57210 a b)
theorem p57212 : (c5148 a b) = (c8899 a b) := tc_sym (p57208 a b)
theorem p57213 : (c7294 a b) = (c8898 a b) := tc_col a b (p57212 a b) (p56640 a b) (p47299 a b)
theorem p57214 : (c8898 a b) = (c7294 a b) := tc_sym (p57213 a b)
theorem p57215 : (c7294 a b) = (c8898 a b) := tc_sym (p57214 a b)
theorem p57216 : (c7293 a b) = (c7367 a b) := tc_col a b (p57215 a b) (p31766 a b) (p52808 a b)
theorem p57217 : (c7367 a b) = (c7293 a b) := tc_sym (p57216 a b)
theorem p57218 : (c7294 a b) = (c8898 a b) := tc_sym (p57214 a b)
theorem p57219 : (c7294 a b) * TCGen.eval a b TCGen.B = (c8910 a b) := tc_cong a b (p57218 a b) (p52811 a b) rfl
theorem p57220 : (c8910 a b) * TCGen.eval a b TCGen.b = (c7294 a b) := tc_inv a b (p57219 a b)
theorem p57221 : (c7293 a b) = (c7367 a b) := tc_sym (p57217 a b)
theorem p57222 : (c7293 a b) * TCGen.eval a b TCGen.A = (c7366 a b) := tc_cong a b (p57221 a b) (p32492 a b) rfl
theorem p57223 : (c7366 a b) * TCGen.eval a b TCGen.a = (c7293 a b) := tc_inv a b (p57222 a b)
theorem p57224 : (c7293 a b) = (c7367 a b) := tc_sym (p57217 a b)
theorem p57225 : (c7295 a b) = (c7368 a b) := tc_col a b (p57224 a b) (p31772 a b) (p32493 a b)
theorem p57226 : (c7368 a b) = (c7295 a b) := tc_sym (p57225 a b)
theorem p57230 : (c7295 a b) = (c7368 a b) := tc_sym (p57226 a b)
theorem p57231 : (c6553 a b) = (c6829 a b) := tc_col a b (p57230 a b) (p41819 a b) (p32495 a b)
theorem p57232 : (c6829 a b) = (c6553 a b) := tc_sym (p57231 a b)
theorem p57233 : (c6553 a b) = (c6829 a b) := tc_sym (p57232 a b)
theorem p57234 : (c6553 a b) * TCGen.eval a b TCGen.a = (c6828 a b) := tc_cong a b (p57233 a b) (p27454 a b) rfl
theorem p57235 : (c6828 a b) * TCGen.eval a b TCGen.A = (c6553 a b) := tc_inv a b (p57234 a b)
theorem p57236 : (c8772 a b) * TCGen.eval a b TCGen.B = (c8341 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c664 a b)) (p1982 a b)) (p2188 a b)) (p2456 a b)) (p2516 a b)) (p27226 a b)) (p43916 a b)) (p46484 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c664 a b)) (p2439 a b)) (p7769 a b)) (p2837 a b)) (p7753 a b)) (p3392 a b)) (p3394 a b)) (p42771 a b)) (p42768 a b)) rfl
theorem p57237 : (c8341 a b) * TCGen.eval a b TCGen.b = (c8772 a b) := tc_inv a b (p57236 a b)
theorem p57238 : (c8088 a b) * TCGen.eval a b TCGen.a = (c5731 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c664 a b)) (p1982 a b)) (p2267 a b)) (p2269 a b)) (p2378 a b)) (p40874 a b)) (p40876 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c664 a b)) (p2439 a b)) (p2437 a b)) (p7783 a b)) (p3090 a b)) (p3040 a b)) (p21142 a b)) (p20199 a b)) (p22936 a b)) (p22938 a b)) rfl
theorem p57239 : (c8088 a b) = (c9814 a b) := tc_col_i a b (p57238 a b) (p56360 a b) rfl
theorem p57240 : (c9814 a b) = (c8088 a b) := tc_sym (p57239 a b)
theorem p57241 : (c8088 a b) = (c9814 a b) := tc_sym (p57240 a b)
theorem p57242 : (c8088 a b) * TCGen.eval a b TCGen.a = (c5731 a b) := tc_cong a b (p57241 a b) (p56359 a b) rfl
theorem p57243 : (c5731 a b) * TCGen.eval a b TCGen.A = (c8088 a b) := tc_inv a b (p57242 a b)
theorem p57247 : (c8088 a b) = (c9814 a b) := tc_sym (p57240 a b)
theorem p57248 : (c8088 a b) * TCGen.eval a b TCGen.b = (c6062 a b) := tc_cong a b (p57247 a b) (p56356 a b) rfl
theorem p57249 : (c6062 a b) * TCGen.eval a b TCGen.B = (c8088 a b) := tc_inv a b (p57248 a b)
theorem p57250 : (c6744 a b) * TCGen.eval a b TCGen.b = (c3089 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c665 a b)) (p2188 a b)) (p2244 a b)) (p2519 a b)) (p27226 a b)) (p27228 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c665 a b)) (p1984 a b)) (p2196 a b)) (p2283 a b)) (p2412 a b)) (p55046 a b)) (p56461 a b)) rfl
theorem p57251 : (c6744 a b) = (c9838 a b) := tc_col_i a b (p57250 a b) (p56485 a b) rfl
theorem p57252 : (c9838 a b) = (c6744 a b) := tc_sym (p57251 a b)
theorem p57253 : (c6744 a b) = (c9838 a b) := tc_sym (p57252 a b)
theorem p57254 : (c8359 a b) = (c9836 a b) := tc_col a b (p57253 a b) (p42926 a b) (p56483 a b)
theorem p57255 : (c9836 a b) = (c8359 a b) := tc_sym (p57254 a b)
theorem p57256 : (c6744 a b) = (c9838 a b) := tc_sym (p57252 a b)
theorem p57257 : (c6744 a b) * TCGen.eval a b TCGen.b = (c3089 a b) := tc_cong a b (p57256 a b) (p56484 a b) rfl
theorem p57258 : (c3089 a b) * TCGen.eval a b TCGen.B = (c6744 a b) := tc_inv a b (p57257 a b)
theorem p57259 : (c8359 a b) = (c9836 a b) := tc_sym (p57255 a b)
theorem p57260 : (c8359 a b) * TCGen.eval a b TCGen.A = (c9837 a b) := tc_cong a b (p57259 a b) (p56480 a b) rfl
theorem p57261 : (c9837 a b) * TCGen.eval a b TCGen.a = (c8359 a b) := tc_inv a b (p57260 a b)
theorem p57262 : (c8359 a b) = (c9836 a b) := tc_sym (p57255 a b)
theorem p57263 : (c8359 a b) * TCGen.eval a b TCGen.B = (c2460 a b) := tc_cong a b (p57262 a b) (p56479 a b) rfl
theorem p57264 : (c2460 a b) * TCGen.eval a b TCGen.b = (c8359 a b) := tc_inv a b (p57263 a b)
theorem p57265 : (c7736 a b) * TCGen.eval a b TCGen.b = (c9631 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c665 a b)) (p2188 a b)) (p2244 a b)) (p2246 a b)) (p43986 a b)) (p43989 a b)) (p41700 a b)) (p49126 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c665 a b)) (p1984 a b)) (p1534 a b)) (p1934 a b)) (p2112 a b)) (p7414 a b)) (p2234 a b)) (p50885 a b)) (p54080 a b)) rfl
theorem p57266 : (c9631 a b) * TCGen.eval a b TCGen.B = (c7736 a b) := tc_inv a b (p57265 a b)
theorem p57267 : (c9874 a b) * TCGen.eval a b TCGen.a = (c6265 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c666 a b)) (p1987 a b)) (p1862 a b)) (p2011 a b)) (p14912 a b)) (p39626 a b)) (p54390 a b)) (p57125 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c666 a b)) (p13386 a b)) (p21923 a b)) (p21920 a b)) (p50124 a b)) rfl
theorem p57268 : (c6265 a b) * TCGen.eval a b TCGen.A = (c9874 a b) := tc_inv a b (p57267 a b)
theorem p57269 : (c6898 a b) * TCGen.eval a b TCGen.a = (c9351 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c666 a b)) (p1987 a b)) (p1862 a b)) (p2003 a b)) (p2005 a b)) (p2007 a b)) (p14675 a b)) (p14677 a b)) (p51815 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c666 a b)) (p13380 a b)) (p13378 a b)) (p36885 a b)) (p10639 a b)) (p36950 a b)) (p51118 a b)) (p51167 a b)) rfl
theorem p57270 : (c6898 a b) = (c9364 a b) := tc_col_i a b (p57269 a b) (p51404 a b) rfl
theorem p57271 : (c9364 a b) = (c6898 a b) := tc_sym (p57270 a b)
theorem p57272 : (c6898 a b) = (c9364 a b) := tc_sym (p57271 a b)
theorem p57273 : (c6898 a b) * TCGen.eval a b TCGen.a = (c9351 a b) := tc_cong a b (p57272 a b) (p51405 a b) rfl
theorem p57274 : (c9351 a b) * TCGen.eval a b TCGen.A = (c6898 a b) := tc_inv a b (p57273 a b)
theorem p57275 : (c8718 a b) * TCGen.eval a b TCGen.A = (c9881 a b) := rfl
theorem p57276 : (c9881 a b) * TCGen.eval a b TCGen.a = (c8718 a b) := tc_inv a b (p57275 a b)
theorem p57277 : (c9881 a b) * TCGen.eval a b TCGen.b = (c2492 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c666 a b)) (p1987 a b)) (p1995 a b)) (p1876 a b)) (p19221 a b)) (p4713 a b)) (p43500 a b)) (p43487 a b)) (p24369 a b)) (p48072 a b)) (p45891 a b)) (p57275 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c666 a b)) (p13380 a b)) (p27188 a b)) (p43770 a b)) (p43776 a b)) rfl
theorem p57278 : (c2492 a b) * TCGen.eval a b TCGen.B = (c9881 a b) := tc_inv a b (p57277 a b)
theorem p57279 : (c4757 a b) * TCGen.eval a b TCGen.B = (c9882 a b) := rfl
theorem p57280 : (c9882 a b) * TCGen.eval a b TCGen.b = (c4757 a b) := tc_inv a b (p57279 a b)
theorem p57281 : (c9882 a b) * TCGen.eval a b TCGen.a = (c9341 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c667 a b)) (p21815 a b)) (p21817 a b)) (p16339 a b)) (p57279 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c667 a b)) (p2005 a b)) (p39679 a b)) (p51027 a b)) rfl
theorem p57282 : (c9341 a b) * TCGen.eval a b TCGen.A = (c9882 a b) := tc_inv a b (p57281 a b)
theorem p57283 : (c9880 a b) * TCGen.eval a b TCGen.A = (c9883 a b) := rfl
theorem p57284 : (c9883 a b) * TCGen.eval a b TCGen.a = (c9880 a b) := tc_inv a b (p57283 a b)
theorem p57285 : (c9880 a b) * TCGen.eval a b TCGen.a = (c9311 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c667 a b)) (p21815 a b)) (p10105 a b)) (p54403 a b)) (p27227 a b)) (p27226 a b)) (p43916 a b)) (p57187 a b)) (p57283 a b)) (p57284 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c667 a b)) (p21815 a b)) (p21817 a b)) (p50762 a b)) (p53103 a b)) (p53102 a b)) (p50760 a b)) rfl
theorem p57286 : (c9311 a b) * TCGen.eval a b TCGen.A = (c9880 a b) := tc_inv a b (p57285 a b)
theorem p57287 : (c6745 a b) * TCGen.eval a b TCGen.a = (c9884 a b) := rfl
theorem p57288 : (c9884 a b) * TCGen.eval a b TCGen.A = (c6745 a b) := tc_inv a b (p57287 a b)
theorem p57289 : (c9884 a b) * TCGen.eval a b TCGen.b = (c9885 a b) := rfl
theorem p57291 : (c9885 a b) * TCGen.eval a b TCGen.b = (c9886 a b) := rfl
theorem p57293 : (c9886 a b) * TCGen.eval a b TCGen.a = (c9887 a b) := rfl
theorem p57295 : (c9887 a b) * TCGen.eval a b TCGen.a = (c9878 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c667 a b)) (p21815 a b)) (p10105 a b)) (p54403 a b)) (p27228 a b)) (p27230 a b)) (p57287 a b)) (p57289 a b)) (p57291 a b)) (p57293 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c667 a b)) (p2004 a b)) (p2011 a b)) (p28360 a b)) (p28362 a b)) (p54390 a b)) (p57159 a b)) rfl
theorem p57296 : (c9878 a b) * TCGen.eval a b TCGen.A = (c9887 a b) := tc_inv a b (p57295 a b)
theorem p57301 : (c4758 a b) * TCGen.eval a b TCGen.b = (c9889 a b) := rfl
theorem p57302 : (c9889 a b) * TCGen.eval a b TCGen.B = (c4758 a b) := tc_inv a b (p57301 a b)
theorem p57303 : (c9889 a b) * TCGen.eval a b TCGen.b = (c9882 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c667 a b)) (p21815 a b)) (p18291 a b)) (p18287 a b)) (p21971 a b)) (p16339 a b)) (p16341 a b)) (p57301 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c667 a b)) (p2004 a b)) (p2011 a b)) (p14547 a b)) (p39679 a b)) (p50290 a b)) (p51023 a b)) (p51024 a b)) (p57282 a b)) rfl
theorem p57304 : (c9882 a b) * TCGen.eval a b TCGen.B = (c9889 a b) := tc_inv a b (p57303 a b)
theorem p57305 : (c9341 a b) * TCGen.eval a b TCGen.a = (c9890 a b) := rfl
theorem p57306 : (c9890 a b) * TCGen.eval a b TCGen.A = (c9341 a b) := tc_inv a b (p57305 a b)
theorem p57308 : (c4280 a b) * TCGen.eval a b TCGen.a = (c9832 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c668 a b)) (p2007 a b)) (p14675 a b)) (p14677 a b)) (p14679 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c668 a b)) (p2006 a b)) (p21807 a b)) (p53446 a b)) (p10103 a b)) (p10101 a b)) (p56521 a b)) (p56464 a b)) rfl
theorem p57309 : (c4280 a b) = (c9844 a b) := tc_col_i a b (p57308 a b) (p56537 a b) rfl
theorem p57310 : (c9844 a b) = (c4280 a b) := tc_sym (p57309 a b)
theorem p57311 : (c4280 a b) = (c9844 a b) := tc_sym (p57310 a b)
theorem p57312 : (c4280 a b) * TCGen.eval a b TCGen.a = (c9832 a b) := tc_cong a b (p57311 a b) (p56538 a b) rfl
theorem p57313 : (c9832 a b) * TCGen.eval a b TCGen.A = (c4280 a b) := tc_inv a b (p57312 a b)
theorem p57314 : (c6183 a b) * TCGen.eval a b TCGen.a = (c9607 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c668 a b)) (p2007 a b)) (p14675 a b)) (p51797 a b)) (p51793 a b)) (p44235 a b)) (p44241 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c668 a b)) (p14546 a b)) (p28360 a b)) (p28362 a b)) (p53734 a b)) (p53736 a b)) rfl
theorem p57315 : (c9607 a b) * TCGen.eval a b TCGen.A = (c6183 a b) := tc_inv a b (p57314 a b)
theorem p57316 : (c9890 a b) * TCGen.eval a b TCGen.a = (c9891 a b) := rfl
theorem p57317 : (c9891 a b) * TCGen.eval a b TCGen.A = (c9890 a b) := tc_inv a b (p57316 a b)
theorem p57318 : (c9891 a b) * TCGen.eval a b TCGen.a = (c9882 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c668 a b)) (p2007 a b)) (p14675 a b)) (p53949 a b)) (p51027 a b)) (p57305 a b)) (p57316 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c668 a b)) (p2006 a b)) (p21807 a b)) (p53446 a b)) (p10104 a b)) (p21817 a b)) (p50762 a b)) (p53103 a b)) (p51563 a b)) (p57279 a b)) rfl
theorem p57319 : (c9882 a b) * TCGen.eval a b TCGen.A = (c9891 a b) := tc_inv a b (p57318 a b)
theorem p57320 : (c9241 a b) * TCGen.eval a b TCGen.a = (c9892 a b) := rfl
theorem p57321 : (c9892 a b) * TCGen.eval a b TCGen.A = (c9241 a b) := tc_inv a b (p57320 a b)
theorem p57322 : (c9892 a b) * TCGen.eval a b TCGen.a = (c9323 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c668 a b)) (p2007 a b)) (p14675 a b)) (p53949 a b)) (p50290 a b)) (p57320 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c668 a b)) (p14546 a b)) (p28360 a b)) (p28362 a b)) (p39627 a b)) (p21936 a b)) (p15690 a b)) (p48343 a b)) (p15723 a b)) (p50363 a b)) (p50904 a b)) rfl
theorem p57324 : (c7380 a b) * TCGen.eval a b TCGen.a = (c9379 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c668 a b)) (p2007 a b)) (p2009 a b)) (p19700 a b)) (p39082 a b)) (p50805 a b)) (p51006 a b)) (p54048 a b)) (p52247 a b)) (p32631 a b)) (p32633 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c668 a b)) (p14546 a b)) (p28360 a b)) (p54565 a b)) (p54561 a b)) (p54555 a b)) rfl
theorem p57325 : (c7380 a b) = (c9378 a b) := tc_col_i a b (p57324 a b) (p51485 a b) rfl
theorem p57326 : (c9378 a b) = (c7380 a b) := tc_sym (p57325 a b)
theorem p57327 : (c7380 a b) = (c9378 a b) := tc_sym (p57326 a b)
theorem p57328 : (c7380 a b) * TCGen.eval a b TCGen.a = (c9379 a b) := tc_cong a b (p57327 a b) (p51484 a b) rfl
theorem p57330 : (c7380 a b) = (c9378 a b) := tc_sym (p57326 a b)
theorem p57331 : (c7379 a b) = (c9377 a b) := tc_col a b (p57330 a b) (p32634 a b) (p51483 a b)
theorem p57332 : (c9377 a b) = (c7379 a b) := tc_sym (p57331 a b)
theorem p57333 : (c7379 a b) = (c9377 a b) := tc_sym (p57332 a b)
theorem p57334 : (c7379 a b) * TCGen.eval a b TCGen.a = (c9376 a b) := tc_cong a b (p57333 a b) (p51481 a b) rfl
theorem p57336 : (c9891 a b) * TCGen.eval a b TCGen.b = (c5408 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c669 a b)) (p14675 a b)) (p53949 a b)) (p51027 a b)) (p57305 a b)) (p57316 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c669 a b)) (p14553 a b)) (p2187 a b)) (p20753 a b)) (p20755 a b)) (p36148 a b)) (p36150 a b)) rfl
theorem p57337 : (c5408 a b) * TCGen.eval a b TCGen.B = (c9891 a b) := tc_inv a b (p57336 a b)
theorem p57338 : (c9890 a b) * TCGen.eval a b TCGen.b = (c9893 a b) := rfl
theorem p57339 : (c9893 a b) * TCGen.eval a b TCGen.B = (c9890 a b) := tc_inv a b (p57338 a b)
theorem p57340 : (c9893 a b) * TCGen.eval a b TCGen.A = (c9894 a b) := rfl
theorem p57341 : (c9894 a b) * TCGen.eval a b TCGen.a = (c9893 a b) := tc_inv a b (p57340 a b)
theorem p57342 : (c9893 a b) * TCGen.eval a b TCGen.a = (c9281 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c669 a b)) (p14675 a b)) (p53949 a b)) (p51027 a b)) (p57282 a b)) (p57281 a b)) (p57305 a b)) (p57338 a b)) (p57340 a b)) (p57341 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c669 a b)) (p14675 a b)) (p51797 a b)) (p27667 a b)) (p53963 a b)) (p53962 a b)) (p51787 a b)) rfl
theorem p57343 : (c9281 a b) * TCGen.eval a b TCGen.A = (c9893 a b) := tc_inv a b (p57342 a b)
theorem p57344 : (c9892 a b) * TCGen.eval a b TCGen.B = (c9895 a b) := rfl
theorem p57345 : (c9895 a b) * TCGen.eval a b TCGen.b = (c9892 a b) := tc_inv a b (p57344 a b)
theorem p57346 : (c9895 a b) * TCGen.eval a b TCGen.A = (c9896 a b) := rfl
theorem p57347 : (c9896 a b) * TCGen.eval a b TCGen.a = (c9895 a b) := tc_inv a b (p57346 a b)
theorem p57348 : (c9896 a b) * TCGen.eval a b TCGen.a = (c9821 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c669 a b)) (p14675 a b)) (p53949 a b)) (p50290 a b)) (p50288 a b)) (p50287 a b)) (p57320 a b)) (p57344 a b)) (p57346 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c669 a b)) (p14675 a b)) (p14677 a b)) (p39682 a b)) (p56467 a b)) (p56466 a b)) (p50596 a b)) (p56417 a b)) rfl
theorem p57349 : (c9895 a b) = (c9821 a b) := tc_col a b rfl (p57347 a b) (p57348 a b)
theorem p57350 : (c9821 a b) = (c9895 a b) := tc_sym (p57349 a b)
theorem p57351 : (c9895 a b) = (c9821 a b) := tc_sym (p57350 a b)
theorem p57352 : (c9821 a b) = (c9895 a b) := tc_sym (p57351 a b)
theorem p57353 : (c9821 a b) * TCGen.eval a b TCGen.A = (c9896 a b) := tc_cong a b (p57352 a b) (p57346 a b) rfl
theorem p57354 : (c9896 a b) * TCGen.eval a b TCGen.a = (c9821 a b) := tc_inv a b (p57353 a b)
theorem p57355 : (c9821 a b) = (c9895 a b) := tc_sym (p57351 a b)
theorem p57356 : (c9822 a b) = (c9892 a b) := tc_col a b (p57355 a b) (p56421 a b) (p57345 a b)
theorem p57357 : (c9892 a b) = (c9822 a b) := tc_sym (p57356 a b)
theorem p57358 : (c9822 a b) = (c9892 a b) := tc_sym (p57357 a b)
theorem p57359 : (c9822 a b) * TCGen.eval a b TCGen.a = (c9323 a b) := tc_cong a b (p57358 a b) (p57322 a b) rfl
theorem p57360 : (c9323 a b) * TCGen.eval a b TCGen.A = (c9822 a b) := tc_inv a b (p57359 a b)
theorem p57361 : (c9822 a b) = (c9892 a b) := tc_sym (p57357 a b)
theorem p57362 : (c9822 a b) * TCGen.eval a b TCGen.A = (c9241 a b) := tc_cong a b (p57361 a b) (p57321 a b) rfl
theorem p57363 : (c9241 a b) * TCGen.eval a b TCGen.a = (c9822 a b) := tc_inv a b (p57362 a b)
theorem p57364 : (c7331 a b) * TCGen.eval a b TCGen.B = (c3829 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c669 a b)) (p14675 a b)) (p14677 a b)) (p39682 a b)) (p50716 a b)) (p10819 a b)) (p10821 a b)) (p10823 a b)) (p39663 a b)) (p36524 a b)) (p32224 a b)) (p32226 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c669 a b)) (p2009 a b)) (p19700 a b)) (p39082 a b)) (p12654 a b)) rfl
theorem p57365 : (c7331 a b) = (c8014 a b) := tc_col_i a b (p57364 a b) (p39860 a b) rfl
theorem p57366 : (c8014 a b) = (c7331 a b) := tc_sym (p57365 a b)
theorem p57367 : (c7331 a b) = (c8014 a b) := tc_sym (p57366 a b)
theorem p57368 : (c7329 a b) = (c8013 a b) := tc_col a b (p57367 a b) (p32119 a b) (p39858 a b)
theorem p57369 : (c8013 a b) = (c7329 a b) := tc_sym (p57368 a b)
theorem p57370 : (c7331 a b) = (c8014 a b) := tc_sym (p57366 a b)
theorem p57371 : (c7319 a b) = (c9855 a b) := tc_col a b (p57370 a b) (p32133 a b) (p56666 a b)
theorem p57372 : (c9855 a b) = (c7319 a b) := tc_sym (p57371 a b)
theorem p57373 : (c7331 a b) = (c8014 a b) := tc_sym (p57366 a b)
theorem p57374 : (c7331 a b) * TCGen.eval a b TCGen.B = (c3829 a b) := tc_cong a b (p57373 a b) (p39859 a b) rfl
theorem p57375 : (c3829 a b) * TCGen.eval a b TCGen.b = (c7331 a b) := tc_inv a b (p57374 a b)
theorem p57376 : (c7329 a b) = (c8013 a b) := tc_sym (p57369 a b)
theorem p57377 : (c7329 a b) * TCGen.eval a b TCGen.b = (c5414 a b) := tc_cong a b (p57376 a b) (p39856 a b) rfl
theorem p57378 : (c5414 a b) * TCGen.eval a b TCGen.B = (c7329 a b) := tc_inv a b (p57377 a b)
theorem p57379 : (c7319 a b) = (c9855 a b) := tc_sym (p57372 a b)
theorem p57380 : (c7309 a b) = (c9854 a b) := tc_col a b (p57379 a b) (p50278 a b) (p56664 a b)
theorem p57381 : (c9854 a b) = (c7309 a b) := tc_sym (p57380 a b)
theorem p57382 : (c7309 a b) = (c9854 a b) := tc_sym (p57381 a b)
theorem p57383 : (c9664 a b) = (c9233 a b) := tc_col a b (p57382 a b) (p54336 a b) (p56662 a b)
theorem p57384 : (c9233 a b) = (c9664 a b) := tc_sym (p57383 a b)
theorem p57385 : (c9664 a b) = (c9233 a b) := tc_sym (p57384 a b)
theorem p57386 : (c9233 a b) = (c9664 a b) := tc_sym (p57385 a b)
theorem p57387 : (c9233 a b) * TCGen.eval a b TCGen.A = (c8496 a b) := tc_cong a b (p57386 a b) (p54338 a b) rfl
theorem p57388 : (c8496 a b) * TCGen.eval a b TCGen.a = (c9233 a b) := tc_inv a b (p57387 a b)
theorem p57389 : (c9233 a b) = (c9664 a b) := tc_sym (p57385 a b)
theorem p57390 : (c9233 a b) * TCGen.eval a b TCGen.B = (c7309 a b) := tc_cong a b (p57389 a b) (p54337 a b) rfl
theorem p57391 : (c7309 a b) * TCGen.eval a b TCGen.b = (c9233 a b) := tc_inv a b (p57390 a b)
theorem p57392 : (c8422 a b) * TCGen.eval a b TCGen.b = (c9897 a b) := rfl
theorem p57393 : (c9897 a b) * TCGen.eval a b TCGen.B = (c8422 a b) := tc_inv a b (p57392 a b)
theorem p57394 : (c9897 a b) * TCGen.eval a b TCGen.a = (c9327 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c670 a b)) (p14912 a b)) (p21936 a b)) (p15689 a b)) (p15427 a b)) (p43436 a b)) (p57392 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c670 a b)) (p14547 a b)) (p2006 a b)) (p21807 a b)) (p50899 a b)) (p50984 a b)) rfl
theorem p57395 : (c9327 a b) * TCGen.eval a b TCGen.A = (c9897 a b) := tc_inv a b (p57394 a b)
theorem p57396 : (c4566 a b) * TCGen.eval a b TCGen.B = (c9897 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c670 a b)) (p14912 a b)) (p14910 a b)) (p39616 a b)) (p15427 a b)) (p15589 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c670 a b)) (p2012 a b)) (p2003 a b)) (p21807 a b)) (p54416 a b)) (p54412 a b)) (p57395 a b)) rfl
theorem p57397 : (c9897 a b) * TCGen.eval a b TCGen.b = (c4566 a b) := tc_inv a b (p57396 a b)
theorem p57398 : (c9878 a b) * TCGen.eval a b TCGen.a = (c9898 a b) := rfl
theorem p57399 : (c9898 a b) * TCGen.eval a b TCGen.A = (c9878 a b) := tc_inv a b (p57398 a b)
theorem p57400 : (c9898 a b) * TCGen.eval a b TCGen.a = (c9899 a b) := rfl
theorem p57401 : (c9899 a b) * TCGen.eval a b TCGen.A = (c9898 a b) := tc_inv a b (p57400 a b)
theorem p57406 : (c9877 a b) * TCGen.eval a b TCGen.A = (c9901 a b) := rfl
theorem p57407 : (c9901 a b) * TCGen.eval a b TCGen.a = (c9877 a b) := tc_inv a b (p57406 a b)
theorem p57408 : (c9877 a b) * TCGen.eval a b TCGen.a = (c9902 a b) := rfl
theorem p57409 : (c9902 a b) * TCGen.eval a b TCGen.A = (c9877 a b) := tc_inv a b (p57408 a b)
theorem p57410 : (c9902 a b) * TCGen.eval a b TCGen.B = (c4585 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c670 a b)) (p14912 a b)) (p39626 a b)) (p54390 a b)) (p54388 a b)) (p54387 a b)) (p57125 a b)) (p57133 a b)) (p57406 a b)) (p57407 a b)) (p57408 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c670 a b)) (p14912 a b)) (p21936 a b)) (p15690 a b)) (p48343 a b)) (p48342 a b)) rfl
theorem p57411 : (c4585 a b) * TCGen.eval a b TCGen.b = (c9902 a b) := tc_inv a b (p57410 a b)
theorem p57412 : (c9899 a b) * TCGen.eval a b TCGen.B = (c9903 a b) := rfl
theorem p57413 : (c9903 a b) * TCGen.eval a b TCGen.b = (c9899 a b) := tc_inv a b (p57412 a b)
theorem p57414 : (c9903 a b) * TCGen.eval a b TCGen.B = (c9837 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c670 a b)) (p14912 a b)) (p39626 a b)) (p54390 a b)) (p57159 a b)) (p57398 a b)) (p57400 a b)) (p57412 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c670 a b)) (p2012 a b)) (p2003 a b)) (p21807 a b)) (p53446 a b)) (p54403 a b)) (p27228 a b)) (p42926 a b)) (p57260 a b)) rfl
theorem p57415 : (c9837 a b) * TCGen.eval a b TCGen.b = (c9903 a b) := tc_inv a b (p57414 a b)
theorem p57416 : (c9902 a b) * TCGen.eval a b TCGen.a = (c8731 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c670 a b)) (p14912 a b)) (p21936 a b)) (p15690 a b)) (p57411 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c670 a b)) (p14547 a b)) (p2007 a b)) (p14553 a b)) (p2187 a b)) (p14564 a b)) (p14567 a b)) (p4734 a b)) (p45457 a b)) (p45543 a b)) (p45545 a b)) (p46079 a b)) rfl
theorem p57417 : (c8731 a b) * TCGen.eval a b TCGen.A = (c9902 a b) := tc_inv a b (p57416 a b)
theorem p57418 : (c4585 a b) * TCGen.eval a b TCGen.B = (c4969 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c670 a b)) (p14912 a b)) (p21936 a b)) (p15690 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c670 a b)) (p2012 a b)) (p1864 a b)) (p2001 a b)) (p53401 a b)) (p54770 a b)) (p19986 a b)) (p10628 a b)) (p10626 a b)) (p10624 a b)) (p19956 a b)) (p51940 a b)) (p16989 a b)) rfl
theorem p57419 : (c4969 a b) * TCGen.eval a b TCGen.b = (c4585 a b) := tc_inv a b (p57418 a b)
theorem p57420 : (c847 a b) * TCGen.eval a b TCGen.a = (c5408 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c673 a b)) (p2339 a b)) (p19340 a b)) (p20755 a b)) (p2487 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c673 a b)) (p14552 a b)) (p2008 a b)) (p39679 a b)) (p51027 a b)) (p57282 a b)) (p57319 a b)) (p57336 a b)) rfl
theorem p57421 : (c5408 a b) * TCGen.eval a b TCGen.A = (c847 a b) := tc_inv a b (p57420 a b)
theorem p57422 : (c9325 a b) * TCGen.eval a b TCGen.a = (c2250 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c673 a b)) (p2339 a b)) (p19340 a b)) (p36096 a b)) (p9885 a b)) (p42588 a b)) (p32212 a b)) (p50983 a b)) (p50981 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c673 a b)) (p2019 a b)) (p1436 a b)) (p1434 a b)) (p19706 a b)) (p43465 a b)) (p7132 a b)) (p7130 a b)) rfl
theorem p57424 : (c7269 a b) * TCGen.eval a b TCGen.a = (c9904 a b) := rfl
theorem p57425 : (c9904 a b) * TCGen.eval a b TCGen.A = (c7269 a b) := tc_inv a b (p57424 a b)
theorem p57426 : (c9904 a b) * TCGen.eval a b TCGen.B = (c9730 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c673 a b)) (p2339 a b)) (p36047 a b)) (p4027 a b)) (p34179 a b)) (p4362 a b)) (p31564 a b)) (p57424 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c673 a b)) (p14552 a b)) (p2008 a b)) (p2006 a b)) (p21807 a b)) (p54416 a b)) (p54409 a b)) (p54473 a b)) (p55136 a b)) rfl
theorem p57428 : (c7953 a b) * TCGen.eval a b TCGen.a = (c9905 a b) := rfl
theorem p57429 : (c9905 a b) * TCGen.eval a b TCGen.A = (c7953 a b) := tc_inv a b (p57428 a b)
theorem p57430 : (c9905 a b) * TCGen.eval a b TCGen.b = (c7361 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c673 a b)) (p2339 a b)) (p36047 a b)) (p36109 a b)) (p39554 a b)) (p57428 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c673 a b)) (p14552 a b)) (p14675 a b)) (p51797 a b)) (p27667 a b)) (p38490 a b)) (p27606 a b)) (p51753 a b)) (p4371 a b)) (p28429 a b)) (p36524 a b)) rfl
theorem p57431 : (c7361 a b) * TCGen.eval a b TCGen.B = (c9905 a b) := tc_inv a b (p57430 a b)
theorem p57432 : (c4738 a b) * TCGen.eval a b TCGen.B = (c9902 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c680 a b)) (p2312 a b)) (p2310 a b)) (p16919 a b)) (p16295 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c680 a b)) (p2050 a b)) (p19221 a b)) (p39607 a b)) (p14909 a b)) (p21936 a b)) (p15690 a b)) (p57411 a b)) rfl
theorem p57433 : (c9902 a b) * TCGen.eval a b TCGen.b = (c4738 a b) := tc_inv a b (p57432 a b)
theorem p57434 : (c9415 a b) * TCGen.eval a b TCGen.b = (c9906 a b) := rfl
theorem p57435 : (c9906 a b) * TCGen.eval a b TCGen.B = (c9415 a b) := tc_inv a b (p57434 a b)
theorem p57436 : (c9906 a b) * TCGen.eval a b TCGen.a = (c9907 a b) := rfl
theorem p57437 : (c9907 a b) * TCGen.eval a b TCGen.A = (c9906 a b) := tc_inv a b (p57436 a b)
theorem p57438 : (c9907 a b) * TCGen.eval a b TCGen.B = (c9864 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c680 a b)) (p2312 a b)) (p12954 a b)) (p12956 a b)) (p51724 a b)) (p51722 a b)) (p57434 a b)) (p57436 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c680 a b)) (p2050 a b)) (p13710 a b)) (p1757 a b)) (p13755 a b)) (p6334 a b)) (p6336 a b)) (p25392 a b)) (p56749 a b)) rfl
theorem p57439 : (c9864 a b) * TCGen.eval a b TCGen.b = (c9907 a b) := tc_inv a b (p57438 a b)
theorem p57440 : (c8553 a b) * TCGen.eval a b TCGen.A = (c9908 a b) := rfl
theorem p57441 : (c9908 a b) * TCGen.eval a b TCGen.a = (c8553 a b) := tc_inv a b (p57440 a b)
theorem p57442 : (c9908 a b) * TCGen.eval a b TCGen.b = (c9454 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c680 a b)) (p2312 a b)) (p12954 a b)) (p16092 a b)) (p30346 a b)) (p16437 a b)) (p44892 a b)) (p57440 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c680 a b)) (p19261 a b)) (p4716 a b)) (p19303 a b)) (p25314 a b)) (p14339 a b)) (p22902 a b)) (p57013 a b)) (p57009 a b)) rfl
theorem p57443 : (c9454 a b) * TCGen.eval a b TCGen.B = (c9908 a b) := tc_inv a b (p57442 a b)
theorem p57444 : (c9416 a b) * TCGen.eval a b TCGen.B = (c9909 a b) := rfl
theorem p57445 : (c9909 a b) * TCGen.eval a b TCGen.b = (c9416 a b) := tc_inv a b (p57444 a b)
theorem p57446 : (c9909 a b) * TCGen.eval a b TCGen.B = (c4732 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c680 a b)) (p2312 a b)) (p2310 a b)) (p16919 a b)) (p16294 a b)) (p12956 a b)) (p51724 a b)) (p57444 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c680 a b)) (p2050 a b)) (p19221 a b)) (p4714 a b)) (p22616 a b)) (p22109 a b)) (p11442 a b)) (p22690 a b)) (p16278 a b)) rfl
theorem p57447 : (c4732 a b) * TCGen.eval a b TCGen.b = (c9909 a b) := tc_inv a b (p57446 a b)
theorem p57448 : (c5363 a b) * TCGen.eval a b TCGen.a = (c7989 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c683 a b)) (p2053 a b)) (p18674 a b)) (p4941 a b)) (p2724 a b)) (p20228 a b)) (p2937 a b)) (p2898 a b)) (p15582 a b)) (p20612 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c683 a b)) (p13048 a b)) (p36891 a b)) (p10639 a b)) (p43745 a b)) (p44077 a b)) (p50401 a b)) rfl
theorem p57449 : (c7989 a b) * TCGen.eval a b TCGen.A = (c5363 a b) := tc_inv a b (p57448 a b)
theorem p57450 : (c5756 a b) * TCGen.eval a b TCGen.a = (c8041 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c683 a b)) (p2053 a b)) (p2055 a b)) (p13121 a b)) (p37715 a b)) (p23104 a b)) (p23106 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c683 a b)) (p6952 a b)) (p36800 a b)) (p8157 a b)) (p19768 a b)) (p3441 a b)) (p19786 a b)) (p48084 a b)) (p40091 a b)) (p40097 a b)) rfl
theorem p57451 : (c8041 a b) * TCGen.eval a b TCGen.A = (c5756 a b) := tc_inv a b (p57450 a b)
theorem p57452 : (c7126 a b) * TCGen.eval a b TCGen.A = (c9910 a b) := rfl
theorem p57454 : (c9910 a b) * TCGen.eval a b TCGen.b = (c6738 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c683 a b)) (p2053 a b)) (p2055 a b)) (p18695 a b)) (p38700 a b)) (p54156 a b)) (p29659 a b)) (p57452 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c683 a b)) (p13048 a b)) (p13050 a b)) (p26414 a b)) (p26750 a b)) (p26758 a b)) (p26542 a b)) (p27210 a b)) (p27212 a b)) rfl
theorem p57456 : (c5754 a b) * TCGen.eval a b TCGen.B = (c9911 a b) := rfl
theorem p57457 : (c9911 a b) * TCGen.eval a b TCGen.b = (c5754 a b) := tc_inv a b (p57456 a b)
theorem p57458 : (c9911 a b) * TCGen.eval a b TCGen.B = (c7176 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c683 a b)) (p2053 a b)) (p4944 a b)) (p45180 a b)) (p2058 a b)) (p13121 a b)) (p37715 a b)) (p57456 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c683 a b)) (p6952 a b)) (p36894 a b)) (p36890 a b)) (p21412 a b)) (p11501 a b)) (p26955 a b)) (p14827 a b)) (p30465 a b)) rfl
theorem p57459 : (c7176 a b) * TCGen.eval a b TCGen.b = (c9911 a b) := tc_inv a b (p57458 a b)
theorem p57460 : (c2235 a b) * TCGen.eval a b TCGen.b = (c9912 a b) := rfl
theorem p57461 : (c9912 a b) * TCGen.eval a b TCGen.B = (c2235 a b) := tc_inv a b (p57460 a b)
theorem p57462 : (c9912 a b) * TCGen.eval a b TCGen.a = (c9658 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c684 a b)) (p18674 a b)) (p4941 a b)) (p20355 a b)) (p3096 a b)) (p7791 a b)) (p3040 a b)) (p3299 a b)) (p41130 a b)) (p7083 a b)) (p57460 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c684 a b)) (p2055 a b)) (p18695 a b)) (p37626 a b)) (p37906 a b)) (p54319 a b)) rfl
theorem p57463 : (c9658 a b) * TCGen.eval a b TCGen.A = (c9912 a b) := tc_inv a b (p57462 a b)
theorem p57464 : (c8580 a b) * TCGen.eval a b TCGen.B = (c9374 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c684 a b)) (p18674 a b)) (p2720 a b)) (p2718 a b)) (p2723 a b)) (p20355 a b)) (p3096 a b)) (p20029 a b)) (p21162 a b)) (p52584 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c684 a b)) (p2055 a b)) (p2057 a b)) (p45179 a b)) (p18701 a b)) (p43397 a b)) (p51499 a b)) rfl
theorem p57465 : (c9374 a b) * TCGen.eval a b TCGen.b = (c8580 a b) := tc_inv a b (p57464 a b)
theorem p57466 : (c5761 a b) * TCGen.eval a b TCGen.a = (c8621 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c685 a b)) (p13121 a b)) (p37715 a b)) (p23104 a b)) (p31503 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c685 a b)) (p2057 a b)) (p45176 a b)) (p45170 a b)) rfl
theorem p57467 : (c5761 a b) = (c8653 a b) := tc_col_i a b (p57466 a b) (p45155 a b) rfl
theorem p57468 : (c8653 a b) = (c5761 a b) := tc_sym (p57467 a b)
theorem p57469 : (c5761 a b) = (c8653 a b) := tc_sym (p57468 a b)
theorem p57470 : (c5761 a b) * TCGen.eval a b TCGen.a = (c8621 a b) := tc_cong a b (p57469 a b) (p45156 a b) rfl
theorem p57471 : (c8621 a b) * TCGen.eval a b TCGen.A = (c5761 a b) := tc_inv a b (p57470 a b)
theorem p57472 : (c9911 a b) * TCGen.eval a b TCGen.A = (c9913 a b) := rfl
theorem p57473 : (c9913 a b) * TCGen.eval a b TCGen.a = (c9911 a b) := tc_inv a b (p57472 a b)
theorem p57475 : (c9911 a b) * TCGen.eval a b TCGen.a = (c9914 a b) := rfl
theorem p57476 : (c9914 a b) * TCGen.eval a b TCGen.A = (c9911 a b) := tc_inv a b (p57475 a b)
theorem p57477 : (c9914 a b) * TCGen.eval a b TCGen.b = (c9915 a b) := rfl
theorem p57478 : (c9915 a b) * TCGen.eval a b TCGen.B = (c9914 a b) := tc_inv a b (p57477 a b)
theorem p57479 : (c9915 a b) * TCGen.eval a b TCGen.b = (c9372 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c685 a b)) (p13121 a b)) (p30460 a b)) (p57459 a b)) (p57475 a b)) (p57477 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c685 a b)) (p2056 a b)) (p4944 a b)) (p18701 a b)) (p44945 a b)) (p57464 a b)) (p51457 a b)) rfl
theorem p57480 : (c9372 a b) * TCGen.eval a b TCGen.B = (c9915 a b) := tc_inv a b (p57479 a b)
theorem p57481 : (c9914 a b) * TCGen.eval a b TCGen.B = (c2181 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c685 a b)) (p13121 a b)) (p37715 a b)) (p57456 a b)) (p57475 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c685 a b)) (p2057 a b)) (p45179 a b)) (p18701 a b)) (p43397 a b)) (p51499 a b)) (p51457 a b)) (p51453 a b)) rfl
theorem p57482 : (c2181 a b) * TCGen.eval a b TCGen.b = (c9914 a b) := tc_inv a b (p57481 a b)
theorem p57483 : (c7906 a b) * TCGen.eval a b TCGen.a = (c9916 a b) := rfl
theorem p57484 : (c9916 a b) * TCGen.eval a b TCGen.A = (c7906 a b) := tc_inv a b (p57483 a b)
theorem p57485 : (c9916 a b) * TCGen.eval a b TCGen.B = (c9917 a b) := rfl
theorem p57486 : (c9917 a b) * TCGen.eval a b TCGen.b = (c9916 a b) := tc_inv a b (p57485 a b)
theorem p57487 : (c9917 a b) * TCGen.eval a b TCGen.a = (c9918 a b) := rfl
theorem p57488 : (c9918 a b) * TCGen.eval a b TCGen.A = (c9917 a b) := tc_inv a b (p57487 a b)
theorem p57489 : (c9918 a b) * TCGen.eval a b TCGen.a = (c9919 a b) := rfl
theorem p57490 : (c9919 a b) * TCGen.eval a b TCGen.A = (c9918 a b) := tc_inv a b (p57489 a b)
theorem p57491 : (c9919 a b) * TCGen.eval a b TCGen.a = (c9359 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c685 a b)) (p13121 a b)) (p13123 a b)) (p13595 a b)) (p37626 a b)) (p37628 a b)) (p37784 a b)) (p57483 a b)) (p57485 a b)) (p57487 a b)) (p57489 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c685 a b)) (p2057 a b)) (p45176 a b)) (p45186 a b)) (p2062 a b)) (p51389 a b)) rfl
theorem p57492 : (c9359 a b) * TCGen.eval a b TCGen.A = (c9919 a b) := tc_inv a b (p57491 a b)
theorem p57493 : (c8188 a b) * TCGen.eval a b TCGen.a = (c4651 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c685 a b)) (p13121 a b)) (p13123 a b)) (p13125 a b)) (p16751 a b)) (p16755 a b)) (p17013 a b)) (p37790 a b)) (p41831 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c685 a b)) (p2056 a b)) (p4944 a b)) (p18701 a b)) (p41331 a b)) (p36896 a b)) (p17567 a b)) (p16070 a b)) rfl
theorem p57494 : (c8188 a b) = (c8185 a b) := tc_col_i a b (p57493 a b) (p41793 a b) rfl
theorem p57495 : (c8185 a b) = (c8188 a b) := tc_sym (p57494 a b)
theorem p57496 : (c8188 a b) = (c8185 a b) := tc_sym (p57495 a b)
theorem p57497 : (c8185 a b) = (c8188 a b) := tc_sym (p57496 a b)
theorem p57498 : (c8185 a b) * TCGen.eval a b TCGen.A = (c8187 a b) := tc_cong a b (p57497 a b) (p41829 a b) rfl
theorem p57499 : (c8187 a b) * TCGen.eval a b TCGen.a = (c8185 a b) := tc_inv a b (p57498 a b)
theorem p57500 : (c8185 a b) = (c8188 a b) := tc_sym (p57496 a b)
theorem p57501 : (c8184 a b) = (c4979 a b) := tc_col a b (p57500 a b) (p41791 a b) (p48334 a b)
theorem p57502 : (c4979 a b) = (c8184 a b) := tc_sym (p57501 a b)
theorem p57503 : (c8184 a b) = (c4979 a b) := tc_sym (p57502 a b)
theorem p57504 : (c8185 a b) = (c8188 a b) := tc_sym (p57496 a b)
theorem p57505 : (c8185 a b) * TCGen.eval a b TCGen.B = (c7908 a b) := tc_cong a b (p57504 a b) (p41830 a b) rfl
theorem p57506 : (c7908 a b) * TCGen.eval a b TCGen.b = (c8185 a b) := tc_inv a b (p57505 a b)
theorem p57507 : (c4979 a b) = (c8184 a b) := tc_sym (p57503 a b)
theorem p57508 : (c4482 a b) = (c8183 a b) := tc_col a b (p57507 a b) (p49314 a b) (p41789 a b)
theorem p57509 : (c8183 a b) = (c4482 a b) := tc_sym (p57508 a b)
theorem p57510 : (c4979 a b) = (c8184 a b) := tc_sym (p57503 a b)
theorem p57511 : (c4979 a b) * TCGen.eval a b TCGen.B = (c8185 a b) := tc_cong a b (p57510 a b) (p41790 a b) rfl
theorem p57512 : (c8185 a b) * TCGen.eval a b TCGen.b = (c4979 a b) := tc_inv a b (p57511 a b)
theorem p57513 : (c4482 a b) = (c8183 a b) := tc_sym (p57509 a b)
theorem p57514 : (c4483 a b) = (c8182 a b) := tc_col a b (p57513 a b) (p15286 a b) (p41787 a b)
theorem p57515 : (c8182 a b) = (c4483 a b) := tc_sym (p57514 a b)
theorem p57516 : (c4483 a b) = (c8182 a b) := tc_sym (p57515 a b)
theorem p57517 : (c4067 a b) = (c3672 a b) := tc_col a b (p57516 a b) (p55290 a b) (p55397 a b)
theorem p57518 : (c3672 a b) = (c4067 a b) := tc_sym (p57517 a b)
theorem p57519 : (c4067 a b) = (c3672 a b) := tc_sym (p57518 a b)
theorem p57520 : (c3672 a b) = (c4067 a b) := tc_sym (p57519 a b)
theorem p57521 : (c3672 a b) * TCGen.eval a b TCGen.a = (c4483 a b) := tc_cong a b (p57520 a b) (p55289 a b) rfl
theorem p57522 : (c4483 a b) * TCGen.eval a b TCGen.A = (c3672 a b) := tc_inv a b (p57521 a b)
theorem p57523 : (c3672 a b) = (c4067 a b) := tc_sym (p57519 a b)
theorem p57524 : (c3672 a b) * TCGen.eval a b TCGen.A = (c6210 a b) := tc_cong a b (p57523 a b) (p53628 a b) rfl
theorem p57525 : (c6210 a b) * TCGen.eval a b TCGen.a = (c3672 a b) := tc_inv a b (p57524 a b)
theorem p57526 : (c3672 a b) = (c4067 a b) := tc_sym (p57519 a b)
theorem p57527 : (c3662 a b) = (c4068 a b) := tc_col a b (p57526 a b) (p49333 a b) (p13867 a b)
theorem p57528 : (c4068 a b) = (c3662 a b) := tc_sym (p57527 a b)
theorem p57529 : (c3672 a b) = (c4067 a b) := tc_sym (p57519 a b)
theorem p57530 : (c3664 a b) = (c4066 a b) := tc_col a b (p57529 a b) (p43313 a b) (p13866 a b)
theorem p57531 : (c4066 a b) = (c3664 a b) := tc_sym (p57530 a b)
theorem p57532 : (c3662 a b) = (c4068 a b) := tc_sym (p57528 a b)
theorem p57533 : (c3662 a b) * TCGen.eval a b TCGen.a = (c4069 a b) := tc_cong a b (p57532 a b) (p13869 a b) rfl
theorem p57534 : (c4069 a b) * TCGen.eval a b TCGen.A = (c3662 a b) := tc_inv a b (p57533 a b)
theorem p57535 : (c3662 a b) = (c4068 a b) := tc_sym (p57528 a b)
theorem p57536 : (c3663 a b) = (c4072 a b) := tc_col a b (p57535 a b) (p12176 a b) (p49335 a b)
theorem p57537 : (c4072 a b) = (c3663 a b) := tc_sym (p57536 a b)
theorem p57538 : (c3664 a b) = (c4066 a b) := tc_sym (p57531 a b)
theorem p57539 : (c3664 a b) * TCGen.eval a b TCGen.A = (c4065 a b) := tc_cong a b (p57538 a b) (p13864 a b) rfl
theorem p57540 : (c4065 a b) * TCGen.eval a b TCGen.a = (c3664 a b) := tc_inv a b (p57539 a b)
theorem p57541 : (c3663 a b) = (c4072 a b) := tc_sym (p57537 a b)
theorem p57542 : (c3663 a b) * TCGen.eval a b TCGen.a = (c8749 a b) := tc_cong a b (p57541 a b) (p55286 a b) rfl
theorem p57543 : (c8749 a b) * TCGen.eval a b TCGen.A = (c3663 a b) := tc_inv a b (p57542 a b)
theorem p57544 : (c3663 a b) = (c4072 a b) := tc_sym (p57537 a b)
theorem p57545 : (c3663 a b) * TCGen.eval a b TCGen.A = (c8666 a b) := tc_cong a b (p57544 a b) (p55349 a b) rfl
theorem p57546 : (c8666 a b) * TCGen.eval a b TCGen.a = (c3663 a b) := tc_inv a b (p57545 a b)
theorem p57547 : (c5755 a b) * TCGen.eval a b TCGen.a = (c9920 a b) := rfl
theorem p57548 : (c9920 a b) * TCGen.eval a b TCGen.A = (c5755 a b) := tc_inv a b (p57547 a b)
theorem p57550 : (c9359 a b) * TCGen.eval a b TCGen.a = (c9657 a b) := tc_ded a b [TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_nil a b (c686 a b)) (p2059 a b)) (p51389 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c686 a b)) (p2058 a b)) (p18695 a b)) (p37626 a b)) (p37906 a b)) (p54315 a b)) rfl
theorem p57551 : (c9657 a b) * TCGen.eval a b TCGen.A = (c9359 a b) := tc_inv a b (p57550 a b)
theorem p57552 : (c8654 a b) * TCGen.eval a b TCGen.a = (c9921 a b) := rfl
theorem p57554 : (c9921 a b) * TCGen.eval a b TCGen.a = (c5801 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c686 a b)) (p2059 a b)) (p2061 a b)) (p45185 a b)) (p45170 a b)) (p45193 a b)) (p57552 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c686 a b)) (p2058 a b)) (p18695 a b)) (p13596 a b)) (p13124 a b)) (p37715 a b)) (p23103 a b)) (p31498 a b)) (p23242 a b)) (p23240 a b)) rfl
theorem p57556 : (c9621 a b) * TCGen.eval a b TCGen.B = (c9919 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c686 a b)) (p2059 a b)) (p2061 a b)) (p45188 a b)) (p2207 a b)) (p2206 a b)) (p20655 a b)) (p53970 a b)) (p55613 a b)) (p55614 a b)) (p53972 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c686 a b)) (p2059 a b)) (p51389 a b)) (p57492 a b)) (p57490 a b)) (p57489 a b)) rfl
theorem p57557 : (c9919 a b) * TCGen.eval a b TCGen.b = (c9621 a b) := tc_inv a b (p57556 a b)
theorem p57558 : (c9621 a b) * TCGen.eval a b TCGen.a = (c9922 a b) := rfl
theorem p57559 : (c9922 a b) * TCGen.eval a b TCGen.A = (c9621 a b) := tc_inv a b (p57558 a b)
theorem p57560 : (c9922 a b) * TCGen.eval a b TCGen.b = (c9923 a b) := rfl
theorem p57561 : (c9923 a b) * TCGen.eval a b TCGen.B = (c9922 a b) := tc_inv a b (p57560 a b)
theorem p57562 : (c9923 a b) * TCGen.eval a b TCGen.A = (c9924 a b) := rfl
theorem p57563 : (c9924 a b) * TCGen.eval a b TCGen.a = (c9923 a b) := tc_inv a b (p57562 a b)
theorem p57564 : (c9924 a b) * TCGen.eval a b TCGen.b = (c4962 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c686 a b)) (p2059 a b)) (p51389 a b)) (p57492 a b)) (p57557 a b)) (p57558 a b)) (p57560 a b)) (p57562 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c686 a b)) (p2058 a b)) (p13121 a b)) (p37715 a b)) (p23103 a b)) (p31140 a b)) (p16707 a b)) (p16971 a b)) (p16969 a b)) rfl
theorem p57565 : (c4962 a b) * TCGen.eval a b TCGen.B = (c9924 a b) := tc_inv a b (p57564 a b)
theorem p57566 : (c9919 a b) * TCGen.eval a b TCGen.B = (c8560 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c686 a b)) (p2059 a b)) (p51389 a b)) (p57492 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c686 a b)) (p45179 a b)) (p36899 a b)) (p5861 a b)) (p36732 a b)) (p43755 a b)) (p56274 a b)) (p51524 a b)) (p38995 a b)) (p39001 a b)) (p6008 a b)) (p41735 a b)) (p44788 a b)) rfl
theorem p57567 : (c8560 a b) * TCGen.eval a b TCGen.b = (c9919 a b) := tc_inv a b (p57566 a b)
theorem p57568 : (c9657 a b) * TCGen.eval a b TCGen.a = (c9925 a b) := rfl
theorem p57569 : (c9925 a b) * TCGen.eval a b TCGen.A = (c9657 a b) := tc_inv a b (p57568 a b)
theorem p57571 : (c9921 a b) * TCGen.eval a b TCGen.b = (c7852 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c687 a b)) (p2061 a b)) (p45185 a b)) (p45170 a b)) (p45193 a b)) (p57552 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c687 a b)) (p45191 a b)) (p50553 a b)) (p51157 a b)) (p51218 a b)) (p51216 a b)) (p37587 a b)) rfl
theorem p57573 : (c8760 a b) * TCGen.eval a b TCGen.a = (c9919 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c687 a b)) (p2061 a b)) (p45185 a b)) (p44911 a b)) (p43119 a b)) (p4590 a b)) (p45476 a b)) (p46368 a b)) (p9910 a b)) (p46447 a b)) (path_step a b (path_step a b (path_nil a b (c687 a b)) (p51389 a b)) (p57492 a b)) rfl
theorem p57574 : (c8760 a b) = (c9918 a b) := tc_col_i a b (p57573 a b) (p57490 a b) rfl
theorem p57575 : (c9918 a b) = (c8760 a b) := tc_sym (p57574 a b)
theorem p57576 : (c8760 a b) = (c9918 a b) := tc_sym (p57575 a b)
theorem p57577 : (c8760 a b) * TCGen.eval a b TCGen.a = (c9919 a b) := tc_cong a b (p57576 a b) (p57489 a b) rfl
theorem p57578 : (c9919 a b) * TCGen.eval a b TCGen.A = (c8760 a b) := tc_inv a b (p57577 a b)
theorem p57579 : (c8760 a b) = (c9918 a b) := tc_sym (p57575 a b)
theorem p57580 : (c8760 a b) * TCGen.eval a b TCGen.A = (c9917 a b) := tc_cong a b (p57579 a b) (p57488 a b) rfl
theorem p57581 : (c9917 a b) * TCGen.eval a b TCGen.a = (c8760 a b) := tc_inv a b (p57580 a b)
theorem p57582 : (c8655 a b) * TCGen.eval a b TCGen.A = (c2408 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c687 a b)) (p2061 a b)) (p45185 a b)) (p45170 a b)) (p57471 a b)) (p57470 a b)) (p45193 a b)) (p45195 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c687 a b)) (p2061 a b)) (p45188 a b)) (p2207 a b)) (p2205 a b)) (p2204 a b)) (p54042 a b)) (p6919 a b)) (p44745 a b)) rfl
theorem p57583 : (c8655 a b) = (c2189 a b) := tc_col_i a b (p57582 a b) (p44746 a b) rfl
theorem p57584 : (c2189 a b) = (c8655 a b) := tc_sym (p57583 a b)
theorem p57585 : (c8655 a b) = (c2189 a b) := tc_sym (p57584 a b)
theorem p57586 : (c2189 a b) = (c8655 a b) := tc_sym (p57585 a b)
theorem p57587 : (c2199 a b) = (c8656 a b) := tc_col a b (p57586 a b) (p22293 a b) (p45197 a b)
theorem p57588 : (c8656 a b) = (c2199 a b) := tc_sym (p57587 a b)
theorem p57589 : (c2189 a b) = (c8655 a b) := tc_sym (p57585 a b)
theorem p57590 : (c2188 a b) = (c8654 a b) := tc_col a b (p57589 a b) (p6917 a b) (p45196 a b)
theorem p57591 : (c8654 a b) = (c2188 a b) := tc_sym (p57590 a b)
theorem p57592 : (c2199 a b) = (c8656 a b) := tc_sym (p57588 a b)
theorem p57593 : (c2199 a b) * TCGen.eval a b TCGen.a = (c8646 a b) := tc_cong a b (p57592 a b) (p45696 a b) rfl
theorem p57594 : (c8646 a b) * TCGen.eval a b TCGen.A = (c2199 a b) := tc_inv a b (p57593 a b)
theorem p57598 : (c2188 a b) = (c8654 a b) := tc_sym (p57591 a b)
theorem p57599 : (c8161 a b) = (c9921 a b) := tc_col a b (p57598 a b) (p41689 a b) (p57552 a b)
theorem p57600 : (c9921 a b) = (c8161 a b) := tc_sym (p57599 a b)
theorem p57601 : (c2188 a b) = (c8654 a b) := tc_sym (p57591 a b)
theorem p57602 : (c2188 a b) * TCGen.eval a b TCGen.A = (c8621 a b) := tc_cong a b (p57601 a b) (p45194 a b) rfl
theorem p57603 : (c8621 a b) * TCGen.eval a b TCGen.a = (c2188 a b) := tc_inv a b (p57602 a b)
theorem p57604 : (c8161 a b) = (c9921 a b) := tc_sym (p57600 a b)
theorem p57605 : (c8161 a b) * TCGen.eval a b TCGen.a = (c5801 a b) := tc_cong a b (p57604 a b) (p57554 a b) rfl
theorem p57606 : (c5801 a b) * TCGen.eval a b TCGen.A = (c8161 a b) := tc_inv a b (p57605 a b)
theorem p57607 : (c8161 a b) = (c9921 a b) := tc_sym (p57600 a b)
theorem p57608 : (c8161 a b) * TCGen.eval a b TCGen.b = (c7852 a b) := tc_cong a b (p57607 a b) (p57571 a b) rfl
theorem p57609 : (c7852 a b) * TCGen.eval a b TCGen.B = (c8161 a b) := tc_inv a b (p57608 a b)
theorem p57610 : (c9339 a b) * TCGen.eval a b TCGen.b = (c9926 a b) := rfl
theorem p57611 : (c9926 a b) * TCGen.eval a b TCGen.B = (c9339 a b) := tc_inv a b (p57610 a b)
theorem p57612 : (c9926 a b) * TCGen.eval a b TCGen.A = (c9386 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c687 a b)) (p2061 a b)) (p2063 a b)) (p34259 a b)) (p4030 a b)) (p51016 a b)) (p57610 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c687 a b)) (p51389 a b)) (p57550 a b)) (p54352 a b)) (p27603 a b)) (p51790 a b)) (p34230 a b)) (p4726 a b)) (p28439 a b)) (p51523 a b)) rfl
theorem p57613 : (c9386 a b) * TCGen.eval a b TCGen.a = (c9926 a b) := tc_inv a b (p57612 a b)
theorem p57614 : (c9925 a b) * TCGen.eval a b TCGen.a = (c9927 a b) := rfl
theorem p57615 : (c9927 a b) * TCGen.eval a b TCGen.A = (c9925 a b) := tc_inv a b (p57614 a b)
theorem p57616 : (c9927 a b) * TCGen.eval a b TCGen.b = (c9928 a b) := rfl
theorem p57617 : (c9928 a b) * TCGen.eval a b TCGen.B = (c9927 a b) := tc_inv a b (p57616 a b)
theorem p57618 : (c9928 a b) * TCGen.eval a b TCGen.a = (c9929 a b) := rfl
theorem p57619 : (c9929 a b) * TCGen.eval a b TCGen.A = (c9928 a b) := tc_inv a b (p57618 a b)
theorem p57620 : (c9929 a b) * TCGen.eval a b TCGen.a = (c9758 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c688 a b)) (p45185 a b)) (p45177 a b)) (p2059 a b)) (p51389 a b)) (p57550 a b)) (p57568 a b)) (p57614 a b)) (p57616 a b)) (p57618 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c688 a b)) (p45188 a b)) (p2207 a b)) (p2205 a b)) (p20658 a b)) (p53970 a b)) (p55613 a b)) rfl
theorem p57621 : (c9758 a b) * TCGen.eval a b TCGen.A = (c9929 a b) := tc_inv a b (p57620 a b)
theorem p57622 : (c5761 a b) * TCGen.eval a b TCGen.A = (c9930 a b) := rfl
theorem p57623 : (c9930 a b) * TCGen.eval a b TCGen.a = (c5761 a b) := tc_inv a b (p57622 a b)
theorem p57625 : (c9644 a b) * TCGen.eval a b TCGen.a = (c9931 a b) := rfl
theorem p57626 : (c9931 a b) * TCGen.eval a b TCGen.A = (c9644 a b) := tc_inv a b (p57625 a b)
theorem p57627 : (c9931 a b) * TCGen.eval a b TCGen.B = (c7969 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c688 a b)) (p45185 a b)) (p45170 a b)) (p57603 a b)) (p6915 a b)) (p44733 a b)) (p54230 a b)) (p57625 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c688 a b)) (p2063 a b)) (p34259 a b)) (p4030 a b)) (p4028 a b)) (p34159 a b)) (p35676 a b)) (p35834 a b)) (p39678 a b)) rfl
theorem p57628 : (c7969 a b) * TCGen.eval a b TCGen.b = (c9931 a b) := tc_inv a b (p57627 a b)
theorem p57629 : (c9920 a b) * TCGen.eval a b TCGen.b = (c8358 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c688 a b)) (p45185 a b)) (p45170 a b)) (p57471 a b)) (p31504 a b)) (p57547 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c688 a b)) (p45188 a b)) (p20655 a b)) (p53970 a b)) (p55613 a b)) (p55615 a b)) (p51838 a b)) (p51848 a b)) (p56037 a b)) (p44079 a b)) (p42922 a b)) rfl
theorem p57630 : (c9920 a b) = (c5803 a b) := tc_col_i a b (p57629 a b) (p42924 a b) rfl
theorem p57631 : (c5803 a b) = (c9920 a b) := tc_sym (p57630 a b)
theorem p57632 : (c9920 a b) = (c5803 a b) := tc_sym (p57631 a b)
theorem p57633 : (c5803 a b) = (c9920 a b) := tc_sym (p57632 a b)
theorem p57634 : (c5802 a b) = (c5755 a b) := tc_col a b (p57633 a b) (p23242 a b) (p57548 a b)
theorem p57635 : (c5755 a b) = (c5802 a b) := tc_sym (p57634 a b)
theorem p57636 : (c5802 a b) = (c5755 a b) := tc_sym (p57635 a b)
theorem p57637 : (c5755 a b) = (c5802 a b) := tc_sym (p57636 a b)
theorem p57638 : (c5755 a b) * TCGen.eval a b TCGen.a = (c5803 a b) := tc_cong a b (p57637 a b) (p23241 a b) rfl
theorem p57639 : (c5803 a b) * TCGen.eval a b TCGen.A = (c5755 a b) := tc_inv a b (p57638 a b)
theorem p57640 : (c5755 a b) = (c5802 a b) := tc_sym (p57636 a b)
theorem p57641 : (c5756 a b) = (c5806 a b) := tc_col a b (p57640 a b) (p23106 a b) (p31506 a b)
theorem p57642 : (c5806 a b) = (c5756 a b) := tc_sym (p57641 a b)
theorem p57643 : (c5755 a b) = (c5802 a b) := tc_sym (p57636 a b)
theorem p57644 : (c5761 a b) = (c5801 a b) := tc_col a b (p57643 a b) (p31503 a b) (p23240 a b)
theorem p57645 : (c5801 a b) = (c5761 a b) := tc_sym (p57644 a b)
theorem p57646 : (c5756 a b) = (c5806 a b) := tc_sym (p57642 a b)
theorem p57647 : (c5757 a b) = (c5800 a b) := tc_col a b (p57646 a b) (p23108 a b) (p31410 a b)
theorem p57648 : (c5800 a b) = (c5757 a b) := tc_sym (p57647 a b)
theorem p57649 : (c5761 a b) = (c5801 a b) := tc_sym (p57645 a b)
theorem p57650 : (c9930 a b) = (c8161 a b) := tc_col a b (p57649 a b) (p57622 a b) (p57606 a b)
theorem p57651 : (c8161 a b) = (c9930 a b) := tc_sym (p57650 a b)
theorem p57652 : (c9930 a b) = (c8161 a b) := tc_sym (p57651 a b)
theorem p57653 : (c5757 a b) = (c5800 a b) := tc_sym (p57648 a b)
theorem p57654 : (c5757 a b) * TCGen.eval a b TCGen.A = (c5799 a b) := tc_cong a b (p57653 a b) (p23236 a b) rfl
theorem p57655 : (c5799 a b) * TCGen.eval a b TCGen.a = (c5757 a b) := tc_inv a b (p57654 a b)
theorem p57656 : (c8161 a b) = (c9930 a b) := tc_sym (p57652 a b)
theorem p57657 : (c8161 a b) * TCGen.eval a b TCGen.a = (c5761 a b) := tc_cong a b (p57656 a b) (p57623 a b) rfl
theorem p57658 : (c5761 a b) * TCGen.eval a b TCGen.A = (c8161 a b) := tc_inv a b (p57657 a b)
theorem p57659 : (c8559 a b) * TCGen.eval a b TCGen.A = (c9932 a b) := rfl
theorem p57660 : (c9932 a b) * TCGen.eval a b TCGen.a = (c8559 a b) := tc_inv a b (p57659 a b)
theorem p57661 : (c9932 a b) * TCGen.eval a b TCGen.B = (c5382 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c688 a b)) (p45185 a b)) (p45170 a b)) (p57471 a b)) (p31413 a b)) (p23110 a b)) (p35913 a b)) (p4697 a b)) (p4726 a b)) (p35988 a b)) (p44784 a b)) (p57659 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c688 a b)) (p2063 a b)) (p20659 a b)) (p20667 a b)) (p20669 a b)) rfl
theorem p57662 : (c5382 a b) * TCGen.eval a b TCGen.b = (c9932 a b) := tc_inv a b (p57661 a b)
theorem p57663 : (c7229 a b) * TCGen.eval a b TCGen.a = (c9933 a b) := rfl
theorem p57664 : (c9933 a b) * TCGen.eval a b TCGen.A = (c7229 a b) := tc_inv a b (p57663 a b)
theorem p57665 : (c9933 a b) * TCGen.eval a b TCGen.b = (c9934 a b) := rfl
theorem p57666 : (c9934 a b) * TCGen.eval a b TCGen.B = (c9933 a b) := tc_inv a b (p57665 a b)
theorem p57667 : (c9934 a b) * TCGen.eval a b TCGen.b = (c9935 a b) := rfl
theorem p57669 : (c9935 a b) * TCGen.eval a b TCGen.a = (c9336 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c689 a b)) (p20659 a b)) (p45247 a b)) (p52064 a b)) (p57663 a b)) (p57665 a b)) (p57667 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c689 a b)) (p2064 a b)) (p45188 a b)) (p2207 a b)) (p54042 a b)) (p54052 a b)) rfl
theorem p57670 : (c9336 a b) * TCGen.eval a b TCGen.A = (c9935 a b) := tc_inv a b (p57669 a b)
theorem p57671 : (c9933 a b) * TCGen.eval a b TCGen.B = (c9936 a b) := rfl
theorem p57673 : (c9936 a b) * TCGen.eval a b TCGen.B = (c9935 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c689 a b)) (p20659 a b)) (p20667 a b)) (p31216 a b)) (p57663 a b)) (p57671 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c689 a b)) (p2065 a b)) (p2092 a b)) (p2207 a b)) (p38111 a b)) (p51006 a b)) (p57670 a b)) rfl
theorem p57674 : (c9935 a b) * TCGen.eval a b TCGen.b = (c9936 a b) := tc_inv a b (p57673 a b)
theorem p57675 : (c7868 a b) * TCGen.eval a b TCGen.b = (c9937 a b) := rfl
theorem p57676 : (c9937 a b) * TCGen.eval a b TCGen.B = (c7868 a b) := tc_inv a b (p57675 a b)
theorem p57677 : (c9937 a b) * TCGen.eval a b TCGen.A = (c9938 a b) := rfl
theorem p57678 : (c9938 a b) * TCGen.eval a b TCGen.a = (c9937 a b) := tc_inv a b (p57677 a b)
theorem p57679 : (c9937 a b) * TCGen.eval a b TCGen.a = (c9389 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c689 a b)) (p20659 a b)) (p38496 a b)) (p4319 a b)) (p4317 a b)) (p4316 a b)) (p56870 a b)) (p57675 a b)) (p57677 a b)) (p57678 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c689 a b)) (p20659 a b)) (p20667 a b)) (p20669 a b)) (p53215 a b)) (p53214 a b)) (p55438 a b)) rfl
theorem p57680 : (c9389 a b) * TCGen.eval a b TCGen.A = (c9937 a b) := tc_inv a b (p57679 a b)
theorem p57681 : (c7571 a b) * TCGen.eval a b TCGen.a = (c2585 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c689 a b)) (p20659 a b)) (p38496 a b)) (p4319 a b)) (p33287 a b)) (p35039 a b)) (p15280 a b)) (p15282 a b)) (p35364 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c689 a b)) (p2064 a b)) (p45188 a b)) (p2207 a b)) (p2205 a b)) (p41973 a b)) (p55758 a b)) (p8450 a b)) rfl
theorem p57682 : (c7571 a b) = (c7778 a b) := tc_col_i a b (p57681 a b) (p49643 a b) rfl
theorem p57683 : (c7778 a b) = (c7571 a b) := tc_sym (p57682 a b)
theorem p57684 : (c7571 a b) = (c7778 a b) := tc_sym (p57683 a b)
theorem p57685 : (c7571 a b) * TCGen.eval a b TCGen.a = (c2585 a b) := tc_cong a b (p57684 a b) (p49642 a b) rfl
theorem p57686 : (c2585 a b) * TCGen.eval a b TCGen.A = (c7571 a b) := tc_inv a b (p57685 a b)
theorem p57687 : (c7571 a b) = (c7778 a b) := tc_sym (p57683 a b)
theorem p57688 : (c7571 a b) * TCGen.eval a b TCGen.A = (c7779 a b) := tc_cong a b (p57687 a b) (p37262 a b) rfl
theorem p57689 : (c7779 a b) * TCGen.eval a b TCGen.a = (c7571 a b) := tc_inv a b (p57688 a b)
theorem p57690 : (c7571 a b) = (c7778 a b) := tc_sym (p57683 a b)
theorem p57691 : (c4481 a b) = (c6039 a b) := tc_col a b (p57690 a b) (p35365 a b) (p37261 a b)
theorem p57692 : (c6039 a b) = (c4481 a b) := tc_sym (p57691 a b)
theorem p57693 : (c4481 a b) = (c6039 a b) := tc_sym (p57692 a b)
theorem p57694 : (c4482 a b) = (c6040 a b) := tc_col a b (p57693 a b) (p15284 a b) (p24206 a b)
theorem p57695 : (c6040 a b) = (c4482 a b) := tc_sym (p57694 a b)
theorem p57696 : (c4481 a b) = (c6039 a b) := tc_sym (p57692 a b)
theorem p57697 : (c4481 a b) * TCGen.eval a b TCGen.A = (c5504 a b) := tc_cong a b (p57696 a b) (p24205 a b) rfl
theorem p57698 : (c5504 a b) * TCGen.eval a b TCGen.a = (c4481 a b) := tc_inv a b (p57697 a b)
theorem p57699 : (c4481 a b) = (c6039 a b) := tc_sym (p57692 a b)
theorem p57700 : (c4480 a b) = (c6444 a b) := tc_col a b (p57699 a b) (p15283 a b) (p39420 a b)
theorem p57701 : (c6444 a b) = (c4480 a b) := tc_sym (p57700 a b)
theorem p57702 : (c4482 a b) = (c6040 a b) := tc_sym (p57695 a b)
theorem p57703 : (c6339 a b) = (c6041 a b) := tc_col a b (p57702 a b) (p49316 a b) (p24208 a b)
theorem p57704 : (c6041 a b) = (c6339 a b) := tc_sym (p57703 a b)
theorem p57705 : (c6339 a b) = (c6041 a b) := tc_sym (p57704 a b)
theorem p57709 : (c4480 a b) = (c6444 a b) := tc_sym (p57701 a b)
theorem p57710 : (c7463 a b) = (c6445 a b) := tc_col a b (p57709 a b) (p35171 a b) (p25889 a b)
theorem p57711 : (c6445 a b) = (c7463 a b) := tc_sym (p57710 a b)
theorem p57712 : (c7463 a b) = (c6445 a b) := tc_sym (p57711 a b)
theorem p57713 : (c6041 a b) = (c6339 a b) := tc_sym (p57705 a b)
theorem p57714 : (c6041 a b) * TCGen.eval a b TCGen.a = (c9739 a b) := tc_cong a b (p57713 a b) (p55321 a b) rfl
theorem p57715 : (c9739 a b) * TCGen.eval a b TCGen.A = (c6041 a b) := tc_inv a b (p57714 a b)
theorem p57716 : (c6041 a b) = (c6339 a b) := tc_sym (p57705 a b)
theorem p57717 : (c6041 a b) * TCGen.eval a b TCGen.A = (c9684 a b) := tc_cong a b (p57716 a b) (p54642 a b) rfl
theorem p57718 : (c9684 a b) * TCGen.eval a b TCGen.a = (c6041 a b) := tc_inv a b (p57717 a b)
theorem p57719 : (c6041 a b) = (c6339 a b) := tc_sym (p57705 a b)
theorem p57720 : (c6042 a b) = (c6334 a b) := tc_col a b (p57719 a b) (p24210 a b) (p53640 a b)
theorem p57721 : (c6334 a b) = (c6042 a b) := tc_sym (p57720 a b)
theorem p57722 : (c6041 a b) = (c6339 a b) := tc_sym (p57705 a b)
theorem p57723 : (c6041 a b) * TCGen.eval a b TCGen.B = (c4482 a b) := tc_cong a b (p57722 a b) (p49317 a b) rfl
theorem p57724 : (c4482 a b) * TCGen.eval a b TCGen.b = (c6041 a b) := tc_inv a b (p57723 a b)
theorem p57725 : (c4483 a b) * TCGen.eval a b TCGen.B = (c6042 a b) := tc_cong a b rfl (p55305 a b) (p57721 a b)
theorem p57726 : (c6042 a b) * TCGen.eval a b TCGen.b = (c4483 a b) := tc_inv a b (p57725 a b)
theorem p57727 : (c6445 a b) = (c7463 a b) := tc_sym (p57712 a b)
theorem p57728 : (c6445 a b) * TCGen.eval a b TCGen.A = (c4480 a b) := tc_cong a b (p57727 a b) (p35172 a b) rfl
theorem p57729 : (c4480 a b) * TCGen.eval a b TCGen.a = (c6445 a b) := tc_inv a b (p57728 a b)
theorem p57730 : (c6445 a b) = (c7463 a b) := tc_sym (p57712 a b)
theorem p57731 : (c6445 a b) * TCGen.eval a b TCGen.B = (c6206 a b) := tc_cong a b (p57730 a b) (p33027 a b) rfl
theorem p57732 : (c6206 a b) * TCGen.eval a b TCGen.b = (c6445 a b) := tc_inv a b (p57731 a b)
theorem p57733 : (c6042 a b) = (c6334 a b) := tc_sym (p57721 a b)
theorem p57734 : (c6043 a b) = (c9003 a b) := tc_col a b (p57733 a b) (p24212 a b) (p55301 a b)
theorem p57735 : (c9003 a b) = (c6043 a b) := tc_sym (p57734 a b)
theorem p57736 : (c6042 a b) = (c6334 a b) := tc_sym (p57721 a b)
theorem p57737 : (c6042 a b) * TCGen.eval a b TCGen.A = (c3223 a b) := tc_cong a b (p57736 a b) (p53633 a b) rfl
theorem p57738 : (c3223 a b) * TCGen.eval a b TCGen.a = (c6042 a b) := tc_inv a b (p57737 a b)
theorem p57739 : (c4483 a b) * TCGen.eval a b TCGen.B = (c6042 a b) := tc_inv a b (p57726 a b)
theorem p57740 : (c6043 a b) = (c9003 a b) := tc_sym (p57735 a b)
theorem p57741 : (c6852 a b) = (c9002 a b) := tc_col a b (p57740 a b) (p27523 a b) (p47925 a b)
theorem p57742 : (c9002 a b) = (c6852 a b) := tc_sym (p57741 a b)
theorem p57743 : (c6852 a b) = (c9002 a b) := tc_sym (p57742 a b)
theorem p57744 : (c6852 a b) * TCGen.eval a b TCGen.A = (c1379 a b) := tc_cong a b (p57743 a b) (p47923 a b) rfl
theorem p57745 : (c1379 a b) * TCGen.eval a b TCGen.a = (c6852 a b) := tc_inv a b (p57744 a b)
theorem p57746 : (c6852 a b) = (c9002 a b) := tc_sym (p57742 a b)
theorem p57747 : (c6852 a b) * TCGen.eval a b TCGen.B = (c9104 a b) := tc_cong a b (p57746 a b) (p48934 a b) rfl
theorem p57748 : (c9104 a b) * TCGen.eval a b TCGen.b = (c6852 a b) := tc_inv a b (p57747 a b)
theorem p57749 : (c9084 a b) * TCGen.eval a b TCGen.A = (c8910 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c691 a b)) (p2073 a b)) (p18297 a b)) (p7981 a b)) (p21878 a b)) (p21884 a b)) (p48836 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c691 a b)) (p17793 a b)) (p17789 a b)) (p5493 a b)) (p4983 a b)) (p5486 a b)) (p5495 a b)) (p5503 a b)) (p31768 a b)) (p57219 a b)) rfl
theorem p57750 : (c8910 a b) * TCGen.eval a b TCGen.a = (c9084 a b) := tc_inv a b (p57749 a b)
theorem p57751 : (c4357 a b) * TCGen.eval a b TCGen.b = (c9311 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c693 a b)) (p2113 a b)) (p2115 a b)) (p29165 a b)) (p42654 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c693 a b)) (p2075 a b)) (p2131 a b)) (p18282 a b)) (p18290 a b)) (p21817 a b)) (p50762 a b)) (p50760 a b)) rfl
theorem p57752 : (c9311 a b) * TCGen.eval a b TCGen.B = (c4357 a b) := tc_inv a b (p57751 a b)
theorem p57753 : (c9922 a b) * TCGen.eval a b TCGen.a = (c9758 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c693 a b)) (p2113 a b)) (p8564 a b)) (p17407 a b)) (p17405 a b)) (p37048 a b)) (p44785 a b)) (p57567 a b)) (p57557 a b)) (p57558 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c693 a b)) (p2075 a b)) (p2131 a b)) (p18282 a b)) (p20972 a b)) (p7313 a b)) (p56469 a b)) rfl
theorem p57754 : (c9922 a b) = (c9929 a b) := tc_col_i a b (p57753 a b) (p57621 a b) rfl
theorem p57755 : (c9929 a b) = (c9922 a b) := tc_sym (p57754 a b)
theorem p57756 : (c9922 a b) = (c9929 a b) := tc_sym (p57755 a b)
theorem p57757 : (c9922 a b) * TCGen.eval a b TCGen.a = (c9758 a b) := tc_cong a b (p57756 a b) (p57620 a b) rfl
theorem p57758 : (c9758 a b) * TCGen.eval a b TCGen.A = (c9922 a b) := tc_inv a b (p57757 a b)
theorem p57759 : (c9922 a b) = (c9929 a b) := tc_sym (p57755 a b)
theorem p57760 : (c9621 a b) = (c9928 a b) := tc_col a b (p57759 a b) (p57559 a b) (p57619 a b)
theorem p57761 : (c9928 a b) = (c9621 a b) := tc_sym (p57760 a b)
theorem p57762 : (c9621 a b) = (c9928 a b) := tc_sym (p57761 a b)
theorem p57763 : (c9919 a b) = (c9927 a b) := tc_col a b (p57762 a b) (p57556 a b) (p57617 a b)
theorem p57764 : (c9927 a b) = (c9919 a b) := tc_sym (p57763 a b)
theorem p57765 : (c9919 a b) = (c9927 a b) := tc_sym (p57764 a b)
theorem p57766 : (c8760 a b) = (c9925 a b) := tc_col a b (p57765 a b) (p57578 a b) (p57615 a b)
theorem p57767 : (c9925 a b) = (c8760 a b) := tc_sym (p57766 a b)
theorem p57768 : (c8760 a b) = (c9925 a b) := tc_sym (p57767 a b)
theorem p57769 : (c9917 a b) = (c9657 a b) := tc_col a b (p57768 a b) (p57580 a b) (p57569 a b)
theorem p57770 : (c9657 a b) = (c9917 a b) := tc_sym (p57769 a b)
theorem p57771 : (c9917 a b) = (c9657 a b) := tc_sym (p57770 a b)
theorem p57772 : (c9657 a b) = (c9917 a b) := tc_sym (p57771 a b)
theorem p57773 : (c9657 a b) * TCGen.eval a b TCGen.a = (c8760 a b) := tc_cong a b (p57772 a b) (p57581 a b) rfl
theorem p57774 : (c8760 a b) * TCGen.eval a b TCGen.A = (c9657 a b) := tc_inv a b (p57773 a b)
theorem p57775 : (c9657 a b) = (c9917 a b) := tc_sym (p57771 a b)
theorem p57776 : (c7912 a b) = (c9916 a b) := tc_col a b (p57775 a b) (p54314 a b) (p57486 a b)
theorem p57777 : (c9916 a b) = (c7912 a b) := tc_sym (p57776 a b)
theorem p57778 : (c7912 a b) = (c9916 a b) := tc_sym (p57777 a b)
theorem p57779 : (c7912 a b) * TCGen.eval a b TCGen.A = (c7906 a b) := tc_cong a b (p57778 a b) (p57484 a b) rfl
theorem p57780 : (c7906 a b) * TCGen.eval a b TCGen.a = (c7912 a b) := tc_inv a b (p57779 a b)
theorem p57781 : (c1860 a b) * TCGen.eval a b TCGen.b = (c9752 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c696 a b)) (p36899 a b)) (p5769 a b)) (p5771 a b)) (p41953 a b)) (p41954 a b)) (p5773 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c696 a b)) (p36899 a b)) (p5861 a b)) (p36732 a b)) (p55544 a b)) (p55543 a b)) (p43751 a b)) (p55524 a b)) (p55458 a b)) (p55457 a b)) rfl
theorem p57782 : (c9752 a b) * TCGen.eval a b TCGen.B = (c1860 a b) := tc_inv a b (p57781 a b)
theorem p57783 : (c6445 a b) * TCGen.eval a b TCGen.a = (c7483 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c700 a b)) (p20655 a b)) (p20657 a b)) (p2203 a b)) (p8448 a b)) (p49459 a b)) (p57689 a b)) (p55789 a b)) (p35178 a b)) (p57729 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c700 a b)) (p2091 a b)) (p2066 a b)) (p34259 a b)) (p4321 a b)) (p34264 a b)) (p38596 a b)) rfl
theorem p57784 : (c6445 a b) = (c7530 a b) := tc_col_i a b (p57783 a b) (p33283 a b) rfl
theorem p57785 : (c7530 a b) = (c6445 a b) := tc_sym (p57784 a b)
theorem p57786 : (c6445 a b) = (c7530 a b) := tc_sym (p57785 a b)
theorem p57787 : (c6445 a b) * TCGen.eval a b TCGen.a = (c7483 a b) := tc_cong a b (p57786 a b) (p33284 a b) rfl
theorem p57788 : (c7483 a b) * TCGen.eval a b TCGen.A = (c6445 a b) := tc_inv a b (p57787 a b)
theorem p57789 : (c8202 a b) * TCGen.eval a b TCGen.B = (c9939 a b) := rfl
theorem p57790 : (c9939 a b) * TCGen.eval a b TCGen.b = (c8202 a b) := tc_inv a b (p57789 a b)
theorem p57791 : (c9939 a b) * TCGen.eval a b TCGen.A = (c9940 a b) := rfl
theorem p57792 : (c9940 a b) * TCGen.eval a b TCGen.a = (c9939 a b) := tc_inv a b (p57791 a b)
theorem p57793 : (c9940 a b) * TCGen.eval a b TCGen.a = (c8302 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c700 a b)) (p20655 a b)) (p20657 a b)) (p41973 a b)) (p41971 a b)) (p41970 a b)) (p57169 a b)) (p57789 a b)) (p57791 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c700 a b)) (p20655 a b)) (p20665 a b)) (p45264 a b)) (p34421 a b)) (p34420 a b)) (p45266 a b)) (p45734 a b)) rfl
theorem p57794 : (c9939 a b) = (c8302 a b) := tc_col a b rfl (p57792 a b) (p57793 a b)
theorem p57795 : (c8302 a b) = (c9939 a b) := tc_sym (p57794 a b)
theorem p57796 : (c9939 a b) = (c8302 a b) := tc_sym (p57795 a b)
theorem p57797 : (c8302 a b) = (c9939 a b) := tc_sym (p57796 a b)
theorem p57798 : (c8302 a b) * TCGen.eval a b TCGen.A = (c9940 a b) := tc_cong a b (p57797 a b) (p57791 a b) rfl
theorem p57799 : (c9940 a b) * TCGen.eval a b TCGen.a = (c8302 a b) := tc_inv a b (p57798 a b)
theorem p57800 : (c8302 a b) = (c9939 a b) := tc_sym (p57796 a b)
theorem p57801 : (c8302 a b) * TCGen.eval a b TCGen.b = (c8202 a b) := tc_cong a b (p57800 a b) (p57790 a b) rfl
theorem p57802 : (c8202 a b) * TCGen.eval a b TCGen.B = (c8302 a b) := tc_inv a b (p57801 a b)
theorem p57803 : (c8838 a b) * TCGen.eval a b TCGen.a = (c5388 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c701 a b)) (p2095 a b)) (p2097 a b)) (p2099 a b)) (p52651 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c701 a b)) (p2159 a b)) (p22705 a b)) (p22707 a b)) rfl
theorem p57804 : (c8838 a b) = (c5387 a b) := tc_col_i a b (p57803 a b) (p20684 a b) rfl
theorem p57805 : (c5387 a b) = (c8838 a b) := tc_sym (p57804 a b)
theorem p57806 : (c8838 a b) = (c5387 a b) := tc_sym (p57805 a b)
theorem p57807 : (c5387 a b) = (c8838 a b) := tc_sym (p57806 a b)
theorem p57808 : (c7381 a b) = (c8837 a b) := tc_col a b (p57807 a b) (p32638 a b) (p46896 a b)
theorem p57809 : (c8837 a b) = (c7381 a b) := tc_sym (p57808 a b)
theorem p57810 : (c5387 a b) = (c8838 a b) := tc_sym (p57806 a b)
theorem p57811 : (c5386 a b) = (c9499 a b) := tc_col a b (p57810 a b) (p20682 a b) (p52765 a b)
theorem p57812 : (c9499 a b) = (c5386 a b) := tc_sym (p57811 a b)
theorem p57813 : (c5387 a b) = (c8838 a b) := tc_sym (p57806 a b)
theorem p57814 : (c5387 a b) * TCGen.eval a b TCGen.B = (c704 a b) := tc_cong a b (p57813 a b) (p52652 a b) rfl
theorem p57815 : (c704 a b) * TCGen.eval a b TCGen.b = (c5387 a b) := tc_inv a b (p57814 a b)
theorem p57816 : (c7381 a b) = (c8837 a b) := tc_sym (p57809 a b)
theorem p57817 : (c7380 a b) = (c8836 a b) := tc_col a b (p57816 a b) (p32636 a b) (p46894 a b)
theorem p57818 : (c8836 a b) = (c7380 a b) := tc_sym (p57817 a b)
theorem p57819 : (c5386 a b) = (c9499 a b) := tc_sym (p57812 a b)
theorem p57820 : (c5386 a b) * TCGen.eval a b TCGen.a = (c9500 a b) := tc_cong a b (p57819 a b) (p52740 a b) rfl
theorem p57821 : (c9500 a b) * TCGen.eval a b TCGen.A = (c5386 a b) := tc_inv a b (p57820 a b)
theorem p57822 : (c5386 a b) = (c9499 a b) := tc_sym (p57812 a b)
theorem p57823 : (c5386 a b) * TCGen.eval a b TCGen.b = (c705 a b) := tc_cong a b (p57822 a b) (p52739 a b) rfl
theorem p57824 : (c705 a b) * TCGen.eval a b TCGen.B = (c5386 a b) := tc_inv a b (p57823 a b)
theorem p57825 : (c7380 a b) = (c8836 a b) := tc_sym (p57818 a b)
theorem p57826 : (c7380 a b) * TCGen.eval a b TCGen.A = (c8835 a b) := tc_cong a b (p57825 a b) (p46892 a b) rfl
theorem p57828 : (c7876 a b) * TCGen.eval a b TCGen.b = (c5603 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c701 a b)) (p2095 a b)) (p30295 a b)) (p19843 a b)) (p37530 a b)) (p16759 a b)) (p37411 a b)) (p31921 a b)) (p37816 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c701 a b)) (p2159 a b)) (p22705 a b)) (p30151 a b)) rfl
theorem p57829 : (c7876 a b) = (c5611 a b) := tc_col_i a b (p57828 a b) (p21924 a b) rfl
theorem p57830 : (c5611 a b) = (c7876 a b) := tc_sym (p57829 a b)
theorem p57831 : (c7876 a b) = (c5611 a b) := tc_sym (p57830 a b)
theorem p57832 : (c5611 a b) = (c7876 a b) := tc_sym (p57831 a b)
theorem p57833 : (c5611 a b) * TCGen.eval a b TCGen.a = (c7877 a b) := tc_cong a b (p57832 a b) (p37708 a b) rfl
theorem p57834 : (c7877 a b) * TCGen.eval a b TCGen.A = (c5611 a b) := tc_inv a b (p57833 a b)
theorem p57835 : (c5611 a b) = (c7876 a b) := tc_sym (p57831 a b)
theorem p57836 : (c5611 a b) * TCGen.eval a b TCGen.A = (c3974 a b) := tc_cong a b (p57835 a b) (p37817 a b) rfl
theorem p57837 : (c3974 a b) * TCGen.eval a b TCGen.a = (c5611 a b) := tc_inv a b (p57836 a b)
theorem p57838 : (c8944 a b) * TCGen.eval a b TCGen.b = (c5714 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c701 a b)) (p2095 a b)) (p2097 a b)) (p37753 a b)) (p52837 a b)) (p43870 a b)) (p43872 a b)) (p49606 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c701 a b)) (p2159 a b)) (p22679 a b)) (p11441 a b)) (p3635 a b)) (p22121 a b)) (p11389 a b)) (p22486 a b)) (p34471 a b)) rfl
theorem p57839 : (c8944 a b) = (c7521 a b) := tc_col_i a b (p57838 a b) (p34476 a b) rfl
theorem p57840 : (c7521 a b) = (c8944 a b) := tc_sym (p57839 a b)
theorem p57841 : (c8944 a b) = (c7521 a b) := tc_sym (p57840 a b)
theorem p57842 : (c7521 a b) = (c8944 a b) := tc_sym (p57841 a b)
theorem p57843 : (c7521 a b) * TCGen.eval a b TCGen.a = (c8471 a b) := tc_cong a b (p57842 a b) (p49607 a b) rfl
theorem p57844 : (c8471 a b) * TCGen.eval a b TCGen.A = (c7521 a b) := tc_inv a b (p57843 a b)
theorem p57845 : (c7521 a b) = (c8944 a b) := tc_sym (p57841 a b)
theorem p57846 : (c7521 a b) * TCGen.eval a b TCGen.A = (c8943 a b) := tc_cong a b (p57845 a b) (p47675 a b) rfl
theorem p57847 : (c8943 a b) * TCGen.eval a b TCGen.a = (c7521 a b) := tc_inv a b (p57846 a b)
theorem p57848 : (c8949 a b) * TCGen.eval a b TCGen.a = (c9941 a b) := rfl
theorem p57849 : (c9941 a b) * TCGen.eval a b TCGen.A = (c8949 a b) := tc_inv a b (p57848 a b)
theorem p57850 : (c9941 a b) * TCGen.eval a b TCGen.b = (c9942 a b) := rfl
theorem p57851 : (c9942 a b) * TCGen.eval a b TCGen.B = (c9941 a b) := tc_inv a b (p57850 a b)
theorem p57852 : (c9942 a b) * TCGen.eval a b TCGen.b = (c9717 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c702 a b)) (p30295 a b)) (p19843 a b)) (p37554 a b)) (p37784 a b)) (p37921 a b)) (p51320 a b)) (p57848 a b)) (p57850 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c702 a b)) (p21918 a b)) (p27129 a b)) (p54924 a b)) rfl
theorem p57853 : (c9717 a b) * TCGen.eval a b TCGen.B = (c9942 a b) := tc_inv a b (p57852 a b)
theorem p57854 : (c9941 a b) * TCGen.eval a b TCGen.B = (c9716 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c702 a b)) (p30295 a b)) (p37062 a b)) (p44865 a b)) (p37784 a b)) (p44867 a b)) (p47690 a b)) (p57848 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c702 a b)) (p2097 a b)) (p22020 a b)) (p54924 a b)) (p54922 a b)) rfl
theorem p57855 : (c9716 a b) * TCGen.eval a b TCGen.b = (c9941 a b) := tc_inv a b (p57854 a b)
theorem p57856 : (c7348 a b) * TCGen.eval a b TCGen.a = (c5387 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c702 a b)) (p30295 a b)) (p9901 a b)) (p9902 a b)) (p2159 a b)) (p22679 a b)) (p22674 a b)) (p30152 a b)) (p22707 a b)) (p39898 a b)) (p32190 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c702 a b)) (p2097 a b)) (p37753 a b)) (p52834 a b)) (p52649 a b)) (p57815 a b)) rfl
theorem p57857 : (c7348 a b) = (c7381 a b) := tc_col_i a b (p57856 a b) (p32638 a b) rfl
theorem p57858 : (c7381 a b) = (c7348 a b) := tc_sym (p57857 a b)
theorem p57859 : (c7348 a b) = (c7381 a b) := tc_sym (p57858 a b)
theorem p57860 : (c7348 a b) * TCGen.eval a b TCGen.a = (c5387 a b) := tc_cong a b (p57859 a b) (p32637 a b) rfl
theorem p57861 : (c5387 a b) * TCGen.eval a b TCGen.A = (c7348 a b) := tc_inv a b (p57860 a b)
theorem p57862 : (c7348 a b) = (c7381 a b) := tc_sym (p57858 a b)
theorem p57863 : (c7349 a b) = (c7384 a b) := tc_col a b (p57862 a b) (p32192 a b) (p39906 a b)
theorem p57864 : (c7384 a b) = (c7349 a b) := tc_sym (p57863 a b)
theorem p57865 : (c7348 a b) = (c7381 a b) := tc_sym (p57858 a b)
theorem p57866 : (c7353 a b) = (c7380 a b) := tc_col a b (p57865 a b) (p39903 a b) (p32636 a b)
theorem p57867 : (c7380 a b) = (c7353 a b) := tc_sym (p57866 a b)
theorem p57868 : (c7349 a b) = (c7384 a b) := tc_sym (p57864 a b)
theorem p57869 : (c7350 a b) = (c7379 a b) := tc_col a b (p57868 a b) (p32194 a b) (p39450 a b)
theorem p57870 : (c7379 a b) = (c7350 a b) := tc_sym (p57869 a b)
theorem p57871 : (c7353 a b) = (c7380 a b) := tc_sym (p57867 a b)
theorem p57872 : (c7353 a b) * TCGen.eval a b TCGen.a = (c9379 a b) := tc_cong a b (p57871 a b) (p57328 a b) rfl
theorem p57873 : (c9379 a b) * TCGen.eval a b TCGen.A = (c7353 a b) := tc_inv a b (p57872 a b)
theorem p57874 : (c7353 a b) = (c7380 a b) := tc_sym (p57867 a b)
theorem p57875 : (c7353 a b) * TCGen.eval a b TCGen.A = (c8835 a b) := tc_cong a b (p57874 a b) (p57826 a b) rfl
theorem p57876 : (c8835 a b) * TCGen.eval a b TCGen.a = (c7353 a b) := tc_inv a b (p57875 a b)
theorem p57877 : (c7350 a b) = (c7379 a b) := tc_sym (p57870 a b)
theorem p57878 : (c6469 a b) = (c9376 a b) := tc_col a b (p57877 a b) (p32196 a b) (p57334 a b)
theorem p57879 : (c9376 a b) = (c6469 a b) := tc_sym (p57878 a b)
theorem p57880 : (c7350 a b) = (c7379 a b) := tc_sym (p57870 a b)
theorem p57881 : (c7350 a b) * TCGen.eval a b TCGen.A = (c7378 a b) := tc_cong a b (p57880 a b) (p32632 a b) rfl
theorem p57882 : (c7378 a b) * TCGen.eval a b TCGen.a = (c7350 a b) := tc_inv a b (p57881 a b)
theorem p57883 : (c6469 a b) = (c9376 a b) := tc_sym (p57879 a b)
theorem p57884 : (c6468 a b) = (c9375 a b) := tc_col a b (p57883 a b) (p26028 a b) (p51479 a b)
theorem p57885 : (c9375 a b) = (c6468 a b) := tc_sym (p57884 a b)
theorem p57886 : (c6468 a b) = (c9375 a b) := tc_sym (p57885 a b)
theorem p57887 : (c6468 a b) * TCGen.eval a b TCGen.A = (c9374 a b) := tc_cong a b (p57886 a b) (p51477 a b) rfl
theorem p57888 : (c9374 a b) * TCGen.eval a b TCGen.a = (c6468 a b) := tc_inv a b (p57887 a b)
theorem p57889 : (c7774 a b) * TCGen.eval a b TCGen.a = (c5644 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c702 a b)) (p30295 a b)) (p9901 a b)) (p10139 a b)) (p10137 a b)) (p18646 a b)) (p2989 a b)) (p2806 a b)) (p2779 a b)) (p2789 a b)) (p20110 a b)) (p9182 a b)) (p39961 a b)) (p37250 a b)) (path_step a b (path_step a b (path_nil a b (c702 a b)) (p21918 a b)) (p27129 a b)) rfl
theorem p57890 : (c7774 a b) = (c9717 a b) := tc_col_i a b (p57889 a b) (p54924 a b) rfl
theorem p57891 : (c9717 a b) = (c7774 a b) := tc_sym (p57890 a b)
theorem p57892 : (c7774 a b) = (c9717 a b) := tc_sym (p57891 a b)
theorem p57893 : (c7774 a b) * TCGen.eval a b TCGen.a = (c5644 a b) := tc_cong a b (p57892 a b) (p54923 a b) rfl
theorem p57894 : (c5644 a b) * TCGen.eval a b TCGen.A = (c7774 a b) := tc_inv a b (p57893 a b)
theorem p57895 : (c7774 a b) = (c9717 a b) := tc_sym (p57891 a b)
theorem p57896 : (c7775 a b) = (c9716 a b) := tc_col a b (p57895 a b) (p37252 a b) (p54922 a b)
theorem p57897 : (c9716 a b) = (c7775 a b) := tc_sym (p57896 a b)
theorem p57898 : (c7774 a b) = (c9717 a b) := tc_sym (p57891 a b)
theorem p57899 : (c7774 a b) * TCGen.eval a b TCGen.B = (c9942 a b) := tc_cong a b (p57898 a b) (p57853 a b) rfl
theorem p57900 : (c9942 a b) * TCGen.eval a b TCGen.b = (c7774 a b) := tc_inv a b (p57899 a b)
theorem p57901 : (c7775 a b) = (c9716 a b) := tc_sym (p57897 a b)
theorem p57902 : (c7775 a b) * TCGen.eval a b TCGen.A = (c9715 a b) := tc_cong a b (p57901 a b) (p54920 a b) rfl
theorem p57903 : (c9715 a b) * TCGen.eval a b TCGen.a = (c7775 a b) := tc_inv a b (p57902 a b)
theorem p57904 : (c7775 a b) = (c9716 a b) := tc_sym (p57897 a b)
theorem p57905 : (c7775 a b) * TCGen.eval a b TCGen.b = (c9941 a b) := tc_cong a b (p57904 a b) (p57855 a b) rfl
theorem p57906 : (c9941 a b) * TCGen.eval a b TCGen.B = (c7775 a b) := tc_inv a b (p57905 a b)
theorem p57907 : (c706 a b) * TCGen.eval a b TCGen.B = (c9715 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p2099 a b)) (p2101 a b)) (p2103 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p22020 a b)) (p57894 a b)) (p37252 a b)) (p57902 a b)) rfl
theorem p57908 : (c9715 a b) * TCGen.eval a b TCGen.b = (c706 a b) := tc_inv a b (p57907 a b)
theorem p57909 : (c9517 a b) * TCGen.eval a b TCGen.a = (c2692 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p2099 a b)) (p52648 a b)) (p44114 a b)) (p52882 a b)) (p52884 a b)) (p52888 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p22020 a b)) (p57894 a b)) (p37251 a b)) (p37249 a b)) (p21738 a b)) rfl
theorem p57910 : (c9517 a b) = (c5492 a b) := tc_col_i a b (p57909 a b) (p53536 a b) rfl
theorem p57911 : (c5492 a b) = (c9517 a b) := tc_sym (p57910 a b)
theorem p57912 : (c9517 a b) = (c5492 a b) := tc_sym (p57911 a b)
theorem p57913 : (c5492 a b) = (c9517 a b) := tc_sym (p57912 a b)
theorem p57914 : (c5492 a b) * TCGen.eval a b TCGen.b = (c9516 a b) := tc_cong a b (p57913 a b) (p52889 a b) rfl
theorem p57915 : (c9516 a b) * TCGen.eval a b TCGen.B = (c5492 a b) := tc_inv a b (p57914 a b)
theorem p57916 : (c5492 a b) = (c9517 a b) := tc_sym (p57912 a b)
theorem p57917 : (c5492 a b) * TCGen.eval a b TCGen.B = (c7938 a b) := tc_cong a b (p57916 a b) (p52890 a b) rfl
theorem p57918 : (c7938 a b) * TCGen.eval a b TCGen.b = (c5492 a b) := tc_inv a b (p57917 a b)
theorem p57919 : (c9501 a b) * TCGen.eval a b TCGen.b = (c4906 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p2099 a b)) (p57815 a b)) (p20682 a b)) (p57820 a b)) (p52742 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p2098 a b)) (p21918 a b)) (p21920 a b)) (p50127 a b)) (p16777 a b)) (p16779 a b)) rfl
theorem p57920 : (c9501 a b) = (c7856 a b) := tc_col_i a b (p57919 a b) (p37598 a b) rfl
theorem p57921 : (c7856 a b) = (c9501 a b) := tc_sym (p57920 a b)
theorem p57922 : (c9501 a b) = (c7856 a b) := tc_sym (p57921 a b)
theorem p57923 : (c7856 a b) = (c9501 a b) := tc_sym (p57922 a b)
theorem p57924 : (c7855 a b) = (c9502 a b) := tc_col a b (p57923 a b) (p37596 a b) (p52744 a b)
theorem p57925 : (c9502 a b) = (c7855 a b) := tc_sym (p57924 a b)
theorem p57926 : (c7856 a b) = (c9501 a b) := tc_sym (p57922 a b)
theorem p57927 : (c7856 a b) * TCGen.eval a b TCGen.B = (c9500 a b) := tc_cong a b (p57926 a b) (p52743 a b) rfl
theorem p57928 : (c9500 a b) * TCGen.eval a b TCGen.b = (c7856 a b) := tc_inv a b (p57927 a b)
theorem p57929 : (c7855 a b) = (c9502 a b) := tc_sym (p57925 a b)
theorem p57930 : (c7854 a b) = (c9503 a b) := tc_col a b (p57929 a b) (p37594 a b) (p52746 a b)
theorem p57931 : (c9503 a b) = (c7854 a b) := tc_sym (p57930 a b)
theorem p57932 : (c7854 a b) = (c9503 a b) := tc_sym (p57931 a b)
theorem p57933 : (c7854 a b) * TCGen.eval a b TCGen.a = (c9504 a b) := tc_cong a b (p57932 a b) (p52748 a b) rfl
theorem p57934 : (c9504 a b) * TCGen.eval a b TCGen.A = (c7854 a b) := tc_inv a b (p57933 a b)
theorem p57935 : (c9500 a b) * TCGen.eval a b TCGen.B = (c9943 a b) := rfl
theorem p57936 : (c9943 a b) * TCGen.eval a b TCGen.b = (c9500 a b) := tc_inv a b (p57935 a b)
theorem p57937 : (c9943 a b) * TCGen.eval a b TCGen.B = (c4906 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p2099 a b)) (p2101 a b)) (p57824 a b)) (p57820 a b)) (p57935 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p22020 a b)) (p27128 a b)) (p21920 a b)) (p50124 a b)) (p37315 a b)) (p16779 a b)) rfl
theorem p57939 : (c8470 a b) * TCGen.eval a b TCGen.a = (c9879 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p2099 a b)) (p52648 a b)) (p52835 a b)) (p52837 a b)) (p43870 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p2098 a b)) (p2096 a b)) (p9903 a b)) (p9900 a b)) (p37062 a b)) (p5628 a b)) (p37018 a b)) (p37043 a b)) (p54621 a b)) (p57174 a b)) rfl
theorem p57940 : (c9879 a b) * TCGen.eval a b TCGen.A = (c8470 a b) := tc_inv a b (p57939 a b)
theorem p57941 : (c9515 a b) * TCGen.eval a b TCGen.B = (c9944 a b) := rfl
theorem p57942 : (c9944 a b) * TCGen.eval a b TCGen.b = (c9515 a b) := tc_inv a b (p57941 a b)
theorem p57943 : (c9944 a b) * TCGen.eval a b TCGen.A = (c9945 a b) := rfl
theorem p57944 : (c9945 a b) * TCGen.eval a b TCGen.a = (c9944 a b) := tc_inv a b (p57943 a b)
theorem p57945 : (c9944 a b) * TCGen.eval a b TCGen.a = (c7349 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p2099 a b)) (p52648 a b)) (p44114 a b)) (p44112 a b)) (p44111 a b)) (p52882 a b)) (p57941 a b)) (p57943 a b)) (p57944 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p2099 a b)) (p57815 a b)) (p57861 a b)) (p32191 a b)) (p32190 a b)) (p32192 a b)) rfl
theorem p57946 : (c7349 a b) * TCGen.eval a b TCGen.A = (c9944 a b) := tc_inv a b (p57945 a b)
theorem p57947 : (c9511 a b) * TCGen.eval a b TCGen.B = (c9946 a b) := rfl
theorem p57949 : (c9946 a b) * TCGen.eval a b TCGen.B = (c4986 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p2099 a b)) (p52648 a b)) (p44114 a b)) (p47482 a b)) (p4783 a b)) (p52823 a b)) (p57947 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p22020 a b)) (p27128 a b)) (p21920 a b)) (p53405 a b)) (p21940 a b)) (p52160 a b)) (p46320 a b)) (p45764 a b)) rfl
theorem p57951 : (c7018 a b) * TCGen.eval a b TCGen.b = (c9947 a b) := rfl
theorem p57953 : (c9947 a b) * TCGen.eval a b TCGen.a = (c9948 a b) := rfl
theorem p57955 : (c9948 a b) * TCGen.eval a b TCGen.B = (c9949 a b) := rfl
theorem p57957 : (c9949 a b) * TCGen.eval a b TCGen.a = (c9942 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p2099 a b)) (p57815 a b)) (p20683 a b)) (p39891 a b)) (p27868 a b)) (p27870 a b)) (p38814 a b)) (p38790 a b)) (p28003 a b)) (p57951 a b)) (p57953 a b)) (p57955 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p22020 a b)) (p57894 a b)) (p57899 a b)) rfl
theorem p57959 : (c7164 a b) * TCGen.eval a b TCGen.B = (c9950 a b) := rfl
theorem p57960 : (c9950 a b) * TCGen.eval a b TCGen.b = (c7164 a b) := tc_inv a b (p57959 a b)
theorem p57961 : (c9950 a b) * TCGen.eval a b TCGen.a = (c9660 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p2099 a b)) (p57815 a b)) (p57861 a b)) (p39903 a b)) (p57872 a b)) (p54524 a b)) (p54519 a b)) (p54521 a b)) (p30321 a b)) (p30424 a b)) (p30426 a b)) (p57959 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p22020 a b)) (p54320 a b)) (p54324 a b)) rfl
theorem p57962 : (c9660 a b) * TCGen.eval a b TCGen.A = (c9950 a b) := tc_inv a b (p57961 a b)
theorem p57963 : (c7991 a b) * TCGen.eval a b TCGen.b = (c9715 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p2099 a b)) (p57815 a b)) (p20682 a b)) (p57823 a b)) (p2103 a b)) (p2105 a b)) (p56667 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c703 a b)) (p2098 a b)) (p21918 a b)) (p27129 a b)) (p57894 a b)) (p57899 a b)) (p57851 a b)) (p57906 a b)) (p57902 a b)) rfl
theorem p57964 : (c7991 a b) = (c9714 a b) := tc_col_i a b (p57963 a b) (p54918 a b) rfl
theorem p57965 : (c9714 a b) = (c7991 a b) := tc_sym (p57964 a b)
theorem p57966 : (c7991 a b) = (c9714 a b) := tc_sym (p57965 a b)
theorem p57967 : (c7991 a b) * TCGen.eval a b TCGen.A = (c5479 a b) := tc_cong a b (p57966 a b) (p54916 a b) rfl
theorem p57968 : (c5479 a b) * TCGen.eval a b TCGen.a = (c7991 a b) := tc_inv a b (p57967 a b)
theorem p57969 : (c7991 a b) = (c9714 a b) := tc_sym (p57965 a b)
theorem p57970 : (c7991 a b) * TCGen.eval a b TCGen.b = (c9715 a b) := tc_cong a b (p57969 a b) (p54917 a b) rfl
theorem p57971 : (c9715 a b) * TCGen.eval a b TCGen.B = (c7991 a b) := tc_inv a b (p57970 a b)
theorem p57972 : (c9262 a b) * TCGen.eval a b TCGen.b = (c1982 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c704 a b)) (p52648 a b)) (p52835 a b)) (p52837 a b)) (p43870 a b)) (p57939 a b)) (p57172 a b)) (p51140 a b)) (p50446 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c704 a b)) (p2101 a b)) (p52621 a b)) (p6155 a b)) rfl
theorem p57973 : (c9262 a b) = (c2209 a b) := tc_col_i a b (p57972 a b) (p24043 a b) rfl
theorem p57974 : (c2209 a b) = (c9262 a b) := tc_sym (p57973 a b)
theorem p57975 : (c9262 a b) = (c2209 a b) := tc_sym (p57974 a b)
theorem p57976 : (c2209 a b) = (c9262 a b) := tc_sym (p57975 a b)
theorem p57977 : (c9260 a b) = (c9263 a b) := tc_col a b (p57976 a b) (p50438 a b) (p50448 a b)
theorem p57978 : (c9263 a b) = (c9260 a b) := tc_sym (p57977 a b)
theorem p57979 : (c2209 a b) = (c9262 a b) := tc_sym (p57975 a b)
theorem p57980 : (c2208 a b) = (c9261 a b) := tc_col a b (p57979 a b) (p6963 a b) (p50447 a b)
theorem p57981 : (c9261 a b) = (c2208 a b) := tc_sym (p57980 a b)
theorem p57982 : (c9260 a b) = (c9263 a b) := tc_sym (p57978 a b)
theorem p57983 : (c9344 a b) = (c9343 a b) := tc_col a b (p57982 a b) (p51142 a b) (p51138 a b)
theorem p57984 : (c9343 a b) = (c9344 a b) := tc_sym (p57983 a b)
theorem p57985 : (c9344 a b) = (c9343 a b) := tc_sym (p57984 a b)
theorem p57986 : (c9260 a b) = (c9263 a b) := tc_sym (p57978 a b)
theorem p57987 : (c9260 a b) * TCGen.eval a b TCGen.B = (c8953 a b) := tc_cong a b (p57986 a b) (p50450 a b) rfl
theorem p57988 : (c8953 a b) * TCGen.eval a b TCGen.b = (c9260 a b) := tc_inv a b (p57987 a b)
theorem p57989 : (c2208 a b) * TCGen.eval a b TCGen.A = (c9343 a b) := tc_cong a b rfl (p51145 a b) (p57985 a b)
theorem p57990 : (c9343 a b) * TCGen.eval a b TCGen.a = (c2208 a b) := tc_inv a b (p57989 a b)
theorem p57991 : (c2208 a b) = (c9261 a b) := tc_sym (p57981 a b)
theorem p57992 : (c2208 a b) * TCGen.eval a b TCGen.b = (c6719 a b) := tc_cong a b (p57991 a b) (p50445 a b) rfl
theorem p57993 : (c6719 a b) * TCGen.eval a b TCGen.B = (c2208 a b) := tc_inv a b (p57992 a b)
theorem p57994 : (c2208 a b) * TCGen.eval a b TCGen.A = (c9343 a b) := tc_inv a b (p57990 a b)
theorem p57995 : (c9343 a b) = (c9344 a b) := tc_sym (p57985 a b)
theorem p57996 : (c9343 a b) * TCGen.eval a b TCGen.A = (c9260 a b) := tc_cong a b (p57995 a b) (p51143 a b) rfl
theorem p57997 : (c9260 a b) * TCGen.eval a b TCGen.a = (c9343 a b) := tc_inv a b (p57996 a b)
theorem p57998 : (c7776 a b) * TCGen.eval a b TCGen.a = (c9951 a b) := rfl
theorem p57999 : (c9951 a b) * TCGen.eval a b TCGen.A = (c7776 a b) := tc_inv a b (p57998 a b)
theorem p58000 : (c9951 a b) * TCGen.eval a b TCGen.a = (c9715 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c704 a b)) (p52648 a b)) (p52835 a b)) (p37752 a b)) (p22020 a b)) (p54320 a b)) (p56515 a b)) (p37250 a b)) (p37252 a b)) (p37254 a b)) (p57998 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c704 a b)) (p2101 a b)) (p52621 a b)) (p6155 a b)) (p52496 a b)) (p57907 a b)) rfl
theorem p58001 : (c9715 a b) * TCGen.eval a b TCGen.A = (c9951 a b) := tc_inv a b (p58000 a b)
theorem p58002 : (c8513 a b) * TCGen.eval a b TCGen.A = (c9952 a b) := rfl
theorem p58003 : (c9952 a b) * TCGen.eval a b TCGen.a = (c8513 a b) := tc_inv a b (p58002 a b)
theorem p58005 : (c9246 a b) * TCGen.eval a b TCGen.a = (c9953 a b) := rfl
theorem p58006 : (c9953 a b) * TCGen.eval a b TCGen.A = (c9246 a b) := tc_inv a b (p58005 a b)
theorem p58007 : (c9953 a b) * TCGen.eval a b TCGen.a = (c9093 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c704 a b)) (p52648 a b)) (p52835 a b)) (p52837 a b)) (p43869 a b)) (p10364 a b)) (p13741 a b)) (p35945 a b)) (p50364 a b)) (p58005 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c704 a b)) (p2101 a b)) (p57824 a b)) (p20680 a b)) (p54101 a b)) (p53014 a b)) (p48863 a b)) rfl
theorem p58009 : (c9093 a b) * TCGen.eval a b TCGen.B = (c9954 a b) := rfl
theorem p58010 : (c9954 a b) * TCGen.eval a b TCGen.b = (c9093 a b) := tc_inv a b (p58009 a b)
theorem p58011 : (c9954 a b) * TCGen.eval a b TCGen.B = (c9536 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c704 a b)) (p52648 a b)) (p52835 a b)) (p52849 a b)) (p42900 a b)) (p10364 a b)) (p13741 a b)) (p48084 a b)) (p50367 a b)) (p58005 a b)) (p58007 a b)) (p58009 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c704 a b)) (p57815 a b)) (p20682 a b)) (p20680 a b)) (p54101 a b)) rfl
theorem p58012 : (c9536 a b) * TCGen.eval a b TCGen.b = (c9954 a b) := tc_inv a b (p58011 a b)
theorem p58013 : (c9514 a b) * TCGen.eval a b TCGen.b = (c9955 a b) := rfl
theorem p58014 : (c9955 a b) * TCGen.eval a b TCGen.B = (c9514 a b) := tc_inv a b (p58013 a b)
theorem p58015 : (c9955 a b) * TCGen.eval a b TCGen.a = (c9956 a b) := rfl
theorem p58016 : (c9956 a b) * TCGen.eval a b TCGen.A = (c9955 a b) := tc_inv a b (p58015 a b)
theorem p58017 : (c9956 a b) * TCGen.eval a b TCGen.b = (c9957 a b) := rfl
theorem p58018 : (c9957 a b) * TCGen.eval a b TCGen.B = (c9956 a b) := tc_inv a b (p58017 a b)
theorem p58019 : (c9957 a b) * TCGen.eval a b TCGen.A = (c9958 a b) := rfl
theorem p58020 : (c9958 a b) * TCGen.eval a b TCGen.a = (c9957 a b) := tc_inv a b (p58019 a b)
theorem p58021 : (c9958 a b) * TCGen.eval a b TCGen.b = (c9951 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c704 a b)) (p52648 a b)) (p49485 a b)) (p4780 a b)) (p4778 a b)) (p52769 a b)) (p52868 a b)) (p52870 a b)) (p58013 a b)) (p58015 a b)) (p58017 a b)) (p58019 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c704 a b)) (p2101 a b)) (p2103 a b)) (p57907 a b)) (p58001 a b)) rfl
theorem p58022 : (c9951 a b) * TCGen.eval a b TCGen.B = (c9958 a b) := tc_inv a b (p58021 a b)
theorem p58023 : (c9684 a b) * TCGen.eval a b TCGen.b = (c9959 a b) := rfl
theorem p58024 : (c9959 a b) * TCGen.eval a b TCGen.B = (c9684 a b) := tc_inv a b (p58023 a b)
theorem p58025 : (c9959 a b) * TCGen.eval a b TCGen.b = (c9944 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c704 a b)) (p52648 a b)) (p49485 a b)) (p4781 a b)) (p47483 a b)) (p52882 a b)) (p55436 a b)) (p58023 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c704 a b)) (p2101 a b)) (p57824 a b)) (p20681 a b)) (p57861 a b)) (p39903 a b)) (p39453 a b)) (p32195 a b)) (p57946 a b)) rfl
theorem p58027 : (c5850 a b) * TCGen.eval a b TCGen.b = (c7378 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c705 a b)) (p2103 a b)) (p2105 a b)) (p56667 a b)) (p39771 a b)) (p39769 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c705 a b)) (p57824 a b)) (p20681 a b)) (p57861 a b)) (p39903 a b)) (p39453 a b)) (p57881 a b)) rfl
theorem p58028 : (c7378 a b) * TCGen.eval a b TCGen.B = (c5850 a b) := tc_inv a b (p58027 a b)
theorem p58029 : (c7990 a b) * TCGen.eval a b TCGen.B = (c9464 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c705 a b)) (p2103 a b)) (p57907 a b)) (p57971 a b)) (p39771 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c705 a b)) (p2102 a b)) (p57815 a b)) (p57861 a b)) (p32192 a b)) (p32194 a b)) (p57881 a b)) (p52246 a b)) rfl
theorem p58030 : (c9464 a b) * TCGen.eval a b TCGen.b = (c7990 a b) := tc_inv a b (p58029 a b)
theorem p58031 : (c5765 a b) * TCGen.eval a b TCGen.b = (c4054 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c705 a b)) (p2103 a b)) (p52495 a b)) (p6154 a b)) (p6156 a b)) (p6158 a b)) (p37937 a b)) (p23128 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c705 a b)) (p57824 a b)) (p20680 a b)) (p54101 a b)) (p53015 a b)) (p57166 a b)) (p57123 a b)) (p13834 a b)) (p13811 a b)) rfl
theorem p58032 : (c4054 a b) * TCGen.eval a b TCGen.B = (c5765 a b) := tc_inv a b (p58031 a b)
theorem p58033 : (c9907 a b) * TCGen.eval a b TCGen.a = (c9715 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c705 a b)) (p2103 a b)) (p52495 a b)) (p6153 a b)) (p6151 a b)) (p6150 a b)) (p48760 a b)) (p51554 a b)) (p16487 a b)) (p16486 a b)) (p56746 a b)) (p57439 a b)) (p57437 a b)) (p57436 a b)) (path_step a b (path_step a b (path_nil a b (c705 a b)) (p2103 a b)) (p57907 a b)) rfl
theorem p58034 : (c9907 a b) = (c9951 a b) := tc_col_i a b (p58033 a b) (p58001 a b) rfl
theorem p58035 : (c9951 a b) = (c9907 a b) := tc_sym (p58034 a b)
theorem p58036 : (c9907 a b) = (c9951 a b) := tc_sym (p58035 a b)
theorem p58037 : (c9907 a b) * TCGen.eval a b TCGen.a = (c9715 a b) := tc_cong a b (p58036 a b) (p58000 a b) rfl
theorem p58038 : (c9715 a b) * TCGen.eval a b TCGen.A = (c9907 a b) := tc_inv a b (p58037 a b)
theorem p58039 : (c9907 a b) = (c9951 a b) := tc_sym (p58035 a b)
theorem p58040 : (c9906 a b) = (c7776 a b) := tc_col a b (p58039 a b) (p57437 a b) (p57999 a b)
theorem p58041 : (c7776 a b) = (c9906 a b) := tc_sym (p58040 a b)
theorem p58042 : (c9906 a b) = (c7776 a b) := tc_sym (p58041 a b)
theorem p58043 : (c9907 a b) = (c9951 a b) := tc_sym (p58035 a b)
theorem p58044 : (c9864 a b) = (c9958 a b) := tc_col a b (p58043 a b) (p57438 a b) (p58022 a b)
theorem p58045 : (c9958 a b) = (c9864 a b) := tc_sym (p58044 a b)
theorem p58046 : (c7776 a b) = (c9906 a b) := tc_sym (p58042 a b)
theorem p58047 : (c7776 a b) * TCGen.eval a b TCGen.a = (c9907 a b) := tc_cong a b (p58046 a b) (p57436 a b) rfl
theorem p58048 : (c9907 a b) * TCGen.eval a b TCGen.A = (c7776 a b) := tc_inv a b (p58047 a b)
theorem p58049 : (c7776 a b) = (c9906 a b) := tc_sym (p58042 a b)
theorem p58050 : (c7777 a b) = (c9415 a b) := tc_col a b (p58049 a b) (p37256 a b) (p57435 a b)
theorem p58051 : (c9415 a b) = (c7777 a b) := tc_sym (p58050 a b)
theorem p58052 : (c9864 a b) = (c9958 a b) := tc_sym (p58045 a b)
theorem p58053 : (c6385 a b) = (c9957 a b) := tc_col a b (p58052 a b) (p56748 a b) (p58020 a b)
theorem p58054 : (c9957 a b) = (c6385 a b) := tc_sym (p58053 a b)
theorem p58055 : (c7777 a b) = (c9415 a b) := tc_sym (p58051 a b)
theorem p58056 : (c7777 a b) * TCGen.eval a b TCGen.A = (c9416 a b) := tc_cong a b (p58055 a b) (p51721 a b) rfl
theorem p58057 : (c9416 a b) * TCGen.eval a b TCGen.a = (c7777 a b) := tc_inv a b (p58056 a b)
theorem p58058 : (c7777 a b) = (c9415 a b) := tc_sym (p58051 a b)
theorem p58059 : (c7777 a b) * TCGen.eval a b TCGen.B = (c2773 a b) := tc_cong a b (p58058 a b) (p51720 a b) rfl
theorem p58060 : (c2773 a b) * TCGen.eval a b TCGen.b = (c7777 a b) := tc_inv a b (p58059 a b)
theorem p58061 : (c6385 a b) = (c9957 a b) := tc_sym (p58054 a b)
theorem p58062 : (c8052 a b) = (c9956 a b) := tc_col a b (p58061 a b) (p56732 a b) (p58018 a b)
theorem p58063 : (c9956 a b) = (c8052 a b) := tc_sym (p58062 a b)
theorem p58064 : (c8052 a b) = (c9956 a b) := tc_sym (p58063 a b)
theorem p58065 : (c6274 a b) = (c9955 a b) := tc_col a b (p58064 a b) (p49138 a b) (p58016 a b)
theorem p58066 : (c9955 a b) = (c6274 a b) := tc_sym (p58065 a b)
theorem p58067 : (c6274 a b) = (c9955 a b) := tc_sym (p58066 a b)
theorem p58068 : (c6110 a b) = (c9514 a b) := tc_col a b (p58067 a b) (p25264 a b) (p58014 a b)
theorem p58069 : (c9514 a b) = (c6110 a b) := tc_sym (p58068 a b)
theorem p58070 : (c6110 a b) = (c9514 a b) := tc_sym (p58069 a b)
theorem p58071 : (c9431 a b) = (c9513 a b) := tc_col a b (p58070 a b) (p52140 a b) (p52871 a b)
theorem p58072 : (c9513 a b) = (c9431 a b) := tc_sym (p58071 a b)
theorem p58073 : (c9431 a b) = (c9513 a b) := tc_sym (p58072 a b)
theorem p58074 : (c9431 a b) * TCGen.eval a b TCGen.a = (c3136 a b) := tc_cong a b (p58073 a b) (p52872 a b) rfl
theorem p58075 : (c3136 a b) * TCGen.eval a b TCGen.A = (c9431 a b) := tc_inv a b (p58074 a b)
theorem p58076 : (c9431 a b) = (c9513 a b) := tc_sym (p58072 a b)
theorem p58077 : (c9432 a b) = (c9526 a b) := tc_col a b (p58076 a b) (p52142 a b) (p52915 a b)
theorem p58078 : (c9526 a b) = (c9432 a b) := tc_sym (p58077 a b)
theorem p58079 : (c9431 a b) = (c9513 a b) := tc_sym (p58072 a b)
theorem p58080 : (c9431 a b) * TCGen.eval a b TCGen.B = (c9076 a b) := tc_cong a b (p58079 a b) (p52869 a b) rfl
theorem p58081 : (c9076 a b) * TCGen.eval a b TCGen.b = (c9431 a b) := tc_inv a b (p58080 a b)
theorem p58082 : (c9432 a b) = (c9526 a b) := tc_sym (p58078 a b)
theorem p58083 : (c9432 a b) * TCGen.eval a b TCGen.b = (c9518 a b) := tc_cong a b (p58082 a b) (p52913 a b) rfl
theorem p58084 : (c9518 a b) * TCGen.eval a b TCGen.B = (c9432 a b) := tc_inv a b (p58083 a b)
theorem p58085 : (c9931 a b) * TCGen.eval a b TCGen.b = (c7347 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c705 a b)) (p2103 a b)) (p52495 a b)) (p6153 a b)) (p7869 a b)) (p6966 a b)) (p7081 a b)) (p41129 a b)) (p21164 a b)) (p34062 a b)) (p44908 a b)) (p57628 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c705 a b)) (p57824 a b)) (p20681 a b)) (p57861 a b)) (p32191 a b)) rfl
theorem p58086 : (c7347 a b) * TCGen.eval a b TCGen.B = (c9931 a b) := tc_inv a b (p58085 a b)
theorem p58087 : (c8385 a b) * TCGen.eval a b TCGen.b = (c9960 a b) := rfl
theorem p58088 : (c9960 a b) * TCGen.eval a b TCGen.B = (c8385 a b) := tc_inv a b (p58087 a b)
theorem p58089 : (c9960 a b) * TCGen.eval a b TCGen.A = (c9961 a b) := rfl
theorem p58090 : (c9961 a b) * TCGen.eval a b TCGen.a = (c9960 a b) := tc_inv a b (p58089 a b)
theorem p58091 : (c9961 a b) * TCGen.eval a b TCGen.b = (c9962 a b) := rfl
theorem p58092 : (c9962 a b) * TCGen.eval a b TCGen.B = (c9961 a b) := tc_inv a b (p58091 a b)
theorem p58093 : (c9962 a b) * TCGen.eval a b TCGen.a = (c9943 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c705 a b)) (p2103 a b)) (p2105 a b)) (p49954 a b)) (p47702 a b)) (p50382 a b)) (p8111 a b)) (p7864 a b)) (p12521 a b)) (p43024 a b)) (p58087 a b)) (p58089 a b)) (p58091 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c705 a b)) (p57824 a b)) (p57820 a b)) (p57935 a b)) rfl
theorem p58094 : (c9943 a b) * TCGen.eval a b TCGen.A = (c9962 a b) := tc_inv a b (p58093 a b)
theorem p58095 : (c9475 a b) * TCGen.eval a b TCGen.b = (c7144 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c705 a b)) (p2103 a b)) (p2105 a b)) (p49954 a b)) (p42787 a b)) (p52598 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c705 a b)) (p2102 a b)) (p52648 a b)) (p44114 a b)) (p44112 a b)) (p47476 a b)) (p7069 a b)) (p28447 a b)) (p28445 a b)) (p28443 a b)) (p52377 a b)) rfl
theorem p58096 : (c7144 a b) * TCGen.eval a b TCGen.B = (c9475 a b) := tc_inv a b (p58095 a b)
theorem p58097 : (c7810 a b) * TCGen.eval a b TCGen.a = (c9416 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c706 a b)) (p52495 a b)) (p6154 a b)) (p6156 a b)) (p6158 a b)) (p37937 a b)) (p52653 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c706 a b)) (p57907 a b)) (p58038 a b)) (p58048 a b)) (p37256 a b)) (p58056 a b)) rfl
theorem p58098 : (c9416 a b) * TCGen.eval a b TCGen.A = (c7810 a b) := tc_inv a b (p58097 a b)
theorem p58099 : (c9500 a b) * TCGen.eval a b TCGen.a = (c9536 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c706 a b)) (p52495 a b)) (p6154 a b)) (p52620 a b)) (p57824 a b)) (p57820 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c706 a b)) (p2105 a b)) (p49954 a b)) (p42788 a b)) (p42683 a b)) (p21247 a b)) (p30548 a b)) (p54010 a b)) (p53999 a b)) (p20677 a b)) (p54101 a b)) rfl
theorem p58100 : (c9500 a b) = (c9537 a b) := tc_col_i a b (p58099 a b) (p53015 a b) rfl
theorem p58101 : (c9537 a b) = (c9500 a b) := tc_sym (p58100 a b)
theorem p58102 : (c9500 a b) = (c9537 a b) := tc_sym (p58101 a b)
theorem p58103 : (c9500 a b) * TCGen.eval a b TCGen.a = (c9536 a b) := tc_cong a b (p58102 a b) (p53016 a b) rfl
theorem p58104 : (c9536 a b) * TCGen.eval a b TCGen.A = (c9500 a b) := tc_inv a b (p58103 a b)
theorem p58105 : (c9500 a b) = (c9537 a b) := tc_sym (p58101 a b)
theorem p58106 : (c9943 a b) = (c6796 a b) := tc_col a b (p58105 a b) (p57935 a b) (p57166 a b)
theorem p58107 : (c6796 a b) = (c9943 a b) := tc_sym (p58106 a b)
theorem p58108 : (c9943 a b) = (c6796 a b) := tc_sym (p58107 a b)
theorem p58109 : (c6796 a b) = (c9943 a b) := tc_sym (p58108 a b)
theorem p58110 : (c4055 a b) = (c9962 a b) := tc_col a b (p58109 a b) (p57123 a b) (p58094 a b)
theorem p58111 : (c9962 a b) = (c4055 a b) := tc_sym (p58110 a b)
theorem p58112 : (c6796 a b) = (c9943 a b) := tc_sym (p58108 a b)
theorem p58113 : (c6796 a b) * TCGen.eval a b TCGen.b = (c9500 a b) := tc_cong a b (p58112 a b) (p57936 a b) rfl
theorem p58114 : (c9500 a b) * TCGen.eval a b TCGen.B = (c6796 a b) := tc_inv a b (p58113 a b)
theorem p58115 : (c6796 a b) = (c9943 a b) := tc_sym (p58108 a b)
theorem p58116 : (c6795 a b) = (c4906 a b) := tc_col a b (p58115 a b) (p27361 a b) (p57937 a b)
theorem p58117 : (c4906 a b) = (c6795 a b) := tc_sym (p58116 a b)
theorem p58118 : (c6795 a b) = (c4906 a b) := tc_sym (p58117 a b)
theorem p58119 : (c4055 a b) = (c9962 a b) := tc_sym (p58111 a b)
theorem p58120 : (c4058 a b) = (c9961 a b) := tc_col a b (p58119 a b) (p13841 a b) (p58092 a b)
theorem p58121 : (c9961 a b) = (c4058 a b) := tc_sym (p58120 a b)
theorem p58122 : (c4906 a b) = (c6795 a b) := tc_sym (p58118 a b)
theorem p58123 : (c4919 a b) = (c6794 a b) := tc_col a b (p58122 a b) (p50139 a b) (p27359 a b)
theorem p58124 : (c6794 a b) = (c4919 a b) := tc_sym (p58123 a b)
theorem p58125 : (c4906 a b) = (c6795 a b) := tc_sym (p58118 a b)
theorem p58126 : (c4906 a b) * TCGen.eval a b TCGen.b = (c6796 a b) := tc_cong a b (p58125 a b) (p27360 a b) rfl
theorem p58127 : (c6796 a b) * TCGen.eval a b TCGen.B = (c4906 a b) := tc_inv a b (p58126 a b)
theorem p58128 : (c4058 a b) = (c9961 a b) := tc_sym (p58121 a b)
theorem p58129 : (c8516 a b) = (c9960 a b) := tc_col a b (p58128 a b) (p57108 a b) (p58090 a b)
theorem p58130 : (c9960 a b) = (c8516 a b) := tc_sym (p58129 a b)
theorem p58131 : (c4919 a b) = (c6794 a b) := tc_sym (p58124 a b)
theorem p58132 : (c4919 a b) * TCGen.eval a b TCGen.B = (c6793 a b) := tc_cong a b (p58131 a b) (p27357 a b) rfl
theorem p58133 : (c6793 a b) * TCGen.eval a b TCGen.b = (c4919 a b) := tc_inv a b (p58132 a b)
theorem p58134 : (c8516 a b) = (c9960 a b) := tc_sym (p58130 a b)
theorem p58135 : (c8516 a b) * TCGen.eval a b TCGen.B = (c8385 a b) := tc_cong a b (p58134 a b) (p58088 a b) rfl
theorem p58136 : (c8385 a b) * TCGen.eval a b TCGen.b = (c8516 a b) := tc_inv a b (p58135 a b)
theorem p58137 : (c9482 a b) * TCGen.eval a b TCGen.b = (c9963 a b) := rfl
theorem p58139 : (c9963 a b) * TCGen.eval a b TCGen.b = (c9964 a b) := rfl
theorem p58141 : (c9964 a b) * TCGen.eval a b TCGen.a = (c6486 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c706 a b)) (p52495 a b)) (p6154 a b)) (p6156 a b)) (p30358 a b)) (p30405 a b)) (p52622 a b)) (p58137 a b)) (p58139 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c706 a b)) (p57907 a b)) (p57971 a b)) (p57967 a b)) (p49930 a b)) (p55116 a b)) (p31951 a b)) (p31963 a b)) rfl
theorem p58142 : (c6486 a b) * TCGen.eval a b TCGen.A = (c9964 a b) := tc_inv a b (p58141 a b)
theorem p58143 : (c9483 a b) * TCGen.eval a b TCGen.B = (c9964 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c706 a b)) (p52495 a b)) (p6154 a b)) (p30404 a b)) (p5003 a b)) (p30405 a b)) (p52622 a b)) (p52624 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c706 a b)) (p2105 a b)) (p56667 a b)) (p57967 a b)) (p49930 a b)) (p50833 a b)) (p12346 a b)) (p31963 a b)) (p58142 a b)) rfl
theorem p58144 : (c9964 a b) * TCGen.eval a b TCGen.b = (c9483 a b) := tc_inv a b (p58143 a b)
theorem p58145 : (c5967 a b) * TCGen.eval a b TCGen.a = (c9965 a b) := rfl
theorem p58146 : (c9965 a b) * TCGen.eval a b TCGen.A = (c5967 a b) := tc_inv a b (p58145 a b)
theorem p58147 : (c9965 a b) * TCGen.eval a b TCGen.b = (c9966 a b) := rfl
theorem p58148 : (c9966 a b) * TCGen.eval a b TCGen.B = (c9965 a b) := tc_inv a b (p58147 a b)
theorem p58149 : (c9966 a b) * TCGen.eval a b TCGen.a = (c9967 a b) := rfl
theorem p58150 : (c9967 a b) * TCGen.eval a b TCGen.A = (c9966 a b) := tc_inv a b (p58149 a b)
theorem p58151 : (c9967 a b) * TCGen.eval a b TCGen.B = (c9968 a b) := rfl
theorem p58152 : (c9968 a b) * TCGen.eval a b TCGen.b = (c9967 a b) := tc_inv a b (p58151 a b)
theorem p58153 : (c9968 a b) * TCGen.eval a b TCGen.a = (c9969 a b) := rfl
theorem p58154 : (c9969 a b) * TCGen.eval a b TCGen.A = (c9968 a b) := tc_inv a b (p58153 a b)
theorem p58155 : (c9969 a b) * TCGen.eval a b TCGen.b = (c9970 a b) := rfl
theorem p58156 : (c9970 a b) * TCGen.eval a b TCGen.B = (c9969 a b) := tc_inv a b (p58155 a b)
theorem p58157 : (c9970 a b) * TCGen.eval a b TCGen.a = (c9971 a b) := rfl
theorem p58158 : (c9971 a b) * TCGen.eval a b TCGen.A = (c9970 a b) := tc_inv a b (p58157 a b)
theorem p58159 : (c9971 a b) * TCGen.eval a b TCGen.B = (c8345 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c706 a b)) (p52495 a b)) (p6153 a b)) (p48760 a b)) (p48736 a b)) (p58145 a b)) (p58147 a b)) (p58149 a b)) (p58151 a b)) (p58153 a b)) (p58155 a b)) (p58157 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c706 a b)) (p2105 a b)) (p49954 a b)) (p42787 a b)) (p42785 a b)) rfl
theorem p58160 : (c8345 a b) * TCGen.eval a b TCGen.b = (c9971 a b) := tc_inv a b (p58159 a b)
theorem p58161 : (c7116 a b) * TCGen.eval a b TCGen.a = (c5268 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c706 a b)) (p52495 a b)) (p6153 a b)) (p6151 a b)) (p7726 a b)) (p2735 a b)) (p22247 a b)) (p22240 a b)) (p28447 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c706 a b)) (p2105 a b)) (p2107 a b)) (p2109 a b)) (p7411 a b)) (p40608 a b)) (p40620 a b)) (p19834 a b)) rfl
theorem p58162 : (c7116 a b) = (c9707 a b) := tc_col_i a b (p58161 a b) (p54854 a b) rfl
theorem p58163 : (c9707 a b) = (c7116 a b) := tc_sym (p58162 a b)
theorem p58164 : (c7116 a b) = (c9707 a b) := tc_sym (p58163 a b)
theorem p58165 : (c7116 a b) * TCGen.eval a b TCGen.a = (c5268 a b) := tc_cong a b (p58164 a b) (p54853 a b) rfl
theorem p58166 : (c5268 a b) * TCGen.eval a b TCGen.A = (c7116 a b) := tc_inv a b (p58165 a b)
theorem p58167 : (c7116 a b) = (c9707 a b) := tc_sym (p58163 a b)
theorem p58168 : (c9179 a b) = (c9706 a b) := tc_col a b (p58167 a b) (p49649 a b) (p54852 a b)
theorem p58169 : (c9706 a b) = (c9179 a b) := tc_sym (p58168 a b)
theorem p58170 : (c9179 a b) = (c9706 a b) := tc_sym (p58169 a b)
theorem p58171 : (c9417 a b) = (c9705 a b) := tc_col a b (p58170 a b) (p56601 a b) (p54850 a b)
theorem p58172 : (c9705 a b) = (c9417 a b) := tc_sym (p58171 a b)
theorem p58173 : (c9417 a b) = (c9705 a b) := tc_sym (p58172 a b)
theorem p58174 : (c9417 a b) * TCGen.eval a b TCGen.B = (c1662 a b) := tc_cong a b (p58173 a b) (p54848 a b) rfl
theorem p58175 : (c1662 a b) * TCGen.eval a b TCGen.b = (c9417 a b) := tc_inv a b (p58174 a b)
theorem p58176 : (c9090 a b) * TCGen.eval a b TCGen.b = (c8346 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c706 a b)) (p52495 a b)) (p6153 a b)) (p7869 a b)) (p6965 a b)) (p50438 a b)) (p50440 a b)) (p44451 a b)) (p47707 a b)) (p47705 a b)) (p50385 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c706 a b)) (p57907 a b)) (p57971 a b)) (p56668 a b)) (p49954 a b)) (p42787 a b)) rfl
theorem p58177 : (c8346 a b) * TCGen.eval a b TCGen.B = (c9090 a b) := tc_inv a b (p58176 a b)
theorem p58178 : (c9864 a b) * TCGen.eval a b TCGen.B = (c9972 a b) := rfl
theorem p58179 : (c9972 a b) * TCGen.eval a b TCGen.b = (c9864 a b) := tc_inv a b (p58178 a b)
theorem p58180 : (c9972 a b) * TCGen.eval a b TCGen.B = (c9973 a b) := rfl
theorem p58182 : (c9973 a b) * TCGen.eval a b TCGen.B = (c9907 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c706 a b)) (p52495 a b)) (p24043 a b)) (p6964 a b)) (p7870 a b)) (p48760 a b)) (p48736 a b)) (p37543 a b)) (p16489 a b)) (p56746 a b)) (p58178 a b)) (p58180 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c706 a b)) (p2105 a b)) (p56667 a b)) (p57970 a b)) (p58038 a b)) rfl
theorem p58183 : (c9907 a b) * TCGen.eval a b TCGen.b = (c9973 a b) := tc_inv a b (p58182 a b)
theorem p58184 : (c9629 a b) * TCGen.eval a b TCGen.b = (c9864 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c707 a b)) (p2107 a b)) (p21247 a b)) (p20674 a b)) (p2234 a b)) (p50882 a b)) (p25163 a b)) (p54074 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c707 a b)) (p2106 a b)) (p57907 a b)) (p58038 a b)) (p57438 a b)) rfl
theorem p58185 : (c9629 a b) = (c9972 a b) := tc_col_i a b (p58184 a b) (p58178 a b) rfl
theorem p58186 : (c9972 a b) = (c9629 a b) := tc_sym (p58185 a b)
theorem p58187 : (c9629 a b) = (c9972 a b) := tc_sym (p58186 a b)
theorem p58188 : (c9629 a b) * TCGen.eval a b TCGen.b = (c9864 a b) := tc_cong a b (p58187 a b) (p58179 a b) rfl
theorem p58189 : (c9864 a b) * TCGen.eval a b TCGen.B = (c9629 a b) := tc_inv a b (p58188 a b)
theorem p58190 : (c9629 a b) = (c9972 a b) := tc_sym (p58186 a b)
theorem p58191 : (c9629 a b) * TCGen.eval a b TCGen.B = (c9973 a b) := tc_cong a b (p58190 a b) (p58180 a b) rfl
theorem p58192 : (c9973 a b) * TCGen.eval a b TCGen.b = (c9629 a b) := tc_inv a b (p58191 a b)
theorem p58193 : (c9480 a b) * TCGen.eval a b TCGen.a = (c9974 a b) := rfl
theorem p58194 : (c9974 a b) * TCGen.eval a b TCGen.A = (c9480 a b) := tc_inv a b (p58193 a b)
theorem p58195 : (c9974 a b) * TCGen.eval a b TCGen.B = (c5851 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c707 a b)) (p2107 a b)) (p42682 a b)) (p42789 a b)) (p42787 a b)) (p52598 a b)) (p52614 a b)) (p58193 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c707 a b)) (p56667 a b)) (p57967 a b)) (p49930 a b)) (p49932 a b)) (p39769 a b)) (p23411 a b)) (p35402 a b)) (p23524 a b)) rfl
theorem p58197 : (c2774 a b) * TCGen.eval a b TCGen.B = (c7776 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c707 a b)) (p2107 a b)) (p42682 a b)) (p8045 a b)) (p8050 a b)) (p39527 a b)) (p4806 a b)) (p4804 a b)) (p40854 a b)) (p51128 a b)) (p9171 a b)) (p9173 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c707 a b)) (p56667 a b)) (p57970 a b)) (p58038 a b)) (p58048 a b)) rfl
theorem p58198 : (c7776 a b) * TCGen.eval a b TCGen.b = (c2774 a b) := tc_inv a b (p58197 a b)
theorem p58199 : (c9437 a b) * TCGen.eval a b TCGen.a = (c9975 a b) := rfl
theorem p58200 : (c9975 a b) * TCGen.eval a b TCGen.A = (c9437 a b) := tc_inv a b (p58199 a b)
theorem p58201 : (c9975 a b) * TCGen.eval a b TCGen.b = (c9976 a b) := rfl
theorem p58202 : (c9976 a b) * TCGen.eval a b TCGen.B = (c9975 a b) := tc_inv a b (p58201 a b)
theorem p58203 : (c9976 a b) * TCGen.eval a b TCGen.a = (c9653 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c707 a b)) (p2107 a b)) (p21247 a b)) (p20675 a b)) (p54004 a b)) (p30952 a b)) (p2927 a b)) (p2929 a b)) (p54726 a b)) (p58199 a b)) (p58201 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c707 a b)) (p56667 a b)) (p57967 a b)) (p54954 a b)) (p7244 a b)) (p54253 a b)) rfl
theorem p58204 : (c9653 a b) * TCGen.eval a b TCGen.A = (c9976 a b) := tc_inv a b (p58203 a b)
theorem p58205 : (c9926 a b) * TCGen.eval a b TCGen.b = (c9977 a b) := rfl
theorem p58206 : (c9977 a b) * TCGen.eval a b TCGen.B = (c9926 a b) := tc_inv a b (p58205 a b)
theorem p58207 : (c9977 a b) * TCGen.eval a b TCGen.A = (c2207 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c707 a b)) (p2107 a b)) (p21247 a b)) (p30548 a b)) (p54021 a b)) (p3916 a b)) (p14584 a b)) (p28439 a b)) (p51523 a b)) (p57613 a b)) (p58205 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c707 a b)) (p2106 a b)) (p52495 a b)) (p24043 a b)) (p6963 a b)) (p6961 a b)) rfl
theorem p58209 : (c9480 a b) * TCGen.eval a b TCGen.B = (c9978 a b) := rfl
theorem p58210 : (c9978 a b) * TCGen.eval a b TCGen.b = (c9480 a b) := tc_inv a b (p58209 a b)
theorem p58211 : (c9978 a b) * TCGen.eval a b TCGen.a = (c9979 a b) := rfl
theorem p58212 : (c9979 a b) * TCGen.eval a b TCGen.A = (c9978 a b) := tc_inv a b (p58211 a b)
theorem p58213 : (c9979 a b) * TCGen.eval a b TCGen.a = (c9856 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c708 a b)) (p42682 a b)) (p42789 a b)) (p42787 a b)) (p52598 a b)) (p52614 a b)) (p58209 a b)) (p58211 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c708 a b)) (p21247 a b)) (p30548 a b)) (p54010 a b)) (p56669 a b)) rfl
theorem p58214 : (c9856 a b) * TCGen.eval a b TCGen.A = (c9979 a b) := tc_inv a b (p58213 a b)
theorem p58215 : (c9090 a b) * TCGen.eval a b TCGen.a = (c8784 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c708 a b)) (p42682 a b)) (p42789 a b)) (p47702 a b)) (p50385 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c708 a b)) (p2109 a b)) (p7414 a b)) (p20653 a b)) (p19286 a b)) (p19294 a b)) (p11185 a b)) (p35758 a b)) (p35607 a b)) (p34312 a b)) (p57168 a b)) (p46531 a b)) rfl
theorem p58216 : (c8784 a b) * TCGen.eval a b TCGen.A = (c9090 a b) := tc_inv a b (p58215 a b)
theorem p58217 : (c8785 a b) * TCGen.eval a b TCGen.B = (c7732 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c708 a b)) (p42682 a b)) (p42789 a b)) (p42787 a b)) (p58177 a b)) (p58215 a b)) (p46530 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c708 a b)) (p21247 a b)) (p20674 a b)) (p20653 a b)) (p19286 a b)) (p19291 a b)) (p11220 a b)) (p35758 a b)) (p35607 a b)) (p34283 a b)) rfl
theorem p58218 : (c7732 a b) * TCGen.eval a b TCGen.b = (c8785 a b) := tc_inv a b (p58217 a b)
theorem p58219 : (c9433 a b) * TCGen.eval a b TCGen.a = (c6760 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c708 a b)) (p42682 a b)) (p8046 a b)) (p22404 a b)) (p9960 a b)) (p52492 a b)) (p49357 a b)) (p52149 a b)) (p52147 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c708 a b)) (p2109 a b)) (p2111 a b)) (p2158 a b)) (p14185 a b)) (p14183 a b)) (p54943 a b)) (p27269 a b)) rfl
theorem p58220 : (c6760 a b) * TCGen.eval a b TCGen.A = (c9433 a b) := tc_inv a b (p58219 a b)
theorem p58221 : (c5772 a b) * TCGen.eval a b TCGen.b = (c9980 a b) := rfl
theorem p58222 : (c9980 a b) * TCGen.eval a b TCGen.B = (c5772 a b) := tc_inv a b (p58221 a b)
theorem p58223 : (c9980 a b) * TCGen.eval a b TCGen.a = (c9981 a b) := rfl
theorem p58224 : (c9981 a b) * TCGen.eval a b TCGen.A = (c9980 a b) := tc_inv a b (p58223 a b)
theorem p58225 : (c9981 a b) * TCGen.eval a b TCGen.b = (c9982 a b) := rfl
theorem p58226 : (c9982 a b) * TCGen.eval a b TCGen.B = (c9981 a b) := tc_inv a b (p58225 a b)
theorem p58227 : (c9982 a b) * TCGen.eval a b TCGen.b = (c5137 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c710 a b)) (p8564 a b)) (p17407 a b)) (p17405 a b)) (p37048 a b)) (p23144 a b)) (p58221 a b)) (p58223 a b)) (p58225 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c710 a b)) (p17235 a b)) (p17972 a b)) (p17970 a b)) rfl
theorem p58228 : (c5137 a b) * TCGen.eval a b TCGen.B = (c9982 a b) := tc_inv a b (p58227 a b)
theorem p58229 : (c5771 a b) * TCGen.eval a b TCGen.B = (c9983 a b) := rfl
theorem p58230 : (c9983 a b) * TCGen.eval a b TCGen.b = (c5771 a b) := tc_inv a b (p58229 a b)
theorem p58231 : (c9983 a b) * TCGen.eval a b TCGen.B = (c9984 a b) := rfl
theorem p58232 : (c9984 a b) * TCGen.eval a b TCGen.b = (c9983 a b) := tc_inv a b (p58231 a b)
theorem p58233 : (c9984 a b) * TCGen.eval a b TCGen.a = (c9985 a b) := rfl
theorem p58234 : (c9985 a b) * TCGen.eval a b TCGen.A = (c9984 a b) := tc_inv a b (p58233 a b)
theorem p58235 : (c9985 a b) * TCGen.eval a b TCGen.B = (c8923 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c710 a b)) (p8564 a b)) (p6173 a b)) (p41729 a b)) (p37048 a b)) (p58229 a b)) (p58231 a b)) (p58233 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c710 a b)) (p2115 a b)) (p29165 a b)) (p17970 a b)) (p47371 a b)) rfl
theorem p58236 : (c8923 a b) * TCGen.eval a b TCGen.b = (c9985 a b) := tc_inv a b (p58235 a b)
theorem p58237 : (c7295 a b) * TCGen.eval a b TCGen.A = (c2341 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c710 a b)) (p8564 a b)) (p17407 a b)) (p37043 a b)) (p30092 a b)) (p30115 a b)) (p5872 a b)) (p6079 a b)) (p52796 a b)) (p57223 a b)) (p31772 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c710 a b)) (p17235 a b)) (p21835 a b)) (p41449 a b)) (p7543 a b)) (p7541 a b)) rfl
theorem p58238 : (c2341 a b) * TCGen.eval a b TCGen.a = (c7295 a b) := tc_inv a b (p58237 a b)
theorem p58239 : (c7480 a b) * TCGen.eval a b TCGen.a = (c7520 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c711 a b)) (p21783 a b)) (p21853 a b)) (p53517 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c711 a b)) (p29165 a b)) (p17970 a b)) (p35559 a b)) (p35561 a b)) (p11196 a b)) (p34532 a b)) (p11067 a b)) (p34519 a b)) rfl
theorem p58240 : (c7520 a b) * TCGen.eval a b TCGen.A = (c7480 a b) := tc_inv a b (p58239 a b)
theorem p58241 : (c9058 a b) * TCGen.eval a b TCGen.a = (c9883 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c711 a b)) (p21783 a b)) (p21853 a b)) (p53511 a b)) (p48017 a b)) (p20697 a b)) (p42918 a b)) (p49158 a b)) (p49163 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c711 a b)) (p29165 a b)) (p17970 a b)) (p35559 a b)) (p14888 a b)) (p57751 a b)) (p57286 a b)) (p57283 a b)) rfl
theorem p58242 : (c9883 a b) * TCGen.eval a b TCGen.A = (c9058 a b) := tc_inv a b (p58241 a b)
theorem p58243 : (c9159 a b) * TCGen.eval a b TCGen.a = (c9986 a b) := rfl
theorem p58244 : (c9986 a b) * TCGen.eval a b TCGen.A = (c9159 a b) := tc_inv a b (p58243 a b)
theorem p58245 : (c9986 a b) * TCGen.eval a b TCGen.b = (c6730 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c711 a b)) (p21783 a b)) (p21853 a b)) (p53514 a b)) (p40232 a b)) (p49423 a b)) (p58243 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c711 a b)) (p2116 a b)) (p17235 a b)) (p17233 a b)) (p17231 a b)) (p17229 a b)) (p26758 a b)) (p26684 a b)) (p55182 a b)) (p27133 a b)) rfl
theorem p58246 : (c6730 a b) * TCGen.eval a b TCGen.B = (c9986 a b) := tc_inv a b (p58245 a b)
theorem p58247 : (c7520 a b) * TCGen.eval a b TCGen.B = (c9739 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c711 a b)) (p21783 a b)) (p21853 a b)) (p53517 a b)) (p34502 a b)) (p34501 a b)) (p58239 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c711 a b)) (p21783 a b)) (p10032 a b)) (p53471 a b)) (p8628 a b)) (p8627 a b)) (p8629 a b)) (p55170 a b)) (p57715 a b)) (p57714 a b)) rfl
theorem p58248 : (c9739 a b) * TCGen.eval a b TCGen.b = (c7520 a b) := tc_inv a b (p58247 a b)
theorem p58249 : (c9986 a b) * TCGen.eval a b TCGen.B = (c9604 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c711 a b)) (p21783 a b)) (p21853 a b)) (p53517 a b)) (p33250 a b)) (p49423 a b)) (p58243 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c711 a b)) (p29165 a b)) (p17971 a b)) (p17233 a b)) (p17231 a b)) (p27179 a b)) (p41458 a b)) (p26684 a b)) (p55182 a b)) (p53856 a b)) rfl
theorem p58250 : (c9604 a b) * TCGen.eval a b TCGen.b = (c9986 a b) := tc_inv a b (p58249 a b)
theorem p58251 : (c8160 a b) * TCGen.eval a b TCGen.a = (c9982 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c711 a b)) (p21783 a b)) (p10032 a b)) (p9855 a b)) (p8624 a b)) (p8575 a b)) (p8617 a b)) (p8621 a b)) (p24855 a b)) (p25835 a b)) (p16083 a b)) (p42107 a b)) (p42113 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c711 a b)) (p29165 a b)) (p17970 a b)) (p58228 a b)) rfl
theorem p58252 : (c9982 a b) * TCGen.eval a b TCGen.A = (c8160 a b) := tc_inv a b (p58251 a b)
theorem p58253 : (c9959 a b) * TCGen.eval a b TCGen.A = (c1135 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c711 a b)) (p21783 a b)) (p10032 a b)) (p53471 a b)) (p8629 a b)) (p54625 a b)) (p58023 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c711 a b)) (p2116 a b)) (p8564 a b)) (p6173 a b)) (p17179 a b)) (p6971 a b)) (p41319 a b)) (p17567 a b)) (p16070 a b)) (p41914 a b)) rfl
theorem p58254 : (c9959 a b) = (c8197 a b) := tc_col_i a b (p58253 a b) (p41934 a b) rfl
theorem p58255 : (c8197 a b) = (c9959 a b) := tc_sym (p58254 a b)
theorem p58256 : (c9959 a b) = (c8197 a b) := tc_sym (p58255 a b)
theorem p58257 : (c8197 a b) = (c9959 a b) := tc_sym (p58256 a b)
theorem p58258 : (c8197 a b) * TCGen.eval a b TCGen.b = (c9944 a b) := tc_cong a b (p58257 a b) (p58025 a b) rfl
theorem p58259 : (c9944 a b) * TCGen.eval a b TCGen.B = (c8197 a b) := tc_inv a b (p58258 a b)
theorem p58260 : (c8197 a b) = (c9959 a b) := tc_sym (p58256 a b)
theorem p58261 : (c8197 a b) * TCGen.eval a b TCGen.B = (c9684 a b) := tc_cong a b (p58260 a b) (p58024 a b) rfl
theorem p58262 : (c9684 a b) * TCGen.eval a b TCGen.b = (c8197 a b) := tc_inv a b (p58261 a b)
theorem p58263 : (c9985 a b) * TCGen.eval a b TCGen.b = (c9982 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c711 a b)) (p21783 a b)) (p10032 a b)) (p10043 a b)) (p29200 a b)) (p48482 a b)) (p46468 a b)) (p46466 a b)) (p46457 a b)) (p47374 a b)) (p58236 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c711 a b)) (p2116 a b)) (p17235 a b)) (p17972 a b)) (p17970 a b)) (p58228 a b)) rfl
theorem p58264 : (c9985 a b) = (c9981 a b) := tc_col_i a b (p58263 a b) (p58226 a b) rfl
theorem p58265 : (c9981 a b) = (c9985 a b) := tc_sym (p58264 a b)
theorem p58266 : (c9985 a b) = (c9981 a b) := tc_sym (p58265 a b)
theorem p58267 : (c9981 a b) = (c9985 a b) := tc_sym (p58266 a b)
theorem p58268 : (c9980 a b) = (c9984 a b) := tc_col a b (p58267 a b) (p58224 a b) (p58234 a b)
theorem p58269 : (c9984 a b) = (c9980 a b) := tc_sym (p58268 a b)
theorem p58270 : (c9981 a b) = (c9985 a b) := tc_sym (p58266 a b)
theorem p58271 : (c9981 a b) * TCGen.eval a b TCGen.B = (c8923 a b) := tc_cong a b (p58270 a b) (p58235 a b) rfl
theorem p58272 : (c8923 a b) * TCGen.eval a b TCGen.b = (c9981 a b) := tc_inv a b (p58271 a b)
theorem p58273 : (c9980 a b) = (c9984 a b) := tc_sym (p58269 a b)
theorem p58274 : (c9980 a b) * TCGen.eval a b TCGen.b = (c9983 a b) := tc_cong a b (p58273 a b) (p58232 a b) rfl
theorem p58275 : (c9983 a b) * TCGen.eval a b TCGen.B = (c9980 a b) := tc_inv a b (p58274 a b)
theorem p58276 : (c9872 a b) * TCGen.eval a b TCGen.a = (c7182 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c712 a b)) (p2118 a b)) (p21783 a b)) (p10031 a b)) (p48482 a b)) (p46461 a b)) (p51379 a b)) (p56879 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c712 a b)) (p2119 a b)) (p48032 a b)) (p6167 a b)) (p56824 a b)) rfl
theorem p58277 : (c9872 a b) = (c8989 a b) := tc_col_i a b (p58276 a b) (p56836 a b) rfl
theorem p58278 : (c8989 a b) = (c9872 a b) := tc_sym (p58277 a b)
theorem p58279 : (c9872 a b) = (c8989 a b) := tc_sym (p58278 a b)
theorem p58280 : (c8989 a b) = (c9872 a b) := tc_sym (p58279 a b)
theorem p58281 : (c9023 a b) = (c8137 a b) := tc_col a b (p58280 a b) (p47991 a b) (p56878 a b)
theorem p58282 : (c8137 a b) = (c9023 a b) := tc_sym (p58281 a b)
theorem p58283 : (c9023 a b) = (c8137 a b) := tc_sym (p58282 a b)
theorem p58284 : (c8989 a b) = (c9872 a b) := tc_sym (p58279 a b)
theorem p58285 : (c9005 a b) = (c9871 a b) := tc_col a b (p58284 a b) (p56846 a b) (p56877 a b)
theorem p58286 : (c9871 a b) = (c9005 a b) := tc_sym (p58285 a b)
theorem p58287 : (c8137 a b) = (c9023 a b) := tc_sym (p58283 a b)
theorem p58288 : (c8137 a b) * TCGen.eval a b TCGen.a = (c8989 a b) := tc_cong a b (p58287 a b) (p47992 a b) rfl
theorem p58289 : (c8989 a b) * TCGen.eval a b TCGen.A = (c8137 a b) := tc_inv a b (p58288 a b)
theorem p58290 : (c9005 a b) = (c9871 a b) := tc_sym (p58286 a b)
theorem p58291 : (c9005 a b) * TCGen.eval a b TCGen.a = (c7744 a b) := tc_cong a b (p58290 a b) (p57163 a b) rfl
theorem p58292 : (c7744 a b) * TCGen.eval a b TCGen.A = (c9005 a b) := tc_inv a b (p58291 a b)
theorem p58293 : (c9005 a b) = (c9871 a b) := tc_sym (p58286 a b)
theorem p58294 : (c9005 a b) * TCGen.eval a b TCGen.A = (c9858 a b) := tc_cong a b (p58293 a b) (p56875 a b) rfl
theorem p58295 : (c9858 a b) * TCGen.eval a b TCGen.a = (c9005 a b) := tc_inv a b (p58294 a b)
theorem p58296 : (c9723 a b) * TCGen.eval a b TCGen.b = (c8166 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c712 a b)) (p2118 a b)) (p29165 a b)) (p17971 a b)) (p21835 a b)) (p21837 a b)) (p26703 a b)) (p54938 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c712 a b)) (p48017 a b)) (p20696 a b)) (p43935 a b)) (p41699 a b)) rfl
theorem p58297 : (c9723 a b) = (c8453 a b) := tc_col_i a b (p58296 a b) (p43994 a b) rfl
theorem p58298 : (c8453 a b) = (c9723 a b) := tc_sym (p58297 a b)
theorem p58299 : (c9723 a b) = (c8453 a b) := tc_sym (p58298 a b)
theorem p58300 : (c8453 a b) = (c9723 a b) := tc_sym (p58299 a b)
theorem p58301 : (c8453 a b) * TCGen.eval a b TCGen.A = (c6694 a b) := tc_cong a b (p58300 a b) (p54937 a b) rfl
theorem p58302 : (c6694 a b) * TCGen.eval a b TCGen.a = (c8453 a b) := tc_inv a b (p58301 a b)
theorem p58303 : (c8453 a b) = (c9723 a b) := tc_sym (p58299 a b)
theorem p58304 : (c8454 a b) = (c9722 a b) := tc_col a b (p58303 a b) (p43580 a b) (p54936 a b)
theorem p58305 : (c9722 a b) = (c8454 a b) := tc_sym (p58304 a b)
theorem p58306 : (c8454 a b) = (c9722 a b) := tc_sym (p58305 a b)
theorem p58307 : (c9123 a b) = (c9721 a b) := tc_col a b (p58306 a b) (p49184 a b) (p54934 a b)
theorem p58308 : (c9721 a b) = (c9123 a b) := tc_sym (p58307 a b)
theorem p58309 : (c9123 a b) = (c9721 a b) := tc_sym (p58308 a b)
theorem p58310 : (c9123 a b) * TCGen.eval a b TCGen.B = (c7265 a b) := tc_cong a b (p58309 a b) (p56786 a b) rfl
theorem p58311 : (c7265 a b) * TCGen.eval a b TCGen.b = (c9123 a b) := tc_inv a b (p58310 a b)
theorem p58312 : (c8454 a b) * TCGen.eval a b TCGen.B = (c8165 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c712 a b)) (p2118 a b)) (p2116 a b)) (p17235 a b)) (p21835 a b)) (p41449 a b)) (p41435 a b)) (p58302 a b)) (p43580 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c712 a b)) (p2119 a b)) (p48053 a b)) (p43935 a b)) rfl
theorem p58313 : (c8454 a b) = (c8448 a b) := tc_col_i a b (p58312 a b) (p44006 a b) rfl
theorem p58314 : (c8448 a b) = (c8454 a b) := tc_sym (p58313 a b)
theorem p58315 : (c8454 a b) = (c8448 a b) := tc_sym (p58314 a b)
theorem p58316 : (c8448 a b) = (c8454 a b) := tc_sym (p58315 a b)
theorem p58317 : (c8449 a b) = (c8455 a b) := tc_col a b (p58316 a b) (p43568 a b) (p43582 a b)
theorem p58318 : (c8455 a b) = (c8449 a b) := tc_sym (p58317 a b)
theorem p58319 : (c8448 a b) = (c8454 a b) := tc_sym (p58315 a b)
theorem p58320 : (c9126 a b) = (c9123 a b) := tc_col a b (p58319 a b) (p49192 a b) (p49184 a b)
theorem p58321 : (c9123 a b) = (c9126 a b) := tc_sym (p58320 a b)
theorem p58322 : (c9126 a b) = (c9123 a b) := tc_sym (p58321 a b)
theorem p58323 : (c8448 a b) = (c8454 a b) := tc_sym (p58315 a b)
theorem p58324 : (c8448 a b) * TCGen.eval a b TCGen.b = (c8453 a b) := tc_cong a b (p58323 a b) (p43581 a b) rfl
theorem p58325 : (c8453 a b) * TCGen.eval a b TCGen.B = (c8448 a b) := tc_inv a b (p58324 a b)
theorem p58326 : (c8449 a b) = (c8455 a b) := tc_sym (p58318 a b)
theorem p58327 : (c8450 a b) = (c8456 a b) := tc_col a b (p58326 a b) (p43570 a b) (p43584 a b)
theorem p58328 : (c8456 a b) = (c8450 a b) := tc_sym (p58327 a b)
theorem p58329 : (c9123 a b) = (c9126 a b) := tc_sym (p58322 a b)
theorem p58330 : (c9123 a b) * TCGen.eval a b TCGen.a = (c8448 a b) := tc_cong a b (p58329 a b) (p49191 a b) rfl
theorem p58331 : (c8448 a b) * TCGen.eval a b TCGen.A = (c9123 a b) := tc_inv a b (p58330 a b)
theorem p58332 : (c9123 a b) * TCGen.eval a b TCGen.A = (c8450 a b) := tc_cong a b rfl (p52021 a b) (p58328 a b)
theorem p58333 : (c8450 a b) * TCGen.eval a b TCGen.a = (c9123 a b) := tc_inv a b (p58332 a b)
theorem p58334 : (c9123 a b) * TCGen.eval a b TCGen.A = (c8450 a b) := tc_inv a b (p58333 a b)
theorem p58335 : (c8450 a b) = (c8456 a b) := tc_sym (p58328 a b)
theorem p58336 : (c8450 a b) * TCGen.eval a b TCGen.B = (c2922 a b) := tc_cong a b (p58335 a b) (p47629 a b) rfl
theorem p58337 : (c2922 a b) * TCGen.eval a b TCGen.b = (c8450 a b) := tc_inv a b (p58336 a b)
theorem p58338 : (c9054 a b) * TCGen.eval a b TCGen.a = (c2505 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c712 a b)) (p2118 a b)) (p21783 a b)) (p21853 a b)) (p53514 a b)) (p33142 a b)) (p12813 a b)) (p40964 a b)) (p40966 a b)) (p39601 a b)) (p48360 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c712 a b)) (p48017 a b)) (p43929 a b)) (p49157 a b)) (p42919 a b)) (p10671 a b)) rfl
theorem p58339 : (c9054 a b) = (c2504 a b) := tc_col_i a b (p58338 a b) (p8194 a b) rfl
theorem p58340 : (c2504 a b) = (c9054 a b) := tc_sym (p58339 a b)
theorem p58341 : (c9054 a b) = (c2504 a b) := tc_sym (p58340 a b)
theorem p58342 : (c2504 a b) = (c9054 a b) := tc_sym (p58341 a b)
theorem p58343 : (c2504 a b) * TCGen.eval a b TCGen.A = (c7968 a b) := tc_cong a b (p58342 a b) (p48361 a b) rfl
theorem p58344 : (c7968 a b) * TCGen.eval a b TCGen.a = (c2504 a b) := tc_inv a b (p58343 a b)
theorem p58345 : (c2504 a b) = (c9054 a b) := tc_sym (p58341 a b)
theorem p58346 : (c2504 a b) * TCGen.eval a b TCGen.b = (c7211 a b) := tc_cong a b (p58345 a b) (p48362 a b) rfl
theorem p58347 : (c7211 a b) * TCGen.eval a b TCGen.B = (c2504 a b) := tc_inv a b (p58346 a b)
theorem p58348 : (c7163 a b) * TCGen.eval a b TCGen.b = (c9987 a b) := rfl
theorem p58349 : (c9987 a b) * TCGen.eval a b TCGen.B = (c7163 a b) := tc_inv a b (p58348 a b)
theorem p58350 : (c9987 a b) * TCGen.eval a b TCGen.a = (c9988 a b) := rfl
theorem p58351 : (c9988 a b) * TCGen.eval a b TCGen.A = (c9987 a b) := tc_inv a b (p58350 a b)
theorem p58352 : (c9988 a b) * TCGen.eval a b TCGen.a = (c9989 a b) := rfl
theorem p58353 : (c9989 a b) * TCGen.eval a b TCGen.A = (c9988 a b) := tc_inv a b (p58352 a b)
theorem p58354 : (c9989 a b) * TCGen.eval a b TCGen.b = (c7737 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c712 a b)) (p2118 a b)) (p21783 a b)) (p10032 a b)) (p10043 a b)) (p54594 a b)) (p30321 a b)) (p30424 a b)) (p58348 a b)) (p58350 a b)) (p58352 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c712 a b)) (p48017 a b)) (p20696 a b)) (p43935 a b)) (p49126 a b)) (p34294 a b)) rfl
theorem p58355 : (c7737 a b) * TCGen.eval a b TCGen.B = (c9989 a b) := tc_inv a b (p58354 a b)
theorem p58356 : (c8764 a b) * TCGen.eval a b TCGen.A = (c9990 a b) := rfl
theorem p58357 : (c9990 a b) * TCGen.eval a b TCGen.a = (c8764 a b) := tc_inv a b (p58356 a b)
theorem p58359 : (c7115 a b) * TCGen.eval a b TCGen.B = (c9991 a b) := rfl
theorem p58360 : (c9991 a b) * TCGen.eval a b TCGen.b = (c7115 a b) := tc_inv a b (p58359 a b)
theorem p58361 : (c9991 a b) * TCGen.eval a b TCGen.a = (c9992 a b) := rfl
theorem p58362 : (c9992 a b) * TCGen.eval a b TCGen.A = (c9991 a b) := tc_inv a b (p58361 a b)
theorem p58363 : (c9992 a b) * TCGen.eval a b TCGen.a = (c9993 a b) := rfl
theorem p58364 : (c9993 a b) * TCGen.eval a b TCGen.A = (c9992 a b) := tc_inv a b (p58363 a b)
theorem p58365 : (c9993 a b) * TCGen.eval a b TCGen.B = (c9631 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c712 a b)) (p2118 a b)) (p21783 a b)) (p10031 a b)) (p29199 a b)) (p54594 a b)) (p30321 a b)) (p28442 a b)) (p58359 a b)) (p58361 a b)) (p58363 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c712 a b)) (p2119 a b)) (p48053 a b)) (p43935 a b)) (p49126 a b)) (p57265 a b)) rfl
theorem p58366 : (c9631 a b) * TCGen.eval a b TCGen.b = (c9993 a b) := tc_inv a b (p58365 a b)
theorem p58367 : (c9982 a b) * TCGen.eval a b TCGen.a = (c4544 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c712 a b)) (p2118 a b)) (p29165 a b)) (p17970 a b)) (p58228 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c712 a b)) (p2119 a b)) (p2121 a b)) (p48063 a b)) (p57275 a b)) (p57277 a b)) (p43775 a b)) (p3444 a b)) (p19786 a b)) (p35945 a b)) (p15451 a b)) (p43810 a b)) rfl
theorem p58368 : (c4544 a b) * TCGen.eval a b TCGen.A = (c9982 a b) := tc_inv a b (p58367 a b)
theorem p58369 : (c8718 a b) * TCGen.eval a b TCGen.a = (c9994 a b) := rfl
theorem p58370 : (c9994 a b) * TCGen.eval a b TCGen.A = (c8718 a b) := tc_inv a b (p58369 a b)
theorem p58371 : (c9994 a b) * TCGen.eval a b TCGen.B = (c9123 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c713 a b)) (p2121 a b)) (p48063 a b)) (p58369 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c713 a b)) (p48053 a b)) (p43935 a b)) (p44006 a b)) (p58331 a b)) rfl
theorem p58372 : (c9123 a b) * TCGen.eval a b TCGen.b = (c9994 a b) := tc_inv a b (p58371 a b)
theorem p58373 : (c9454 a b) * TCGen.eval a b TCGen.b = (c9995 a b) := rfl
theorem p58374 : (c9995 a b) * TCGen.eval a b TCGen.B = (c9454 a b) := tc_inv a b (p58373 a b)
theorem p58375 : (c9995 a b) * TCGen.eval a b TCGen.A = (c9996 a b) := rfl
theorem p58376 : (c9996 a b) * TCGen.eval a b TCGen.a = (c9995 a b) := tc_inv a b (p58375 a b)
theorem p58377 : (c9996 a b) * TCGen.eval a b TCGen.a = (c9881 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c713 a b)) (p2121 a b)) (p23245 a b)) (p56824 a b)) (p56836 a b)) (p56835 a b)) (p30477 a b)) (p51387 a b)) (p16503 a b)) (p16502 a b)) (p52214 a b)) (p58373 a b)) (p58375 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c713 a b)) (p2121 a b)) (p48063 a b)) (p57275 a b)) rfl
theorem p58378 : (c9995 a b) = (c9881 a b) := tc_col a b rfl (p58376 a b) (p58377 a b)
theorem p58379 : (c9881 a b) = (c9995 a b) := tc_sym (p58378 a b)
theorem p58380 : (c9995 a b) = (c9881 a b) := tc_sym (p58379 a b)
theorem p58381 : (c9881 a b) = (c9995 a b) := tc_sym (p58380 a b)
theorem p58382 : (c9881 a b) * TCGen.eval a b TCGen.A = (c9996 a b) := tc_cong a b (p58381 a b) (p58375 a b) rfl
theorem p58383 : (c9996 a b) * TCGen.eval a b TCGen.a = (c9881 a b) := tc_inv a b (p58382 a b)
theorem p58384 : (c9881 a b) = (c9995 a b) := tc_sym (p58380 a b)
theorem p58385 : (c9881 a b) * TCGen.eval a b TCGen.B = (c9454 a b) := tc_cong a b (p58384 a b) (p58374 a b) rfl
theorem p58386 : (c9454 a b) * TCGen.eval a b TCGen.b = (c9881 a b) := tc_inv a b (p58385 a b)
theorem p58387 : (c5814 a b) * TCGen.eval a b TCGen.a = (c9997 a b) := rfl
theorem p58388 : (c9997 a b) * TCGen.eval a b TCGen.A = (c5814 a b) := tc_inv a b (p58387 a b)
theorem p58389 : (c9997 a b) * TCGen.eval a b TCGen.b = (c9924 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c713 a b)) (p2121 a b)) (p23245 a b)) (p56824 a b)) (p48222 a b)) (p23271 a b)) (p58387 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c713 a b)) (p2120 a b)) (p48017 a b)) (p43929 a b)) (p49157 a b)) (p43906 a b)) (p44218 a b)) (p56039 a b)) (p16969 a b)) (p57565 a b)) rfl
theorem p58391 : (c9997 a b) * TCGen.eval a b TCGen.B = (c5259 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c713 a b)) (p2121 a b)) (p23245 a b)) (p6165 a b)) (p23269 a b)) (p23271 a b)) (p58387 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c713 a b)) (p48053 a b)) (p20695 a b)) (p43929 a b)) (p49157 a b)) (p42920 a b)) (p44078 a b)) (p56039 a b)) (p16969 a b)) (p50360 a b)) rfl
theorem p58392 : (c9997 a b) = (c9812 a b) := tc_col_i a b (p58391 a b) (p56350 a b) rfl
theorem p58393 : (c9812 a b) = (c9997 a b) := tc_sym (p58392 a b)
theorem p58394 : (c9997 a b) = (c9812 a b) := tc_sym (p58393 a b)
theorem p58395 : (c9812 a b) = (c9997 a b) := tc_sym (p58394 a b)
theorem p58396 : (c9812 a b) * TCGen.eval a b TCGen.A = (c5814 a b) := tc_cong a b (p58395 a b) (p58388 a b) rfl
theorem p58397 : (c5814 a b) * TCGen.eval a b TCGen.a = (c9812 a b) := tc_inv a b (p58396 a b)
theorem p58398 : (c9812 a b) = (c9997 a b) := tc_sym (p58394 a b)
theorem p58399 : (c9812 a b) * TCGen.eval a b TCGen.b = (c9924 a b) := tc_cong a b (p58398 a b) (p58389 a b) rfl
theorem p58400 : (c9924 a b) * TCGen.eval a b TCGen.B = (c9812 a b) := tc_inv a b (p58399 a b)
theorem p58401 : (c9292 a b) * TCGen.eval a b TCGen.A = (c9246 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c713 a b)) (p2121 a b)) (p2123 a b)) (p2125 a b)) (p31365 a b)) (p23233 a b)) (p50688 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c713 a b)) (p48053 a b)) (p20694 a b)) (p20692 a b)) (p20690 a b)) (p11220 a b)) (p11187 a b)) (p35851 a b)) (p15452 a b)) (p50364 a b)) rfl
theorem p58402 : (c9292 a b) = (c9953 a b) := tc_col_i a b (p58401 a b) (p58005 a b) rfl
theorem p58403 : (c9953 a b) = (c9292 a b) := tc_sym (p58402 a b)
theorem p58404 : (c9292 a b) = (c9953 a b) := tc_sym (p58403 a b)
theorem p58405 : (c9292 a b) * TCGen.eval a b TCGen.a = (c9093 a b) := tc_cong a b (p58404 a b) (p58007 a b) rfl
theorem p58406 : (c9093 a b) * TCGen.eval a b TCGen.A = (c9292 a b) := tc_inv a b (p58405 a b)
theorem p58407 : (c9292 a b) = (c9953 a b) := tc_sym (p58403 a b)
theorem p58408 : (c9292 a b) * TCGen.eval a b TCGen.A = (c9246 a b) := tc_cong a b (p58407 a b) (p58006 a b) rfl
theorem p58409 : (c9246 a b) * TCGen.eval a b TCGen.a = (c9292 a b) := tc_inv a b (p58408 a b)
theorem p58410 : (c9994 a b) * TCGen.eval a b TCGen.b = (c9998 a b) := rfl
theorem p58411 : (c9998 a b) * TCGen.eval a b TCGen.B = (c9994 a b) := tc_inv a b (p58410 a b)
theorem p58412 : (c9998 a b) * TCGen.eval a b TCGen.b = (c7265 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c713 a b)) (p2121 a b)) (p2123 a b)) (p48075 a b)) (p45891 a b)) (p58369 a b)) (p58410 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c713 a b)) (p2120 a b)) (p48017 a b)) (p20696 a b)) (p43935 a b)) (p41699 a b)) (p43994 a b)) (p58325 a b)) (p58331 a b)) (p58310 a b)) rfl
theorem p58414 : (c9994 a b) * TCGen.eval a b TCGen.a = (c9999 a b) := rfl
theorem p58415 : (c9999 a b) * TCGen.eval a b TCGen.A = (c9994 a b) := tc_inv a b (p58414 a b)
theorem p58417 : (c8239 a b) * TCGen.eval a b TCGen.a = (c9881 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c714 a b)) (p23245 a b)) (p6166 a b)) (p6168 a b)) (p41648 a b)) (p6973 a b)) (p41722 a b)) (p42218 a b)) (p42220 a b)) (p42222 a b)) (path_step a b (path_step a b (path_nil a b (c714 a b)) (p48063 a b)) (p57275 a b)) rfl
theorem p58418 : (c8239 a b) = (c9996 a b) := tc_col_i a b (p58417 a b) (p58382 a b) rfl
theorem p58419 : (c9996 a b) = (c8239 a b) := tc_sym (p58418 a b)
theorem p58420 : (c8239 a b) = (c9996 a b) := tc_sym (p58419 a b)
theorem p58421 : (c8239 a b) * TCGen.eval a b TCGen.a = (c9881 a b) := tc_cong a b (p58420 a b) (p58383 a b) rfl
theorem p58422 : (c9881 a b) * TCGen.eval a b TCGen.A = (c8239 a b) := tc_inv a b (p58421 a b)
theorem p58423 : (c3474 a b) * TCGen.eval a b TCGen.a = (c9615 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c714 a b)) (p23245 a b)) (p56824 a b)) (p48222 a b)) (p23271 a b)) (p48212 a b)) (p22193 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c714 a b)) (p48063 a b)) (p45890 a b)) (p48071 a b)) (p24370 a b)) (p53917 a b)) rfl
theorem p58424 : (c9615 a b) * TCGen.eval a b TCGen.A = (c3474 a b) := tc_inv a b (p58423 a b)
theorem p58425 : (c5814 a b) * TCGen.eval a b TCGen.B = (c10000 a b) := rfl
theorem p58426 : (c10000 a b) * TCGen.eval a b TCGen.b = (c5814 a b) := tc_inv a b (p58425 a b)
theorem p58427 : (c10000 a b) * TCGen.eval a b TCGen.B = (c10001 a b) := rfl
theorem p58428 : (c10001 a b) * TCGen.eval a b TCGen.b = (c10000 a b) := tc_inv a b (p58427 a b)
theorem p58429 : (c10001 a b) * TCGen.eval a b TCGen.a = (c10002 a b) := rfl
theorem p58430 : (c10002 a b) * TCGen.eval a b TCGen.A = (c10001 a b) := tc_inv a b (p58429 a b)
theorem p58431 : (c10002 a b) * TCGen.eval a b TCGen.B = (c10003 a b) := rfl
theorem p58432 : (c10003 a b) * TCGen.eval a b TCGen.b = (c10002 a b) := tc_inv a b (p58431 a b)
theorem p58433 : (c10003 a b) * TCGen.eval a b TCGen.B = (c6103 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c714 a b)) (p23245 a b)) (p6165 a b)) (p23269 a b)) (p23271 a b)) (p58425 a b)) (p58427 a b)) (p58429 a b)) (p58431 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c714 a b)) (p2123 a b)) (p48075 a b)) (p48071 a b)) rfl
theorem p58434 : (c6103 a b) * TCGen.eval a b TCGen.b = (c10003 a b) := tc_inv a b (p58433 a b)
theorem p58435 : (c9999 a b) * TCGen.eval a b TCGen.a = (c9881 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c714 a b)) (p23245 a b)) (p6166 a b)) (p48033 a b)) (p48053 a b)) (p20694 a b)) (p34292 a b)) (p49125 a b)) (p44006 a b)) (p43568 a b)) (p43570 a b)) (p58333 a b)) (p58372 a b)) (p58414 a b)) (path_step a b (path_step a b (path_nil a b (c714 a b)) (p48063 a b)) (p57275 a b)) rfl
theorem p58436 : (c9999 a b) = (c8239 a b) := tc_col_i a b (p58435 a b) (p58422 a b) rfl
theorem p58437 : (c8239 a b) = (c9999 a b) := tc_sym (p58436 a b)
theorem p58438 : (c9999 a b) = (c8239 a b) := tc_sym (p58437 a b)
theorem p58439 : (c8239 a b) = (c9999 a b) := tc_sym (p58438 a b)
theorem p58440 : (c8239 a b) * TCGen.eval a b TCGen.A = (c9994 a b) := tc_cong a b (p58439 a b) (p58415 a b) rfl
theorem p58441 : (c9994 a b) * TCGen.eval a b TCGen.a = (c8239 a b) := tc_inv a b (p58440 a b)
theorem p58442 : (c1739 a b) * TCGen.eval a b TCGen.b = (c10004 a b) := rfl
theorem p58443 : (c10004 a b) * TCGen.eval a b TCGen.B = (c1739 a b) := tc_inv a b (p58442 a b)
theorem p58444 : (c10004 a b) * TCGen.eval a b TCGen.A = (c10005 a b) := rfl
theorem p58446 : (c10005 a b) * TCGen.eval a b TCGen.b = (c10006 a b) := rfl
theorem p58448 : (c10006 a b) * TCGen.eval a b TCGen.a = (c10007 a b) := rfl
theorem p58449 : (c10007 a b) * TCGen.eval a b TCGen.A = (c10006 a b) := tc_inv a b (p58448 a b)
theorem p58450 : (c10007 a b) * TCGen.eval a b TCGen.b = (c2923 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c714 a b)) (p23245 a b)) (p56824 a b)) (p56836 a b)) (p47887 a b)) (p47962 a b)) (p58442 a b)) (p58444 a b)) (p58446 a b)) (p58448 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c714 a b)) (p48063 a b)) (p58369 a b)) (p58371 a b)) (p58334 a b)) (p58336 a b)) (p9603 a b)) rfl
theorem p58451 : (c2923 a b) * TCGen.eval a b TCGen.B = (c10007 a b) := tc_inv a b (p58450 a b)
theorem p58452 : (c9456 a b) * TCGen.eval a b TCGen.B = (c10008 a b) := rfl
theorem p58454 : (c10008 a b) * TCGen.eval a b TCGen.B = (c2492 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c714 a b)) (p23245 a b)) (p6165 a b)) (p23269 a b)) (p48223 a b)) (p30477 a b)) (p30475 a b)) (p55567 a b)) (p44965 a b)) (p55581 a b)) (p58452 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c714 a b)) (p2123 a b)) (p48075 a b)) (p45891 a b)) (p57275 a b)) (p57277 a b)) rfl
theorem p58455 : (c2492 a b) * TCGen.eval a b TCGen.b = (c10008 a b) := tc_inv a b (p58454 a b)
theorem p58456 : (c5706 a b) * TCGen.eval a b TCGen.a = (c10003 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c715 a b)) (p34489 a b)) (p31287 a b)) (p34470 a b)) (p22817 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c715 a b)) (p48075 a b)) (p48071 a b)) (p58434 a b)) rfl
theorem p58457 : (c10003 a b) * TCGen.eval a b TCGen.A = (c5706 a b) := tc_inv a b (p58456 a b)
theorem p58458 : (c9198 a b) * TCGen.eval a b TCGen.b = (c10009 a b) := rfl
theorem p58459 : (c10009 a b) * TCGen.eval a b TCGen.B = (c9198 a b) := tc_inv a b (p58458 a b)
theorem p58460 : (c10009 a b) * TCGen.eval a b TCGen.a = (c9908 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c715 a b)) (p34489 a b)) (p11072 a b)) (p34507 a b)) (p57843 a b)) (p49741 a b)) (p58458 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c715 a b)) (p2124 a b)) (p48063 a b)) (p57275 a b)) (p58385 a b)) (p57443 a b)) rfl
theorem p58461 : (c9908 a b) * TCGen.eval a b TCGen.A = (c10009 a b) := tc_inv a b (p58460 a b)
theorem p58462 : (c8470 a b) * TCGen.eval a b TCGen.B = (c10010 a b) := rfl
theorem p58463 : (c10010 a b) * TCGen.eval a b TCGen.b = (c8470 a b) := tc_inv a b (p58462 a b)
theorem p58464 : (c10010 a b) * TCGen.eval a b TCGen.a = (c10008 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c715 a b)) (p34489 a b)) (p31287 a b)) (p34476 a b)) (p57843 a b)) (p43873 a b)) (p58462 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c715 a b)) (p48075 a b)) (p45891 a b)) (p57275 a b)) (p57277 a b)) (p58455 a b)) rfl
theorem p58465 : (c10008 a b) * TCGen.eval a b TCGen.A = (c10010 a b) := tc_inv a b (p58464 a b)
theorem p58466 : (c9159 a b) * TCGen.eval a b TCGen.b = (c10011 a b) := rfl
theorem p58467 : (c10011 a b) * TCGen.eval a b TCGen.B = (c9159 a b) := tc_inv a b (p58466 a b)
theorem p58468 : (c10011 a b) * TCGen.eval a b TCGen.a = (c10012 a b) := rfl
theorem p58469 : (c10012 a b) * TCGen.eval a b TCGen.A = (c10011 a b) := tc_inv a b (p58468 a b)
theorem p58470 : (c10012 a b) * TCGen.eval a b TCGen.B = (c10013 a b) := rfl
theorem p58472 : (c10013 a b) * TCGen.eval a b TCGen.a = (c10014 a b) := rfl
theorem p58474 : (c10014 a b) * TCGen.eval a b TCGen.b = (c4525 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c715 a b)) (p34489 a b)) (p11072 a b)) (p34501 a b)) (p33250 a b)) (p49423 a b)) (p58466 a b)) (p58468 a b)) (p58470 a b)) (p58472 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c715 a b)) (p48075 a b)) (p48071 a b)) (p24370 a b)) (p24368 a b)) (p6693 a b)) (p38832 a b)) rfl
theorem p58476 : (c9645 a b) * TCGen.eval a b TCGen.A = (c2215 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c715 a b)) (p34489 a b)) (p11072 a b)) (p11070 a b)) (p35041 a b)) (p15280 a b)) (p15282 a b)) (p57697 a b)) (p55382 a b)) (p55362 a b)) (p55364 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c715 a b)) (p2124 a b)) (p23245 a b)) (p6165 a b)) (p14161 a b)) (p11981 a b)) rfl
theorem p58477 : (c2215 a b) * TCGen.eval a b TCGen.a = (c9645 a b) := tc_inv a b (p58476 a b)
theorem p58478 : (c10002 a b) * TCGen.eval a b TCGen.b = (c6102 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c715 a b)) (p34489 a b)) (p11072 a b)) (p34507 a b)) (p34477 a b)) (p34470 a b)) (p22487 a b)) (p11391 a b)) (p22814 a b)) (p58456 a b)) (p58432 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c715 a b)) (p2124 a b)) (p48063 a b)) (p45890 a b)) (p48071 a b)) (p24370 a b)) rfl
theorem p58479 : (c10002 a b) = (c9615 a b) := tc_col_i a b (p58478 a b) (p53917 a b) rfl
theorem p58480 : (c9615 a b) = (c10002 a b) := tc_sym (p58479 a b)
theorem p58481 : (c10002 a b) = (c9615 a b) := tc_sym (p58480 a b)
theorem p58482 : (c9615 a b) = (c10002 a b) := tc_sym (p58481 a b)
theorem p58483 : (c3474 a b) = (c10001 a b) := tc_col a b (p58482 a b) (p58424 a b) (p58430 a b)
theorem p58484 : (c10001 a b) = (c3474 a b) := tc_sym (p58483 a b)
theorem p58485 : (c9615 a b) = (c10002 a b) := tc_sym (p58481 a b)
theorem p58486 : (c9615 a b) * TCGen.eval a b TCGen.B = (c10003 a b) := tc_cong a b (p58485 a b) (p58431 a b) rfl
theorem p58487 : (c10003 a b) * TCGen.eval a b TCGen.b = (c9615 a b) := tc_inv a b (p58486 a b)
theorem p58488 : (c3474 a b) = (c10001 a b) := tc_sym (p58484 a b)
theorem p58489 : (c3474 a b) * TCGen.eval a b TCGen.b = (c10000 a b) := tc_cong a b (p58488 a b) (p58428 a b) rfl
theorem p58490 : (c10000 a b) * TCGen.eval a b TCGen.B = (c3474 a b) := tc_inv a b (p58489 a b)
theorem p58491 : (c10003 a b) * TCGen.eval a b TCGen.a = (c10015 a b) := rfl
theorem p58492 : (c10015 a b) * TCGen.eval a b TCGen.A = (c10003 a b) := tc_inv a b (p58491 a b)
theorem p58494 : (c7520 a b) * TCGen.eval a b TCGen.b = (c10016 a b) := rfl
theorem p58495 : (c10016 a b) * TCGen.eval a b TCGen.B = (c7520 a b) := tc_inv a b (p58494 a b)
theorem p58496 : (c10016 a b) * TCGen.eval a b TCGen.a = (c10017 a b) := rfl
theorem p58497 : (c10017 a b) * TCGen.eval a b TCGen.A = (c10016 a b) := tc_inv a b (p58496 a b)
theorem p58498 : (c10017 a b) * TCGen.eval a b TCGen.a = (c5756 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c716 a b)) (p2126 a b)) (p34489 a b)) (p11072 a b)) (p34501 a b)) (p58239 a b)) (p58494 a b)) (p58496 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c716 a b)) (p31365 a b)) (p31389 a b)) (p23111 a b)) (p23109 a b)) rfl
theorem p58499 : (c5756 a b) * TCGen.eval a b TCGen.A = (c10017 a b) := tc_inv a b (p58498 a b)
theorem p58500 : (c5706 a b) * TCGen.eval a b TCGen.A = (c10018 a b) := rfl
theorem p58501 : (c10018 a b) * TCGen.eval a b TCGen.a = (c5706 a b) := tc_inv a b (p58500 a b)
theorem p58503 : (c10015 a b) * TCGen.eval a b TCGen.b = (c10019 a b) := rfl
theorem p58505 : (c10019 a b) * TCGen.eval a b TCGen.A = (c10020 a b) := rfl
theorem p58507 : (c10020 a b) * TCGen.eval a b TCGen.b = (c9438 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c716 a b)) (p2126 a b)) (p48075 a b)) (p48071 a b)) (p58434 a b)) (p58491 a b)) (p58503 a b)) (p58505 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c716 a b)) (p31365 a b)) (p23233 a b)) (p50692 a b)) (p10984 a b)) (p45297 a b)) (p2929 a b)) (p54726 a b)) (p52156 a b)) rfl
theorem p58509 : (c7166 a b) * TCGen.eval a b TCGen.a = (c4050 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c718 a b)) (p2133 a b)) (p18268 a b)) (p20971 a b)) (p18287 a b)) (p56079 a b)) (p30434 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c718 a b)) (p18294 a b)) (p7981 a b)) (p7629 a b)) (p7627 a b)) (p21791 a b)) (p40093 a b)) (p40091 a b)) (p56220 a b)) (p56012 a b)) rfl
theorem p58510 : (c7166 a b) = (c9790 a b) := tc_col_i a b (p58509 a b) (p56212 a b) rfl
theorem p58511 : (c9790 a b) = (c7166 a b) := tc_sym (p58510 a b)
theorem p58512 : (c7166 a b) = (c9790 a b) := tc_sym (p58511 a b)
theorem p58513 : (c7166 a b) * TCGen.eval a b TCGen.a = (c4050 a b) := tc_cong a b (p58512 a b) (p56213 a b) rfl
theorem p58514 : (c4050 a b) * TCGen.eval a b TCGen.A = (c7166 a b) := tc_inv a b (p58513 a b)
theorem p58515 : (c9094 a b) * TCGen.eval a b TCGen.a = (c8606 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c720 a b)) (p18238 a b)) (p2504 a b)) (p1369 a b)) (p7830 a b)) (p7986 a b)) (p48864 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c720 a b)) (p19111 a b)) (p2323 a b)) (p2325 a b)) (p19552 a b)) (p28765 a b)) (p4348 a b)) (p4350 a b)) (p37946 a b)) (p46435 a b)) rfl
theorem p58516 : (c8606 a b) * TCGen.eval a b TCGen.A = (c9094 a b) := tc_inv a b (p58515 a b)
theorem p58517 : (c7377 a b) * TCGen.eval a b TCGen.a = (c10021 a b) := rfl
theorem p58518 : (c10021 a b) * TCGen.eval a b TCGen.A = (c7377 a b) := tc_inv a b (p58517 a b)
theorem p58519 : (c10021 a b) * TCGen.eval a b TCGen.b = (c9328 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c723 a b)) (p18826 a b)) (p6039 a b)) (p10683 a b)) (p10137 a b)) (p18646 a b)) (p2988 a b)) (p2986 a b)) (p32586 a b)) (p58517 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c723 a b)) (p19248 a b)) (p19688 a b)) (p8025 a b)) (p19675 a b)) (p50984 a b)) (p50986 a b)) rfl
theorem p58520 : (c9328 a b) * TCGen.eval a b TCGen.B = (c10021 a b) := tc_inv a b (p58519 a b)
theorem p58521 : (c9458 a b) * TCGen.eval a b TCGen.B = (c2441 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c725 a b)) (p16408 a b)) (p29477 a b)) (p36756 a b)) (p12667 a b)) (p37034 a b)) (p12357 a b)) (p12355 a b)) (p52226 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c725 a b)) (p2149 a b)) (p21313 a b)) (p28838 a b)) rfl
theorem p58522 : (c9458 a b) = (c9094 a b) := tc_col_i a b (p58521 a b) (p48864 a b) rfl
theorem p58523 : (c9094 a b) = (c9458 a b) := tc_sym (p58522 a b)
theorem p58524 : (c9458 a b) = (c9094 a b) := tc_sym (p58523 a b)
theorem p58525 : (c9094 a b) = (c9458 a b) := tc_sym (p58524 a b)
theorem p58526 : (c9094 a b) * TCGen.eval a b TCGen.A = (c3731 a b) := tc_cong a b (p58525 a b) (p52227 a b) rfl
theorem p58527 : (c3731 a b) * TCGen.eval a b TCGen.a = (c9094 a b) := tc_inv a b (p58526 a b)
theorem p58528 : (c9094 a b) = (c9458 a b) := tc_sym (p58524 a b)
theorem p58529 : (c9095 a b) = (c9459 a b) := tc_col a b (p58528 a b) (p48866 a b) (p52228 a b)
theorem p58530 : (c9459 a b) = (c9095 a b) := tc_sym (p58529 a b)
theorem p58531 : (c9095 a b) = (c9459 a b) := tc_sym (p58530 a b)
theorem p58532 : (c9587 a b) = (c9460 a b) := tc_col a b (p58531 a b) (p53664 a b) (p52230 a b)
theorem p58533 : (c9460 a b) = (c9587 a b) := tc_sym (p58532 a b)
theorem p58534 : (c9587 a b) = (c9460 a b) := tc_sym (p58533 a b)
theorem p58535 : (c9460 a b) = (c9587 a b) := tc_sym (p58534 a b)
theorem p58536 : (c9460 a b) * TCGen.eval a b TCGen.a = (c9095 a b) := tc_cong a b (p58535 a b) (p53665 a b) rfl
theorem p58537 : (c9095 a b) * TCGen.eval a b TCGen.A = (c9460 a b) := tc_inv a b (p58536 a b)
theorem p58538 : (c9460 a b) = (c9587 a b) := tc_sym (p58534 a b)
theorem p58539 : (c9460 a b) * TCGen.eval a b TCGen.A = (c7795 a b) := tc_cong a b (p58538 a b) (p53656 a b) rfl
theorem p58540 : (c7795 a b) * TCGen.eval a b TCGen.a = (c9460 a b) := tc_inv a b (p58539 a b)
theorem p58541 : (c8237 a b) * TCGen.eval a b TCGen.B = (c8353 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c725 a b)) (p16408 a b)) (p29477 a b)) (p36756 a b)) (p36752 a b)) (p36753 a b)) (p12667 a b)) (p17615 a b)) (p48505 a b)) (p48504 a b)) (p42218 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c725 a b)) (p16408 a b)) (p21328 a b)) (p42891 a b)) (p42889 a b)) (p42888 a b)) rfl
theorem p58542 : (c8237 a b) = (c8482 a b) := tc_col_i a b (p58541 a b) (p43898 a b) rfl
theorem p58543 : (c8482 a b) = (c8237 a b) := tc_sym (p58542 a b)
theorem p58544 : (c8237 a b) = (c8482 a b) := tc_sym (p58543 a b)
theorem p58545 : (c8237 a b) * TCGen.eval a b TCGen.b = (c5443 a b) := tc_cong a b (p58544 a b) (p43900 a b) rfl
theorem p58546 : (c5443 a b) * TCGen.eval a b TCGen.B = (c8237 a b) := tc_inv a b (p58545 a b)
theorem p58547 : (c8237 a b) = (c8482 a b) := tc_sym (p58543 a b)
theorem p58548 : (c8237 a b) * TCGen.eval a b TCGen.B = (c8353 a b) := tc_cong a b (p58547 a b) (p43899 a b) rfl
theorem p58549 : (c8353 a b) * TCGen.eval a b TCGen.b = (c8237 a b) := tc_inv a b (p58548 a b)
theorem p58550 : (c9358 a b) * TCGen.eval a b TCGen.a = (c10022 a b) := rfl
theorem p58551 : (c10022 a b) * TCGen.eval a b TCGen.A = (c9358 a b) := tc_inv a b (p58550 a b)
theorem p58552 : (c10022 a b) * TCGen.eval a b TCGen.B = (c10023 a b) := rfl
theorem p58554 : (c10023 a b) * TCGen.eval a b TCGen.a = (c10024 a b) := rfl
theorem p58556 : (c10024 a b) * TCGen.eval a b TCGen.b = (c2284 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c725 a b)) (p16408 a b)) (p21328 a b)) (p27195 a b)) (p13378 a b)) (p43742 a b)) (p51236 a b)) (p58550 a b)) (p58552 a b)) (p58554 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c725 a b)) (p2149 a b)) (p21313 a b)) (p7179 a b)) (p7074 a b)) (p7242 a b)) (p7244 a b)) rfl
theorem p58557 : (c2284 a b) * TCGen.eval a b TCGen.B = (c10024 a b) := tc_inv a b (p58556 a b)
theorem p58558 : (c9998 a b) * TCGen.eval a b TCGen.a = (c6034 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c725 a b)) (p16408 a b)) (p21328 a b)) (p42891 a b)) (p58549 a b)) (p42220 a b)) (p42222 a b)) (p58440 a b)) (p58410 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c725 a b)) (p2148 a b)) (p1755 a b)) (p1757 a b)) (p13755 a b)) (p6689 a b)) (p6691 a b)) (p24349 a b)) rfl
theorem p58559 : (c9998 a b) = (c6033 a b) := tc_col_i a b (p58558 a b) (p24183 a b) rfl
theorem p58560 : (c6033 a b) = (c9998 a b) := tc_sym (p58559 a b)
theorem p58561 : (c9998 a b) = (c6033 a b) := tc_sym (p58560 a b)
theorem p58562 : (c6033 a b) = (c9998 a b) := tc_sym (p58561 a b)
theorem p58563 : (c6132 a b) = (c7265 a b) := tc_col a b (p58562 a b) (p24443 a b) (p58412 a b)
theorem p58564 : (c7265 a b) = (c6132 a b) := tc_sym (p58563 a b)
theorem p58565 : (c6033 a b) = (c9998 a b) := tc_sym (p58561 a b)
theorem p58566 : (c6033 a b) * TCGen.eval a b TCGen.B = (c9994 a b) := tc_cong a b (p58565 a b) (p58411 a b) rfl
theorem p58567 : (c9994 a b) * TCGen.eval a b TCGen.b = (c6033 a b) := tc_inv a b (p58566 a b)
theorem p58568 : (c6132 a b) = (c7265 a b) := tc_sym (p58564 a b)
theorem p58569 : (c8108 a b) = (c1483 a b) := tc_col a b (p58568 a b) (p41012 a b) (p56780 a b)
theorem p58570 : (c1483 a b) = (c8108 a b) := tc_sym (p58569 a b)
theorem p58571 : (c8108 a b) = (c1483 a b) := tc_sym (p58570 a b)
theorem p58572 : (c6132 a b) = (c7265 a b) := tc_sym (p58564 a b)
theorem p58573 : (c6131 a b) = (c1485 a b) := tc_col a b (p58572 a b) (p24441 a b) (p56787 a b)
theorem p58574 : (c1485 a b) = (c6131 a b) := tc_sym (p58573 a b)
theorem p58575 : (c6131 a b) = (c1485 a b) := tc_sym (p58574 a b)
theorem p58576 : (c6132 a b) = (c7265 a b) := tc_sym (p58564 a b)
theorem p58577 : (c6132 a b) * TCGen.eval a b TCGen.b = (c9123 a b) := tc_cong a b (p58576 a b) (p58311 a b) rfl
theorem p58578 : (c9123 a b) * TCGen.eval a b TCGen.B = (c6132 a b) := tc_inv a b (p58577 a b)
theorem p58579 : (c1483 a b) = (c8108 a b) := tc_sym (p58571 a b)
theorem p58580 : (c1484 a b) = (c6130 a b) := tc_col a b (p58579 a b) (p4483 a b) (p49865 a b)
theorem p58581 : (c6130 a b) = (c1484 a b) := tc_sym (p58580 a b)
theorem p58582 : (c1483 a b) = (c8108 a b) := tc_sym (p58571 a b)
theorem p58583 : (c1483 a b) * TCGen.eval a b TCGen.A = (c6132 a b) := tc_cong a b (p58582 a b) (p41013 a b) rfl
theorem p58584 : (c6132 a b) * TCGen.eval a b TCGen.a = (c1483 a b) := tc_inv a b (p58583 a b)
theorem p58585 : (c1485 a b) = (c6131 a b) := tc_sym (p58575 a b)
theorem p58586 : (c1485 a b) * TCGen.eval a b TCGen.a = (c6132 a b) := tc_cong a b (p58585 a b) (p24440 a b) rfl
theorem p58587 : (c6132 a b) * TCGen.eval a b TCGen.A = (c1485 a b) := tc_inv a b (p58586 a b)
theorem p58588 : (c1484 a b) = (c6130 a b) := tc_sym (p58581 a b)
theorem p58589 : (c1484 a b) * TCGen.eval a b TCGen.b = (c6085 a b) := tc_cong a b (p58588 a b) (p24437 a b) rfl
theorem p58590 : (c6085 a b) * TCGen.eval a b TCGen.B = (c1484 a b) := tc_inv a b (p58589 a b)
theorem p58591 : (c6484 a b) * TCGen.eval a b TCGen.a = (c6525 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c726 a b)) (p21310 a b)) (p7986 a b)) (p28839 a b)) (p23306 a b)) (p28816 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c726 a b)) (p2150 a b)) (p21322 a b)) (p12873 a b)) (p29478 a b)) (p29905 a b)) (p55313 a b)) (p14433 a b)) (p55340 a b)) (p28790 a b)) (p28786 a b)) rfl
theorem p58592 : (c6484 a b) = (c9329 a b) := tc_col_i a b (p58591 a b) (p51546 a b) rfl
theorem p58593 : (c9329 a b) = (c6484 a b) := tc_sym (p58592 a b)
theorem p58594 : (c6484 a b) = (c9329 a b) := tc_sym (p58593 a b)
theorem p58595 : (c6484 a b) * TCGen.eval a b TCGen.a = (c6525 a b) := tc_cong a b (p58594 a b) (p51547 a b) rfl
theorem p58596 : (c6525 a b) * TCGen.eval a b TCGen.A = (c6484 a b) := tc_inv a b (p58595 a b)
theorem p58597 : (c6484 a b) = (c9329 a b) := tc_sym (p58593 a b)
theorem p58598 : (c6494 a b) = (c9328 a b) := tc_col a b (p58597 a b) (p26191 a b) (p50989 a b)
theorem p58599 : (c9328 a b) = (c6494 a b) := tc_sym (p58598 a b)
theorem p58600 : (c6494 a b) = (c9328 a b) := tc_sym (p58599 a b)
theorem p58601 : (c6494 a b) * TCGen.eval a b TCGen.A = (c9327 a b) := tc_cong a b (p58600 a b) (p50987 a b) rfl
theorem p58602 : (c9327 a b) * TCGen.eval a b TCGen.a = (c6494 a b) := tc_inv a b (p58601 a b)
theorem p58603 : (c6494 a b) = (c9328 a b) := tc_sym (p58599 a b)
theorem p58604 : (c6486 a b) = (c10021 a b) := tc_col a b (p58603 a b) (p31966 a b) (p58520 a b)
theorem p58605 : (c10021 a b) = (c6486 a b) := tc_sym (p58604 a b)
theorem p58606 : (c6486 a b) = (c10021 a b) := tc_sym (p58605 a b)
theorem p58607 : (c9964 a b) = (c7377 a b) := tc_col a b (p58606 a b) (p58142 a b) (p58518 a b)
theorem p58608 : (c7377 a b) = (c9964 a b) := tc_sym (p58607 a b)
theorem p58609 : (c9964 a b) = (c7377 a b) := tc_sym (p58608 a b)
theorem p58610 : (c7377 a b) = (c9964 a b) := tc_sym (p58609 a b)
theorem p58611 : (c7377 a b) * TCGen.eval a b TCGen.a = (c6486 a b) := tc_cong a b (p58610 a b) (p58141 a b) rfl
theorem p58612 : (c6486 a b) * TCGen.eval a b TCGen.A = (c7377 a b) := tc_inv a b (p58611 a b)
theorem p58613 : (c7377 a b) = (c9964 a b) := tc_sym (p58609 a b)
theorem p58614 : (c7146 a b) = (c9483 a b) := tc_col a b (p58613 a b) (p32583 a b) (p58144 a b)
theorem p58615 : (c9483 a b) = (c7146 a b) := tc_sym (p58614 a b)
theorem p58619 : (c7146 a b) = (c9483 a b) := tc_sym (p58615 a b)
theorem p58620 : (c7173 a b) = (c9484 a b) := tc_col a b (p58619 a b) (p30453 a b) (p52626 a b)
theorem p58621 : (c9484 a b) = (c7173 a b) := tc_sym (p58620 a b)
theorem p58622 : (c7146 a b) = (c9483 a b) := tc_sym (p58615 a b)
theorem p58623 : (c997 a b) = (c9482 a b) := tc_col a b (p58622 a b) (p32345 a b) (p52625 a b)
theorem p58624 : (c9482 a b) = (c997 a b) := tc_sym (p58623 a b)
theorem p58625 : (c7173 a b) = (c9484 a b) := tc_sym (p58621 a b)
theorem p58626 : (c7173 a b) * TCGen.eval a b TCGen.a = (c2727 a b) := tc_cong a b (p58625 a b) (p53077 a b) rfl
theorem p58627 : (c2727 a b) * TCGen.eval a b TCGen.A = (c7173 a b) := tc_inv a b (p58626 a b)
theorem p58628 : (c997 a b) = (c9482 a b) := tc_sym (p58624 a b)
theorem p58629 : (c996 a b) = (c7156 a b) := tc_col a b (p58628 a b) (p2982 a b) (p52623 a b)
theorem p58630 : (c7156 a b) = (c996 a b) := tc_sym (p58629 a b)
theorem p58631 : (c996 a b) = (c7156 a b) := tc_sym (p58630 a b)
theorem p58632 : (c7162 a b) = (c1611 a b) := tc_col a b (p58631 a b) (p32356 a b) (p30406 a b)
theorem p58633 : (c1611 a b) = (c7162 a b) := tc_sym (p58632 a b)
theorem p58634 : (c7162 a b) = (c1611 a b) := tc_sym (p58633 a b)
theorem p58635 : (c996 a b) = (c7156 a b) := tc_sym (p58630 a b)
theorem p58636 : (c995 a b) = (c9506 a b) := tc_col a b (p58635 a b) (p2980 a b) (p52754 a b)
theorem p58637 : (c9506 a b) = (c995 a b) := tc_sym (p58636 a b)
theorem p58638 : (c996 a b) = (c7156 a b) := tc_sym (p58630 a b)
theorem p58639 : (c5344 a b) = (c8896 a b) := tc_col a b (p58638 a b) (p51369 a b) (p52668 a b)
theorem p58640 : (c8896 a b) = (c5344 a b) := tc_sym (p58639 a b)
theorem p58641 : (c1611 a b) = (c7162 a b) := tc_sym (p58634 a b)
theorem p58642 : (c1611 a b) * TCGen.eval a b TCGen.a = (c996 a b) := tc_cong a b (p58641 a b) (p32357 a b) rfl
theorem p58643 : (c996 a b) * TCGen.eval a b TCGen.A = (c1611 a b) := tc_inv a b (p58642 a b)
theorem p58644 : (c1611 a b) = (c7162 a b) := tc_sym (p58634 a b)
theorem p58645 : (c1984 a b) = (c7161 a b) := tc_col a b (p58644 a b) (p30357 a b) (p30421 a b)
theorem p58646 : (c7161 a b) = (c1984 a b) := tc_sym (p58645 a b)
theorem p58647 : (c995 a b) = (c9506 a b) := tc_sym (p58637 a b)
theorem p58648 : (c9542 a b) = (c9507 a b) := tc_col a b (p58647 a b) (p53032 a b) (p52756 a b)
theorem p58649 : (c9507 a b) = (c9542 a b) := tc_sym (p58648 a b)
theorem p58650 : (c9542 a b) = (c9507 a b) := tc_sym (p58649 a b)
theorem p58651 : (c5344 a b) = (c8896 a b) := tc_sym (p58640 a b)
theorem p58652 : (c5344 a b) * TCGen.eval a b TCGen.a = (c1952 a b) := tc_cong a b (p58651 a b) (p47239 a b) rfl
theorem p58653 : (c1952 a b) * TCGen.eval a b TCGen.A = (c5344 a b) := tc_inv a b (p58652 a b)
theorem p58657 : (c5344 a b) = (c8896 a b) := tc_sym (p58640 a b)
theorem p58658 : (c5345 a b) = (c9507 a b) := tc_col a b (p58657 a b) (p20486 a b) (p52799 a b)
theorem p58659 : (c9507 a b) = (c5345 a b) := tc_sym (p58658 a b)
theorem p58660 : (c1984 a b) = (c7161 a b) := tc_sym (p58646 a b)
theorem p58661 : (c9498 a b) = (c5765 a b) := tc_col a b (p58660 a b) (p52687 a b) (p37940 a b)
theorem p58662 : (c5765 a b) = (c9498 a b) := tc_sym (p58661 a b)
theorem p58663 : (c9498 a b) = (c5765 a b) := tc_sym (p58662 a b)
theorem p58664 : (c9542 a b) = (c5345 a b) := tc_trans (p58650 a b) (p58659 a b)
theorem p58665 : (c5345 a b) = (c9542 a b) := tc_sym (p58664 a b)
theorem p58666 : (c5345 a b) * TCGen.eval a b TCGen.A = (c9543 a b) := tc_cong a b (p58665 a b) (p53034 a b) rfl
theorem p58667 : (c9543 a b) * TCGen.eval a b TCGen.a = (c5345 a b) := tc_inv a b (p58666 a b)
theorem p58668 : (c5345 a b) = (c9542 a b) := tc_sym (p58664 a b)
theorem p58669 : (c5345 a b) * TCGen.eval a b TCGen.B = (c995 a b) := tc_cong a b (p58668 a b) (p53033 a b) rfl
theorem p58670 : (c995 a b) * TCGen.eval a b TCGen.b = (c5345 a b) := tc_inv a b (p58669 a b)
theorem p58671 : (c5765 a b) = (c9498 a b) := tc_sym (p58663 a b)
theorem p58672 : (c5765 a b) * TCGen.eval a b TCGen.a = (c1984 a b) := tc_cong a b (p58671 a b) (p52688 a b) rfl
theorem p58673 : (c1984 a b) * TCGen.eval a b TCGen.A = (c5765 a b) := tc_inv a b (p58672 a b)
theorem p58674 : (c8606 a b) * TCGen.eval a b TCGen.b = (c10025 a b) := rfl
theorem p58675 : (c10025 a b) * TCGen.eval a b TCGen.B = (c8606 a b) := tc_inv a b (p58674 a b)
theorem p58676 : (c10025 a b) * TCGen.eval a b TCGen.A = (c10026 a b) := rfl
theorem p58677 : (c10026 a b) * TCGen.eval a b TCGen.a = (c10025 a b) := tc_inv a b (p58676 a b)
theorem p58678 : (c10025 a b) * TCGen.eval a b TCGen.a = (c6694 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c726 a b)) (p21310 a b)) (p7986 a b)) (p48864 a b)) (p58526 a b)) (p58527 a b)) (p58515 a b)) (p58674 a b)) (p58676 a b)) (p58677 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c726 a b)) (p21310 a b)) (p7547 a b)) (p7545 a b)) (p7543 a b)) (p7542 a b)) (p41435 a b)) rfl
theorem p58679 : (c6694 a b) * TCGen.eval a b TCGen.A = (c10025 a b) := tc_inv a b (p58678 a b)
theorem p58680 : (c6138 a b) * TCGen.eval a b TCGen.A = (c10027 a b) := rfl
theorem p58681 : (c10027 a b) * TCGen.eval a b TCGen.a = (c6138 a b) := tc_inv a b (p58680 a b)
theorem p58682 : (c10027 a b) * TCGen.eval a b TCGen.b = (c7953 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c729 a b)) (p21254 a b)) (p49610 a b)) (p6997 a b)) (p24029 a b)) (p24021 a b)) (p24458 a b)) (p58680 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c729 a b)) (p21266 a b)) (p1922 a b)) (p23329 a b)) (p10823 a b)) (p39663 a b)) (p36524 a b)) (p57431 a b)) (p57429 a b)) rfl
theorem p58683 : (c7953 a b) * TCGen.eval a b TCGen.B = (c10027 a b) := tc_inv a b (p58682 a b)
theorem p58684 : (c9332 a b) * TCGen.eval a b TCGen.B = (c825 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c729 a b)) (p21254 a b)) (p49610 a b)) (p6997 a b)) (p6651 a b)) (p6282 a b)) (p6290 a b)) (p1953 a b)) (p2804 a b)) (p2802 a b)) (p50994 a b)) (p50996 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c729 a b)) (p2157 a b)) (p1936 a b)) (p2432 a b)) (p2434 a b)) rfl
theorem p58685 : (c9332 a b) = (c9069 a b) := tc_col_i a b (p58684 a b) (p48417 a b) rfl
theorem p58686 : (c9069 a b) = (c9332 a b) := tc_sym (p58685 a b)
theorem p58687 : (c9332 a b) = (c9069 a b) := tc_sym (p58686 a b)
theorem p58688 : (c9069 a b) = (c9332 a b) := tc_sym (p58687 a b)
theorem p58689 : (c9069 a b) * TCGen.eval a b TCGen.a = (c9331 a b) := tc_cong a b (p58688 a b) (p50997 a b) rfl
theorem p58690 : (c9331 a b) * TCGen.eval a b TCGen.A = (c9069 a b) := tc_inv a b (p58689 a b)
theorem p58691 : (c9069 a b) = (c9332 a b) := tc_sym (p58687 a b)
theorem p58692 : (c8841 a b) = (c9333 a b) := tc_col a b (p58691 a b) (p56695 a b) (p50998 a b)
theorem p58693 : (c9333 a b) = (c8841 a b) := tc_sym (p58692 a b)
theorem p58694 : (c8841 a b) = (c9333 a b) := tc_sym (p58693 a b)
theorem p58695 : (c9071 a b) = (c9334 a b) := tc_col a b (p58694 a b) (p56701 a b) (p51000 a b)
theorem p58696 : (c9334 a b) = (c9071 a b) := tc_sym (p58695 a b)

end BurnsideFiniteness.B24
