import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf8

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p29684 : (c7135 a b) * TCGen.eval a b TCGen.b = (c3167 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c225 a b)) (p577 a b)) (p19564 a b)) (p19545 a b)) (p19536 a b)) (p9023 a b)) (p9053 a b)) (p9055 a b)) (p26022 a b)) (p29680 a b)) (p29682 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c225 a b)) (p578 a b)) (p1858 a b)) (p1845 a b)) (p1842 a b)) (p10322 a b)) rfl
theorem p29685 : (c3167 a b) * TCGen.eval a b TCGen.B = (c7135 a b) := tc_inv a b (p29684 a b)
theorem p29686 : (c2690 a b) * TCGen.eval a b TCGen.A = (c7136 a b) := rfl
theorem p29687 : (c7136 a b) * TCGen.eval a b TCGen.a = (c2690 a b) := tc_inv a b (p29686 a b)
theorem p29689 : (c7135 a b) * TCGen.eval a b TCGen.B = (c5576 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c225 a b)) (p577 a b)) (p19564 a b)) (p807 a b)) (p9019 a b)) (p9023 a b)) (p9053 a b)) (p21747 a b)) (p21769 a b)) (p29680 a b)) (p29682 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c225 a b)) (p2168 a b)) (p4573 a b)) (p1845 a b)) (p1842 a b)) (p21795 a b)) rfl
theorem p29690 : (c5576 a b) * TCGen.eval a b TCGen.b = (c7135 a b) := tc_inv a b (p29689 a b)
theorem p29691 : (c3764 a b) * TCGen.eval a b TCGen.B = (c7137 a b) := rfl
theorem p29692 : (c7137 a b) * TCGen.eval a b TCGen.b = (c3764 a b) := tc_inv a b (p29691 a b)
theorem p29693 : (c7137 a b) * TCGen.eval a b TCGen.a = (c7138 a b) := rfl
theorem p29695 : (c7138 a b) * TCGen.eval a b TCGen.b = (c2538 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c225 a b)) (p577 a b)) (p19310 a b)) (p3735 a b)) (p3733 a b)) (p2846 a b)) (p3173 a b)) (p23618 a b)) (p29691 a b)) (p29693 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c225 a b)) (p2168 a b)) (p4559 a b)) (p2211 a b)) (p20863 a b)) (p20868 a b)) (p21064 a b)) rfl
theorem p29696 : (c2538 a b) * TCGen.eval a b TCGen.B = (c7138 a b) := tc_inv a b (p29695 a b)
theorem p29697 : (c5896 a b) * TCGen.eval a b TCGen.b = (c7139 a b) := rfl
theorem p29698 : (c7139 a b) * TCGen.eval a b TCGen.B = (c5896 a b) := tc_inv a b (p29697 a b)
theorem p29699 : (c7139 a b) * TCGen.eval a b TCGen.a = (c4411 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c225 a b)) (p577 a b)) (p19310 a b)) (p28467 a b)) (p28483 a b)) (p8922 a b)) (p5428 a b)) (p23527 a b)) (p29697 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c225 a b)) (p578 a b)) (p580 a b)) (p323 a b)) (p1768 a b)) (p1436 a b)) (p19700 a b)) (p19702 a b)) rfl
theorem p29700 : (c4411 a b) * TCGen.eval a b TCGen.A = (c7139 a b) := tc_inv a b (p29699 a b)
theorem p29701 : (c4132 a b) * TCGen.eval a b TCGen.a = (c7140 a b) := rfl
theorem p29702 : (c7140 a b) * TCGen.eval a b TCGen.A = (c4132 a b) := tc_inv a b (p29701 a b)
theorem p29703 : (c7140 a b) * TCGen.eval a b TCGen.b = (c7141 a b) := rfl
theorem p29705 : (c7141 a b) * TCGen.eval a b TCGen.a = (c7142 a b) := rfl
theorem p29707 : (c7142 a b) * TCGen.eval a b TCGen.a = (c2019 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c226 a b)) (p580 a b)) (p249 a b)) (p14084 a b)) (p2304 a b)) (p14165 a b)) (p14167 a b)) (p29701 a b)) (p29703 a b)) (p29705 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c226 a b)) (p1858 a b)) (p1845 a b)) (p1842 a b)) (p14098 a b)) (p6369 a b)) (p6367 a b)) rfl
theorem p29709 : (c4201 a b) * TCGen.eval a b TCGen.a = (c5924 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c226 a b)) (p580 a b)) (p249 a b)) (p251 a b)) (p1954 a b)) (p14178 a b)) (p25290 a b)) (p14421 a b)) (p29373 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c226 a b)) (p1858 a b)) (p4572 a b)) (p4559 a b)) (p29318 a b)) (p14410 a b)) (p29361 a b)) (p29351 a b)) rfl
theorem p29710 : (c4201 a b) = (c5925 a b) := tc_col_i a b (p29709 a b) (p23817 a b) rfl
theorem p29711 : (c5925 a b) = (c4201 a b) := tc_sym (p29710 a b)
theorem p29712 : (c4201 a b) = (c5925 a b) := tc_sym (p29711 a b)
theorem p29713 : (c4201 a b) * TCGen.eval a b TCGen.a = (c5924 a b) := tc_cong a b (p29712 a b) (p23818 a b) rfl
theorem p29714 : (c5924 a b) * TCGen.eval a b TCGen.A = (c4201 a b) := tc_inv a b (p29713 a b)
theorem p29715 : (c4201 a b) = (c5925 a b) := tc_sym (p29711 a b)
theorem p29716 : (c4200 a b) = (c5994 a b) := tc_col a b (p29715 a b) (p14387 a b) (p24054 a b)
theorem p29717 : (c5994 a b) = (c4200 a b) := tc_sym (p29716 a b)
theorem p29718 : (c4201 a b) = (c5925 a b) := tc_sym (p29711 a b)
theorem p29719 : (c4202 a b) = (c6115 a b) := tc_col a b (p29718 a b) (p14388 a b) (p24398 a b)
theorem p29720 : (c6115 a b) = (c4202 a b) := tc_sym (p29719 a b)
theorem p29721 : (c4201 a b) = (c5925 a b) := tc_sym (p29711 a b)
theorem p29722 : (c4211 a b) = (c6005 a b) := tc_col a b (p29721 a b) (p29372 a b) (p24082 a b)
theorem p29723 : (c6005 a b) = (c4211 a b) := tc_sym (p29722 a b)
theorem p29724 : (c4200 a b) = (c5994 a b) := tc_sym (p29717 a b)
theorem p29725 : (c4199 a b) = (c5993 a b) := tc_col a b (p29724 a b) (p14385 a b) (p24052 a b)
theorem p29726 : (c5993 a b) = (c4199 a b) := tc_sym (p29725 a b)
theorem p29727 : (c4202 a b) = (c6115 a b) := tc_sym (p29720 a b)
theorem p29728 : (c4493 a b) = (c6114 a b) := tc_col a b (p29727 a b) (p15311 a b) (p24396 a b)
theorem p29729 : (c6114 a b) = (c4493 a b) := tc_sym (p29728 a b)
theorem p29730 : (c4211 a b) = (c6005 a b) := tc_sym (p29723 a b)
theorem p29731 : (c5460 a b) = (c6004 a b) := tc_col a b (p29730 a b) (p21184 a b) (p24080 a b)
theorem p29732 : (c6004 a b) = (c5460 a b) := tc_sym (p29731 a b)
theorem p29733 : (c4211 a b) = (c6005 a b) := tc_sym (p29723 a b)
theorem p29734 : (c4244 a b) = (c6331 a b) := tc_col a b (p29733 a b) (p14522 a b) (p25094 a b)
theorem p29735 : (c6331 a b) = (c4244 a b) := tc_sym (p29734 a b)
theorem p29736 : (c4199 a b) = (c5993 a b) := tc_sym (p29726 a b)
theorem p29737 : (c2660 a b) = (c5992 a b) := tc_col a b (p29736 a b) (p29354 a b) (p24050 a b)
theorem p29738 : (c5992 a b) = (c2660 a b) := tc_sym (p29737 a b)
theorem p29739 : (c4493 a b) = (c6114 a b) := tc_sym (p29729 a b)
theorem p29740 : (c4492 a b) = (c6113 a b) := tc_col a b (p29739 a b) (p15309 a b) (p24394 a b)
theorem p29741 : (c6113 a b) = (c4492 a b) := tc_sym (p29740 a b)
theorem p29742 : (c5460 a b) = (c6004 a b) := tc_sym (p29732 a b)
theorem p29743 : (c5461 a b) = (c6003 a b) := tc_col a b (p29742 a b) (p21186 a b) (p24078 a b)
theorem p29744 : (c6003 a b) = (c5461 a b) := tc_sym (p29743 a b)
theorem p29748 : (c4244 a b) = (c6331 a b) := tc_sym (p29735 a b)
theorem p29749 : (c4244 a b) * TCGen.eval a b TCGen.B = (c5634 a b) := tc_cong a b (p29748 a b) (p25090 a b) rfl
theorem p29750 : (c5634 a b) * TCGen.eval a b TCGen.b = (c4244 a b) := tc_inv a b (p29749 a b)
theorem p29751 : (c2660 a b) = (c5992 a b) := tc_sym (p29738 a b)
theorem p29752 : (c2659 a b) = (c2833 a b) := tc_col a b (p29751 a b) (p8832 a b) (p24048 a b)
theorem p29753 : (c2833 a b) = (c2659 a b) := tc_sym (p29752 a b)
theorem p29754 : (c4492 a b) = (c6113 a b) := tc_sym (p29741 a b)
theorem p29755 : (c4491 a b) = (c6112 a b) := tc_col a b (p29754 a b) (p15307 a b) (p24392 a b)
theorem p29756 : (c6112 a b) = (c4491 a b) := tc_sym (p29755 a b)
theorem p29757 : (c5461 a b) = (c6003 a b) := tc_sym (p29744 a b)
theorem p29758 : (c5461 a b) * TCGen.eval a b TCGen.A = (c6002 a b) := tc_cong a b (p29757 a b) (p24076 a b) rfl
theorem p29759 : (c6002 a b) * TCGen.eval a b TCGen.a = (c5461 a b) := tc_inv a b (p29758 a b)
theorem p29760 : (c2659 a b) = (c2833 a b) := tc_sym (p29753 a b)
theorem p29761 : (c2658 a b) = (c2769 a b) := tc_col a b (p29760 a b) (p8830 a b) (p9323 a b)
theorem p29762 : (c2769 a b) = (c2658 a b) := tc_sym (p29761 a b)
theorem p29763 : (c2659 a b) = (c2833 a b) := tc_sym (p29753 a b)
theorem p29764 : (c2659 a b) * TCGen.eval a b TCGen.B = (c5511 a b) := tc_cong a b (p29763 a b) (p21564 a b) rfl
theorem p29766 : (c4491 a b) = (c6112 a b) := tc_sym (p29756 a b)
theorem p29767 : (c4491 a b) * TCGen.eval a b TCGen.b = (c6111 a b) := tc_cong a b (p29766 a b) (p24390 a b) rfl
theorem p29768 : (c6111 a b) * TCGen.eval a b TCGen.B = (c4491 a b) := tc_inv a b (p29767 a b)
theorem p29769 : (c2658 a b) = (c2769 a b) := tc_sym (p29762 a b)
theorem p29770 : (c2658 a b) * TCGen.eval a b TCGen.A = (c249 a b) := tc_cong a b (p29769 a b) (p9154 a b) rfl
theorem p29771 : (c249 a b) * TCGen.eval a b TCGen.a = (c2658 a b) := tc_inv a b (p29770 a b)
theorem p29772 : (c2658 a b) = (c2769 a b) := tc_sym (p29762 a b)
theorem p29773 : (c2657 a b) = (c375 a b) := tc_col a b (p29772 a b) (p8828 a b) (p9168 a b)
theorem p29774 : (c375 a b) = (c2657 a b) := tc_sym (p29773 a b)
theorem p29775 : (c2657 a b) = (c375 a b) := tc_sym (p29774 a b)
theorem p29776 : (c2658 a b) = (c2769 a b) := tc_sym (p29762 a b)
theorem p29777 : (c2658 a b) * TCGen.eval a b TCGen.B = (c2832 a b) := tc_cong a b (p29776 a b) (p11670 a b) rfl
theorem p29778 : (c2832 a b) * TCGen.eval a b TCGen.b = (c2658 a b) := tc_inv a b (p29777 a b)
theorem p29779 : (c375 a b) = (c2657 a b) := tc_sym (p29775 a b)
theorem p29780 : (c2771 a b) = (c2656 a b) := tc_col a b (p29779 a b) (p9164 a b) (p8826 a b)
theorem p29781 : (c2656 a b) = (c2771 a b) := tc_sym (p29780 a b)
theorem p29782 : (c2771 a b) = (c2656 a b) := tc_sym (p29781 a b)
theorem p29783 : (c375 a b) = (c2657 a b) := tc_sym (p29775 a b)
theorem p29784 : (c375 a b) * TCGen.eval a b TCGen.B = (c2658 a b) := tc_cong a b (p29783 a b) (p8827 a b) rfl
theorem p29785 : (c2658 a b) * TCGen.eval a b TCGen.b = (c375 a b) := tc_inv a b (p29784 a b)
theorem p29786 : (c2656 a b) = (c2771 a b) := tc_sym (p29782 a b)
theorem p29787 : (c2656 a b) * TCGen.eval a b TCGen.a = (c375 a b) := tc_cong a b (p29786 a b) (p9165 a b) rfl
theorem p29788 : (c375 a b) * TCGen.eval a b TCGen.A = (c2656 a b) := tc_inv a b (p29787 a b)
theorem p29789 : (c2656 a b) = (c2771 a b) := tc_sym (p29782 a b)
theorem p29790 : (c306 a b) = (c2796 a b) := tc_col a b (p29789 a b) (p8824 a b) (p9235 a b)
theorem p29791 : (c2796 a b) = (c306 a b) := tc_sym (p29790 a b)
theorem p29792 : (c2656 a b) = (c2771 a b) := tc_sym (p29782 a b)
theorem p29793 : (c2965 a b) = (c2865 a b) := tc_col a b (p29792 a b) (p9726 a b) (p9431 a b)
theorem p29794 : (c2865 a b) = (c2965 a b) := tc_sym (p29793 a b)
theorem p29795 : (c2965 a b) = (c2865 a b) := tc_sym (p29794 a b)
theorem p29796 : (c2656 a b) = (c2771 a b) := tc_sym (p29782 a b)
theorem p29797 : (c2690 a b) = (c2792 a b) := tc_col a b (p29796 a b) (p8918 a b) (p9223 a b)
theorem p29798 : (c2792 a b) = (c2690 a b) := tc_sym (p29797 a b)
theorem p29799 : (c306 a b) = (c2796 a b) := tc_sym (p29791 a b)
theorem p29800 : (c2716 a b) = (c2795 a b) := tc_col a b (p29799 a b) (p9019 a b) (p9233 a b)
theorem p29801 : (c2795 a b) = (c2716 a b) := tc_sym (p29800 a b)
theorem p29802 : (c2865 a b) = (c2965 a b) := tc_sym (p29795 a b)
theorem p29803 : (c2865 a b) * TCGen.eval a b TCGen.a = (c3735 a b) := tc_cong a b (p29802 a b) (p28546 a b) rfl
theorem p29804 : (c3735 a b) * TCGen.eval a b TCGen.A = (c2865 a b) := tc_inv a b (p29803 a b)
theorem p29805 : (c2865 a b) = (c2965 a b) := tc_sym (p29795 a b)
theorem p29806 : (c2865 a b) * TCGen.eval a b TCGen.A = (c1397 a b) := tc_cong a b (p29805 a b) (p28552 a b) rfl
theorem p29807 : (c1397 a b) * TCGen.eval a b TCGen.a = (c2865 a b) := tc_inv a b (p29806 a b)
theorem p29808 : (c2865 a b) = (c2965 a b) := tc_sym (p29795 a b)
theorem p29809 : (c2864 a b) = (c2966 a b) := tc_col a b (p29808 a b) (p9429 a b) (p9728 a b)
theorem p29810 : (c2966 a b) = (c2864 a b) := tc_sym (p29809 a b)
theorem p29811 : (c2865 a b) = (c2965 a b) := tc_sym (p29795 a b)
theorem p29812 : (c2865 a b) * TCGen.eval a b TCGen.B = (c2656 a b) := tc_cong a b (p29811 a b) (p9727 a b) rfl
theorem p29813 : (c2656 a b) * TCGen.eval a b TCGen.b = (c2865 a b) := tc_inv a b (p29812 a b)
theorem p29814 : (c2690 a b) = (c2792 a b) := tc_sym (p29798 a b)
theorem p29815 : (c2691 a b) = (c5857 a b) := tc_col a b (p29814 a b) (p8920 a b) (p23431 a b)
theorem p29816 : (c5857 a b) = (c2691 a b) := tc_sym (p29815 a b)
theorem p29817 : (c2690 a b) = (c2792 a b) := tc_sym (p29798 a b)
theorem p29818 : (c7136 a b) = (c2791 a b) := tc_col a b (p29817 a b) (p29686 a b) (p9221 a b)
theorem p29819 : (c2791 a b) = (c7136 a b) := tc_sym (p29818 a b)
theorem p29820 : (c7136 a b) = (c2791 a b) := tc_sym (p29819 a b)
theorem p29821 : (c2690 a b) = (c2792 a b) := tc_sym (p29798 a b)
theorem p29822 : (c2966 a b) = (c2858 a b) := tc_col a b (p29821 a b) (p28847 a b) (p9413 a b)
theorem p29823 : (c2864 a b) = (c2966 a b) := tc_sym (p29810 a b)
theorem p29824 : (c2864 a b) = (c2858 a b) := tc_trans (p29823 a b) (p29822 a b)
theorem p29825 : (c2858 a b) = (c2864 a b) := tc_sym (p29824 a b)
theorem p29826 : (c2864 a b) = (c2858 a b) := tc_sym (p29825 a b)
theorem p29827 : (c2716 a b) = (c2795 a b) := tc_sym (p29801 a b)
theorem p29828 : (c2717 a b) = (c2794 a b) := tc_col a b (p29827 a b) (p9021 a b) (p9231 a b)
theorem p29829 : (c2794 a b) = (c2717 a b) := tc_sym (p29828 a b)
theorem p29830 : (c2966 a b) = (c2858 a b) := tc_trans (p29810 a b) (p29826 a b)
theorem p29831 : (c2858 a b) = (c2966 a b) := tc_sym (p29830 a b)
theorem p29832 : (c2858 a b) * TCGen.eval a b TCGen.a = (c2967 a b) := tc_cong a b (p29831 a b) (p9730 a b) rfl
theorem p29833 : (c2967 a b) * TCGen.eval a b TCGen.A = (c2858 a b) := tc_inv a b (p29832 a b)
theorem p29834 : (c2858 a b) = (c2966 a b) := tc_sym (p29830 a b)
theorem p29835 : (c2857 a b) = (c3660 a b) := tc_col a b (p29834 a b) (p9411 a b) (p28560 a b)
theorem p29836 : (c3660 a b) = (c2857 a b) := tc_sym (p29835 a b)
theorem p29837 : (c2858 a b) = (c2966 a b) := tc_sym (p29830 a b)
theorem p29838 : (c2858 a b) * TCGen.eval a b TCGen.b = (c2690 a b) := tc_cong a b (p29837 a b) (p28848 a b) rfl
theorem p29839 : (c2690 a b) * TCGen.eval a b TCGen.B = (c2858 a b) := tc_inv a b (p29838 a b)
theorem p29840 : (c2691 a b) = (c5857 a b) := tc_sym (p29816 a b)
theorem p29841 : (c5907 a b) = (c5858 a b) := tc_col a b (p29840 a b) (p23693 a b) (p23433 a b)
theorem p29842 : (c5858 a b) = (c5907 a b) := tc_sym (p29841 a b)
theorem p29843 : (c5907 a b) = (c5858 a b) := tc_sym (p29842 a b)
theorem p29844 : (c2791 a b) = (c7136 a b) := tc_sym (p29820 a b)
theorem p29845 : (c2791 a b) * TCGen.eval a b TCGen.a = (c2690 a b) := tc_cong a b (p29844 a b) (p29687 a b) rfl
theorem p29846 : (c2690 a b) * TCGen.eval a b TCGen.A = (c2791 a b) := tc_inv a b (p29845 a b)
theorem p29847 : (c2858 a b) = (c2864 a b) := tc_sym (p29826 a b)
theorem p29848 : (c2857 a b) = (c2863 a b) := tc_col a b (p29847 a b) (p9411 a b) (p9427 a b)
theorem p29849 : (c2863 a b) = (c2857 a b) := tc_sym (p29848 a b)
theorem p29850 : (c2858 a b) = (c2864 a b) := tc_sym (p29826 a b)
theorem p29851 : (c2858 a b) * TCGen.eval a b TCGen.B = (c2865 a b) := tc_cong a b (p29850 a b) (p9428 a b) rfl
theorem p29852 : (c2865 a b) * TCGen.eval a b TCGen.b = (c2858 a b) := tc_inv a b (p29851 a b)
theorem p29853 : (c2717 a b) = (c2794 a b) := tc_sym (p29829 a b)
theorem p29854 : (c2717 a b) * TCGen.eval a b TCGen.A = (c2730 a b) := tc_cong a b (p29853 a b) (p9229 a b) rfl
theorem p29855 : (c2730 a b) * TCGen.eval a b TCGen.a = (c2717 a b) := tc_inv a b (p29854 a b)
theorem p29856 : (c2717 a b) = (c2794 a b) := tc_sym (p29829 a b)
theorem p29857 : (c2717 a b) * TCGen.eval a b TCGen.b = (c5525 a b) := tc_cong a b (p29856 a b) (p21597 a b) rfl
theorem p29858 : (c5525 a b) * TCGen.eval a b TCGen.B = (c2717 a b) := tc_inv a b (p29857 a b)
theorem p29859 : (c2857 a b) = (c3660 a b) := tc_sym (p29836 a b)
theorem p29860 : (c2856 a b) = (c3710 a b) := tc_col a b (p29859 a b) (p9409 a b) (p12295 a b)
theorem p29861 : (c3710 a b) = (c2856 a b) := tc_sym (p29860 a b)
theorem p29862 : (c5858 a b) = (c5907 a b) := tc_sym (p29843 a b)
theorem p29863 : (c5859 a b) = (c5914 a b) := tc_col a b (p29862 a b) (p23435 a b) (p23710 a b)
theorem p29864 : (c5914 a b) = (c5859 a b) := tc_sym (p29863 a b)
theorem p29865 : (c5858 a b) = (c5907 a b) := tc_sym (p29843 a b)
theorem p29866 : (c5858 a b) * TCGen.eval a b TCGen.A = (c5883 a b) := tc_cong a b (p29865 a b) (p23691 a b) rfl
theorem p29867 : (c5883 a b) * TCGen.eval a b TCGen.a = (c5858 a b) := tc_inv a b (p29866 a b)
theorem p29868 : (c5858 a b) = (c5907 a b) := tc_sym (p29843 a b)
theorem p29869 : (c5858 a b) * TCGen.eval a b TCGen.b = (c2999 a b) := tc_cong a b (p29868 a b) (p28881 a b) rfl
theorem p29870 : (c2999 a b) * TCGen.eval a b TCGen.B = (c5858 a b) := tc_inv a b (p29869 a b)
theorem p29871 : (c5858 a b) = (c5907 a b) := tc_sym (p29843 a b)
theorem p29872 : (c5858 a b) * TCGen.eval a b TCGen.B = (c2691 a b) := tc_cong a b (p29871 a b) (p23692 a b) rfl
theorem p29873 : (c2691 a b) * TCGen.eval a b TCGen.b = (c5858 a b) := tc_inv a b (p29872 a b)
theorem p29874 : (c2857 a b) = (c2863 a b) := tc_sym (p29849 a b)
theorem p29875 : (c2856 a b) = (c2862 a b) := tc_col a b (p29874 a b) (p9409 a b) (p9425 a b)
theorem p29876 : (c2862 a b) = (c2856 a b) := tc_sym (p29875 a b)
theorem p29877 : (c2856 a b) = (c3710 a b) := tc_sym (p29861 a b)
theorem p29878 : (c2855 a b) = (c3709 a b) := tc_col a b (p29877 a b) (p9407 a b) (p12293 a b)
theorem p29879 : (c3709 a b) = (c2855 a b) := tc_sym (p29878 a b)
theorem p29880 : (c5859 a b) = (c5914 a b) := tc_sym (p29864 a b)
theorem p29881 : (c5859 a b) * TCGen.eval a b TCGen.b = (c5915 a b) := tc_cong a b (p29880 a b) (p23712 a b) rfl
theorem p29882 : (c5915 a b) * TCGen.eval a b TCGen.B = (c5859 a b) := tc_inv a b (p29881 a b)
theorem p29883 : (c2856 a b) = (c2862 a b) := tc_sym (p29876 a b)
theorem p29884 : (c2856 a b) * TCGen.eval a b TCGen.b = (c2861 a b) := tc_cong a b (p29883 a b) (p9423 a b) rfl
theorem p29885 : (c2861 a b) * TCGen.eval a b TCGen.B = (c2856 a b) := tc_inv a b (p29884 a b)
theorem p29886 : (c2855 a b) = (c3709 a b) := tc_sym (p29879 a b)
theorem p29887 : (c2855 a b) * TCGen.eval a b TCGen.A = (c3708 a b) := tc_cong a b (p29886 a b) (p12291 a b) rfl
theorem p29888 : (c3708 a b) * TCGen.eval a b TCGen.a = (c2855 a b) := tc_inv a b (p29887 a b)
theorem p29889 : (c7072 a b) * TCGen.eval a b TCGen.a = (c6464 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c226 a b)) (p580 a b)) (p248 a b)) (p1729 a b)) (p1751 a b)) (p1753 a b)) (p2147 a b)) (p16408 a b)) (p29483 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c226 a b)) (p579 a b)) (p19590 a b)) (p20706 a b)) (p28614 a b)) (p25664 a b)) (p25636 a b)) (p25958 a b)) rfl
theorem p29890 : (c7072 a b) = (c6487 a b) := tc_col_i a b (p29889 a b) (p26083 a b) rfl
theorem p29891 : (c6487 a b) = (c7072 a b) := tc_sym (p29890 a b)
theorem p29892 : (c7072 a b) = (c6487 a b) := tc_sym (p29891 a b)
theorem p29893 : (c6487 a b) = (c7072 a b) := tc_sym (p29892 a b)
theorem p29894 : (c6644 a b) = (c4775 a b) := tc_col a b (p29893 a b) (p26557 a b) (p29484 a b)
theorem p29895 : (c4775 a b) = (c6644 a b) := tc_sym (p29894 a b)
theorem p29896 : (c6644 a b) = (c4775 a b) := tc_sym (p29895 a b)
theorem p29897 : (c6487 a b) = (c7072 a b) := tc_sym (p29892 a b)
theorem p29898 : (c6534 a b) = (c5640 a b) := tc_col a b (p29897 a b) (p26229 a b) (p29512 a b)
theorem p29899 : (c5640 a b) = (c6534 a b) := tc_sym (p29898 a b)
theorem p29900 : (c6534 a b) = (c5640 a b) := tc_sym (p29899 a b)
theorem p29901 : (c4775 a b) = (c6644 a b) := tc_sym (p29896 a b)
theorem p29902 : (c3900 a b) = (c6643 a b) := tc_col a b (p29901 a b) (p29477 a b) (p26555 a b)
theorem p29903 : (c6643 a b) = (c3900 a b) := tc_sym (p29902 a b)
theorem p29904 : (c4775 a b) = (c6644 a b) := tc_sym (p29896 a b)
theorem p29905 : (c4775 a b) * TCGen.eval a b TCGen.B = (c6487 a b) := tc_cong a b (p29904 a b) (p26556 a b) rfl
theorem p29906 : (c6487 a b) * TCGen.eval a b TCGen.b = (c4775 a b) := tc_inv a b (p29905 a b)
theorem p29907 : (c5640 a b) = (c6534 a b) := tc_sym (p29900 a b)
theorem p29908 : (c5639 a b) = (c6410 a b) := tc_col a b (p29907 a b) (p22007 a b) (p26216 a b)
theorem p29909 : (c6410 a b) = (c5639 a b) := tc_sym (p29908 a b)
theorem p29910 : (c5640 a b) = (c6534 a b) := tc_sym (p29900 a b)
theorem p29911 : (c5640 a b) * TCGen.eval a b TCGen.b = (c6487 a b) := tc_cong a b (p29910 a b) (p26230 a b) rfl
theorem p29912 : (c6487 a b) * TCGen.eval a b TCGen.B = (c5640 a b) := tc_inv a b (p29911 a b)
theorem p29913 : (c3900 a b) = (c6643 a b) := tc_sym (p29903 a b)
theorem p29914 : (c4849 a b) = (c6642 a b) := tc_col a b (p29913 a b) (p29491 a b) (p26553 a b)
theorem p29915 : (c6642 a b) = (c4849 a b) := tc_sym (p29914 a b)
theorem p29916 : (c5639 a b) = (c6410 a b) := tc_sym (p29909 a b)
theorem p29917 : (c6956 a b) = (c6411 a b) := tc_col a b (p29916 a b) (p29520 a b) (p25653 a b)
theorem p29918 : (c6411 a b) = (c6956 a b) := tc_sym (p29917 a b)
theorem p29919 : (c6956 a b) = (c6411 a b) := tc_sym (p29918 a b)
theorem p29920 : (c5639 a b) = (c6410 a b) := tc_sym (p29909 a b)
theorem p29921 : (c5638 a b) = (c6409 a b) := tc_col a b (p29920 a b) (p22005 a b) (p25652 a b)
theorem p29922 : (c6409 a b) = (c5638 a b) := tc_sym (p29921 a b)
theorem p29923 : (c4849 a b) = (c6642 a b) := tc_sym (p29915 a b)
theorem p29924 : (c3734 a b) = (c6641 a b) := tc_col a b (p29923 a b) (p29500 a b) (p26551 a b)
theorem p29925 : (c6641 a b) = (c3734 a b) := tc_sym (p29924 a b)
theorem p29926 : (c6411 a b) = (c6956 a b) := tc_sym (p29919 a b)
theorem p29927 : (c6411 a b) * TCGen.eval a b TCGen.a = (c5639 a b) := tc_cong a b (p29926 a b) (p29521 a b) rfl
theorem p29928 : (c5639 a b) * TCGen.eval a b TCGen.A = (c6411 a b) := tc_inv a b (p29927 a b)
theorem p29929 : (c6411 a b) = (c6956 a b) := tc_sym (p29919 a b)
theorem p29930 : (c6411 a b) * TCGen.eval a b TCGen.A = (c7022 a b) := tc_cong a b (p29929 a b) (p28068 a b) rfl
theorem p29931 : (c7022 a b) * TCGen.eval a b TCGen.a = (c6411 a b) := tc_inv a b (p29930 a b)
theorem p29932 : (c6411 a b) = (c6956 a b) := tc_sym (p29919 a b)
theorem p29933 : (c6412 a b) = (c1096 a b) := tc_col a b (p29932 a b) (p25655 a b) (p27851 a b)
theorem p29934 : (c1096 a b) = (c6412 a b) := tc_sym (p29933 a b)
theorem p29935 : (c6412 a b) = (c1096 a b) := tc_sym (p29934 a b)
theorem p29936 : (c6411 a b) = (c6956 a b) := tc_sym (p29919 a b)
theorem p29937 : (c6411 a b) * TCGen.eval a b TCGen.B = (c3385 a b) := tc_cong a b (p29936 a b) (p28079 a b) rfl
theorem p29938 : (c3385 a b) * TCGen.eval a b TCGen.b = (c6411 a b) := tc_inv a b (p29937 a b)
theorem p29939 : (c5638 a b) = (c6409 a b) := tc_sym (p29922 a b)
theorem p29940 : (c5638 a b) * TCGen.eval a b TCGen.a = (c5591 a b) := tc_cong a b (p29939 a b) (p26037 a b) rfl
theorem p29941 : (c5591 a b) * TCGen.eval a b TCGen.A = (c5638 a b) := tc_inv a b (p29940 a b)
theorem p29942 : (c5638 a b) = (c6409 a b) := tc_sym (p29922 a b)
theorem p29943 : (c5637 a b) = (c6403 a b) := tc_col a b (p29942 a b) (p22003 a b) (p25650 a b)
theorem p29944 : (c6403 a b) = (c5637 a b) := tc_sym (p29943 a b)
theorem p29945 : (c3734 a b) = (c6641 a b) := tc_sym (p29925 a b)
theorem p29946 : (c3735 a b) = (c6640 a b) := tc_col a b (p29945 a b) (p12360 a b) (p26549 a b)
theorem p29947 : (c6640 a b) = (c3735 a b) := tc_sym (p29946 a b)
theorem p29948 : (c1096 a b) = (c6412 a b) := tc_sym (p29935 a b)
theorem p29949 : (c1097 a b) = (c6413 a b) := tc_col a b (p29948 a b) (p3240 a b) (p25657 a b)
theorem p29950 : (c6413 a b) = (c1097 a b) := tc_sym (p29949 a b)
theorem p29951 : (c1096 a b) = (c6412 a b) := tc_sym (p29935 a b)
theorem p29952 : (c1096 a b) * TCGen.eval a b TCGen.B = (c6411 a b) := tc_cong a b (p29951 a b) (p25656 a b) rfl
theorem p29953 : (c6411 a b) * TCGen.eval a b TCGen.b = (c1096 a b) := tc_inv a b (p29952 a b)
theorem p29954 : (c5637 a b) = (c6403 a b) := tc_sym (p29944 a b)
theorem p29955 : (c5637 a b) * TCGen.eval a b TCGen.A = (c5592 a b) := tc_cong a b (p29954 a b) (p25626 a b) rfl
theorem p29956 : (c5592 a b) * TCGen.eval a b TCGen.a = (c5637 a b) := tc_inv a b (p29955 a b)
theorem p29957 : (c5637 a b) = (c6403 a b) := tc_sym (p29944 a b)
theorem p29958 : (c5636 a b) = (c6457 a b) := tc_col a b (p29957 a b) (p22001 a b) (p25917 a b)
theorem p29959 : (c6457 a b) = (c5636 a b) := tc_sym (p29958 a b)
theorem p29960 : (c5637 a b) = (c6403 a b) := tc_sym (p29944 a b)
theorem p29961 : (c5637 a b) * TCGen.eval a b TCGen.B = (c6396 a b) := tc_cong a b (p29960 a b) (p25640 a b) rfl
theorem p29962 : (c6396 a b) * TCGen.eval a b TCGen.b = (c5637 a b) := tc_inv a b (p29961 a b)
theorem p29963 : (c3735 a b) = (c6640 a b) := tc_sym (p29947 a b)
theorem p29964 : (c3735 a b) * TCGen.eval a b TCGen.a = (c3657 a b) := tc_cong a b (p29963 a b) (p28308 a b) rfl
theorem p29965 : (c3657 a b) * TCGen.eval a b TCGen.A = (c3735 a b) := tc_inv a b (p29964 a b)
theorem p29966 : (c1097 a b) = (c6413 a b) := tc_sym (p29950 a b)
theorem p29967 : (c6941 a b) = (c6414 a b) := tc_col a b (p29966 a b) (p27814 a b) (p25659 a b)
theorem p29968 : (c6414 a b) = (c6941 a b) := tc_sym (p29967 a b)
theorem p29969 : (c6941 a b) = (c6414 a b) := tc_sym (p29968 a b)
theorem p29970 : (c5636 a b) = (c6457 a b) := tc_sym (p29959 a b)
theorem p29971 : (c5636 a b) * TCGen.eval a b TCGen.a = (c6537 a b) := tc_cong a b (p29970 a b) (p26231 a b) rfl
theorem p29972 : (c6537 a b) * TCGen.eval a b TCGen.A = (c5636 a b) := tc_inv a b (p29971 a b)
theorem p29973 : (c5636 a b) = (c6457 a b) := tc_sym (p29959 a b)
theorem p29974 : (c3628 a b) = (c6798 a b) := tc_col a b (p29973 a b) (p28537 a b) (p27366 a b)
theorem p29975 : (c6798 a b) = (c3628 a b) := tc_sym (p29974 a b)
theorem p29976 : (c5636 a b) = (c6457 a b) := tc_sym (p29959 a b)
theorem p29977 : (c5636 a b) * TCGen.eval a b TCGen.b = (c6415 a b) := tc_cong a b (p29976 a b) (p25919 a b) rfl
theorem p29978 : (c6415 a b) * TCGen.eval a b TCGen.B = (c5636 a b) := tc_inv a b (p29977 a b)
theorem p29979 : (c6414 a b) = (c6941 a b) := tc_sym (p29969 a b)
theorem p29980 : (c6414 a b) * TCGen.eval a b TCGen.a = (c6942 a b) := tc_cong a b (p29979 a b) (p27816 a b) rfl
theorem p29981 : (c6942 a b) * TCGen.eval a b TCGen.A = (c6414 a b) := tc_inv a b (p29980 a b)
theorem p29982 : (c6414 a b) = (c6941 a b) := tc_sym (p29969 a b)
theorem p29983 : (c6414 a b) * TCGen.eval a b TCGen.b = (c7063 a b) := tc_cong a b (p29982 a b) (p28196 a b) rfl
theorem p29984 : (c7063 a b) * TCGen.eval a b TCGen.B = (c6414 a b) := tc_inv a b (p29983 a b)
theorem p29985 : (c6414 a b) = (c6941 a b) := tc_sym (p29969 a b)
theorem p29986 : (c6414 a b) * TCGen.eval a b TCGen.B = (c1097 a b) := tc_cong a b (p29985 a b) (p27815 a b) rfl
theorem p29987 : (c1097 a b) * TCGen.eval a b TCGen.b = (c6414 a b) := tc_inv a b (p29986 a b)
theorem p29988 : (c3628 a b) = (c6798 a b) := tc_sym (p29975 a b)
theorem p29989 : (c3352 a b) = (c6799 a b) := tc_col a b (p29988 a b) (p11778 a b) (p27368 a b)
theorem p29990 : (c6799 a b) = (c3352 a b) := tc_sym (p29989 a b)
theorem p29991 : (c3352 a b) = (c6799 a b) := tc_sym (p29990 a b)
theorem p29992 : (c4197 a b) = (c6800 a b) := tc_col a b (p29991 a b) (p28507 a b) (p27370 a b)
theorem p29993 : (c6800 a b) = (c4197 a b) := tc_sym (p29992 a b)
theorem p29994 : (c4197 a b) = (c6800 a b) := tc_sym (p29993 a b)
theorem p29995 : (c2660 a b) = (c6801 a b) := tc_col a b (p29994 a b) (p29338 a b) (p27372 a b)
theorem p29996 : (c6801 a b) = (c2660 a b) := tc_sym (p29995 a b)
theorem p29997 : (c2660 a b) = (c6801 a b) := tc_sym (p29996 a b)
theorem p29998 : (c2659 a b) = (c1408 a b) := tc_col a b (p29997 a b) (p8832 a b) (p27374 a b)
theorem p29999 : (c1408 a b) = (c2659 a b) := tc_sym (p29998 a b)
theorem p30000 : (c2659 a b) = (c1408 a b) := tc_sym (p29999 a b)
theorem p30001 : (c1408 a b) = (c2659 a b) := tc_sym (p30000 a b)
theorem p30002 : (c1408 a b) * TCGen.eval a b TCGen.a = (c2660 a b) := tc_cong a b (p30001 a b) (p8831 a b) rfl
theorem p30003 : (c2660 a b) * TCGen.eval a b TCGen.A = (c1408 a b) := tc_inv a b (p30002 a b)
theorem p30004 : (c1408 a b) = (c2659 a b) := tc_sym (p30000 a b)
theorem p30005 : (c1408 a b) * TCGen.eval a b TCGen.A = (c2658 a b) := tc_cong a b (p30004 a b) (p8830 a b) rfl
theorem p30006 : (c2658 a b) * TCGen.eval a b TCGen.a = (c1408 a b) := tc_inv a b (p30005 a b)
theorem p30007 : (c1408 a b) = (c2659 a b) := tc_sym (p30000 a b)
theorem p30008 : (c1405 a b) = (c5940 a b) := tc_col a b (p30007 a b) (p4228 a b) (p23865 a b)
theorem p30009 : (c5940 a b) = (c1405 a b) := tc_sym (p30008 a b)
theorem p30010 : (c1408 a b) = (c2659 a b) := tc_sym (p30000 a b)
theorem p30011 : (c1407 a b) = (c5511 a b) := tc_col a b (p30010 a b) (p24970 a b) (p29764 a b)
theorem p30012 : (c5511 a b) = (c1407 a b) := tc_sym (p30011 a b)
theorem p30013 : (c1405 a b) = (c5940 a b) := tc_sym (p30009 a b)
theorem p30014 : (c1327 a b) = (c5939 a b) := tc_col a b (p30013 a b) (p4220 a b) (p23863 a b)
theorem p30015 : (c5939 a b) = (c1327 a b) := tc_sym (p30014 a b)
theorem p30016 : (c1407 a b) = (c5511 a b) := tc_sym (p30012 a b)
theorem p30017 : (c6832 a b) = (c5510 a b) := tc_col a b (p30016 a b) (p27466 a b) (p21562 a b)
theorem p30018 : (c5510 a b) = (c6832 a b) := tc_sym (p30017 a b)
theorem p30019 : (c6832 a b) = (c5510 a b) := tc_sym (p30018 a b)
theorem p30020 : (c1327 a b) = (c5939 a b) := tc_sym (p30015 a b)
theorem p30021 : (c1404 a b) = (c5938 a b) := tc_col a b (p30020 a b) (p4200 a b) (p23861 a b)
theorem p30022 : (c5938 a b) = (c1404 a b) := tc_sym (p30021 a b)
theorem p30023 : (c5510 a b) = (c6832 a b) := tc_sym (p30019 a b)
theorem p30024 : (c5510 a b) * TCGen.eval a b TCGen.a = (c1407 a b) := tc_cong a b (p30023 a b) (p27467 a b) rfl
theorem p30025 : (c1407 a b) * TCGen.eval a b TCGen.A = (c5510 a b) := tc_inv a b (p30024 a b)
theorem p30026 : (c5510 a b) = (c6832 a b) := tc_sym (p30019 a b)
theorem p30027 : (c5509 a b) = (c6914 a b) := tc_col a b (p30026 a b) (p21560 a b) (p27707 a b)
theorem p30028 : (c6914 a b) = (c5509 a b) := tc_sym (p30027 a b)
theorem p30029 : (c1404 a b) = (c5938 a b) := tc_sym (p30022 a b)
theorem p30030 : (c1472 a b) = (c3011 a b) := tc_col a b (p30029 a b) (p4456 a b) (p23859 a b)
theorem p30031 : (c3011 a b) = (c1472 a b) := tc_sym (p30030 a b)
theorem p30032 : (c5509 a b) = (c6914 a b) := tc_sym (p30028 a b)
theorem p30033 : (c5509 a b) * TCGen.eval a b TCGen.A = (c6913 a b) := tc_cong a b (p30032 a b) (p27705 a b) rfl
theorem p30034 : (c6913 a b) * TCGen.eval a b TCGen.a = (c5509 a b) := tc_inv a b (p30033 a b)
theorem p30035 : (c1472 a b) = (c3011 a b) := tc_sym (p30031 a b)
theorem p30036 : (c1472 a b) * TCGen.eval a b TCGen.a = (c2601 a b) := tc_cong a b (p30035 a b) (p20974 a b) rfl
theorem p30037 : (c2601 a b) * TCGen.eval a b TCGen.A = (c1472 a b) := tc_inv a b (p30036 a b)
theorem p30038 : (c1472 a b) = (c3011 a b) := tc_sym (p30031 a b)
theorem p30039 : (c1472 a b) * TCGen.eval a b TCGen.A = (c2649 a b) := tc_cong a b (p30038 a b) (p23782 a b) rfl
theorem p30040 : (c2649 a b) * TCGen.eval a b TCGen.a = (c1472 a b) := tc_inv a b (p30039 a b)
theorem p30041 : (c1719 a b) * TCGen.eval a b TCGen.a = (c227 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c227 a b)) (p4889 a b)) (p5052 a b)) (p5340 a b)) (path_nil a b (c227 a b)) rfl
theorem p30042 : (c1719 a b) = (c1591 a b) := tc_col_i a b (p30041 a b) (p4903 a b) rfl
theorem p30043 : (c1591 a b) = (c1719 a b) := tc_sym (p30042 a b)
theorem p30044 : (c1719 a b) = (c1591 a b) := tc_sym (p30043 a b)
theorem p30045 : (c1591 a b) = (c1719 a b) := tc_sym (p30044 a b)
theorem p30046 : (c1609 a b) = (c1633 a b) := tc_col a b (p30045 a b) (p4993 a b) (p5341 a b)
theorem p30047 : (c1633 a b) = (c1609 a b) := tc_sym (p30046 a b)
theorem p30048 : (c1591 a b) = (c1719 a b) := tc_sym (p30044 a b)
theorem p30049 : (c1607 a b) = (c1720 a b) := tc_col a b (p30048 a b) (p4996 a b) (p5342 a b)
theorem p30050 : (c1720 a b) = (c1607 a b) := tc_sym (p30049 a b)
theorem p30051 : (c1609 a b) = (c1633 a b) := tc_sym (p30047 a b)
theorem p30052 : (c1653 a b) = (c1586 a b) := tc_col a b (p30051 a b) (p5133 a b) (p5053 a b)
theorem p30053 : (c1586 a b) = (c1653 a b) := tc_sym (p30052 a b)
theorem p30054 : (c1653 a b) = (c1586 a b) := tc_sym (p30053 a b)
theorem p30055 : (c1609 a b) = (c1633 a b) := tc_sym (p30047 a b)
theorem p30056 : (c1640 a b) = (c3909 a b) := tc_col a b (p30055 a b) (p5072 a b) (p12895 a b)
theorem p30057 : (c3909 a b) = (c1640 a b) := tc_sym (p30056 a b)
theorem p30058 : (c1609 a b) = (c1633 a b) := tc_sym (p30047 a b)
theorem p30059 : (c1872 a b) = (c3688 a b) := tc_col a b (p30058 a b) (p5802 a b) (p12237 a b)
theorem p30060 : (c3688 a b) = (c1872 a b) := tc_sym (p30059 a b)
theorem p30061 : (c1607 a b) = (c1720 a b) := tc_sym (p30050 a b)
theorem p30062 : (c1616 a b) = (c1721 a b) := tc_col a b (p30061 a b) (p5012 a b) (p5344 a b)
theorem p30063 : (c1721 a b) = (c1616 a b) := tc_sym (p30062 a b)
theorem p30064 : (c1586 a b) = (c1653 a b) := tc_sym (p30054 a b)
theorem p30065 : (c1586 a b) * TCGen.eval a b TCGen.a = (c1609 a b) := tc_cong a b (p30064 a b) (p5132 a b) rfl
theorem p30066 : (c1609 a b) * TCGen.eval a b TCGen.A = (c1586 a b) := tc_inv a b (p30065 a b)
theorem p30067 : (c1586 a b) = (c1653 a b) := tc_sym (p30054 a b)
theorem p30068 : (c1242 a b) = (c1652 a b) := tc_col a b (p30067 a b) (p4891 a b) (p5131 a b)
theorem p30069 : (c1652 a b) = (c1242 a b) := tc_sym (p30068 a b)
theorem p30070 : (c1640 a b) = (c3909 a b) := tc_sym (p30057 a b)
theorem p30071 : (c5834 a b) = (c2729 a b) := tc_col a b (p30070 a b) (p23344 a b) (p12897 a b)
theorem p30072 : (c2729 a b) = (c5834 a b) := tc_sym (p30071 a b)
theorem p30073 : (c5834 a b) = (c2729 a b) := tc_sym (p30072 a b)
theorem p30074 : (c1640 a b) = (c3909 a b) := tc_sym (p30057 a b)
theorem p30075 : (c1639 a b) = (c5862 a b) := tc_col a b (p30074 a b) (p5070 a b) (p23444 a b)
theorem p30076 : (c5862 a b) = (c1639 a b) := tc_sym (p30075 a b)
theorem p30077 : (c1640 a b) = (c3909 a b) := tc_sym (p30057 a b)
theorem p30078 : (c3950 a b) = (c4674 a b) := tc_col a b (p30077 a b) (p13047 a b) (p16127 a b)
theorem p30079 : (c4674 a b) = (c3950 a b) := tc_sym (p30078 a b)
theorem p30080 : (c1872 a b) = (c3688 a b) := tc_sym (p30060 a b)
theorem p30081 : (c1872 a b) * TCGen.eval a b TCGen.A = (c3687 a b) := tc_cong a b (p30080 a b) (p12235 a b) rfl
theorem p30082 : (c3687 a b) * TCGen.eval a b TCGen.a = (c1872 a b) := tc_inv a b (p30081 a b)
theorem p30083 : (c1872 a b) = (c3688 a b) := tc_sym (p30060 a b)
theorem p30084 : (c3941 a b) = (c4679 a b) := tc_col a b (p30083 a b) (p13017 a b) (p16139 a b)
theorem p30085 : (c4679 a b) = (c3941 a b) := tc_sym (p30084 a b)
theorem p30086 : (c1616 a b) = (c1721 a b) := tc_sym (p30063 a b)
theorem p30087 : (c1894 a b) = (c1606 a b) := tc_col a b (p30086 a b) (p5924 a b) (p5346 a b)
theorem p30088 : (c1606 a b) = (c1894 a b) := tc_sym (p30087 a b)
theorem p30089 : (c1894 a b) = (c1606 a b) := tc_sym (p30088 a b)
theorem p30090 : (c1616 a b) = (c1721 a b) := tc_sym (p30063 a b)
theorem p30091 : (c1616 a b) * TCGen.eval a b TCGen.B = (c1822 a b) := tc_cong a b (p30090 a b) (p5632 a b) rfl
theorem p30092 : (c1822 a b) * TCGen.eval a b TCGen.b = (c1616 a b) := tc_inv a b (p30091 a b)
theorem p30093 : (c1242 a b) = (c1652 a b) := tc_sym (p30069 a b)
theorem p30094 : (c3606 a b) = (c1651 a b) := tc_col a b (p30093 a b) (p11726 a b) (p5129 a b)
theorem p30095 : (c1651 a b) = (c3606 a b) := tc_sym (p30094 a b)
theorem p30096 : (c3606 a b) = (c1651 a b) := tc_sym (p30095 a b)
theorem p30097 : (c2729 a b) = (c5834 a b) := tc_sym (p30073 a b)
theorem p30098 : (c2729 a b) * TCGen.eval a b TCGen.A = (c1640 a b) := tc_cong a b (p30097 a b) (p23345 a b) rfl
theorem p30099 : (c1640 a b) * TCGen.eval a b TCGen.a = (c2729 a b) := tc_inv a b (p30098 a b)
theorem p30100 : (c2729 a b) = (c5834 a b) := tc_sym (p30073 a b)
theorem p30101 : (c3183 a b) = (c5835 a b) := tc_col a b (p30100 a b) (p23409 a b) (p23346 a b)
theorem p30102 : (c5835 a b) = (c3183 a b) := tc_sym (p30101 a b)
theorem p30103 : (c1639 a b) = (c5862 a b) := tc_sym (p30076 a b)
theorem p30104 : (c5883 a b) = (c5861 a b) := tc_col a b (p30103 a b) (p23495 a b) (p23442 a b)
theorem p30105 : (c5861 a b) = (c5883 a b) := tc_sym (p30104 a b)
theorem p30106 : (c5883 a b) = (c5861 a b) := tc_sym (p30105 a b)
theorem p30107 : (c3950 a b) = (c4674 a b) := tc_sym (p30079 a b)
theorem p30108 : (c3950 a b) * TCGen.eval a b TCGen.a = (c4675 a b) := tc_cong a b (p30107 a b) (p16129 a b) rfl
theorem p30110 : (c3941 a b) = (c4679 a b) := tc_sym (p30085 a b)
theorem p30111 : (c3941 a b) * TCGen.eval a b TCGen.a = (c4680 a b) := tc_cong a b (p30110 a b) (p16141 a b) rfl
theorem p30112 : (c4680 a b) * TCGen.eval a b TCGen.A = (c3941 a b) := tc_inv a b (p30111 a b)
theorem p30113 : (c1606 a b) = (c1894 a b) := tc_sym (p30089 a b)
theorem p30114 : (c1606 a b) * TCGen.eval a b TCGen.A = (c1616 a b) := tc_cong a b (p30113 a b) (p5925 a b) rfl
theorem p30115 : (c1616 a b) * TCGen.eval a b TCGen.a = (c1606 a b) := tc_inv a b (p30114 a b)
theorem p30116 : (c1606 a b) = (c1894 a b) := tc_sym (p30089 a b)
theorem p30117 : (c1742 a b) = (c1895 a b) := tc_col a b (p30116 a b) (p5405 a b) (p5926 a b)
theorem p30118 : (c1895 a b) = (c1742 a b) := tc_sym (p30117 a b)
theorem p30119 : (c1651 a b) = (c3606 a b) := tc_sym (p30096 a b)
theorem p30120 : (c1651 a b) * TCGen.eval a b TCGen.a = (c1242 a b) := tc_cong a b (p30119 a b) (p11727 a b) rfl
theorem p30121 : (c1242 a b) * TCGen.eval a b TCGen.A = (c1651 a b) := tc_inv a b (p30120 a b)
theorem p30122 : (c1651 a b) = (c3606 a b) := tc_sym (p30096 a b)
theorem p30123 : (c1634 a b) = (c3651 a b) := tc_col a b (p30122 a b) (p11358 a b) (p12141 a b)
theorem p30124 : (c3651 a b) = (c1634 a b) := tc_sym (p30123 a b)
theorem p30125 : (c1651 a b) = (c3606 a b) := tc_sym (p30096 a b)
theorem p30126 : (c3530 a b) = (c5650 a b) := tc_col a b (p30125 a b) (p11435 a b) (p22038 a b)
theorem p30127 : (c5650 a b) = (c3530 a b) := tc_sym (p30126 a b)
theorem p30128 : (c3183 a b) = (c5835 a b) := tc_sym (p30102 a b)
theorem p30129 : (c5894 a b) = (c5836 a b) := tc_col a b (p30128 a b) (p23520 a b) (p23348 a b)
theorem p30130 : (c5836 a b) = (c5894 a b) := tc_sym (p30129 a b)
theorem p30131 : (c5894 a b) = (c5836 a b) := tc_sym (p30130 a b)
theorem p30132 : (c5861 a b) = (c5883 a b) := tc_sym (p30106 a b)
theorem p30133 : (c5861 a b) * TCGen.eval a b TCGen.a = (c5858 a b) := tc_cong a b (p30132 a b) (p29867 a b) rfl
theorem p30134 : (c5858 a b) * TCGen.eval a b TCGen.A = (c5861 a b) := tc_inv a b (p30133 a b)
theorem p30135 : (c5861 a b) = (c5883 a b) := tc_sym (p30106 a b)
theorem p30136 : (c5860 a b) = (c5882 a b) := tc_col a b (p30135 a b) (p23440 a b) (p23493 a b)
theorem p30137 : (c5882 a b) = (c5860 a b) := tc_sym (p30136 a b)
theorem p30138 : (c5861 a b) = (c5883 a b) := tc_sym (p30106 a b)
theorem p30139 : (c5861 a b) * TCGen.eval a b TCGen.b = (c1639 a b) := tc_cong a b (p30138 a b) (p23494 a b) rfl
theorem p30140 : (c1639 a b) * TCGen.eval a b TCGen.B = (c5861 a b) := tc_inv a b (p30139 a b)
theorem p30141 : (c5861 a b) = (c5883 a b) := tc_sym (p30106 a b)
theorem p30142 : (c5861 a b) * TCGen.eval a b TCGen.B = (c1262 a b) := tc_cong a b (p30141 a b) (p28903 a b) rfl
theorem p30143 : (c1262 a b) * TCGen.eval a b TCGen.b = (c5861 a b) := tc_inv a b (p30142 a b)
theorem p30144 : (c1742 a b) = (c1895 a b) := tc_sym (p30118 a b)
theorem p30145 : (c1741 a b) = (c1896 a b) := tc_col a b (p30144 a b) (p5403 a b) (p5928 a b)
theorem p30146 : (c1896 a b) = (c1741 a b) := tc_sym (p30145 a b)
theorem p30147 : (c1634 a b) = (c3651 a b) := tc_sym (p30124 a b)
theorem p30148 : (c3542 a b) = (c3650 a b) := tc_col a b (p30147 a b) (p11465 a b) (p12139 a b)
theorem p30149 : (c3650 a b) = (c3542 a b) := tc_sym (p30148 a b)
theorem p30150 : (c3530 a b) = (c5650 a b) := tc_sym (p30127 a b)
theorem p30151 : (c3530 a b) * TCGen.eval a b TCGen.A = (c5603 a b) := tc_cong a b (p30150 a b) (p22671 a b) rfl
theorem p30152 : (c5603 a b) * TCGen.eval a b TCGen.a = (c3530 a b) := tc_inv a b (p30151 a b)
theorem p30153 : (c5836 a b) = (c5894 a b) := tc_sym (p30131 a b)
theorem p30154 : (c5836 a b) * TCGen.eval a b TCGen.A = (c3183 a b) := tc_cong a b (p30153 a b) (p23521 a b) rfl
theorem p30156 : (c5860 a b) = (c5882 a b) := tc_sym (p30137 a b)
theorem p30157 : (c5859 a b) = (c6281 a b) := tc_col a b (p30156 a b) (p23438 a b) (p28923 a b)
theorem p30158 : (c6281 a b) = (c5859 a b) := tc_sym (p30157 a b)
theorem p30159 : (c5860 a b) = (c5882 a b) := tc_sym (p30137 a b)
theorem p30160 : (c5860 a b) * TCGen.eval a b TCGen.B = (c5881 a b) := tc_cong a b (p30159 a b) (p23491 a b) rfl
theorem p30161 : (c5881 a b) * TCGen.eval a b TCGen.b = (c5860 a b) := tc_inv a b (p30160 a b)
theorem p30162 : (c1741 a b) = (c1896 a b) := tc_sym (p30146 a b)
theorem p30163 : (c1741 a b) * TCGen.eval a b TCGen.a = (c1897 a b) := tc_cong a b (p30162 a b) (p5930 a b) rfl
theorem p30164 : (c1897 a b) * TCGen.eval a b TCGen.A = (c1741 a b) := tc_inv a b (p30163 a b)
theorem p30165 : (c3542 a b) = (c3650 a b) := tc_sym (p30149 a b)
theorem p30166 : (c3543 a b) = (c3649 a b) := tc_col a b (p30165 a b) (p11467 a b) (p12137 a b)
theorem p30167 : (c3649 a b) = (c3543 a b) := tc_sym (p30166 a b)
theorem p30168 : (c5859 a b) = (c6281 a b) := tc_sym (p30158 a b)
theorem p30169 : (c5858 a b) = (c6280 a b) := tc_col a b (p30168 a b) (p23436 a b) (p24887 a b)
theorem p30170 : (c6280 a b) = (c5858 a b) := tc_sym (p30169 a b)
theorem p30171 : (c3543 a b) = (c3649 a b) := tc_sym (p30167 a b)
theorem p30172 : (c3543 a b) * TCGen.eval a b TCGen.A = (c3561 a b) := tc_cong a b (p30171 a b) (p12135 a b) rfl
theorem p30173 : (c3561 a b) * TCGen.eval a b TCGen.a = (c3543 a b) := tc_inv a b (p30172 a b)
theorem p30174 : (c5858 a b) = (c6280 a b) := tc_sym (p30170 a b)
theorem p30175 : (c2999 a b) = (c6279 a b) := tc_col a b (p30174 a b) (p29869 a b) (p24885 a b)
theorem p30176 : (c6279 a b) = (c2999 a b) := tc_sym (p30175 a b)
theorem p30177 : (c2999 a b) = (c6279 a b) := tc_sym (p30176 a b)
theorem p30178 : (c2998 a b) = (c3108 a b) := tc_col a b (p30177 a b) (p9831 a b) (p24883 a b)
theorem p30179 : (c3108 a b) = (c2998 a b) := tc_sym (p30178 a b)
theorem p30180 : (c2998 a b) = (c3108 a b) := tc_sym (p30179 a b)
theorem p30181 : (c6778 a b) = (c1368 a b) := tc_col a b (p30180 a b) (p27319 a b) (p10151 a b)
theorem p30182 : (c1368 a b) = (c6778 a b) := tc_sym (p30181 a b)
theorem p30183 : (c6778 a b) = (c1368 a b) := tc_sym (p30182 a b)
theorem p30184 : (c2998 a b) = (c3108 a b) := tc_sym (p30179 a b)
theorem p30185 : (c3259 a b) = (c3161 a b) := tc_col a b (p30184 a b) (p10593 a b) (p10308 a b)
theorem p30186 : (c3161 a b) = (c3259 a b) := tc_sym (p30185 a b)
theorem p30187 : (c3259 a b) = (c3161 a b) := tc_sym (p30186 a b)
theorem p30188 : (c2998 a b) = (c3108 a b) := tc_sym (p30179 a b)
theorem p30189 : (c2608 a b) = (c3076 a b) := tc_col a b (p30188 a b) (p9829 a b) (p10152 a b)
theorem p30190 : (c3076 a b) = (c2608 a b) := tc_sym (p30189 a b)
theorem p30191 : (c1368 a b) = (c6778 a b) := tc_sym (p30183 a b)
theorem p30192 : (c1368 a b) * TCGen.eval a b TCGen.a = (c2998 a b) := tc_cong a b (p30191 a b) (p27318 a b) rfl
theorem p30193 : (c2998 a b) * TCGen.eval a b TCGen.A = (c1368 a b) := tc_inv a b (p30192 a b)
theorem p30194 : (c1368 a b) = (c6778 a b) := tc_sym (p30183 a b)
theorem p30195 : (c3963 a b) = (c3932 a b) := tc_col a b (p30194 a b) (p24794 a b) (p28393 a b)
theorem p30196 : (c3932 a b) = (c3963 a b) := tc_sym (p30195 a b)
theorem p30197 : (c3963 a b) = (c3932 a b) := tc_sym (p30196 a b)
theorem p30198 : (c3161 a b) = (c3259 a b) := tc_sym (p30187 a b)
theorem p30199 : (c3161 a b) * TCGen.eval a b TCGen.a = (c3260 a b) := tc_cong a b (p30198 a b) (p10595 a b) rfl
theorem p30200 : (c3260 a b) * TCGen.eval a b TCGen.A = (c3161 a b) := tc_inv a b (p30199 a b)
theorem p30201 : (c3161 a b) = (c3259 a b) := tc_sym (p30187 a b)
theorem p30202 : (c3160 a b) = (c7130 a b) := tc_col a b (p30201 a b) (p10306 a b) (p29669 a b)
theorem p30203 : (c7130 a b) = (c3160 a b) := tc_sym (p30202 a b)
theorem p30204 : (c3161 a b) = (c3259 a b) := tc_sym (p30187 a b)
theorem p30205 : (c3161 a b) * TCGen.eval a b TCGen.b = (c6845 a b) := tc_cong a b (p30204 a b) (p27505 a b) rfl
theorem p30207 : (c3161 a b) = (c3259 a b) := tc_sym (p30187 a b)
theorem p30208 : (c3161 a b) * TCGen.eval a b TCGen.B = (c2998 a b) := tc_cong a b (p30207 a b) (p10594 a b) rfl
theorem p30210 : (c2608 a b) = (c3076 a b) := tc_sym (p30190 a b)
theorem p30211 : (c2609 a b) = (c572 a b) := tc_col a b (p30210 a b) (p8603 a b) (p10070 a b)
theorem p30212 : (c572 a b) = (c2609 a b) := tc_sym (p30211 a b)
theorem p30213 : (c2609 a b) = (c572 a b) := tc_sym (p30212 a b)
theorem p30214 : (c2608 a b) = (c3076 a b) := tc_sym (p30190 a b)
theorem p30215 : (c1629 a b) = (c3114 a b) := tc_col a b (p30214 a b) (p8602 a b) (p10169 a b)
theorem p30216 : (c3114 a b) = (c1629 a b) := tc_sym (p30215 a b)
theorem p30217 : (c2608 a b) = (c3076 a b) := tc_sym (p30190 a b)
theorem p30218 : (c3264 a b) = (c3152 a b) := tc_col a b (p30217 a b) (p10607 a b) (p10286 a b)
theorem p30219 : (c3152 a b) = (c3264 a b) := tc_sym (p30218 a b)
theorem p30220 : (c3264 a b) = (c3152 a b) := tc_sym (p30219 a b)
theorem p30221 : (c3932 a b) = (c3963 a b) := tc_sym (p30197 a b)
theorem p30222 : (c3933 a b) = (c1595 a b) := tc_col a b (p30221 a b) (p12996 a b) (p13076 a b)
theorem p30223 : (c1595 a b) = (c3933 a b) := tc_sym (p30222 a b)
theorem p30224 : (c3933 a b) = (c1595 a b) := tc_sym (p30223 a b)
theorem p30225 : (c3932 a b) = (c3963 a b) := tc_sym (p30197 a b)
theorem p30226 : (c3931 a b) = (c6254 a b) := tc_col a b (p30225 a b) (p12995 a b) (p24790 a b)
theorem p30227 : (c6254 a b) = (c3931 a b) := tc_sym (p30226 a b)
theorem p30228 : (c3932 a b) = (c3963 a b) := tc_sym (p30197 a b)
theorem p30229 : (c3932 a b) * TCGen.eval a b TCGen.b = (c1368 a b) := tc_cong a b (p30228 a b) (p24793 a b) rfl
theorem p30230 : (c1368 a b) * TCGen.eval a b TCGen.B = (c3932 a b) := tc_inv a b (p30229 a b)
theorem p30231 : (c3932 a b) = (c3963 a b) := tc_sym (p30197 a b)
theorem p30232 : (c3932 a b) * TCGen.eval a b TCGen.B = (c3962 a b) := tc_cong a b (p30231 a b) (p13075 a b) rfl
theorem p30233 : (c3962 a b) * TCGen.eval a b TCGen.b = (c3932 a b) := tc_inv a b (p30232 a b)
theorem p30234 : (c3160 a b) = (c7130 a b) := tc_sym (p30203 a b)
theorem p30235 : (c3160 a b) * TCGen.eval a b TCGen.B = (c7129 a b) := tc_cong a b (p30234 a b) (p29667 a b) rfl
theorem p30237 : (c572 a b) = (c2609 a b) := tc_sym (p30213 a b)
theorem p30238 : (c572 a b) * TCGen.eval a b TCGen.A = (c2608 a b) := tc_cong a b (p30237 a b) (p8604 a b) rfl
theorem p30239 : (c2608 a b) * TCGen.eval a b TCGen.a = (c572 a b) := tc_inv a b (p30238 a b)
theorem p30240 : (c572 a b) = (c2609 a b) := tc_sym (p30213 a b)
theorem p30241 : (c2812 a b) = (c2610 a b) := tc_col a b (p30240 a b) (p10072 a b) (p8605 a b)
theorem p30242 : (c2610 a b) = (c2812 a b) := tc_sym (p30241 a b)
theorem p30243 : (c2812 a b) = (c2610 a b) := tc_sym (p30242 a b)
theorem p30244 : (c1629 a b) = (c3114 a b) := tc_sym (p30216 a b)
theorem p30245 : (c3014 a b) = (c3113 a b) := tc_col a b (p30244 a b) (p9898 a b) (p10167 a b)
theorem p30246 : (c3113 a b) = (c3014 a b) := tc_sym (p30245 a b)
theorem p30247 : (c3152 a b) = (c3264 a b) := tc_sym (p30220 a b)
theorem p30248 : (c3152 a b) * TCGen.eval a b TCGen.A = (c6838 a b) := tc_cong a b (p30247 a b) (p27487 a b) rfl
theorem p30250 : (c3152 a b) = (c3264 a b) := tc_sym (p30220 a b)
theorem p30251 : (c3152 a b) * TCGen.eval a b TCGen.b = (c2608 a b) := tc_cong a b (p30250 a b) (p10608 a b) rfl
theorem p30252 : (c2608 a b) * TCGen.eval a b TCGen.B = (c3152 a b) := tc_inv a b (p30251 a b)
theorem p30253 : (c3152 a b) = (c3264 a b) := tc_sym (p30220 a b)
theorem p30254 : (c3151 a b) = (c3265 a b) := tc_col a b (p30253 a b) (p10284 a b) (p10609 a b)
theorem p30255 : (c3265 a b) = (c3151 a b) := tc_sym (p30254 a b)
theorem p30256 : (c1595 a b) = (c3933 a b) := tc_sym (p30224 a b)
theorem p30257 : (c1595 a b) * TCGen.eval a b TCGen.A = (c3932 a b) := tc_cong a b (p30256 a b) (p12997 a b) rfl
theorem p30258 : (c3932 a b) * TCGen.eval a b TCGen.a = (c1595 a b) := tc_inv a b (p30257 a b)
theorem p30259 : (c1595 a b) = (c3933 a b) := tc_sym (p30224 a b)
theorem p30260 : (c1593 a b) = (c3934 a b) := tc_col a b (p30259 a b) (p4953 a b) (p12998 a b)
theorem p30261 : (c3934 a b) = (c1593 a b) := tc_sym (p30260 a b)
theorem p30262 : (c3931 a b) = (c6254 a b) := tc_sym (p30227 a b)
theorem p30263 : (c3931 a b) * TCGen.eval a b TCGen.B = (c6797 a b) := tc_cong a b (p30262 a b) (p27365 a b) rfl
theorem p30265 : (c2610 a b) = (c2812 a b) := tc_sym (p30243 a b)
theorem p30266 : (c1771 a b) = (c3085 a b) := tc_col a b (p30265 a b) (p23857 a b) (p10092 a b)
theorem p30267 : (c3085 a b) = (c1771 a b) := tc_sym (p30266 a b)
theorem p30268 : (c2610 a b) = (c2812 a b) := tc_sym (p30243 a b)
theorem p30269 : (c2610 a b) * TCGen.eval a b TCGen.A = (c253 a b) := tc_cong a b (p30268 a b) (p9273 a b) rfl
theorem p30270 : (c253 a b) * TCGen.eval a b TCGen.a = (c2610 a b) := tc_inv a b (p30269 a b)
theorem p30271 : (c2610 a b) = (c2812 a b) := tc_sym (p30243 a b)
theorem p30272 : (c2610 a b) * TCGen.eval a b TCGen.b = (c2813 a b) := tc_cong a b (p30271 a b) (p9274 a b) rfl
theorem p30273 : (c2813 a b) * TCGen.eval a b TCGen.B = (c2610 a b) := tc_inv a b (p30272 a b)
theorem p30274 : (c2610 a b) = (c2812 a b) := tc_sym (p30243 a b)
theorem p30275 : (c2610 a b) * TCGen.eval a b TCGen.B = (c572 a b) := tc_cong a b (p30274 a b) (p10073 a b) rfl
theorem p30276 : (c572 a b) * TCGen.eval a b TCGen.b = (c2610 a b) := tc_inv a b (p30275 a b)
theorem p30277 : (c3014 a b) = (c3113 a b) := tc_sym (p30246 a b)
theorem p30278 : (c3015 a b) = (c3112 a b) := tc_col a b (p30277 a b) (p9900 a b) (p10165 a b)
theorem p30279 : (c3112 a b) = (c3015 a b) := tc_sym (p30278 a b)
theorem p30280 : (c3151 a b) = (c3265 a b) := tc_sym (p30255 a b)
theorem p30281 : (c3151 a b) * TCGen.eval a b TCGen.a = (c3266 a b) := tc_cong a b (p30280 a b) (p10611 a b) rfl
theorem p30282 : (c3266 a b) * TCGen.eval a b TCGen.A = (c3151 a b) := tc_inv a b (p30281 a b)
theorem p30283 : (c1593 a b) = (c3934 a b) := tc_sym (p30261 a b)
theorem p30284 : (c3915 a b) = (c1665 a b) := tc_col a b (p30283 a b) (p12913 a b) (p13000 a b)
theorem p30285 : (c1665 a b) = (c3915 a b) := tc_sym (p30284 a b)
theorem p30286 : (c3915 a b) = (c1665 a b) := tc_sym (p30285 a b)
theorem p30287 : (c1771 a b) = (c3085 a b) := tc_sym (p30267 a b)
theorem p30288 : (c2612 a b) = (c5995 a b) := tc_col a b (p30287 a b) (p23853 a b) (p24055 a b)
theorem p30289 : (c5995 a b) = (c2612 a b) := tc_sym (p30288 a b)
theorem p30290 : (c1771 a b) = (c3085 a b) := tc_sym (p30267 a b)
theorem p30291 : (c1772 a b) = (c3086 a b) := tc_col a b (p30290 a b) (p5499 a b) (p10094 a b)
theorem p30292 : (c3086 a b) = (c1772 a b) := tc_sym (p30291 a b)
theorem p30293 : (c3015 a b) = (c3112 a b) := tc_sym (p30279 a b)
theorem p30294 : (c3015 a b) * TCGen.eval a b TCGen.A = (c702 a b) := tc_cong a b (p30293 a b) (p10163 a b) rfl
theorem p30295 : (c702 a b) * TCGen.eval a b TCGen.a = (c3015 a b) := tc_inv a b (p30294 a b)
theorem p30296 : (c3015 a b) = (c3112 a b) := tc_sym (p30279 a b)
theorem p30297 : (c3015 a b) * TCGen.eval a b TCGen.B = (c5597 a b) := tc_cong a b (p30296 a b) (p21860 a b) rfl
theorem p30298 : (c5597 a b) * TCGen.eval a b TCGen.b = (c3015 a b) := tc_inv a b (p30297 a b)
theorem p30299 : (c1665 a b) = (c3915 a b) := tc_sym (p30286 a b)
theorem p30300 : (c1592 a b) = (c4005 a b) := tc_col a b (p30299 a b) (p5160 a b) (p13229 a b)
theorem p30301 : (c4005 a b) = (c1592 a b) := tc_sym (p30300 a b)
theorem p30302 : (c1665 a b) = (c3915 a b) := tc_sym (p30286 a b)
theorem p30303 : (c1665 a b) * TCGen.eval a b TCGen.A = (c1593 a b) := tc_cong a b (p30302 a b) (p12914 a b) rfl
theorem p30304 : (c1593 a b) * TCGen.eval a b TCGen.a = (c1665 a b) := tc_inv a b (p30303 a b)
theorem p30305 : (c1665 a b) = (c3915 a b) := tc_sym (p30286 a b)
theorem p30306 : (c1675 a b) = (c3916 a b) := tc_col a b (p30305 a b) (p5193 a b) (p12915 a b)
theorem p30307 : (c3916 a b) = (c1675 a b) := tc_sym (p30306 a b)
theorem p30308 : (c1665 a b) = (c3915 a b) := tc_sym (p30286 a b)
theorem p30309 : (c1664 a b) = (c3922 a b) := tc_col a b (p30308 a b) (p5159 a b) (p12929 a b)
theorem p30310 : (c3922 a b) = (c1664 a b) := tc_sym (p30309 a b)
theorem p30311 : (c2612 a b) = (c5995 a b) := tc_sym (p30289 a b)
theorem p30312 : (c2645 a b) = (c5996 a b) := tc_col a b (p30311 a b) (p23807 a b) (p24057 a b)
theorem p30313 : (c5996 a b) = (c2645 a b) := tc_sym (p30312 a b)
theorem p30314 : (c1772 a b) = (c3086 a b) := tc_sym (p30292 a b)
theorem p30315 : (c1772 a b) * TCGen.eval a b TCGen.A = (c3087 a b) := tc_cong a b (p30314 a b) (p10096 a b) rfl
theorem p30316 : (c3087 a b) * TCGen.eval a b TCGen.a = (c1772 a b) := tc_inv a b (p30315 a b)
theorem p30317 : (c1592 a b) = (c4005 a b) := tc_sym (p30301 a b)
theorem p30318 : (c1644 a b) = (c4006 a b) := tc_col a b (p30317 a b) (p5111 a b) (p13231 a b)
theorem p30319 : (c4006 a b) = (c1644 a b) := tc_sym (p30318 a b)
theorem p30320 : (c1675 a b) = (c3916 a b) := tc_sym (p30307 a b)
theorem p30321 : (c1675 a b) * TCGen.eval a b TCGen.a = (c7114 a b) := tc_cong a b (p30320 a b) (p28440 a b) rfl
theorem p30322 : (c7114 a b) * TCGen.eval a b TCGen.A = (c1675 a b) := tc_inv a b (p30321 a b)
theorem p30323 : (c1675 a b) = (c3916 a b) := tc_sym (p30307 a b)
theorem p30324 : (c1674 a b) = (c3917 a b) := tc_col a b (p30323 a b) (p5191 a b) (p12917 a b)
theorem p30325 : (c3917 a b) = (c1674 a b) := tc_sym (p30324 a b)
theorem p30326 : (c1664 a b) = (c3922 a b) := tc_sym (p30310 a b)
theorem p30327 : (c4783 a b) = (c4659 a b) := tc_col a b (p30326 a b) (p16433 a b) (p16089 a b)
theorem p30328 : (c4659 a b) = (c4783 a b) := tc_sym (p30327 a b)
theorem p30329 : (c4783 a b) = (c4659 a b) := tc_sym (p30328 a b)
theorem p30330 : (c1664 a b) = (c3922 a b) := tc_sym (p30310 a b)
theorem p30331 : (c1663 a b) = (c3923 a b) := tc_col a b (p30330 a b) (p5157 a b) (p12931 a b)
theorem p30332 : (c3923 a b) = (c1663 a b) := tc_sym (p30331 a b)
theorem p30333 : (c2645 a b) = (c5996 a b) := tc_sym (p30313 a b)
theorem p30334 : (c2644 a b) = (c5997 a b) := tc_col a b (p30333 a b) (p8696 a b) (p24059 a b)
theorem p30335 : (c5997 a b) = (c2644 a b) := tc_sym (p30334 a b)
theorem p30336 : (c1644 a b) = (c4006 a b) := tc_sym (p30319 a b)
theorem p30337 : (c3968 a b) = (c4007 a b) := tc_col a b (p30336 a b) (p13090 a b) (p13233 a b)
theorem p30338 : (c4007 a b) = (c3968 a b) := tc_sym (p30337 a b)
theorem p30339 : (c1674 a b) = (c3917 a b) := tc_sym (p30325 a b)
theorem p30340 : (c1674 a b) * TCGen.eval a b TCGen.a = (c3918 a b) := tc_cong a b (p30339 a b) (p12919 a b) rfl
theorem p30341 : (c3918 a b) * TCGen.eval a b TCGen.A = (c1674 a b) := tc_inv a b (p30340 a b)
theorem p30342 : (c4659 a b) = (c4783 a b) := tc_sym (p30329 a b)
theorem p30343 : (c4659 a b) * TCGen.eval a b TCGen.A = (c1664 a b) := tc_cong a b (p30342 a b) (p16434 a b) rfl
theorem p30344 : (c1664 a b) * TCGen.eval a b TCGen.a = (c4659 a b) := tc_inv a b (p30343 a b)
theorem p30345 : (c4659 a b) = (c4783 a b) := tc_sym (p30329 a b)
theorem p30346 : (c4659 a b) * TCGen.eval a b TCGen.b = (c4784 a b) := tc_cong a b (p30345 a b) (p16435 a b) rfl
theorem p30347 : (c4784 a b) * TCGen.eval a b TCGen.B = (c4659 a b) := tc_inv a b (p30346 a b)
theorem p30348 : (c1663 a b) = (c3923 a b) := tc_sym (p30332 a b)
theorem p30349 : (c1663 a b) * TCGen.eval a b TCGen.a = (c3924 a b) := tc_cong a b (p30348 a b) (p12933 a b) rfl
theorem p30350 : (c3924 a b) * TCGen.eval a b TCGen.A = (c1663 a b) := tc_inv a b (p30349 a b)
theorem p30351 : (c2644 a b) = (c5997 a b) := tc_sym (p30335 a b)
theorem p30352 : (c2644 a b) * TCGen.eval a b TCGen.a = (c5923 a b) := tc_cong a b (p30351 a b) (p24061 a b) rfl
theorem p30353 : (c5923 a b) * TCGen.eval a b TCGen.A = (c2644 a b) := tc_inv a b (p30352 a b)
theorem p30354 : (c3968 a b) = (c4007 a b) := tc_sym (p30338 a b)
theorem p30355 : (c3968 a b) * TCGen.eval a b TCGen.a = (c3990 a b) := tc_cong a b (p30354 a b) (p18723 a b) rfl
theorem p30356 : (c3990 a b) * TCGen.eval a b TCGen.A = (c3968 a b) := tc_inv a b (p30355 a b)
theorem p30357 : (c1611 a b) * TCGen.eval a b TCGen.B = (c1984 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c227 a b)) (p4889 a b)) (p4998 a b)) (p5000 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c227 a b)) (p584 a b)) (p4905 a b)) (p5121 a b)) (p6159 a b)) rfl
theorem p30358 : (c1984 a b) * TCGen.eval a b TCGen.b = (c1611 a b) := tc_inv a b (p30357 a b)
theorem p30359 : (c1871 a b) * TCGen.eval a b TCGen.a = (c7143 a b) := rfl
theorem p30360 : (c7143 a b) * TCGen.eval a b TCGen.A = (c1871 a b) := tc_inv a b (p30359 a b)
theorem p30361 : (c7143 a b) * TCGen.eval a b TCGen.B = (c7144 a b) := rfl
theorem p30363 : (c7144 a b) * TCGen.eval a b TCGen.a = (c7145 a b) := rfl
theorem p30364 : (c7145 a b) * TCGen.eval a b TCGen.A = (c7144 a b) := tc_inv a b (p30363 a b)
theorem p30365 : (c7145 a b) * TCGen.eval a b TCGen.a = (c1675 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c227 a b)) (p4889 a b)) (p30065 a b)) (p5802 a b)) (p5800 a b)) (p30359 a b)) (p30361 a b)) (p30363 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c227 a b)) (p584 a b)) (p4905 a b)) (p5161 a b)) (p5193 a b)) rfl
theorem p30366 : (c1675 a b) * TCGen.eval a b TCGen.A = (c7145 a b) := tc_inv a b (p30365 a b)
theorem p30367 : (c2728 a b) * TCGen.eval a b TCGen.a = (c7146 a b) := rfl
theorem p30368 : (c7146 a b) * TCGen.eval a b TCGen.A = (c2728 a b) := tc_inv a b (p30367 a b)
theorem p30369 : (c7146 a b) * TCGen.eval a b TCGen.b = (c7147 a b) := rfl
theorem p30370 : (c7147 a b) * TCGen.eval a b TCGen.B = (c7146 a b) := tc_inv a b (p30369 a b)
theorem p30371 : (c7147 a b) * TCGen.eval a b TCGen.A = (c7148 a b) := rfl
theorem p30372 : (c7148 a b) * TCGen.eval a b TCGen.a = (c7147 a b) := tc_inv a b (p30371 a b)
theorem p30373 : (c7148 a b) * TCGen.eval a b TCGen.a = (c1696 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c227 a b)) (p4889 a b)) (p30065 a b)) (p5072 a b)) (p5070 a b)) (p5069 a b)) (p30099 a b)) (p9050 a b)) (p9048 a b)) (p9047 a b)) (p30367 a b)) (p30369 a b)) (p30371 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c227 a b)) (p4889 a b)) (p4998 a b)) (p5241 a b)) rfl
theorem p30374 : (c7147 a b) = (c1696 a b) := tc_col a b rfl (p30372 a b) (p30373 a b)
theorem p30375 : (c1696 a b) = (c7147 a b) := tc_sym (p30374 a b)
theorem p30376 : (c7147 a b) = (c1696 a b) := tc_sym (p30375 a b)
theorem p30377 : (c1696 a b) = (c7147 a b) := tc_sym (p30376 a b)
theorem p30378 : (c1696 a b) * TCGen.eval a b TCGen.A = (c7148 a b) := tc_cong a b (p30377 a b) (p30371 a b) rfl
theorem p30380 : (c1696 a b) = (c7147 a b) := tc_sym (p30376 a b)
theorem p30381 : (c1696 a b) * TCGen.eval a b TCGen.B = (c7146 a b) := tc_cong a b (p30380 a b) (p30370 a b) rfl
theorem p30383 : (c1870 a b) * TCGen.eval a b TCGen.a = (c7149 a b) := rfl
theorem p30384 : (c7149 a b) * TCGen.eval a b TCGen.A = (c1870 a b) := tc_inv a b (p30383 a b)
theorem p30385 : (c7149 a b) * TCGen.eval a b TCGen.B = (c1651 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c227 a b)) (p4889 a b)) (p30065 a b)) (p5802 a b)) (p30081 a b)) (p30082 a b)) (p5800 a b)) (p5798 a b)) (p5796 a b)) (p5795 a b)) (p30383 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c227 a b)) (p4889 a b)) (p4891 a b)) (p30121 a b)) (p11358 a b)) (p11357 a b)) rfl
theorem p30386 : (c1651 a b) * TCGen.eval a b TCGen.b = (c7149 a b) := tc_inv a b (p30385 a b)
theorem p30387 : (c3590 a b) * TCGen.eval a b TCGen.a = (c7150 a b) := rfl
theorem p30388 : (c7150 a b) * TCGen.eval a b TCGen.A = (c3590 a b) := tc_inv a b (p30387 a b)
theorem p30389 : (c7150 a b) * TCGen.eval a b TCGen.B = (c7151 a b) := rfl
theorem p30391 : (c7151 a b) * TCGen.eval a b TCGen.a = (c7152 a b) := rfl
theorem p30393 : (c7152 a b) * TCGen.eval a b TCGen.b = (c6722 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c227 a b)) (p4889 a b)) (p4891 a b)) (p3718 a b)) (p661 a b)) (p11611 a b)) (p11686 a b)) (p30387 a b)) (p30389 a b)) (p30391 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c227 a b)) (p584 a b)) (p4905 a b)) (p5111 a b)) (p12946 a b)) (p27103 a b)) (p27058 a b)) rfl
theorem p30394 : (c6722 a b) * TCGen.eval a b TCGen.B = (c7152 a b) := tc_inv a b (p30393 a b)
theorem p30395 : (c7149 a b) * TCGen.eval a b TCGen.a = (c7153 a b) := rfl
theorem p30396 : (c7153 a b) * TCGen.eval a b TCGen.A = (c7149 a b) := tc_inv a b (p30395 a b)
theorem p30397 : (c7153 a b) * TCGen.eval a b TCGen.b = (c7154 a b) := rfl
theorem p30398 : (c7154 a b) * TCGen.eval a b TCGen.B = (c7153 a b) := tc_inv a b (p30397 a b)
theorem p30399 : (c7154 a b) * TCGen.eval a b TCGen.A = (c7155 a b) := rfl
theorem p30400 : (c7155 a b) * TCGen.eval a b TCGen.a = (c7154 a b) := tc_inv a b (p30399 a b)
theorem p30401 : (c7155 a b) * TCGen.eval a b TCGen.b = (c1848 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c227 a b)) (p4889 a b)) (p4891 a b)) (p30121 a b)) (p30386 a b)) (p30395 a b)) (p30397 a b)) (p30399 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c227 a b)) (p583 a b)) (p60 a b)) (p62 a b)) (p4859 a b)) (p5143 a b)) (p5448 a b)) (p5743 a b)) (p5745 a b)) rfl
theorem p30403 : (c1612 a b) * TCGen.eval a b TCGen.b = (c1983 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c227 a b)) (p4889 a b)) (p4891 a b)) (p3717 a b)) (p11604 a b)) (p5000 a b)) (p5002 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c227 a b)) (p583 a b)) (p209 a b)) (p4918 a b)) (p4905 a b)) (p5111 a b)) (p5109 a b)) (p27125 a b)) (p6159 a b)) (p6157 a b)) rfl
theorem p30404 : (c1983 a b) * TCGen.eval a b TCGen.B = (c1612 a b) := tc_inv a b (p30403 a b)
theorem p30405 : (c1611 a b) * TCGen.eval a b TCGen.a = (c7156 a b) := rfl
theorem p30406 : (c7156 a b) * TCGen.eval a b TCGen.A = (c1611 a b) := tc_inv a b (p30405 a b)
theorem p30407 : (c1648 a b) * TCGen.eval a b TCGen.a = (c7157 a b) := rfl
theorem p30408 : (c7157 a b) * TCGen.eval a b TCGen.A = (c1648 a b) := tc_inv a b (p30407 a b)
theorem p30410 : (c7114 a b) * TCGen.eval a b TCGen.a = (c7158 a b) := rfl
theorem p30411 : (c7158 a b) * TCGen.eval a b TCGen.A = (c7114 a b) := tc_inv a b (p30410 a b)
theorem p30412 : (c7158 a b) * TCGen.eval a b TCGen.b = (c7159 a b) := rfl
theorem p30413 : (c7159 a b) * TCGen.eval a b TCGen.B = (c7158 a b) := tc_inv a b (p30412 a b)
theorem p30414 : (c7159 a b) * TCGen.eval a b TCGen.a = (c3687 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c228 a b)) (p4946 a b)) (p30304 a b)) (p5193 a b)) (p30321 a b)) (p30410 a b)) (p30412 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c228 a b)) (p585 a b)) (p4903 a b)) (p4993 a b)) (p5802 a b)) (p30081 a b)) rfl
theorem p30415 : (c3687 a b) * TCGen.eval a b TCGen.A = (c7159 a b) := tc_inv a b (p30414 a b)
theorem p30416 : (c7157 a b) * TCGen.eval a b TCGen.a = (c7160 a b) := rfl
theorem p30418 : (c7160 a b) * TCGen.eval a b TCGen.a = (c7161 a b) := rfl
theorem p30420 : (c7161 a b) * TCGen.eval a b TCGen.b = (c7162 a b) := rfl
theorem p30421 : (c7162 a b) * TCGen.eval a b TCGen.B = (c7161 a b) := tc_inv a b (p30420 a b)
theorem p30422 : (c7162 a b) * TCGen.eval a b TCGen.a = (c7148 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c228 a b)) (p4946 a b)) (p30304 a b)) (p5160 a b)) (p5121 a b)) (p30407 a b)) (p30416 a b)) (p30418 a b)) (p30420 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c228 a b)) (p585 a b)) (p4903 a b)) (p4993 a b)) (p30066 a b)) (p4998 a b)) (p5241 a b)) (p30378 a b)) rfl
theorem p30423 : (c7148 a b) * TCGen.eval a b TCGen.A = (c7162 a b) := tc_inv a b (p30422 a b)
theorem p30424 : (c7114 a b) * TCGen.eval a b TCGen.b = (c7163 a b) := rfl
theorem p30425 : (c7163 a b) * TCGen.eval a b TCGen.B = (c7114 a b) := tc_inv a b (p30424 a b)
theorem p30426 : (c7163 a b) * TCGen.eval a b TCGen.A = (c7164 a b) := rfl
theorem p30427 : (c7164 a b) * TCGen.eval a b TCGen.a = (c7163 a b) := tc_inv a b (p30426 a b)
theorem p30428 : (c7163 a b) * TCGen.eval a b TCGen.a = (c3962 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c228 a b)) (p4946 a b)) (p30304 a b)) (p5193 a b)) (p30366 a b)) (p30365 a b)) (p30321 a b)) (p30424 a b)) (p30426 a b)) (p30427 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c228 a b)) (p4946 a b)) (p4952 a b)) (p30257 a b)) (p12995 a b)) (p12994 a b)) (p30232 a b)) rfl
theorem p30429 : (c3962 a b) * TCGen.eval a b TCGen.A = (c7163 a b) := tc_inv a b (p30428 a b)
theorem p30430 : (c4659 a b) * TCGen.eval a b TCGen.B = (c4338 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c228 a b)) (p4946 a b)) (p30304 a b)) (p5159 a b)) (p12959 a b)) (p12958 a b)) (p30344 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c228 a b)) (p4946 a b)) (p4948 a b)) (p18833 a b)) (p2145 a b)) (p2146 a b)) (p10619 a b)) (p19942 a b)) (p27152 a b)) (p27153 a b)) rfl
theorem p30431 : (c4338 a b) * TCGen.eval a b TCGen.b = (c4659 a b) := tc_inv a b (p30430 a b)
theorem p30432 : (c5296 a b) * TCGen.eval a b TCGen.b = (c7165 a b) := rfl
theorem p30433 : (c7165 a b) * TCGen.eval a b TCGen.B = (c5296 a b) := tc_inv a b (p30432 a b)
theorem p30434 : (c7165 a b) * TCGen.eval a b TCGen.a = (c7166 a b) := rfl
theorem p30435 : (c7166 a b) * TCGen.eval a b TCGen.A = (c7165 a b) := tc_inv a b (p30434 a b)
theorem p30436 : (c7166 a b) * TCGen.eval a b TCGen.B = (c7167 a b) := rfl
theorem p30437 : (c7167 a b) * TCGen.eval a b TCGen.b = (c7166 a b) := tc_inv a b (p30436 a b)
theorem p30438 : (c7167 a b) * TCGen.eval a b TCGen.a = (c7168 a b) := rfl
theorem p30439 : (c7168 a b) * TCGen.eval a b TCGen.A = (c7167 a b) := tc_inv a b (p30438 a b)
theorem p30440 : (c7168 a b) * TCGen.eval a b TCGen.b = (c7169 a b) := rfl
theorem p30441 : (c7169 a b) * TCGen.eval a b TCGen.B = (c7168 a b) := tc_inv a b (p30440 a b)
theorem p30442 : (c7169 a b) * TCGen.eval a b TCGen.a = (c1701 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c228 a b)) (p4946 a b)) (p4948 a b)) (p19411 a b)) (p20067 a b)) (p20065 a b)) (p30432 a b)) (p30434 a b)) (p30436 a b)) (p30438 a b)) (p30440 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c228 a b)) (p4919 a b)) (p211 a b)) (p801 a b)) (p4977 a b)) (p13116 a b)) rfl
theorem p30443 : (c1701 a b) * TCGen.eval a b TCGen.A = (c7169 a b) := tc_inv a b (p30442 a b)
theorem p30444 : (c7111 a b) * TCGen.eval a b TCGen.A = (c7170 a b) := rfl
theorem p30446 : (c7170 a b) * TCGen.eval a b TCGen.b = (c7171 a b) := rfl
theorem p30448 : (c7171 a b) * TCGen.eval a b TCGen.a = (c7172 a b) := rfl
theorem p30449 : (c7172 a b) * TCGen.eval a b TCGen.A = (c7171 a b) := tc_inv a b (p30448 a b)
theorem p30450 : (c7172 a b) * TCGen.eval a b TCGen.b = (c7173 a b) := rfl
theorem p30451 : (c7173 a b) * TCGen.eval a b TCGen.B = (c7172 a b) := tc_inv a b (p30450 a b)
theorem p30452 : (c7173 a b) * TCGen.eval a b TCGen.A = (c7146 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c228 a b)) (p4946 a b)) (p4948 a b)) (p18833 a b)) (p10619 a b)) (p10621 a b)) (p28415 a b)) (p30444 a b)) (p30446 a b)) (p30448 a b)) (p30450 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c228 a b)) (p585 a b)) (p4889 a b)) (p4998 a b)) (p5241 a b)) (p30381 a b)) rfl
theorem p30453 : (c7146 a b) * TCGen.eval a b TCGen.a = (c7173 a b) := tc_inv a b (p30452 a b)
theorem p30454 : (c696 a b) * TCGen.eval a b TCGen.a = (c7174 a b) := rfl
theorem p30455 : (c7174 a b) * TCGen.eval a b TCGen.A = (c696 a b) := tc_inv a b (p30454 a b)
theorem p30456 : (c7174 a b) * TCGen.eval a b TCGen.a = (c7175 a b) := rfl
theorem p30458 : (c7175 a b) * TCGen.eval a b TCGen.B = (c2194 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c231 a b)) (p4939 a b)) (p2053 a b)) (p4944 a b)) (p30454 a b)) (p30456 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c231 a b)) (p592 a b)) (p543 a b)) (p6815 a b)) (p6933 a b)) (p17557 a b)) (p17565 a b)) rfl
theorem p30460 : (c3971 a b) * TCGen.eval a b TCGen.b = (c7176 a b) := rfl
theorem p30461 : (c7176 a b) * TCGen.eval a b TCGen.B = (c3971 a b) := tc_inv a b (p30460 a b)
theorem p30462 : (c7176 a b) * TCGen.eval a b TCGen.A = (c7177 a b) := rfl
theorem p30463 : (c7177 a b) * TCGen.eval a b TCGen.a = (c7176 a b) := tc_inv a b (p30462 a b)
theorem p30464 : (c7176 a b) * TCGen.eval a b TCGen.a = (c4332 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c231 a b)) (p4939 a b)) (p2053 a b)) (p2055 a b)) (p18695 a b)) (p18696 a b)) (p13121 a b)) (p30460 a b)) (p30462 a b)) (p30463 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c231 a b)) (p4939 a b)) (p13048 a b)) (p21412 a b)) (p11500 a b)) (p11499 a b)) (p26980 a b)) rfl
theorem p30465 : (c4332 a b) * TCGen.eval a b TCGen.A = (c7176 a b) := tc_inv a b (p30464 a b)
theorem p30466 : (c7174 a b) * TCGen.eval a b TCGen.B = (c7178 a b) := rfl
theorem p30467 : (c7178 a b) * TCGen.eval a b TCGen.b = (c7174 a b) := tc_inv a b (p30466 a b)
theorem p30468 : (c7178 a b) * TCGen.eval a b TCGen.A = (c7179 a b) := rfl
theorem p30469 : (c7179 a b) * TCGen.eval a b TCGen.a = (c7178 a b) := tc_inv a b (p30468 a b)
theorem p30470 : (c7178 a b) * TCGen.eval a b TCGen.a = (c6653 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c231 a b)) (p4939 a b)) (p2053 a b)) (p4944 a b)) (p18701 a b)) (p18702 a b)) (p30454 a b)) (p30466 a b)) (p30468 a b)) (p30469 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c231 a b)) (p4939 a b)) (p6952 a b)) (p13170 a b)) (p30356 a b)) (p30355 a b)) (p26598 a b)) rfl
theorem p30471 : (c6653 a b) * TCGen.eval a b TCGen.A = (c7178 a b) := tc_inv a b (p30470 a b)
theorem p30472 : (c6653 a b) * TCGen.eval a b TCGen.a = (c7180 a b) := rfl
theorem p30474 : (c7180 a b) * TCGen.eval a b TCGen.b = (c7181 a b) := rfl
theorem p30475 : (c7181 a b) * TCGen.eval a b TCGen.B = (c7180 a b) := tc_inv a b (p30474 a b)
theorem p30476 : (c7181 a b) * TCGen.eval a b TCGen.A = (c7182 a b) := rfl
theorem p30477 : (c7182 a b) * TCGen.eval a b TCGen.a = (c7181 a b) := tc_inv a b (p30476 a b)
theorem p30478 : (c7182 a b) * TCGen.eval a b TCGen.b = (c7183 a b) := rfl
theorem p30479 : (c7183 a b) * TCGen.eval a b TCGen.B = (c7182 a b) := tc_inv a b (p30478 a b)
theorem p30480 : (c7183 a b) * TCGen.eval a b TCGen.a = (c7184 a b) := rfl
theorem p30481 : (c7184 a b) * TCGen.eval a b TCGen.A = (c7183 a b) := tc_inv a b (p30480 a b)
theorem p30482 : (c7184 a b) * TCGen.eval a b TCGen.b = (c3404 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c231 a b)) (p4939 a b)) (p6952 a b)) (p13170 a b)) (p26598 a b)) (p30472 a b)) (p30474 a b)) (p30476 a b)) (p30478 a b)) (p30480 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c231 a b)) (p4932 a b)) (p269 a b)) (p5064 a b)) (p5062 a b)) (p22800 a b)) (p11010 a b)) rfl
theorem p30483 : (c3404 a b) * TCGen.eval a b TCGen.B = (c7184 a b) := tc_inv a b (p30482 a b)
theorem p30484 : (c6651 a b) * TCGen.eval a b TCGen.a = (c7185 a b) := rfl
theorem p30486 : (c7185 a b) * TCGen.eval a b TCGen.b = (c7186 a b) := rfl
theorem p30488 : (c7186 a b) * TCGen.eval a b TCGen.A = (c7187 a b) := rfl
theorem p30490 : (c7187 a b) * TCGen.eval a b TCGen.B = (c7188 a b) := rfl
theorem p30492 : (c7188 a b) * TCGen.eval a b TCGen.a = (c7189 a b) := rfl
theorem p30494 : (c7189 a b) * TCGen.eval a b TCGen.b = (c7190 a b) := rfl
theorem p30496 : (c7190 a b) * TCGen.eval a b TCGen.A = (c5112 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c231 a b)) (p4939 a b)) (p6952 a b)) (p13170 a b)) (p27115 a b)) (p30484 a b)) (p30486 a b)) (p30488 a b)) (p30490 a b)) (p30492 a b)) (p30494 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c231 a b)) (p592 a b)) (p291 a b)) (p2069 a b)) (p2071 a b)) (p17407 a b)) rfl
theorem p30498 : (c1301 a b) * TCGen.eval a b TCGen.a = (c7191 a b) := rfl
theorem p30499 : (c7191 a b) * TCGen.eval a b TCGen.A = (c1301 a b) := tc_inv a b (p30498 a b)
theorem p30500 : (c7191 a b) * TCGen.eval a b TCGen.a = (c3360 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c232 a b)) (p3614 a b)) (p25573 a b)) (p3894 a b)) (p30498 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c232 a b)) (p3587 a b)) (p169 a b)) (p3548 a b)) (p1255 a b)) (p1253 a b)) (p11919 a b)) (p10849 a b)) rfl
theorem p30502 : (c1291 a b) * TCGen.eval a b TCGen.a = (c7192 a b) := rfl
theorem p30503 : (c7192 a b) * TCGen.eval a b TCGen.A = (c1291 a b) := tc_inv a b (p30502 a b)
theorem p30504 : (c7192 a b) * TCGen.eval a b TCGen.a = (c7193 a b) := rfl
theorem p30505 : (c7193 a b) * TCGen.eval a b TCGen.A = (c7192 a b) := tc_inv a b (p30504 a b)
theorem p30506 : (c7193 a b) * TCGen.eval a b TCGen.B = (c6439 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c232 a b)) (p3614 a b)) (p25573 a b)) (p3862 a b)) (p30502 a b)) (p30504 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c232 a b)) (p595 a b)) (p821 a b)) (p3655 a b)) (p10933 a b)) (p25461 a b)) (p25869 a b)) rfl
theorem p30507 : (c6439 a b) * TCGen.eval a b TCGen.b = (c7193 a b) := tc_inv a b (p30506 a b)
theorem p30508 : (c7191 a b) * TCGen.eval a b TCGen.b = (c4601 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c232 a b)) (p3614 a b)) (p25573 a b)) (p3894 a b)) (p10854 a b)) (p10853 a b)) (p30498 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c232 a b)) (p3614 a b)) (p3622 a b)) (p19509 a b)) (p3205 a b)) (p3204 a b)) (p15733 a b)) (p15731 a b)) (p19664 a b)) (p19663 a b)) rfl
theorem p30509 : (c7191 a b) = (c4600 a b) := tc_col_i a b (p30508 a b) (p15729 a b) rfl
theorem p30510 : (c4600 a b) = (c7191 a b) := tc_sym (p30509 a b)
theorem p30511 : (c7191 a b) = (c4600 a b) := tc_sym (p30510 a b)
theorem p30512 : (c4600 a b) = (c7191 a b) := tc_sym (p30511 a b)
theorem p30513 : (c4599 a b) = (c3360 a b) := tc_col a b (p30512 a b) (p15727 a b) (p30500 a b)
theorem p30514 : (c3360 a b) = (c4599 a b) := tc_sym (p30513 a b)
theorem p30515 : (c4599 a b) = (c3360 a b) := tc_sym (p30514 a b)
theorem p30516 : (c4600 a b) = (c7191 a b) := tc_sym (p30511 a b)
theorem p30517 : (c4600 a b) * TCGen.eval a b TCGen.A = (c1301 a b) := tc_cong a b (p30516 a b) (p30499 a b) rfl
theorem p30518 : (c1301 a b) * TCGen.eval a b TCGen.a = (c4600 a b) := tc_inv a b (p30517 a b)
theorem p30519 : (c3360 a b) = (c4599 a b) := tc_sym (p30515 a b)
theorem p30520 : (c3360 a b) * TCGen.eval a b TCGen.A = (c4600 a b) := tc_cong a b (p30519 a b) (p15726 a b) rfl
theorem p30521 : (c4600 a b) * TCGen.eval a b TCGen.a = (c3360 a b) := tc_inv a b (p30520 a b)
theorem p30522 : (c3360 a b) = (c4599 a b) := tc_sym (p30515 a b)
theorem p30523 : (c3360 a b) * TCGen.eval a b TCGen.B = (c4598 a b) := tc_cong a b (p30522 a b) (p15725 a b) rfl
theorem p30524 : (c4598 a b) * TCGen.eval a b TCGen.b = (c3360 a b) := tc_inv a b (p30523 a b)
theorem p30525 : (c7192 a b) * TCGen.eval a b TCGen.B = (c7194 a b) := rfl
theorem p30526 : (c7194 a b) * TCGen.eval a b TCGen.b = (c7192 a b) := tc_inv a b (p30525 a b)
theorem p30527 : (c7194 a b) * TCGen.eval a b TCGen.A = (c7195 a b) := rfl
theorem p30528 : (c7195 a b) * TCGen.eval a b TCGen.a = (c7194 a b) := tc_inv a b (p30527 a b)
theorem p30529 : (c7194 a b) * TCGen.eval a b TCGen.a = (c5921 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c232 a b)) (p3614 a b)) (p25573 a b)) (p3862 a b)) (p25545 a b)) (p25544 a b)) (p30502 a b)) (p30525 a b)) (p30527 a b)) (p30528 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c232 a b)) (p3614 a b)) (p3616 a b)) (p25599 a b)) (p10887 a b)) (p10886 a b)) (p25604 a b)) rfl
theorem p30530 : (c5921 a b) * TCGen.eval a b TCGen.A = (c7194 a b) := tc_inv a b (p30529 a b)
theorem p30531 : (c3448 a b) * TCGen.eval a b TCGen.a = (c7196 a b) := rfl
theorem p30532 : (c7196 a b) * TCGen.eval a b TCGen.A = (c3448 a b) := tc_inv a b (p30531 a b)
theorem p30533 : (c7196 a b) * TCGen.eval a b TCGen.b = (c7197 a b) := rfl
theorem p30534 : (c7197 a b) * TCGen.eval a b TCGen.B = (c7196 a b) := tc_inv a b (p30533 a b)
theorem p30535 : (c7197 a b) * TCGen.eval a b TCGen.a = (c7198 a b) := rfl
theorem p30536 : (c7198 a b) * TCGen.eval a b TCGen.A = (c7197 a b) := tc_inv a b (p30535 a b)
theorem p30537 : (c7198 a b) * TCGen.eval a b TCGen.B = (c4957 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c232 a b)) (p3614 a b)) (p3616 a b)) (p20141 a b)) (p20146 a b)) (p30531 a b)) (p30533 a b)) (p30535 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c232 a b)) (p595 a b)) (p821 a b)) (p3658 a b)) (p3645 a b)) (p4210 a b)) (p4200 a b)) (p4446 a b)) (p16954 a b)) rfl
theorem p30538 : (c4957 a b) * TCGen.eval a b TCGen.b = (c7198 a b) := tc_inv a b (p30537 a b)
theorem p30539 : (c5921 a b) * TCGen.eval a b TCGen.a = (c7199 a b) := rfl
theorem p30540 : (c7199 a b) * TCGen.eval a b TCGen.A = (c5921 a b) := tc_inv a b (p30539 a b)
theorem p30541 : (c7199 a b) * TCGen.eval a b TCGen.b = (c7200 a b) := rfl
theorem p30542 : (c7200 a b) * TCGen.eval a b TCGen.B = (c7199 a b) := tc_inv a b (p30541 a b)
theorem p30543 : (c7200 a b) * TCGen.eval a b TCGen.A = (c7201 a b) := rfl
theorem p30544 : (c7201 a b) * TCGen.eval a b TCGen.a = (c7200 a b) := tc_inv a b (p30543 a b)
theorem p30545 : (c7201 a b) * TCGen.eval a b TCGen.b = (c7202 a b) := rfl
theorem p30546 : (c7202 a b) * TCGen.eval a b TCGen.B = (c7201 a b) := tc_inv a b (p30545 a b)
theorem p30547 : (c7202 a b) * TCGen.eval a b TCGen.a = (c5383 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c232 a b)) (p3614 a b)) (p3616 a b)) (p25599 a b)) (p25604 a b)) (p30539 a b)) (p30541 a b)) (p30543 a b)) (p30545 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c232 a b)) (p3587 a b)) (p171 a b)) (p3601 a b)) (p3607 a b)) (p1815 a b)) (p20654 a b)) (p20673 a b)) rfl
theorem p30548 : (c5383 a b) * TCGen.eval a b TCGen.A = (c7202 a b) := tc_inv a b (p30547 a b)
theorem p30549 : (c5549 a b) * TCGen.eval a b TCGen.B = (c1279 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c232 a b)) (p3614 a b)) (p3616 a b)) (p25599 a b)) (p25607 a b)) (p29845 a b)) (p8919 a b)) (p8824 a b)) (p9019 a b)) (p9023 a b)) (p3021 a b)) (p21712 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c232 a b)) (p595 a b)) (p526 a b)) (p3553 a b)) (p25483 a b)) rfl
theorem p30550 : (c5549 a b) = (c3527 a b) := tc_col_i a b (p30549 a b) (p11427 a b) rfl
theorem p30551 : (c3527 a b) = (c5549 a b) := tc_sym (p30550 a b)
theorem p30552 : (c5549 a b) = (c3527 a b) := tc_sym (p30551 a b)
theorem p30553 : (c3527 a b) = (c5549 a b) := tc_sym (p30552 a b)
theorem p30554 : (c3528 a b) = (c1014 a b) := tc_col a b (p30553 a b) (p11429 a b) (p21713 a b)
theorem p30555 : (c1014 a b) = (c3528 a b) := tc_sym (p30554 a b)
theorem p30556 : (c3528 a b) = (c1014 a b) := tc_sym (p30555 a b)
theorem p30557 : (c1014 a b) = (c3528 a b) := tc_sym (p30556 a b)
theorem p30558 : (c5535 a b) = (c3529 a b) := tc_col a b (p30557 a b) (p21676 a b) (p11431 a b)
theorem p30559 : (c3529 a b) = (c5535 a b) := tc_sym (p30558 a b)
theorem p30560 : (c5535 a b) = (c3529 a b) := tc_sym (p30559 a b)
theorem p30561 : (c1014 a b) = (c3528 a b) := tc_sym (p30556 a b)
theorem p30562 : (c1014 a b) * TCGen.eval a b TCGen.A = (c3527 a b) := tc_cong a b (p30561 a b) (p11430 a b) rfl
theorem p30563 : (c3527 a b) * TCGen.eval a b TCGen.a = (c1014 a b) := tc_inv a b (p30562 a b)
theorem p30564 : (c3529 a b) = (c5535 a b) := tc_sym (p30560 a b)
theorem p30565 : (c5651 a b) = (c5536 a b) := tc_col a b (p30564 a b) (p22039 a b) (p21678 a b)
theorem p30566 : (c5536 a b) = (c5651 a b) := tc_sym (p30565 a b)
theorem p30567 : (c5651 a b) = (c5536 a b) := tc_sym (p30566 a b)
theorem p30568 : (c3529 a b) = (c5535 a b) := tc_sym (p30560 a b)
theorem p30569 : (c3529 a b) * TCGen.eval a b TCGen.A = (c1014 a b) := tc_cong a b (p30568 a b) (p21677 a b) rfl
theorem p30570 : (c1014 a b) * TCGen.eval a b TCGen.a = (c3529 a b) := tc_inv a b (p30569 a b)
theorem p30571 : (c3529 a b) = (c5535 a b) := tc_sym (p30560 a b)
theorem p30572 : (c1599 a b) = (c5550 a b) := tc_col a b (p30571 a b) (p11433 a b) (p21715 a b)
theorem p30573 : (c5550 a b) = (c1599 a b) := tc_sym (p30572 a b)
theorem p30574 : (c3529 a b) = (c5535 a b) := tc_sym (p30560 a b)
theorem p30575 : (c5692 a b) = (c5552 a b) := tc_col a b (p30574 a b) (p22599 a b) (p21721 a b)
theorem p30576 : (c5552 a b) = (c5692 a b) := tc_sym (p30575 a b)
theorem p30577 : (c5692 a b) = (c5552 a b) := tc_sym (p30576 a b)
theorem p30578 : (c5536 a b) = (c5651 a b) := tc_sym (p30567 a b)
theorem p30579 : (c5536 a b) * TCGen.eval a b TCGen.a = (c3527 a b) := tc_cong a b (p30578 a b) (p25514 a b) rfl
theorem p30580 : (c3527 a b) * TCGen.eval a b TCGen.A = (c5536 a b) := tc_inv a b (p30579 a b)
theorem p30581 : (c5536 a b) = (c5651 a b) := tc_sym (p30567 a b)
theorem p30582 : (c5536 a b) * TCGen.eval a b TCGen.A = (c3529 a b) := tc_cong a b (p30581 a b) (p22040 a b) rfl
theorem p30583 : (c3529 a b) * TCGen.eval a b TCGen.a = (c5536 a b) := tc_inv a b (p30582 a b)
theorem p30584 : (c5536 a b) = (c5651 a b) := tc_sym (p30567 a b)
theorem p30585 : (c5542 a b) = (c5780 a b) := tc_col a b (p30584 a b) (p21692 a b) (p23176 a b)
theorem p30586 : (c5780 a b) = (c5542 a b) := tc_sym (p30585 a b)
theorem p30587 : (c1599 a b) = (c5550 a b) := tc_sym (p30573 a b)
theorem p30588 : (c1737 a b) = (c5551 a b) := tc_col a b (p30587 a b) (p20428 a b) (p21717 a b)
theorem p30589 : (c5551 a b) = (c1737 a b) := tc_sym (p30588 a b)
theorem p30590 : (c5552 a b) = (c5692 a b) := tc_sym (p30577 a b)
theorem p30591 : (c5552 a b) * TCGen.eval a b TCGen.a = (c5783 a b) := tc_cong a b (p30590 a b) (p23184 a b) rfl
theorem p30592 : (c5783 a b) * TCGen.eval a b TCGen.A = (c5552 a b) := tc_inv a b (p30591 a b)
theorem p30593 : (c5552 a b) = (c5692 a b) := tc_sym (p30577 a b)
theorem p30594 : (c5552 a b) * TCGen.eval a b TCGen.A = (c5691 a b) := tc_cong a b (p30593 a b) (p22597 a b) rfl
theorem p30595 : (c5691 a b) * TCGen.eval a b TCGen.a = (c5552 a b) := tc_inv a b (p30594 a b)
theorem p30596 : (c5552 a b) = (c5692 a b) := tc_sym (p30577 a b)
theorem p30597 : (c5552 a b) * TCGen.eval a b TCGen.b = (c3529 a b) := tc_cong a b (p30596 a b) (p22598 a b) rfl
theorem p30598 : (c3529 a b) * TCGen.eval a b TCGen.B = (c5552 a b) := tc_inv a b (p30597 a b)
theorem p30599 : (c5542 a b) = (c5780 a b) := tc_sym (p30586 a b)
theorem p30600 : (c5542 a b) * TCGen.eval a b TCGen.a = (c5782 a b) := tc_cong a b (p30599 a b) (p23180 a b) rfl
theorem p30601 : (c5782 a b) * TCGen.eval a b TCGen.A = (c5542 a b) := tc_inv a b (p30600 a b)
theorem p30602 : (c5542 a b) = (c5780 a b) := tc_sym (p30586 a b)
theorem p30603 : (c5542 a b) * TCGen.eval a b TCGen.A = (c5781 a b) := tc_cong a b (p30602 a b) (p23178 a b) rfl
theorem p30604 : (c5781 a b) * TCGen.eval a b TCGen.a = (c5542 a b) := tc_inv a b (p30603 a b)
theorem p30605 : (c1737 a b) = (c5551 a b) := tc_sym (p30589 a b)
theorem p30606 : (c5773 a b) = (c3480 a b) := tc_col a b (p30605 a b) (p23152 a b) (p21719 a b)
theorem p30607 : (c3480 a b) = (c5773 a b) := tc_sym (p30606 a b)
theorem p30608 : (c5773 a b) = (c3480 a b) := tc_sym (p30607 a b)
theorem p30609 : (c1737 a b) = (c5551 a b) := tc_sym (p30589 a b)
theorem p30610 : (c5696 a b) = (c5552 a b) := tc_col a b (p30609 a b) (p22757 a b) (p21724 a b)
theorem p30611 : (c5552 a b) = (c5696 a b) := tc_sym (p30610 a b)
theorem p30612 : (c5696 a b) = (c5552 a b) := tc_sym (p30611 a b)
theorem p30613 : (c3480 a b) = (c5773 a b) := tc_sym (p30608 a b)
theorem p30614 : (c3480 a b) * TCGen.eval a b TCGen.a = (c5774 a b) := tc_cong a b (p30613 a b) (p23154 a b) rfl
theorem p30615 : (c5774 a b) * TCGen.eval a b TCGen.A = (c3480 a b) := tc_inv a b (p30614 a b)
theorem p30616 : (c3480 a b) = (c5773 a b) := tc_sym (p30608 a b)
theorem p30617 : (c3480 a b) * TCGen.eval a b TCGen.A = (c1737 a b) := tc_cong a b (p30616 a b) (p23153 a b) rfl
theorem p30618 : (c1737 a b) * TCGen.eval a b TCGen.a = (c3480 a b) := tc_inv a b (p30617 a b)
theorem p30619 : (c3480 a b) = (c5773 a b) := tc_sym (p30608 a b)
theorem p30620 : (c1004 a b) = (c4742 a b) := tc_col a b (p30619 a b) (p11217 a b) (p23166 a b)
theorem p30621 : (c4742 a b) = (c1004 a b) := tc_sym (p30620 a b)
theorem p30622 : (c5552 a b) = (c5696 a b) := tc_sym (p30612 a b)
theorem p30623 : (c5783 a b) = (c5777 a b) := tc_col a b (p30622 a b) (p30591 a b) (p23168 a b)
theorem p30624 : (c5777 a b) = (c5783 a b) := tc_sym (p30623 a b)
theorem p30625 : (c5783 a b) = (c5777 a b) := tc_sym (p30624 a b)
theorem p30626 : (c5552 a b) = (c5696 a b) := tc_sym (p30612 a b)
theorem p30627 : (c5691 a b) = (c5695 a b) := tc_col a b (p30626 a b) (p30594 a b) (p22755 a b)
theorem p30628 : (c5695 a b) = (c5691 a b) := tc_sym (p30627 a b)
theorem p30629 : (c5552 a b) = (c5696 a b) := tc_sym (p30612 a b)
theorem p30630 : (c5552 a b) * TCGen.eval a b TCGen.B = (c1737 a b) := tc_cong a b (p30629 a b) (p22756 a b) rfl
theorem p30631 : (c1737 a b) * TCGen.eval a b TCGen.b = (c5552 a b) := tc_inv a b (p30630 a b)
theorem p30632 : (c1004 a b) = (c4742 a b) := tc_sym (p30621 a b)
theorem p30633 : (c1005 a b) = (c3567 a b) := tc_col a b (p30632 a b) (p3001 a b) (p20408 a b)
theorem p30634 : (c3567 a b) = (c1005 a b) := tc_sym (p30633 a b)
theorem p30635 : (c1004 a b) = (c4742 a b) := tc_sym (p30621 a b)
theorem p30636 : (c3496 a b) = (c4741 a b) := tc_col a b (p30635 a b) (p11261 a b) (p16304 a b)
theorem p30637 : (c4741 a b) = (c3496 a b) := tc_sym (p30636 a b)
theorem p30638 : (c5777 a b) = (c5783 a b) := tc_sym (p30625 a b)
theorem p30639 : (c5778 a b) = (c5784 a b) := tc_col a b (p30638 a b) (p23170 a b) (p23186 a b)
theorem p30640 : (c5784 a b) = (c5778 a b) := tc_sym (p30639 a b)
theorem p30641 : (c5777 a b) = (c5783 a b) := tc_sym (p30625 a b)
theorem p30642 : (c5777 a b) * TCGen.eval a b TCGen.A = (c5552 a b) := tc_cong a b (p30641 a b) (p30592 a b) rfl
theorem p30643 : (c5552 a b) * TCGen.eval a b TCGen.a = (c5777 a b) := tc_inv a b (p30642 a b)
theorem p30644 : (c5691 a b) = (c5695 a b) := tc_sym (p30628 a b)
theorem p30645 : (c5690 a b) = (c5694 a b) := tc_col a b (p30644 a b) (p22595 a b) (p22753 a b)
theorem p30646 : (c5694 a b) = (c5690 a b) := tc_sym (p30645 a b)
theorem p30647 : (c1005 a b) = (c3567 a b) := tc_sym (p30634 a b)
theorem p30648 : (c6220 a b) = (c3566 a b) := tc_col a b (p30647 a b) (p24688 a b) (p11522 a b)
theorem p30649 : (c3566 a b) = (c6220 a b) := tc_sym (p30648 a b)
theorem p30650 : (c6220 a b) = (c3566 a b) := tc_sym (p30649 a b)
theorem p30651 : (c1005 a b) = (c3567 a b) := tc_sym (p30634 a b)
theorem p30652 : (c1006 a b) = (c1596 a b) := tc_col a b (p30651 a b) (p3003 a b) (p20410 a b)
theorem p30653 : (c1596 a b) = (c1006 a b) := tc_sym (p30652 a b)
theorem p30654 : (c1005 a b) = (c3567 a b) := tc_sym (p30634 a b)
theorem p30655 : (c6090 a b) = (c5868 a b) := tc_col a b (p30654 a b) (p24670 a b) (p23458 a b)
theorem p30656 : (c5868 a b) = (c6090 a b) := tc_sym (p30655 a b)
theorem p30657 : (c6090 a b) = (c5868 a b) := tc_sym (p30656 a b)
theorem p30658 : (c3496 a b) = (c4741 a b) := tc_sym (p30637 a b)
theorem p30659 : (c3496 a b) * TCGen.eval a b TCGen.B = (c4740 a b) := tc_cong a b (p30658 a b) (p16302 a b) rfl
theorem p30660 : (c4740 a b) * TCGen.eval a b TCGen.b = (c3496 a b) := tc_inv a b (p30659 a b)
theorem p30661 : (c5778 a b) = (c5784 a b) := tc_sym (p30640 a b)
theorem p30662 : (c5778 a b) * TCGen.eval a b TCGen.B = (c5785 a b) := tc_cong a b (p30661 a b) (p23188 a b) rfl
theorem p30663 : (c5785 a b) * TCGen.eval a b TCGen.b = (c5778 a b) := tc_inv a b (p30662 a b)
theorem p30664 : (c5690 a b) = (c5694 a b) := tc_sym (p30646 a b)
theorem p30665 : (c5690 a b) * TCGen.eval a b TCGen.b = (c5693 a b) := tc_cong a b (p30664 a b) (p22751 a b) rfl
theorem p30666 : (c5693 a b) * TCGen.eval a b TCGen.B = (c5690 a b) := tc_inv a b (p30665 a b)
theorem p30667 : (c3566 a b) = (c6220 a b) := tc_sym (p30650 a b)
theorem p30668 : (c3566 a b) * TCGen.eval a b TCGen.A = (c1005 a b) := tc_cong a b (p30667 a b) (p24689 a b) rfl
theorem p30669 : (c1005 a b) * TCGen.eval a b TCGen.a = (c3566 a b) := tc_inv a b (p30668 a b)
theorem p30670 : (c3566 a b) = (c6220 a b) := tc_sym (p30650 a b)
theorem p30671 : (c3566 a b) * TCGen.eval a b TCGen.b = (c6221 a b) := tc_cong a b (p30670 a b) (p24690 a b) rfl
theorem p30672 : (c6221 a b) * TCGen.eval a b TCGen.B = (c3566 a b) := tc_inv a b (p30671 a b)
theorem p30673 : (c3566 a b) = (c6220 a b) := tc_sym (p30650 a b)
theorem p30674 : (c3565 a b) = (c6987 a b) := tc_col a b (p30673 a b) (p11520 a b) (p28053 a b)
theorem p30675 : (c6987 a b) = (c3565 a b) := tc_sym (p30674 a b)
theorem p30676 : (c1006 a b) = (c1596 a b) := tc_sym (p30653 a b)
theorem p30677 : (c1006 a b) * TCGen.eval a b TCGen.a = (c1597 a b) := tc_cong a b (p30676 a b) (p4958 a b) rfl
theorem p30678 : (c1597 a b) * TCGen.eval a b TCGen.A = (c1006 a b) := tc_inv a b (p30677 a b)
theorem p30679 : (c1006 a b) = (c1596 a b) := tc_sym (p30653 a b)
theorem p30680 : (c1007 a b) = (c945 a b) := tc_col a b (p30679 a b) (p3005 a b) (p4957 a b)
theorem p30681 : (c945 a b) = (c1007 a b) := tc_sym (p30680 a b)
theorem p30682 : (c1007 a b) = (c945 a b) := tc_sym (p30681 a b)
theorem p30683 : (c1006 a b) = (c1596 a b) := tc_sym (p30653 a b)
theorem p30684 : (c1006 a b) * TCGen.eval a b TCGen.b = (c1635 a b) := tc_cong a b (p30683 a b) (p5057 a b) rfl
theorem p30685 : (c1635 a b) * TCGen.eval a b TCGen.B = (c1006 a b) := tc_inv a b (p30684 a b)
theorem p30686 : (c5868 a b) = (c6090 a b) := tc_sym (p30657 a b)
theorem p30687 : (c5869 a b) = (c2146 a b) := tc_col a b (p30686 a b) (p23460 a b) (p24330 a b)
theorem p30688 : (c2146 a b) = (c5869 a b) := tc_sym (p30687 a b)
theorem p30689 : (c5869 a b) = (c2146 a b) := tc_sym (p30688 a b)
theorem p30690 : (c5868 a b) = (c6090 a b) := tc_sym (p30657 a b)
theorem p30691 : (c5906 a b) = (c6173 a b) := tc_col a b (p30690 a b) (p23689 a b) (p24558 a b)
theorem p30692 : (c6173 a b) = (c5906 a b) := tc_sym (p30691 a b)
theorem p30693 : (c5868 a b) = (c6090 a b) := tc_sym (p30657 a b)
theorem p30694 : (c5868 a b) * TCGen.eval a b TCGen.b = (c1005 a b) := tc_cong a b (p30693 a b) (p24671 a b) rfl
theorem p30696 : (c5868 a b) = (c6090 a b) := tc_sym (p30657 a b)
theorem p30697 : (c5868 a b) * TCGen.eval a b TCGen.B = (c6226 a b) := tc_cong a b (p30696 a b) (p24702 a b) rfl
theorem p30699 : (c3565 a b) = (c6987 a b) := tc_sym (p30675 a b)
theorem p30700 : (c3565 a b) * TCGen.eval a b TCGen.a = (c6915 a b) := tc_cong a b (p30699 a b) (p27929 a b) rfl
theorem p30701 : (c6915 a b) * TCGen.eval a b TCGen.A = (c3565 a b) := tc_inv a b (p30700 a b)
theorem p30702 : (c3565 a b) = (c6987 a b) := tc_sym (p30675 a b)
theorem p30703 : (c3564 a b) = (c7033 a b) := tc_col a b (p30702 a b) (p11518 a b) (p28123 a b)
theorem p30704 : (c7033 a b) = (c3564 a b) := tc_sym (p30703 a b)
theorem p30705 : (c3565 a b) = (c6987 a b) := tc_sym (p30675 a b)
theorem p30706 : (c3565 a b) * TCGen.eval a b TCGen.B = (c6986 a b) := tc_cong a b (p30705 a b) (p27928 a b) rfl
theorem p30707 : (c6986 a b) * TCGen.eval a b TCGen.b = (c3565 a b) := tc_inv a b (p30706 a b)
theorem p30708 : (c945 a b) = (c1007 a b) := tc_sym (p30682 a b)
theorem p30709 : (c945 a b) * TCGen.eval a b TCGen.a = (c1006 a b) := tc_cong a b (p30708 a b) (p3006 a b) rfl
theorem p30710 : (c1006 a b) * TCGen.eval a b TCGen.A = (c945 a b) := tc_inv a b (p30709 a b)
theorem p30711 : (c945 a b) = (c1007 a b) := tc_sym (p30682 a b)
theorem p30712 : (c944 a b) = (c1008 a b) := tc_col a b (p30711 a b) (p2818 a b) (p3007 a b)
theorem p30713 : (c1008 a b) = (c944 a b) := tc_sym (p30712 a b)
theorem p30714 : (c2146 a b) = (c5869 a b) := tc_sym (p30689 a b)
theorem p30715 : (c6091 a b) = (c5870 a b) := tc_col a b (p30714 a b) (p24331 a b) (p23462 a b)
theorem p30716 : (c5870 a b) = (c6091 a b) := tc_sym (p30715 a b)
theorem p30717 : (c6091 a b) = (c5870 a b) := tc_sym (p30716 a b)
theorem p30718 : (c2146 a b) = (c5869 a b) := tc_sym (p30689 a b)
theorem p30719 : (c2146 a b) * TCGen.eval a b TCGen.A = (c5868 a b) := tc_cong a b (p30718 a b) (p23461 a b) rfl
theorem p30720 : (c5868 a b) * TCGen.eval a b TCGen.a = (c2146 a b) := tc_inv a b (p30719 a b)
theorem p30721 : (c5906 a b) = (c6173 a b) := tc_sym (p30692 a b)
theorem p30722 : (c5905 a b) = (c6172 a b) := tc_col a b (p30721 a b) (p23687 a b) (p24556 a b)
theorem p30723 : (c6172 a b) = (c5905 a b) := tc_sym (p30722 a b)
theorem p30724 : (c3564 a b) = (c7033 a b) := tc_sym (p30704 a b)
theorem p30725 : (c3564 a b) * TCGen.eval a b TCGen.b = (c7032 a b) := tc_cong a b (p30724 a b) (p28121 a b) rfl
theorem p30726 : (c7032 a b) * TCGen.eval a b TCGen.B = (c3564 a b) := tc_inv a b (p30725 a b)
theorem p30727 : (c944 a b) = (c1008 a b) := tc_sym (p30713 a b)
theorem p30728 : (c1084 a b) = (c1009 a b) := tc_col a b (p30727 a b) (p18103 a b) (p3009 a b)
theorem p30729 : (c1009 a b) = (c1084 a b) := tc_sym (p30728 a b)
theorem p30730 : (c1084 a b) = (c1009 a b) := tc_sym (p30729 a b)
theorem p30731 : (c5870 a b) = (c6091 a b) := tc_sym (p30717 a b)
theorem p30732 : (c5870 a b) * TCGen.eval a b TCGen.a = (c6167 a b) := tc_cong a b (p30731 a b) (p24540 a b) rfl
theorem p30734 : (c5870 a b) = (c6091 a b) := tc_sym (p30717 a b)
theorem p30735 : (c5870 a b) * TCGen.eval a b TCGen.A = (c2146 a b) := tc_cong a b (p30734 a b) (p24332 a b) rfl
theorem p30737 : (c5870 a b) = (c6091 a b) := tc_sym (p30717 a b)
theorem p30738 : (c5870 a b) * TCGen.eval a b TCGen.b = (c6074 a b) := tc_cong a b (p30737 a b) (p24346 a b) rfl
theorem p30739 : (c6074 a b) * TCGen.eval a b TCGen.B = (c5870 a b) := tc_inv a b (p30738 a b)
theorem p30740 : (c5870 a b) = (c6091 a b) := tc_sym (p30717 a b)
theorem p30741 : (c5871 a b) = (c6166 a b) := tc_col a b (p30740 a b) (p23464 a b) (p24536 a b)
theorem p30742 : (c6166 a b) = (c5871 a b) := tc_sym (p30741 a b)
theorem p30743 : (c5905 a b) = (c6172 a b) := tc_sym (p30723 a b)
theorem p30744 : (c5905 a b) * TCGen.eval a b TCGen.b = (c6171 a b) := tc_cong a b (p30743 a b) (p24554 a b) rfl
theorem p30745 : (c6171 a b) * TCGen.eval a b TCGen.B = (c5905 a b) := tc_inv a b (p30744 a b)
theorem p30746 : (c1009 a b) = (c1084 a b) := tc_sym (p30730 a b)
theorem p30747 : (c1009 a b) * TCGen.eval a b TCGen.a = (c579 a b) := tc_cong a b (p30746 a b) (p19471 a b) rfl
theorem p30748 : (c579 a b) * TCGen.eval a b TCGen.A = (c1009 a b) := tc_inv a b (p30747 a b)
theorem p30749 : (c1009 a b) = (c1084 a b) := tc_sym (p30730 a b)
theorem p30750 : (c1009 a b) * TCGen.eval a b TCGen.A = (c944 a b) := tc_cong a b (p30749 a b) (p18102 a b) rfl
theorem p30751 : (c944 a b) * TCGen.eval a b TCGen.a = (c1009 a b) := tc_inv a b (p30750 a b)
theorem p30752 : (c1009 a b) = (c1084 a b) := tc_sym (p30730 a b)
theorem p30753 : (c1010 a b) = (c1729 a b) := tc_col a b (p30752 a b) (p3011 a b) (p18105 a b)
theorem p30754 : (c1729 a b) = (c1010 a b) := tc_sym (p30753 a b)
theorem p30755 : (c1009 a b) = (c1084 a b) := tc_sym (p30730 a b)
theorem p30756 : (c1009 a b) * TCGen.eval a b TCGen.B = (c1083 a b) := tc_cong a b (p30755 a b) (p3207 a b) rfl
theorem p30757 : (c1083 a b) * TCGen.eval a b TCGen.b = (c1009 a b) := tc_inv a b (p30756 a b)
theorem p30758 : (c5871 a b) = (c6166 a b) := tc_sym (p30742 a b)
theorem p30759 : (c5871 a b) * TCGen.eval a b TCGen.a = (c6217 a b) := tc_cong a b (p30758 a b) (p24680 a b) rfl
theorem p30760 : (c6217 a b) * TCGen.eval a b TCGen.A = (c5871 a b) := tc_inv a b (p30759 a b)
theorem p30761 : (c5871 a b) = (c6166 a b) := tc_sym (p30742 a b)
theorem p30762 : (c5866 a b) = (c6073 a b) := tc_col a b (p30761 a b) (p23466 a b) (p24538 a b)
theorem p30763 : (c6073 a b) = (c5866 a b) := tc_sym (p30762 a b)
theorem p30764 : (c1010 a b) = (c1729 a b) := tc_sym (p30754 a b)
theorem p30765 : (c1010 a b) * TCGen.eval a b TCGen.a = (c1730 a b) := tc_cong a b (p30764 a b) (p5376 a b) rfl
theorem p30766 : (c1730 a b) * TCGen.eval a b TCGen.A = (c1010 a b) := tc_inv a b (p30765 a b)
theorem p30767 : (c1010 a b) = (c1729 a b) := tc_sym (p30754 a b)
theorem p30768 : (c1011 a b) = (c2581 a b) := tc_col a b (p30767 a b) (p3013 a b) (p19505 a b)
theorem p30769 : (c2581 a b) = (c1011 a b) := tc_sym (p30768 a b)
theorem p30770 : (c1010 a b) = (c1729 a b) := tc_sym (p30754 a b)
theorem p30771 : (c1010 a b) * TCGen.eval a b TCGen.b = (c5255 a b) := tc_cong a b (p30770 a b) (p19737 a b) rfl
theorem p30772 : (c5255 a b) * TCGen.eval a b TCGen.B = (c1010 a b) := tc_inv a b (p30771 a b)
theorem p30773 : (c5866 a b) = (c6073 a b) := tc_sym (p30763 a b)
theorem p30774 : (c5854 a b) = (c6072 a b) := tc_col a b (p30773 a b) (p23453 a b) (p24283 a b)
theorem p30775 : (c6072 a b) = (c5854 a b) := tc_sym (p30774 a b)
theorem p30776 : (c5866 a b) = (c6073 a b) := tc_sym (p30763 a b)
theorem p30777 : (c5866 a b) * TCGen.eval a b TCGen.A = (c6381 a b) := tc_cong a b (p30776 a b) (p25383 a b) rfl
theorem p30778 : (c6381 a b) * TCGen.eval a b TCGen.a = (c5866 a b) := tc_inv a b (p30777 a b)
theorem p30779 : (c5866 a b) = (c6073 a b) := tc_sym (p30763 a b)
theorem p30780 : (c5865 a b) = (c6074 a b) := tc_col a b (p30779 a b) (p23452 a b) (p24284 a b)
theorem p30781 : (c6074 a b) = (c5865 a b) := tc_sym (p30780 a b)
theorem p30782 : (c1011 a b) = (c2581 a b) := tc_sym (p30769 a b)
theorem p30783 : (c1012 a b) = (c2580 a b) := tc_col a b (p30782 a b) (p3015 a b) (p8441 a b)
theorem p30784 : (c2580 a b) = (c1012 a b) := tc_sym (p30783 a b)
theorem p30785 : (c5854 a b) = (c6072 a b) := tc_sym (p30775 a b)
theorem p30786 : (c5853 a b) = (c6071 a b) := tc_col a b (p30785 a b) (p23421 a b) (p24281 a b)
theorem p30787 : (c6071 a b) = (c5853 a b) := tc_sym (p30786 a b)
theorem p30788 : (c5865 a b) = (c6074 a b) := tc_sym (p30781 a b)
theorem p30789 : (c5865 a b) * TCGen.eval a b TCGen.a = (c5734 a b) := tc_cong a b (p30788 a b) (p24286 a b) rfl
theorem p30790 : (c5734 a b) * TCGen.eval a b TCGen.A = (c5865 a b) := tc_inv a b (p30789 a b)
theorem p30791 : (c5865 a b) = (c6074 a b) := tc_sym (p30781 a b)
theorem p30792 : (c5865 a b) * TCGen.eval a b TCGen.A = (c6093 a b) := tc_cong a b (p30791 a b) (p24342 a b) rfl
theorem p30793 : (c6093 a b) * TCGen.eval a b TCGen.a = (c5865 a b) := tc_inv a b (p30792 a b)
theorem p30794 : (c5865 a b) = (c6074 a b) := tc_sym (p30781 a b)
theorem p30795 : (c5864 a b) = (c5870 a b) := tc_col a b (p30794 a b) (p23450 a b) (p30739 a b)
theorem p30796 : (c5870 a b) = (c5864 a b) := tc_sym (p30795 a b)
theorem p30797 : (c1012 a b) = (c2580 a b) := tc_sym (p30784 a b)
theorem p30798 : (c5310 a b) = (c2579 a b) := tc_col a b (p30797 a b) (p20281 a b) (p8439 a b)
theorem p30799 : (c2579 a b) = (c5310 a b) := tc_sym (p30798 a b)
theorem p30800 : (c5310 a b) = (c2579 a b) := tc_sym (p30799 a b)
theorem p30801 : (c5853 a b) = (c6071 a b) := tc_sym (p30787 a b)
theorem p30802 : (c6006 a b) = (c6070 a b) := tc_col a b (p30801 a b) (p24083 a b) (p24279 a b)
theorem p30803 : (c6070 a b) = (c6006 a b) := tc_sym (p30802 a b)
theorem p30804 : (c5864 a b) = (c5870 a b) := tc_sym (p30796 a b)
theorem p30805 : (c5864 a b) * TCGen.eval a b TCGen.a = (c6167 a b) := tc_cong a b (p30804 a b) (p30732 a b) rfl
theorem p30806 : (c6167 a b) * TCGen.eval a b TCGen.A = (c5864 a b) := tc_inv a b (p30805 a b)
theorem p30807 : (c5864 a b) = (c5870 a b) := tc_sym (p30796 a b)
theorem p30808 : (c5863 a b) = (c2146 a b) := tc_col a b (p30807 a b) (p23448 a b) (p30735 a b)
theorem p30809 : (c2146 a b) = (c5863 a b) := tc_sym (p30808 a b)
theorem p30810 : (c5863 a b) = (c2146 a b) := tc_sym (p30809 a b)
theorem p30811 : (c5864 a b) = (c5870 a b) := tc_sym (p30796 a b)
theorem p30812 : (c5864 a b) * TCGen.eval a b TCGen.B = (c5871 a b) := tc_cong a b (p30811 a b) (p23464 a b) rfl
theorem p30813 : (c5871 a b) * TCGen.eval a b TCGen.b = (c5864 a b) := tc_inv a b (p30812 a b)
theorem p30814 : (c2579 a b) = (c5310 a b) := tc_sym (p30800 a b)
theorem p30815 : (c2579 a b) * TCGen.eval a b TCGen.a = (c1012 a b) := tc_cong a b (p30814 a b) (p20282 a b) rfl
theorem p30816 : (c1012 a b) * TCGen.eval a b TCGen.A = (c2579 a b) := tc_inv a b (p30815 a b)
theorem p30817 : (c2579 a b) = (c5310 a b) := tc_sym (p30800 a b)
theorem p30818 : (c2579 a b) * TCGen.eval a b TCGen.A = (c5338 a b) := tc_cong a b (p30817 a b) (p20469 a b) rfl
theorem p30819 : (c5338 a b) * TCGen.eval a b TCGen.a = (c2579 a b) := tc_inv a b (p30818 a b)
theorem p30820 : (c6006 a b) = (c6070 a b) := tc_sym (p30803 a b)
theorem p30821 : (c6006 a b) * TCGen.eval a b TCGen.b = (c6069 a b) := tc_cong a b (p30820 a b) (p24277 a b) rfl
theorem p30823 : (c2146 a b) = (c5863 a b) := tc_sym (p30810 a b)
theorem p30824 : (c2146 a b) * TCGen.eval a b TCGen.a = (c5864 a b) := tc_cong a b (p30823 a b) (p23447 a b) rfl
theorem p30825 : (c5864 a b) * TCGen.eval a b TCGen.A = (c2146 a b) := tc_inv a b (p30824 a b)
theorem p30826 : (c2146 a b) = (c5863 a b) := tc_sym (p30810 a b)
theorem p30827 : (c5868 a b) = (c4754 a b) := tc_col a b (p30826 a b) (p30719 a b) (p23446 a b)
theorem p30828 : (c4754 a b) = (c5868 a b) := tc_sym (p30827 a b)
theorem p30829 : (c5868 a b) = (c4754 a b) := tc_sym (p30828 a b)
theorem p30830 : (c4754 a b) = (c5868 a b) := tc_sym (p30829 a b)
theorem p30831 : (c4754 a b) * TCGen.eval a b TCGen.a = (c2146 a b) := tc_cong a b (p30830 a b) (p30720 a b) rfl
theorem p30832 : (c2146 a b) * TCGen.eval a b TCGen.A = (c4754 a b) := tc_inv a b (p30831 a b)
theorem p30833 : (c4754 a b) = (c5868 a b) := tc_sym (p30829 a b)
theorem p30834 : (c5259 a b) = (c5906 a b) := tc_col a b (p30833 a b) (p19747 a b) (p23689 a b)
theorem p30835 : (c5906 a b) = (c5259 a b) := tc_sym (p30834 a b)
theorem p30836 : (c4754 a b) = (c5868 a b) := tc_sym (p30829 a b)
theorem p30837 : (c4753 a b) = (c1005 a b) := tc_col a b (p30836 a b) (p16332 a b) (p30694 a b)
theorem p30838 : (c1005 a b) = (c4753 a b) := tc_sym (p30837 a b)
theorem p30839 : (c4753 a b) = (c1005 a b) := tc_sym (p30838 a b)
theorem p30840 : (c4754 a b) = (c5868 a b) := tc_sym (p30829 a b)
theorem p30841 : (c1635 a b) = (c6226 a b) := tc_col a b (p30840 a b) (p16333 a b) (p30697 a b)
theorem p30842 : (c6226 a b) = (c1635 a b) := tc_sym (p30841 a b)
theorem p30843 : (c5259 a b) = (c5906 a b) := tc_sym (p30835 a b)
theorem p30844 : (c5909 a b) = (c5905 a b) := tc_col a b (p30843 a b) (p23699 a b) (p23687 a b)
theorem p30845 : (c5905 a b) = (c5909 a b) := tc_sym (p30844 a b)
theorem p30846 : (c5909 a b) = (c5905 a b) := tc_sym (p30845 a b)
theorem p30847 : (c1005 a b) = (c4753 a b) := tc_sym (p30839 a b)
theorem p30848 : (c1004 a b) = (c4752 a b) := tc_col a b (p30847 a b) (p3002 a b) (p16330 a b)
theorem p30849 : (c4752 a b) = (c1004 a b) := tc_sym (p30848 a b)
theorem p30850 : (c1005 a b) = (c4753 a b) := tc_sym (p30839 a b)
theorem p30851 : (c1005 a b) * TCGen.eval a b TCGen.B = (c4754 a b) := tc_cong a b (p30850 a b) (p16331 a b) rfl
theorem p30852 : (c4754 a b) * TCGen.eval a b TCGen.b = (c1005 a b) := tc_inv a b (p30851 a b)
theorem p30853 : (c1635 a b) = (c6226 a b) := tc_sym (p30842 a b)
theorem p30854 : (c1636 a b) = (c6227 a b) := tc_col a b (p30853 a b) (p5059 a b) (p24704 a b)
theorem p30855 : (c6227 a b) = (c1636 a b) := tc_sym (p30854 a b)
theorem p30856 : (c5905 a b) = (c5909 a b) := tc_sym (p30846 a b)
theorem p30857 : (c5905 a b) * TCGen.eval a b TCGen.a = (c5259 a b) := tc_cong a b (p30856 a b) (p23698 a b) rfl
theorem p30859 : (c5905 a b) = (c5909 a b) := tc_sym (p30846 a b)
theorem p30860 : (c6171 a b) = (c5908 a b) := tc_col a b (p30859 a b) (p30744 a b) (p23697 a b)
theorem p30861 : (c5908 a b) = (c6171 a b) := tc_sym (p30860 a b)
theorem p30862 : (c6171 a b) = (c5908 a b) := tc_sym (p30861 a b)
theorem p30863 : (c1004 a b) = (c4752 a b) := tc_sym (p30849 a b)
theorem p30864 : (c3496 a b) = (c4751 a b) := tc_col a b (p30863 a b) (p11261 a b) (p16328 a b)
theorem p30865 : (c4751 a b) = (c3496 a b) := tc_sym (p30864 a b)
theorem p30866 : (c1636 a b) = (c6227 a b) := tc_sym (p30855 a b)
theorem p30867 : (c1996 a b) = (c6228 a b) := tc_col a b (p30866 a b) (p6187 a b) (p24706 a b)
theorem p30868 : (c6228 a b) = (c1996 a b) := tc_sym (p30867 a b)
theorem p30869 : (c5908 a b) = (c6171 a b) := tc_sym (p30862 a b)
theorem p30870 : (c5908 a b) * TCGen.eval a b TCGen.A = (c6123 a b) := tc_cong a b (p30869 a b) (p24552 a b) rfl
theorem p30871 : (c6123 a b) * TCGen.eval a b TCGen.a = (c5908 a b) := tc_inv a b (p30870 a b)
theorem p30872 : (c5908 a b) = (c6171 a b) := tc_sym (p30862 a b)
theorem p30873 : (c5908 a b) * TCGen.eval a b TCGen.B = (c5905 a b) := tc_cong a b (p30872 a b) (p30745 a b) rfl
theorem p30875 : (c3496 a b) = (c4751 a b) := tc_sym (p30865 a b)
theorem p30876 : (c3495 a b) = (c4750 a b) := tc_col a b (p30875 a b) (p11259 a b) (p16326 a b)
theorem p30877 : (c4750 a b) = (c3495 a b) := tc_sym (p30876 a b)
theorem p30878 : (c1996 a b) = (c6228 a b) := tc_sym (p30868 a b)
theorem p30879 : (c2142 a b) = (c6229 a b) := tc_col a b (p30878 a b) (p26906 a b) (p24708 a b)
theorem p30880 : (c6229 a b) = (c2142 a b) := tc_sym (p30879 a b)
theorem p30881 : (c3495 a b) = (c4750 a b) := tc_sym (p30877 a b)
theorem p30882 : (c3495 a b) * TCGen.eval a b TCGen.b = (c4739 a b) := tc_cong a b (p30881 a b) (p16925 a b) rfl
theorem p30883 : (c4739 a b) * TCGen.eval a b TCGen.B = (c3495 a b) := tc_inv a b (p30882 a b)
theorem p30884 : (c2142 a b) = (c6229 a b) := tc_sym (p30880 a b)
theorem p30885 : (c5223 a b) = (c6230 a b) := tc_col a b (p30884 a b) (p26912 a b) (p24710 a b)
theorem p30886 : (c6230 a b) = (c5223 a b) := tc_sym (p30885 a b)
theorem p30887 : (c5223 a b) = (c6230 a b) := tc_sym (p30886 a b)
theorem p30888 : (c5223 a b) * TCGen.eval a b TCGen.a = (c5307 a b) := tc_cong a b (p30887 a b) (p24712 a b) rfl
theorem p30889 : (c5307 a b) * TCGen.eval a b TCGen.A = (c5223 a b) := tc_inv a b (p30888 a b)
theorem p30890 : (c5223 a b) = (c6230 a b) := tc_sym (p30886 a b)
theorem p30891 : (c5222 a b) = (c7001 a b) := tc_col a b (p30890 a b) (p18882 a b) (p27964 a b)
theorem p30892 : (c7001 a b) = (c5222 a b) := tc_sym (p30891 a b)
theorem p30893 : (c5222 a b) = (c7001 a b) := tc_sym (p30892 a b)
theorem p30894 : (c5221 a b) = (c7000 a b) := tc_col a b (p30893 a b) (p18880 a b) (p27962 a b)
theorem p30895 : (c7000 a b) = (c5221 a b) := tc_sym (p30894 a b)
theorem p30896 : (c5221 a b) = (c7000 a b) := tc_sym (p30895 a b)
theorem p30897 : (c5221 a b) * TCGen.eval a b TCGen.b = (c6999 a b) := tc_cong a b (p30896 a b) (p27960 a b) rfl
theorem p30898 : (c6999 a b) * TCGen.eval a b TCGen.B = (c5221 a b) := tc_inv a b (p30897 a b)
theorem p30899 : (c975 a b) * TCGen.eval a b TCGen.a = (c598 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c235 a b)) (p2921 a b)) (p2923 a b)) (path_step a b (path_nil a b (c235 a b)) (p3607 a b)) rfl
theorem p30900 : (c975 a b) = (c2087 a b) := tc_col_i a b (p30899 a b) (p6575 a b) rfl
theorem p30901 : (c2087 a b) = (c975 a b) := tc_sym (p30900 a b)
theorem p30902 : (c975 a b) = (c2087 a b) := tc_sym (p30901 a b)
theorem p30903 : (c975 a b) * TCGen.eval a b TCGen.a = (c598 a b) := tc_cong a b (p30902 a b) (p6574 a b) rfl
theorem p30904 : (c598 a b) * TCGen.eval a b TCGen.A = (c975 a b) := tc_inv a b (p30903 a b)
theorem p30905 : (c975 a b) = (c2087 a b) := tc_sym (p30901 a b)
theorem p30906 : (c974 a b) = (c3458 a b) := tc_col a b (p30905 a b) (p2924 a b) (p11160 a b)
theorem p30907 : (c3458 a b) = (c974 a b) := tc_sym (p30906 a b)
theorem p30908 : (c975 a b) = (c2087 a b) := tc_sym (p30901 a b)
theorem p30909 : (c976 a b) = (c2092 a b) := tc_col a b (p30908 a b) (p2925 a b) (p6587 a b)
theorem p30910 : (c2092 a b) = (c976 a b) := tc_sym (p30909 a b)
theorem p30911 : (c975 a b) = (c2087 a b) := tc_sym (p30901 a b)
theorem p30912 : (c987 a b) = (c2086 a b) := tc_col a b (p30911 a b) (p3612 a b) (p6573 a b)
theorem p30913 : (c2086 a b) = (c987 a b) := tc_sym (p30912 a b)
theorem p30914 : (c974 a b) = (c3458 a b) := tc_sym (p30907 a b)
theorem p30915 : (c3359 a b) = (c3457 a b) := tc_col a b (p30914 a b) (p10845 a b) (p11158 a b)
theorem p30916 : (c3457 a b) = (c3359 a b) := tc_sym (p30915 a b)
theorem p30917 : (c976 a b) = (c2092 a b) := tc_sym (p30910 a b)
theorem p30918 : (c977 a b) = (c2091 a b) := tc_col a b (p30917 a b) (p2927 a b) (p6585 a b)
theorem p30919 : (c2091 a b) = (c977 a b) := tc_sym (p30918 a b)
theorem p30920 : (c987 a b) = (c2086 a b) := tc_sym (p30913 a b)
theorem p30921 : (c987 a b) * TCGen.eval a b TCGen.A = (c3451 a b) := tc_cong a b (p30920 a b) (p11125 a b) rfl
theorem p30922 : (c3451 a b) * TCGen.eval a b TCGen.a = (c987 a b) := tc_inv a b (p30921 a b)
theorem p30923 : (c987 a b) = (c2086 a b) := tc_sym (p30913 a b)
theorem p30924 : (c988 a b) = (c2085 a b) := tc_col a b (p30923 a b) (p2961 a b) (p6571 a b)
theorem p30925 : (c2085 a b) = (c988 a b) := tc_sym (p30924 a b)
theorem p30926 : (c3359 a b) = (c3457 a b) := tc_sym (p30916 a b)
theorem p30927 : (c3419 a b) = (c3456 a b) := tc_col a b (p30926 a b) (p11046 a b) (p11156 a b)
theorem p30928 : (c3456 a b) = (c3419 a b) := tc_sym (p30927 a b)
theorem p30929 : (c977 a b) = (c2091 a b) := tc_sym (p30919 a b)
theorem p30930 : (c977 a b) * TCGen.eval a b TCGen.A = (c2090 a b) := tc_cong a b (p30929 a b) (p6583 a b) rfl
theorem p30931 : (c2090 a b) * TCGen.eval a b TCGen.a = (c977 a b) := tc_inv a b (p30930 a b)
theorem p30932 : (c988 a b) = (c2085 a b) := tc_sym (p30925 a b)
theorem p30933 : (c988 a b) * TCGen.eval a b TCGen.A = (c2084 a b) := tc_cong a b (p30932 a b) (p6569 a b) rfl
theorem p30935 : (c3419 a b) = (c3456 a b) := tc_sym (p30928 a b)
theorem p30936 : (c3419 a b) * TCGen.eval a b TCGen.A = (c3391 a b) := tc_cong a b (p30935 a b) (p25586 a b) rfl
theorem p30937 : (c3391 a b) * TCGen.eval a b TCGen.a = (c3419 a b) := tc_inv a b (p30936 a b)
theorem p30938 : (c1237 a b) * TCGen.eval a b TCGen.b = (c1614 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c235 a b)) (p2921 a b)) (p3704 a b)) (p3706 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c235 a b)) (p602 a b)) (p7730 a b)) (p7735 a b)) (p5009 a b)) rfl
theorem p30939 : (c1614 a b) * TCGen.eval a b TCGen.B = (c1237 a b) := tc_inv a b (p30938 a b)
theorem p30940 : (c976 a b) * TCGen.eval a b TCGen.a = (c7203 a b) := rfl
theorem p30941 : (c7203 a b) * TCGen.eval a b TCGen.A = (c976 a b) := tc_inv a b (p30940 a b)
theorem p30942 : (c7203 a b) * TCGen.eval a b TCGen.a = (c7204 a b) := rfl
theorem p30944 : (c7204 a b) * TCGen.eval a b TCGen.b = (c1572 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c235 a b)) (p2921 a b)) (p2923 a b)) (p2925 a b)) (p30940 a b)) (p30942 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c235 a b)) (p602 a b)) (p7730 a b)) (p2732 a b)) (p7744 a b)) (p22281 a b)) (p4788 a b)) rfl
theorem p30945 : (c1572 a b) * TCGen.eval a b TCGen.B = (c7204 a b) := tc_inv a b (p30944 a b)
theorem p30946 : (c1236 a b) * TCGen.eval a b TCGen.A = (c7205 a b) := rfl
theorem p30947 : (c7205 a b) * TCGen.eval a b TCGen.a = (c1236 a b) := tc_inv a b (p30946 a b)
theorem p30948 : (c3388 a b) * TCGen.eval a b TCGen.A = (c7206 a b) := rfl
theorem p30949 : (c7206 a b) * TCGen.eval a b TCGen.a = (c3388 a b) := tc_inv a b (p30948 a b)
theorem p30951 : (c976 a b) * TCGen.eval a b TCGen.A = (c7207 a b) := rfl
theorem p30952 : (c7207 a b) * TCGen.eval a b TCGen.a = (c976 a b) := tc_inv a b (p30951 a b)
theorem p30953 : (c7203 a b) * TCGen.eval a b TCGen.b = (c7208 a b) := rfl
theorem p30954 : (c7208 a b) * TCGen.eval a b TCGen.B = (c7203 a b) := tc_inv a b (p30953 a b)
theorem p30955 : (c7208 a b) * TCGen.eval a b TCGen.A = (c7209 a b) := rfl
theorem p30956 : (c7209 a b) * TCGen.eval a b TCGen.a = (c7208 a b) := tc_inv a b (p30955 a b)
theorem p30957 : (c7208 a b) * TCGen.eval a b TCGen.a = (c3479 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c235 a b)) (p2921 a b)) (p2923 a b)) (p2925 a b)) (p30951 a b)) (p30952 a b)) (p30940 a b)) (p30953 a b)) (p30955 a b)) (p30956 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c235 a b)) (p2921 a b)) (p10845 a b)) (p11046 a b)) (p30936 a b)) (p30937 a b)) (p11214 a b)) rfl
theorem p30958 : (c3479 a b) * TCGen.eval a b TCGen.A = (c7208 a b) := tc_inv a b (p30957 a b)
theorem p30959 : (c3394 a b) * TCGen.eval a b TCGen.B = (c7210 a b) := rfl
theorem p30960 : (c7210 a b) * TCGen.eval a b TCGen.b = (c3394 a b) := tc_inv a b (p30959 a b)
theorem p30961 : (c7210 a b) * TCGen.eval a b TCGen.A = (c7211 a b) := rfl
theorem p30962 : (c7211 a b) * TCGen.eval a b TCGen.a = (c7210 a b) := tc_inv a b (p30961 a b)
theorem p30963 : (c7210 a b) * TCGen.eval a b TCGen.a = (c7212 a b) := rfl
theorem p30964 : (c7212 a b) * TCGen.eval a b TCGen.A = (c7210 a b) := tc_inv a b (p30963 a b)
theorem p30965 : (c7212 a b) * TCGen.eval a b TCGen.B = (c7213 a b) := rfl
theorem p30966 : (c7213 a b) * TCGen.eval a b TCGen.b = (c7212 a b) := tc_inv a b (p30965 a b)
theorem p30967 : (c7213 a b) * TCGen.eval a b TCGen.A = (c7214 a b) := rfl
theorem p30968 : (c7214 a b) * TCGen.eval a b TCGen.a = (c7213 a b) := tc_inv a b (p30967 a b)
theorem p30969 : (c7214 a b) * TCGen.eval a b TCGen.a = (c7205 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c235 a b)) (p2921 a b)) (p2923 a b)) (p3612 a b)) (p30921 a b)) (p30922 a b)) (p10983 a b)) (p30959 a b)) (p30961 a b)) (p30962 a b)) (p30963 a b)) (p30965 a b)) (p30967 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c235 a b)) (p2921 a b)) (p3704 a b)) (p30946 a b)) rfl
theorem p30970 : (c7213 a b) = (c7205 a b) := tc_col a b rfl (p30968 a b) (p30969 a b)
theorem p30971 : (c7205 a b) = (c7213 a b) := tc_sym (p30970 a b)
theorem p30972 : (c7213 a b) = (c7205 a b) := tc_sym (p30971 a b)
theorem p30973 : (c7205 a b) = (c7213 a b) := tc_sym (p30972 a b)
theorem p30974 : (c7205 a b) * TCGen.eval a b TCGen.A = (c7214 a b) := tc_cong a b (p30973 a b) (p30967 a b) rfl
theorem p30976 : (c7205 a b) = (c7213 a b) := tc_sym (p30972 a b)
theorem p30977 : (c7205 a b) * TCGen.eval a b TCGen.b = (c7212 a b) := tc_cong a b (p30976 a b) (p30966 a b) rfl
theorem p30978 : (c7212 a b) * TCGen.eval a b TCGen.B = (c7205 a b) := tc_inv a b (p30977 a b)
theorem p30979 : (c7212 a b) * TCGen.eval a b TCGen.a = (c3191 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c235 a b)) (p2921 a b)) (p3704 a b)) (p30946 a b)) (p30977 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c235 a b)) (p602 a b)) (p1696 a b)) (p19466 a b)) (p1459 a b)) (p18374 a b)) (p1263 a b)) (p1261 a b)) (p1259 a b)) (p8224 a b)) (p10390 a b)) (p10423 a b)) rfl
theorem p30980 : (c3191 a b) * TCGen.eval a b TCGen.A = (c7212 a b) := tc_inv a b (p30979 a b)
theorem p30981 : (c7205 a b) * TCGen.eval a b TCGen.B = (c7215 a b) := rfl
theorem p30983 : (c7215 a b) * TCGen.eval a b TCGen.a = (c7216 a b) := rfl
theorem p30985 : (c7216 a b) * TCGen.eval a b TCGen.b = (c7217 a b) := rfl
theorem p30987 : (c7217 a b) * TCGen.eval a b TCGen.A = (c7218 a b) := rfl
theorem p30989 : (c7218 a b) * TCGen.eval a b TCGen.B = (c7219 a b) := rfl
theorem p30991 : (c7219 a b) * TCGen.eval a b TCGen.a = (c7220 a b) := rfl
theorem p30993 : (c7220 a b) * TCGen.eval a b TCGen.b = (c7221 a b) := rfl
theorem p30995 : (c7221 a b) * TCGen.eval a b TCGen.A = (c7222 a b) := rfl
theorem p30997 : (c7222 a b) * TCGen.eval a b TCGen.B = (c459 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c235 a b)) (p2921 a b)) (p3704 a b)) (p30946 a b)) (p30981 a b)) (p30983 a b)) (p30985 a b)) (p30987 a b)) (p30989 a b)) (p30991 a b)) (p30993 a b)) (p30995 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c235 a b)) (p3600 a b)) (p606 a b)) (p1255 a b)) (p1253 a b)) rfl
theorem p30998 : (c459 a b) * TCGen.eval a b TCGen.b = (c7222 a b) := tc_inv a b (p30997 a b)
theorem p30999 : (c1238 a b) * TCGen.eval a b TCGen.B = (c1613 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c235 a b)) (p2921 a b)) (p10845 a b)) (p26006 a b)) (p10945 a b)) (p3706 a b)) (p3708 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c235 a b)) (p3600 a b)) (p186 a b)) (p605 a b)) (p7730 a b)) (p2733 a b)) (p7727 a b)) (p6384 a b)) (p5009 a b)) (p5007 a b)) rfl
theorem p31000 : (c1613 a b) * TCGen.eval a b TCGen.b = (c1238 a b) := tc_inv a b (p30999 a b)
theorem p31001 : (c1237 a b) * TCGen.eval a b TCGen.a = (c7223 a b) := rfl
theorem p31002 : (c7223 a b) * TCGen.eval a b TCGen.A = (c1237 a b) := tc_inv a b (p31001 a b)
theorem p31004 : (c2135 a b) * TCGen.eval a b TCGen.a = (c7224 a b) := rfl
theorem p31005 : (c7224 a b) * TCGen.eval a b TCGen.A = (c2135 a b) := tc_inv a b (p31004 a b)
theorem p31006 : (c7224 a b) * TCGen.eval a b TCGen.B = (c7225 a b) := rfl
theorem p31007 : (c7225 a b) * TCGen.eval a b TCGen.b = (c7224 a b) := tc_inv a b (p31006 a b)
theorem p31008 : (c7225 a b) * TCGen.eval a b TCGen.a = (c7207 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c236 a b)) (p1696 a b)) (p2729 a b)) (p7744 a b)) (p6722 a b)) (p31004 a b)) (p31006 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c236 a b)) (p603 a b)) (p3607 a b)) (p30904 a b)) (p2925 a b)) (p30951 a b)) rfl
theorem p31009 : (c7207 a b) * TCGen.eval a b TCGen.A = (c7225 a b) := tc_inv a b (p31008 a b)
theorem p31010 : (c2399 a b) * TCGen.eval a b TCGen.a = (c7226 a b) := rfl
theorem p31012 : (c7226 a b) * TCGen.eval a b TCGen.a = (c7227 a b) := rfl
theorem p31014 : (c7227 a b) * TCGen.eval a b TCGen.B = (c7228 a b) := rfl
theorem p31015 : (c7228 a b) * TCGen.eval a b TCGen.b = (c7227 a b) := tc_inv a b (p31014 a b)
theorem p31016 : (c7228 a b) * TCGen.eval a b TCGen.a = (c7214 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c236 a b)) (p1696 a b)) (p2729 a b)) (p2731 a b)) (p7735 a b)) (p7877 a b)) (p31010 a b)) (p31012 a b)) (p31014 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c236 a b)) (p603 a b)) (p3607 a b)) (p30904 a b)) (p2924 a b)) (p3704 a b)) (p30946 a b)) (p30974 a b)) rfl
theorem p31017 : (c7214 a b) * TCGen.eval a b TCGen.A = (c7228 a b) := tc_inv a b (p31016 a b)
theorem p31018 : (c5025 a b) * TCGen.eval a b TCGen.B = (c585 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c236 a b)) (p1696 a b)) (p2729 a b)) (p7744 a b)) (p22281 a b)) (p22282 a b)) (p6722 a b)) (p6720 a b)) (p6718 a b)) (p6717 a b)) (p22315 a b)) (p16724 a b)) (p17001 a b)) (p17000 a b)) (p17121 a b)) (path_step a b (path_nil a b (c236 a b)) (p1696 a b)) rfl
theorem p31019 : (c5025 a b) = (c971 a b) := tc_col_i a b (p31018 a b) (p2913 a b) rfl
theorem p31020 : (c971 a b) = (c5025 a b) := tc_sym (p31019 a b)
theorem p31021 : (c5025 a b) = (c971 a b) := tc_sym (p31020 a b)
theorem p31022 : (c971 a b) = (c5025 a b) := tc_sym (p31021 a b)
theorem p31023 : (c972 a b) = (c4882 a b) := tc_col a b (p31022 a b) (p2915 a b) (p17122 a b)
theorem p31024 : (c4882 a b) = (c972 a b) := tc_sym (p31023 a b)
theorem p31025 : (c971 a b) = (c5025 a b) := tc_sym (p31021 a b)
theorem p31026 : (c520 a b) = (c5026 a b) := tc_col a b (p31025 a b) (p19503 a b) (p17123 a b)
theorem p31027 : (c5026 a b) = (c520 a b) := tc_sym (p31026 a b)
theorem p31028 : (c972 a b) = (c4882 a b) := tc_sym (p31024 a b)
theorem p31029 : (c2078 a b) = (c4975 a b) := tc_col a b (p31028 a b) (p7763 a b) (p17001 a b)
theorem p31030 : (c4975 a b) = (c2078 a b) := tc_sym (p31029 a b)
theorem p31031 : (c972 a b) = (c4882 a b) := tc_sym (p31024 a b)
theorem p31032 : (c2060 a b) = (c4829 a b) := tc_col a b (p31031 a b) (p6508 a b) (p16723 a b)
theorem p31033 : (c4829 a b) = (c2060 a b) := tc_sym (p31032 a b)
theorem p31034 : (c972 a b) = (c4882 a b) := tc_sym (p31024 a b)
theorem p31035 : (c5527 a b) = (c4881 a b) := tc_col a b (p31034 a b) (p21604 a b) (p16722 a b)
theorem p31036 : (c4881 a b) = (c5527 a b) := tc_sym (p31035 a b)
theorem p31037 : (c5527 a b) = (c4881 a b) := tc_sym (p31036 a b)
theorem p31038 : (c520 a b) = (c5026 a b) := tc_sym (p31027 a b)
theorem p31039 : (c519 a b) = (c5027 a b) := tc_col a b (p31038 a b) (p1456 a b) (p17125 a b)
theorem p31040 : (c5027 a b) = (c519 a b) := tc_sym (p31039 a b)
theorem p31041 : (c2078 a b) = (c4975 a b) := tc_sym (p31030 a b)
theorem p31042 : (c2723 a b) = (c4974 a b) := tc_col a b (p31041 a b) (p9037 a b) (p16999 a b)
theorem p31043 : (c4974 a b) = (c2723 a b) := tc_sym (p31042 a b)
theorem p31044 : (c2060 a b) = (c4829 a b) := tc_sym (p31033 a b)
theorem p31045 : (c2061 a b) = (c2935 a b) := tc_col a b (p31044 a b) (p6510 a b) (p16550 a b)
theorem p31046 : (c2935 a b) = (c2061 a b) := tc_sym (p31045 a b)
theorem p31047 : (c2060 a b) = (c4829 a b) := tc_sym (p31033 a b)
theorem p31048 : (c2060 a b) * TCGen.eval a b TCGen.A = (c2134 a b) := tc_cong a b (p31047 a b) (p22316 a b) rfl
theorem p31049 : (c2134 a b) * TCGen.eval a b TCGen.a = (c2060 a b) := tc_inv a b (p31048 a b)
theorem p31050 : (c2060 a b) = (c4829 a b) := tc_sym (p31033 a b)
theorem p31051 : (c2060 a b) * TCGen.eval a b TCGen.b = (c4886 a b) := tc_cong a b (p31050 a b) (p16734 a b) rfl
theorem p31052 : (c4886 a b) * TCGen.eval a b TCGen.B = (c2060 a b) := tc_inv a b (p31051 a b)
theorem p31053 : (c4881 a b) = (c5527 a b) := tc_sym (p31037 a b)
theorem p31054 : (c4880 a b) = (c5526 a b) := tc_col a b (p31053 a b) (p16720 a b) (p21602 a b)
theorem p31055 : (c5526 a b) = (c4880 a b) := tc_sym (p31054 a b)
theorem p31056 : (c4881 a b) = (c5527 a b) := tc_sym (p31037 a b)
theorem p31057 : (c4881 a b) * TCGen.eval a b TCGen.b = (c972 a b) := tc_cong a b (p31056 a b) (p21603 a b) rfl
theorem p31058 : (c972 a b) * TCGen.eval a b TCGen.B = (c4881 a b) := tc_inv a b (p31057 a b)
theorem p31059 : (c519 a b) = (c5027 a b) := tc_sym (p31040 a b)
theorem p31060 : (c2550 a b) = (c5028 a b) := tc_col a b (p31059 a b) (p8363 a b) (p17127 a b)
theorem p31061 : (c5028 a b) = (c2550 a b) := tc_sym (p31060 a b)
theorem p31062 : (c2723 a b) = (c4974 a b) := tc_sym (p31043 a b)
theorem p31063 : (c2723 a b) * TCGen.eval a b TCGen.A = (c4973 a b) := tc_cong a b (p31062 a b) (p16997 a b) rfl
theorem p31064 : (c4973 a b) * TCGen.eval a b TCGen.a = (c2723 a b) := tc_inv a b (p31063 a b)
theorem p31065 : (c2061 a b) = (c2935 a b) := tc_sym (p31046 a b)
theorem p31066 : (c2061 a b) * TCGen.eval a b TCGen.a = (c4830 a b) := tc_cong a b (p31065 a b) (p16583 a b) rfl
theorem p31067 : (c4830 a b) * TCGen.eval a b TCGen.A = (c2061 a b) := tc_inv a b (p31066 a b)
theorem p31068 : (c2061 a b) = (c2935 a b) := tc_sym (p31046 a b)
theorem p31069 : (c2062 a b) = (c2936 a b) := tc_col a b (p31068 a b) (p6512 a b) (p9633 a b)
theorem p31070 : (c2936 a b) = (c2062 a b) := tc_sym (p31069 a b)
theorem p31071 : (c2061 a b) = (c2935 a b) := tc_sym (p31046 a b)
theorem p31072 : (c2061 a b) * TCGen.eval a b TCGen.B = (c111 a b) := tc_cong a b (p31071 a b) (p9632 a b) rfl
theorem p31073 : (c111 a b) * TCGen.eval a b TCGen.b = (c2061 a b) := tc_inv a b (p31072 a b)
theorem p31074 : (c4880 a b) = (c5526 a b) := tc_sym (p31055 a b)
theorem p31075 : (c4880 a b) * TCGen.eval a b TCGen.A = (c5525 a b) := tc_cong a b (p31074 a b) (p21600 a b) rfl
theorem p31077 : (c2550 a b) = (c5028 a b) := tc_sym (p31061 a b)
theorem p31078 : (c3783 a b) = (c5029 a b) := tc_col a b (p31077 a b) (p12729 a b) (p17129 a b)
theorem p31079 : (c5029 a b) = (c3783 a b) := tc_sym (p31078 a b)
theorem p31080 : (c2062 a b) = (c2936 a b) := tc_sym (p31070 a b)
theorem p31081 : (c2062 a b) * TCGen.eval a b TCGen.a = (c4826 a b) := tc_cong a b (p31080 a b) (p16555 a b) rfl
theorem p31082 : (c4826 a b) * TCGen.eval a b TCGen.A = (c2062 a b) := tc_inv a b (p31081 a b)
theorem p31083 : (c2062 a b) = (c2936 a b) := tc_sym (p31070 a b)
theorem p31084 : (c2063 a b) = (c4824 a b) := tc_col a b (p31083 a b) (p6514 a b) (p16558 a b)
theorem p31085 : (c4824 a b) = (c2063 a b) := tc_sym (p31084 a b)
theorem p31086 : (c2062 a b) = (c2936 a b) := tc_sym (p31070 a b)
theorem p31087 : (c2062 a b) * TCGen.eval a b TCGen.b = (c110 a b) := tc_cong a b (p31086 a b) (p16569 a b) rfl
theorem p31088 : (c110 a b) * TCGen.eval a b TCGen.B = (c2062 a b) := tc_inv a b (p31087 a b)
theorem p31089 : (c3783 a b) = (c5029 a b) := tc_sym (p31079 a b)
theorem p31090 : (c3783 a b) * TCGen.eval a b TCGen.b = (c5030 a b) := tc_cong a b (p31089 a b) (p17131 a b) rfl
theorem p31091 : (c5030 a b) * TCGen.eval a b TCGen.B = (c3783 a b) := tc_inv a b (p31090 a b)
theorem p31092 : (c2063 a b) = (c4824 a b) := tc_sym (p31085 a b)
theorem p31093 : (c5327 a b) = (c4844 a b) := tc_col a b (p31092 a b) (p23099 a b) (p16624 a b)
theorem p31094 : (c4844 a b) = (c5327 a b) := tc_sym (p31093 a b)
theorem p31095 : (c5327 a b) = (c4844 a b) := tc_sym (p31094 a b)
theorem p31096 : (c2063 a b) = (c4824 a b) := tc_sym (p31085 a b)
theorem p31097 : (c2039 a b) = (c4823 a b) := tc_col a b (p31096 a b) (p20181 a b) (p16529 a b)
theorem p31098 : (c4823 a b) = (c2039 a b) := tc_sym (p31097 a b)
theorem p31099 : (c2063 a b) = (c4824 a b) := tc_sym (p31085 a b)
theorem p31100 : (c2063 a b) * TCGen.eval a b TCGen.B = (c4842 a b) := tc_cong a b (p31099 a b) (p16627 a b) rfl
theorem p31101 : (c4842 a b) * TCGen.eval a b TCGen.b = (c2063 a b) := tc_inv a b (p31100 a b)
theorem p31102 : (c4844 a b) = (c5327 a b) := tc_sym (p31095 a b)
theorem p31103 : (c4844 a b) * TCGen.eval a b TCGen.a = (c2063 a b) := tc_cong a b (p31102 a b) (p23098 a b) rfl
theorem p31104 : (c2063 a b) * TCGen.eval a b TCGen.A = (c4844 a b) := tc_inv a b (p31103 a b)
theorem p31105 : (c4844 a b) = (c5327 a b) := tc_sym (p31095 a b)
theorem p31106 : (c4893 a b) = (c5328 a b) := tc_col a b (p31105 a b) (p16750 a b) (p20328 a b)
theorem p31107 : (c5328 a b) = (c4893 a b) := tc_sym (p31106 a b)
theorem p31108 : (c4844 a b) = (c5327 a b) := tc_sym (p31095 a b)
theorem p31109 : (c4877 a b) = (c5326 a b) := tc_col a b (p31108 a b) (p16710 a b) (p20327 a b)
theorem p31110 : (c5326 a b) = (c4877 a b) := tc_sym (p31109 a b)
theorem p31111 : (c2039 a b) = (c4823 a b) := tc_sym (p31098 a b)
theorem p31112 : (c2040 a b) = (c4822 a b) := tc_col a b (p31111 a b) (p6460 a b) (p16527 a b)
theorem p31113 : (c4822 a b) = (c2040 a b) := tc_sym (p31112 a b)
theorem p31114 : (c2039 a b) = (c4823 a b) := tc_sym (p31098 a b)
theorem p31115 : (c3475 a b) = (c4938 a b) := tc_col a b (p31114 a b) (p23079 a b) (p16856 a b)
theorem p31116 : (c4938 a b) = (c3475 a b) := tc_sym (p31115 a b)
theorem p31117 : (c4893 a b) = (c5328 a b) := tc_sym (p31107 a b)
theorem p31118 : (c4893 a b) * TCGen.eval a b TCGen.b = (c5329 a b) := tc_cong a b (p31117 a b) (p20330 a b) rfl
theorem p31120 : (c4877 a b) = (c5326 a b) := tc_sym (p31110 a b)
theorem p31121 : (c4877 a b) * TCGen.eval a b TCGen.a = (c5748 a b) := tc_cong a b (p31120 a b) (p23084 a b) rfl
theorem p31122 : (c5748 a b) * TCGen.eval a b TCGen.A = (c4877 a b) := tc_inv a b (p31121 a b)
theorem p31123 : (c4877 a b) = (c5326 a b) := tc_sym (p31110 a b)
theorem p31124 : (c4876 a b) = (c5318 a b) := tc_col a b (p31123 a b) (p16708 a b) (p20325 a b)
theorem p31125 : (c5318 a b) = (c4876 a b) := tc_sym (p31124 a b)
theorem p31126 : (c2040 a b) = (c4822 a b) := tc_sym (p31113 a b)
theorem p31127 : (c1913 a b) = (c4821 a b) := tc_col a b (p31126 a b) (p22971 a b) (p16525 a b)
theorem p31128 : (c4821 a b) = (c1913 a b) := tc_sym (p31127 a b)
theorem p31129 : (c3475 a b) = (c4938 a b) := tc_sym (p31116 a b)
theorem p31130 : (c3475 a b) * TCGen.eval a b TCGen.A = (c4950 a b) := tc_cong a b (p31129 a b) (p16939 a b) rfl
theorem p31131 : (c4950 a b) * TCGen.eval a b TCGen.a = (c3475 a b) := tc_inv a b (p31130 a b)
theorem p31132 : (c3475 a b) = (c4938 a b) := tc_sym (p31116 a b)
theorem p31133 : (c3476 a b) = (c4937 a b) := tc_col a b (p31132 a b) (p11205 a b) (p16854 a b)
theorem p31134 : (c4937 a b) = (c3476 a b) := tc_sym (p31133 a b)
theorem p31135 : (c4876 a b) = (c5318 a b) := tc_sym (p31125 a b)
theorem p31136 : (c1701 a b) = (c5316 a b) := tc_col a b (p31135 a b) (p16706 a b) (p20303 a b)
theorem p31137 : (c5316 a b) = (c1701 a b) := tc_sym (p31136 a b)
theorem p31138 : (c4876 a b) = (c5318 a b) := tc_sym (p31125 a b)
theorem p31139 : (c4876 a b) * TCGen.eval a b TCGen.b = (c5753 a b) := tc_cong a b (p31138 a b) (p23100 a b) rfl
theorem p31140 : (c5753 a b) * TCGen.eval a b TCGen.B = (c4876 a b) := tc_inv a b (p31139 a b)
theorem p31141 : (c4876 a b) = (c5318 a b) := tc_sym (p31125 a b)
theorem p31142 : (c4876 a b) * TCGen.eval a b TCGen.B = (c967 a b) := tc_cong a b (p31141 a b) (p20304 a b) rfl
theorem p31143 : (c967 a b) * TCGen.eval a b TCGen.b = (c4876 a b) := tc_inv a b (p31142 a b)
theorem p31144 : (c1913 a b) = (c4821 a b) := tc_sym (p31128 a b)
theorem p31145 : (c3558 a b) = (c4820 a b) := tc_col a b (p31144 a b) (p19651 a b) (p16523 a b)
theorem p31146 : (c4820 a b) = (c3558 a b) := tc_sym (p31145 a b)
theorem p31147 : (c3476 a b) = (c4937 a b) := tc_sym (p31134 a b)
theorem p31148 : (c3476 a b) * TCGen.eval a b TCGen.A = (c4936 a b) := tc_cong a b (p31147 a b) (p16852 a b) rfl
theorem p31149 : (c4936 a b) * TCGen.eval a b TCGen.a = (c3476 a b) := tc_inv a b (p31148 a b)
theorem p31150 : (c1701 a b) = (c5316 a b) := tc_sym (p31137 a b)
theorem p31151 : (c7169 a b) = (c5317 a b) := tc_col a b (p31150 a b) (p30443 a b) (p20300 a b)
theorem p31152 : (c5317 a b) = (c7169 a b) := tc_sym (p31151 a b)
theorem p31153 : (c7169 a b) = (c5317 a b) := tc_sym (p31152 a b)
theorem p31154 : (c1701 a b) = (c5316 a b) := tc_sym (p31137 a b)
theorem p31155 : (c1676 a b) = (c5301 a b) := tc_col a b (p31154 a b) (p5253 a b) (p20299 a b)
theorem p31156 : (c5301 a b) = (c1676 a b) := tc_sym (p31155 a b)
theorem p31157 : (c3558 a b) = (c4820 a b) := tc_sym (p31146 a b)
theorem p31158 : (c4331 a b) = (c4819 a b) := tc_col a b (p31157 a b) (p26955 a b) (p16521 a b)
theorem p31159 : (c4819 a b) = (c4331 a b) := tc_sym (p31158 a b)
theorem p31160 : (c5317 a b) = (c7169 a b) := tc_sym (p31153 a b)
theorem p31161 : (c5317 a b) * TCGen.eval a b TCGen.a = (c1701 a b) := tc_cong a b (p31160 a b) (p30442 a b) rfl
theorem p31162 : (c1701 a b) * TCGen.eval a b TCGen.A = (c5317 a b) := tc_inv a b (p31161 a b)
theorem p31163 : (c5317 a b) = (c7169 a b) := tc_sym (p31153 a b)
theorem p31164 : (c5317 a b) * TCGen.eval a b TCGen.B = (c7168 a b) := tc_cong a b (p31163 a b) (p30441 a b) rfl
theorem p31165 : (c7168 a b) * TCGen.eval a b TCGen.b = (c5317 a b) := tc_inv a b (p31164 a b)
theorem p31166 : (c1676 a b) = (c5301 a b) := tc_sym (p31156 a b)
theorem p31167 : (c1677 a b) = (c5302 a b) := tc_col a b (p31166 a b) (p5196 a b) (p20186 a b)
theorem p31168 : (c5302 a b) = (c1677 a b) := tc_sym (p31167 a b)
theorem p31169 : (c1676 a b) = (c5301 a b) := tc_sym (p31156 a b)
theorem p31170 : (c1751 a b) = (c1057 a b) := tc_col a b (p31169 a b) (p5425 a b) (p20185 a b)
theorem p31171 : (c1057 a b) = (c1751 a b) := tc_sym (p31170 a b)
theorem p31172 : (c1751 a b) = (c1057 a b) := tc_sym (p31171 a b)
theorem p31173 : (c4331 a b) = (c4819 a b) := tc_sym (p31159 a b)
theorem p31174 : (c3784 a b) = (c4818 a b) := tc_col a b (p31173 a b) (p26945 a b) (p16519 a b)
theorem p31175 : (c4818 a b) = (c3784 a b) := tc_sym (p31174 a b)
theorem p31176 : (c1677 a b) = (c5302 a b) := tc_sym (p31168 a b)
theorem p31177 : (c1677 a b) * TCGen.eval a b TCGen.B = (c5303 a b) := tc_cong a b (p31176 a b) (p20188 a b) rfl
theorem p31178 : (c5303 a b) * TCGen.eval a b TCGen.b = (c1677 a b) := tc_inv a b (p31177 a b)
theorem p31179 : (c1057 a b) = (c1751 a b) := tc_sym (p31172 a b)
theorem p31180 : (c1057 a b) * TCGen.eval a b TCGen.a = (c1676 a b) := tc_cong a b (p31179 a b) (p5424 a b) rfl
theorem p31181 : (c1676 a b) * TCGen.eval a b TCGen.A = (c1057 a b) := tc_inv a b (p31180 a b)
theorem p31182 : (c1057 a b) = (c1751 a b) := tc_sym (p31172 a b)
theorem p31183 : (c928 a b) = (c1750 a b) := tc_col a b (p31182 a b) (p3133 a b) (p5423 a b)
theorem p31184 : (c1750 a b) = (c928 a b) := tc_sym (p31183 a b)
theorem p31185 : (c3784 a b) = (c4818 a b) := tc_sym (p31175 a b)
theorem p31186 : (c3784 a b) * TCGen.eval a b TCGen.B = (c4817 a b) := tc_cong a b (p31185 a b) (p16517 a b) rfl
theorem p31187 : (c4817 a b) * TCGen.eval a b TCGen.b = (c3784 a b) := tc_inv a b (p31186 a b)
theorem p31188 : (c928 a b) = (c1750 a b) := tc_sym (p31184 a b)
theorem p31189 : (c904 a b) = (c1749 a b) := tc_col a b (p31188 a b) (p2777 a b) (p5421 a b)
theorem p31190 : (c1749 a b) = (c904 a b) := tc_sym (p31189 a b)
theorem p31191 : (c904 a b) = (c1749 a b) := tc_sym (p31190 a b)
theorem p31192 : (c939 a b) = (c1748 a b) := tc_col a b (p31191 a b) (p2805 a b) (p5419 a b)
theorem p31193 : (c1748 a b) = (c939 a b) := tc_sym (p31192 a b)
theorem p31194 : (c939 a b) = (c1748 a b) := tc_sym (p31193 a b)
theorem p31195 : (c1000 a b) = (c1747 a b) := tc_col a b (p31194 a b) (p2990 a b) (p5417 a b)
theorem p31196 : (c1747 a b) = (c1000 a b) := tc_sym (p31195 a b)
theorem p31197 : (c1000 a b) = (c1747 a b) := tc_sym (p31196 a b)
theorem p31198 : (c999 a b) = (c1746 a b) := tc_col a b (p31197 a b) (p2988 a b) (p5415 a b)
theorem p31199 : (c1746 a b) = (c999 a b) := tc_sym (p31198 a b)
theorem p31200 : (c999 a b) = (c1746 a b) := tc_sym (p31199 a b)
theorem p31201 : (c3079 a b) = (c1745 a b) := tc_col a b (p31200 a b) (p18654 a b) (p5413 a b)
theorem p31202 : (c1745 a b) = (c3079 a b) := tc_sym (p31201 a b)
theorem p31203 : (c3079 a b) = (c1745 a b) := tc_sym (p31202 a b)
theorem p31204 : (c1745 a b) = (c3079 a b) := tc_sym (p31203 a b)
theorem p31205 : (c1745 a b) * TCGen.eval a b TCGen.A = (c999 a b) := tc_cong a b (p31204 a b) (p18655 a b) rfl
theorem p31206 : (c999 a b) * TCGen.eval a b TCGen.a = (c1745 a b) := tc_inv a b (p31205 a b)
theorem p31207 : (c1745 a b) = (c3079 a b) := tc_sym (p31203 a b)
theorem p31208 : (c1744 a b) = (c3080 a b) := tc_col a b (p31207 a b) (p5411 a b) (p10080 a b)
theorem p31209 : (c3080 a b) = (c1744 a b) := tc_sym (p31208 a b)
theorem p31210 : (c1744 a b) = (c3080 a b) := tc_sym (p31209 a b)
theorem p31211 : (c1744 a b) * TCGen.eval a b TCGen.a = (c3081 a b) := tc_cong a b (p31210 a b) (p10082 a b) rfl
theorem p31212 : (c3081 a b) * TCGen.eval a b TCGen.A = (c1744 a b) := tc_inv a b (p31211 a b)
theorem p31213 : (c4510 a b) * TCGen.eval a b TCGen.a = (c7229 a b) := rfl
theorem p31214 : (c7229 a b) * TCGen.eval a b TCGen.A = (c4510 a b) := tc_inv a b (p31213 a b)
theorem p31215 : (c7229 a b) * TCGen.eval a b TCGen.b = (c5381 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c236 a b)) (p1696 a b)) (p2913 a b)) (p2917 a b)) (p18118 a b)) (p7460 a b)) (p15861 a b)) (p21480 a b)) (p15348 a b)) (p31213 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c236 a b)) (p603 a b)) (p3607 a b)) (p1815 a b)) (p19286 a b)) (p19291 a b)) (p20672 a b)) rfl
theorem p31216 : (c5381 a b) * TCGen.eval a b TCGen.B = (c7229 a b) := tc_inv a b (p31215 a b)
theorem p31217 : (c4881 a b) * TCGen.eval a b TCGen.a = (c7230 a b) := rfl
theorem p31218 : (c7230 a b) * TCGen.eval a b TCGen.A = (c4881 a b) := tc_inv a b (p31217 a b)
theorem p31219 : (c7230 a b) * TCGen.eval a b TCGen.b = (c7231 a b) := rfl
theorem p31221 : (c7231 a b) * TCGen.eval a b TCGen.A = (c7232 a b) := rfl
theorem p31223 : (c7232 a b) * TCGen.eval a b TCGen.B = (c7233 a b) := rfl
theorem p31225 : (c7233 a b) * TCGen.eval a b TCGen.a = (c7234 a b) := rfl
theorem p31227 : (c7234 a b) * TCGen.eval a b TCGen.b = (c7235 a b) := rfl
theorem p31229 : (c7235 a b) * TCGen.eval a b TCGen.A = (c7236 a b) := rfl
theorem p31231 : (c7236 a b) * TCGen.eval a b TCGen.B = (c3419 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c236 a b)) (p1696 a b)) (p2913 a b)) (p2915 a b)) (p31058 a b)) (p31217 a b)) (p31219 a b)) (p31221 a b)) (p31223 a b)) (p31225 a b)) (p31227 a b)) (p31229 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c236 a b)) (p603 a b)) (p2921 a b)) (p10845 a b)) (p11046 a b)) rfl
theorem p31233 : (c5165 a b) * TCGen.eval a b TCGen.b = (c792 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c236 a b)) (p1696 a b)) (p2913 a b)) (p19503 a b)) (p1457 a b)) (p19132 a b)) (p22378 a b)) (p22374 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c236 a b)) (p604 a b)) (p185 a b)) (p3601 a b)) (p3607 a b)) (p1815 a b)) (p1813 a b)) (p1818 a b)) (p2328 a b)) rfl
theorem p31234 : (c5165 a b) = (c4166 a b) := tc_col_i a b (p31233 a b) (p14263 a b) rfl
theorem p31235 : (c4166 a b) = (c5165 a b) := tc_sym (p31234 a b)
theorem p31236 : (c5165 a b) = (c4166 a b) := tc_sym (p31235 a b)
theorem p31237 : (c4166 a b) = (c5165 a b) := tc_sym (p31236 a b)
theorem p31238 : (c5159 a b) = (c5164 a b) := tc_col a b (p31237 a b) (p19173 a b) (p18503 a b)
theorem p31239 : (c5164 a b) = (c5159 a b) := tc_sym (p31238 a b)
theorem p31240 : (c4166 a b) = (c5165 a b) := tc_sym (p31236 a b)
theorem p31241 : (c4166 a b) * TCGen.eval a b TCGen.B = (c2595 a b) := tc_cong a b (p31240 a b) (p22375 a b) rfl
theorem p31242 : (c2595 a b) * TCGen.eval a b TCGen.b = (c4166 a b) := tc_inv a b (p31241 a b)
theorem p31243 : (c5159 a b) = (c5164 a b) := tc_sym (p31239 a b)
theorem p31244 : (c5158 a b) = (c5163 a b) := tc_col a b (p31243 a b) (p18489 a b) (p18501 a b)
theorem p31245 : (c5163 a b) = (c5158 a b) := tc_sym (p31244 a b)
theorem p31246 : (c5158 a b) = (c5163 a b) := tc_sym (p31245 a b)
theorem p31247 : (c5158 a b) * TCGen.eval a b TCGen.b = (c5162 a b) := tc_cong a b (p31246 a b) (p18499 a b) rfl
theorem p31249 : (c3401 a b) * TCGen.eval a b TCGen.b = (c7237 a b) := rfl
theorem p31250 : (c7237 a b) * TCGen.eval a b TCGen.B = (c3401 a b) := tc_inv a b (p31249 a b)
theorem p31251 : (c7237 a b) * TCGen.eval a b TCGen.b = (c7238 a b) := rfl
theorem p31252 : (c7238 a b) * TCGen.eval a b TCGen.B = (c7237 a b) := tc_inv a b (p31251 a b)
theorem p31253 : (c7238 a b) * TCGen.eval a b TCGen.a = (c7239 a b) := rfl
theorem p31254 : (c7239 a b) * TCGen.eval a b TCGen.A = (c7238 a b) := tc_inv a b (p31253 a b)
theorem p31255 : (c7239 a b) * TCGen.eval a b TCGen.b = (c7240 a b) := rfl
theorem p31256 : (c7240 a b) * TCGen.eval a b TCGen.B = (c7239 a b) := tc_inv a b (p31255 a b)
theorem p31257 : (c7240 a b) * TCGen.eval a b TCGen.b = (c3452 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c237 a b)) (p3549 a b)) (p3685 a b)) (p10970 a b)) (p11003 a b)) (p31249 a b)) (p31251 a b)) (p31253 a b)) (p31255 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c237 a b)) (p1255 a b)) (p11136 a b)) (p11126 a b)) rfl
theorem p31258 : (c3452 a b) * TCGen.eval a b TCGen.B = (c7240 a b) := tc_inv a b (p31257 a b)
theorem p31259 : (c3401 a b) * TCGen.eval a b TCGen.B = (c7241 a b) := rfl
theorem p31260 : (c7241 a b) * TCGen.eval a b TCGen.b = (c3401 a b) := tc_inv a b (p31259 a b)
theorem p31261 : (c7241 a b) * TCGen.eval a b TCGen.B = (c7242 a b) := rfl
theorem p31263 : (c7242 a b) * TCGen.eval a b TCGen.a = (c7243 a b) := rfl
theorem p31264 : (c7243 a b) * TCGen.eval a b TCGen.A = (c7242 a b) := tc_inv a b (p31263 a b)
theorem p31265 : (c7243 a b) * TCGen.eval a b TCGen.B = (c5272 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c237 a b)) (p3549 a b)) (p3551 a b)) (p3952 a b)) (p11003 a b)) (p31259 a b)) (p31261 a b)) (p31263 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c237 a b)) (p3779 a b)) (p10900 a b)) (p11126 a b)) (p19844 a b)) rfl
theorem p31266 : (c5272 a b) * TCGen.eval a b TCGen.b = (c7243 a b) := tc_inv a b (p31265 a b)
theorem p31267 : (c2822 a b) * TCGen.eval a b TCGen.a = (c7244 a b) := rfl
theorem p31268 : (c7244 a b) * TCGen.eval a b TCGen.A = (c2822 a b) := tc_inv a b (p31267 a b)
theorem p31269 : (c7244 a b) * TCGen.eval a b TCGen.b = (c6731 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c237 a b)) (p3549 a b)) (p3685 a b)) (p3720 a b)) (p29649 a b)) (p31267 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c237 a b)) (p3779 a b)) (p3777 a b)) (p19128 a b)) (p26906 a b)) (p6737 a b)) (p6739 a b)) (p6741 a b)) (p6903 a b)) (p28936 a b)) (p28929 a b)) rfl
theorem p31270 : (c6731 a b) * TCGen.eval a b TCGen.B = (c7244 a b) := tc_inv a b (p31269 a b)
theorem p31271 : (c1323 a b) * TCGen.eval a b TCGen.a = (c716 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c237 a b)) (p3549 a b)) (p3685 a b)) (p3683 a b)) (p10978 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c237 a b)) (p3779 a b)) (p10753 a b)) (p11185 a b)) (p28397 a b)) (p22504 a b)) (p29571 a b)) (p29597 a b)) (p22828 a b)) (p6534 a b)) (p6247 a b)) (p14125 a b)) rfl
theorem p31272 : (c1323 a b) = (c4148 a b) := tc_col_i a b (p31271 a b) (p14213 a b) rfl
theorem p31273 : (c4148 a b) = (c1323 a b) := tc_sym (p31272 a b)
theorem p31274 : (c1323 a b) = (c4148 a b) := tc_sym (p31273 a b)
theorem p31275 : (c1323 a b) * TCGen.eval a b TCGen.a = (c716 a b) := tc_cong a b (p31274 a b) (p14212 a b) rfl
theorem p31276 : (c716 a b) * TCGen.eval a b TCGen.A = (c1323 a b) := tc_inv a b (p31275 a b)
theorem p31277 : (c1323 a b) = (c4148 a b) := tc_sym (p31273 a b)
theorem p31278 : (c3430 a b) = (c4149 a b) := tc_col a b (p31277 a b) (p11074 a b) (p14210 a b)
theorem p31279 : (c4149 a b) = (c3430 a b) := tc_sym (p31278 a b)
theorem p31283 : (c1323 a b) = (c4148 a b) := tc_sym (p31273 a b)
theorem p31284 : (c1322 a b) = (c4131 a b) := tc_col a b (p31283 a b) (p3944 a b) (p14209 a b)
theorem p31285 : (c4131 a b) = (c1322 a b) := tc_sym (p31284 a b)
theorem p31286 : (c3430 a b) = (c4149 a b) := tc_sym (p31279 a b)
theorem p31287 : (c3430 a b) * TCGen.eval a b TCGen.B = (c5714 a b) := tc_cong a b (p31286 a b) (p22982 a b) rfl
theorem p31288 : (c5714 a b) * TCGen.eval a b TCGen.b = (c3430 a b) := tc_inv a b (p31287 a b)
theorem p31289 : (c1322 a b) = (c4131 a b) := tc_sym (p31285 a b)
theorem p31290 : (c6863 a b) = (c4132 a b) := tc_col a b (p31289 a b) (p27573 a b) (p14167 a b)
theorem p31291 : (c4132 a b) = (c6863 a b) := tc_sym (p31290 a b)
theorem p31292 : (c6863 a b) = (c4132 a b) := tc_sym (p31291 a b)
theorem p31293 : (c1322 a b) = (c4131 a b) := tc_sym (p31285 a b)
theorem p31294 : (c1322 a b) * TCGen.eval a b TCGen.A = (c782 a b) := tc_cong a b (p31293 a b) (p14166 a b) rfl
theorem p31295 : (c782 a b) * TCGen.eval a b TCGen.a = (c1322 a b) := tc_inv a b (p31294 a b)
theorem p31296 : (c1322 a b) = (c4131 a b) := tc_sym (p31285 a b)
theorem p31297 : (c1197 a b) = (c4212 a b) := tc_col a b (p31296 a b) (p3942 a b) (p14422 a b)
theorem p31298 : (c4212 a b) = (c1197 a b) := tc_sym (p31297 a b)
theorem p31299 : (c4132 a b) = (c6863 a b) := tc_sym (p31292 a b)
theorem p31300 : (c7140 a b) = (c6864 a b) := tc_col a b (p31299 a b) (p29701 a b) (p27575 a b)
theorem p31301 : (c6864 a b) = (c7140 a b) := tc_sym (p31300 a b)
theorem p31302 : (c7140 a b) = (c6864 a b) := tc_sym (p31301 a b)
theorem p31303 : (c4132 a b) = (c6863 a b) := tc_sym (p31292 a b)
theorem p31304 : (c4132 a b) * TCGen.eval a b TCGen.A = (c1322 a b) := tc_cong a b (p31303 a b) (p27574 a b) rfl
theorem p31305 : (c1322 a b) * TCGen.eval a b TCGen.a = (c4132 a b) := tc_inv a b (p31304 a b)
theorem p31306 : (c1197 a b) = (c4212 a b) := tc_sym (p31298 a b)
theorem p31307 : (c1198 a b) = (c4213 a b) := tc_col a b (p31306 a b) (p3561 a b) (p14424 a b)
theorem p31308 : (c4213 a b) = (c1198 a b) := tc_sym (p31307 a b)
theorem p31309 : (c1197 a b) = (c4212 a b) := tc_sym (p31298 a b)
theorem p31310 : (c1225 a b) = (c4234 a b) := tc_col a b (p31309 a b) (p3678 a b) (p14474 a b)
theorem p31311 : (c4234 a b) = (c1225 a b) := tc_sym (p31310 a b)
theorem p31312 : (c6864 a b) = (c7140 a b) := tc_sym (p31302 a b)
theorem p31313 : (c6864 a b) * TCGen.eval a b TCGen.A = (c4132 a b) := tc_cong a b (p31312 a b) (p29702 a b) rfl
theorem p31315 : (c6864 a b) = (c7140 a b) := tc_sym (p31302 a b)
theorem p31316 : (c6865 a b) = (c7141 a b) := tc_col a b (p31315 a b) (p27577 a b) (p29703 a b)
theorem p31317 : (c7141 a b) = (c6865 a b) := tc_sym (p31316 a b)
theorem p31318 : (c1198 a b) = (c4213 a b) := tc_sym (p31308 a b)
theorem p31319 : (c1432 a b) = (c4214 a b) := tc_col a b (p31318 a b) (p11869 a b) (p14426 a b)
theorem p31320 : (c4214 a b) = (c1432 a b) := tc_sym (p31319 a b)
theorem p31321 : (c1225 a b) = (c4234 a b) := tc_sym (p31311 a b)
theorem p31322 : (c1323 a b) = (c4235 a b) := tc_col a b (p31321 a b) (p10978 a b) (p14476 a b)
theorem p31323 : (c4235 a b) = (c1323 a b) := tc_sym (p31322 a b)
theorem p31324 : (c6865 a b) = (c7141 a b) := tc_sym (p31317 a b)
theorem p31325 : (c6791 a b) = (c7142 a b) := tc_col a b (p31324 a b) (p27579 a b) (p29705 a b)
theorem p31326 : (c7142 a b) = (c6791 a b) := tc_sym (p31325 a b)
theorem p31327 : (c1432 a b) = (c4214 a b) := tc_sym (p31320 a b)
theorem p31328 : (c3661 a b) = (c4215 a b) := tc_col a b (p31327 a b) (p12172 a b) (p14428 a b)
theorem p31329 : (c4215 a b) = (c3661 a b) := tc_sym (p31328 a b)
theorem p31330 : (c1323 a b) = (c4235 a b) := tc_sym (p31323 a b)
theorem p31331 : (c716 a b) = (c4236 a b) := tc_col a b (p31330 a b) (p31275 a b) (p14478 a b)
theorem p31332 : (c4236 a b) = (c716 a b) := tc_sym (p31331 a b)
theorem p31333 : (c6791 a b) = (c7142 a b) := tc_sym (p31326 a b)
theorem p31334 : (c6313 a b) = (c2019 a b) := tc_col a b (p31333 a b) (p27350 a b) (p29707 a b)
theorem p31335 : (c2019 a b) = (c6313 a b) := tc_sym (p31334 a b)
theorem p31336 : (c6313 a b) = (c2019 a b) := tc_sym (p31335 a b)
theorem p31337 : (c3661 a b) = (c4215 a b) := tc_sym (p31329 a b)
theorem p31338 : (c3661 a b) * TCGen.eval a b TCGen.B = (c4216 a b) := tc_cong a b (p31337 a b) (p14430 a b) rfl
theorem p31339 : (c4216 a b) * TCGen.eval a b TCGen.b = (c3661 a b) := tc_inv a b (p31338 a b)
theorem p31340 : (c716 a b) = (c4236 a b) := tc_sym (p31332 a b)
theorem p31341 : (c4238 a b) = (c4237 a b) := tc_col a b (p31340 a b) (p14484 a b) (p14480 a b)
theorem p31342 : (c4237 a b) = (c4238 a b) := tc_sym (p31341 a b)
theorem p31343 : (c4238 a b) = (c4237 a b) := tc_sym (p31342 a b)
theorem p31344 : (c2019 a b) = (c6313 a b) := tc_sym (p31336 a b)
theorem p31345 : (c2020 a b) = (c6314 a b) := tc_col a b (p31344 a b) (p6366 a b) (p25025 a b)
theorem p31346 : (c6314 a b) = (c2020 a b) := tc_sym (p31345 a b)
theorem p31347 : (c2019 a b) = (c6313 a b) := tc_sym (p31336 a b)
theorem p31348 : (c2019 a b) * TCGen.eval a b TCGen.A = (c6791 a b) := tc_cong a b (p31347 a b) (p27351 a b) rfl
theorem p31349 : (c6791 a b) * TCGen.eval a b TCGen.a = (c2019 a b) := tc_inv a b (p31348 a b)
theorem p31350 : (c2019 a b) = (c6313 a b) := tc_sym (p31336 a b)
theorem p31351 : (c2019 a b) * TCGen.eval a b TCGen.b = (c212 a b) := tc_cong a b (p31350 a b) (p25024 a b) rfl
theorem p31352 : (c212 a b) * TCGen.eval a b TCGen.B = (c2019 a b) := tc_inv a b (p31351 a b)
theorem p31353 : (c2019 a b) = (c6313 a b) := tc_sym (p31336 a b)
theorem p31354 : (c2018 a b) = (c6806 a b) := tc_col a b (p31353 a b) (p6365 a b) (p27387 a b)
theorem p31355 : (c6806 a b) = (c2018 a b) := tc_sym (p31354 a b)
theorem p31356 : (c4237 a b) = (c4238 a b) := tc_sym (p31343 a b)
theorem p31357 : (c5799 a b) = (c5804 a b) := tc_col a b (p31356 a b) (p23233 a b) (p23247 a b)
theorem p31358 : (c5804 a b) = (c5799 a b) := tc_sym (p31357 a b)
theorem p31359 : (c4237 a b) = (c4238 a b) := tc_sym (p31343 a b)
theorem p31360 : (c4249 a b) = (c4247 a b) := tc_col a b (p31359 a b) (p14598 a b) (p14592 a b)
theorem p31361 : (c4247 a b) = (c4249 a b) := tc_sym (p31360 a b)
theorem p31362 : (c4249 a b) = (c4247 a b) := tc_sym (p31361 a b)
theorem p31363 : (c4237 a b) = (c4238 a b) := tc_sym (p31343 a b)
theorem p31364 : (c4237 a b) * TCGen.eval a b TCGen.b = (c716 a b) := tc_cong a b (p31363 a b) (p14485 a b) rfl
theorem p31365 : (c716 a b) * TCGen.eval a b TCGen.B = (c4237 a b) := tc_inv a b (p31364 a b)
theorem p31366 : (c2020 a b) = (c6314 a b) := tc_sym (p31346 a b)
theorem p31367 : (c4204 a b) = (c6821 a b) := tc_col a b (p31366 a b) (p14394 a b) (p27435 a b)
theorem p31368 : (c6821 a b) = (c4204 a b) := tc_sym (p31367 a b)
theorem p31369 : (c2020 a b) = (c6314 a b) := tc_sym (p31346 a b)
theorem p31370 : (c734 a b) = (c6315 a b) := tc_col a b (p31369 a b) (p6368 a b) (p25027 a b)
theorem p31371 : (c6315 a b) = (c734 a b) := tc_sym (p31370 a b)
theorem p31372 : (c2020 a b) = (c6314 a b) := tc_sym (p31346 a b)
theorem p31373 : (c2020 a b) * TCGen.eval a b TCGen.B = (c6902 a b) := tc_cong a b (p31372 a b) (p27674 a b) rfl
theorem p31374 : (c6902 a b) * TCGen.eval a b TCGen.b = (c2020 a b) := tc_inv a b (p31373 a b)
theorem p31375 : (c2018 a b) = (c6806 a b) := tc_sym (p31355 a b)
theorem p31376 : (c2017 a b) = (c6870 a b) := tc_col a b (p31375 a b) (p6363 a b) (p27595 a b)
theorem p31377 : (c6870 a b) = (c2017 a b) := tc_sym (p31376 a b)
theorem p31378 : (c2018 a b) = (c6806 a b) := tc_sym (p31355 a b)
theorem p31379 : (c2018 a b) * TCGen.eval a b TCGen.A = (c6869 a b) := tc_cong a b (p31378 a b) (p27592 a b) rfl
theorem p31380 : (c6869 a b) * TCGen.eval a b TCGen.a = (c2018 a b) := tc_inv a b (p31379 a b)
theorem p31381 : (c2018 a b) = (c6806 a b) := tc_sym (p31355 a b)
theorem p31382 : (c2018 a b) * TCGen.eval a b TCGen.B = (c213 a b) := tc_cong a b (p31381 a b) (p27563 a b) rfl
theorem p31383 : (c213 a b) * TCGen.eval a b TCGen.b = (c2018 a b) := tc_inv a b (p31382 a b)
theorem p31384 : (c5799 a b) = (c5804 a b) := tc_sym (p31358 a b)
theorem p31385 : (c5800 a b) = (c5805 a b) := tc_col a b (p31384 a b) (p23235 a b) (p23249 a b)
theorem p31386 : (c5805 a b) = (c5800 a b) := tc_sym (p31385 a b)
theorem p31387 : (c4247 a b) = (c4249 a b) := tc_sym (p31362 a b)
theorem p31388 : (c4247 a b) * TCGen.eval a b TCGen.a = (c4237 a b) := tc_cong a b (p31387 a b) (p14597 a b) rfl
theorem p31389 : (c4237 a b) * TCGen.eval a b TCGen.A = (c4247 a b) := tc_inv a b (p31388 a b)
theorem p31390 : (c4247 a b) = (c4249 a b) := tc_sym (p31362 a b)
theorem p31391 : (c5757 a b) = (c5762 a b) := tc_col a b (p31390 a b) (p23111 a b) (p23123 a b)
theorem p31392 : (c5762 a b) = (c5757 a b) := tc_sym (p31391 a b)
theorem p31393 : (c4247 a b) = (c4249 a b) := tc_sym (p31362 a b)
theorem p31394 : (c4247 a b) * TCGen.eval a b TCGen.b = (c4248 a b) := tc_cong a b (p31393 a b) (p14596 a b) rfl
theorem p31395 : (c4248 a b) * TCGen.eval a b TCGen.B = (c4247 a b) := tc_inv a b (p31394 a b)
theorem p31396 : (c4204 a b) = (c6821 a b) := tc_sym (p31368 a b)
theorem p31397 : (c4221 a b) = (c6822 a b) := tc_col a b (p31396 a b) (p14442 a b) (p27437 a b)
theorem p31398 : (c6822 a b) = (c4221 a b) := tc_sym (p31397 a b)
theorem p31399 : (c734 a b) = (c6315 a b) := tc_sym (p31371 a b)
theorem p31400 : (c610 a b) = (c6316 a b) := tc_col a b (p31399 a b) (p2170 a b) (p25029 a b)
theorem p31401 : (c6316 a b) = (c610 a b) := tc_sym (p31400 a b)
theorem p31402 : (c2017 a b) = (c6870 a b) := tc_sym (p31377 a b)
theorem p31403 : (c2017 a b) * TCGen.eval a b TCGen.a = (c6972 a b) := tc_cong a b (p31402 a b) (p27894 a b) rfl
theorem p31404 : (c6972 a b) * TCGen.eval a b TCGen.A = (c2017 a b) := tc_inv a b (p31403 a b)
theorem p31405 : (c2017 a b) = (c6870 a b) := tc_sym (p31377 a b)
theorem p31406 : (c2016 a b) = (c6954 a b) := tc_col a b (p31405 a b) (p6361 a b) (p27845 a b)
theorem p31407 : (c6954 a b) = (c2016 a b) := tc_sym (p31406 a b)
theorem p31408 : (c5800 a b) = (c5805 a b) := tc_sym (p31386 a b)
theorem p31409 : (c5800 a b) * TCGen.eval a b TCGen.B = (c5806 a b) := tc_cong a b (p31408 a b) (p23251 a b) rfl
theorem p31410 : (c5806 a b) * TCGen.eval a b TCGen.b = (c5800 a b) := tc_inv a b (p31409 a b)
theorem p31411 : (c5757 a b) = (c5762 a b) := tc_sym (p31392 a b)
theorem p31412 : (c5757 a b) * TCGen.eval a b TCGen.b = (c5761 a b) := tc_cong a b (p31411 a b) (p23121 a b) rfl
theorem p31413 : (c5761 a b) * TCGen.eval a b TCGen.B = (c5757 a b) := tc_inv a b (p31412 a b)
theorem p31414 : (c4221 a b) = (c6822 a b) := tc_sym (p31398 a b)
theorem p31415 : (c4221 a b) * TCGen.eval a b TCGen.B = (c6823 a b) := tc_cong a b (p31414 a b) (p27439 a b) rfl
theorem p31416 : (c6823 a b) * TCGen.eval a b TCGen.b = (c4221 a b) := tc_inv a b (p31415 a b)
theorem p31417 : (c610 a b) = (c6316 a b) := tc_sym (p31401 a b)
theorem p31418 : (c733 a b) = (c6317 a b) := tc_col a b (p31417 a b) (p4572 a b) (p25031 a b)
theorem p31419 : (c6317 a b) = (c733 a b) := tc_sym (p31418 a b)
theorem p31420 : (c2016 a b) = (c6954 a b) := tc_sym (p31407 a b)
theorem p31421 : (c2011 a b) = (c6953 a b) := tc_col a b (p31420 a b) (p6359 a b) (p27843 a b)
theorem p31422 : (c6953 a b) = (c2011 a b) := tc_sym (p31421 a b)
theorem p31423 : (c733 a b) = (c6317 a b) := tc_sym (p31419 a b)
theorem p31424 : (c3352 a b) = (c6318 a b) := tc_col a b (p31423 a b) (p28511 a b) (p25033 a b)
theorem p31425 : (c6318 a b) = (c3352 a b) := tc_sym (p31424 a b)
theorem p31426 : (c2011 a b) = (c6953 a b) := tc_sym (p31422 a b)
theorem p31427 : (c2150 a b) = (c6952 a b) := tc_col a b (p31426 a b) (p7487 a b) (p27841 a b)
theorem p31428 : (c6952 a b) = (c2150 a b) := tc_sym (p31427 a b)
theorem p31429 : (c3352 a b) = (c6318 a b) := tc_sym (p31425 a b)
theorem p31430 : (c3628 a b) = (c6319 a b) := tc_col a b (p31429 a b) (p11777 a b) (p25035 a b)
theorem p31431 : (c6319 a b) = (c3628 a b) := tc_sym (p31430 a b)
theorem p31432 : (c2150 a b) = (c6952 a b) := tc_sym (p31428 a b)
theorem p31433 : (c2357 a b) = (c6951 a b) := tc_col a b (p31432 a b) (p7576 a b) (p27839 a b)
theorem p31434 : (c6951 a b) = (c2357 a b) := tc_sym (p31433 a b)
theorem p31435 : (c3628 a b) = (c6319 a b) := tc_sym (p31431 a b)
theorem p31436 : (c5238 a b) = (c6320 a b) := tc_col a b (p31435 a b) (p28539 a b) (p25037 a b)
theorem p31437 : (c6320 a b) = (c5238 a b) := tc_sym (p31436 a b)
theorem p31438 : (c2357 a b) = (c6951 a b) := tc_sym (p31434 a b)
theorem p31439 : (c5240 a b) = (c6950 a b) := tc_col a b (p31438 a b) (p19392 a b) (p27837 a b)
theorem p31440 : (c6950 a b) = (c5240 a b) := tc_sym (p31439 a b)
theorem p31441 : (c5238 a b) = (c6320 a b) := tc_sym (p31437 a b)
theorem p31442 : (c5962 a b) = (c6321 a b) := tc_col a b (p31441 a b) (p29363 a b) (p25039 a b)
theorem p31443 : (c6321 a b) = (c5962 a b) := tc_sym (p31442 a b)
theorem p31444 : (c5240 a b) = (c6950 a b) := tc_sym (p31440 a b)
theorem p31445 : (c5239 a b) = (c6949 a b) := tc_col a b (p31444 a b) (p19390 a b) (p27835 a b)
theorem p31446 : (c6949 a b) = (c5239 a b) := tc_sym (p31445 a b)
theorem p31447 : (c5962 a b) = (c6321 a b) := tc_sym (p31443 a b)
theorem p31448 : (c5962 a b) * TCGen.eval a b TCGen.a = (c1343 a b) := tc_cong a b (p31447 a b) (p25041 a b) rfl
theorem p31449 : (c1343 a b) * TCGen.eval a b TCGen.A = (c5962 a b) := tc_inv a b (p31448 a b)
theorem p31450 : (c5962 a b) = (c6321 a b) := tc_sym (p31443 a b)
theorem p31451 : (c5961 a b) = (c7100 a b) := tc_col a b (p31450 a b) (p23917 a b) (p28389 a b)
theorem p31452 : (c7100 a b) = (c5961 a b) := tc_sym (p31451 a b)
theorem p31453 : (c5962 a b) = (c6321 a b) := tc_sym (p31443 a b)
theorem p31454 : (c5962 a b) * TCGen.eval a b TCGen.B = (c6948 a b) := tc_cong a b (p31453 a b) (p28313 a b) rfl
theorem p31455 : (c6948 a b) * TCGen.eval a b TCGen.b = (c5962 a b) := tc_inv a b (p31454 a b)
theorem p31456 : (c5239 a b) = (c6949 a b) := tc_sym (p31446 a b)
theorem p31457 : (c5239 a b) * TCGen.eval a b TCGen.b = (c6948 a b) := tc_cong a b (p31456 a b) (p27833 a b) rfl
theorem p31458 : (c6948 a b) * TCGen.eval a b TCGen.B = (c5239 a b) := tc_inv a b (p31457 a b)
theorem p31459 : (c5961 a b) = (c7100 a b) := tc_sym (p31452 a b)
theorem p31460 : (c5961 a b) * TCGen.eval a b TCGen.A = (c7099 a b) := tc_cong a b (p31459 a b) (p28293 a b) rfl
theorem p31461 : (c7099 a b) * TCGen.eval a b TCGen.a = (c5961 a b) := tc_inv a b (p31460 a b)
theorem p31462 : (c2821 a b) * TCGen.eval a b TCGen.B = (c7245 a b) := rfl
theorem p31463 : (c7245 a b) * TCGen.eval a b TCGen.b = (c2821 a b) := tc_inv a b (p31462 a b)
theorem p31464 : (c7245 a b) * TCGen.eval a b TCGen.a = (c7246 a b) := rfl
theorem p31465 : (c7246 a b) * TCGen.eval a b TCGen.A = (c7245 a b) := tc_inv a b (p31464 a b)
theorem p31466 : (c7246 a b) * TCGen.eval a b TCGen.B = (c7247 a b) := rfl
theorem p31467 : (c7247 a b) * TCGen.eval a b TCGen.b = (c7246 a b) := tc_inv a b (p31466 a b)
theorem p31468 : (c7247 a b) * TCGen.eval a b TCGen.B = (c7222 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c237 a b)) (p3549 a b)) (p3551 a b)) (p3952 a b)) (p10971 a b)) (p3720 a b)) (p29649 a b)) (p9295 a b)) (p31462 a b)) (p31464 a b)) (p31466 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c237 a b)) (p3779 a b)) (p10900 a b)) (p11135 a b)) (p1253 a b)) (p30998 a b)) rfl
theorem p31469 : (c7222 a b) * TCGen.eval a b TCGen.b = (c7247 a b) := tc_inv a b (p31468 a b)
theorem p31470 : (c458 a b) * TCGen.eval a b TCGen.B = (c7248 a b) := rfl
theorem p31471 : (c7248 a b) * TCGen.eval a b TCGen.b = (c458 a b) := tc_inv a b (p31470 a b)
theorem p31473 : (c1244 a b) * TCGen.eval a b TCGen.b = (c7249 a b) := rfl
theorem p31474 : (c7249 a b) * TCGen.eval a b TCGen.B = (c1244 a b) := tc_inv a b (p31473 a b)
theorem p31476 : (c5377 a b) * TCGen.eval a b TCGen.a = (c1823 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c243 a b)) (p4860 a b)) (p64 a b)) (p4875 a b)) (p3423 a b)) (p3425 a b)) (p15873 a b)) (p20647 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c243 a b)) (p5143 a b)) (p5141 a b)) (p5138 a b)) (p20434 a b)) rfl
theorem p31478 : (c1822 a b) * TCGen.eval a b TCGen.a = (c5769 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c243 a b)) (p4860 a b)) (p64 a b)) (p4978 a b)) (p4982 a b)) (p5012 a b)) (p30091 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c243 a b)) (p1162 a b)) (p1164 a b)) (p7833 a b)) (p5625 a b)) (p23138 a b)) rfl
theorem p31479 : (c5769 a b) * TCGen.eval a b TCGen.A = (c1822 a b) := tc_inv a b (p31478 a b)
theorem p31480 : (c5753 a b) * TCGen.eval a b TCGen.b = (c1890 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c243 a b)) (p4860 a b)) (p63 a b)) (p4854 a b)) (p4893 a b)) (p4972 a b)) (p13116 a b)) (p16705 a b)) (p31139 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c243 a b)) (p5143 a b)) (p5902 a b)) (p5883 a b)) rfl
theorem p31481 : (c5753 a b) = (c5758 a b) := tc_col_i a b (p31480 a b) (p23112 a b) rfl
theorem p31482 : (c5758 a b) = (c5753 a b) := tc_sym (p31481 a b)
theorem p31483 : (c5753 a b) = (c5758 a b) := tc_sym (p31482 a b)
theorem p31484 : (c5754 a b) = (c5759 a b) := tc_col a b (p31483 a b) (p23102 a b) (p23114 a b)
theorem p31485 : (c5759 a b) = (c5754 a b) := tc_sym (p31484 a b)
theorem p31486 : (c5753 a b) = (c5758 a b) := tc_sym (p31482 a b)
theorem p31487 : (c5808 a b) = (c5803 a b) := tc_col a b (p31486 a b) (p23258 a b) (p23244 a b)
theorem p31488 : (c5803 a b) = (c5808 a b) := tc_sym (p31487 a b)
theorem p31489 : (c5808 a b) = (c5803 a b) := tc_sym (p31488 a b)
theorem p31490 : (c5753 a b) = (c5758 a b) := tc_sym (p31482 a b)
theorem p31491 : (c5753 a b) * TCGen.eval a b TCGen.b = (c1890 a b) := tc_cong a b (p31490 a b) (p23113 a b) rfl
theorem p31492 : (c1890 a b) * TCGen.eval a b TCGen.B = (c5753 a b) := tc_inv a b (p31491 a b)
theorem p31493 : (c5754 a b) = (c5759 a b) := tc_sym (p31485 a b)
theorem p31494 : (c5755 a b) = (c5760 a b) := tc_col a b (p31493 a b) (p23104 a b) (p23116 a b)
theorem p31495 : (c5760 a b) = (c5755 a b) := tc_sym (p31494 a b)
theorem p31496 : (c5803 a b) = (c5808 a b) := tc_sym (p31489 a b)
theorem p31497 : (c5803 a b) * TCGen.eval a b TCGen.a = (c5753 a b) := tc_cong a b (p31496 a b) (p23257 a b) rfl
theorem p31498 : (c5753 a b) * TCGen.eval a b TCGen.A = (c5803 a b) := tc_inv a b (p31497 a b)
theorem p31499 : (c5803 a b) = (c5808 a b) := tc_sym (p31489 a b)
theorem p31500 : (c5802 a b) = (c5807 a b) := tc_col a b (p31499 a b) (p23242 a b) (p23256 a b)
theorem p31501 : (c5807 a b) = (c5802 a b) := tc_sym (p31500 a b)
theorem p31502 : (c5755 a b) = (c5760 a b) := tc_sym (p31495 a b)
theorem p31503 : (c5755 a b) * TCGen.eval a b TCGen.B = (c5761 a b) := tc_cong a b (p31502 a b) (p23118 a b) rfl
theorem p31504 : (c5761 a b) * TCGen.eval a b TCGen.b = (c5755 a b) := tc_inv a b (p31503 a b)
theorem p31505 : (c5802 a b) = (c5807 a b) := tc_sym (p31501 a b)
theorem p31506 : (c5802 a b) * TCGen.eval a b TCGen.b = (c5806 a b) := tc_cong a b (p31505 a b) (p23254 a b) rfl
theorem p31508 : (c431 a b) * TCGen.eval a b TCGen.a = (c7250 a b) := rfl
theorem p31509 : (c7250 a b) * TCGen.eval a b TCGen.A = (c431 a b) := tc_inv a b (p31508 a b)
theorem p31510 : (c7250 a b) * TCGen.eval a b TCGen.b = (c7251 a b) := rfl
theorem p31512 : (c7251 a b) * TCGen.eval a b TCGen.a = (c7252 a b) := rfl
theorem p31514 : (c7252 a b) * TCGen.eval a b TCGen.a = (c1848 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c243 a b)) (p4860 a b)) (p64 a b)) (p66 a b)) (p1182 a b)) (p1184 a b)) (p1186 a b)) (p31508 a b)) (p31510 a b)) (p31512 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c243 a b)) (p5143 a b)) (p5141 a b)) (p5138 a b)) (p20431 a b)) (p5743 a b)) (p5745 a b)) rfl
theorem p31516 : (c1770 a b) * TCGen.eval a b TCGen.a = (c7253 a b) := rfl
theorem p31517 : (c7253 a b) * TCGen.eval a b TCGen.A = (c1770 a b) := tc_inv a b (p31516 a b)
theorem p31526 : (c7253 a b) * TCGen.eval a b TCGen.B = (c7257 a b) := rfl
theorem p31528 : (c7257 a b) * TCGen.eval a b TCGen.B = (c7258 a b) := rfl
theorem p31530 : (c7258 a b) * TCGen.eval a b TCGen.a = (c6748 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c243 a b)) (p4860 a b)) (p64 a b)) (p4978 a b)) (p5486 a b)) (p5495 a b)) (p31516 a b)) (p31526 a b)) (p31528 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c243 a b)) (p1162 a b)) (p5447 a b)) (p5883 a b)) (p20162 a b)) (p5729 a b)) (p5731 a b)) (p27239 a b)) rfl
theorem p31532 : (c1465 a b) * TCGen.eval a b TCGen.a = (c5746 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p3537 a b)) (p48 a b)) (p2473 a b)) (p3644 a b)) (p3963 a b)) (p25453 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p1631 a b)) (p1633 a b)) (p7427 a b)) (p4376 a b)) (p23077 a b)) rfl
theorem p31533 : (c5746 a b) * TCGen.eval a b TCGen.A = (c1465 a b) := tc_inv a b (p31532 a b)
theorem p31534 : (c5445 a b) * TCGen.eval a b TCGen.a = (c1460 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p3537 a b)) (p48 a b)) (p3545 a b)) (p2546 a b)) (p2548 a b)) (p20871 a b)) (p21085 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p2313 a b)) (p2315 a b)) (p3874 a b)) (p22175 a b)) rfl
theorem p31536 : (c554 a b) * TCGen.eval a b TCGen.a = (c7259 a b) := rfl
theorem p31538 : (c7259 a b) * TCGen.eval a b TCGen.B = (c7260 a b) := rfl
theorem p31540 : (c7260 a b) * TCGen.eval a b TCGen.a = (c7261 a b) := rfl
theorem p31542 : (c7261 a b) * TCGen.eval a b TCGen.a = (c1311 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p3537 a b)) (p48 a b)) (p50 a b)) (p1197 a b)) (p4404 a b)) (p1621 a b)) (p31536 a b)) (p31538 a b)) (p31540 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p2313 a b)) (p2315 a b)) (p3874 a b)) (p22172 a b)) (p3913 a b)) (p3915 a b)) rfl
theorem p31544 : (c1405 a b) * TCGen.eval a b TCGen.a = (c7262 a b) := rfl
theorem p31545 : (c7262 a b) * TCGen.eval a b TCGen.A = (c1405 a b) := tc_inv a b (p31544 a b)
theorem p31546 : (c7262 a b) * TCGen.eval a b TCGen.b = (c7263 a b) := rfl
theorem p31548 : (c7263 a b) * TCGen.eval a b TCGen.b = (c7264 a b) := rfl
theorem p31550 : (c7264 a b) * TCGen.eval a b TCGen.a = (c7265 a b) := rfl
theorem p31552 : (c7265 a b) * TCGen.eval a b TCGen.a = (c1491 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p3537 a b)) (p48 a b)) (p2473 a b)) (p4210 a b)) (p4219 a b)) (p31544 a b)) (p31546 a b)) (p31548 a b)) (p31550 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p1631 a b)) (p4160 a b)) (p4605 a b)) (p22206 a b)) (p4624 a b)) (p4499 a b)) rfl
theorem p31553 : (c1491 a b) * TCGen.eval a b TCGen.A = (c7265 a b) := tc_inv a b (p31552 a b)
theorem p31554 : (c7262 a b) * TCGen.eval a b TCGen.B = (c7266 a b) := rfl
theorem p31556 : (c7266 a b) * TCGen.eval a b TCGen.B = (c7267 a b) := rfl
theorem p31558 : (c7267 a b) * TCGen.eval a b TCGen.a = (c7268 a b) := rfl
theorem p31560 : (c7268 a b) * TCGen.eval a b TCGen.a = (c1483 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p3537 a b)) (p48 a b)) (p3545 a b)) (p3953 a b)) (p4219 a b)) (p31544 a b)) (p31554 a b)) (p31556 a b)) (p31558 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p2313 a b)) (p4621 a b)) (p4605 a b)) (p22206 a b)) (p4479 a b)) (p4481 a b)) rfl
theorem p31561 : (c1483 a b) * TCGen.eval a b TCGen.A = (c7268 a b) := tc_inv a b (p31560 a b)
theorem p31562 : (c6575 a b) * TCGen.eval a b TCGen.b = (c6737 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p3537 a b)) (p3660 a b)) (p3662 a b)) (p3807 a b)) (p26328 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p2313 a b)) (p2315 a b)) (p19084 a b)) (p1948 a b)) (p6766 a b)) (p8022 a b)) (p6855 a b)) (p17316 a b)) (p27217 a b)) (p27215 a b)) rfl
theorem p31563 : (c6737 a b) * TCGen.eval a b TCGen.B = (c6575 a b) := tc_inv a b (p31562 a b)
theorem p31564 : (c1458 a b) * TCGen.eval a b TCGen.b = (c7269 a b) := rfl
theorem p31565 : (c7269 a b) * TCGen.eval a b TCGen.B = (c1458 a b) := tc_inv a b (p31564 a b)
theorem p31566 : (c7269 a b) * TCGen.eval a b TCGen.A = (c7270 a b) := rfl
theorem p31567 : (c7270 a b) * TCGen.eval a b TCGen.a = (c7269 a b) := tc_inv a b (p31566 a b)
theorem p31568 : (c7270 a b) * TCGen.eval a b TCGen.b = (c7271 a b) := rfl
theorem p31569 : (c7271 a b) * TCGen.eval a b TCGen.B = (c7270 a b) := tc_inv a b (p31568 a b)
theorem p31570 : (c7271 a b) * TCGen.eval a b TCGen.a = (c7272 a b) := rfl
theorem p31571 : (c7272 a b) * TCGen.eval a b TCGen.A = (c7271 a b) := tc_inv a b (p31570 a b)
theorem p31572 : (c7272 a b) * TCGen.eval a b TCGen.b = (c7273 a b) := rfl
theorem p31573 : (c7273 a b) * TCGen.eval a b TCGen.B = (c7272 a b) := tc_inv a b (p31572 a b)
theorem p31574 : (c7273 a b) * TCGen.eval a b TCGen.A = (c2906 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p3537 a b)) (p3660 a b)) (p3780 a b)) (p4042 a b)) (p4362 a b)) (p31564 a b)) (p31566 a b)) (p31568 a b)) (p31570 a b)) (p31572 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p1631 a b)) (p1635 a b)) (p1637 a b)) (p1388 a b)) (p9565 a b)) rfl
theorem p31575 : (c2906 a b) * TCGen.eval a b TCGen.a = (c7273 a b) := tc_inv a b (p31574 a b)
theorem p31576 : (c1342 a b) * TCGen.eval a b TCGen.a = (c7274 a b) := rfl
theorem p31577 : (c7274 a b) * TCGen.eval a b TCGen.A = (c1342 a b) := tc_inv a b (p31576 a b)
theorem p31578 : (c7274 a b) * TCGen.eval a b TCGen.b = (c7275 a b) := rfl
theorem p31579 : (c7275 a b) * TCGen.eval a b TCGen.B = (c7274 a b) := tc_inv a b (p31578 a b)
theorem p31580 : (c7275 a b) * TCGen.eval a b TCGen.A = (c7276 a b) := rfl
theorem p31581 : (c7276 a b) * TCGen.eval a b TCGen.a = (c7275 a b) := tc_inv a b (p31580 a b)
theorem p31582 : (c7276 a b) * TCGen.eval a b TCGen.B = (c7277 a b) := rfl
theorem p31583 : (c7277 a b) * TCGen.eval a b TCGen.b = (c7276 a b) := tc_inv a b (p31582 a b)
theorem p31584 : (c7277 a b) * TCGen.eval a b TCGen.a = (c7278 a b) := rfl
theorem p31585 : (c7278 a b) * TCGen.eval a b TCGen.A = (c7277 a b) := tc_inv a b (p31584 a b)
theorem p31586 : (c7278 a b) * TCGen.eval a b TCGen.b = (c7279 a b) := rfl
theorem p31587 : (c7279 a b) * TCGen.eval a b TCGen.B = (c7278 a b) := tc_inv a b (p31586 a b)
theorem p31588 : (c7279 a b) * TCGen.eval a b TCGen.A = (c7280 a b) := rfl
theorem p31589 : (c7280 a b) * TCGen.eval a b TCGen.a = (c7279 a b) := tc_inv a b (p31588 a b)
theorem p31590 : (c7280 a b) * TCGen.eval a b TCGen.B = (c7104 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p3537 a b)) (p3660 a b)) (p3780 a b)) (p4032 a b)) (p31576 a b)) (p31578 a b)) (p31580 a b)) (p31582 a b)) (p31584 a b)) (p31586 a b)) (p31588 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p2313 a b)) (p3911 a b)) (p4694 a b)) (p28319 a b)) rfl
theorem p31591 : (c7104 a b) * TCGen.eval a b TCGen.b = (c7280 a b) := tc_inv a b (p31590 a b)
theorem p31592 : (c6846 a b) * TCGen.eval a b TCGen.B = (c1374 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p3537 a b)) (p47 a b)) (p3557 a b)) (p3790 a b)) (p3662 a b)) (p3807 a b)) (p25990 a b)) (p3800 a b)) (p7441 a b)) (p27506 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c246 a b)) (p2313 a b)) (p4621 a b)) (p4159 a b)) (p1633 a b)) (p4118 a b)) rfl
theorem p31593 : (c1374 a b) * TCGen.eval a b TCGen.b = (c6846 a b) := tc_inv a b (p31592 a b)
theorem p31594 : (c7262 a b) * TCGen.eval a b TCGen.a = (c1404 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c248 a b)) (p638 a b)) (p466 a b)) (p654 a b)) (p29771 a b)) (p30006 a b)) (p4228 a b)) (p31544 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c248 a b)) (p886 a b)) (p8574 a b)) (p30037 a b)) (p4455 a b)) rfl
theorem p31595 : (c7262 a b) = (c1487 a b) := tc_col_i a b (p31594 a b) (p4492 a b) rfl
theorem p31596 : (c1487 a b) = (c7262 a b) := tc_sym (p31595 a b)
theorem p31597 : (c7262 a b) = (c1487 a b) := tc_sym (p31596 a b)
theorem p31598 : (c1487 a b) = (c7262 a b) := tc_sym (p31597 a b)
theorem p31599 : (c1487 a b) * TCGen.eval a b TCGen.A = (c1405 a b) := tc_cong a b (p31598 a b) (p31545 a b) rfl
theorem p31600 : (c1405 a b) * TCGen.eval a b TCGen.a = (c1487 a b) := tc_inv a b (p31599 a b)
theorem p31601 : (c1487 a b) = (c7262 a b) := tc_sym (p31597 a b)
theorem p31602 : (c1494 a b) = (c7263 a b) := tc_col a b (p31601 a b) (p4508 a b) (p31546 a b)
theorem p31603 : (c7263 a b) = (c1494 a b) := tc_sym (p31602 a b)
theorem p31607 : (c1494 a b) = (c7263 a b) := tc_sym (p31603 a b)
theorem p31608 : (c1493 a b) = (c7264 a b) := tc_col a b (p31607 a b) (p4506 a b) (p31548 a b)
theorem p31609 : (c7264 a b) = (c1493 a b) := tc_sym (p31608 a b)
theorem p31613 : (c1493 a b) = (c7264 a b) := tc_sym (p31609 a b)
theorem p31614 : (c1493 a b) * TCGen.eval a b TCGen.a = (c7265 a b) := tc_cong a b (p31613 a b) (p31550 a b) rfl
theorem p31615 : (c7265 a b) * TCGen.eval a b TCGen.A = (c1493 a b) := tc_inv a b (p31614 a b)
theorem p31619 : (c7253 a b) * TCGen.eval a b TCGen.a = (c1769 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c248 a b)) (p638 a b)) (p466 a b)) (p664 a b)) (p30270 a b)) (p23857 a b)) (p5498 a b)) (p31516 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c248 a b)) (p896 a b)) (p8798 a b)) (p28989 a b)) (p5701 a b)) rfl
theorem p31620 : (c7253 a b) = (c1846 a b) := tc_col_i a b (p31619 a b) (p5742 a b) rfl
theorem p31621 : (c1846 a b) = (c7253 a b) := tc_sym (p31620 a b)
theorem p31622 : (c7253 a b) = (c1846 a b) := tc_sym (p31621 a b)
theorem p31623 : (c1846 a b) = (c7253 a b) := tc_sym (p31622 a b)
theorem p31624 : (c1846 a b) * TCGen.eval a b TCGen.A = (c1770 a b) := tc_cong a b (p31623 a b) (p31517 a b) rfl
theorem p31625 : (c1770 a b) * TCGen.eval a b TCGen.a = (c1846 a b) := tc_inv a b (p31624 a b)
theorem p31629 : (c1846 a b) = (c7253 a b) := tc_sym (p31622 a b)
theorem p31630 : (c1845 a b) = (c7257 a b) := tc_col a b (p31629 a b) (p5740 a b) (p31526 a b)
theorem p31631 : (c7257 a b) = (c1845 a b) := tc_sym (p31630 a b)
theorem p31635 : (c1845 a b) = (c7257 a b) := tc_sym (p31631 a b)
theorem p31636 : (c1844 a b) = (c7258 a b) := tc_col a b (p31635 a b) (p5738 a b) (p31528 a b)
theorem p31637 : (c7258 a b) = (c1844 a b) := tc_sym (p31636 a b)
theorem p31641 : (c1844 a b) = (c7258 a b) := tc_sym (p31637 a b)
theorem p31642 : (c1844 a b) * TCGen.eval a b TCGen.a = (c6748 a b) := tc_cong a b (p31641 a b) (p31530 a b) rfl
theorem p31643 : (c6748 a b) * TCGen.eval a b TCGen.A = (c1844 a b) := tc_inv a b (p31642 a b)
theorem p31644 : (c5271 a b) * TCGen.eval a b TCGen.a = (c7281 a b) := rfl
theorem p31645 : (c7281 a b) * TCGen.eval a b TCGen.A = (c5271 a b) := tc_inv a b (p31644 a b)
theorem p31646 : (c7281 a b) * TCGen.eval a b TCGen.b = (c7282 a b) := rfl
theorem p31647 : (c7282 a b) * TCGen.eval a b TCGen.B = (c7281 a b) := tc_inv a b (p31646 a b)
theorem p31648 : (c7282 a b) * TCGen.eval a b TCGen.A = (c7283 a b) := rfl
theorem p31650 : (c7283 a b) * TCGen.eval a b TCGen.b = (c5950 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c248 a b)) (p638 a b)) (p646 a b)) (p8492 a b)) (p8497 a b)) (p5043 a b)) (p9898 a b)) (p9900 a b)) (p19843 a b)) (p31644 a b)) (p31646 a b)) (p31648 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c248 a b)) (p886 a b)) (p8707 a b)) (p23886 a b)) (p23888 a b)) rfl
theorem p31652 : (c3309 a b) * TCGen.eval a b TCGen.B = (c7284 a b) := rfl
theorem p31653 : (c7284 a b) * TCGen.eval a b TCGen.b = (c3309 a b) := tc_inv a b (p31652 a b)
theorem p31654 : (c7284 a b) * TCGen.eval a b TCGen.a = (c5662 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p29771 a b)) (p29777 a b)) (p11662 a b)) (p31652 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p656 a b)) (p22056 a b)) (p22068 a b)) rfl
theorem p31655 : (c5662 a b) * TCGen.eval a b TCGen.A = (c7284 a b) := tc_inv a b (p31654 a b)
theorem p31656 : (c6861 a b) * TCGen.eval a b TCGen.B = (c5948 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p29771 a b)) (p30006 a b)) (p24970 a b)) (p24966 a b)) (p28625 a b)) (p28630 a b)) (p27413 a b)) (p27544 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p656 a b)) (p22056 a b)) (p23885 a b)) rfl
theorem p31657 : (c6861 a b) = (c5956 a b) := tc_col_i a b (p31656 a b) (p23905 a b) rfl
theorem p31658 : (c5956 a b) = (c6861 a b) := tc_sym (p31657 a b)
theorem p31659 : (c6861 a b) = (c5956 a b) := tc_sym (p31658 a b)
theorem p31660 : (c5956 a b) = (c6861 a b) := tc_sym (p31659 a b)
theorem p31661 : (c5956 a b) * TCGen.eval a b TCGen.A = (c6772 a b) := tc_cong a b (p31660 a b) (p27545 a b) rfl
theorem p31663 : (c5956 a b) = (c6861 a b) := tc_sym (p31659 a b)
theorem p31664 : (c5955 a b) = (c6895 a b) := tc_col a b (p31663 a b) (p23903 a b) (p27657 a b)
theorem p31665 : (c6895 a b) = (c5955 a b) := tc_sym (p31664 a b)
theorem p31666 : (c5955 a b) = (c6895 a b) := tc_sym (p31665 a b)
theorem p31667 : (c5954 a b) = (c6896 a b) := tc_col a b (p31666 a b) (p23901 a b) (p27659 a b)
theorem p31668 : (c6896 a b) = (c5954 a b) := tc_sym (p31667 a b)
theorem p31669 : (c5954 a b) = (c6896 a b) := tc_sym (p31668 a b)
theorem p31670 : (c5954 a b) * TCGen.eval a b TCGen.b = (c6897 a b) := tc_cong a b (p31669 a b) (p27661 a b) rfl
theorem p31672 : (c374 a b) * TCGen.eval a b TCGen.a = (c7285 a b) := rfl
theorem p31673 : (c7285 a b) * TCGen.eval a b TCGen.A = (c374 a b) := tc_inv a b (p31672 a b)
theorem p31674 : (c7285 a b) * TCGen.eval a b TCGen.b = (c1862 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p29771 a b)) (p29785 a b)) (p971 a b)) (p31672 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p655 a b)) (p664 a b)) (p23802 a b)) (p23807 a b)) (p28781 a b)) (p5782 a b)) (p5780 a b)) rfl
theorem p31676 : (c7285 a b) * TCGen.eval a b TCGen.B = (c7286 a b) := rfl
theorem p31678 : (c7286 a b) * TCGen.eval a b TCGen.B = (c1863 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p29771 a b)) (p29777 a b)) (p9320 a b)) (p31672 a b)) (p31676 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p656 a b)) (p11633 a b)) (p23802 a b)) (p28741 a b)) (p5784 a b)) (p5782 a b)) rfl
theorem p31679 : (c1863 a b) * TCGen.eval a b TCGen.b = (c7286 a b) := tc_inv a b (p31678 a b)
theorem p31680 : (c3535 a b) * TCGen.eval a b TCGen.a = (c250 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p29771 a b)) (p30006 a b)) (p30002 a b)) (p29337 a b)) (p29317 a b)) (p4560 a b)) (p28511 a b)) (p10828 a b)) (p11357 a b)) (p30120 a b)) (p3718 a b)) (p661 a b)) (p11611 a b)) (p11449 a b)) (path_step a b (path_nil a b (c249 a b)) (p656 a b)) rfl
theorem p31681 : (c3535 a b) = (c5657 a b) := tc_col_i a b (p31680 a b) (p22056 a b) rfl
theorem p31682 : (c5657 a b) = (c3535 a b) := tc_sym (p31681 a b)
theorem p31683 : (c3535 a b) = (c5657 a b) := tc_sym (p31682 a b)
theorem p31684 : (c3535 a b) * TCGen.eval a b TCGen.a = (c250 a b) := tc_cong a b (p31683 a b) (p22055 a b) rfl
theorem p31685 : (c250 a b) * TCGen.eval a b TCGen.A = (c3535 a b) := tc_inv a b (p31684 a b)
theorem p31686 : (c3535 a b) = (c5657 a b) := tc_sym (p31682 a b)
theorem p31687 : (c3534 a b) = (c5948 a b) := tc_col a b (p31686 a b) (p11450 a b) (p23885 a b)
theorem p31688 : (c5948 a b) = (c3534 a b) := tc_sym (p31687 a b)
theorem p31689 : (c3535 a b) = (c5657 a b) := tc_sym (p31682 a b)
theorem p31690 : (c3536 a b) = (c5662 a b) := tc_col a b (p31689 a b) (p11451 a b) (p22068 a b)
theorem p31691 : (c5662 a b) = (c3536 a b) := tc_sym (p31690 a b)
theorem p31695 : (c3534 a b) = (c5948 a b) := tc_sym (p31688 a b)
theorem p31696 : (c3590 a b) = (c5956 a b) := tc_col a b (p31695 a b) (p11686 a b) (p23905 a b)
theorem p31697 : (c5956 a b) = (c3590 a b) := tc_sym (p31696 a b)
theorem p31698 : (c3534 a b) = (c5948 a b) := tc_sym (p31688 a b)
theorem p31699 : (c3592 a b) = (c5947 a b) := tc_col a b (p31698 a b) (p11692 a b) (p23883 a b)
theorem p31700 : (c5947 a b) = (c3592 a b) := tc_sym (p31699 a b)
theorem p31701 : (c3536 a b) = (c5662 a b) := tc_sym (p31691 a b)
theorem p31702 : (c3536 a b) * TCGen.eval a b TCGen.A = (c7284 a b) := tc_cong a b (p31701 a b) (p31655 a b) rfl
theorem p31703 : (c7284 a b) * TCGen.eval a b TCGen.a = (c3536 a b) := tc_inv a b (p31702 a b)
theorem p31704 : (c3536 a b) = (c5662 a b) := tc_sym (p31691 a b)
theorem p31705 : (c3537 a b) = (c5655 a b) := tc_col a b (p31704 a b) (p11453 a b) (p23016 a b)
theorem p31706 : (c5655 a b) = (c3537 a b) := tc_sym (p31705 a b)
theorem p31707 : (c3590 a b) = (c5956 a b) := tc_sym (p31697 a b)
theorem p31708 : (c3590 a b) * TCGen.eval a b TCGen.A = (c6772 a b) := tc_cong a b (p31707 a b) (p31661 a b) rfl
theorem p31709 : (c6772 a b) * TCGen.eval a b TCGen.a = (c3590 a b) := tc_inv a b (p31708 a b)
theorem p31710 : (c3590 a b) = (c5956 a b) := tc_sym (p31697 a b)
theorem p31711 : (c3591 a b) = (c5955 a b) := tc_col a b (p31710 a b) (p11688 a b) (p23903 a b)
theorem p31712 : (c5955 a b) = (c3591 a b) := tc_sym (p31711 a b)
theorem p31713 : (c3592 a b) = (c5947 a b) := tc_sym (p31700 a b)
theorem p31714 : (c3591 a b) = (c5946 a b) := tc_col a b (p31713 a b) (p12590 a b) (p23881 a b)
theorem p31715 : (c5946 a b) = (c3591 a b) := tc_sym (p31714 a b)
theorem p31716 : (c3537 a b) = (c5655 a b) := tc_sym (p31706 a b)
theorem p31717 : (c3537 a b) * TCGen.eval a b TCGen.A = (c5654 a b) := tc_cong a b (p31716 a b) (p22050 a b) rfl
theorem p31718 : (c5654 a b) * TCGen.eval a b TCGen.a = (c3537 a b) := tc_inv a b (p31717 a b)
theorem p31719 : (c3591 a b) = (c5955 a b) := tc_sym (p31712 a b)
theorem p31720 : (c3591 a b) * TCGen.eval a b TCGen.A = (c5954 a b) := tc_cong a b (p31719 a b) (p23901 a b) rfl
theorem p31721 : (c5954 a b) * TCGen.eval a b TCGen.a = (c3591 a b) := tc_inv a b (p31720 a b)
theorem p31722 : (c3591 a b) = (c5946 a b) := tc_sym (p31715 a b)
theorem p31723 : (c5954 a b) = (c5945 a b) := tc_col a b (p31722 a b) (p31720 a b) (p23879 a b)
theorem p31724 : (c5945 a b) = (c5954 a b) := tc_sym (p31723 a b)
theorem p31725 : (c5954 a b) = (c5945 a b) := tc_sym (p31724 a b)
theorem p31726 : (c5945 a b) = (c5954 a b) := tc_sym (p31725 a b)
theorem p31727 : (c5945 a b) * TCGen.eval a b TCGen.a = (c3591 a b) := tc_cong a b (p31726 a b) (p31721 a b) rfl
theorem p31728 : (c3591 a b) * TCGen.eval a b TCGen.A = (c5945 a b) := tc_inv a b (p31727 a b)
theorem p31732 : (c5945 a b) = (c5954 a b) := tc_sym (p31725 a b)
theorem p31733 : (c5945 a b) * TCGen.eval a b TCGen.b = (c6897 a b) := tc_cong a b (p31732 a b) (p31670 a b) rfl
theorem p31738 : (c1494 a b) * TCGen.eval a b TCGen.A = (c7287 a b) := rfl
theorem p31739 : (c7287 a b) * TCGen.eval a b TCGen.a = (c1494 a b) := tc_inv a b (p31738 a b)
theorem p31740 : (c1494 a b) * TCGen.eval a b TCGen.a = (c7288 a b) := rfl
theorem p31741 : (c7288 a b) * TCGen.eval a b TCGen.A = (c1494 a b) := tc_inv a b (p31740 a b)
theorem p31742 : (c7288 a b) * TCGen.eval a b TCGen.b = (c7289 a b) := rfl
theorem p31743 : (c7289 a b) * TCGen.eval a b TCGen.B = (c7288 a b) := tc_inv a b (p31742 a b)
theorem p31744 : (c7289 a b) * TCGen.eval a b TCGen.A = (c7290 a b) := rfl
theorem p31745 : (c7290 a b) * TCGen.eval a b TCGen.a = (c7289 a b) := tc_inv a b (p31744 a b)
theorem p31746 : (c7290 a b) * TCGen.eval a b TCGen.a = (c2841 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p29771 a b)) (p30006 a b)) (p4228 a b)) (p4220 a b)) (p4219 a b)) (p31600 a b)) (p4508 a b)) (p31738 a b)) (p31739 a b)) (p31740 a b)) (p31742 a b)) (p31744 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p29771 a b)) (p29777 a b)) (p11682 a b)) rfl
theorem p31747 : (c7289 a b) = (c2841 a b) := tc_col a b rfl (p31745 a b) (p31746 a b)
theorem p31748 : (c2841 a b) = (c7289 a b) := tc_sym (p31747 a b)
theorem p31749 : (c7289 a b) = (c2841 a b) := tc_sym (p31748 a b)
theorem p31750 : (c2841 a b) = (c7289 a b) := tc_sym (p31749 a b)
theorem p31751 : (c2841 a b) * TCGen.eval a b TCGen.A = (c7290 a b) := tc_cong a b (p31750 a b) (p31744 a b) rfl
theorem p31752 : (c7290 a b) * TCGen.eval a b TCGen.a = (c2841 a b) := tc_inv a b (p31751 a b)
theorem p31753 : (c2841 a b) = (c7289 a b) := tc_sym (p31749 a b)
theorem p31754 : (c2840 a b) = (c7288 a b) := tc_col a b (p31753 a b) (p9369 a b) (p31743 a b)
theorem p31755 : (c7288 a b) = (c2840 a b) := tc_sym (p31754 a b)
theorem p31756 : (c2840 a b) = (c7288 a b) := tc_sym (p31755 a b)
theorem p31757 : (c2840 a b) * TCGen.eval a b TCGen.A = (c1494 a b) := tc_cong a b (p31756 a b) (p31741 a b) rfl
theorem p31758 : (c1494 a b) * TCGen.eval a b TCGen.a = (c2840 a b) := tc_inv a b (p31757 a b)
theorem p31759 : (c5441 a b) * TCGen.eval a b TCGen.a = (c7291 a b) := rfl
theorem p31760 : (c7291 a b) * TCGen.eval a b TCGen.A = (c5441 a b) := tc_inv a b (p31759 a b)
theorem p31761 : (c7291 a b) * TCGen.eval a b TCGen.b = (c7292 a b) := rfl
theorem p31763 : (c7292 a b) * TCGen.eval a b TCGen.b = (c7293 a b) := rfl
theorem p31765 : (c7293 a b) * TCGen.eval a b TCGen.a = (c7294 a b) := rfl
theorem p31766 : (c7294 a b) * TCGen.eval a b TCGen.A = (c7293 a b) := tc_inv a b (p31765 a b)
theorem p31767 : (c7294 a b) * TCGen.eval a b TCGen.a = (c1773 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p29771 a b)) (p30006 a b)) (p4228 a b)) (p4221 a b)) (p21075 a b)) (p31759 a b)) (p31761 a b)) (p31763 a b)) (p31765 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p655 a b)) (p664 a b)) (p23802 a b)) (p23854 a b)) (p5498 a b)) (p5503 a b)) rfl
theorem p31768 : (c1773 a b) * TCGen.eval a b TCGen.A = (c7294 a b) := tc_inv a b (p31767 a b)
theorem p31769 : (c7291 a b) * TCGen.eval a b TCGen.B = (c7295 a b) := rfl
theorem p31771 : (c7295 a b) * TCGen.eval a b TCGen.B = (c7293 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p29771 a b)) (p30006 a b)) (p24970 a b)) (p4224 a b)) (p21075 a b)) (p31759 a b)) (p31769 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p656 a b)) (p11633 a b)) (p23802 a b)) (p23854 a b)) (p5499 a b)) (p23568 a b)) (p31768 a b)) (p31766 a b)) rfl
theorem p31772 : (c7293 a b) * TCGen.eval a b TCGen.b = (c7295 a b) := tc_inv a b (p31771 a b)
theorem p31773 : (c2562 a b) * TCGen.eval a b TCGen.a = (c7296 a b) := rfl
theorem p31774 : (c7296 a b) * TCGen.eval a b TCGen.A = (c2562 a b) := tc_inv a b (p31773 a b)
theorem p31775 : (c7296 a b) * TCGen.eval a b TCGen.b = (c7297 a b) := rfl
theorem p31777 : (c7297 a b) * TCGen.eval a b TCGen.a = (c7298 a b) := rfl
theorem p31778 : (c7298 a b) * TCGen.eval a b TCGen.A = (c7297 a b) := tc_inv a b (p31777 a b)
theorem p31779 : (c7298 a b) * TCGen.eval a b TCGen.B = (c7299 a b) := rfl
theorem p31780 : (c7299 a b) * TCGen.eval a b TCGen.b = (c7298 a b) := tc_inv a b (p31779 a b)
theorem p31781 : (c7299 a b) * TCGen.eval a b TCGen.a = (c3547 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p29771 a b)) (p29785 a b)) (p972 a b)) (p1017 a b)) (p7662 a b)) (p9722 a b)) (p7298 a b)) (p8397 a b)) (p31773 a b)) (p31775 a b)) (p31777 a b)) (p31779 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p656 a b)) (p31685 a b)) (p11626 a b)) rfl
theorem p31782 : (c3547 a b) * TCGen.eval a b TCGen.A = (c7299 a b) := tc_inv a b (p31781 a b)
theorem p31783 : (c6877 a b) * TCGen.eval a b TCGen.A = (c7300 a b) := rfl
theorem p31784 : (c7300 a b) * TCGen.eval a b TCGen.a = (c6877 a b) := tc_inv a b (p31783 a b)
theorem p31785 : (c7300 a b) * TCGen.eval a b TCGen.b = (c7301 a b) := rfl
theorem p31786 : (c7301 a b) * TCGen.eval a b TCGen.B = (c7300 a b) := tc_inv a b (p31785 a b)
theorem p31787 : (c7301 a b) * TCGen.eval a b TCGen.a = (c7302 a b) := rfl
theorem p31788 : (c7302 a b) * TCGen.eval a b TCGen.A = (c7301 a b) := tc_inv a b (p31787 a b)
theorem p31789 : (c7302 a b) * TCGen.eval a b TCGen.b = (c5083 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p29771 a b)) (p29785 a b)) (p29788 a b)) (p29813 a b)) (p29803 a b)) (p27614 a b)) (p31783 a b)) (p31785 a b)) (p31787 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p655 a b)) (p468 a b)) (p652 a b)) (p23775 a b)) (p23869 a b)) (p28955 a b)) rfl
theorem p31790 : (c5083 a b) * TCGen.eval a b TCGen.B = (c7302 a b) := tc_inv a b (p31789 a b)
theorem p31791 : (c3310 a b) * TCGen.eval a b TCGen.b = (c7303 a b) := rfl
theorem p31792 : (c7303 a b) * TCGen.eval a b TCGen.B = (c3310 a b) := tc_inv a b (p31791 a b)
theorem p31793 : (c7303 a b) * TCGen.eval a b TCGen.b = (c7284 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p29771 a b)) (p29785 a b)) (p971 a b)) (p9321 a b)) (p11662 a b)) (p10721 a b)) (p31791 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c249 a b)) (p655 a b)) (p664 a b)) (p11632 a b)) (p31685 a b)) (p11626 a b)) (p23019 a b)) (p11454 a b)) (p31702 a b)) rfl
theorem p31794 : (c7284 a b) * TCGen.eval a b TCGen.B = (c7303 a b) := tc_inv a b (p31793 a b)
theorem p31795 : (c3309 a b) * TCGen.eval a b TCGen.a = (c7304 a b) := rfl
theorem p31796 : (c7304 a b) * TCGen.eval a b TCGen.A = (c3309 a b) := tc_inv a b (p31795 a b)
theorem p31797 : (c3536 a b) * TCGen.eval a b TCGen.a = (c7305 a b) := rfl
theorem p31798 : (c7305 a b) * TCGen.eval a b TCGen.A = (c3536 a b) := tc_inv a b (p31797 a b)
theorem p31800 : (c3608 a b) * TCGen.eval a b TCGen.B = (c2612 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p658 a b)) (p11624 a b)) (p3758 a b)) (p11729 a b)) (p11731 a b)) (path_step a b (path_step a b (path_nil a b (c250 a b)) (p11633 a b)) (p23802 a b)) rfl
theorem p31801 : (c3608 a b) = (c1865 a b) := tc_col_i a b (p31800 a b) (p28741 a b) rfl
theorem p31802 : (c1865 a b) = (c3608 a b) := tc_sym (p31801 a b)
theorem p31803 : (c3608 a b) = (c1865 a b) := tc_sym (p31802 a b)
theorem p31804 : (c1865 a b) = (c3608 a b) := tc_sym (p31803 a b)
theorem p31805 : (c6348 a b) = (c3607 a b) := tc_col a b (p31804 a b) (p28734 a b) (p11732 a b)
theorem p31806 : (c3607 a b) = (c6348 a b) := tc_sym (p31805 a b)
theorem p31807 : (c6348 a b) = (c3607 a b) := tc_sym (p31806 a b)
theorem p31808 : (c1865 a b) = (c3608 a b) := tc_sym (p31803 a b)
theorem p31809 : (c1864 a b) = (c3609 a b) := tc_col a b (p31808 a b) (p5784 a b) (p11733 a b)
theorem p31810 : (c3609 a b) = (c1864 a b) := tc_sym (p31809 a b)
theorem p31811 : (c3607 a b) = (c6348 a b) := tc_sym (p31807 a b)
theorem p31812 : (c3607 a b) * TCGen.eval a b TCGen.a = (c1865 a b) := tc_cong a b (p31811 a b) (p28735 a b) rfl
theorem p31813 : (c1865 a b) * TCGen.eval a b TCGen.A = (c3607 a b) := tc_inv a b (p31812 a b)
theorem p31814 : (c3607 a b) = (c6348 a b) := tc_sym (p31807 a b)
theorem p31815 : (c3632 a b) = (c6347 a b) := tc_col a b (p31814 a b) (p11787 a b) (p25132 a b)
theorem p31816 : (c6347 a b) = (c3632 a b) := tc_sym (p31815 a b)
theorem p31817 : (c1864 a b) = (c3609 a b) := tc_sym (p31810 a b)
theorem p31818 : (c6054 a b) = (c3610 a b) := tc_col a b (p31817 a b) (p28777 a b) (p11735 a b)
theorem p31819 : (c3610 a b) = (c6054 a b) := tc_sym (p31818 a b)
theorem p31820 : (c6054 a b) = (c3610 a b) := tc_sym (p31819 a b)
theorem p31821 : (c3632 a b) = (c6347 a b) := tc_sym (p31816 a b)
theorem p31822 : (c5260 a b) = (c6346 a b) := tc_col a b (p31821 a b) (p25718 a b) (p25130 a b)
theorem p31823 : (c6346 a b) = (c5260 a b) := tc_sym (p31822 a b)
theorem p31824 : (c3610 a b) = (c6054 a b) := tc_sym (p31820 a b)
theorem p31825 : (c3610 a b) * TCGen.eval a b TCGen.A = (c1864 a b) := tc_cong a b (p31824 a b) (p28778 a b) rfl
theorem p31826 : (c1864 a b) * TCGen.eval a b TCGen.a = (c3610 a b) := tc_inv a b (p31825 a b)
theorem p31827 : (c3610 a b) = (c6054 a b) := tc_sym (p31820 a b)
theorem p31828 : (c3610 a b) * TCGen.eval a b TCGen.b = (c6055 a b) := tc_cong a b (p31827 a b) (p24242 a b) rfl
theorem p31829 : (c6055 a b) * TCGen.eval a b TCGen.B = (c3610 a b) := tc_inv a b (p31828 a b)
theorem p31830 : (c5260 a b) = (c6346 a b) := tc_sym (p31823 a b)
theorem p31831 : (c5260 a b) * TCGen.eval a b TCGen.b = (c6345 a b) := tc_cong a b (p31830 a b) (p25128 a b) rfl
theorem p31833 : (c7150 a b) * TCGen.eval a b TCGen.a = (c7306 a b) := rfl
theorem p31835 : (c7306 a b) * TCGen.eval a b TCGen.b = (c7307 a b) := rfl
theorem p31837 : (c7307 a b) * TCGen.eval a b TCGen.a = (c5510 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p658 a b)) (p11611 a b)) (p11686 a b)) (p30387 a b)) (p31833 a b)) (p31835 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p657 a b)) (p23799 a b)) (p30003 a b)) (p24970 a b)) (p30025 a b)) rfl
theorem p31839 : (c3592 a b) * TCGen.eval a b TCGen.a = (c7308 a b) := rfl
theorem p31840 : (c7308 a b) * TCGen.eval a b TCGen.A = (c3592 a b) := tc_inv a b (p31839 a b)
theorem p31841 : (c7308 a b) * TCGen.eval a b TCGen.a = (c7309 a b) := rfl
theorem p31842 : (c7309 a b) * TCGen.eval a b TCGen.A = (c7308 a b) := tc_inv a b (p31841 a b)
theorem p31843 : (c7309 a b) * TCGen.eval a b TCGen.B = (c7310 a b) := rfl
theorem p31844 : (c7310 a b) * TCGen.eval a b TCGen.b = (c7309 a b) := tc_inv a b (p31843 a b)
theorem p31845 : (c7310 a b) * TCGen.eval a b TCGen.a = (c3087 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p658 a b)) (p11611 a b)) (p11692 a b)) (p31839 a b)) (p31841 a b)) (p31843 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p11633 a b)) (p23802 a b)) (p23854 a b)) (p5499 a b)) (p30315 a b)) rfl
theorem p31846 : (c3087 a b) * TCGen.eval a b TCGen.A = (c7310 a b) := tc_inv a b (p31845 a b)
theorem p31847 : (c7305 a b) * TCGen.eval a b TCGen.a = (c7311 a b) := rfl
theorem p31848 : (c7311 a b) * TCGen.eval a b TCGen.A = (c7305 a b) := tc_inv a b (p31847 a b)
theorem p31849 : (c7311 a b) * TCGen.eval a b TCGen.a = (c7312 a b) := rfl
theorem p31850 : (c7312 a b) * TCGen.eval a b TCGen.A = (c7311 a b) := tc_inv a b (p31849 a b)
theorem p31851 : (c7312 a b) * TCGen.eval a b TCGen.b = (c7313 a b) := rfl
theorem p31853 : (c7313 a b) * TCGen.eval a b TCGen.a = (c7290 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p658 a b)) (p11611 a b)) (p11449 a b)) (p11451 a b)) (p31797 a b)) (p31847 a b)) (p31849 a b)) (p31851 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p657 a b)) (p23799 a b)) (p30003 a b)) (p30005 a b)) (p29777 a b)) (p11682 a b)) (p31751 a b)) rfl
theorem p31854 : (c7290 a b) * TCGen.eval a b TCGen.A = (c7313 a b) := tc_inv a b (p31853 a b)
theorem p31855 : (c3547 a b) * TCGen.eval a b TCGen.a = (c7314 a b) := rfl
theorem p31856 : (c7314 a b) * TCGen.eval a b TCGen.A = (c3547 a b) := tc_inv a b (p31855 a b)
theorem p31857 : (c7314 a b) * TCGen.eval a b TCGen.a = (c7315 a b) := rfl
theorem p31859 : (c7315 a b) * TCGen.eval a b TCGen.a = (c7316 a b) := rfl
theorem p31860 : (c7316 a b) * TCGen.eval a b TCGen.A = (c7315 a b) := tc_inv a b (p31859 a b)
theorem p31861 : (c7316 a b) * TCGen.eval a b TCGen.B = (c7317 a b) := rfl
theorem p31863 : (c7317 a b) * TCGen.eval a b TCGen.a = (c7318 a b) := rfl
theorem p31864 : (c7318 a b) * TCGen.eval a b TCGen.A = (c7317 a b) := tc_inv a b (p31863 a b)
theorem p31865 : (c7318 a b) * TCGen.eval a b TCGen.a = (c3137 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p658 a b)) (p11611 a b)) (p11449 a b)) (p11626 a b)) (p31855 a b)) (p31857 a b)) (p31859 a b)) (p31861 a b)) (p31863 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p11633 a b)) (p23802 a b)) (p23854 a b)) (p23856 a b)) (p30272 a b)) (p11676 a b)) rfl
theorem p31866 : (c3137 a b) * TCGen.eval a b TCGen.A = (c7318 a b) := tc_inv a b (p31865 a b)
theorem p31867 : (c7150 a b) * TCGen.eval a b TCGen.b = (c3955 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p658 a b)) (p11611 a b)) (p11686 a b)) (p31708 a b)) (p31709 a b)) (p30387 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p658 a b)) (p11624 a b)) (p3556 a b)) (p25483 a b)) (p25482 a b)) (p11653 a b)) (p13059 a b)) (p29421 a b)) (p29420 a b)) rfl
theorem p31868 : (c7150 a b) = (c6429 a b) := tc_col_i a b (p31867 a b) (p25786 a b) rfl
theorem p31869 : (c6429 a b) = (c7150 a b) := tc_sym (p31868 a b)
theorem p31870 : (c7150 a b) = (c6429 a b) := tc_sym (p31869 a b)
theorem p31871 : (c6429 a b) = (c7150 a b) := tc_sym (p31870 a b)
theorem p31872 : (c6429 a b) * TCGen.eval a b TCGen.a = (c7306 a b) := tc_cong a b (p31871 a b) (p31833 a b) rfl
theorem p31873 : (c7306 a b) * TCGen.eval a b TCGen.A = (c6429 a b) := tc_inv a b (p31872 a b)
theorem p31874 : (c6429 a b) = (c7150 a b) := tc_sym (p31870 a b)
theorem p31875 : (c6503 a b) = (c3590 a b) := tc_col a b (p31874 a b) (p26122 a b) (p30388 a b)
theorem p31876 : (c3590 a b) = (c6503 a b) := tc_sym (p31875 a b)
theorem p31877 : (c6503 a b) = (c3590 a b) := tc_sym (p31876 a b)
theorem p31878 : (c6429 a b) = (c7150 a b) := tc_sym (p31870 a b)
theorem p31879 : (c6428 a b) = (c7151 a b) := tc_col a b (p31878 a b) (p25784 a b) (p30389 a b)
theorem p31880 : (c7151 a b) = (c6428 a b) := tc_sym (p31879 a b)
theorem p31881 : (c3590 a b) = (c6503 a b) := tc_sym (p31877 a b)
theorem p31882 : (c3590 a b) * TCGen.eval a b TCGen.a = (c6429 a b) := tc_cong a b (p31881 a b) (p26121 a b) rfl
theorem p31883 : (c6429 a b) * TCGen.eval a b TCGen.A = (c3590 a b) := tc_inv a b (p31882 a b)
theorem p31884 : (c3590 a b) = (c6503 a b) := tc_sym (p31877 a b)
theorem p31885 : (c3591 a b) = (c6502 a b) := tc_col a b (p31884 a b) (p11688 a b) (p26120 a b)
theorem p31886 : (c6502 a b) = (c3591 a b) := tc_sym (p31885 a b)
theorem p31887 : (c6428 a b) = (c7151 a b) := tc_sym (p31880 a b)
theorem p31888 : (c6428 a b) * TCGen.eval a b TCGen.a = (c7152 a b) := tc_cong a b (p31887 a b) (p30391 a b) rfl
theorem p31889 : (c7152 a b) * TCGen.eval a b TCGen.A = (c6428 a b) := tc_inv a b (p31888 a b)
theorem p31890 : (c3591 a b) = (c6502 a b) := tc_sym (p31886 a b)
theorem p31891 : (c5945 a b) = (c6501 a b) := tc_col a b (p31890 a b) (p31728 a b) (p26118 a b)
theorem p31892 : (c6501 a b) = (c5945 a b) := tc_sym (p31891 a b)
theorem p31893 : (c5945 a b) = (c6501 a b) := tc_sym (p31892 a b)
theorem p31894 : (c5945 a b) * TCGen.eval a b TCGen.B = (c6500 a b) := tc_cong a b (p31893 a b) (p26116 a b) rfl
theorem p31896 : (c3592 a b) * TCGen.eval a b TCGen.A = (c7319 a b) := rfl
theorem p31897 : (c7319 a b) * TCGen.eval a b TCGen.a = (c3592 a b) := tc_inv a b (p31896 a b)
theorem p31898 : (c7308 a b) * TCGen.eval a b TCGen.B = (c7320 a b) := rfl
theorem p31899 : (c7320 a b) * TCGen.eval a b TCGen.b = (c7308 a b) := tc_inv a b (p31898 a b)
theorem p31900 : (c7320 a b) * TCGen.eval a b TCGen.A = (c7321 a b) := rfl
theorem p31901 : (c7321 a b) * TCGen.eval a b TCGen.a = (c7320 a b) := tc_inv a b (p31900 a b)
theorem p31902 : (c7321 a b) * TCGen.eval a b TCGen.a = (c1240 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p658 a b)) (p11611 a b)) (p11692 a b)) (p31896 a b)) (p31897 a b)) (p31839 a b)) (p31898 a b)) (p31900 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p658 a b)) (p660 a b)) (p3719 a b)) (p30121 a b)) (p30120 a b)) (p3717 a b)) (p3715 a b)) rfl
theorem p31903 : (c7320 a b) = (c1240 a b) := tc_col a b rfl (p31901 a b) (p31902 a b)
theorem p31904 : (c1240 a b) = (c7320 a b) := tc_sym (p31903 a b)
theorem p31905 : (c7320 a b) = (c1240 a b) := tc_sym (p31904 a b)
theorem p31906 : (c1240 a b) = (c7320 a b) := tc_sym (p31905 a b)
theorem p31907 : (c1240 a b) * TCGen.eval a b TCGen.A = (c7321 a b) := tc_cong a b (p31906 a b) (p31900 a b) rfl
theorem p31908 : (c7321 a b) * TCGen.eval a b TCGen.a = (c1240 a b) := tc_inv a b (p31907 a b)
theorem p31909 : (c1240 a b) = (c7320 a b) := tc_sym (p31905 a b)
theorem p31910 : (c1240 a b) * TCGen.eval a b TCGen.b = (c7308 a b) := tc_cong a b (p31909 a b) (p31899 a b) rfl
theorem p31911 : (c7308 a b) * TCGen.eval a b TCGen.B = (c1240 a b) := tc_inv a b (p31910 a b)
theorem p31912 : (c3641 a b) * TCGen.eval a b TCGen.a = (c7322 a b) := rfl
theorem p31914 : (c7322 a b) * TCGen.eval a b TCGen.B = (c7323 a b) := rfl
theorem p31915 : (c7323 a b) * TCGen.eval a b TCGen.b = (c7322 a b) := tc_inv a b (p31914 a b)
theorem p31916 : (c7323 a b) * TCGen.eval a b TCGen.a = (c7324 a b) := rfl
theorem p31917 : (c7324 a b) * TCGen.eval a b TCGen.A = (c7323 a b) := tc_inv a b (p31916 a b)
theorem p31918 : (c7324 a b) * TCGen.eval a b TCGen.b = (c6024 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p658 a b)) (p660 a b)) (p5054 a b)) (p11465 a b)) (p11469 a b)) (p11811 a b)) (p31912 a b)) (p31914 a b)) (p31916 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p11633 a b)) (p23802 a b)) (p23807 a b)) (p23814 a b)) (p24149 a b)) (p24139 a b)) rfl
theorem p31919 : (c6024 a b) * TCGen.eval a b TCGen.B = (c7324 a b) := tc_inv a b (p31918 a b)
theorem p31920 : (c3974 a b) * TCGen.eval a b TCGen.A = (c7325 a b) := rfl
theorem p31921 : (c7325 a b) * TCGen.eval a b TCGen.a = (c3974 a b) := tc_inv a b (p31920 a b)
theorem p31922 : (c7325 a b) * TCGen.eval a b TCGen.b = (c7326 a b) := rfl
theorem p31923 : (c7326 a b) * TCGen.eval a b TCGen.B = (c7325 a b) := tc_inv a b (p31922 a b)
theorem p31924 : (c7326 a b) * TCGen.eval a b TCGen.a = (c7327 a b) := rfl
theorem p31925 : (c7327 a b) * TCGen.eval a b TCGen.A = (c7326 a b) := tc_inv a b (p31924 a b)
theorem p31926 : (c7327 a b) * TCGen.eval a b TCGen.b = (c7328 a b) := rfl
theorem p31927 : (c7328 a b) * TCGen.eval a b TCGen.B = (c7327 a b) := tc_inv a b (p31926 a b)
theorem p31928 : (c7328 a b) * TCGen.eval a b TCGen.A = (c2840 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p658 a b)) (p660 a b)) (p3719 a b)) (p3717 a b)) (p13127 a b)) (p13129 a b)) (p31920 a b)) (p31922 a b)) (p31924 a b)) (p31926 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p657 a b)) (p29771 a b)) (p29777 a b)) (p11682 a b)) (p9369 a b)) rfl
theorem p31929 : (c2840 a b) * TCGen.eval a b TCGen.a = (c7328 a b) := tc_inv a b (p31928 a b)
theorem p31930 : (c3640 a b) * TCGen.eval a b TCGen.b = (c3607 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p658 a b)) (p660 a b)) (p662 a b)) (p673 a b)) (p3758 a b)) (p10813 a b)) (p11808 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p657 a b)) (p655 a b)) (p664 a b)) (p23802 a b)) (p23807 a b)) (p28781 a b)) (p5783 a b)) (p31813 a b)) rfl
theorem p31931 : (c3640 a b) = (c3632 a b) := tc_col_i a b (p31930 a b) (p11787 a b) rfl
theorem p31932 : (c3632 a b) = (c3640 a b) := tc_sym (p31931 a b)
theorem p31933 : (c3640 a b) = (c3632 a b) := tc_sym (p31932 a b)
theorem p31934 : (c3632 a b) = (c3640 a b) := tc_sym (p31933 a b)
theorem p31935 : (c5260 a b) = (c3729 a b) := tc_col a b (p31934 a b) (p25718 a b) (p12349 a b)
theorem p31936 : (c3729 a b) = (c5260 a b) := tc_sym (p31935 a b)
theorem p31937 : (c5260 a b) = (c3729 a b) := tc_sym (p31936 a b)
theorem p31938 : (c3632 a b) = (c3640 a b) := tc_sym (p31933 a b)
theorem p31939 : (c3633 a b) = (c3346 a b) := tc_col a b (p31938 a b) (p11789 a b) (p11809 a b)
theorem p31940 : (c3346 a b) = (c3633 a b) := tc_sym (p31939 a b)
theorem p31941 : (c3633 a b) = (c3346 a b) := tc_sym (p31940 a b)
theorem p31942 : (c3729 a b) = (c5260 a b) := tc_sym (p31937 a b)
theorem p31943 : (c3729 a b) * TCGen.eval a b TCGen.a = (c3632 a b) := tc_cong a b (p31942 a b) (p25719 a b) rfl
theorem p31944 : (c3632 a b) * TCGen.eval a b TCGen.A = (c3729 a b) := tc_inv a b (p31943 a b)
theorem p31945 : (c3729 a b) = (c5260 a b) := tc_sym (p31937 a b)
theorem p31946 : (c6495 a b) = (c6486 a b) := tc_col a b (p31945 a b) (p26104 a b) (p26082 a b)
theorem p31947 : (c6486 a b) = (c6495 a b) := tc_sym (p31946 a b)
theorem p31948 : (c6495 a b) = (c6486 a b) := tc_sym (p31947 a b)
theorem p31949 : (c3729 a b) = (c5260 a b) := tc_sym (p31937 a b)
theorem p31950 : (c3729 a b) * TCGen.eval a b TCGen.b = (c6345 a b) := tc_cong a b (p31949 a b) (p31831 a b) rfl
theorem p31951 : (c6345 a b) * TCGen.eval a b TCGen.B = (c3729 a b) := tc_inv a b (p31950 a b)
theorem p31952 : (c3729 a b) = (c5260 a b) := tc_sym (p31937 a b)
theorem p31953 : (c3728 a b) = (c4420 a b) := tc_col a b (p31952 a b) (p12347 a b) (p19749 a b)
theorem p31954 : (c4420 a b) = (c3728 a b) := tc_sym (p31953 a b)
theorem p31955 : (c3346 a b) = (c3633 a b) := tc_sym (p31941 a b)
theorem p31956 : (c3533 a b) = (c3634 a b) := tc_col a b (p31955 a b) (p11443 a b) (p11791 a b)
theorem p31957 : (c3634 a b) = (c3533 a b) := tc_sym (p31956 a b)
theorem p31958 : (c3346 a b) = (c3633 a b) := tc_sym (p31941 a b)
theorem p31959 : (c3346 a b) * TCGen.eval a b TCGen.b = (c3632 a b) := tc_cong a b (p31958 a b) (p11790 a b) rfl
theorem p31960 : (c3632 a b) * TCGen.eval a b TCGen.B = (c3346 a b) := tc_inv a b (p31959 a b)
theorem p31961 : (c6486 a b) = (c6495 a b) := tc_sym (p31948 a b)
theorem p31962 : (c6486 a b) * TCGen.eval a b TCGen.a = (c3729 a b) := tc_cong a b (p31961 a b) (p26103 a b) rfl
theorem p31963 : (c3729 a b) * TCGen.eval a b TCGen.A = (c6486 a b) := tc_inv a b (p31962 a b)
theorem p31964 : (c6486 a b) = (c6495 a b) := tc_sym (p31948 a b)
theorem p31965 : (c6486 a b) * TCGen.eval a b TCGen.b = (c6494 a b) := tc_cong a b (p31964 a b) (p26102 a b) rfl
theorem p31966 : (c6494 a b) * TCGen.eval a b TCGen.B = (c6486 a b) := tc_inv a b (p31965 a b)
theorem p31967 : (c3728 a b) = (c4420 a b) := tc_sym (p31954 a b)
theorem p31968 : (c3728 a b) * TCGen.eval a b TCGen.a = (c4421 a b) := tc_cong a b (p31967 a b) (p15102 a b) rfl
theorem p31969 : (c4421 a b) * TCGen.eval a b TCGen.A = (c3728 a b) := tc_inv a b (p31968 a b)
theorem p31970 : (c3728 a b) = (c4420 a b) := tc_sym (p31954 a b)
theorem p31971 : (c3727 a b) = (c4419 a b) := tc_col a b (p31970 a b) (p12345 a b) (p15101 a b)
theorem p31972 : (c4419 a b) = (c3727 a b) := tc_sym (p31971 a b)
theorem p31973 : (c3533 a b) = (c3634 a b) := tc_sym (p31957 a b)
theorem p31974 : (c3637 a b) = (c4627 a b) := tc_col a b (p31973 a b) (p11799 a b) (p25736 a b)
theorem p31975 : (c4627 a b) = (c3637 a b) := tc_sym (p31974 a b)
theorem p31976 : (c3533 a b) = (c3634 a b) := tc_sym (p31957 a b)
theorem p31977 : (c3639 a b) = (c3635 a b) := tc_col a b (p31976 a b) (p11805 a b) (p11793 a b)
theorem p31978 : (c3635 a b) = (c3639 a b) := tc_sym (p31977 a b)
theorem p31979 : (c3639 a b) = (c3635 a b) := tc_sym (p31978 a b)
theorem p31980 : (c3727 a b) = (c4419 a b) := tc_sym (p31972 a b)
theorem p31981 : (c3726 a b) = (c4418 a b) := tc_col a b (p31980 a b) (p12343 a b) (p15099 a b)
theorem p31982 : (c4418 a b) = (c3726 a b) := tc_sym (p31981 a b)
theorem p31983 : (c3637 a b) = (c4627 a b) := tc_sym (p31975 a b)
theorem p31984 : (c5705 a b) = (c4568 a b) := tc_col a b (p31983 a b) (p22779 a b) (p15999 a b)
theorem p31985 : (c4568 a b) = (c5705 a b) := tc_sym (p31984 a b)
theorem p31986 : (c5705 a b) = (c4568 a b) := tc_sym (p31985 a b)
theorem p31987 : (c3635 a b) = (c3639 a b) := tc_sym (p31979 a b)
theorem p31988 : (c3648 a b) = (c3646 a b) := tc_col a b (p31987 a b) (p12133 a b) (p12127 a b)
theorem p31989 : (c3646 a b) = (c3648 a b) := tc_sym (p31988 a b)
theorem p31990 : (c3648 a b) = (c3646 a b) := tc_sym (p31989 a b)
theorem p31991 : (c3635 a b) = (c3639 a b) := tc_sym (p31979 a b)
theorem p31992 : (c3635 a b) * TCGen.eval a b TCGen.b = (c3533 a b) := tc_cong a b (p31991 a b) (p11806 a b) rfl
theorem p31993 : (c3533 a b) * TCGen.eval a b TCGen.B = (c3635 a b) := tc_inv a b (p31992 a b)
theorem p31994 : (c3635 a b) = (c3639 a b) := tc_sym (p31979 a b)
theorem p31995 : (c1068 a b) = (c1055 a b) := tc_col a b (p31994 a b) (p23624 a b) (p23663 a b)
theorem p31996 : (c1055 a b) = (c1068 a b) := tc_sym (p31995 a b)
theorem p31997 : (c1068 a b) = (c1055 a b) := tc_sym (p31996 a b)
theorem p31998 : (c3726 a b) = (c4418 a b) := tc_sym (p31982 a b)
theorem p31999 : (c3726 a b) * TCGen.eval a b TCGen.b = (c4406 a b) := tc_cong a b (p31998 a b) (p15189 a b) rfl
theorem p32000 : (c4406 a b) * TCGen.eval a b TCGen.B = (c3726 a b) := tc_inv a b (p31999 a b)
theorem p32001 : (c4568 a b) = (c5705 a b) := tc_sym (p31986 a b)
theorem p32002 : (c4567 a b) = (c5704 a b) := tc_col a b (p32001 a b) (p15594 a b) (p22777 a b)
theorem p32003 : (c5704 a b) = (c4567 a b) := tc_sym (p32002 a b)
theorem p32004 : (c4568 a b) = (c5705 a b) := tc_sym (p31986 a b)
theorem p32005 : (c4568 a b) * TCGen.eval a b TCGen.b = (c3637 a b) := tc_cong a b (p32004 a b) (p22778 a b) rfl
theorem p32006 : (c3637 a b) * TCGen.eval a b TCGen.B = (c4568 a b) := tc_inv a b (p32005 a b)
theorem p32007 : (c3646 a b) = (c3648 a b) := tc_sym (p31990 a b)
theorem p32008 : (c3646 a b) * TCGen.eval a b TCGen.a = (c3635 a b) := tc_cong a b (p32007 a b) (p12132 a b) rfl
theorem p32009 : (c3635 a b) * TCGen.eval a b TCGen.A = (c3646 a b) := tc_inv a b (p32008 a b)
theorem p32010 : (c3646 a b) = (c3648 a b) := tc_sym (p31990 a b)
theorem p32011 : (c3646 a b) * TCGen.eval a b TCGen.b = (c3647 a b) := tc_cong a b (p32010 a b) (p12131 a b) rfl
theorem p32012 : (c3647 a b) * TCGen.eval a b TCGen.B = (c3646 a b) := tc_inv a b (p32011 a b)
theorem p32013 : (c1055 a b) = (c1068 a b) := tc_sym (p31997 a b)
theorem p32014 : (c1056 a b) = (c1069 a b) := tc_col a b (p32013 a b) (p3129 a b) (p3170 a b)
theorem p32015 : (c1069 a b) = (c1056 a b) := tc_sym (p32014 a b)
theorem p32016 : (c1055 a b) = (c1068 a b) := tc_sym (p31997 a b)
theorem p32017 : (c1054 a b) = (c1067 a b) := tc_col a b (p32016 a b) (p3128 a b) (p3169 a b)
theorem p32018 : (c1067 a b) = (c1054 a b) := tc_sym (p32017 a b)
theorem p32019 : (c1055 a b) = (c1068 a b) := tc_sym (p31997 a b)
theorem p32020 : (c1055 a b) * TCGen.eval a b TCGen.b = (c3635 a b) := tc_cong a b (p32019 a b) (p23623 a b) rfl
theorem p32021 : (c3635 a b) * TCGen.eval a b TCGen.B = (c1055 a b) := tc_inv a b (p32020 a b)
theorem p32022 : (c1055 a b) = (c1068 a b) := tc_sym (p31997 a b)
theorem p32023 : (c1055 a b) * TCGen.eval a b TCGen.B = (c1590 a b) := tc_cong a b (p32022 a b) (p23626 a b) rfl
theorem p32024 : (c1590 a b) * TCGen.eval a b TCGen.b = (c1055 a b) := tc_inv a b (p32023 a b)
theorem p32025 : (c4567 a b) = (c5704 a b) := tc_sym (p32003 a b)
theorem p32026 : (c5484 a b) = (c5703 a b) := tc_col a b (p32025 a b) (p21305 a b) (p22775 a b)
theorem p32027 : (c5703 a b) = (c5484 a b) := tc_sym (p32026 a b)
theorem p32028 : (c1056 a b) = (c1069 a b) := tc_sym (p32015 a b)
theorem p32029 : (c5319 a b) = (c3764 a b) := tc_col a b (p32028 a b) (p20306 a b) (p23618 a b)
theorem p32030 : (c3764 a b) = (c5319 a b) := tc_sym (p32029 a b)
theorem p32031 : (c5319 a b) = (c3764 a b) := tc_sym (p32030 a b)
theorem p32032 : (c1056 a b) = (c1069 a b) := tc_sym (p32015 a b)
theorem p32033 : (c1056 a b) * TCGen.eval a b TCGen.B = (c956 a b) := tc_cong a b (p32032 a b) (p3172 a b) rfl
theorem p32034 : (c956 a b) * TCGen.eval a b TCGen.b = (c1056 a b) := tc_inv a b (p32033 a b)
theorem p32035 : (c1054 a b) = (c1067 a b) := tc_sym (p32018 a b)
theorem p32036 : (c1054 a b) * TCGen.eval a b TCGen.A = (c3796 a b) := tc_cong a b (p32035 a b) (p23632 a b) rfl
theorem p32037 : (c3796 a b) * TCGen.eval a b TCGen.a = (c1054 a b) := tc_inv a b (p32036 a b)
theorem p32038 : (c1054 a b) = (c1067 a b) := tc_sym (p32018 a b)
theorem p32039 : (c1054 a b) * TCGen.eval a b TCGen.b = (c1066 a b) := tc_cong a b (p32038 a b) (p3167 a b) rfl
theorem p32040 : (c1066 a b) * TCGen.eval a b TCGen.B = (c1054 a b) := tc_inv a b (p32039 a b)
theorem p32044 : (c5484 a b) = (c5703 a b) := tc_sym (p32027 a b)
theorem p32045 : (c5484 a b) * TCGen.eval a b TCGen.a = (c4790 a b) := tc_cong a b (p32044 a b) (p22773 a b) rfl
theorem p32046 : (c4790 a b) * TCGen.eval a b TCGen.A = (c5484 a b) := tc_inv a b (p32045 a b)
theorem p32047 : (c3764 a b) = (c5319 a b) := tc_sym (p32031 a b)
theorem p32048 : (c3765 a b) = (c5320 a b) := tc_col a b (p32047 a b) (p12435 a b) (p20308 a b)
theorem p32049 : (c5320 a b) = (c3765 a b) := tc_sym (p32048 a b)
theorem p32050 : (c3764 a b) = (c5319 a b) := tc_sym (p32031 a b)
theorem p32051 : (c3764 a b) * TCGen.eval a b TCGen.A = (c1056 a b) := tc_cong a b (p32050 a b) (p20307 a b) rfl
theorem p32052 : (c1056 a b) * TCGen.eval a b TCGen.a = (c3764 a b) := tc_inv a b (p32051 a b)
theorem p32053 : (c3765 a b) = (c5320 a b) := tc_sym (p32049 a b)
theorem p32054 : (c3765 a b) * TCGen.eval a b TCGen.B = (c5321 a b) := tc_cong a b (p32053 a b) (p20310 a b) rfl
theorem p32055 : (c5321 a b) * TCGen.eval a b TCGen.b = (c3765 a b) := tc_inv a b (p32054 a b)
theorem p32056 : (c3638 a b) * TCGen.eval a b TCGen.B = (c3352 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p658 a b)) (p11624 a b)) (p672 a b)) (p663 a b)) (p5054 a b)) (p11465 a b)) (p11802 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c250 a b)) (p11633 a b)) (p665 a b)) (p654 a b)) (p23799 a b)) (p29355 a b)) (p29360 a b)) (p14411 a b)) (p28508 a b)) rfl
theorem p32057 : (c3638 a b) = (c3628 a b) := tc_col_i a b (p32056 a b) (p11777 a b) rfl
theorem p32058 : (c3628 a b) = (c3638 a b) := tc_sym (p32057 a b)
theorem p32059 : (c3638 a b) = (c3628 a b) := tc_sym (p32058 a b)
theorem p32060 : (c3628 a b) = (c3638 a b) := tc_sym (p32059 a b)
theorem p32061 : (c5636 a b) = (c6853 a b) := tc_col a b (p32060 a b) (p28536 a b) (p27524 a b)
theorem p32062 : (c6853 a b) = (c5636 a b) := tc_sym (p32061 a b)
theorem p32063 : (c3628 a b) = (c3638 a b) := tc_sym (p32059 a b)
theorem p32064 : (c3629 a b) = (c3542 a b) := tc_col a b (p32063 a b) (p11779 a b) (p11803 a b)
theorem p32065 : (c3542 a b) = (c3629 a b) := tc_sym (p32064 a b)
theorem p32066 : (c3629 a b) = (c3542 a b) := tc_sym (p32065 a b)
theorem p32067 : (c5636 a b) = (c6853 a b) := tc_sym (p32062 a b)
theorem p32068 : (c6415 a b) = (c6854 a b) := tc_col a b (p32067 a b) (p29977 a b) (p27526 a b)
theorem p32069 : (c6854 a b) = (c6415 a b) := tc_sym (p32068 a b)
theorem p32070 : (c3542 a b) = (c3629 a b) := tc_sym (p32066 a b)
theorem p32071 : (c3544 a b) = (c3630 a b) := tc_col a b (p32070 a b) (p11469 a b) (p11781 a b)
theorem p32072 : (c3630 a b) = (c3544 a b) := tc_sym (p32071 a b)
theorem p32073 : (c3542 a b) = (c3629 a b) := tc_sym (p32066 a b)
theorem p32074 : (c3542 a b) * TCGen.eval a b TCGen.B = (c3628 a b) := tc_cong a b (p32073 a b) (p11780 a b) rfl
theorem p32075 : (c3628 a b) * TCGen.eval a b TCGen.b = (c3542 a b) := tc_inv a b (p32074 a b)
theorem p32076 : (c6415 a b) = (c6854 a b) := tc_sym (p32069 a b)
theorem p32077 : (c6448 a b) = (c6855 a b) := tc_col a b (p32076 a b) (p25898 a b) (p27528 a b)
theorem p32078 : (c6855 a b) = (c6448 a b) := tc_sym (p32077 a b)
theorem p32079 : (c3544 a b) = (c3630 a b) := tc_sym (p32072 a b)
theorem p32080 : (c3641 a b) = (c3631 a b) := tc_col a b (p32079 a b) (p11811 a b) (p11783 a b)
theorem p32081 : (c3631 a b) = (c3641 a b) := tc_sym (p32080 a b)
theorem p32082 : (c3641 a b) = (c3631 a b) := tc_sym (p32081 a b)
theorem p32083 : (c6448 a b) = (c6855 a b) := tc_sym (p32078 a b)
theorem p32084 : (c6448 a b) * TCGen.eval a b TCGen.B = (c6856 a b) := tc_cong a b (p32083 a b) (p27530 a b) rfl
theorem p32085 : (c6856 a b) * TCGen.eval a b TCGen.b = (c6448 a b) := tc_inv a b (p32084 a b)
theorem p32086 : (c3631 a b) = (c3641 a b) := tc_sym (p32082 a b)
theorem p32087 : (c3631 a b) * TCGen.eval a b TCGen.a = (c7322 a b) := tc_cong a b (p32086 a b) (p31912 a b) rfl
theorem p32088 : (c7322 a b) * TCGen.eval a b TCGen.A = (c3631 a b) := tc_inv a b (p32087 a b)
theorem p32089 : (c3631 a b) = (c3641 a b) := tc_sym (p32082 a b)
theorem p32090 : (c4057 a b) = (c4059 a b) := tc_col a b (p32089 a b) (p13840 a b) (p13846 a b)
theorem p32091 : (c4059 a b) = (c4057 a b) := tc_sym (p32090 a b)
theorem p32092 : (c3631 a b) = (c3641 a b) := tc_sym (p32082 a b)
theorem p32093 : (c3568 a b) = (c3750 a b) := tc_col a b (p32092 a b) (p11785 a b) (p12399 a b)
theorem p32094 : (c3750 a b) = (c3568 a b) := tc_sym (p32093 a b)
theorem p32095 : (c3631 a b) = (c3641 a b) := tc_sym (p32082 a b)
theorem p32096 : (c3631 a b) * TCGen.eval a b TCGen.B = (c3544 a b) := tc_cong a b (p32095 a b) (p11812 a b) rfl
theorem p32097 : (c3544 a b) * TCGen.eval a b TCGen.b = (c3631 a b) := tc_inv a b (p32096 a b)
theorem p32098 : (c4057 a b) = (c4059 a b) := tc_sym (p32091 a b)
theorem p32099 : (c4057 a b) * TCGen.eval a b TCGen.b = (c4058 a b) := tc_cong a b (p32098 a b) (p13844 a b) rfl
theorem p32100 : (c4058 a b) * TCGen.eval a b TCGen.B = (c4057 a b) := tc_inv a b (p32099 a b)
theorem p32101 : (c3568 a b) = (c3750 a b) := tc_sym (p32094 a b)
theorem p32102 : (c3615 a b) = (c3749 a b) := tc_col a b (p32101 a b) (p11748 a b) (p12397 a b)
theorem p32103 : (c3749 a b) = (c3615 a b) := tc_sym (p32102 a b)
theorem p32104 : (c3615 a b) = (c3749 a b) := tc_sym (p32103 a b)
theorem p32105 : (c3614 a b) = (c3748 a b) := tc_col a b (p32104 a b) (p11746 a b) (p12395 a b)
theorem p32106 : (c3748 a b) = (c3614 a b) := tc_sym (p32105 a b)
theorem p32107 : (c3614 a b) = (c3748 a b) := tc_sym (p32106 a b)
theorem p32108 : (c3614 a b) * TCGen.eval a b TCGen.b = (c3723 a b) := tc_cong a b (p32107 a b) (p12393 a b) rfl
theorem p32110 : (c7311 a b) * TCGen.eval a b TCGen.b = (c6398 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c251 a b)) (p11611 a b)) (p11449 a b)) (p11451 a b)) (p31797 a b)) (p31847 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c251 a b)) (p11624 a b)) (p3556 a b)) (p25483 a b)) (p25491 a b)) (p25614 a b)) (p25611 a b)) rfl
theorem p32111 : (c6398 a b) * TCGen.eval a b TCGen.B = (c7311 a b) := tc_inv a b (p32110 a b)
theorem p32112 : (c7315 a b) * TCGen.eval a b TCGen.B = (c1869 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c251 a b)) (p11611 a b)) (p11449 a b)) (p11626 a b)) (p31855 a b)) (p31857 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c251 a b)) (p660 a b)) (p3719 a b)) (p30121 a b)) (p30386 a b)) (p30384 a b)) (p5796 a b)) rfl
theorem p32113 : (c1869 a b) * TCGen.eval a b TCGen.b = (c7315 a b) := tc_inv a b (p32112 a b)
theorem p32114 : (c7305 a b) * TCGen.eval a b TCGen.b = (c7329 a b) := rfl
theorem p32115 : (c7329 a b) * TCGen.eval a b TCGen.B = (c7305 a b) := tc_inv a b (p32114 a b)
theorem p32116 : (c7329 a b) * TCGen.eval a b TCGen.A = (c7330 a b) := rfl
theorem p32117 : (c7330 a b) * TCGen.eval a b TCGen.a = (c7329 a b) := tc_inv a b (p32116 a b)
theorem p32118 : (c7329 a b) * TCGen.eval a b TCGen.a = (c7331 a b) := rfl
theorem p32119 : (c7331 a b) * TCGen.eval a b TCGen.A = (c7329 a b) := tc_inv a b (p32118 a b)
theorem p32120 : (c7331 a b) * TCGen.eval a b TCGen.b = (c7332 a b) := rfl
theorem p32121 : (c7332 a b) * TCGen.eval a b TCGen.B = (c7331 a b) := tc_inv a b (p32120 a b)
theorem p32122 : (c7332 a b) * TCGen.eval a b TCGen.A = (c7333 a b) := rfl
theorem p32123 : (c7333 a b) * TCGen.eval a b TCGen.a = (c7332 a b) := tc_inv a b (p32122 a b)
theorem p32124 : (c7333 a b) * TCGen.eval a b TCGen.a = (c7319 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c251 a b)) (p11611 a b)) (p11449 a b)) (p11451 a b)) (p31702 a b)) (p31703 a b)) (p31797 a b)) (p32114 a b)) (p32116 a b)) (p32117 a b)) (p32118 a b)) (p32120 a b)) (p32122 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c251 a b)) (p11611 a b)) (p11692 a b)) (p31896 a b)) rfl
theorem p32125 : (c7332 a b) = (c7319 a b) := tc_col a b rfl (p32123 a b) (p32124 a b)
theorem p32126 : (c7319 a b) = (c7332 a b) := tc_sym (p32125 a b)
theorem p32127 : (c7332 a b) = (c7319 a b) := tc_sym (p32126 a b)
theorem p32128 : (c7319 a b) = (c7332 a b) := tc_sym (p32127 a b)
theorem p32129 : (c7319 a b) * TCGen.eval a b TCGen.A = (c7333 a b) := tc_cong a b (p32128 a b) (p32122 a b) rfl
theorem p32130 : (c7333 a b) * TCGen.eval a b TCGen.a = (c7319 a b) := tc_inv a b (p32129 a b)
theorem p32131 : (c7319 a b) = (c7332 a b) := tc_sym (p32127 a b)
theorem p32132 : (c7319 a b) * TCGen.eval a b TCGen.B = (c7331 a b) := tc_cong a b (p32131 a b) (p32121 a b) rfl
theorem p32133 : (c7331 a b) * TCGen.eval a b TCGen.b = (c7319 a b) := tc_inv a b (p32132 a b)
theorem p32134 : (c7314 a b) * TCGen.eval a b TCGen.B = (c7334 a b) := rfl
theorem p32135 : (c7334 a b) * TCGen.eval a b TCGen.b = (c7314 a b) := tc_inv a b (p32134 a b)
theorem p32136 : (c7334 a b) * TCGen.eval a b TCGen.A = (c7335 a b) := rfl
theorem p32137 : (c7335 a b) * TCGen.eval a b TCGen.a = (c7334 a b) := tc_inv a b (p32136 a b)
theorem p32138 : (c7335 a b) * TCGen.eval a b TCGen.a = (c6770 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c251 a b)) (p11611 a b)) (p11449 a b)) (p11626 a b)) (p31782 a b)) (p31781 a b)) (p31855 a b)) (p32134 a b)) (p32136 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c251 a b)) (p11611 a b)) (p11686 a b)) (p31708 a b)) (p27414 a b)) (p27413 a b)) (p27303 a b)) (p27301 a b)) rfl
theorem p32139 : (c7334 a b) = (c6770 a b) := tc_col a b rfl (p32137 a b) (p32138 a b)
theorem p32140 : (c6770 a b) = (c7334 a b) := tc_sym (p32139 a b)
theorem p32141 : (c7334 a b) = (c6770 a b) := tc_sym (p32140 a b)
theorem p32142 : (c6770 a b) = (c7334 a b) := tc_sym (p32141 a b)
theorem p32143 : (c6770 a b) * TCGen.eval a b TCGen.A = (c7335 a b) := tc_cong a b (p32142 a b) (p32136 a b) rfl
theorem p32145 : (c6770 a b) = (c7334 a b) := tc_sym (p32141 a b)
theorem p32146 : (c6769 a b) = (c7314 a b) := tc_col a b (p32145 a b) (p27299 a b) (p32135 a b)
theorem p32147 : (c7314 a b) = (c6769 a b) := tc_sym (p32146 a b)
theorem p32148 : (c6769 a b) = (c7314 a b) := tc_sym (p32147 a b)
theorem p32149 : (c6769 a b) * TCGen.eval a b TCGen.a = (c7315 a b) := tc_cong a b (p32148 a b) (p31857 a b) rfl
theorem p32150 : (c7315 a b) * TCGen.eval a b TCGen.A = (c6769 a b) := tc_inv a b (p32149 a b)
theorem p32151 : (c6769 a b) = (c7314 a b) := tc_sym (p32147 a b)
theorem p32152 : (c6769 a b) * TCGen.eval a b TCGen.A = (c3547 a b) := tc_cong a b (p32151 a b) (p31856 a b) rfl
theorem p32153 : (c3547 a b) * TCGen.eval a b TCGen.a = (c6769 a b) := tc_inv a b (p32152 a b)
theorem p32154 : (c6771 a b) * TCGen.eval a b TCGen.a = (c7336 a b) := rfl
theorem p32155 : (c7336 a b) * TCGen.eval a b TCGen.A = (c6771 a b) := tc_inv a b (p32154 a b)
theorem p32156 : (c7336 a b) * TCGen.eval a b TCGen.b = (c7337 a b) := rfl
theorem p32157 : (c7337 a b) * TCGen.eval a b TCGen.B = (c7336 a b) := tc_inv a b (p32156 a b)
theorem p32158 : (c7337 a b) * TCGen.eval a b TCGen.A = (c7338 a b) := rfl
theorem p32159 : (c7338 a b) * TCGen.eval a b TCGen.a = (c7337 a b) := tc_inv a b (p32158 a b)
theorem p32160 : (c7338 a b) * TCGen.eval a b TCGen.b = (c7339 a b) := rfl
theorem p32161 : (c7339 a b) * TCGen.eval a b TCGen.B = (c7338 a b) := tc_inv a b (p32160 a b)
theorem p32162 : (c7339 a b) * TCGen.eval a b TCGen.a = (c5528 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c251 a b)) (p11611 a b)) (p11686 a b)) (p31708 a b)) (p27303 a b)) (p32154 a b)) (p32156 a b)) (p32158 a b)) (p32160 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c251 a b)) (p11624 a b)) (p3758 a b)) (p11729 a b)) (p25713 a b)) (p5850 a b)) (p2789 a b)) (p21605 a b)) rfl
theorem p32163 : (c5528 a b) * TCGen.eval a b TCGen.A = (c7339 a b) := tc_inv a b (p32162 a b)
theorem p32164 : (c5916 a b) * TCGen.eval a b TCGen.B = (c3543 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c251 a b)) (p11611 a b)) (p11686 a b)) (p31708 a b)) (p27304 a b)) (p24934 a b)) (p4162 a b)) (p9833 a b)) (p29870 a b)) (p23435 a b)) (p29881 a b)) (p23714 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c251 a b)) (p660 a b)) (p5054 a b)) (p11465 a b)) (p11467 a b)) rfl
theorem p32165 : (c3543 a b) * TCGen.eval a b TCGen.b = (c5916 a b) := tc_inv a b (p32164 a b)
theorem p32166 : (c7308 a b) * TCGen.eval a b TCGen.b = (c7340 a b) := rfl
theorem p32167 : (c7340 a b) * TCGen.eval a b TCGen.B = (c7308 a b) := tc_inv a b (p32166 a b)
theorem p32168 : (c7340 a b) * TCGen.eval a b TCGen.b = (c1239 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c251 a b)) (p11611 a b)) (p11686 a b)) (p11688 a b)) (p12589 a b)) (p31839 a b)) (p32166 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c251 a b)) (p11624 a b)) (p672 a b)) (p663 a b)) (p3719 a b)) (p4892 a b)) (p4998 a b)) (p11605 a b)) (p3715 a b)) (p3713 a b)) rfl
theorem p32169 : (c1239 a b) * TCGen.eval a b TCGen.B = (c7340 a b) := tc_inv a b (p32168 a b)
theorem p32170 : (c7153 a b) * TCGen.eval a b TCGen.a = (c7341 a b) := rfl
theorem p32172 : (c7341 a b) * TCGen.eval a b TCGen.b = (c7342 a b) := rfl
theorem p32173 : (c7342 a b) * TCGen.eval a b TCGen.B = (c7341 a b) := tc_inv a b (p32172 a b)
theorem p32174 : (c7342 a b) * TCGen.eval a b TCGen.a = (c7299 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c252 a b)) (p5054 a b)) (p11357 a b)) (p30386 a b)) (p30395 a b)) (p32170 a b)) (p32172 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c252 a b)) (p661 a b)) (p659 a b)) (p31685 a b)) (p11626 a b)) (p31782 a b)) rfl
theorem p32175 : (c7299 a b) * TCGen.eval a b TCGen.A = (c7342 a b) := tc_inv a b (p32174 a b)
theorem p32176 : (c3973 a b) * TCGen.eval a b TCGen.a = (c7343 a b) := rfl
theorem p32177 : (c7343 a b) * TCGen.eval a b TCGen.A = (c3973 a b) := tc_inv a b (p32176 a b)
theorem p32178 : (c7343 a b) * TCGen.eval a b TCGen.a = (c7344 a b) := rfl
theorem p32179 : (c7344 a b) * TCGen.eval a b TCGen.A = (c7343 a b) := tc_inv a b (p32178 a b)
theorem p32180 : (c7344 a b) * TCGen.eval a b TCGen.b = (c7345 a b) := rfl
theorem p32182 : (c7345 a b) * TCGen.eval a b TCGen.a = (c7333 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c252 a b)) (p5054 a b)) (p11357 a b)) (p30120 a b)) (p3717 a b)) (p13127 a b)) (p32176 a b)) (p32178 a b)) (p32180 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c252 a b)) (p661 a b)) (p659 a b)) (p31685 a b)) (p11450 a b)) (p11692 a b)) (p31896 a b)) (p32129 a b)) rfl
theorem p32184 : (c7154 a b) * TCGen.eval a b TCGen.a = (c5666 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c252 a b)) (p5054 a b)) (p11357 a b)) (p30386 a b)) (p30384 a b)) (p30383 a b)) (p30395 a b)) (p30397 a b)) (p30399 a b)) (p30400 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c252 a b)) (p5054 a b)) (p11465 a b)) (p11467 a b)) (p30172 a b)) (p30173 a b)) (p22078 a b)) rfl
theorem p32185 : (c5666 a b) * TCGen.eval a b TCGen.A = (c7154 a b) := tc_inv a b (p32184 a b)
theorem p32186 : (c7149 a b) * TCGen.eval a b TCGen.b = (c7346 a b) := rfl
theorem p32188 : (c7346 a b) * TCGen.eval a b TCGen.a = (c7347 a b) := rfl
theorem p32190 : (c7347 a b) * TCGen.eval a b TCGen.a = (c7348 a b) := rfl
theorem p32191 : (c7348 a b) * TCGen.eval a b TCGen.A = (c7347 a b) := tc_inv a b (p32190 a b)
theorem p32192 : (c7348 a b) * TCGen.eval a b TCGen.b = (c7349 a b) := rfl
theorem p32193 : (c7349 a b) * TCGen.eval a b TCGen.B = (c7348 a b) := tc_inv a b (p32192 a b)
theorem p32194 : (c7349 a b) * TCGen.eval a b TCGen.b = (c7350 a b) := rfl
theorem p32195 : (c7350 a b) * TCGen.eval a b TCGen.B = (c7349 a b) := tc_inv a b (p32194 a b)
theorem p32196 : (c7350 a b) * TCGen.eval a b TCGen.a = (c6469 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c252 a b)) (p5054 a b)) (p11357 a b)) (p30386 a b)) (p32186 a b)) (p32188 a b)) (p32190 a b)) (p32192 a b)) (p32194 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c252 a b)) (p661 a b)) (p11624 a b)) (p3556 a b)) (p25483 a b)) (p25491 a b)) (p25931 a b)) (p26030 a b)) rfl
theorem p32197 : (c6469 a b) * TCGen.eval a b TCGen.A = (c7350 a b) := tc_inv a b (p32196 a b)
theorem p32198 : (c5388 a b) * TCGen.eval a b TCGen.a = (c7351 a b) := rfl
theorem p32199 : (c7351 a b) * TCGen.eval a b TCGen.A = (c5388 a b) := tc_inv a b (p32198 a b)
theorem p32200 : (c7351 a b) * TCGen.eval a b TCGen.a = (c7352 a b) := rfl
theorem p32202 : (c7352 a b) * TCGen.eval a b TCGen.B = (c7353 a b) := rfl
theorem p32204 : (c7353 a b) * TCGen.eval a b TCGen.B = (c7354 a b) := rfl
theorem p32205 : (c7354 a b) * TCGen.eval a b TCGen.b = (c7353 a b) := tc_inv a b (p32204 a b)
theorem p32206 : (c7354 a b) * TCGen.eval a b TCGen.a = (c6471 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c252 a b)) (p5054 a b)) (p11357 a b)) (p11435 a b)) (p22707 a b)) (p32198 a b)) (p32200 a b)) (p32202 a b)) (p32204 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c252 a b)) (p662 a b)) (p673 a b)) (p3556 a b)) (p25483 a b)) (p11427 a b)) (p25930 a b)) (p26036 a b)) rfl
theorem p32207 : (c6471 a b) * TCGen.eval a b TCGen.A = (c7354 a b) := tc_inv a b (p32206 a b)
theorem p32208 : (c4207 a b) * TCGen.eval a b TCGen.a = (c7355 a b) := rfl
theorem p32209 : (c7355 a b) * TCGen.eval a b TCGen.A = (c4207 a b) := tc_inv a b (p32208 a b)
theorem p32210 : (c7355 a b) * TCGen.eval a b TCGen.b = (c7356 a b) := rfl
theorem p32211 : (c7356 a b) * TCGen.eval a b TCGen.B = (c7355 a b) := tc_inv a b (p32210 a b)
theorem p32212 : (c7356 a b) * TCGen.eval a b TCGen.a = (c7357 a b) := rfl
theorem p32213 : (c7357 a b) * TCGen.eval a b TCGen.A = (c7356 a b) := tc_inv a b (p32212 a b)
theorem p32214 : (c7357 a b) * TCGen.eval a b TCGen.B = (c7358 a b) := rfl
theorem p32215 : (c7358 a b) * TCGen.eval a b TCGen.b = (c7357 a b) := tc_inv a b (p32214 a b)
theorem p32216 : (c7358 a b) * TCGen.eval a b TCGen.a = (c1053 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c252 a b)) (p5054 a b)) (p10827 a b)) (p28507 a b)) (p14410 a b)) (p32208 a b)) (p32210 a b)) (p32212 a b)) (p32214 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c252 a b)) (p662 a b)) (p11322 a b)) (p388 a b)) (p11351 a b)) (p32024 a b)) (p3128 a b)) (p3126 a b)) rfl
theorem p32217 : (c1053 a b) * TCGen.eval a b TCGen.A = (c7358 a b) := tc_inv a b (p32216 a b)
theorem p32218 : (c5596 a b) * TCGen.eval a b TCGen.A = (c7359 a b) := rfl
theorem p32220 : (c7359 a b) * TCGen.eval a b TCGen.b = (c7360 a b) := rfl
theorem p32222 : (c7360 a b) * TCGen.eval a b TCGen.a = (c7361 a b) := rfl
theorem p32224 : (c7361 a b) * TCGen.eval a b TCGen.b = (c7362 a b) := rfl
theorem p32225 : (c7362 a b) * TCGen.eval a b TCGen.B = (c7361 a b) := tc_inv a b (p32224 a b)
theorem p32226 : (c7362 a b) * TCGen.eval a b TCGen.A = (c7331 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c252 a b)) (p5054 a b)) (p10827 a b)) (p28510 a b)) (p4573 a b)) (p2169 a b)) (p21856 a b)) (p32218 a b)) (p32220 a b)) (p32222 a b)) (p32224 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c252 a b)) (p661 a b)) (p11611 a b)) (p11692 a b)) (p31896 a b)) (p32132 a b)) rfl
theorem p32227 : (c7331 a b) * TCGen.eval a b TCGen.a = (c7362 a b) := tc_inv a b (p32226 a b)
theorem p32228 : (c2814 a b) * TCGen.eval a b TCGen.b = (c7299 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p30270 a b)) (p30272 a b)) (p9276 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p11632 a b)) (p31685 a b)) (p11626 a b)) (p31782 a b)) rfl
theorem p32229 : (c7299 a b) * TCGen.eval a b TCGen.B = (c2814 a b) := tc_inv a b (p32228 a b)
theorem p32230 : (c1756 a b) * TCGen.eval a b TCGen.a = (c7363 a b) := rfl
theorem p32231 : (c7363 a b) * TCGen.eval a b TCGen.A = (c1756 a b) := tc_inv a b (p32230 a b)
theorem p32232 : (c7363 a b) * TCGen.eval a b TCGen.b = (c7333 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p30270 a b)) (p23857 a b)) (p5499 a b)) (p5501 a b)) (p32230 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p11632 a b)) (p31685 a b)) (p11450 a b)) (p11692 a b)) (p31896 a b)) (p32129 a b)) rfl
theorem p32233 : (c7333 a b) * TCGen.eval a b TCGen.B = (c7363 a b) := tc_inv a b (p32232 a b)
theorem p32234 : (c3093 a b) * TCGen.eval a b TCGen.b = (c7364 a b) := rfl
theorem p32236 : (c7364 a b) * TCGen.eval a b TCGen.a = (c4207 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p30270 a b)) (p30272 a b)) (p11659 a b)) (p10108 a b)) (p10110 a b)) (p32234 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p11632 a b)) (p657 a b)) (p23799 a b)) (p29337 a b)) (p14410 a b)) rfl
theorem p32237 : (c4207 a b) * TCGen.eval a b TCGen.A = (c7364 a b) := tc_inv a b (p32236 a b)
theorem p32238 : (c3092 a b) * TCGen.eval a b TCGen.B = (c7365 a b) := rfl
theorem p32240 : (c7365 a b) * TCGen.eval a b TCGen.B = (c7364 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p30270 a b)) (p30275 a b)) (p1664 a b)) (p10108 a b)) (p32238 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p665 a b)) (p654 a b)) (p23799 a b)) (p29355 a b)) (p29360 a b)) (p32237 a b)) rfl
theorem p32241 : (c7364 a b) * TCGen.eval a b TCGen.b = (c7365 a b) := tc_inv a b (p32240 a b)
theorem p32242 : (c1690 a b) * TCGen.eval a b TCGen.a = (c572 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p30270 a b)) (p23857 a b)) (p5499 a b)) (p30315 a b)) (p30316 a b)) (p5501 a b)) (p5436 a b)) (p5389 a b)) (p5388 a b)) (p5224 a b)) (p5226 a b)) (p5228 a b)) (p5229 a b)) (path_step a b (path_step a b (path_nil a b (c253 a b)) (p30270 a b)) (p30275 a b)) rfl
theorem p32243 : (c1690 a b) = (c2608 a b) := tc_col_i a b (p32242 a b) (p30238 a b) rfl
theorem p32244 : (c2608 a b) = (c1690 a b) := tc_sym (p32243 a b)
theorem p32245 : (c1690 a b) = (c2608 a b) := tc_sym (p32244 a b)
theorem p32246 : (c1690 a b) * TCGen.eval a b TCGen.a = (c572 a b) := tc_cong a b (p32245 a b) (p30239 a b) rfl
theorem p32247 : (c572 a b) * TCGen.eval a b TCGen.A = (c1690 a b) := tc_inv a b (p32246 a b)
theorem p32248 : (c1690 a b) = (c2608 a b) := tc_sym (p32244 a b)
theorem p32249 : (c1691 a b) = (c1629 a b) := tc_col a b (p32248 a b) (p5228 a b) (p8602 a b)
theorem p32250 : (c1629 a b) = (c1691 a b) := tc_sym (p32249 a b)
theorem p32251 : (c1691 a b) = (c1629 a b) := tc_sym (p32250 a b)
theorem p32252 : (c1690 a b) = (c2608 a b) := tc_sym (p32244 a b)
theorem p32253 : (c1690 a b) * TCGen.eval a b TCGen.b = (c2998 a b) := tc_cong a b (p32252 a b) (p9828 a b) rfl
theorem p32254 : (c2998 a b) * TCGen.eval a b TCGen.B = (c1690 a b) := tc_inv a b (p32253 a b)
theorem p32255 : (c1690 a b) = (c2608 a b) := tc_sym (p32244 a b)
theorem p32256 : (c1689 a b) = (c3152 a b) := tc_col a b (p32255 a b) (p5227 a b) (p30252 a b)
theorem p32257 : (c3152 a b) = (c1689 a b) := tc_sym (p32256 a b)
theorem p32258 : (c1629 a b) = (c1691 a b) := tc_sym (p32251 a b)
theorem p32259 : (c1629 a b) * TCGen.eval a b TCGen.a = (c1690 a b) := tc_cong a b (p32258 a b) (p5229 a b) rfl
theorem p32260 : (c1690 a b) * TCGen.eval a b TCGen.A = (c1629 a b) := tc_inv a b (p32259 a b)
theorem p32261 : (c1629 a b) = (c1691 a b) := tc_sym (p32251 a b)
theorem p32262 : (c1628 a b) = (c1692 a b) := tc_col a b (p32261 a b) (p5041 a b) (p5230 a b)
theorem p32263 : (c1692 a b) = (c1628 a b) := tc_sym (p32262 a b)
theorem p32264 : (c1689 a b) = (c3152 a b) := tc_sym (p32257 a b)
theorem p32265 : (c4082 a b) = (c5971 a b) := tc_col a b (p32264 a b) (p13903 a b) (p23939 a b)
theorem p32266 : (c5971 a b) = (c4082 a b) := tc_sym (p32265 a b)
theorem p32267 : (c1689 a b) = (c3152 a b) := tc_sym (p32257 a b)
theorem p32268 : (c1688 a b) = (c6838 a b) := tc_col a b (p32267 a b) (p5225 a b) (p30248 a b)
theorem p32269 : (c6838 a b) = (c1688 a b) := tc_sym (p32268 a b)
theorem p32270 : (c1689 a b) = (c3152 a b) := tc_sym (p32257 a b)
theorem p32271 : (c3716 a b) = (c3151 a b) := tc_col a b (p32270 a b) (p13873 a b) (p10284 a b)
theorem p32272 : (c3151 a b) = (c3716 a b) := tc_sym (p32271 a b)
theorem p32273 : (c3716 a b) = (c3151 a b) := tc_sym (p32272 a b)
theorem p32274 : (c1628 a b) = (c1692 a b) := tc_sym (p32263 a b)
theorem p32275 : (c1000 a b) = (c1693 a b) := tc_col a b (p32274 a b) (p18646 a b) (p5232 a b)
theorem p32276 : (c1693 a b) = (c1000 a b) := tc_sym (p32275 a b)
theorem p32277 : (c4082 a b) = (c5971 a b) := tc_sym (p32266 a b)
theorem p32278 : (c4082 a b) * TCGen.eval a b TCGen.B = (c5970 a b) := tc_cong a b (p32277 a b) (p23937 a b) rfl
theorem p32279 : (c5970 a b) * TCGen.eval a b TCGen.b = (c4082 a b) := tc_inv a b (p32278 a b)
theorem p32280 : (c1688 a b) = (c6838 a b) := tc_sym (p32269 a b)
theorem p32281 : (c1735 a b) = (c6837 a b) := tc_col a b (p32280 a b) (p5389 a b) (p27485 a b)
theorem p32282 : (c6837 a b) = (c1735 a b) := tc_sym (p32281 a b)
theorem p32283 : (c3151 a b) = (c3716 a b) := tc_sym (p32273 a b)
theorem p32284 : (c3266 a b) = (c3577 a b) := tc_col a b (p32283 a b) (p30281 a b) (p13526 a b)
theorem p32285 : (c3577 a b) = (c3266 a b) := tc_sym (p32284 a b)
theorem p32286 : (c3151 a b) = (c3716 a b) := tc_sym (p32273 a b)
theorem p32287 : (c3150 a b) = (c3715 a b) := tc_col a b (p32286 a b) (p10282 a b) (p12307 a b)
theorem p32288 : (c3715 a b) = (c3150 a b) := tc_sym (p32287 a b)
theorem p32289 : (c3151 a b) = (c3716 a b) := tc_sym (p32273 a b)
theorem p32290 : (c3151 a b) * TCGen.eval a b TCGen.b = (c1689 a b) := tc_cong a b (p32289 a b) (p13874 a b) rfl
theorem p32291 : (c1689 a b) * TCGen.eval a b TCGen.B = (c3151 a b) := tc_inv a b (p32290 a b)
theorem p32292 : (c3151 a b) = (c3716 a b) := tc_sym (p32273 a b)
theorem p32293 : (c3151 a b) * TCGen.eval a b TCGen.B = (c4087 a b) := tc_cong a b (p32292 a b) (p13915 a b) rfl
theorem p32294 : (c4087 a b) * TCGen.eval a b TCGen.b = (c3151 a b) := tc_inv a b (p32293 a b)
theorem p32295 : (c1000 a b) = (c1693 a b) := tc_sym (p32276 a b)
theorem p32296 : (c999 a b) = (c1694 a b) := tc_col a b (p32295 a b) (p2988 a b) (p5234 a b)
theorem p32297 : (c1694 a b) = (c999 a b) := tc_sym (p32296 a b)
theorem p32298 : (c1735 a b) = (c6837 a b) := tc_sym (p32282 a b)
theorem p32299 : (c1735 a b) * TCGen.eval a b TCGen.B = (c6836 a b) := tc_cong a b (p32298 a b) (p27483 a b) rfl
theorem p32300 : (c6836 a b) * TCGen.eval a b TCGen.b = (c1735 a b) := tc_inv a b (p32299 a b)
theorem p32301 : (c3266 a b) = (c3577 a b) := tc_sym (p32285 a b)
theorem p32302 : (c3267 a b) = (c3823 a b) := tc_col a b (p32301 a b) (p10613 a b) (p12628 a b)
theorem p32303 : (c3823 a b) = (c3267 a b) := tc_sym (p32302 a b)
theorem p32304 : (c3266 a b) = (c3577 a b) := tc_sym (p32285 a b)
theorem p32305 : (c3266 a b) * TCGen.eval a b TCGen.b = (c3578 a b) := tc_cong a b (p32304 a b) (p11547 a b) rfl
theorem p32307 : (c3266 a b) = (c3577 a b) := tc_sym (p32285 a b)
theorem p32308 : (c3266 a b) * TCGen.eval a b TCGen.B = (c1709 a b) := tc_cong a b (p32307 a b) (p11546 a b) rfl
theorem p32310 : (c3150 a b) = (c3715 a b) := tc_sym (p32288 a b)
theorem p32311 : (c3149 a b) = (c3714 a b) := tc_col a b (p32310 a b) (p10280 a b) (p12305 a b)
theorem p32312 : (c3714 a b) = (c3149 a b) := tc_sym (p32311 a b)
theorem p32313 : (c999 a b) = (c1694 a b) := tc_sym (p32297 a b)
theorem p32314 : (c998 a b) = (c1695 a b) := tc_col a b (p32313 a b) (p2986 a b) (p5236 a b)
theorem p32315 : (c1695 a b) = (c998 a b) := tc_sym (p32314 a b)
theorem p32316 : (c3267 a b) = (c3823 a b) := tc_sym (p32303 a b)
theorem p32317 : (c3267 a b) * TCGen.eval a b TCGen.a = (c3883 a b) := tc_cong a b (p32316 a b) (p12832 a b) rfl
theorem p32319 : (c3267 a b) = (c3823 a b) := tc_sym (p32303 a b)
theorem p32320 : (c3267 a b) * TCGen.eval a b TCGen.b = (c3683 a b) := tc_cong a b (p32319 a b) (p12643 a b) rfl
theorem p32321 : (c3683 a b) * TCGen.eval a b TCGen.B = (c3267 a b) := tc_inv a b (p32320 a b)
theorem p32322 : (c3267 a b) = (c3823 a b) := tc_sym (p32303 a b)
theorem p32323 : (c3268 a b) = (c4075 a b) := tc_col a b (p32322 a b) (p10615 a b) (p13887 a b)
theorem p32324 : (c4075 a b) = (c3268 a b) := tc_sym (p32323 a b)
theorem p32325 : (c3149 a b) = (c3714 a b) := tc_sym (p32312 a b)
theorem p32326 : (c3149 a b) * TCGen.eval a b TCGen.b = (c3713 a b) := tc_cong a b (p32325 a b) (p12303 a b) rfl
theorem p32327 : (c3713 a b) * TCGen.eval a b TCGen.B = (c3149 a b) := tc_inv a b (p32326 a b)
theorem p32328 : (c998 a b) = (c1695 a b) := tc_sym (p32315 a b)
theorem p32329 : (c997 a b) = (c1696 a b) := tc_col a b (p32328 a b) (p2984 a b) (p5238 a b)
theorem p32330 : (c1696 a b) = (c997 a b) := tc_sym (p32329 a b)
theorem p32331 : (c3268 a b) = (c4075 a b) := tc_sym (p32324 a b)
theorem p32332 : (c3268 a b) * TCGen.eval a b TCGen.a = (c4076 a b) := tc_cong a b (p32331 a b) (p13889 a b) rfl
theorem p32334 : (c3268 a b) = (c4075 a b) := tc_sym (p32324 a b)
theorem p32335 : (c3263 a b) = (c3682 a b) := tc_col a b (p32334 a b) (p10617 a b) (p13927 a b)
theorem p32336 : (c3682 a b) = (c3263 a b) := tc_sym (p32335 a b)
theorem p32337 : (c997 a b) = (c1696 a b) := tc_sym (p32330 a b)
theorem p32338 : (c997 a b) * TCGen.eval a b TCGen.a = (c1610 a b) := tc_cong a b (p32337 a b) (p5240 a b) rfl
theorem p32339 : (c1610 a b) * TCGen.eval a b TCGen.A = (c997 a b) := tc_inv a b (p32338 a b)
theorem p32340 : (c997 a b) = (c1696 a b) := tc_sym (p32330 a b)
theorem p32341 : (c996 a b) = (c7148 a b) := tc_col a b (p32340 a b) (p2982 a b) (p30378 a b)
theorem p32342 : (c7148 a b) = (c996 a b) := tc_sym (p32341 a b)
theorem p32343 : (c997 a b) = (c1696 a b) := tc_sym (p32330 a b)
theorem p32344 : (c997 a b) * TCGen.eval a b TCGen.B = (c7146 a b) := tc_cong a b (p32343 a b) (p30381 a b) rfl
theorem p32345 : (c7146 a b) * TCGen.eval a b TCGen.b = (c997 a b) := tc_inv a b (p32344 a b)
theorem p32346 : (c3263 a b) = (c3682 a b) := tc_sym (p32336 a b)
theorem p32347 : (c3186 a b) = (c4130 a b) := tc_col a b (p32346 a b) (p10603 a b) (p14062 a b)
theorem p32348 : (c4130 a b) = (c3186 a b) := tc_sym (p32347 a b)
theorem p32349 : (c3263 a b) = (c3682 a b) := tc_sym (p32336 a b)
theorem p32350 : (c3263 a b) * TCGen.eval a b TCGen.A = (c3681 a b) := tc_cong a b (p32349 a b) (p12221 a b) rfl
theorem p32352 : (c3263 a b) = (c3682 a b) := tc_sym (p32336 a b)
theorem p32353 : (c3262 a b) = (c3683 a b) := tc_col a b (p32352 a b) (p10602 a b) (p12222 a b)
theorem p32354 : (c3683 a b) = (c3262 a b) := tc_sym (p32353 a b)
theorem p32355 : (c996 a b) = (c7148 a b) := tc_sym (p32342 a b)
theorem p32356 : (c996 a b) * TCGen.eval a b TCGen.A = (c7162 a b) := tc_cong a b (p32355 a b) (p30423 a b) rfl
theorem p32357 : (c7162 a b) * TCGen.eval a b TCGen.a = (c996 a b) := tc_inv a b (p32356 a b)
theorem p32358 : (c3186 a b) = (c4130 a b) := tc_sym (p32348 a b)
theorem p32359 : (c2913 a b) = (c4129 a b) := tc_col a b (p32358 a b) (p18359 a b) (p14060 a b)
theorem p32360 : (c4129 a b) = (c2913 a b) := tc_sym (p32359 a b)
theorem p32361 : (c3262 a b) = (c3683 a b) := tc_sym (p32354 a b)
theorem p32362 : (c3262 a b) * TCGen.eval a b TCGen.a = (c2522 a b) := tc_cong a b (p32361 a b) (p12224 a b) rfl
theorem p32363 : (c2522 a b) * TCGen.eval a b TCGen.A = (c3262 a b) := tc_inv a b (p32362 a b)
theorem p32364 : (c3262 a b) = (c3683 a b) := tc_sym (p32354 a b)
theorem p32365 : (c3262 a b) * TCGen.eval a b TCGen.A = (c3825 a b) := tc_cong a b (p32364 a b) (p12639 a b) rfl
theorem p32366 : (c3825 a b) * TCGen.eval a b TCGen.a = (c3262 a b) := tc_inv a b (p32365 a b)
theorem p32367 : (c3262 a b) = (c3683 a b) := tc_sym (p32354 a b)
theorem p32368 : (c3261 a b) = (c3267 a b) := tc_col a b (p32367 a b) (p10600 a b) (p32321 a b)
theorem p32369 : (c3267 a b) = (c3261 a b) := tc_sym (p32368 a b)
theorem p32370 : (c2913 a b) = (c4129 a b) := tc_sym (p32360 a b)
theorem p32371 : (c2545 a b) = (c4128 a b) := tc_col a b (p32370 a b) (p18355 a b) (p14058 a b)
theorem p32372 : (c4128 a b) = (c2545 a b) := tc_sym (p32371 a b)
theorem p32373 : (c3261 a b) = (c3267 a b) := tc_sym (p32369 a b)
theorem p32374 : (c3261 a b) * TCGen.eval a b TCGen.a = (c3883 a b) := tc_cong a b (p32373 a b) (p32317 a b) rfl
theorem p32376 : (c3261 a b) = (c3267 a b) := tc_sym (p32369 a b)
theorem p32377 : (c3260 a b) = (c3266 a b) := tc_col a b (p32376 a b) (p10598 a b) (p10614 a b)
theorem p32378 : (c3266 a b) = (c3260 a b) := tc_sym (p32377 a b)
theorem p32382 : (c2545 a b) = (c4128 a b) := tc_sym (p32372 a b)
theorem p32383 : (c4553 a b) = (c4127 a b) := tc_col a b (p32382 a b) (p15499 a b) (p14056 a b)
theorem p32384 : (c4127 a b) = (c4553 a b) := tc_sym (p32383 a b)
theorem p32385 : (c4553 a b) = (c4127 a b) := tc_sym (p32384 a b)
theorem p32386 : (c3260 a b) = (c3266 a b) := tc_sym (p32378 a b)
theorem p32387 : (c3161 a b) = (c3151 a b) := tc_col a b (p32386 a b) (p30200 a b) (p30282 a b)
theorem p32388 : (c3151 a b) = (c3161 a b) := tc_sym (p32387 a b)
theorem p32389 : (c3161 a b) = (c3151 a b) := tc_sym (p32388 a b)
theorem p32390 : (c3260 a b) = (c3266 a b) := tc_sym (p32378 a b)
theorem p32391 : (c3260 a b) * TCGen.eval a b TCGen.b = (c3578 a b) := tc_cong a b (p32390 a b) (p32305 a b) rfl
theorem p32392 : (c3578 a b) * TCGen.eval a b TCGen.B = (c3260 a b) := tc_inv a b (p32391 a b)
theorem p32393 : (c3260 a b) = (c3266 a b) := tc_sym (p32378 a b)
theorem p32394 : (c3260 a b) * TCGen.eval a b TCGen.B = (c1709 a b) := tc_cong a b (p32393 a b) (p32308 a b) rfl
theorem p32395 : (c1709 a b) * TCGen.eval a b TCGen.b = (c3260 a b) := tc_inv a b (p32394 a b)
theorem p32396 : (c4127 a b) = (c4553 a b) := tc_sym (p32385 a b)
theorem p32397 : (c4126 a b) = (c7119 a b) := tc_col a b (p32396 a b) (p14054 a b) (p29257 a b)
theorem p32398 : (c7119 a b) = (c4126 a b) := tc_sym (p32397 a b)
theorem p32399 : (c4127 a b) = (c4553 a b) := tc_sym (p32385 a b)
theorem p32400 : (c4127 a b) * TCGen.eval a b TCGen.A = (c4554 a b) := tc_cong a b (p32399 a b) (p15501 a b) rfl
theorem p32401 : (c4554 a b) * TCGen.eval a b TCGen.a = (c4127 a b) := tc_inv a b (p32400 a b)
theorem p32402 : (c4127 a b) = (c4553 a b) := tc_sym (p32385 a b)
theorem p32403 : (c4127 a b) * TCGen.eval a b TCGen.B = (c2545 a b) := tc_cong a b (p32402 a b) (p15500 a b) rfl
theorem p32405 : (c3151 a b) = (c3161 a b) := tc_sym (p32389 a b)
theorem p32406 : (c3151 a b) * TCGen.eval a b TCGen.a = (c3260 a b) := tc_cong a b (p32405 a b) (p30199 a b) rfl
theorem p32407 : (c3260 a b) * TCGen.eval a b TCGen.A = (c3151 a b) := tc_inv a b (p32406 a b)
theorem p32408 : (c3151 a b) = (c3161 a b) := tc_sym (p32389 a b)
theorem p32409 : (c3150 a b) = (c3160 a b) := tc_col a b (p32408 a b) (p10282 a b) (p10306 a b)
theorem p32410 : (c3160 a b) = (c3150 a b) := tc_sym (p32409 a b)
theorem p32411 : (c3151 a b) = (c3161 a b) := tc_sym (p32389 a b)
theorem p32412 : (c1689 a b) = (c6845 a b) := tc_col a b (p32411 a b) (p32290 a b) (p30205 a b)
theorem p32413 : (c6845 a b) = (c1689 a b) := tc_sym (p32412 a b)
theorem p32414 : (c3151 a b) = (c3161 a b) := tc_sym (p32389 a b)
theorem p32415 : (c4087 a b) = (c2998 a b) := tc_col a b (p32414 a b) (p32293 a b) (p30208 a b)
theorem p32416 : (c2998 a b) = (c4087 a b) := tc_sym (p32415 a b)
theorem p32417 : (c4087 a b) = (c2998 a b) := tc_sym (p32416 a b)
theorem p32418 : (c4126 a b) = (c7119 a b) := tc_sym (p32398 a b)
theorem p32419 : (c4126 a b) * TCGen.eval a b TCGen.a = (c5198 a b) := tc_cong a b (p32418 a b) (p29408 a b) rfl
theorem p32420 : (c5198 a b) * TCGen.eval a b TCGen.A = (c4126 a b) := tc_inv a b (p32419 a b)
theorem p32421 : (c3150 a b) = (c3160 a b) := tc_sym (p32410 a b)
theorem p32422 : (c3149 a b) = (c3159 a b) := tc_col a b (p32421 a b) (p10280 a b) (p10304 a b)
theorem p32423 : (c3159 a b) = (c3149 a b) := tc_sym (p32422 a b)
theorem p32424 : (c3150 a b) = (c3160 a b) := tc_sym (p32410 a b)
theorem p32425 : (c3150 a b) * TCGen.eval a b TCGen.B = (c7129 a b) := tc_cong a b (p32424 a b) (p30235 a b) rfl
theorem p32426 : (c7129 a b) * TCGen.eval a b TCGen.b = (c3150 a b) := tc_inv a b (p32425 a b)
theorem p32427 : (c1689 a b) = (c6845 a b) := tc_sym (p32413 a b)
theorem p32428 : (c1688 a b) = (c6844 a b) := tc_col a b (p32427 a b) (p5225 a b) (p27503 a b)
theorem p32429 : (c6844 a b) = (c1688 a b) := tc_sym (p32428 a b)
theorem p32430 : (c2998 a b) = (c4087 a b) := tc_sym (p32417 a b)
theorem p32431 : (c2999 a b) = (c4088 a b) := tc_col a b (p32430 a b) (p9830 a b) (p13917 a b)
theorem p32432 : (c4088 a b) = (c2999 a b) := tc_sym (p32431 a b)
theorem p32433 : (c2998 a b) = (c4087 a b) := tc_sym (p32417 a b)
theorem p32434 : (c2998 a b) * TCGen.eval a b TCGen.b = (c3151 a b) := tc_cong a b (p32433 a b) (p32294 a b) rfl
theorem p32435 : (c3151 a b) * TCGen.eval a b TCGen.B = (c2998 a b) := tc_inv a b (p32434 a b)
theorem p32436 : (c3149 a b) = (c3159 a b) := tc_sym (p32423 a b)
theorem p32437 : (c3713 a b) = (c3158 a b) := tc_col a b (p32436 a b) (p32326 a b) (p10302 a b)
theorem p32438 : (c3158 a b) = (c3713 a b) := tc_sym (p32437 a b)
theorem p32439 : (c3713 a b) = (c3158 a b) := tc_sym (p32438 a b)
theorem p32440 : (c1688 a b) = (c6844 a b) := tc_sym (p32429 a b)
theorem p32441 : (c1735 a b) = (c6843 a b) := tc_col a b (p32440 a b) (p5389 a b) (p27501 a b)
theorem p32442 : (c6843 a b) = (c1735 a b) := tc_sym (p32441 a b)
theorem p32443 : (c2999 a b) = (c4088 a b) := tc_sym (p32432 a b)
theorem p32444 : (c3357 a b) = (c4089 a b) := tc_col a b (p32443 a b) (p10840 a b) (p13919 a b)
theorem p32445 : (c4089 a b) = (c3357 a b) := tc_sym (p32444 a b)
theorem p32446 : (c3158 a b) = (c3713 a b) := tc_sym (p32439 a b)
theorem p32447 : (c3158 a b) * TCGen.eval a b TCGen.A = (c3712 a b) := tc_cong a b (p32446 a b) (p12301 a b) rfl
theorem p32448 : (c3712 a b) * TCGen.eval a b TCGen.a = (c3158 a b) := tc_inv a b (p32447 a b)
theorem p32449 : (c3158 a b) = (c3713 a b) := tc_sym (p32439 a b)
theorem p32450 : (c3158 a b) * TCGen.eval a b TCGen.B = (c3149 a b) := tc_cong a b (p32449 a b) (p32327 a b) rfl
theorem p32451 : (c3149 a b) * TCGen.eval a b TCGen.b = (c3158 a b) := tc_inv a b (p32450 a b)
theorem p32452 : (c1735 a b) = (c6843 a b) := tc_sym (p32442 a b)
theorem p32453 : (c1734 a b) = (c6842 a b) := tc_col a b (p32452 a b) (p5387 a b) (p27499 a b)
theorem p32454 : (c6842 a b) = (c1734 a b) := tc_sym (p32453 a b)
theorem p32455 : (c3357 a b) = (c4089 a b) := tc_sym (p32445 a b)
theorem p32456 : (c3623 a b) = (c4090 a b) := tc_col a b (p32455 a b) (p28884 a b) (p13921 a b)
theorem p32457 : (c4090 a b) = (c3623 a b) := tc_sym (p32456 a b)
theorem p32458 : (c1734 a b) = (c6842 a b) := tc_sym (p32454 a b)
theorem p32459 : (c1734 a b) * TCGen.eval a b TCGen.b = (c6835 a b) := tc_cong a b (p32458 a b) (p28095 a b) rfl
theorem p32460 : (c6835 a b) * TCGen.eval a b TCGen.B = (c1734 a b) := tc_inv a b (p32459 a b)
theorem p32461 : (c3623 a b) = (c4090 a b) := tc_sym (p32457 a b)
theorem p32462 : (c4290 a b) = (c3739 a b) := tc_col a b (p32461 a b) (p29396 a b) (p17787 a b)
theorem p32463 : (c3739 a b) = (c4290 a b) := tc_sym (p32462 a b)
theorem p32464 : (c4290 a b) = (c3739 a b) := tc_sym (p32463 a b)
theorem p32465 : (c3739 a b) = (c4290 a b) := tc_sym (p32464 a b)
theorem p32466 : (c3739 a b) * TCGen.eval a b TCGen.A = (c4289 a b) := tc_cong a b (p32465 a b) (p14702 a b) rfl
theorem p32467 : (c4289 a b) * TCGen.eval a b TCGen.a = (c3739 a b) := tc_inv a b (p32466 a b)
theorem p32468 : (c3739 a b) = (c4290 a b) := tc_sym (p32464 a b)
theorem p32469 : (c3739 a b) * TCGen.eval a b TCGen.b = (c3623 a b) := tc_cong a b (p32468 a b) (p29395 a b) rfl
theorem p32470 : (c3623 a b) * TCGen.eval a b TCGen.B = (c3739 a b) := tc_inv a b (p32469 a b)
theorem p32471 : (c3739 a b) = (c4290 a b) := tc_sym (p32464 a b)
theorem p32472 : (c3740 a b) = (c5198 a b) := tc_col a b (p32471 a b) (p12372 a b) (p19005 a b)
theorem p32473 : (c5198 a b) = (c3740 a b) := tc_sym (p32472 a b)
theorem p32474 : (c3740 a b) = (c5198 a b) := tc_sym (p32473 a b)
theorem p32475 : (c3741 a b) = (c4554 a b) := tc_col a b (p32474 a b) (p12374 a b) (p18794 a b)
theorem p32476 : (c4554 a b) = (c3741 a b) := tc_sym (p32475 a b)
theorem p32477 : (c3740 a b) = (c5198 a b) := tc_sym (p32473 a b)
theorem p32478 : (c3740 a b) * TCGen.eval a b TCGen.A = (c4126 a b) := tc_cong a b (p32477 a b) (p32420 a b) rfl
theorem p32479 : (c4126 a b) * TCGen.eval a b TCGen.a = (c3740 a b) := tc_inv a b (p32478 a b)
theorem p32480 : (c3741 a b) = (c4554 a b) := tc_sym (p32476 a b)
theorem p32481 : (c3741 a b) * TCGen.eval a b TCGen.a = (c4127 a b) := tc_cong a b (p32480 a b) (p32401 a b) rfl
theorem p32482 : (c4127 a b) * TCGen.eval a b TCGen.A = (c3741 a b) := tc_inv a b (p32481 a b)
theorem p32483 : (c3741 a b) = (c4554 a b) := tc_sym (p32476 a b)
theorem p32484 : (c3742 a b) = (c4555 a b) := tc_col a b (p32483 a b) (p12376 a b) (p15503 a b)
theorem p32485 : (c4555 a b) = (c3742 a b) := tc_sym (p32484 a b)
theorem p32486 : (c3742 a b) = (c4555 a b) := tc_sym (p32485 a b)
theorem p32487 : (c3742 a b) * TCGen.eval a b TCGen.a = (c4556 a b) := tc_cong a b (p32486 a b) (p15505 a b) rfl
theorem p32488 : (c4556 a b) * TCGen.eval a b TCGen.A = (c3742 a b) := tc_inv a b (p32487 a b)
theorem p32489 : (c1773 a b) * TCGen.eval a b TCGen.a = (c7366 a b) := rfl
theorem p32490 : (c7366 a b) * TCGen.eval a b TCGen.A = (c1773 a b) := tc_inv a b (p32489 a b)
theorem p32491 : (c7366 a b) * TCGen.eval a b TCGen.a = (c7367 a b) := rfl
theorem p32492 : (c7367 a b) * TCGen.eval a b TCGen.A = (c7366 a b) := tc_inv a b (p32491 a b)
theorem p32493 : (c7367 a b) * TCGen.eval a b TCGen.b = (c7368 a b) := rfl
theorem p32495 : (c7368 a b) * TCGen.eval a b TCGen.b = (c6829 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p30270 a b)) (p23857 a b)) (p5499 a b)) (p23568 a b)) (p32489 a b)) (p32491 a b)) (p32493 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p11632 a b)) (p657 a b)) (p23799 a b)) (p30003 a b)) (p24970 a b)) (p4224 a b)) (p27472 a b)) (p27453 a b)) rfl
theorem p32497 : (c1845 a b) * TCGen.eval a b TCGen.A = (c7369 a b) := rfl
theorem p32498 : (c7369 a b) * TCGen.eval a b TCGen.a = (c1845 a b) := tc_inv a b (p32497 a b)
theorem p32499 : (c1845 a b) * TCGen.eval a b TCGen.a = (c3138 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p30270 a b)) (p23857 a b)) (p5498 a b)) (p5496 a b)) (p5495 a b)) (p31625 a b)) (p5740 a b)) (p32497 a b)) (p32498 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p30270 a b)) (p30272 a b)) (p11676 a b)) (p31866 a b)) (p31865 a b)) (p11678 a b)) rfl
theorem p32500 : (c3138 a b) * TCGen.eval a b TCGen.A = (c1845 a b) := tc_inv a b (p32499 a b)
theorem p32505 : (c3138 a b) * TCGen.eval a b TCGen.a = (c7371 a b) := rfl
theorem p32506 : (c7371 a b) * TCGen.eval a b TCGen.A = (c3138 a b) := tc_inv a b (p32505 a b)
theorem p32507 : (c7371 a b) * TCGen.eval a b TCGen.b = (c7372 a b) := rfl
theorem p32508 : (c7372 a b) * TCGen.eval a b TCGen.B = (c7371 a b) := tc_inv a b (p32507 a b)
theorem p32509 : (c7372 a b) * TCGen.eval a b TCGen.A = (c7373 a b) := rfl
theorem p32510 : (c7373 a b) * TCGen.eval a b TCGen.a = (c7372 a b) := tc_inv a b (p32509 a b)
theorem p32511 : (c7373 a b) * TCGen.eval a b TCGen.b = (c6516 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p30270 a b)) (p30272 a b)) (p11676 a b)) (p11678 a b)) (p32505 a b)) (p32507 a b)) (p32509 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p11632 a b)) (p658 a b)) (p11624 a b)) (p3556 a b)) (p11653 a b)) (p10989 a b)) (p11672 a b)) (p26152 a b)) rfl
theorem p32512 : (c6516 a b) * TCGen.eval a b TCGen.B = (c7373 a b) := tc_inv a b (p32511 a b)
theorem p32513 : (c3949 a b) * TCGen.eval a b TCGen.B = (c2605 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p30270 a b)) (p30272 a b)) (p11676 a b)) (p10246 a b)) (p29654 a b)) (p19358 a b)) (p28570 a b)) (p8892 a b)) (p5069 a b)) (p13047 a b)) (p13045 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p665 a b)) (p468 a b)) (p652 a b)) (p23775 a b)) rfl
theorem p32514 : (c3949 a b) = (c6017 a b) := tc_col_i a b (p32513 a b) (p24112 a b) rfl
theorem p32515 : (c6017 a b) = (c3949 a b) := tc_sym (p32514 a b)
theorem p32516 : (c3949 a b) = (c6017 a b) := tc_sym (p32515 a b)
theorem p32517 : (c3950 a b) = (c6124 a b) := tc_col a b (p32516 a b) (p13044 a b) (p24419 a b)
theorem p32518 : (c6124 a b) = (c3950 a b) := tc_sym (p32517 a b)
theorem p32519 : (c3949 a b) = (c6017 a b) := tc_sym (p32515 a b)
theorem p32520 : (c3948 a b) = (c6080 a b) := tc_col a b (p32519 a b) (p13043 a b) (p24306 a b)
theorem p32521 : (c6080 a b) = (c3948 a b) := tc_sym (p32520 a b)
theorem p32522 : (c3949 a b) = (c6017 a b) := tc_sym (p32515 a b)
theorem p32523 : (c3949 a b) * TCGen.eval a b TCGen.b = (c6016 a b) := tc_cong a b (p32522 a b) (p24110 a b) rfl
theorem p32524 : (c6016 a b) * TCGen.eval a b TCGen.B = (c3949 a b) := tc_inv a b (p32523 a b)
theorem p32525 : (c3949 a b) = (c6017 a b) := tc_sym (p32515 a b)
theorem p32526 : (c3949 a b) * TCGen.eval a b TCGen.B = (c2605 a b) := tc_cong a b (p32525 a b) (p24111 a b) rfl
theorem p32528 : (c3950 a b) = (c6124 a b) := tc_sym (p32518 a b)
theorem p32529 : (c4675 a b) = (c6133 a b) := tc_col a b (p32528 a b) (p30108 a b) (p24444 a b)
theorem p32530 : (c6133 a b) = (c4675 a b) := tc_sym (p32529 a b)
theorem p32531 : (c3948 a b) = (c6080 a b) := tc_sym (p32521 a b)
theorem p32532 : (c3948 a b) * TCGen.eval a b TCGen.A = (c6158 a b) := tc_cong a b (p32531 a b) (p24517 a b) rfl
theorem p32534 : (c3948 a b) = (c6080 a b) := tc_sym (p32521 a b)
theorem p32535 : (c3947 a b) = (c6079 a b) := tc_col a b (p32534 a b) (p13041 a b) (p24304 a b)
theorem p32536 : (c6079 a b) = (c3947 a b) := tc_sym (p32535 a b)
theorem p32540 : (c4675 a b) = (c6133 a b) := tc_sym (p32530 a b)
theorem p32541 : (c4676 a b) = (c6134 a b) := tc_col a b (p32540 a b) (p16131 a b) (p24446 a b)
theorem p32542 : (c6134 a b) = (c4676 a b) := tc_sym (p32541 a b)
theorem p32543 : (c3947 a b) = (c6079 a b) := tc_sym (p32536 a b)
theorem p32544 : (c3947 a b) * TCGen.eval a b TCGen.a = (c6123 a b) := tc_cong a b (p32543 a b) (p24417 a b) rfl
theorem p32545 : (c6123 a b) * TCGen.eval a b TCGen.A = (c3947 a b) := tc_inv a b (p32544 a b)
theorem p32546 : (c3947 a b) = (c6079 a b) := tc_sym (p32536 a b)
theorem p32547 : (c3947 a b) * TCGen.eval a b TCGen.A = (c5734 a b) := tc_cong a b (p32546 a b) (p24302 a b) rfl
theorem p32548 : (c5734 a b) * TCGen.eval a b TCGen.a = (c3947 a b) := tc_inv a b (p32547 a b)
theorem p32549 : (c3947 a b) = (c6079 a b) := tc_sym (p32536 a b)
theorem p32550 : (c3937 a b) = (c6116 a b) := tc_col a b (p32549 a b) (p13224 a b) (p24399 a b)
theorem p32551 : (c6116 a b) = (c3937 a b) := tc_sym (p32550 a b)
theorem p32552 : (c4676 a b) = (c6134 a b) := tc_sym (p32542 a b)
theorem p32553 : (c4677 a b) = (c6135 a b) := tc_col a b (p32552 a b) (p16133 a b) (p24448 a b)
theorem p32554 : (c6135 a b) = (c4677 a b) := tc_sym (p32553 a b)
theorem p32555 : (c3937 a b) = (c6116 a b) := tc_sym (p32551 a b)
theorem p32556 : (c3938 a b) = (c6117 a b) := tc_col a b (p32555 a b) (p13008 a b) (p24401 a b)
theorem p32557 : (c6117 a b) = (c3938 a b) := tc_sym (p32556 a b)
theorem p32558 : (c4677 a b) = (c6135 a b) := tc_sym (p32554 a b)
theorem p32559 : (c4677 a b) * TCGen.eval a b TCGen.a = (c6093 a b) := tc_cong a b (p32558 a b) (p24450 a b) rfl
theorem p32561 : (c3938 a b) = (c6117 a b) := tc_sym (p32557 a b)
theorem p32562 : (c3939 a b) = (c6118 a b) := tc_col a b (p32561 a b) (p13010 a b) (p24403 a b)
theorem p32563 : (c6118 a b) = (c3939 a b) := tc_sym (p32562 a b)
theorem p32564 : (c3939 a b) = (c6118 a b) := tc_sym (p32563 a b)
theorem p32565 : (c3940 a b) = (c6119 a b) := tc_col a b (p32564 a b) (p13012 a b) (p24405 a b)
theorem p32566 : (c6119 a b) = (c3940 a b) := tc_sym (p32565 a b)
theorem p32567 : (c3940 a b) = (c6119 a b) := tc_sym (p32566 a b)
theorem p32568 : (c3940 a b) * TCGen.eval a b TCGen.b = (c6020 a b) := tc_cong a b (p32567 a b) (p24407 a b) rfl
theorem p32569 : (c6020 a b) * TCGen.eval a b TCGen.B = (c3940 a b) := tc_inv a b (p32568 a b)
theorem p32570 : (c2815 a b) * TCGen.eval a b TCGen.B = (c7298 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p30270 a b)) (p30275 a b)) (p1664 a b)) (p11660 a b)) (p9276 a b)) (p9278 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c253 a b)) (p665 a b)) (p654 a b)) (p656 a b)) (p31685 a b)) (p11451 a b)) (p11453 a b)) (p23018 a b)) (p31782 a b)) (p31780 a b)) rfl
theorem p32571 : (c7298 a b) * TCGen.eval a b TCGen.b = (c2815 a b) := tc_inv a b (p32570 a b)
theorem p32572 : (c2814 a b) * TCGen.eval a b TCGen.a = (c7374 a b) := rfl
theorem p32573 : (c7374 a b) * TCGen.eval a b TCGen.A = (c2814 a b) := tc_inv a b (p32572 a b)
theorem p32575 : (c1314 a b) * TCGen.eval a b TCGen.a = (c7375 a b) := rfl
theorem p32576 : (c7375 a b) * TCGen.eval a b TCGen.A = (c1314 a b) := tc_inv a b (p32575 a b)
theorem p32577 : (c7375 a b) * TCGen.eval a b TCGen.B = (c7376 a b) := rfl
theorem p32578 : (c7376 a b) * TCGen.eval a b TCGen.b = (c7375 a b) := tc_inv a b (p32577 a b)
theorem p32579 : (c7376 a b) * TCGen.eval a b TCGen.a = (c7284 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p3758 a b)) (p11354 a b)) (p25491 a b)) (p3924 a b)) (p32575 a b)) (p32577 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p11623 a b)) (p659 a b)) (p31685 a b)) (p11451 a b)) (p31702 a b)) rfl
theorem p32580 : (c7284 a b) * TCGen.eval a b TCGen.A = (c7376 a b) := tc_inv a b (p32579 a b)
theorem p32581 : (c3632 a b) * TCGen.eval a b TCGen.a = (c7377 a b) := rfl
theorem p32582 : (c7377 a b) * TCGen.eval a b TCGen.A = (c3632 a b) := tc_inv a b (p32581 a b)
theorem p32583 : (c7377 a b) * TCGen.eval a b TCGen.b = (c7146 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p3758 a b)) (p10813 a b)) (p31959 a b)) (p32581 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p672 a b)) (p663 a b)) (p3719 a b)) (p4892 a b)) (p4998 a b)) (p32339 a b)) (p32344 a b)) rfl
theorem p32584 : (c7146 a b) * TCGen.eval a b TCGen.B = (c7377 a b) := tc_inv a b (p32583 a b)
theorem p32585 : (c7377 a b) * TCGen.eval a b TCGen.B = (c998 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p3758 a b)) (p11729 a b)) (p11787 a b)) (p32581 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p11623 a b)) (p660 a b)) (p3719 a b)) (p3717 a b)) (p11604 a b)) (p32339 a b)) (p2983 a b)) rfl
theorem p32586 : (c998 a b) * TCGen.eval a b TCGen.b = (c7377 a b) := tc_inv a b (p32585 a b)
theorem p32587 : (c7306 a b) * TCGen.eval a b TCGen.a = (c6772 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p3758 a b)) (p11354 a b)) (p25482 a b)) (p11653 a b)) (p10989 a b)) (p29424 a b)) (p29420 a b)) (p25786 a b)) (p31872 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p11623 a b)) (p659 a b)) (p31685 a b)) (p11450 a b)) (p11686 a b)) (p31708 a b)) rfl
theorem p32588 : (c7306 a b) = (c6815 a b) := tc_col_i a b (p32587 a b) (p27414 a b) rfl
theorem p32589 : (c6815 a b) = (c7306 a b) := tc_sym (p32588 a b)
theorem p32590 : (c7306 a b) = (c6815 a b) := tc_sym (p32589 a b)
theorem p32591 : (c6815 a b) = (c7306 a b) := tc_sym (p32590 a b)
theorem p32592 : (c6883 a b) = (c6429 a b) := tc_col a b (p32591 a b) (p27628 a b) (p31873 a b)
theorem p32593 : (c6429 a b) = (c6883 a b) := tc_sym (p32592 a b)
theorem p32594 : (c6883 a b) = (c6429 a b) := tc_sym (p32593 a b)
theorem p32595 : (c6815 a b) = (c7306 a b) := tc_sym (p32590 a b)
theorem p32596 : (c5566 a b) = (c7307 a b) := tc_col a b (p32595 a b) (p28631 a b) (p31835 a b)
theorem p32597 : (c7307 a b) = (c5566 a b) := tc_sym (p32596 a b)
theorem p32598 : (c6429 a b) = (c6883 a b) := tc_sym (p32594 a b)
theorem p32599 : (c6429 a b) * TCGen.eval a b TCGen.a = (c6815 a b) := tc_cong a b (p32598 a b) (p27629 a b) rfl
theorem p32600 : (c6815 a b) * TCGen.eval a b TCGen.A = (c6429 a b) := tc_inv a b (p32599 a b)
theorem p32601 : (c5566 a b) = (c7307 a b) := tc_sym (p32597 a b)
theorem p32602 : (c6860 a b) = (c5510 a b) := tc_col a b (p32601 a b) (p28621 a b) (p31837 a b)
theorem p32603 : (c5510 a b) = (c6860 a b) := tc_sym (p32602 a b)
theorem p32604 : (c6860 a b) = (c5510 a b) := tc_sym (p32603 a b)
theorem p32605 : (c5510 a b) = (c6860 a b) := tc_sym (p32604 a b)
theorem p32606 : (c5510 a b) * TCGen.eval a b TCGen.A = (c5566 a b) := tc_cong a b (p32605 a b) (p28622 a b) rfl
theorem p32607 : (c5566 a b) * TCGen.eval a b TCGen.a = (c5510 a b) := tc_inv a b (p32606 a b)
theorem p32608 : (c5510 a b) = (c6860 a b) := tc_sym (p32604 a b)
theorem p32609 : (c5509 a b) = (c6866 a b) := tc_col a b (p32608 a b) (p21560 a b) (p27581 a b)
theorem p32610 : (c6866 a b) = (c5509 a b) := tc_sym (p32609 a b)
theorem p32611 : (c5509 a b) = (c6866 a b) := tc_sym (p32610 a b)
theorem p32612 : (c5508 a b) = (c6867 a b) := tc_col a b (p32611 a b) (p21558 a b) (p27583 a b)
theorem p32613 : (c6867 a b) = (c5508 a b) := tc_sym (p32612 a b)
theorem p32614 : (c5508 a b) = (c6867 a b) := tc_sym (p32613 a b)
theorem p32615 : (c5508 a b) * TCGen.eval a b TCGen.a = (c5472 a b) := tc_cong a b (p32614 a b) (p27740 a b) rfl
theorem p32616 : (c5472 a b) * TCGen.eval a b TCGen.A = (c5508 a b) := tc_inv a b (p32615 a b)
theorem p32617 : (c5508 a b) = (c6867 a b) := tc_sym (p32613 a b)
theorem p32618 : (c5508 a b) * TCGen.eval a b TCGen.b = (c6990 a b) := tc_cong a b (p32617 a b) (p27938 a b) rfl
theorem p32619 : (c6990 a b) * TCGen.eval a b TCGen.B = (c5508 a b) := tc_inv a b (p32618 a b)
theorem p32620 : (c5508 a b) = (c6867 a b) := tc_sym (p32613 a b)
theorem p32621 : (c5507 a b) = (c7010 a b) := tc_col a b (p32620 a b) (p21556 a b) (p27983 a b)
theorem p32622 : (c7010 a b) = (c5507 a b) := tc_sym (p32621 a b)
theorem p32623 : (c5507 a b) = (c7010 a b) := tc_sym (p32622 a b)
theorem p32624 : (c5554 a b) = (c7011 a b) := tc_col a b (p32623 a b) (p29127 a b) (p27985 a b)
theorem p32625 : (c7011 a b) = (c5554 a b) := tc_sym (p32624 a b)
theorem p32626 : (c5554 a b) = (c7011 a b) := tc_sym (p32625 a b)
theorem p32627 : (c5554 a b) * TCGen.eval a b TCGen.b = (c7012 a b) := tc_cong a b (p32626 a b) (p27987 a b) rfl
theorem p32629 : (c6461 a b) * TCGen.eval a b TCGen.a = (c7378 a b) := rfl
theorem p32630 : (c7378 a b) * TCGen.eval a b TCGen.A = (c6461 a b) := tc_inv a b (p32629 a b)
theorem p32631 : (c7378 a b) * TCGen.eval a b TCGen.a = (c7379 a b) := rfl
theorem p32632 : (c7379 a b) * TCGen.eval a b TCGen.A = (c7378 a b) := tc_inv a b (p32631 a b)
theorem p32633 : (c7379 a b) * TCGen.eval a b TCGen.b = (c7380 a b) := rfl
theorem p32634 : (c7380 a b) * TCGen.eval a b TCGen.B = (c7379 a b) := tc_inv a b (p32633 a b)
theorem p32635 : (c7380 a b) * TCGen.eval a b TCGen.b = (c7381 a b) := rfl
theorem p32636 : (c7381 a b) * TCGen.eval a b TCGen.B = (c7380 a b) := tc_inv a b (p32635 a b)
theorem p32637 : (c7381 a b) * TCGen.eval a b TCGen.a = (c5387 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p3758 a b)) (p11354 a b)) (p11427 a b)) (p25930 a b)) (p32629 a b)) (p32631 a b)) (p32633 a b)) (p32635 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p672 a b)) (p663 a b)) (p3719 a b)) (p30121 a b)) (p11435 a b)) (p22707 a b)) (p20684 a b)) rfl
theorem p32638 : (c5387 a b) * TCGen.eval a b TCGen.A = (c7381 a b) := tc_inv a b (p32637 a b)
theorem p32639 : (c1313 a b) * TCGen.eval a b TCGen.a = (c3348 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p3758 a b)) (p11354 a b)) (p25491 a b)) (p25614 a b)) (p25613 a b)) (p3924 a b)) (p3922 a b)) (p3920 a b)) (p3919 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p3758 a b)) (p10813 a b)) (p10815 a b)) (p25532 a b)) (p25533 a b)) (p10817 a b)) rfl
theorem p32640 : (c3348 a b) * TCGen.eval a b TCGen.A = (c1313 a b) := tc_inv a b (p32639 a b)
theorem p32641 : (c6462 a b) * TCGen.eval a b TCGen.a = (c7382 a b) := rfl
theorem p32643 : (c7382 a b) * TCGen.eval a b TCGen.a = (c7383 a b) := rfl
theorem p32645 : (c7383 a b) * TCGen.eval a b TCGen.B = (c7384 a b) := rfl
theorem p32647 : (c7384 a b) * TCGen.eval a b TCGen.B = (c7385 a b) := rfl
theorem p32648 : (c7385 a b) * TCGen.eval a b TCGen.b = (c7384 a b) := tc_inv a b (p32647 a b)
theorem p32649 : (c7385 a b) * TCGen.eval a b TCGen.a = (c7386 a b) := rfl
theorem p32650 : (c7386 a b) * TCGen.eval a b TCGen.A = (c7385 a b) := tc_inv a b (p32649 a b)
theorem p32651 : (c7386 a b) * TCGen.eval a b TCGen.a = (c7346 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p3758 a b)) (p11354 a b)) (p25491 a b)) (p25931 a b)) (p32641 a b)) (p32643 a b)) (p32645 a b)) (p32647 a b)) (p32649 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p11623 a b)) (p660 a b)) (p3719 a b)) (p30121 a b)) (p30386 a b)) (p32186 a b)) rfl
theorem p32652 : (c7346 a b) * TCGen.eval a b TCGen.A = (c7386 a b) := tc_inv a b (p32651 a b)
theorem p32653 : (c3635 a b) * TCGen.eval a b TCGen.a = (c7387 a b) := rfl
theorem p32654 : (c7387 a b) * TCGen.eval a b TCGen.A = (c3635 a b) := tc_inv a b (p32653 a b)
theorem p32655 : (c7387 a b) * TCGen.eval a b TCGen.b = (c7388 a b) := rfl
theorem p32656 : (c7388 a b) * TCGen.eval a b TCGen.B = (c7387 a b) := tc_inv a b (p32655 a b)
theorem p32657 : (c7388 a b) * TCGen.eval a b TCGen.a = (c7389 a b) := rfl
theorem p32658 : (c7389 a b) * TCGen.eval a b TCGen.A = (c7388 a b) := tc_inv a b (p32657 a b)
theorem p32659 : (c7389 a b) * TCGen.eval a b TCGen.B = (c6322 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p3758 a b)) (p10813 a b)) (p11443 a b)) (p31993 a b)) (p32653 a b)) (p32655 a b)) (p32657 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p11623 a b)) (p659 a b)) (p657 a b)) (p23799 a b)) (p29355 a b)) (p29351 a b)) (p25058 a b)) (p25045 a b)) rfl
theorem p32660 : (c6322 a b) * TCGen.eval a b TCGen.b = (c7389 a b) := tc_inv a b (p32659 a b)
theorem p32661 : (c3347 a b) * TCGen.eval a b TCGen.B = (c7390 a b) := rfl
theorem p32662 : (c7390 a b) * TCGen.eval a b TCGen.b = (c3347 a b) := tc_inv a b (p32661 a b)
theorem p32663 : (c7390 a b) * TCGen.eval a b TCGen.a = (c7391 a b) := rfl
theorem p32664 : (c7391 a b) * TCGen.eval a b TCGen.A = (c7390 a b) := tc_inv a b (p32663 a b)
theorem p32665 : (c7391 a b) * TCGen.eval a b TCGen.b = (c7392 a b) := rfl
theorem p32666 : (c7392 a b) * TCGen.eval a b TCGen.B = (c7391 a b) := tc_inv a b (p32665 a b)
theorem p32667 : (c7392 a b) * TCGen.eval a b TCGen.A = (c7393 a b) := rfl
theorem p32669 : (c7393 a b) * TCGen.eval a b TCGen.B = (c7394 a b) := rfl
theorem p32671 : (c7394 a b) * TCGen.eval a b TCGen.a = (c7395 a b) := rfl
theorem p32673 : (c7395 a b) * TCGen.eval a b TCGen.b = (c7396 a b) := rfl
theorem p32675 : (c7396 a b) * TCGen.eval a b TCGen.A = (c7397 a b) := rfl
theorem p32677 : (c7397 a b) * TCGen.eval a b TCGen.B = (c7319 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p3758 a b)) (p10813 a b)) (p10815 a b)) (p32661 a b)) (p32663 a b)) (p32665 a b)) (p32667 a b)) (p32669 a b)) (p32671 a b)) (p32673 a b)) (p32675 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c256 a b)) (p11623 a b)) (p11611 a b)) (p11692 a b)) (p31896 a b)) rfl
theorem p32679 : (c3753 a b) * TCGen.eval a b TCGen.b = (c7398 a b) := rfl
theorem p32681 : (c7398 a b) * TCGen.eval a b TCGen.a = (c7399 a b) := rfl
theorem p32683 : (c7399 a b) * TCGen.eval a b TCGen.a = (c7400 a b) := rfl
theorem p32684 : (c7400 a b) * TCGen.eval a b TCGen.A = (c7399 a b) := tc_inv a b (p32683 a b)
theorem p32685 : (c7400 a b) * TCGen.eval a b TCGen.b = (c3825 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c277 a b)) (p11368 a b)) (p197 a b)) (p8265 a b)) (p12274 a b)) (p12405 a b)) (p32679 a b)) (p32681 a b)) (p32683 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c277 a b)) (p8296 a b)) (p32363 a b)) (p32365 a b)) rfl
theorem p32686 : (c3825 a b) * TCGen.eval a b TCGen.B = (c7400 a b) := tc_inv a b (p32685 a b)
theorem p32687 : (c3751 a b) * TCGen.eval a b TCGen.B = (c7401 a b) := rfl
theorem p32689 : (c7401 a b) * TCGen.eval a b TCGen.a = (c7402 a b) := rfl
theorem p32691 : (c7402 a b) * TCGen.eval a b TCGen.a = (c7403 a b) := rfl
theorem p32692 : (c7403 a b) * TCGen.eval a b TCGen.A = (c7402 a b) := tc_inv a b (p32691 a b)
theorem p32693 : (c7403 a b) * TCGen.eval a b TCGen.B = (c3826 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c277 a b)) (p11368 a b)) (p197 a b)) (p7223 a b)) (p23648 a b)) (p23644 a b)) (p32687 a b)) (p32689 a b)) (p32691 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c277 a b)) (p8286 a b)) (p28725 a b)) (p28727 a b)) rfl
theorem p32694 : (c3826 a b) * TCGen.eval a b TCGen.b = (c7403 a b) := tc_inv a b (p32693 a b)
theorem p32695 : (c3615 a b) * TCGen.eval a b TCGen.A = (c7404 a b) := rfl
theorem p32698 : (c3781 a b) * TCGen.eval a b TCGen.a = (c7405 a b) := rfl
theorem p32699 : (c7405 a b) * TCGen.eval a b TCGen.A = (c3781 a b) := tc_inv a b (p32698 a b)
theorem p32700 : (c7405 a b) * TCGen.eval a b TCGen.a = (c7406 a b) := rfl
theorem p32701 : (c7406 a b) * TCGen.eval a b TCGen.A = (c7405 a b) := tc_inv a b (p32700 a b)
theorem p32702 : (c7406 a b) * TCGen.eval a b TCGen.b = (c6500 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c277 a b)) (p11368 a b)) (p197 a b)) (p8265 a b)) (p7225 a b)) (p6488 a b)) (p22556 a b)) (p12488 a b)) (p12486 a b)) (p32698 a b)) (p32700 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c277 a b)) (p8296 a b)) (p12575 a b)) (p12587 a b)) (p31728 a b)) (p31894 a b)) rfl
theorem p32703 : (c6500 a b) * TCGen.eval a b TCGen.B = (c7406 a b) := tc_inv a b (p32702 a b)
theorem p32704 : (c3773 a b) * TCGen.eval a b TCGen.a = (c7407 a b) := rfl
theorem p32705 : (c7407 a b) * TCGen.eval a b TCGen.A = (c3773 a b) := tc_inv a b (p32704 a b)
theorem p32706 : (c7407 a b) * TCGen.eval a b TCGen.a = (c7408 a b) := rfl
theorem p32707 : (c7408 a b) * TCGen.eval a b TCGen.A = (c7407 a b) := tc_inv a b (p32706 a b)
theorem p32708 : (c7408 a b) * TCGen.eval a b TCGen.B = (c6897 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c277 a b)) (p11368 a b)) (p197 a b)) (p7223 a b)) (p7221 a b)) (p6488 a b)) (p22556 a b)) (p12460 a b)) (p12458 a b)) (p32704 a b)) (p32706 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c277 a b)) (p8286 a b)) (p8288 a b)) (p12587 a b)) (p31728 a b)) (p31733 a b)) rfl
theorem p32709 : (c6897 a b) * TCGen.eval a b TCGen.b = (c7408 a b) := tc_inv a b (p32708 a b)
theorem p32710 : (c7123 a b) * TCGen.eval a b TCGen.a = (c7409 a b) := rfl
theorem p32711 : (c7409 a b) * TCGen.eval a b TCGen.A = (c7123 a b) := tc_inv a b (p32710 a b)
theorem p32712 : (c7409 a b) * TCGen.eval a b TCGen.b = (c7410 a b) := rfl
theorem p32713 : (c7410 a b) * TCGen.eval a b TCGen.B = (c7409 a b) := tc_inv a b (p32712 a b)
theorem p32714 : (c7410 a b) * TCGen.eval a b TCGen.a = (c7411 a b) := rfl
theorem p32715 : (c7411 a b) * TCGen.eval a b TCGen.A = (c7410 a b) := tc_inv a b (p32714 a b)
theorem p32716 : (c7411 a b) * TCGen.eval a b TCGen.B = (c5000 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c277 a b)) (p11368 a b)) (p8277 a b)) (p5274 a b)) (p11381 a b)) (p11385 a b)) (p13832 a b)) (p23124 a b)) (p29274 a b)) (p32710 a b)) (p32712 a b)) (p32714 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c277 a b)) (p8286 a b)) (p28725 a b)) (p9748 a b)) (p17063 a b)) rfl
theorem p32717 : (c5000 a b) * TCGen.eval a b TCGen.b = (c7411 a b) := tc_inv a b (p32716 a b)
theorem p32718 : (c5315 a b) * TCGen.eval a b TCGen.b = (c7412 a b) := rfl
theorem p32719 : (c7412 a b) * TCGen.eval a b TCGen.B = (c5315 a b) := tc_inv a b (p32718 a b)
theorem p32720 : (c7412 a b) * TCGen.eval a b TCGen.a = (c7413 a b) := rfl
theorem p32721 : (c7413 a b) * TCGen.eval a b TCGen.A = (c7412 a b) := tc_inv a b (p32720 a b)
theorem p32722 : (c7413 a b) * TCGen.eval a b TCGen.b = (c7414 a b) := rfl
theorem p32723 : (c7414 a b) * TCGen.eval a b TCGen.B = (c7413 a b) := tc_inv a b (p32722 a b)
theorem p32724 : (c7414 a b) * TCGen.eval a b TCGen.A = (c7415 a b) := rfl
theorem p32725 : (c7415 a b) * TCGen.eval a b TCGen.a = (c7414 a b) := tc_inv a b (p32724 a b)
theorem p32726 : (c7415 a b) * TCGen.eval a b TCGen.b = (c3776 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c277 a b)) (p11368 a b)) (p8277 a b)) (p11351 a b)) (p32024 a b)) (p3129 a b)) (p3131 a b)) (p20296 a b)) (p32718 a b)) (p32720 a b)) (p32722 a b)) (p32724 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c277 a b)) (p8296 a b)) (p12296 a b)) (p12474 a b)) (p12470 a b)) rfl
theorem p32727 : (c3776 a b) * TCGen.eval a b TCGen.B = (c7415 a b) := tc_inv a b (p32726 a b)
theorem p32728 : (c4623 a b) * TCGen.eval a b TCGen.A = (c7416 a b) := rfl
theorem p32729 : (c7416 a b) * TCGen.eval a b TCGen.a = (c4623 a b) := tc_inv a b (p32728 a b)
theorem p32730 : (c7416 a b) * TCGen.eval a b TCGen.B = (c4126 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c277 a b)) (p11368 a b)) (p8277 a b)) (p11351 a b)) (p11446 a b)) (p11799 a b)) (p25724 a b)) (p32728 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c277 a b)) (p8286 a b)) (p12268 a b)) (p12647 a b)) (p19726 a b)) (p14699 a b)) (p32467 a b)) (p12372 a b)) (p32478 a b)) rfl
theorem p32732 : (c292 a b) * TCGen.eval a b TCGen.b = (c3515 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c289 a b)) (p768 a b)) (p770 a b)) (p772 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c289 a b)) (p834 a b)) (p8807 a b)) (p8962 a b)) (p11398 a b)) rfl
theorem p32733 : (c3515 a b) * TCGen.eval a b TCGen.B = (c292 a b) := tc_inv a b (p32732 a b)
theorem p32734 : (c4437 a b) * TCGen.eval a b TCGen.b = (c7417 a b) := rfl
theorem p32735 : (c7417 a b) * TCGen.eval a b TCGen.B = (c4437 a b) := tc_inv a b (p32734 a b)
theorem p32736 : (c7417 a b) * TCGen.eval a b TCGen.a = (c7418 a b) := rfl
theorem p32737 : (c7418 a b) * TCGen.eval a b TCGen.A = (c7417 a b) := tc_inv a b (p32736 a b)
theorem p32738 : (c7418 a b) * TCGen.eval a b TCGen.a = (c2714 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c289 a b)) (p768 a b)) (p29006 a b)) (p20020 a b)) (p20013 a b)) (p19933 a b)) (p32734 a b)) (p32736 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c289 a b)) (p834 a b)) (p8807 a b)) (p9018 a b)) (p9016 a b)) rfl
theorem p32739 : (c2714 a b) * TCGen.eval a b TCGen.A = (c7418 a b) := tc_inv a b (p32738 a b)
theorem p32740 : (c291 a b) * TCGen.eval a b TCGen.A = (c7419 a b) := rfl
theorem p32741 : (c7419 a b) * TCGen.eval a b TCGen.a = (c291 a b) := tc_inv a b (p32740 a b)
theorem p32743 : (c5897 a b) * TCGen.eval a b TCGen.a = (c319 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c289 a b)) (p768 a b)) (p29006 a b)) (p8849 a b)) (p1003 a b)) (p18013 a b)) (p296 a b)) (p17152 a b)) (p17895 a b)) (p17887 a b)) (p18661 a b)) (p5605 a b)) (p5607 a b)) (p17951 a b)) (p23666 a b)) (path_step a b (path_nil a b (c289 a b)) (p834 a b)) rfl
theorem p32744 : (c5897 a b) = (c2654 a b) := tc_col_i a b (p32743 a b) (p8807 a b) rfl
theorem p32745 : (c2654 a b) = (c5897 a b) := tc_sym (p32744 a b)
theorem p32746 : (c5897 a b) = (c2654 a b) := tc_sym (p32745 a b)
theorem p32747 : (c2654 a b) = (c5897 a b) := tc_sym (p32746 a b)
theorem p32748 : (c2715 a b) = (c1875 a b) := tc_col a b (p32747 a b) (p9018 a b) (p23667 a b)
theorem p32749 : (c1875 a b) = (c2715 a b) := tc_sym (p32748 a b)
theorem p32750 : (c2715 a b) = (c1875 a b) := tc_sym (p32749 a b)
theorem p32751 : (c2654 a b) = (c5897 a b) := tc_sym (p32746 a b)
theorem p32752 : (c2699 a b) = (c5898 a b) := tc_col a b (p32751 a b) (p8972 a b) (p23668 a b)
theorem p32753 : (c5898 a b) = (c2699 a b) := tc_sym (p32752 a b)
theorem p32754 : (c1875 a b) = (c2715 a b) := tc_sym (p32750 a b)
theorem p32755 : (c1875 a b) * TCGen.eval a b TCGen.a = (c2654 a b) := tc_cong a b (p32754 a b) (p9017 a b) rfl
theorem p32756 : (c2654 a b) * TCGen.eval a b TCGen.A = (c1875 a b) := tc_inv a b (p32755 a b)
theorem p32757 : (c1875 a b) = (c2715 a b) := tc_sym (p32750 a b)
theorem p32758 : (c1814 a b) = (c5839 a b) := tc_col a b (p32757 a b) (p17950 a b) (p23357 a b)
theorem p32759 : (c5839 a b) = (c1814 a b) := tc_sym (p32758 a b)
theorem p32760 : (c1875 a b) = (c2715 a b) := tc_sym (p32750 a b)
theorem p32761 : (c2801 a b) = (c2722 a b) := tc_col a b (p32760 a b) (p17953 a b) (p9036 a b)
theorem p32762 : (c2722 a b) = (c2801 a b) := tc_sym (p32761 a b)
theorem p32763 : (c2801 a b) = (c2722 a b) := tc_sym (p32762 a b)
theorem p32764 : (c1875 a b) = (c2715 a b) := tc_sym (p32750 a b)
theorem p32765 : (c1874 a b) = (c2714 a b) := tc_col a b (p32764 a b) (p5808 a b) (p9016 a b)
theorem p32766 : (c2714 a b) = (c1874 a b) := tc_sym (p32765 a b)
theorem p32767 : (c2699 a b) = (c5898 a b) := tc_sym (p32753 a b)
theorem p32768 : (c5849 a b) = (c5899 a b) := tc_col a b (p32767 a b) (p23384 a b) (p23670 a b)
theorem p32769 : (c5899 a b) = (c5849 a b) := tc_sym (p32768 a b)
theorem p32770 : (c1814 a b) = (c5839 a b) := tc_sym (p32759 a b)
theorem p32771 : (c2655 a b) = (c5838 a b) := tc_col a b (p32770 a b) (p8810 a b) (p23355 a b)
theorem p32772 : (c5838 a b) = (c2655 a b) := tc_sym (p32771 a b)
theorem p32773 : (c2722 a b) = (c2801 a b) := tc_sym (p32763 a b)
theorem p32774 : (c5833 a b) = (c5148 a b) := tc_col a b (p32773 a b) (p23343 a b) (p18150 a b)
theorem p32775 : (c5148 a b) = (c5833 a b) := tc_sym (p32774 a b)
theorem p32776 : (c5833 a b) = (c5148 a b) := tc_sym (p32775 a b)
theorem p32777 : (c2722 a b) = (c2801 a b) := tc_sym (p32763 a b)
theorem p32778 : (c2721 a b) = (c2802 a b) := tc_col a b (p32777 a b) (p9034 a b) (p9248 a b)
theorem p32779 : (c2802 a b) = (c2721 a b) := tc_sym (p32778 a b)
theorem p32780 : (c2722 a b) = (c2801 a b) := tc_sym (p32763 a b)
theorem p32781 : (c2722 a b) * TCGen.eval a b TCGen.B = (c1875 a b) := tc_cong a b (p32780 a b) (p17954 a b) rfl
theorem p32782 : (c1875 a b) * TCGen.eval a b TCGen.b = (c2722 a b) := tc_inv a b (p32781 a b)
theorem p32783 : (c1874 a b) = (c2714 a b) := tc_sym (p32766 a b)
theorem p32784 : (c1873 a b) = (c7418 a b) := tc_col a b (p32783 a b) (p5806 a b) (p32739 a b)
theorem p32785 : (c7418 a b) = (c1873 a b) := tc_sym (p32784 a b)
theorem p32786 : (c1874 a b) = (c2714 a b) := tc_sym (p32766 a b)
theorem p32787 : (c2808 a b) = (c2713 a b) := tc_col a b (p32786 a b) (p17959 a b) (p9014 a b)
theorem p32788 : (c2713 a b) = (c2808 a b) := tc_sym (p32787 a b)
theorem p32789 : (c2808 a b) = (c2713 a b) := tc_sym (p32788 a b)
theorem p32790 : (c5849 a b) = (c5899 a b) := tc_sym (p32769 a b)
theorem p32791 : (c5849 a b) * TCGen.eval a b TCGen.a = (c5900 a b) := tc_cong a b (p32790 a b) (p23672 a b) rfl
theorem p32793 : (c2655 a b) = (c5838 a b) := tc_sym (p32772 a b)
theorem p32794 : (c3131 a b) = (c5837 a b) := tc_col a b (p32793 a b) (p10212 a b) (p23353 a b)
theorem p32795 : (c5837 a b) = (c3131 a b) := tc_sym (p32794 a b)
theorem p32796 : (c5148 a b) = (c5833 a b) := tc_sym (p32776 a b)
theorem p32797 : (c5148 a b) * TCGen.eval a b TCGen.a = (c2722 a b) := tc_cong a b (p32796 a b) (p23342 a b) rfl
theorem p32798 : (c2722 a b) * TCGen.eval a b TCGen.A = (c5148 a b) := tc_inv a b (p32797 a b)
theorem p32799 : (c5148 a b) = (c5833 a b) := tc_sym (p32776 a b)
theorem p32800 : (c5148 a b) * TCGen.eval a b TCGen.A = (c5832 a b) := tc_cong a b (p32799 a b) (p23341 a b) rfl
theorem p32801 : (c5832 a b) * TCGen.eval a b TCGen.a = (c5148 a b) := tc_inv a b (p32800 a b)
theorem p32802 : (c2721 a b) = (c2802 a b) := tc_sym (p32779 a b)
theorem p32803 : (c2721 a b) * TCGen.eval a b TCGen.a = (c2803 a b) := tc_cong a b (p32802 a b) (p9250 a b) rfl
theorem p32804 : (c2803 a b) * TCGen.eval a b TCGen.A = (c2721 a b) := tc_inv a b (p32803 a b)
theorem p32805 : (c1873 a b) = (c7418 a b) := tc_sym (p32785 a b)
theorem p32806 : (c1919 a b) = (c7417 a b) := tc_col a b (p32805 a b) (p5993 a b) (p32737 a b)
theorem p32807 : (c7417 a b) = (c1919 a b) := tc_sym (p32806 a b)
theorem p32808 : (c2713 a b) = (c2808 a b) := tc_sym (p32789 a b)
theorem p32809 : (c2713 a b) * TCGen.eval a b TCGen.a = (c2809 a b) := tc_cong a b (p32808 a b) (p9264 a b) rfl
theorem p32810 : (c2809 a b) * TCGen.eval a b TCGen.A = (c2713 a b) := tc_inv a b (p32809 a b)
theorem p32811 : (c2713 a b) = (c2808 a b) := tc_sym (p32789 a b)
theorem p32812 : (c2713 a b) * TCGen.eval a b TCGen.b = (c1874 a b) := tc_cong a b (p32811 a b) (p17960 a b) rfl
theorem p32813 : (c1874 a b) * TCGen.eval a b TCGen.B = (c2713 a b) := tc_inv a b (p32812 a b)
theorem p32814 : (c3131 a b) = (c5837 a b) := tc_sym (p32795 a b)
theorem p32815 : (c3198 a b) = (c5836 a b) := tc_col a b (p32814 a b) (p15899 a b) (p23351 a b)
theorem p32816 : (c5836 a b) = (c3198 a b) := tc_sym (p32815 a b)
theorem p32817 : (c1919 a b) = (c7417 a b) := tc_sym (p32807 a b)
theorem p32818 : (c1919 a b) * TCGen.eval a b TCGen.B = (c4437 a b) := tc_cong a b (p32817 a b) (p32735 a b) rfl
theorem p32819 : (c4437 a b) * TCGen.eval a b TCGen.b = (c1919 a b) := tc_inv a b (p32818 a b)
theorem p32820 : (c3198 a b) = (c5836 a b) := tc_sym (p32816 a b)
theorem p32821 : (c3197 a b) = (c3183 a b) := tc_col a b (p32820 a b) (p10440 a b) (p30154 a b)
theorem p32822 : (c3183 a b) = (c3197 a b) := tc_sym (p32821 a b)
theorem p32823 : (c3197 a b) = (c3183 a b) := tc_sym (p32822 a b)
theorem p32824 : (c3183 a b) = (c3197 a b) := tc_sym (p32823 a b)
theorem p32825 : (c3183 a b) * TCGen.eval a b TCGen.a = (c3198 a b) := tc_cong a b (p32824 a b) (p10439 a b) rfl
theorem p32826 : (c3198 a b) * TCGen.eval a b TCGen.A = (c3183 a b) := tc_inv a b (p32825 a b)
theorem p32827 : (c3183 a b) = (c3197 a b) := tc_sym (p32823 a b)
theorem p32828 : (c2655 a b) = (c3196 a b) := tc_col a b (p32827 a b) (p10360 a b) (p10438 a b)
theorem p32829 : (c3196 a b) = (c2655 a b) := tc_sym (p32828 a b)
theorem p32830 : (c2655 a b) = (c3196 a b) := tc_sym (p32829 a b)
theorem p32831 : (c2513 a b) = (c3195 a b) := tc_col a b (p32830 a b) (p8812 a b) (p10436 a b)
theorem p32832 : (c3195 a b) = (c2513 a b) := tc_sym (p32831 a b)
theorem p32833 : (c2513 a b) = (c3195 a b) := tc_sym (p32832 a b)
theorem p32834 : (c3122 a b) = (c3016 a b) := tc_col a b (p32833 a b) (p10188 a b) (p10434 a b)
theorem p32835 : (c3016 a b) = (c3122 a b) := tc_sym (p32834 a b)
theorem p32836 : (c3122 a b) = (c3016 a b) := tc_sym (p32835 a b)
theorem p32837 : (c3016 a b) = (c3122 a b) := tc_sym (p32836 a b)
theorem p32838 : (c3016 a b) * TCGen.eval a b TCGen.a = (c2513 a b) := tc_cong a b (p32837 a b) (p10187 a b) rfl
theorem p32839 : (c2513 a b) * TCGen.eval a b TCGen.A = (c3016 a b) := tc_inv a b (p32838 a b)
theorem p32840 : (c3016 a b) = (c3122 a b) := tc_sym (p32836 a b)
theorem p32841 : (c448 a b) = (c3145 a b) := tc_col a b (p32840 a b) (p9905 a b) (p10268 a b)
theorem p32842 : (c3145 a b) = (c448 a b) := tc_sym (p32841 a b)
theorem p32843 : (c3016 a b) = (c3122 a b) := tc_sym (p32836 a b)
theorem p32844 : (c3017 a b) = (c3127 a b) := tc_col a b (p32843 a b) (p9906 a b) (p10200 a b)
theorem p32845 : (c3127 a b) = (c3017 a b) := tc_sym (p32844 a b)
theorem p32846 : (c3016 a b) = (c3122 a b) := tc_sym (p32836 a b)
theorem p32847 : (c3026 a b) = (c3121 a b) := tc_col a b (p32846 a b) (p9939 a b) (p10186 a b)
theorem p32848 : (c3121 a b) = (c3026 a b) := tc_sym (p32847 a b)
theorem p32849 : (c448 a b) = (c3145 a b) := tc_sym (p32842 a b)
theorem p32850 : (c3065 a b) = (c3144 a b) := tc_col a b (p32849 a b) (p10034 a b) (p10266 a b)
theorem p32851 : (c3144 a b) = (c3065 a b) := tc_sym (p32850 a b)
theorem p32852 : (c3017 a b) = (c3127 a b) := tc_sym (p32845 a b)
theorem p32853 : (c3018 a b) = (c3126 a b) := tc_col a b (p32852 a b) (p9908 a b) (p10198 a b)
theorem p32854 : (c3126 a b) = (c3018 a b) := tc_sym (p32853 a b)
theorem p32855 : (c3026 a b) = (c3121 a b) := tc_sym (p32848 a b)
theorem p32856 : (c3026 a b) * TCGen.eval a b TCGen.A = (c3133 a b) := tc_cong a b (p32855 a b) (p10218 a b) rfl
theorem p32857 : (c3133 a b) * TCGen.eval a b TCGen.a = (c3026 a b) := tc_inv a b (p32856 a b)
theorem p32858 : (c3026 a b) = (c3121 a b) := tc_sym (p32848 a b)
theorem p32859 : (c3027 a b) = (c3120 a b) := tc_col a b (p32858 a b) (p9941 a b) (p10184 a b)
theorem p32860 : (c3120 a b) = (c3027 a b) := tc_sym (p32859 a b)
theorem p32861 : (c3065 a b) = (c3144 a b) := tc_sym (p32851 a b)
theorem p32862 : (c3175 a b) = (c3143 a b) := tc_col a b (p32861 a b) (p10340 a b) (p10264 a b)
theorem p32863 : (c3143 a b) = (c3175 a b) := tc_sym (p32862 a b)
theorem p32864 : (c3175 a b) = (c3143 a b) := tc_sym (p32863 a b)
theorem p32865 : (c3018 a b) = (c3126 a b) := tc_sym (p32854 a b)
theorem p32866 : (c3018 a b) * TCGen.eval a b TCGen.A = (c3125 a b) := tc_cong a b (p32865 a b) (p10196 a b) rfl
theorem p32867 : (c3125 a b) * TCGen.eval a b TCGen.a = (c3018 a b) := tc_inv a b (p32866 a b)
theorem p32868 : (c3027 a b) = (c3120 a b) := tc_sym (p32860 a b)
theorem p32869 : (c3027 a b) * TCGen.eval a b TCGen.A = (c3119 a b) := tc_cong a b (p32868 a b) (p10182 a b) rfl
theorem p32870 : (c3119 a b) * TCGen.eval a b TCGen.a = (c3027 a b) := tc_inv a b (p32869 a b)
theorem p32871 : (c3143 a b) = (c3175 a b) := tc_sym (p32864 a b)
theorem p32872 : (c3143 a b) * TCGen.eval a b TCGen.a = (c3065 a b) := tc_cong a b (p32871 a b) (p10339 a b) rfl
theorem p32873 : (c3065 a b) * TCGen.eval a b TCGen.A = (c3143 a b) := tc_inv a b (p32872 a b)
theorem p32874 : (c3143 a b) = (c3175 a b) := tc_sym (p32864 a b)
theorem p32875 : (c3143 a b) * TCGen.eval a b TCGen.B = (c3174 a b) := tc_cong a b (p32874 a b) (p10338 a b) rfl
theorem p32877 : (c4098 a b) * TCGen.eval a b TCGen.b = (c7420 a b) := rfl
theorem p32879 : (c7420 a b) * TCGen.eval a b TCGen.b = (c7421 a b) := rfl
theorem p32881 : (c7421 a b) * TCGen.eval a b TCGen.a = (c5896 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c289 a b)) (p768 a b)) (p29006 a b)) (p20020 a b)) (p23578 a b)) (p13979 a b)) (p13981 a b)) (p32877 a b)) (p32879 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c289 a b)) (p834 a b)) (p5306 a b)) (p446 a b)) (p8781 a b)) (p1933 a b)) (p23546 a b)) (p23527 a b)) rfl
theorem p32882 : (c5896 a b) * TCGen.eval a b TCGen.A = (c7421 a b) := tc_inv a b (p32881 a b)
theorem p32883 : (c1436 a b) * TCGen.eval a b TCGen.B = (c7422 a b) := rfl
theorem p32884 : (c7422 a b) * TCGen.eval a b TCGen.b = (c1436 a b) := tc_inv a b (p32883 a b)
theorem p32885 : (c7422 a b) * TCGen.eval a b TCGen.A = (c7423 a b) := rfl
theorem p32886 : (c7423 a b) * TCGen.eval a b TCGen.a = (c7422 a b) := tc_inv a b (p32885 a b)
theorem p32887 : (c7423 a b) * TCGen.eval a b TCGen.a = (c7419 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c289 a b)) (p768 a b)) (p29006 a b)) (p18384 a b)) (p18380 a b)) (p18381 a b)) (p29041 a b)) (p4707 a b)) (p4705 a b)) (p4704 a b)) (p21512 a b)) (p32883 a b)) (p32885 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c289 a b)) (p768 a b)) (p770 a b)) (p32740 a b)) rfl
theorem p32888 : (c7422 a b) = (c7419 a b) := tc_col a b rfl (p32886 a b) (p32887 a b)
theorem p32889 : (c7419 a b) = (c7422 a b) := tc_sym (p32888 a b)
theorem p32890 : (c7422 a b) = (c7419 a b) := tc_sym (p32889 a b)
theorem p32891 : (c7419 a b) = (c7422 a b) := tc_sym (p32890 a b)
theorem p32892 : (c7419 a b) * TCGen.eval a b TCGen.A = (c7423 a b) := tc_cong a b (p32891 a b) (p32885 a b) rfl
theorem p32893 : (c7423 a b) * TCGen.eval a b TCGen.a = (c7419 a b) := tc_inv a b (p32892 a b)
theorem p32894 : (c7419 a b) = (c7422 a b) := tc_sym (p32890 a b)
theorem p32895 : (c7419 a b) * TCGen.eval a b TCGen.b = (c1436 a b) := tc_cong a b (p32894 a b) (p32884 a b) rfl
theorem p32897 : (c4099 a b) * TCGen.eval a b TCGen.B = (c7421 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c289 a b)) (p768 a b)) (p29006 a b)) (p18384 a b)) (p8341 a b)) (p13979 a b)) (p13981 a b)) (p13983 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c289 a b)) (p767 a b)) (p444 a b)) (p446 a b)) (p8781 a b)) (p5426 a b)) (p5428 a b)) (p23527 a b)) (p32882 a b)) rfl
theorem p32898 : (c7421 a b) * TCGen.eval a b TCGen.b = (c4099 a b) := tc_inv a b (p32897 a b)

end BurnsideFiniteness.B24
