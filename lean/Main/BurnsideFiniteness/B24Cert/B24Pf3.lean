import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf2

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p9743 : (c2972 a b) * TCGen.eval a b TCGen.A = (c2971 a b) := tc_inv a b (p9742 a b)
theorem p9744 : (c2972 a b) * TCGen.eval a b TCGen.a = (c2973 a b) := rfl
theorem p9745 : (c2973 a b) * TCGen.eval a b TCGen.A = (c2972 a b) := tc_inv a b (p9744 a b)
theorem p9746 : (c2973 a b) * TCGen.eval a b TCGen.B = (c2974 a b) := rfl
theorem p9747 : (c2974 a b) * TCGen.eval a b TCGen.b = (c2973 a b) := tc_inv a b (p9746 a b)
theorem p9748 : (c2974 a b) * TCGen.eval a b TCGen.B = (c2970 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p141 a b)) (p8739 a b)) (p136 a b)) (p8723 a b)) (p804 a b)) (p8823 a b)) (p8918 a b)) (p9740 a b)) (p9742 a b)) (p9744 a b)) (p9746 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p1552 a b)) (p8483 a b)) (p9481 a b)) (p9739 a b)) rfl
theorem p9749 : (c2970 a b) * TCGen.eval a b TCGen.b = (c2974 a b) := tc_inv a b (p9748 a b)
theorem p9750 : (c1076 a b) * TCGen.eval a b TCGen.b = (c1541 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p141 a b)) (p1546 a b)) (p1006 a b)) (p1008 a b)) (p1591 a b)) (p1593 a b)) (p1595 a b)) (p2704 a b)) (p3186 a b)) (p3188 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p1555 a b)) (p9500 a b)) (p8482 a b)) (p4709 a b)) (p4707 a b)) rfl
theorem p9751 : (c1541 a b) * TCGen.eval a b TCGen.B = (c1076 a b) := tc_inv a b (p9750 a b)
theorem p9752 : (c2788 a b) * TCGen.eval a b TCGen.b = (c2975 a b) := rfl
theorem p9753 : (c2975 a b) * TCGen.eval a b TCGen.B = (c2788 a b) := tc_inv a b (p9752 a b)
theorem p9754 : (c2975 a b) * TCGen.eval a b TCGen.a = (c2976 a b) := rfl
theorem p9756 : (c2976 a b) * TCGen.eval a b TCGen.a = (c2569 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c57 a b)) (p8739 a b)) (p137 a b)) (p8759 a b)) (p8987 a b)) (p9209 a b)) (p9752 a b)) (p9754 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c57 a b)) (p1582 a b)) (p1569 a b)) (p8417 a b)) (p8415 a b)) rfl
theorem p9757 : (c2569 a b) * TCGen.eval a b TCGen.A = (c2976 a b) := tc_inv a b (p9756 a b)
theorem p9758 : (c2782 a b) * TCGen.eval a b TCGen.a = (c1317 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c57 a b)) (p8739 a b)) (p8741 a b)) (p1016 a b)) (p804 a b)) (p806 a b)) (p9193 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c57 a b)) (p1582 a b)) (p1009 a b)) (p1537 a b)) (p1681 a b)) (p4725 a b)) rfl
theorem p9759 : (c2782 a b) = (c1318 a b) := tc_col_i a b (p9758 a b) (p3931 a b) rfl
theorem p9760 : (c1318 a b) = (c2782 a b) := tc_sym (p9759 a b)
theorem p9761 : (c2782 a b) = (c1318 a b) := tc_sym (p9760 a b)
theorem p9762 : (c1318 a b) = (c2782 a b) := tc_sym (p9761 a b)
theorem p9763 : (c1318 a b) * TCGen.eval a b TCGen.b = (c2716 a b) := tc_cong a b (p9762 a b) (p9195 a b) rfl
theorem p9764 : (c2716 a b) * TCGen.eval a b TCGen.B = (c1318 a b) := tc_inv a b (p9763 a b)
theorem p9765 : (c1318 a b) = (c2782 a b) := tc_sym (p9761 a b)
theorem p9766 : (c1319 a b) = (c307 a b) := tc_col a b (p9765 a b) (p3933 a b) (p9194 a b)
theorem p9767 : (c307 a b) = (c1319 a b) := tc_sym (p9766 a b)
theorem p9768 : (c1319 a b) = (c307 a b) := tc_sym (p9767 a b)
theorem p9769 : (c307 a b) = (c1319 a b) := tc_sym (p9768 a b)
theorem p9770 : (c307 a b) * TCGen.eval a b TCGen.a = (c1320 a b) := tc_cong a b (p9769 a b) (p3935 a b) rfl
theorem p9771 : (c1320 a b) * TCGen.eval a b TCGen.A = (c307 a b) := tc_inv a b (p9770 a b)
theorem p9772 : (c307 a b) = (c1319 a b) := tc_sym (p9768 a b)
theorem p9773 : (c307 a b) * TCGen.eval a b TCGen.b = (c1318 a b) := tc_cong a b (p9772 a b) (p3934 a b) rfl
theorem p9774 : (c1318 a b) * TCGen.eval a b TCGen.B = (c307 a b) := tc_inv a b (p9773 a b)
theorem p9775 : (c2689 a b) * TCGen.eval a b TCGen.a = (c2977 a b) := rfl
theorem p9777 : (c2977 a b) * TCGen.eval a b TCGen.b = (c2978 a b) := rfl
theorem p9779 : (c2978 a b) * TCGen.eval a b TCGen.a = (c2979 a b) := rfl
theorem p9781 : (c2979 a b) * TCGen.eval a b TCGen.a = (c2980 a b) := rfl
theorem p9783 : (c2980 a b) * TCGen.eval a b TCGen.a = (c2981 a b) := rfl
theorem p9785 : (c2981 a b) * TCGen.eval a b TCGen.b = (c2982 a b) := rfl
theorem p9787 : (c2982 a b) * TCGen.eval a b TCGen.a = (c2570 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c57 a b)) (p8739 a b)) (p137 a b)) (p139 a b)) (p1552 a b)) (p1468 a b)) (p8914 a b)) (p9775 a b)) (p9777 a b)) (p9779 a b)) (p9781 a b)) (p9783 a b)) (p9785 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c57 a b)) (p1582 a b)) (p1569 a b)) (p8417 a b)) rfl
theorem p9789 : (c2839 a b) * TCGen.eval a b TCGen.a = (c2983 a b) := rfl
theorem p9790 : (c2983 a b) * TCGen.eval a b TCGen.A = (c2839 a b) := tc_inv a b (p9789 a b)
theorem p9791 : (c2983 a b) * TCGen.eval a b TCGen.b = (c2984 a b) := rfl
theorem p9793 : (c2984 a b) * TCGen.eval a b TCGen.b = (c2985 a b) := rfl
theorem p9794 : (c2985 a b) * TCGen.eval a b TCGen.B = (c2984 a b) := tc_inv a b (p9793 a b)
theorem p9795 : (c2985 a b) * TCGen.eval a b TCGen.a = (c2986 a b) := rfl
theorem p9796 : (c2986 a b) * TCGen.eval a b TCGen.A = (c2985 a b) := tc_inv a b (p9795 a b)
theorem p9797 : (c2986 a b) * TCGen.eval a b TCGen.a = (c2907 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c57 a b)) (p8739 a b)) (p137 a b)) (p8759 a b)) (p9355 a b)) (p9364 a b)) (p9789 a b)) (p9791 a b)) (p9793 a b)) (p9795 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c57 a b)) (p1582 a b)) (p1009 a b)) (p1537 a b)) (p1388 a b)) (p9565 a b)) (p9567 a b)) rfl
theorem p9799 : (c2983 a b) * TCGen.eval a b TCGen.B = (c2987 a b) := rfl
theorem p9800 : (c2987 a b) * TCGen.eval a b TCGen.b = (c2983 a b) := tc_inv a b (p9799 a b)
theorem p9801 : (c2987 a b) * TCGen.eval a b TCGen.B = (c2988 a b) := rfl
theorem p9802 : (c2988 a b) * TCGen.eval a b TCGen.b = (c2987 a b) := tc_inv a b (p9801 a b)
theorem p9803 : (c2988 a b) * TCGen.eval a b TCGen.a = (c2989 a b) := rfl
theorem p9804 : (c2989 a b) * TCGen.eval a b TCGen.A = (c2988 a b) := tc_inv a b (p9803 a b)
theorem p9805 : (c2989 a b) * TCGen.eval a b TCGen.a = (c2901 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c57 a b)) (p8739 a b)) (p137 a b)) (p8779 a b)) (p9197 a b)) (p9364 a b)) (p9789 a b)) (p9799 a b)) (p9801 a b)) (p9803 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c57 a b)) (p1546 a b)) (p1006 a b)) (p1537 a b)) (p1388 a b)) (p2354 a b)) (p9551 a b)) rfl
theorem p9806 : (c2901 a b) * TCGen.eval a b TCGen.A = (c2989 a b) := tc_inv a b (p9805 a b)
theorem p9807 : (c2883 a b) * TCGen.eval a b TCGen.b = (c2990 a b) := rfl
theorem p9808 : (c2990 a b) * TCGen.eval a b TCGen.B = (c2883 a b) := tc_inv a b (p9807 a b)
theorem p9809 : (c2990 a b) * TCGen.eval a b TCGen.A = (c2991 a b) := rfl
theorem p9810 : (c2991 a b) * TCGen.eval a b TCGen.a = (c2990 a b) := tc_inv a b (p9809 a b)
theorem p9811 : (c2991 a b) * TCGen.eval a b TCGen.b = (c2992 a b) := rfl
theorem p9812 : (c2992 a b) * TCGen.eval a b TCGen.B = (c2991 a b) := tc_inv a b (p9811 a b)
theorem p9813 : (c2992 a b) * TCGen.eval a b TCGen.a = (c2993 a b) := rfl
theorem p9814 : (c2993 a b) * TCGen.eval a b TCGen.A = (c2992 a b) := tc_inv a b (p9813 a b)
theorem p9815 : (c2993 a b) * TCGen.eval a b TCGen.b = (c2994 a b) := rfl
theorem p9816 : (c2994 a b) * TCGen.eval a b TCGen.B = (c2993 a b) := tc_inv a b (p9815 a b)
theorem p9817 : (c2994 a b) * TCGen.eval a b TCGen.A = (c1151 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c57 a b)) (p8739 a b)) (p8741 a b)) (p4521 a b)) (p8600 a b)) (p9472 a b)) (p9807 a b)) (p9809 a b)) (p9811 a b)) (p9813 a b)) (p9815 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c57 a b)) (p1582 a b)) (p1591 a b)) (p1599 a b)) (p3156 a b)) (p3397 a b)) rfl
theorem p9818 : (c1151 a b) * TCGen.eval a b TCGen.a = (c2994 a b) := tc_inv a b (p9817 a b)
theorem p9819 : (c2759 a b) * TCGen.eval a b TCGen.B = (c2995 a b) := rfl
theorem p9820 : (c2995 a b) * TCGen.eval a b TCGen.b = (c2759 a b) := tc_inv a b (p9819 a b)
theorem p9821 : (c2995 a b) * TCGen.eval a b TCGen.a = (c2996 a b) := rfl
theorem p9822 : (c2996 a b) * TCGen.eval a b TCGen.A = (c2995 a b) := tc_inv a b (p9821 a b)
theorem p9823 : (c2996 a b) * TCGen.eval a b TCGen.B = (c2563 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c57 a b)) (p8739 a b)) (p136 a b)) (p8723 a b)) (p1017 a b)) (p7662 a b)) (p7664 a b)) (p9127 a b)) (p9819 a b)) (p9821 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c57 a b)) (p1546 a b)) (p1006 a b)) (p1008 a b)) (p1569 a b)) (p8403 a b)) (p8401 a b)) rfl
theorem p9824 : (c2563 a b) * TCGen.eval a b TCGen.b = (c2996 a b) := tc_inv a b (p9823 a b)
theorem p9825 : (c2303 a b) * TCGen.eval a b TCGen.a = (c2997 a b) := rfl
theorem p9826 : (c2997 a b) * TCGen.eval a b TCGen.A = (c2303 a b) := tc_inv a b (p9825 a b)
theorem p9828 : (c2608 a b) * TCGen.eval a b TCGen.b = (c2998 a b) := rfl
theorem p9829 : (c2998 a b) * TCGen.eval a b TCGen.B = (c2608 a b) := tc_inv a b (p9828 a b)
theorem p9830 : (c2998 a b) * TCGen.eval a b TCGen.a = (c2999 a b) := rfl
theorem p9831 : (c2999 a b) * TCGen.eval a b TCGen.A = (c2998 a b) := tc_inv a b (p9830 a b)
theorem p9832 : (c2999 a b) * TCGen.eval a b TCGen.a = (c1367 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p149 a b)) (p151 a b)) (p8497 a b)) (p5043 a b)) (p8601 a b)) (p9828 a b)) (p9830 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p486 a b)) (p488 a b)) (p8552 a b)) (p4101 a b)) rfl
theorem p9833 : (c1367 a b) * TCGen.eval a b TCGen.A = (c2999 a b) := tc_inv a b (p9832 a b)
theorem p9834 : (c462 a b) * TCGen.eval a b TCGen.a = (c3000 a b) := rfl
theorem p9835 : (c3000 a b) * TCGen.eval a b TCGen.A = (c462 a b) := tc_inv a b (p9834 a b)
theorem p9836 : (c3000 a b) * TCGen.eval a b TCGen.B = (c2626 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p149 a b)) (p151 a b)) (p153 a b)) (p155 a b)) (p157 a b)) (p1256 a b)) (p1258 a b)) (p9834 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p822 a b)) (p2605 a b)) (p8650 a b)) rfl
theorem p9837 : (c2626 a b) * TCGen.eval a b TCGen.b = (c3000 a b) := tc_inv a b (p9836 a b)
theorem p9838 : (c2617 a b) * TCGen.eval a b TCGen.b = (c146 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p149 a b)) (p4119 a b)) (p4121 a b)) (p4122 a b)) (p8623 a b)) (p8880 a b)) (p8879 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p149 a b)) (p365 a b)) (p8524 a b)) (p8525 a b)) rfl
theorem p9839 : (c2617 a b) = (c2627 a b) := tc_col_i a b (p9838 a b) (p8655 a b) rfl
theorem p9840 : (c2627 a b) = (c2617 a b) := tc_sym (p9839 a b)
theorem p9841 : (c2617 a b) = (c2627 a b) := tc_sym (p9840 a b)
theorem p9842 : (c2618 a b) = (c2628 a b) := tc_col a b (p9841 a b) (p8625 a b) (p8657 a b)
theorem p9843 : (c2628 a b) = (c2618 a b) := tc_sym (p9842 a b)
theorem p9844 : (c2617 a b) = (c2627 a b) := tc_sym (p9840 a b)
theorem p9845 : (c2675 a b) = (c2669 a b) := tc_col a b (p9844 a b) (p8880 a b) (p8864 a b)
theorem p9846 : (c2669 a b) = (c2675 a b) := tc_sym (p9845 a b)
theorem p9847 : (c2675 a b) = (c2669 a b) := tc_sym (p9846 a b)
theorem p9848 : (c2617 a b) = (c2627 a b) := tc_sym (p9840 a b)
theorem p9849 : (c2617 a b) * TCGen.eval a b TCGen.b = (c146 a b) := tc_cong a b (p9848 a b) (p8656 a b) rfl
theorem p9850 : (c146 a b) * TCGen.eval a b TCGen.B = (c2617 a b) := tc_inv a b (p9849 a b)
theorem p9851 : (c2618 a b) = (c2628 a b) := tc_sym (p9843 a b)
theorem p9852 : (c2619 a b) = (c2629 a b) := tc_col a b (p9851 a b) (p8627 a b) (p8659 a b)
theorem p9853 : (c2629 a b) = (c2619 a b) := tc_sym (p9852 a b)
theorem p9854 : (c2669 a b) = (c2675 a b) := tc_sym (p9847 a b)
theorem p9855 : (c2669 a b) * TCGen.eval a b TCGen.a = (c2617 a b) := tc_cong a b (p9854 a b) (p8879 a b) rfl
theorem p9856 : (c2617 a b) * TCGen.eval a b TCGen.A = (c2669 a b) := tc_inv a b (p9855 a b)
theorem p9860 : (c2619 a b) = (c2629 a b) := tc_sym (p9853 a b)
theorem p9861 : (c2619 a b) * TCGen.eval a b TCGen.B = (c2630 a b) := tc_cong a b (p9860 a b) (p8661 a b) rfl
theorem p9862 : (c2630 a b) * TCGen.eval a b TCGen.b = (c2619 a b) := tc_inv a b (p9861 a b)
theorem p9866 : (c2618 a b) * TCGen.eval a b TCGen.b = (c3001 a b) := rfl
theorem p9867 : (c3001 a b) * TCGen.eval a b TCGen.B = (c2618 a b) := tc_inv a b (p9866 a b)
theorem p9868 : (c3001 a b) * TCGen.eval a b TCGen.b = (c3002 a b) := rfl
theorem p9869 : (c3002 a b) * TCGen.eval a b TCGen.B = (c3001 a b) := tc_inv a b (p9868 a b)
theorem p9870 : (c3002 a b) * TCGen.eval a b TCGen.a = (c3003 a b) := rfl
theorem p9871 : (c3003 a b) * TCGen.eval a b TCGen.A = (c3002 a b) := tc_inv a b (p9870 a b)
theorem p9872 : (c3003 a b) * TCGen.eval a b TCGen.b = (c3004 a b) := rfl
theorem p9873 : (c3004 a b) * TCGen.eval a b TCGen.B = (c3003 a b) := tc_inv a b (p9872 a b)
theorem p9874 : (c3004 a b) * TCGen.eval a b TCGen.b = (c2606 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p149 a b)) (p4119 a b)) (p8623 a b)) (p8625 a b)) (p9866 a b)) (p9868 a b)) (p9870 a b)) (p9872 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p486 a b)) (p4022 a b)) (p8585 a b)) rfl
theorem p9875 : (c2606 a b) * TCGen.eval a b TCGen.B = (c3004 a b) := tc_inv a b (p9874 a b)
theorem p9876 : (c2618 a b) * TCGen.eval a b TCGen.B = (c3005 a b) := rfl
theorem p9877 : (c3005 a b) * TCGen.eval a b TCGen.b = (c2618 a b) := tc_inv a b (p9876 a b)
theorem p9878 : (c3005 a b) * TCGen.eval a b TCGen.B = (c3006 a b) := rfl
theorem p9879 : (c3006 a b) * TCGen.eval a b TCGen.b = (c3005 a b) := tc_inv a b (p9878 a b)
theorem p9880 : (c3006 a b) * TCGen.eval a b TCGen.a = (c3007 a b) := rfl
theorem p9881 : (c3007 a b) * TCGen.eval a b TCGen.A = (c3006 a b) := tc_inv a b (p9880 a b)
theorem p9882 : (c3007 a b) * TCGen.eval a b TCGen.B = (c3008 a b) := rfl
theorem p9883 : (c3008 a b) * TCGen.eval a b TCGen.b = (c3007 a b) := tc_inv a b (p9882 a b)
theorem p9884 : (c3008 a b) * TCGen.eval a b TCGen.B = (c2606 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p149 a b)) (p365 a b)) (p9850 a b)) (p8625 a b)) (p9876 a b)) (p9878 a b)) (p9880 a b)) (p9882 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p822 a b)) (p824 a b)) (p8585 a b)) rfl
theorem p9885 : (c2606 a b) * TCGen.eval a b TCGen.b = (c3008 a b) := tc_inv a b (p9884 a b)
theorem p9886 : (c2700 a b) * TCGen.eval a b TCGen.B = (c3009 a b) := rfl
theorem p9888 : (c3009 a b) * TCGen.eval a b TCGen.a = (c3010 a b) := rfl
theorem p9890 : (c3010 a b) * TCGen.eval a b TCGen.a = (c3011 a b) := rfl
theorem p9892 : (c3011 a b) * TCGen.eval a b TCGen.a = (c3012 a b) := rfl
theorem p9893 : (c3012 a b) * TCGen.eval a b TCGen.A = (c3011 a b) := tc_inv a b (p9892 a b)
theorem p9894 : (c3012 a b) * TCGen.eval a b TCGen.B = (c3013 a b) := rfl
theorem p9895 : (c3013 a b) * TCGen.eval a b TCGen.b = (c3012 a b) := tc_inv a b (p9894 a b)
theorem p9896 : (c3013 a b) * TCGen.eval a b TCGen.a = (c2626 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p149 a b)) (p151 a b)) (p8491 a b)) (p647 a b)) (p466 a b)) (p468 a b)) (p8973 a b)) (p9886 a b)) (p9888 a b)) (p9890 a b)) (p9892 a b)) (p9894 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p822 a b)) (p2605 a b)) (p8650 a b)) rfl
theorem p9897 : (c2626 a b) * TCGen.eval a b TCGen.A = (c3013 a b) := tc_inv a b (p9896 a b)
theorem p9898 : (c1629 a b) * TCGen.eval a b TCGen.b = (c3014 a b) := rfl
theorem p9899 : (c3014 a b) * TCGen.eval a b TCGen.B = (c1629 a b) := tc_inv a b (p9898 a b)
theorem p9900 : (c3014 a b) * TCGen.eval a b TCGen.A = (c3015 a b) := rfl
theorem p9901 : (c3015 a b) * TCGen.eval a b TCGen.a = (c3014 a b) := tc_inv a b (p9900 a b)
theorem p9902 : (c3014 a b) * TCGen.eval a b TCGen.a = (c701 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p149 a b)) (p151 a b)) (p8497 a b)) (p1666 a b)) (p1665 a b)) (p5043 a b)) (p9898 a b)) (p9900 a b)) (p9901 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p149 a b)) (p365 a b)) (p8524 a b)) (p1736 a b)) (p1735 a b)) (p2093 a b)) rfl
theorem p9903 : (c701 a b) * TCGen.eval a b TCGen.A = (c3014 a b) := tc_inv a b (p9902 a b)
theorem p9904 : (c448 a b) * TCGen.eval a b TCGen.a = (c3016 a b) := rfl
theorem p9905 : (c3016 a b) * TCGen.eval a b TCGen.A = (c448 a b) := tc_inv a b (p9904 a b)
theorem p9906 : (c3016 a b) * TCGen.eval a b TCGen.b = (c3017 a b) := rfl
theorem p9907 : (c3017 a b) * TCGen.eval a b TCGen.B = (c3016 a b) := tc_inv a b (p9906 a b)
theorem p9908 : (c3017 a b) * TCGen.eval a b TCGen.b = (c3018 a b) := rfl
theorem p9909 : (c3018 a b) * TCGen.eval a b TCGen.B = (c3017 a b) := tc_inv a b (p9908 a b)
theorem p9910 : (c3018 a b) * TCGen.eval a b TCGen.a = (c3019 a b) := rfl
theorem p9911 : (c3019 a b) * TCGen.eval a b TCGen.A = (c3018 a b) := tc_inv a b (p9910 a b)
theorem p9912 : (c3019 a b) * TCGen.eval a b TCGen.a = (c3020 a b) := rfl
theorem p9913 : (c3020 a b) * TCGen.eval a b TCGen.A = (c3019 a b) := tc_inv a b (p9912 a b)
theorem p9914 : (c3020 a b) * TCGen.eval a b TCGen.b = (c3021 a b) := rfl
theorem p9915 : (c3021 a b) * TCGen.eval a b TCGen.B = (c3020 a b) := tc_inv a b (p9914 a b)
theorem p9916 : (c3021 a b) * TCGen.eval a b TCGen.b = (c3022 a b) := rfl
theorem p9917 : (c3022 a b) * TCGen.eval a b TCGen.B = (c3021 a b) := tc_inv a b (p9916 a b)
theorem p9918 : (c3022 a b) * TCGen.eval a b TCGen.a = (c2606 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p149 a b)) (p151 a b)) (p8497 a b)) (p1027 a b)) (p1226 a b)) (p9904 a b)) (p9906 a b)) (p9908 a b)) (p9910 a b)) (p9912 a b)) (p9914 a b)) (p9916 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p486 a b)) (p4022 a b)) (p8585 a b)) rfl
theorem p9919 : (c2606 a b) * TCGen.eval a b TCGen.A = (c3022 a b) := tc_inv a b (p9918 a b)
theorem p9920 : (c1247 a b) * TCGen.eval a b TCGen.a = (c3023 a b) := rfl
theorem p9921 : (c3023 a b) * TCGen.eval a b TCGen.A = (c1247 a b) := tc_inv a b (p9920 a b)
theorem p9922 : (c3023 a b) * TCGen.eval a b TCGen.B = (c3024 a b) := rfl
theorem p9923 : (c3024 a b) * TCGen.eval a b TCGen.b = (c3023 a b) := tc_inv a b (p9922 a b)
theorem p9924 : (c3024 a b) * TCGen.eval a b TCGen.A = (c3025 a b) := rfl
theorem p9925 : (c3025 a b) * TCGen.eval a b TCGen.a = (c3024 a b) := tc_inv a b (p9924 a b)
theorem p9926 : (c3025 a b) * TCGen.eval a b TCGen.a = (c1376 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p149 a b)) (p151 a b)) (p153 a b)) (p8512 a b)) (p8513 a b)) (p155 a b)) (p8534 a b)) (p3729 a b)) (p3728 a b)) (p9920 a b)) (p9922 a b)) (p9924 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p149 a b)) (p4119 a b)) (p4121 a b)) rfl
theorem p9927 : (c3024 a b) = (c1376 a b) := tc_col a b rfl (p9925 a b) (p9926 a b)
theorem p9928 : (c1376 a b) = (c3024 a b) := tc_sym (p9927 a b)
theorem p9929 : (c3024 a b) = (c1376 a b) := tc_sym (p9928 a b)
theorem p9930 : (c1376 a b) = (c3024 a b) := tc_sym (p9929 a b)
theorem p9931 : (c1376 a b) * TCGen.eval a b TCGen.A = (c3025 a b) := tc_cong a b (p9930 a b) (p9924 a b) rfl
theorem p9932 : (c3025 a b) * TCGen.eval a b TCGen.a = (c1376 a b) := tc_inv a b (p9931 a b)
theorem p9933 : (c1376 a b) = (c3024 a b) := tc_sym (p9929 a b)
theorem p9934 : (c1377 a b) = (c3023 a b) := tc_col a b (p9933 a b) (p4123 a b) (p9923 a b)
theorem p9935 : (c3023 a b) = (c1377 a b) := tc_sym (p9934 a b)
theorem p9936 : (c1377 a b) = (c3023 a b) := tc_sym (p9935 a b)
theorem p9937 : (c1377 a b) * TCGen.eval a b TCGen.A = (c1247 a b) := tc_cong a b (p9936 a b) (p9921 a b) rfl
theorem p9938 : (c1247 a b) * TCGen.eval a b TCGen.a = (c1377 a b) := tc_inv a b (p9937 a b)
theorem p9939 : (c3016 a b) * TCGen.eval a b TCGen.B = (c3026 a b) := rfl
theorem p9940 : (c3026 a b) * TCGen.eval a b TCGen.b = (c3016 a b) := tc_inv a b (p9939 a b)
theorem p9941 : (c3026 a b) * TCGen.eval a b TCGen.B = (c3027 a b) := rfl
theorem p9942 : (c3027 a b) * TCGen.eval a b TCGen.b = (c3026 a b) := tc_inv a b (p9941 a b)
theorem p9943 : (c3027 a b) * TCGen.eval a b TCGen.a = (c3028 a b) := rfl
theorem p9945 : (c3028 a b) * TCGen.eval a b TCGen.a = (c3029 a b) := rfl
theorem p9947 : (c3029 a b) * TCGen.eval a b TCGen.B = (c3030 a b) := rfl
theorem p9948 : (c3030 a b) * TCGen.eval a b TCGen.b = (c3029 a b) := tc_inv a b (p9947 a b)
theorem p9949 : (c3030 a b) * TCGen.eval a b TCGen.B = (c3022 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p149 a b)) (p151 a b)) (p153 a b)) (p8515 a b)) (p1226 a b)) (p9904 a b)) (p9939 a b)) (p9941 a b)) (p9943 a b)) (p9945 a b)) (p9947 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p822 a b)) (p824 a b)) (p8585 a b)) (p9919 a b)) rfl
theorem p9950 : (c3022 a b) * TCGen.eval a b TCGen.b = (c3030 a b) := tc_inv a b (p9949 a b)
theorem p9951 : (c2602 a b) * TCGen.eval a b TCGen.B = (c3031 a b) := rfl
theorem p9952 : (c3031 a b) * TCGen.eval a b TCGen.b = (c2602 a b) := tc_inv a b (p9951 a b)
theorem p9953 : (c3031 a b) * TCGen.eval a b TCGen.a = (c3032 a b) := rfl
theorem p9955 : (c3032 a b) * TCGen.eval a b TCGen.b = (c3033 a b) := rfl
theorem p9956 : (c3033 a b) * TCGen.eval a b TCGen.B = (c3032 a b) := tc_inv a b (p9955 a b)
theorem p9957 : (c3033 a b) * TCGen.eval a b TCGen.a = (c3034 a b) := rfl
theorem p9958 : (c3034 a b) * TCGen.eval a b TCGen.A = (c3033 a b) := tc_inv a b (p9957 a b)
theorem p9959 : (c3034 a b) * TCGen.eval a b TCGen.B = (c3035 a b) := rfl
theorem p9960 : (c3035 a b) * TCGen.eval a b TCGen.b = (c3034 a b) := tc_inv a b (p9959 a b)
theorem p9961 : (c3035 a b) * TCGen.eval a b TCGen.a = (c3036 a b) := rfl
theorem p9962 : (c3036 a b) * TCGen.eval a b TCGen.A = (c3035 a b) := tc_inv a b (p9961 a b)
theorem p9963 : (c3036 a b) * TCGen.eval a b TCGen.b = (c3037 a b) := rfl
theorem p9964 : (c3037 a b) * TCGen.eval a b TCGen.B = (c3036 a b) := tc_inv a b (p9963 a b)
theorem p9965 : (c3037 a b) * TCGen.eval a b TCGen.a = (c3038 a b) := rfl
theorem p9966 : (c3038 a b) * TCGen.eval a b TCGen.A = (c3037 a b) := tc_inv a b (p9965 a b)
theorem p9967 : (c3038 a b) * TCGen.eval a b TCGen.B = (c3039 a b) := rfl
theorem p9968 : (c3039 a b) * TCGen.eval a b TCGen.b = (c3038 a b) := tc_inv a b (p9967 a b)
theorem p9969 : (c3039 a b) * TCGen.eval a b TCGen.a = (c895 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p149 a b)) (p4119 a b)) (p8575 a b)) (p9951 a b)) (p9953 a b)) (p9955 a b)) (p9957 a b)) (p9959 a b)) (p9961 a b)) (p9963 a b)) (p9965 a b)) (p9967 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p822 a b)) (p2605 a b)) (p2607 a b)) rfl
theorem p9970 : (c895 a b) * TCGen.eval a b TCGen.A = (c3039 a b) := tc_inv a b (p9969 a b)
theorem p9971 : (c1376 a b) * TCGen.eval a b TCGen.B = (c3040 a b) := rfl
theorem p9972 : (c3040 a b) * TCGen.eval a b TCGen.b = (c1376 a b) := tc_inv a b (p9971 a b)
theorem p9973 : (c3040 a b) * TCGen.eval a b TCGen.a = (c3041 a b) := rfl
theorem p9974 : (c3041 a b) * TCGen.eval a b TCGen.A = (c3040 a b) := tc_inv a b (p9973 a b)
theorem p9975 : (c3041 a b) * TCGen.eval a b TCGen.b = (c3042 a b) := rfl
theorem p9977 : (c3042 a b) * TCGen.eval a b TCGen.A = (c3043 a b) := rfl
theorem p9979 : (c3043 a b) * TCGen.eval a b TCGen.B = (c3044 a b) := rfl
theorem p9981 : (c3044 a b) * TCGen.eval a b TCGen.a = (c3045 a b) := rfl
theorem p9983 : (c3045 a b) * TCGen.eval a b TCGen.b = (c3046 a b) := rfl
theorem p9985 : (c3046 a b) * TCGen.eval a b TCGen.A = (c3047 a b) := rfl
theorem p9987 : (c3047 a b) * TCGen.eval a b TCGen.B = (c3048 a b) := rfl
theorem p9989 : (c3048 a b) * TCGen.eval a b TCGen.a = (c2634 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p149 a b)) (p4119 a b)) (p4121 a b)) (p9971 a b)) (p9973 a b)) (p9975 a b)) (p9977 a b)) (p9979 a b)) (p9981 a b)) (p9983 a b)) (p9985 a b)) (p9987 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p822 a b)) (p8569 a b)) (p8671 a b)) rfl
theorem p9991 : (c693 a b) * TCGen.eval a b TCGen.b = (c3049 a b) := rfl
theorem p9992 : (c3049 a b) * TCGen.eval a b TCGen.B = (c693 a b) := tc_inv a b (p9991 a b)
theorem p9993 : (c3049 a b) * TCGen.eval a b TCGen.b = (c3050 a b) := rfl
theorem p9994 : (c3050 a b) * TCGen.eval a b TCGen.B = (c3049 a b) := tc_inv a b (p9993 a b)
theorem p9995 : (c3050 a b) * TCGen.eval a b TCGen.a = (c3051 a b) := rfl
theorem p9997 : (c3051 a b) * TCGen.eval a b TCGen.b = (c3052 a b) := rfl
theorem p9999 : (c3052 a b) * TCGen.eval a b TCGen.b = (c895 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p149 a b)) (p4119 a b)) (p8623 a b)) (p9849 a b)) (p367 a b)) (p2076 a b)) (p9991 a b)) (p9993 a b)) (p9995 a b)) (p9997 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p486 a b)) (p4022 a b)) (p825 a b)) (p2605 a b)) (p2607 a b)) rfl
theorem p10001 : (c3031 a b) * TCGen.eval a b TCGen.B = (c3053 a b) := rfl
theorem p10002 : (c3053 a b) * TCGen.eval a b TCGen.b = (c3031 a b) := tc_inv a b (p10001 a b)
theorem p10003 : (c3053 a b) * TCGen.eval a b TCGen.B = (c3054 a b) := rfl
theorem p10004 : (c3054 a b) * TCGen.eval a b TCGen.b = (c3053 a b) := tc_inv a b (p10003 a b)
theorem p10005 : (c3054 a b) * TCGen.eval a b TCGen.a = (c3055 a b) := rfl
theorem p10006 : (c3055 a b) * TCGen.eval a b TCGen.A = (c3054 a b) := tc_inv a b (p10005 a b)
theorem p10007 : (c3055 a b) * TCGen.eval a b TCGen.B = (c3056 a b) := rfl
theorem p10008 : (c3056 a b) * TCGen.eval a b TCGen.b = (c3055 a b) := tc_inv a b (p10007 a b)
theorem p10009 : (c3056 a b) * TCGen.eval a b TCGen.B = (c1261 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p149 a b)) (p365 a b)) (p9850 a b)) (p8624 a b)) (p8575 a b)) (p9951 a b)) (p10001 a b)) (p10003 a b)) (p10005 a b)) (p10007 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c59 a b)) (p822 a b)) (p824 a b)) (p4021 a b)) (p488 a b)) (p8555 a b)) rfl
theorem p10010 : (c1261 a b) * TCGen.eval a b TCGen.b = (c3056 a b) := tc_inv a b (p10009 a b)
theorem p10011 : (c718 a b) * TCGen.eval a b TCGen.B = (c3057 a b) := rfl
theorem p10012 : (c3057 a b) * TCGen.eval a b TCGen.b = (c718 a b) := tc_inv a b (p10011 a b)
theorem p10014 : (c381 a b) * TCGen.eval a b TCGen.B = (c3058 a b) := rfl
theorem p10015 : (c3058 a b) * TCGen.eval a b TCGen.b = (c381 a b) := tc_inv a b (p10014 a b)
theorem p10017 : (c2615 a b) * TCGen.eval a b TCGen.b = (c3059 a b) := rfl
theorem p10018 : (c3059 a b) * TCGen.eval a b TCGen.B = (c2615 a b) := tc_inv a b (p10017 a b)
theorem p10020 : (c196 a b) * TCGen.eval a b TCGen.a = (c3060 a b) := rfl
theorem p10021 : (c3060 a b) * TCGen.eval a b TCGen.A = (c196 a b) := tc_inv a b (p10020 a b)
theorem p10022 : (c3060 a b) * TCGen.eval a b TCGen.a = (c3061 a b) := rfl
theorem p10023 : (c3061 a b) * TCGen.eval a b TCGen.A = (c3060 a b) := tc_inv a b (p10022 a b)
theorem p10024 : (c3061 a b) * TCGen.eval a b TCGen.B = (c3025 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p151 a b)) (p8491 a b)) (p647 a b)) (p466 a b)) (p468 a b)) (p652 a b)) (p10020 a b)) (p10022 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p4119 a b)) (p4121 a b)) (p9931 a b)) rfl
theorem p10025 : (c3025 a b) * TCGen.eval a b TCGen.b = (c3061 a b) := tc_inv a b (p10024 a b)
theorem p10026 : (c449 a b) * TCGen.eval a b TCGen.b = (c3062 a b) := rfl
theorem p10027 : (c3062 a b) * TCGen.eval a b TCGen.B = (c449 a b) := tc_inv a b (p10026 a b)
theorem p10028 : (c3062 a b) * TCGen.eval a b TCGen.a = (c3063 a b) := rfl
theorem p10029 : (c3063 a b) * TCGen.eval a b TCGen.A = (c3062 a b) := tc_inv a b (p10028 a b)
theorem p10030 : (c3063 a b) * TCGen.eval a b TCGen.b = (c3064 a b) := rfl
theorem p10031 : (c3064 a b) * TCGen.eval a b TCGen.B = (c3063 a b) := tc_inv a b (p10030 a b)
theorem p10032 : (c3064 a b) * TCGen.eval a b TCGen.b = (c2669 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p151 a b)) (p8497 a b)) (p1027 a b)) (p1226 a b)) (p1228 a b)) (p10026 a b)) (p10028 a b)) (p10030 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p365 a b)) (p9850 a b)) (p9856 a b)) rfl
theorem p10033 : (c2669 a b) * TCGen.eval a b TCGen.B = (c3064 a b) := tc_inv a b (p10032 a b)
theorem p10034 : (c448 a b) * TCGen.eval a b TCGen.B = (c3065 a b) := rfl
theorem p10035 : (c3065 a b) * TCGen.eval a b TCGen.b = (c448 a b) := tc_inv a b (p10034 a b)
theorem p10036 : (c3065 a b) * TCGen.eval a b TCGen.B = (c3066 a b) := rfl
theorem p10037 : (c3066 a b) * TCGen.eval a b TCGen.b = (c3065 a b) := tc_inv a b (p10036 a b)
theorem p10038 : (c3066 a b) * TCGen.eval a b TCGen.a = (c3067 a b) := rfl
theorem p10039 : (c3067 a b) * TCGen.eval a b TCGen.A = (c3066 a b) := tc_inv a b (p10038 a b)
theorem p10040 : (c3067 a b) * TCGen.eval a b TCGen.B = (c3068 a b) := rfl
theorem p10041 : (c3068 a b) * TCGen.eval a b TCGen.b = (c3067 a b) := tc_inv a b (p10040 a b)
theorem p10042 : (c3068 a b) * TCGen.eval a b TCGen.B = (c2669 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p151 a b)) (p153 a b)) (p8515 a b)) (p1226 a b)) (p10034 a b)) (p10036 a b)) (p10038 a b)) (p10040 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p4119 a b)) (p8623 a b)) (p9856 a b)) rfl
theorem p10043 : (c2669 a b) * TCGen.eval a b TCGen.b = (c3068 a b) := tc_inv a b (p10042 a b)
theorem p10044 : (c2648 a b) * TCGen.eval a b TCGen.a = (c3069 a b) := rfl
theorem p10046 : (c3069 a b) * TCGen.eval a b TCGen.b = (c3070 a b) := rfl
theorem p10048 : (c3070 a b) * TCGen.eval a b TCGen.a = (c3071 a b) := rfl
theorem p10050 : (c3071 a b) * TCGen.eval a b TCGen.a = (c2624 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p151 a b)) (p8491 a b)) (p147 a b)) (p822 a b)) (p8569 a b)) (p8705 a b)) (p10044 a b)) (p10046 a b)) (p10048 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p365 a b)) (p8524 a b)) (p1736 a b)) (p370 a b)) (p2131 a b)) (p8639 a b)) rfl
theorem p10051 : (c2624 a b) * TCGen.eval a b TCGen.A = (c3071 a b) := tc_inv a b (p10050 a b)
theorem p10052 : (c380 a b) * TCGen.eval a b TCGen.a = (c3072 a b) := rfl
theorem p10053 : (c3072 a b) * TCGen.eval a b TCGen.A = (c380 a b) := tc_inv a b (p10052 a b)
theorem p10054 : (c3072 a b) * TCGen.eval a b TCGen.a = (c3073 a b) := rfl
theorem p10055 : (c3073 a b) * TCGen.eval a b TCGen.A = (c3072 a b) := tc_inv a b (p10054 a b)
theorem p10056 : (c3073 a b) * TCGen.eval a b TCGen.B = (c3074 a b) := rfl
theorem p10057 : (c3074 a b) * TCGen.eval a b TCGen.b = (c3073 a b) := tc_inv a b (p10056 a b)
theorem p10058 : (c3074 a b) * TCGen.eval a b TCGen.a = (c3025 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p151 a b)) (p8491 a b)) (p147 a b)) (p486 a b)) (p490 a b)) (p544 a b)) (p8553 a b)) (p987 a b)) (p985 a b)) (p10052 a b)) (p10054 a b)) (p10056 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p4119 a b)) (p4121 a b)) (p9931 a b)) rfl
theorem p10059 : (c3025 a b) * TCGen.eval a b TCGen.A = (c3074 a b) := tc_inv a b (p10058 a b)
theorem p10060 : (c2812 a b) * TCGen.eval a b TCGen.B = (c3075 a b) := rfl
theorem p10061 : (c3075 a b) * TCGen.eval a b TCGen.b = (c2812 a b) := tc_inv a b (p10060 a b)
theorem p10062 : (c3075 a b) * TCGen.eval a b TCGen.A = (c3076 a b) := rfl
theorem p10063 : (c3076 a b) * TCGen.eval a b TCGen.a = (c3075 a b) := tc_inv a b (p10062 a b)
theorem p10064 : (c3076 a b) * TCGen.eval a b TCGen.a = (c572 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p151 a b)) (p8491 a b)) (p647 a b)) (p637 a b)) (p638 a b)) (p466 a b)) (p664 a b)) (p8700 a b)) (p8699 a b)) (p9272 a b)) (p10060 a b)) (p10062 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p151 a b)) (p8497 a b)) (p1666 a b)) rfl
theorem p10065 : (c3075 a b) = (c572 a b) := tc_col a b rfl (p10063 a b) (p10064 a b)
theorem p10066 : (c572 a b) = (c3075 a b) := tc_sym (p10065 a b)
theorem p10067 : (c3075 a b) = (c572 a b) := tc_sym (p10066 a b)
theorem p10068 : (c572 a b) = (c3075 a b) := tc_sym (p10067 a b)
theorem p10069 : (c572 a b) * TCGen.eval a b TCGen.A = (c3076 a b) := tc_cong a b (p10068 a b) (p10062 a b) rfl
theorem p10070 : (c3076 a b) * TCGen.eval a b TCGen.a = (c572 a b) := tc_inv a b (p10069 a b)
theorem p10071 : (c572 a b) = (c3075 a b) := tc_sym (p10067 a b)
theorem p10072 : (c572 a b) * TCGen.eval a b TCGen.b = (c2812 a b) := tc_cong a b (p10071 a b) (p10061 a b) rfl
theorem p10073 : (c2812 a b) * TCGen.eval a b TCGen.B = (c572 a b) := tc_inv a b (p10072 a b)
theorem p10074 : (c1628 a b) * TCGen.eval a b TCGen.a = (c3077 a b) := rfl
theorem p10075 : (c3077 a b) * TCGen.eval a b TCGen.A = (c1628 a b) := tc_inv a b (p10074 a b)
theorem p10076 : (c3077 a b) * TCGen.eval a b TCGen.b = (c3078 a b) := rfl
theorem p10078 : (c3078 a b) * TCGen.eval a b TCGen.a = (c3079 a b) := rfl
theorem p10080 : (c3079 a b) * TCGen.eval a b TCGen.B = (c3080 a b) := rfl
theorem p10082 : (c3080 a b) * TCGen.eval a b TCGen.a = (c3081 a b) := rfl
theorem p10084 : (c3081 a b) * TCGen.eval a b TCGen.b = (c3082 a b) := rfl
theorem p10085 : (c3082 a b) * TCGen.eval a b TCGen.B = (c3081 a b) := tc_inv a b (p10084 a b)
theorem p10086 : (c3082 a b) * TCGen.eval a b TCGen.a = (c3083 a b) := rfl
theorem p10087 : (c3083 a b) * TCGen.eval a b TCGen.A = (c3082 a b) := tc_inv a b (p10086 a b)
theorem p10088 : (c3083 a b) * TCGen.eval a b TCGen.B = (c3084 a b) := rfl
theorem p10089 : (c3084 a b) * TCGen.eval a b TCGen.b = (c3083 a b) := tc_inv a b (p10088 a b)
theorem p10090 : (c3084 a b) * TCGen.eval a b TCGen.a = (c3040 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p151 a b)) (p8497 a b)) (p5043 a b)) (p5041 a b)) (p10074 a b)) (p10076 a b)) (p10078 a b)) (p10080 a b)) (p10082 a b)) (p10084 a b)) (p10086 a b)) (p10088 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p4119 a b)) (p4121 a b)) (p9971 a b)) rfl
theorem p10091 : (c3040 a b) * TCGen.eval a b TCGen.A = (c3084 a b) := tc_inv a b (p10090 a b)
theorem p10092 : (c2812 a b) * TCGen.eval a b TCGen.a = (c3085 a b) := rfl
theorem p10094 : (c3085 a b) * TCGen.eval a b TCGen.b = (c3086 a b) := rfl
theorem p10096 : (c3086 a b) * TCGen.eval a b TCGen.A = (c3087 a b) := rfl
theorem p10098 : (c3087 a b) * TCGen.eval a b TCGen.b = (c3088 a b) := rfl
theorem p10099 : (c3088 a b) * TCGen.eval a b TCGen.B = (c3087 a b) := tc_inv a b (p10098 a b)
theorem p10100 : (c3088 a b) * TCGen.eval a b TCGen.a = (c3089 a b) := rfl
theorem p10101 : (c3089 a b) * TCGen.eval a b TCGen.A = (c3088 a b) := tc_inv a b (p10100 a b)
theorem p10102 : (c3089 a b) * TCGen.eval a b TCGen.b = (c3090 a b) := rfl
theorem p10103 : (c3090 a b) * TCGen.eval a b TCGen.B = (c3089 a b) := tc_inv a b (p10102 a b)
theorem p10104 : (c3090 a b) * TCGen.eval a b TCGen.A = (c3091 a b) := rfl
theorem p10105 : (c3091 a b) * TCGen.eval a b TCGen.a = (c3090 a b) := tc_inv a b (p10104 a b)
theorem p10106 : (c3091 a b) * TCGen.eval a b TCGen.b = (c2624 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p151 a b)) (p8497 a b)) (p1666 a b)) (p10072 a b)) (p10092 a b)) (p10094 a b)) (p10096 a b)) (p10098 a b)) (p10100 a b)) (p10102 a b)) (p10104 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p365 a b)) (p367 a b)) (p2131 a b)) (p8639 a b)) rfl
theorem p10107 : (c2624 a b) * TCGen.eval a b TCGen.B = (c3091 a b) := tc_inv a b (p10106 a b)
theorem p10108 : (c571 a b) * TCGen.eval a b TCGen.a = (c3092 a b) := rfl
theorem p10109 : (c3092 a b) * TCGen.eval a b TCGen.A = (c571 a b) := tc_inv a b (p10108 a b)
theorem p10110 : (c3092 a b) * TCGen.eval a b TCGen.b = (c3093 a b) := rfl
theorem p10111 : (c3093 a b) * TCGen.eval a b TCGen.B = (c3092 a b) := tc_inv a b (p10110 a b)
theorem p10112 : (c3093 a b) * TCGen.eval a b TCGen.A = (c3094 a b) := rfl
theorem p10113 : (c3094 a b) * TCGen.eval a b TCGen.a = (c3093 a b) := tc_inv a b (p10112 a b)
theorem p10114 : (c3094 a b) * TCGen.eval a b TCGen.B = (c3095 a b) := rfl
theorem p10115 : (c3095 a b) * TCGen.eval a b TCGen.b = (c3094 a b) := tc_inv a b (p10114 a b)
theorem p10116 : (c3095 a b) * TCGen.eval a b TCGen.a = (c3096 a b) := rfl
theorem p10117 : (c3096 a b) * TCGen.eval a b TCGen.A = (c3095 a b) := tc_inv a b (p10116 a b)
theorem p10118 : (c3096 a b) * TCGen.eval a b TCGen.b = (c3097 a b) := rfl
theorem p10119 : (c3097 a b) * TCGen.eval a b TCGen.B = (c3096 a b) := tc_inv a b (p10118 a b)
theorem p10120 : (c3097 a b) * TCGen.eval a b TCGen.A = (c3098 a b) := rfl
theorem p10121 : (c3098 a b) * TCGen.eval a b TCGen.a = (c3097 a b) := tc_inv a b (p10120 a b)
theorem p10122 : (c3098 a b) * TCGen.eval a b TCGen.B = (c3099 a b) := rfl
theorem p10123 : (c3099 a b) * TCGen.eval a b TCGen.b = (c3098 a b) := tc_inv a b (p10122 a b)
theorem p10124 : (c3099 a b) * TCGen.eval a b TCGen.a = (c3031 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p151 a b)) (p8497 a b)) (p1666 a b)) (p1664 a b)) (p10108 a b)) (p10110 a b)) (p10112 a b)) (p10114 a b)) (p10116 a b)) (p10118 a b)) (p10120 a b)) (p10122 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p4119 a b)) (p8575 a b)) (p9951 a b)) rfl
theorem p10125 : (c3031 a b) * TCGen.eval a b TCGen.A = (c3099 a b) := tc_inv a b (p10124 a b)
theorem p10126 : (c1156 a b) * TCGen.eval a b TCGen.b = (c3100 a b) := rfl
theorem p10127 : (c3100 a b) * TCGen.eval a b TCGen.B = (c1156 a b) := tc_inv a b (p10126 a b)
theorem p10128 : (c3100 a b) * TCGen.eval a b TCGen.b = (c3101 a b) := rfl
theorem p10129 : (c3101 a b) * TCGen.eval a b TCGen.B = (c3100 a b) := tc_inv a b (p10128 a b)
theorem p10130 : (c3101 a b) * TCGen.eval a b TCGen.a = (c3102 a b) := rfl
theorem p10132 : (c3102 a b) * TCGen.eval a b TCGen.b = (c3103 a b) := rfl
theorem p10134 : (c3103 a b) * TCGen.eval a b TCGen.b = (c3040 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p151 a b)) (p8497 a b)) (p1027 a b)) (p8516 a b)) (p155 a b)) (p8550 a b)) (p10126 a b)) (p10128 a b)) (p10130 a b)) (p10132 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p365 a b)) (p9850 a b)) (p8624 a b)) (p4121 a b)) (p9971 a b)) rfl
theorem p10135 : (c3040 a b) * TCGen.eval a b TCGen.B = (c3103 a b) := tc_inv a b (p10134 a b)
theorem p10136 : (c1628 a b) * TCGen.eval a b TCGen.B = (c3104 a b) := rfl
theorem p10137 : (c3104 a b) * TCGen.eval a b TCGen.b = (c1628 a b) := tc_inv a b (p10136 a b)
theorem p10138 : (c3104 a b) * TCGen.eval a b TCGen.B = (c3014 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p151 a b)) (p153 a b)) (p8515 a b)) (p1026 a b)) (p5043 a b)) (p5041 a b)) (p10136 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c60 a b)) (p4119 a b)) (p8623 a b)) (p9849 a b)) (p8524 a b)) (p1840 a b)) (p4583 a b)) (p2160 a b)) (p9903 a b)) rfl
theorem p10139 : (c3014 a b) * TCGen.eval a b TCGen.b = (c3104 a b) := tc_inv a b (p10138 a b)
theorem p10140 : (c1247 a b) * TCGen.eval a b TCGen.B = (c3105 a b) := rfl
theorem p10141 : (c3105 a b) * TCGen.eval a b TCGen.b = (c1247 a b) := tc_inv a b (p10140 a b)
theorem p10143 : (c1377 a b) * TCGen.eval a b TCGen.b = (c3106 a b) := rfl
theorem p10144 : (c3106 a b) * TCGen.eval a b TCGen.B = (c1377 a b) := tc_inv a b (p10143 a b)
theorem p10146 : (c2648 a b) * TCGen.eval a b TCGen.b = (c3107 a b) := rfl
theorem p10147 : (c3107 a b) * TCGen.eval a b TCGen.B = (c2648 a b) := tc_inv a b (p10146 a b)
theorem p10148 : (c3107 a b) * TCGen.eval a b TCGen.a = (c2506 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c61 a b)) (p8491 a b)) (p147 a b)) (p822 a b)) (p8569 a b)) (p8705 a b)) (p10146 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c61 a b)) (p153 a b)) (p8512 a b)) (p160 a b)) (p1256 a b)) (p8198 a b)) rfl
theorem p10149 : (c2506 a b) * TCGen.eval a b TCGen.A = (c3107 a b) := tc_inv a b (p10148 a b)
theorem p10150 : (c1368 a b) * TCGen.eval a b TCGen.a = (c3108 a b) := rfl
theorem p10151 : (c3108 a b) * TCGen.eval a b TCGen.A = (c1368 a b) := tc_inv a b (p10150 a b)
theorem p10152 : (c3108 a b) * TCGen.eval a b TCGen.B = (c3076 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c61 a b)) (p8491 a b)) (p147 a b)) (p486 a b)) (p490 a b)) (p544 a b)) (p4101 a b)) (p4103 a b)) (p10150 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c61 a b)) (p8497 a b)) (p1666 a b)) (p10069 a b)) rfl
theorem p10153 : (c3076 a b) * TCGen.eval a b TCGen.b = (c3108 a b) := tc_inv a b (p10152 a b)
theorem p10154 : (c2603 a b) * TCGen.eval a b TCGen.a = (c3109 a b) := rfl
theorem p10155 : (c3109 a b) * TCGen.eval a b TCGen.A = (c2603 a b) := tc_inv a b (p10154 a b)
theorem p10156 : (c3109 a b) * TCGen.eval a b TCGen.b = (c3110 a b) := rfl
theorem p10157 : (c3110 a b) * TCGen.eval a b TCGen.B = (c3109 a b) := tc_inv a b (p10156 a b)
theorem p10158 : (c3110 a b) * TCGen.eval a b TCGen.a = (c3111 a b) := rfl
theorem p10159 : (c3111 a b) * TCGen.eval a b TCGen.A = (c3110 a b) := tc_inv a b (p10158 a b)
theorem p10160 : (c3111 a b) * TCGen.eval a b TCGen.a = (c1246 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c61 a b)) (p8491 a b)) (p147 a b)) (p149 a b)) (p4119 a b)) (p8575 a b)) (p8577 a b)) (p10154 a b)) (p10156 a b)) (p10158 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c61 a b)) (p153 a b)) (p8512 a b)) (p160 a b)) (p158 a b)) (p8534 a b)) (p3729 a b)) rfl
theorem p10161 : (c1246 a b) * TCGen.eval a b TCGen.A = (c3111 a b) := tc_inv a b (p10160 a b)
theorem p10162 : (c702 a b) * TCGen.eval a b TCGen.a = (c3112 a b) := rfl
theorem p10163 : (c3112 a b) * TCGen.eval a b TCGen.A = (c702 a b) := tc_inv a b (p10162 a b)
theorem p10164 : (c3112 a b) * TCGen.eval a b TCGen.a = (c3113 a b) := rfl
theorem p10165 : (c3113 a b) * TCGen.eval a b TCGen.A = (c3112 a b) := tc_inv a b (p10164 a b)
theorem p10166 : (c3113 a b) * TCGen.eval a b TCGen.B = (c3114 a b) := rfl
theorem p10167 : (c3114 a b) * TCGen.eval a b TCGen.b = (c3113 a b) := tc_inv a b (p10166 a b)
theorem p10168 : (c3114 a b) * TCGen.eval a b TCGen.a = (c3076 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c61 a b)) (p8491 a b)) (p147 a b)) (p149 a b)) (p365 a b)) (p367 a b)) (p369 a b)) (p1735 a b)) (p2093 a b)) (p2095 a b)) (p10162 a b)) (p10164 a b)) (p10166 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c61 a b)) (p8497 a b)) (p1666 a b)) (p10069 a b)) rfl
theorem p10169 : (c3076 a b) * TCGen.eval a b TCGen.A = (c3114 a b) := tc_inv a b (p10168 a b)
theorem p10170 : (c2601 a b) * TCGen.eval a b TCGen.A = (c3115 a b) := rfl
theorem p10171 : (c3115 a b) * TCGen.eval a b TCGen.a = (c2601 a b) := tc_inv a b (p10170 a b)
theorem p10173 : (c1381 a b) * TCGen.eval a b TCGen.a = (c3116 a b) := rfl
theorem p10174 : (c3116 a b) * TCGen.eval a b TCGen.A = (c1381 a b) := tc_inv a b (p10173 a b)
theorem p10175 : (c3116 a b) * TCGen.eval a b TCGen.b = (c3117 a b) := rfl
theorem p10177 : (c3117 a b) * TCGen.eval a b TCGen.b = (c3118 a b) := rfl
theorem p10179 : (c3118 a b) * TCGen.eval a b TCGen.a = (c3119 a b) := rfl
theorem p10181 : (c3119 a b) * TCGen.eval a b TCGen.a = (c3120 a b) := rfl
theorem p10182 : (c3120 a b) * TCGen.eval a b TCGen.A = (c3119 a b) := tc_inv a b (p10181 a b)
theorem p10183 : (c3120 a b) * TCGen.eval a b TCGen.b = (c3121 a b) := rfl
theorem p10184 : (c3121 a b) * TCGen.eval a b TCGen.B = (c3120 a b) := tc_inv a b (p10183 a b)
theorem p10185 : (c3121 a b) * TCGen.eval a b TCGen.b = (c3122 a b) := rfl
theorem p10186 : (c3122 a b) * TCGen.eval a b TCGen.B = (c3121 a b) := tc_inv a b (p10185 a b)
theorem p10187 : (c3122 a b) * TCGen.eval a b TCGen.a = (c2513 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c61 a b)) (p8491 a b)) (p147 a b)) (p822 a b)) (p824 a b)) (p4133 a b)) (p10173 a b)) (p10175 a b)) (p10177 a b)) (p10179 a b)) (p10181 a b)) (p10183 a b)) (p10185 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c61 a b)) (p153 a b)) (p8515 a b)) (p8216 a b)) rfl
theorem p10188 : (c2513 a b) * TCGen.eval a b TCGen.A = (c3122 a b) := tc_inv a b (p10187 a b)
theorem p10189 : (c3116 a b) * TCGen.eval a b TCGen.B = (c3123 a b) := rfl
theorem p10191 : (c3123 a b) * TCGen.eval a b TCGen.B = (c3124 a b) := rfl
theorem p10193 : (c3124 a b) * TCGen.eval a b TCGen.a = (c3125 a b) := rfl
theorem p10195 : (c3125 a b) * TCGen.eval a b TCGen.a = (c3126 a b) := rfl
theorem p10196 : (c3126 a b) * TCGen.eval a b TCGen.A = (c3125 a b) := tc_inv a b (p10195 a b)
theorem p10197 : (c3126 a b) * TCGen.eval a b TCGen.B = (c3127 a b) := rfl
theorem p10198 : (c3127 a b) * TCGen.eval a b TCGen.b = (c3126 a b) := tc_inv a b (p10197 a b)
theorem p10199 : (c3127 a b) * TCGen.eval a b TCGen.B = (c3122 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c61 a b)) (p8491 a b)) (p147 a b)) (p486 a b)) (p4022 a b)) (p4133 a b)) (p10173 a b)) (p10189 a b)) (p10191 a b)) (p10193 a b)) (p10195 a b)) (p10197 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c61 a b)) (p8497 a b)) (p1027 a b)) (p8216 a b)) (p10188 a b)) rfl
theorem p10200 : (c3122 a b) * TCGen.eval a b TCGen.b = (c3127 a b) := tc_inv a b (p10199 a b)
theorem p10201 : (c250 a b) * TCGen.eval a b TCGen.b = (c3128 a b) := rfl
theorem p10202 : (c3128 a b) * TCGen.eval a b TCGen.B = (c250 a b) := tc_inv a b (p10201 a b)
theorem p10203 : (c3128 a b) * TCGen.eval a b TCGen.a = (c3129 a b) := rfl
theorem p10205 : (c3129 a b) * TCGen.eval a b TCGen.b = (c3130 a b) := rfl
theorem p10207 : (c3130 a b) * TCGen.eval a b TCGen.b = (c571 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c61 a b)) (p8491 a b)) (p124 a b)) (p126 a b)) (p464 a b)) (p466 a b)) (p654 a b)) (p656 a b)) (p10201 a b)) (p10203 a b)) (p10205 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c61 a b)) (p153 a b)) (p8515 a b)) (p1026 a b)) (p1666 a b)) (p1664 a b)) rfl
theorem p10208 : (c571 a b) * TCGen.eval a b TCGen.B = (c3130 a b) := tc_inv a b (p10207 a b)
theorem p10209 : (c1157 a b) * TCGen.eval a b TCGen.b = (c3131 a b) := rfl
theorem p10210 : (c3131 a b) * TCGen.eval a b TCGen.B = (c1157 a b) := tc_inv a b (p10209 a b)
theorem p10211 : (c3131 a b) * TCGen.eval a b TCGen.a = (c2655 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p155 a b)) (p8550 a b)) (p3411 a b)) (p10209 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p8515 a b)) (p8216 a b)) (p8813 a b)) rfl
theorem p10212 : (c2655 a b) * TCGen.eval a b TCGen.A = (c3131 a b) := tc_inv a b (p10211 a b)
theorem p10213 : (c1944 a b) * TCGen.eval a b TCGen.b = (c3132 a b) := rfl
theorem p10215 : (c3132 a b) * TCGen.eval a b TCGen.a = (c3133 a b) := rfl
theorem p10216 : (c3133 a b) * TCGen.eval a b TCGen.A = (c3132 a b) := tc_inv a b (p10215 a b)
theorem p10217 : (c3133 a b) * TCGen.eval a b TCGen.a = (c3121 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p155 a b)) (p157 a b)) (p1207 a b)) (p1244 a b)) (p8567 a b)) (p10213 a b)) (p10215 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p8515 a b)) (p8216 a b)) (p10188 a b)) (p10186 a b)) rfl
theorem p10218 : (c3121 a b) * TCGen.eval a b TCGen.A = (c3133 a b) := tc_inv a b (p10217 a b)
theorem p10219 : (c3100 a b) * TCGen.eval a b TCGen.A = (c3134 a b) := rfl
theorem p10220 : (c3134 a b) * TCGen.eval a b TCGen.a = (c3100 a b) := tc_inv a b (p10219 a b)
theorem p10221 : (c3134 a b) * TCGen.eval a b TCGen.a = (c3105 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p155 a b)) (p8550 a b)) (p8546 a b)) (p8547 a b)) (p10126 a b)) (p10219 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p155 a b)) (p8534 a b)) (p3729 a b)) (p3728 a b)) (p10140 a b)) rfl
theorem p10222 : (c3100 a b) = (c3105 a b) := tc_col a b rfl (p10220 a b) (p10221 a b)
theorem p10223 : (c3105 a b) = (c3100 a b) := tc_sym (p10222 a b)
theorem p10224 : (c3100 a b) = (c3105 a b) := tc_sym (p10223 a b)
theorem p10225 : (c3101 a b) = (c1247 a b) := tc_col a b (p10224 a b) (p10128 a b) (p10141 a b)
theorem p10226 : (c1247 a b) = (c3101 a b) := tc_sym (p10225 a b)
theorem p10227 : (c3101 a b) = (c1247 a b) := tc_sym (p10226 a b)
theorem p10228 : (c1247 a b) = (c3101 a b) := tc_sym (p10227 a b)
theorem p10229 : (c1377 a b) = (c3102 a b) := tc_col a b (p10228 a b) (p9938 a b) (p10130 a b)
theorem p10230 : (c3102 a b) = (c1377 a b) := tc_sym (p10229 a b)
theorem p10231 : (c1247 a b) = (c3101 a b) := tc_sym (p10227 a b)
theorem p10232 : (c1247 a b) * TCGen.eval a b TCGen.B = (c3100 a b) := tc_cong a b (p10231 a b) (p10129 a b) rfl
theorem p10233 : (c3100 a b) * TCGen.eval a b TCGen.b = (c1247 a b) := tc_inv a b (p10232 a b)
theorem p10234 : (c1377 a b) = (c3102 a b) := tc_sym (p10230 a b)
theorem p10235 : (c3106 a b) = (c3103 a b) := tc_col a b (p10234 a b) (p10143 a b) (p10132 a b)
theorem p10236 : (c3103 a b) = (c3106 a b) := tc_sym (p10235 a b)
theorem p10237 : (c3106 a b) = (c3103 a b) := tc_sym (p10236 a b)
theorem p10238 : (c3103 a b) = (c3106 a b) := tc_sym (p10237 a b)
theorem p10239 : (c3103 a b) * TCGen.eval a b TCGen.B = (c1377 a b) := tc_cong a b (p10238 a b) (p10144 a b) rfl
theorem p10240 : (c1377 a b) * TCGen.eval a b TCGen.b = (c3103 a b) := tc_inv a b (p10239 a b)
theorem p10241 : (c3100 a b) * TCGen.eval a b TCGen.a = (c3135 a b) := rfl
theorem p10242 : (c3135 a b) * TCGen.eval a b TCGen.A = (c3100 a b) := tc_inv a b (p10241 a b)
theorem p10243 : (c3135 a b) * TCGen.eval a b TCGen.b = (c3136 a b) := rfl
theorem p10244 : (c3136 a b) * TCGen.eval a b TCGen.B = (c3135 a b) := tc_inv a b (p10243 a b)
theorem p10245 : (c3136 a b) * TCGen.eval a b TCGen.b = (c3137 a b) := rfl
theorem p10246 : (c3137 a b) * TCGen.eval a b TCGen.B = (c3136 a b) := tc_inv a b (p10245 a b)
theorem p10247 : (c3137 a b) * TCGen.eval a b TCGen.a = (c3130 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p155 a b)) (p8550 a b)) (p10126 a b)) (p10241 a b)) (p10243 a b)) (p10245 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p8515 a b)) (p1026 a b)) (p1666 a b)) (p1664 a b)) (p10208 a b)) rfl
theorem p10248 : (c3130 a b) * TCGen.eval a b TCGen.A = (c3137 a b) := tc_inv a b (p10247 a b)
theorem p10249 : (c3135 a b) * TCGen.eval a b TCGen.B = (c3138 a b) := rfl
theorem p10250 : (c3138 a b) * TCGen.eval a b TCGen.b = (c3135 a b) := tc_inv a b (p10249 a b)
theorem p10251 : (c3138 a b) * TCGen.eval a b TCGen.B = (c3139 a b) := rfl
theorem p10252 : (c3139 a b) * TCGen.eval a b TCGen.b = (c3138 a b) := tc_inv a b (p10251 a b)
theorem p10253 : (c3139 a b) * TCGen.eval a b TCGen.a = (c2813 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p155 a b)) (p8534 a b)) (p10232 a b)) (p10241 a b)) (p10249 a b)) (p10251 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p154 a b)) (p8497 a b)) (p1666 a b)) (p10072 a b)) (p9274 a b)) rfl
theorem p10254 : (c2813 a b) * TCGen.eval a b TCGen.A = (c3139 a b) := tc_inv a b (p10253 a b)
theorem p10255 : (c1167 a b) * TCGen.eval a b TCGen.a = (c3140 a b) := rfl
theorem p10256 : (c3140 a b) * TCGen.eval a b TCGen.A = (c1167 a b) := tc_inv a b (p10255 a b)
theorem p10257 : (c3140 a b) * TCGen.eval a b TCGen.b = (c3141 a b) := rfl
theorem p10259 : (c3141 a b) * TCGen.eval a b TCGen.a = (c3142 a b) := rfl
theorem p10261 : (c3142 a b) * TCGen.eval a b TCGen.a = (c3143 a b) := rfl
theorem p10263 : (c3143 a b) * TCGen.eval a b TCGen.a = (c3144 a b) := rfl
theorem p10264 : (c3144 a b) * TCGen.eval a b TCGen.A = (c3143 a b) := tc_inv a b (p10263 a b)
theorem p10265 : (c3144 a b) * TCGen.eval a b TCGen.b = (c3145 a b) := rfl
theorem p10266 : (c3145 a b) * TCGen.eval a b TCGen.B = (c3144 a b) := tc_inv a b (p10265 a b)
theorem p10267 : (c3145 a b) * TCGen.eval a b TCGen.a = (c3122 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p155 a b)) (p157 a b)) (p159 a b)) (p1123 a b)) (p1132 a b)) (p3439 a b)) (p10255 a b)) (p10257 a b)) (p10259 a b)) (p10261 a b)) (p10263 a b)) (p10265 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p8515 a b)) (p8216 a b)) (p10188 a b)) rfl
theorem p10268 : (c3122 a b) * TCGen.eval a b TCGen.A = (c3145 a b) := tc_inv a b (p10267 a b)
theorem p10269 : (c457 a b) * TCGen.eval a b TCGen.a = (c1245 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p155 a b)) (p157 a b)) (p1207 a b)) (p1205 a b)) (p1204 a b)) (p1244 a b)) (p1246 a b)) (p1248 a b)) (p1249 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p155 a b)) (p8534 a b)) (p3729 a b)) (p10161 a b)) (p10160 a b)) (p3727 a b)) rfl
theorem p10270 : (c1245 a b) * TCGen.eval a b TCGen.A = (c457 a b) := tc_inv a b (p10269 a b)
theorem p10271 : (c2517 a b) * TCGen.eval a b TCGen.a = (c3146 a b) := rfl
theorem p10273 : (c3146 a b) * TCGen.eval a b TCGen.a = (c3147 a b) := rfl
theorem p10274 : (c3147 a b) * TCGen.eval a b TCGen.A = (c3146 a b) := tc_inv a b (p10273 a b)
theorem p10275 : (c3147 a b) * TCGen.eval a b TCGen.b = (c3148 a b) := rfl
theorem p10276 : (c3148 a b) * TCGen.eval a b TCGen.B = (c3147 a b) := tc_inv a b (p10275 a b)
theorem p10277 : (c3148 a b) * TCGen.eval a b TCGen.b = (c3149 a b) := rfl
theorem p10278 : (c3149 a b) * TCGen.eval a b TCGen.B = (c3148 a b) := tc_inv a b (p10277 a b)
theorem p10279 : (c3149 a b) * TCGen.eval a b TCGen.a = (c3150 a b) := rfl
theorem p10280 : (c3150 a b) * TCGen.eval a b TCGen.A = (c3149 a b) := tc_inv a b (p10279 a b)
theorem p10281 : (c3150 a b) * TCGen.eval a b TCGen.a = (c3151 a b) := rfl
theorem p10282 : (c3151 a b) * TCGen.eval a b TCGen.A = (c3150 a b) := tc_inv a b (p10281 a b)
theorem p10283 : (c3151 a b) * TCGen.eval a b TCGen.b = (c3152 a b) := rfl
theorem p10284 : (c3152 a b) * TCGen.eval a b TCGen.B = (c3151 a b) := tc_inv a b (p10283 a b)
theorem p10285 : (c3152 a b) * TCGen.eval a b TCGen.b = (c3076 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p155 a b)) (p157 a b)) (p1207 a b)) (p8225 a b)) (p10271 a b)) (p10273 a b)) (p10275 a b)) (p10277 a b)) (p10279 a b)) (p10281 a b)) (p10283 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p8515 a b)) (p1026 a b)) (p1666 a b)) (p10069 a b)) rfl
theorem p10286 : (c3076 a b) * TCGen.eval a b TCGen.B = (c3152 a b) := tc_inv a b (p10285 a b)
theorem p10287 : (c462 a b) * TCGen.eval a b TCGen.B = (c3153 a b) := rfl
theorem p10288 : (c3153 a b) * TCGen.eval a b TCGen.b = (c462 a b) := tc_inv a b (p10287 a b)
theorem p10289 : (c3153 a b) * TCGen.eval a b TCGen.A = (c3154 a b) := rfl
theorem p10290 : (c3154 a b) * TCGen.eval a b TCGen.a = (c3153 a b) := tc_inv a b (p10289 a b)
theorem p10291 : (c3153 a b) * TCGen.eval a b TCGen.a = (c3155 a b) := rfl
theorem p10293 : (c3155 a b) * TCGen.eval a b TCGen.B = (c2484 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p155 a b)) (p157 a b)) (p1256 a b)) (p8198 a b)) (p8197 a b)) (p1258 a b)) (p10287 a b)) (p10289 a b)) (p10290 a b)) (p10291 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p155 a b)) (p8550 a b)) (p8546 a b)) (p8142 a b)) (p8141 a b)) rfl
theorem p10294 : (c2484 a b) * TCGen.eval a b TCGen.b = (c3155 a b) := tc_inv a b (p10293 a b)
theorem p10295 : (c2516 a b) * TCGen.eval a b TCGen.a = (c3156 a b) := rfl
theorem p10296 : (c3156 a b) * TCGen.eval a b TCGen.A = (c2516 a b) := tc_inv a b (p10295 a b)
theorem p10297 : (c3156 a b) * TCGen.eval a b TCGen.a = (c3157 a b) := rfl
theorem p10299 : (c3157 a b) * TCGen.eval a b TCGen.B = (c3158 a b) := rfl
theorem p10301 : (c3158 a b) * TCGen.eval a b TCGen.B = (c3159 a b) := rfl
theorem p10302 : (c3159 a b) * TCGen.eval a b TCGen.b = (c3158 a b) := tc_inv a b (p10301 a b)
theorem p10303 : (c3159 a b) * TCGen.eval a b TCGen.a = (c3160 a b) := rfl
theorem p10304 : (c3160 a b) * TCGen.eval a b TCGen.A = (c3159 a b) := tc_inv a b (p10303 a b)
theorem p10305 : (c3160 a b) * TCGen.eval a b TCGen.a = (c3161 a b) := rfl
theorem p10306 : (c3161 a b) * TCGen.eval a b TCGen.A = (c3160 a b) := tc_inv a b (p10305 a b)
theorem p10307 : (c3161 a b) * TCGen.eval a b TCGen.B = (c3108 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p155 a b)) (p157 a b)) (p1256 a b)) (p8224 a b)) (p10295 a b)) (p10297 a b)) (p10299 a b)) (p10301 a b)) (p10303 a b)) (p10305 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p154 a b)) (p8497 a b)) (p1666 a b)) (p10069 a b)) (p10153 a b)) rfl
theorem p10308 : (c3108 a b) * TCGen.eval a b TCGen.b = (c3161 a b) := tc_inv a b (p10307 a b)
theorem p10309 : (c1157 a b) * TCGen.eval a b TCGen.B = (c3162 a b) := rfl
theorem p10310 : (c3162 a b) * TCGen.eval a b TCGen.b = (c1157 a b) := tc_inv a b (p10309 a b)
theorem p10311 : (c3162 a b) * TCGen.eval a b TCGen.a = (c3163 a b) := rfl
theorem p10312 : (c3163 a b) * TCGen.eval a b TCGen.A = (c3162 a b) := tc_inv a b (p10311 a b)
theorem p10313 : (c3163 a b) * TCGen.eval a b TCGen.b = (c3164 a b) := rfl
theorem p10314 : (c3164 a b) * TCGen.eval a b TCGen.B = (c3163 a b) := tc_inv a b (p10313 a b)
theorem p10315 : (c3164 a b) * TCGen.eval a b TCGen.a = (c3165 a b) := rfl
theorem p10316 : (c3165 a b) * TCGen.eval a b TCGen.A = (c3164 a b) := tc_inv a b (p10315 a b)
theorem p10317 : (c3165 a b) * TCGen.eval a b TCGen.B = (c3166 a b) := rfl
theorem p10318 : (c3166 a b) * TCGen.eval a b TCGen.b = (c3165 a b) := tc_inv a b (p10317 a b)
theorem p10319 : (c3166 a b) * TCGen.eval a b TCGen.a = (c3167 a b) := rfl
theorem p10320 : (c3167 a b) * TCGen.eval a b TCGen.A = (c3166 a b) := tc_inv a b (p10319 a b)
theorem p10321 : (c3167 a b) * TCGen.eval a b TCGen.b = (c609 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p155 a b)) (p8550 a b)) (p3411 a b)) (p10309 a b)) (p10311 a b)) (p10313 a b)) (p10315 a b)) (p10317 a b)) (p10319 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p154 a b)) (p152 a b)) (p365 a b)) (p8524 a b)) (p1840 a b)) (p1842 a b)) rfl
theorem p10322 : (c609 a b) * TCGen.eval a b TCGen.B = (c3167 a b) := tc_inv a b (p10321 a b)
theorem p10323 : (c3155 a b) * TCGen.eval a b TCGen.a = (c3168 a b) := rfl
theorem p10325 : (c3168 a b) * TCGen.eval a b TCGen.b = (c3169 a b) := rfl
theorem p10327 : (c3169 a b) * TCGen.eval a b TCGen.A = (c3170 a b) := rfl
theorem p10328 : (c3170 a b) * TCGen.eval a b TCGen.a = (c3169 a b) := tc_inv a b (p10327 a b)
theorem p10329 : (c3170 a b) * TCGen.eval a b TCGen.b = (c3171 a b) := rfl
theorem p10330 : (c3171 a b) * TCGen.eval a b TCGen.B = (c3170 a b) := tc_inv a b (p10329 a b)
theorem p10331 : (c3171 a b) * TCGen.eval a b TCGen.a = (c3172 a b) := rfl
theorem p10332 : (c3172 a b) * TCGen.eval a b TCGen.A = (c3171 a b) := tc_inv a b (p10331 a b)
theorem p10333 : (c3172 a b) * TCGen.eval a b TCGen.b = (c3173 a b) := rfl
theorem p10334 : (c3173 a b) * TCGen.eval a b TCGen.B = (c3172 a b) := tc_inv a b (p10333 a b)
theorem p10335 : (c3173 a b) * TCGen.eval a b TCGen.A = (c3174 a b) := rfl
theorem p10336 : (c3174 a b) * TCGen.eval a b TCGen.a = (c3173 a b) := tc_inv a b (p10335 a b)
theorem p10337 : (c3174 a b) * TCGen.eval a b TCGen.b = (c3175 a b) := rfl
theorem p10338 : (c3175 a b) * TCGen.eval a b TCGen.B = (c3174 a b) := tc_inv a b (p10337 a b)
theorem p10339 : (c3175 a b) * TCGen.eval a b TCGen.a = (c3065 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p155 a b)) (p8550 a b)) (p8546 a b)) (p10294 a b)) (p10323 a b)) (p10325 a b)) (p10327 a b)) (p10329 a b)) (p10331 a b)) (p10333 a b)) (p10335 a b)) (p10337 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p8515 a b)) (p1226 a b)) (p10034 a b)) rfl
theorem p10340 : (c3065 a b) * TCGen.eval a b TCGen.A = (c3175 a b) := tc_inv a b (p10339 a b)
theorem p10341 : (c2484 a b) * TCGen.eval a b TCGen.B = (c3176 a b) := rfl
theorem p10343 : (c3176 a b) * TCGen.eval a b TCGen.a = (c3177 a b) := rfl
theorem p10345 : (c3177 a b) * TCGen.eval a b TCGen.b = (c3178 a b) := rfl
theorem p10347 : (c3178 a b) * TCGen.eval a b TCGen.A = (c3179 a b) := rfl
theorem p10349 : (c3179 a b) * TCGen.eval a b TCGen.B = (c3180 a b) := rfl
theorem p10350 : (c3180 a b) * TCGen.eval a b TCGen.b = (c3179 a b) := tc_inv a b (p10349 a b)
theorem p10351 : (c3180 a b) * TCGen.eval a b TCGen.a = (c3181 a b) := rfl
theorem p10352 : (c3181 a b) * TCGen.eval a b TCGen.A = (c3180 a b) := tc_inv a b (p10351 a b)
theorem p10353 : (c3181 a b) * TCGen.eval a b TCGen.b = (c2688 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p155 a b)) (p8550 a b)) (p8546 a b)) (p10341 a b)) (p10343 a b)) (p10345 a b)) (p10347 a b)) (p10349 a b)) (p10351 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p154 a b)) (p8491 a b)) (p647 a b)) (p637 a b)) (p896 a b)) (p8911 a b)) rfl
theorem p10354 : (c2688 a b) * TCGen.eval a b TCGen.B = (c3181 a b) := tc_inv a b (p10353 a b)
theorem p10355 : (c3162 a b) * TCGen.eval a b TCGen.B = (c3182 a b) := rfl
theorem p10356 : (c3182 a b) * TCGen.eval a b TCGen.b = (c3162 a b) := tc_inv a b (p10355 a b)
theorem p10357 : (c3182 a b) * TCGen.eval a b TCGen.B = (c3131 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p155 a b)) (p8534 a b)) (p10232 a b)) (p10127 a b)) (p3411 a b)) (p10309 a b)) (p10355 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c62 a b)) (p154 a b)) (p8497 a b)) (p1027 a b)) (p8216 a b)) (p8822 a b)) (p5607 a b)) (p8810 a b)) (p10212 a b)) rfl
theorem p10358 : (c3131 a b) * TCGen.eval a b TCGen.b = (c3182 a b) := tc_inv a b (p10357 a b)
theorem p10359 : (c2655 a b) * TCGen.eval a b TCGen.a = (c3183 a b) := rfl
theorem p10360 : (c3183 a b) * TCGen.eval a b TCGen.A = (c2655 a b) := tc_inv a b (p10359 a b)
theorem p10362 : (c1168 a b) * TCGen.eval a b TCGen.a = (c3184 a b) := rfl
theorem p10363 : (c3184 a b) * TCGen.eval a b TCGen.A = (c1168 a b) := tc_inv a b (p10362 a b)
theorem p10364 : (c3184 a b) * TCGen.eval a b TCGen.a = (c3185 a b) := rfl
theorem p10365 : (c3185 a b) * TCGen.eval a b TCGen.A = (c3184 a b) := tc_inv a b (p10364 a b)
theorem p10366 : (c3185 a b) * TCGen.eval a b TCGen.b = (c3111 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p157 a b)) (p159 a b)) (p1123 a b)) (p1132 a b)) (p3439 a b)) (p3441 a b)) (p10362 a b)) (p10364 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p8534 a b)) (p3729 a b)) (p10161 a b)) rfl
theorem p10367 : (c3111 a b) * TCGen.eval a b TCGen.B = (c3185 a b) := tc_inv a b (p10366 a b)
theorem p10368 : (c2517 a b) * TCGen.eval a b TCGen.A = (c3186 a b) := rfl
theorem p10369 : (c3186 a b) * TCGen.eval a b TCGen.a = (c2517 a b) := tc_inv a b (p10368 a b)
theorem p10370 : (c3186 a b) * TCGen.eval a b TCGen.a = (c2516 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p157 a b)) (p1207 a b)) (p1205 a b)) (p1204 a b)) (p8225 a b)) (p10368 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p157 a b)) (p1256 a b)) (p8198 a b)) (p8197 a b)) (p8224 a b)) rfl
theorem p10371 : (c2517 a b) = (c2516 a b) := tc_col a b rfl (p10369 a b) (p10370 a b)
theorem p10372 : (c2516 a b) = (c2517 a b) := tc_sym (p10371 a b)
theorem p10373 : (c2517 a b) = (c2516 a b) := tc_sym (p10372 a b)
theorem p10374 : (c2516 a b) = (c2517 a b) := tc_sym (p10373 a b)
theorem p10375 : (c3156 a b) = (c3146 a b) := tc_col a b (p10374 a b) (p10295 a b) (p10271 a b)
theorem p10376 : (c3146 a b) = (c3156 a b) := tc_sym (p10375 a b)
theorem p10377 : (c3156 a b) = (c3146 a b) := tc_sym (p10376 a b)
theorem p10378 : (c2516 a b) = (c2517 a b) := tc_sym (p10373 a b)
theorem p10379 : (c2516 a b) * TCGen.eval a b TCGen.A = (c3186 a b) := tc_cong a b (p10378 a b) (p10368 a b) rfl
theorem p10380 : (c3186 a b) * TCGen.eval a b TCGen.a = (c2516 a b) := tc_inv a b (p10379 a b)
theorem p10381 : (c2516 a b) = (c2517 a b) := tc_sym (p10373 a b)
theorem p10382 : (c2515 a b) = (c439 a b) := tc_col a b (p10381 a b) (p8222 a b) (p8226 a b)
theorem p10383 : (c439 a b) = (c2515 a b) := tc_sym (p10382 a b)
theorem p10384 : (c2515 a b) = (c439 a b) := tc_sym (p10383 a b)
theorem p10385 : (c3146 a b) = (c3156 a b) := tc_sym (p10377 a b)
theorem p10386 : (c3147 a b) = (c3157 a b) := tc_col a b (p10385 a b) (p10273 a b) (p10297 a b)
theorem p10387 : (c3157 a b) = (c3147 a b) := tc_sym (p10386 a b)
theorem p10388 : (c3146 a b) = (c3156 a b) := tc_sym (p10377 a b)
theorem p10389 : (c3146 a b) * TCGen.eval a b TCGen.A = (c2516 a b) := tc_cong a b (p10388 a b) (p10296 a b) rfl
theorem p10390 : (c2516 a b) * TCGen.eval a b TCGen.a = (c3146 a b) := tc_inv a b (p10389 a b)
theorem p10391 : (c439 a b) = (c2515 a b) := tc_sym (p10384 a b)
theorem p10392 : (c437 a b) = (c2514 a b) := tc_col a b (p10391 a b) (p1205 a b) (p8220 a b)
theorem p10393 : (c2514 a b) = (c437 a b) := tc_sym (p10392 a b)
theorem p10394 : (c439 a b) = (c2515 a b) := tc_sym (p10384 a b)
theorem p10395 : (c439 a b) * TCGen.eval a b TCGen.b = (c2516 a b) := tc_cong a b (p10394 a b) (p8221 a b) rfl
theorem p10396 : (c2516 a b) * TCGen.eval a b TCGen.B = (c439 a b) := tc_inv a b (p10395 a b)
theorem p10397 : (c3147 a b) = (c3157 a b) := tc_sym (p10387 a b)
theorem p10398 : (c3147 a b) * TCGen.eval a b TCGen.B = (c3158 a b) := tc_cong a b (p10397 a b) (p10299 a b) rfl
theorem p10399 : (c3158 a b) * TCGen.eval a b TCGen.b = (c3147 a b) := tc_inv a b (p10398 a b)
theorem p10400 : (c437 a b) = (c2514 a b) := tc_sym (p10393 a b)
theorem p10401 : (c1830 a b) = (c1827 a b) := tc_col a b (p10400 a b) (p5703 a b) (p8218 a b)
theorem p10402 : (c1827 a b) = (c1830 a b) := tc_sym (p10401 a b)
theorem p10403 : (c1830 a b) = (c1827 a b) := tc_sym (p10402 a b)
theorem p10404 : (c1827 a b) = (c1830 a b) := tc_sym (p10403 a b)
theorem p10405 : (c1828 a b) = (c1831 a b) := tc_col a b (p10404 a b) (p5697 a b) (p5705 a b)
theorem p10406 : (c1831 a b) = (c1828 a b) := tc_sym (p10405 a b)
theorem p10407 : (c1827 a b) = (c1830 a b) := tc_sym (p10403 a b)
theorem p10408 : (c1827 a b) * TCGen.eval a b TCGen.b = (c437 a b) := tc_cong a b (p10407 a b) (p5704 a b) rfl
theorem p10409 : (c437 a b) * TCGen.eval a b TCGen.B = (c1827 a b) := tc_inv a b (p10408 a b)
theorem p10410 : (c1828 a b) = (c1831 a b) := tc_sym (p10406 a b)
theorem p10411 : (c1828 a b) * TCGen.eval a b TCGen.B = (c1832 a b) := tc_cong a b (p10410 a b) (p5707 a b) rfl
theorem p10412 : (c1832 a b) * TCGen.eval a b TCGen.b = (c1828 a b) := tc_inv a b (p10411 a b)
theorem p10413 : (c3146 a b) * TCGen.eval a b TCGen.b = (c3187 a b) := rfl
theorem p10414 : (c3187 a b) * TCGen.eval a b TCGen.B = (c3146 a b) := tc_inv a b (p10413 a b)
theorem p10415 : (c3187 a b) * TCGen.eval a b TCGen.b = (c3188 a b) := rfl
theorem p10416 : (c3188 a b) * TCGen.eval a b TCGen.B = (c3187 a b) := tc_inv a b (p10415 a b)
theorem p10417 : (c3188 a b) * TCGen.eval a b TCGen.a = (c3189 a b) := rfl
theorem p10418 : (c3189 a b) * TCGen.eval a b TCGen.A = (c3188 a b) := tc_inv a b (p10417 a b)
theorem p10419 : (c3189 a b) * TCGen.eval a b TCGen.b = (c3190 a b) := rfl
theorem p10420 : (c3190 a b) * TCGen.eval a b TCGen.B = (c3189 a b) := tc_inv a b (p10419 a b)
theorem p10421 : (c3190 a b) * TCGen.eval a b TCGen.b = (c3134 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p157 a b)) (p1207 a b)) (p10395 a b)) (p10390 a b)) (p10413 a b)) (p10415 a b)) (p10417 a b)) (p10419 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p8534 a b)) (p10232 a b)) (p10219 a b)) rfl
theorem p10422 : (c3134 a b) * TCGen.eval a b TCGen.B = (c3190 a b) := tc_inv a b (p10421 a b)
theorem p10423 : (c3146 a b) * TCGen.eval a b TCGen.B = (c3191 a b) := rfl
theorem p10424 : (c3191 a b) * TCGen.eval a b TCGen.b = (c3146 a b) := tc_inv a b (p10423 a b)
theorem p10425 : (c3191 a b) * TCGen.eval a b TCGen.B = (c3192 a b) := rfl
theorem p10426 : (c3192 a b) * TCGen.eval a b TCGen.b = (c3191 a b) := tc_inv a b (p10425 a b)
theorem p10427 : (c3192 a b) * TCGen.eval a b TCGen.a = (c3193 a b) := rfl
theorem p10429 : (c3193 a b) * TCGen.eval a b TCGen.B = (c3194 a b) := rfl
theorem p10431 : (c3194 a b) * TCGen.eval a b TCGen.B = (c3134 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p157 a b)) (p1256 a b)) (p8224 a b)) (p10390 a b)) (p10423 a b)) (p10425 a b)) (p10427 a b)) (p10429 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p8550 a b)) (p10126 a b)) (p10219 a b)) rfl
theorem p10432 : (c3134 a b) * TCGen.eval a b TCGen.b = (c3194 a b) := tc_inv a b (p10431 a b)
theorem p10433 : (c3016 a b) * TCGen.eval a b TCGen.a = (c3195 a b) := rfl
theorem p10434 : (c3195 a b) * TCGen.eval a b TCGen.A = (c3016 a b) := tc_inv a b (p10433 a b)
theorem p10435 : (c3195 a b) * TCGen.eval a b TCGen.B = (c3196 a b) := rfl
theorem p10436 : (c3196 a b) * TCGen.eval a b TCGen.b = (c3195 a b) := tc_inv a b (p10435 a b)
theorem p10437 : (c3196 a b) * TCGen.eval a b TCGen.a = (c3197 a b) := rfl
theorem p10438 : (c3197 a b) * TCGen.eval a b TCGen.A = (c3196 a b) := tc_inv a b (p10437 a b)
theorem p10439 : (c3197 a b) * TCGen.eval a b TCGen.a = (c3198 a b) := rfl
theorem p10440 : (c3198 a b) * TCGen.eval a b TCGen.A = (c3197 a b) := tc_inv a b (p10439 a b)
theorem p10441 : (c3198 a b) * TCGen.eval a b TCGen.a = (c3199 a b) := rfl
theorem p10442 : (c3199 a b) * TCGen.eval a b TCGen.A = (c3198 a b) := tc_inv a b (p10441 a b)
theorem p10443 : (c3199 a b) * TCGen.eval a b TCGen.B = (c3200 a b) := rfl
theorem p10444 : (c3200 a b) * TCGen.eval a b TCGen.b = (c3199 a b) := tc_inv a b (p10443 a b)
theorem p10445 : (c3200 a b) * TCGen.eval a b TCGen.a = (c2483 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p157 a b)) (p159 a b)) (p8513 a b)) (p8515 a b)) (p1226 a b)) (p9904 a b)) (p10433 a b)) (p10435 a b)) (p10437 a b)) (p10439 a b)) (p10441 a b)) (p10443 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p8550 a b)) (p8546 a b)) (p8142 a b)) rfl
theorem p10446 : (c2483 a b) * TCGen.eval a b TCGen.A = (c3200 a b) := tc_inv a b (p10445 a b)
theorem p10447 : (c861 a b) * TCGen.eval a b TCGen.b = (c2506 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p157 a b)) (p159 a b)) (p1123 a b)) (p1113 a b)) (p1114 a b)) (p1132 a b)) (p1134 a b)) (p2265 a b)) (p2266 a b)) (p2520 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p157 a b)) (p1256 a b)) (p8198 a b)) (p10149 a b)) (p10148 a b)) rfl
theorem p10448 : (c2506 a b) * TCGen.eval a b TCGen.B = (c861 a b) := tc_inv a b (p10447 a b)
theorem p10449 : (c428 a b) * TCGen.eval a b TCGen.b = (c3201 a b) := rfl
theorem p10450 : (c3201 a b) * TCGen.eval a b TCGen.B = (c428 a b) := tc_inv a b (p10449 a b)
theorem p10451 : (c3201 a b) * TCGen.eval a b TCGen.b = (c3202 a b) := rfl
theorem p10452 : (c3202 a b) * TCGen.eval a b TCGen.B = (c3201 a b) := tc_inv a b (p10451 a b)
theorem p10453 : (c3202 a b) * TCGen.eval a b TCGen.a = (c3203 a b) := rfl
theorem p10455 : (c3203 a b) * TCGen.eval a b TCGen.a = (c3204 a b) := rfl
theorem p10456 : (c3204 a b) * TCGen.eval a b TCGen.A = (c3203 a b) := tc_inv a b (p10455 a b)
theorem p10457 : (c3204 a b) * TCGen.eval a b TCGen.b = (c3205 a b) := rfl
theorem p10458 : (c3205 a b) * TCGen.eval a b TCGen.B = (c3204 a b) := tc_inv a b (p10457 a b)
theorem p10459 : (c3205 a b) * TCGen.eval a b TCGen.b = (c3206 a b) := rfl
theorem p10460 : (c3206 a b) * TCGen.eval a b TCGen.B = (c3205 a b) := tc_inv a b (p10459 a b)
theorem p10461 : (c3206 a b) * TCGen.eval a b TCGen.a = (c3134 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p157 a b)) (p159 a b)) (p1123 a b)) (p1019 a b)) (p956 a b)) (p7804 a b)) (p10449 a b)) (p10451 a b)) (p10453 a b)) (p10455 a b)) (p10457 a b)) (p10459 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p8534 a b)) (p10232 a b)) (p10219 a b)) rfl
theorem p10462 : (c3134 a b) * TCGen.eval a b TCGen.A = (c3206 a b) := tc_inv a b (p10461 a b)
theorem p10463 : (c1040 a b) * TCGen.eval a b TCGen.B = (c3207 a b) := rfl
theorem p10464 : (c3207 a b) * TCGen.eval a b TCGen.b = (c1040 a b) := tc_inv a b (p10463 a b)
theorem p10465 : (c3207 a b) * TCGen.eval a b TCGen.a = (c3208 a b) := rfl
theorem p10467 : (c3208 a b) * TCGen.eval a b TCGen.a = (c3209 a b) := rfl
theorem p10469 : (c3209 a b) * TCGen.eval a b TCGen.B = (c3210 a b) := rfl
theorem p10471 : (c3210 a b) * TCGen.eval a b TCGen.B = (c3206 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p157 a b)) (p159 a b)) (p1088 a b)) (p310 a b)) (p956 a b)) (p7804 a b)) (p3237 a b)) (p10463 a b)) (p10465 a b)) (p10467 a b)) (p10469 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p8550 a b)) (p10126 a b)) (p10219 a b)) (p10462 a b)) rfl
theorem p10472 : (c3206 a b) * TCGen.eval a b TCGen.b = (c3210 a b) := tc_inv a b (p10471 a b)
theorem p10473 : (c456 a b) * TCGen.eval a b TCGen.B = (c3211 a b) := rfl
theorem p10474 : (c3211 a b) * TCGen.eval a b TCGen.b = (c456 a b) := tc_inv a b (p10473 a b)
theorem p10475 : (c3211 a b) * TCGen.eval a b TCGen.a = (c3212 a b) := rfl
theorem p10477 : (c3212 a b) * TCGen.eval a b TCGen.b = (c3213 a b) := rfl
theorem p10478 : (c3213 a b) * TCGen.eval a b TCGen.B = (c3212 a b) := tc_inv a b (p10477 a b)
theorem p10479 : (c3213 a b) * TCGen.eval a b TCGen.a = (c3214 a b) := rfl
theorem p10480 : (c3214 a b) * TCGen.eval a b TCGen.A = (c3213 a b) := tc_inv a b (p10479 a b)
theorem p10481 : (c3214 a b) * TCGen.eval a b TCGen.B = (c3215 a b) := rfl
theorem p10482 : (c3215 a b) * TCGen.eval a b TCGen.b = (c3214 a b) := tc_inv a b (p10481 a b)
theorem p10483 : (c3215 a b) * TCGen.eval a b TCGen.a = (c3216 a b) := rfl
theorem p10484 : (c3216 a b) * TCGen.eval a b TCGen.A = (c3215 a b) := tc_inv a b (p10483 a b)
theorem p10485 : (c3216 a b) * TCGen.eval a b TCGen.b = (c3217 a b) := rfl
theorem p10486 : (c3217 a b) * TCGen.eval a b TCGen.B = (c3216 a b) := tc_inv a b (p10485 a b)
theorem p10487 : (c3217 a b) * TCGen.eval a b TCGen.a = (c3218 a b) := rfl
theorem p10488 : (c3218 a b) * TCGen.eval a b TCGen.A = (c3217 a b) := tc_inv a b (p10487 a b)
theorem p10489 : (c3218 a b) * TCGen.eval a b TCGen.B = (c3219 a b) := rfl
theorem p10490 : (c3219 a b) * TCGen.eval a b TCGen.b = (c3218 a b) := tc_inv a b (p10489 a b)
theorem p10491 : (c3219 a b) * TCGen.eval a b TCGen.a = (c3176 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p157 a b)) (p1207 a b)) (p1244 a b)) (p10473 a b)) (p10475 a b)) (p10477 a b)) (p10479 a b)) (p10481 a b)) (p10483 a b)) (p10485 a b)) (p10487 a b)) (p10489 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p8550 a b)) (p8546 a b)) (p10341 a b)) rfl
theorem p10492 : (c3176 a b) * TCGen.eval a b TCGen.A = (c3219 a b) := tc_inv a b (p10491 a b)
theorem p10493 : (c1788 a b) * TCGen.eval a b TCGen.A = (c3220 a b) := rfl
theorem p10494 : (c3220 a b) * TCGen.eval a b TCGen.a = (c1788 a b) := tc_inv a b (p10493 a b)
theorem p10495 : (c3220 a b) * TCGen.eval a b TCGen.b = (c3221 a b) := rfl
theorem p10496 : (c3221 a b) * TCGen.eval a b TCGen.B = (c3220 a b) := tc_inv a b (p10495 a b)
theorem p10497 : (c3221 a b) * TCGen.eval a b TCGen.a = (c3222 a b) := rfl
theorem p10498 : (c3222 a b) * TCGen.eval a b TCGen.A = (c3221 a b) := tc_inv a b (p10497 a b)
theorem p10499 : (c3222 a b) * TCGen.eval a b TCGen.b = (c3223 a b) := rfl
theorem p10500 : (c3223 a b) * TCGen.eval a b TCGen.B = (c3222 a b) := tc_inv a b (p10499 a b)
theorem p10501 : (c3223 a b) * TCGen.eval a b TCGen.A = (c3224 a b) := rfl
theorem p10502 : (c3224 a b) * TCGen.eval a b TCGen.a = (c3223 a b) := tc_inv a b (p10501 a b)
theorem p10503 : (c3224 a b) * TCGen.eval a b TCGen.b = (c3025 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p157 a b)) (p1207 a b)) (p1205 a b)) (p1201 a b)) (p1098 a b)) (p5673 a b)) (p10493 a b)) (p10495 a b)) (p10497 a b)) (p10499 a b)) (p10501 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p8534 a b)) (p9938 a b)) (p4124 a b)) (p9931 a b)) rfl
theorem p10504 : (c3025 a b) * TCGen.eval a b TCGen.B = (c3224 a b) := tc_inv a b (p10503 a b)
theorem p10505 : (c1829 a b) * TCGen.eval a b TCGen.A = (c3225 a b) := rfl
theorem p10506 : (c3225 a b) * TCGen.eval a b TCGen.a = (c1829 a b) := tc_inv a b (p10505 a b)
theorem p10507 : (c3225 a b) * TCGen.eval a b TCGen.B = (c3226 a b) := rfl
theorem p10508 : (c3226 a b) * TCGen.eval a b TCGen.b = (c3225 a b) := tc_inv a b (p10507 a b)
theorem p10509 : (c3226 a b) * TCGen.eval a b TCGen.a = (c3227 a b) := rfl
theorem p10510 : (c3227 a b) * TCGen.eval a b TCGen.A = (c3226 a b) := tc_inv a b (p10509 a b)
theorem p10511 : (c3227 a b) * TCGen.eval a b TCGen.b = (c3228 a b) := rfl
theorem p10512 : (c3228 a b) * TCGen.eval a b TCGen.B = (c3227 a b) := tc_inv a b (p10511 a b)
theorem p10513 : (c3228 a b) * TCGen.eval a b TCGen.A = (c3229 a b) := rfl
theorem p10514 : (c3229 a b) * TCGen.eval a b TCGen.a = (c3228 a b) := tc_inv a b (p10513 a b)
theorem p10515 : (c3229 a b) * TCGen.eval a b TCGen.B = (c3230 a b) := rfl
theorem p10516 : (c3230 a b) * TCGen.eval a b TCGen.b = (c3229 a b) := tc_inv a b (p10515 a b)
theorem p10517 : (c3230 a b) * TCGen.eval a b TCGen.a = (c3162 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p157 a b)) (p1207 a b)) (p1205 a b)) (p10409 a b)) (p5697 a b)) (p5699 a b)) (p10505 a b)) (p10507 a b)) (p10509 a b)) (p10511 a b)) (p10513 a b)) (p10515 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p8550 a b)) (p3411 a b)) (p10309 a b)) rfl
theorem p10518 : (c3162 a b) * TCGen.eval a b TCGen.A = (c3230 a b) := tc_inv a b (p10517 a b)
theorem p10519 : (c463 a b) * TCGen.eval a b TCGen.b = (c3231 a b) := rfl
theorem p10520 : (c3231 a b) * TCGen.eval a b TCGen.B = (c463 a b) := tc_inv a b (p10519 a b)
theorem p10521 : (c3231 a b) * TCGen.eval a b TCGen.b = (c3232 a b) := rfl
theorem p10523 : (c3232 a b) * TCGen.eval a b TCGen.a = (c3233 a b) := rfl
theorem p10525 : (c3233 a b) * TCGen.eval a b TCGen.b = (c3234 a b) := rfl
theorem p10527 : (c3234 a b) * TCGen.eval a b TCGen.b = (c3176 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p157 a b)) (p1207 a b)) (p10395 a b)) (p8223 a b)) (p1258 a b)) (p1260 a b)) (p10519 a b)) (p10521 a b)) (p10523 a b)) (p10525 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p8534 a b)) (p10232 a b)) (p10127 a b)) (p8546 a b)) (p10341 a b)) rfl
theorem p10529 : (c3211 a b) * TCGen.eval a b TCGen.B = (c3235 a b) := rfl
theorem p10531 : (c3235 a b) * TCGen.eval a b TCGen.B = (c3236 a b) := rfl
theorem p10533 : (c3236 a b) * TCGen.eval a b TCGen.a = (c3237 a b) := rfl
theorem p10535 : (c3237 a b) * TCGen.eval a b TCGen.B = (c3238 a b) := rfl
theorem p10537 : (c3238 a b) * TCGen.eval a b TCGen.B = (c3239 a b) := rfl
theorem p10539 : (c3239 a b) * TCGen.eval a b TCGen.B = (c1246 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p157 a b)) (p1256 a b)) (p8224 a b)) (p10396 a b)) (p1244 a b)) (p10473 a b)) (p10529 a b)) (p10531 a b)) (p10533 a b)) (p10535 a b)) (p10537 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c63 a b)) (p8550 a b)) (p10126 a b)) (p10233 a b)) (p3729 a b)) rfl
theorem p10540 : (c1246 a b) * TCGen.eval a b TCGen.b = (c3239 a b) := tc_inv a b (p10539 a b)
theorem p10544 : (c1245 a b) * TCGen.eval a b TCGen.B = (c3241 a b) := rfl
theorem p10545 : (c3241 a b) * TCGen.eval a b TCGen.b = (c1245 a b) := tc_inv a b (p10544 a b)
theorem p10547 : (c457 a b) * TCGen.eval a b TCGen.b = (c3242 a b) := rfl
theorem p10548 : (c3242 a b) * TCGen.eval a b TCGen.B = (c457 a b) := tc_inv a b (p10547 a b)
theorem p10550 : (c3155 a b) * TCGen.eval a b TCGen.b = (c3243 a b) := rfl
theorem p10553 : (c3026 a b) * TCGen.eval a b TCGen.a = (c3244 a b) := rfl
theorem p10554 : (c3244 a b) * TCGen.eval a b TCGen.A = (c3026 a b) := tc_inv a b (p10553 a b)
theorem p10555 : (c3244 a b) * TCGen.eval a b TCGen.a = (c3245 a b) := rfl
theorem p10556 : (c3245 a b) * TCGen.eval a b TCGen.A = (c3244 a b) := tc_inv a b (p10555 a b)
theorem p10557 : (c3245 a b) * TCGen.eval a b TCGen.B = (c438 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p159 a b)) (p8513 a b)) (p8515 a b)) (p1226 a b)) (p9904 a b)) (p9939 a b)) (p10553 a b)) (p10555 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p1207 a b)) (p1205 a b)) (p1202 a b)) rfl
theorem p10558 : (c438 a b) * TCGen.eval a b TCGen.b = (c3245 a b) := tc_inv a b (p10557 a b)
theorem p10559 : (c2322 a b) * TCGen.eval a b TCGen.b = (c3246 a b) := rfl
theorem p10560 : (c3246 a b) * TCGen.eval a b TCGen.B = (c2322 a b) := tc_inv a b (p10559 a b)
theorem p10561 : (c3246 a b) * TCGen.eval a b TCGen.b = (c3186 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p159 a b)) (p1123 a b)) (p1019 a b)) (p956 a b)) (p958 a b)) (p1276 a b)) (p7346 a b)) (p10559 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p1256 a b)) (p8224 a b)) (p10379 a b)) rfl
theorem p10563 : (c2425 a b) * TCGen.eval a b TCGen.B = (c3186 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p159 a b)) (p1088 a b)) (p310 a b)) (p956 a b)) (p1090 a b)) (p6333 a b)) (p7346 a b)) (p7946 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p1207 a b)) (p10395 a b)) (p10379 a b)) rfl
theorem p10564 : (c3186 a b) * TCGen.eval a b TCGen.b = (c2425 a b) := tc_inv a b (p10563 a b)
theorem p10565 : (c1120 a b) * TCGen.eval a b TCGen.a = (c3247 a b) := rfl
theorem p10566 : (c3247 a b) * TCGen.eval a b TCGen.A = (c1120 a b) := tc_inv a b (p10565 a b)
theorem p10567 : (c3247 a b) * TCGen.eval a b TCGen.b = (c3248 a b) := rfl
theorem p10569 : (c3248 a b) * TCGen.eval a b TCGen.a = (c3249 a b) := rfl
theorem p10571 : (c3249 a b) * TCGen.eval a b TCGen.a = (c3250 a b) := rfl
theorem p10573 : (c3250 a b) * TCGen.eval a b TCGen.a = (c3251 a b) := rfl
theorem p10574 : (c3251 a b) * TCGen.eval a b TCGen.A = (c3250 a b) := tc_inv a b (p10573 a b)
theorem p10575 : (c3251 a b) * TCGen.eval a b TCGen.b = (c3252 a b) := rfl
theorem p10576 : (c3252 a b) * TCGen.eval a b TCGen.B = (c3251 a b) := tc_inv a b (p10575 a b)
theorem p10577 : (c3252 a b) * TCGen.eval a b TCGen.a = (c3107 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p159 a b)) (p8513 a b)) (p155 a b)) (p8550 a b)) (p3411 a b)) (p3413 a b)) (p10565 a b)) (p10567 a b)) (p10569 a b)) (p10571 a b)) (p10573 a b)) (p10575 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p1256 a b)) (p8198 a b)) (p10149 a b)) rfl
theorem p10578 : (c3107 a b) * TCGen.eval a b TCGen.A = (c3252 a b) := tc_inv a b (p10577 a b)
theorem p10579 : (c1378 a b) * TCGen.eval a b TCGen.a = (c3253 a b) := rfl
theorem p10580 : (c3253 a b) * TCGen.eval a b TCGen.A = (c1378 a b) := tc_inv a b (p10579 a b)
theorem p10581 : (c3253 a b) * TCGen.eval a b TCGen.B = (c3254 a b) := rfl
theorem p10582 : (c3254 a b) * TCGen.eval a b TCGen.b = (c3253 a b) := tc_inv a b (p10581 a b)
theorem p10583 : (c3254 a b) * TCGen.eval a b TCGen.a = (c3255 a b) := rfl
theorem p10584 : (c3255 a b) * TCGen.eval a b TCGen.A = (c3254 a b) := tc_inv a b (p10583 a b)
theorem p10585 : (c3255 a b) * TCGen.eval a b TCGen.a = (c3256 a b) := rfl
theorem p10586 : (c3256 a b) * TCGen.eval a b TCGen.A = (c3255 a b) := tc_inv a b (p10585 a b)
theorem p10587 : (c3256 a b) * TCGen.eval a b TCGen.a = (c3257 a b) := rfl
theorem p10588 : (c3257 a b) * TCGen.eval a b TCGen.A = (c3256 a b) := tc_inv a b (p10587 a b)
theorem p10589 : (c3257 a b) * TCGen.eval a b TCGen.B = (c3258 a b) := rfl
theorem p10590 : (c3258 a b) * TCGen.eval a b TCGen.b = (c3257 a b) := tc_inv a b (p10589 a b)
theorem p10591 : (c3258 a b) * TCGen.eval a b TCGen.a = (c438 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p159 a b)) (p8513 a b)) (p155 a b)) (p8534 a b)) (p9938 a b)) (p4125 a b)) (p10579 a b)) (p10581 a b)) (p10583 a b)) (p10585 a b)) (p10587 a b)) (p10589 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p1207 a b)) (p1205 a b)) (p1202 a b)) rfl
theorem p10592 : (c438 a b) * TCGen.eval a b TCGen.A = (c3258 a b) := tc_inv a b (p10591 a b)
theorem p10593 : (c2998 a b) * TCGen.eval a b TCGen.b = (c3259 a b) := rfl
theorem p10594 : (c3259 a b) * TCGen.eval a b TCGen.B = (c2998 a b) := tc_inv a b (p10593 a b)
theorem p10595 : (c3259 a b) * TCGen.eval a b TCGen.a = (c3260 a b) := rfl
theorem p10597 : (c3260 a b) * TCGen.eval a b TCGen.a = (c3261 a b) := rfl
theorem p10598 : (c3261 a b) * TCGen.eval a b TCGen.A = (c3260 a b) := tc_inv a b (p10597 a b)
theorem p10599 : (c3261 a b) * TCGen.eval a b TCGen.b = (c3262 a b) := rfl
theorem p10600 : (c3262 a b) * TCGen.eval a b TCGen.B = (c3261 a b) := tc_inv a b (p10599 a b)
theorem p10601 : (c3262 a b) * TCGen.eval a b TCGen.b = (c3263 a b) := rfl
theorem p10602 : (c3263 a b) * TCGen.eval a b TCGen.B = (c3262 a b) := tc_inv a b (p10601 a b)
theorem p10603 : (c3263 a b) * TCGen.eval a b TCGen.a = (c3186 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p159 a b)) (p8513 a b)) (p154 a b)) (p8497 a b)) (p5043 a b)) (p8601 a b)) (p9828 a b)) (p10593 a b)) (p10595 a b)) (p10597 a b)) (p10599 a b)) (p10601 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p1256 a b)) (p8224 a b)) (p10379 a b)) rfl
theorem p10604 : (c3186 a b) * TCGen.eval a b TCGen.A = (c3263 a b) := tc_inv a b (p10603 a b)
theorem p10605 : (c3065 a b) * TCGen.eval a b TCGen.a = (c2489 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p159 a b)) (p8513 a b)) (p8515 a b)) (p8216 a b)) (p8215 a b)) (p1226 a b)) (p10034 a b)) (p10340 a b)) (p10339 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p159 a b)) (p1123 a b)) (p1113 a b)) (p8172 a b)) (p8171 a b)) (p8158 a b)) rfl
theorem p10606 : (c2489 a b) * TCGen.eval a b TCGen.A = (c3065 a b) := tc_inv a b (p10605 a b)
theorem p10607 : (c2608 a b) * TCGen.eval a b TCGen.B = (c3264 a b) := rfl
theorem p10608 : (c3264 a b) * TCGen.eval a b TCGen.b = (c2608 a b) := tc_inv a b (p10607 a b)
theorem p10609 : (c3264 a b) * TCGen.eval a b TCGen.B = (c3265 a b) := rfl
theorem p10611 : (c3265 a b) * TCGen.eval a b TCGen.a = (c3266 a b) := rfl
theorem p10613 : (c3266 a b) * TCGen.eval a b TCGen.a = (c3267 a b) := rfl
theorem p10614 : (c3267 a b) * TCGen.eval a b TCGen.A = (c3266 a b) := tc_inv a b (p10613 a b)
theorem p10615 : (c3267 a b) * TCGen.eval a b TCGen.B = (c3268 a b) := rfl
theorem p10617 : (c3268 a b) * TCGen.eval a b TCGen.B = (c3263 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p159 a b)) (p8513 a b)) (p8515 a b)) (p1026 a b)) (p5043 a b)) (p8601 a b)) (p10607 a b)) (p10609 a b)) (p10611 a b)) (p10613 a b)) (p10615 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p1207 a b)) (p10395 a b)) (p10379 a b)) (p10604 a b)) rfl
theorem p10618 : (c3263 a b) * TCGen.eval a b TCGen.b = (c3268 a b) := tc_inv a b (p10617 a b)
theorem p10619 : (c724 a b) * TCGen.eval a b TCGen.b = (c3269 a b) := rfl
theorem p10620 : (c3269 a b) * TCGen.eval a b TCGen.B = (c724 a b) := tc_inv a b (p10619 a b)
theorem p10621 : (c3269 a b) * TCGen.eval a b TCGen.a = (c3270 a b) := rfl
theorem p10622 : (c3270 a b) * TCGen.eval a b TCGen.A = (c3269 a b) := tc_inv a b (p10621 a b)
theorem p10623 : (c3270 a b) * TCGen.eval a b TCGen.B = (c3271 a b) := rfl
theorem p10624 : (c3271 a b) * TCGen.eval a b TCGen.b = (c3270 a b) := tc_inv a b (p10623 a b)
theorem p10625 : (c3271 a b) * TCGen.eval a b TCGen.a = (c3272 a b) := rfl
theorem p10626 : (c3272 a b) * TCGen.eval a b TCGen.A = (c3271 a b) := tc_inv a b (p10625 a b)
theorem p10627 : (c3272 a b) * TCGen.eval a b TCGen.b = (c3273 a b) := rfl
theorem p10628 : (c3273 a b) * TCGen.eval a b TCGen.B = (c3272 a b) := tc_inv a b (p10627 a b)
theorem p10629 : (c3273 a b) * TCGen.eval a b TCGen.a = (c3274 a b) := rfl
theorem p10630 : (c3274 a b) * TCGen.eval a b TCGen.A = (c3273 a b) := tc_inv a b (p10629 a b)
theorem p10631 : (c3274 a b) * TCGen.eval a b TCGen.B = (c3275 a b) := rfl
theorem p10632 : (c3275 a b) * TCGen.eval a b TCGen.b = (c3274 a b) := tc_inv a b (p10631 a b)
theorem p10633 : (c3275 a b) * TCGen.eval a b TCGen.a = (c1827 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p159 a b)) (p1123 a b)) (p1132 a b)) (p1140 a b)) (p2146 a b)) (p10619 a b)) (p10621 a b)) (p10623 a b)) (p10625 a b)) (p10627 a b)) (p10629 a b)) (p10631 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p1207 a b)) (p1205 a b)) (p10409 a b)) rfl
theorem p10634 : (c1827 a b) * TCGen.eval a b TCGen.A = (c3275 a b) := tc_inv a b (p10633 a b)
theorem p10635 : (c2489 a b) * TCGen.eval a b TCGen.a = (c3276 a b) := rfl
theorem p10636 : (c3276 a b) * TCGen.eval a b TCGen.A = (c2489 a b) := tc_inv a b (p10635 a b)
theorem p10637 : (c3276 a b) * TCGen.eval a b TCGen.b = (c3277 a b) := rfl
theorem p10639 : (c3277 a b) * TCGen.eval a b TCGen.A = (c3278 a b) := rfl
theorem p10640 : (c3278 a b) * TCGen.eval a b TCGen.a = (c3277 a b) := tc_inv a b (p10639 a b)
theorem p10641 : (c3278 a b) * TCGen.eval a b TCGen.b = (c3279 a b) := rfl
theorem p10642 : (c3279 a b) * TCGen.eval a b TCGen.B = (c3278 a b) := tc_inv a b (p10641 a b)
theorem p10643 : (c3279 a b) * TCGen.eval a b TCGen.a = (c3280 a b) := rfl
theorem p10644 : (c3280 a b) * TCGen.eval a b TCGen.A = (c3279 a b) := tc_inv a b (p10643 a b)
theorem p10645 : (c3280 a b) * TCGen.eval a b TCGen.b = (c3281 a b) := rfl
theorem p10646 : (c3281 a b) * TCGen.eval a b TCGen.B = (c3280 a b) := tc_inv a b (p10645 a b)
theorem p10647 : (c3281 a b) * TCGen.eval a b TCGen.A = (c3282 a b) := rfl
theorem p10648 : (c3282 a b) * TCGen.eval a b TCGen.a = (c3281 a b) := tc_inv a b (p10647 a b)
theorem p10649 : (c3282 a b) * TCGen.eval a b TCGen.b = (c3154 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p159 a b)) (p1123 a b)) (p1113 a b)) (p8158 a b)) (p10635 a b)) (p10637 a b)) (p10639 a b)) (p10641 a b)) (p10643 a b)) (p10645 a b)) (p10647 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p1256 a b)) (p1258 a b)) (p10287 a b)) (p10289 a b)) rfl
theorem p10650 : (c3154 a b) * TCGen.eval a b TCGen.B = (c3282 a b) := tc_inv a b (p10649 a b)
theorem p10651 : (c2487 a b) * TCGen.eval a b TCGen.a = (c3283 a b) := rfl
theorem p10652 : (c3283 a b) * TCGen.eval a b TCGen.A = (c2487 a b) := tc_inv a b (p10651 a b)
theorem p10653 : (c3283 a b) * TCGen.eval a b TCGen.b = (c3284 a b) := rfl
theorem p10654 : (c3284 a b) * TCGen.eval a b TCGen.B = (c3283 a b) := tc_inv a b (p10653 a b)
theorem p10655 : (c3284 a b) * TCGen.eval a b TCGen.A = (c3285 a b) := rfl
theorem p10656 : (c3285 a b) * TCGen.eval a b TCGen.a = (c3284 a b) := tc_inv a b (p10655 a b)
theorem p10657 : (c3285 a b) * TCGen.eval a b TCGen.B = (c3286 a b) := rfl
theorem p10659 : (c3286 a b) * TCGen.eval a b TCGen.a = (c3287 a b) := rfl
theorem p10661 : (c3287 a b) * TCGen.eval a b TCGen.b = (c3288 a b) := rfl
theorem p10663 : (c3288 a b) * TCGen.eval a b TCGen.A = (c3289 a b) := rfl
theorem p10665 : (c3289 a b) * TCGen.eval a b TCGen.B = (c3290 a b) := rfl
theorem p10667 : (c3290 a b) * TCGen.eval a b TCGen.a = (c3211 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p159 a b)) (p1123 a b)) (p1113 a b)) (p8152 a b)) (p10651 a b)) (p10653 a b)) (p10655 a b)) (p10657 a b)) (p10659 a b)) (p10661 a b)) (p10663 a b)) (p10665 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p1207 a b)) (p1244 a b)) (p10473 a b)) rfl
theorem p10669 : (c861 a b) * TCGen.eval a b TCGen.B = (c3291 a b) := rfl
theorem p10670 : (c3291 a b) * TCGen.eval a b TCGen.b = (c861 a b) := tc_inv a b (p10669 a b)
theorem p10671 : (c3291 a b) * TCGen.eval a b TCGen.B = (c2505 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p159 a b)) (p1088 a b)) (p310 a b)) (p1018 a b)) (p1132 a b)) (p1140 a b)) (p1799 a b)) (p1137 a b)) (p2520 a b)) (p10669 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c64 a b)) (p1207 a b)) (p10395 a b)) (p8223 a b)) (p8198 a b)) (p8196 a b)) rfl
theorem p10672 : (c2505 a b) * TCGen.eval a b TCGen.b = (c3291 a b) := tc_inv a b (p10671 a b)
theorem p10673 : (c861 a b) * TCGen.eval a b TCGen.a = (c3292 a b) := rfl
theorem p10674 : (c3292 a b) * TCGen.eval a b TCGen.A = (c861 a b) := tc_inv a b (p10673 a b)
theorem p10676 : (c1378 a b) * TCGen.eval a b TCGen.B = (c3293 a b) := rfl
theorem p10677 : (c3293 a b) * TCGen.eval a b TCGen.b = (c1378 a b) := tc_inv a b (p10676 a b)
theorem p10678 : (c3293 a b) * TCGen.eval a b TCGen.a = (c3294 a b) := rfl
theorem p10680 : (c3294 a b) * TCGen.eval a b TCGen.a = (c2500 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p8513 a b)) (p155 a b)) (p8534 a b)) (p9938 a b)) (p4125 a b)) (p10676 a b)) (p10678 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p1123 a b)) (p1113 a b)) (p8172 a b)) (p8184 a b)) rfl
theorem p10681 : (c2500 a b) * TCGen.eval a b TCGen.A = (c3294 a b) := tc_inv a b (p10680 a b)
theorem p10682 : (c3104 a b) * TCGen.eval a b TCGen.a = (c1911 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p8513 a b)) (p154 a b)) (p8497 a b)) (p5043 a b)) (p9898 a b)) (p10139 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p1088 a b)) (p310 a b)) (p308 a b)) (p1180 a b)) (p5974 a b)) rfl
theorem p10683 : (c1911 a b) * TCGen.eval a b TCGen.A = (c3104 a b) := tc_inv a b (p10682 a b)
theorem p10684 : (c3000 a b) * TCGen.eval a b TCGen.a = (c3295 a b) := rfl
theorem p10685 : (c3295 a b) * TCGen.eval a b TCGen.A = (c3000 a b) := tc_inv a b (p10684 a b)
theorem p10686 : (c3295 a b) * TCGen.eval a b TCGen.B = (c3296 a b) := rfl
theorem p10687 : (c3296 a b) * TCGen.eval a b TCGen.b = (c3295 a b) := tc_inv a b (p10686 a b)
theorem p10688 : (c3296 a b) * TCGen.eval a b TCGen.a = (c3297 a b) := rfl
theorem p10689 : (c3297 a b) * TCGen.eval a b TCGen.A = (c3296 a b) := tc_inv a b (p10688 a b)
theorem p10690 : (c3297 a b) * TCGen.eval a b TCGen.a = (c3298 a b) := rfl
theorem p10691 : (c3298 a b) * TCGen.eval a b TCGen.A = (c3297 a b) := tc_inv a b (p10690 a b)
theorem p10692 : (c3298 a b) * TCGen.eval a b TCGen.a = (c3299 a b) := rfl
theorem p10693 : (c3299 a b) * TCGen.eval a b TCGen.A = (c3298 a b) := tc_inv a b (p10692 a b)
theorem p10694 : (c3299 a b) * TCGen.eval a b TCGen.B = (c3300 a b) := rfl
theorem p10695 : (c3300 a b) * TCGen.eval a b TCGen.b = (c3299 a b) := tc_inv a b (p10694 a b)
theorem p10696 : (c3300 a b) * TCGen.eval a b TCGen.a = (c2495 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p8513 a b)) (p155 a b)) (p157 a b)) (p1256 a b)) (p1258 a b)) (p9834 a b)) (p10684 a b)) (p10686 a b)) (p10688 a b)) (p10690 a b)) (p10692 a b)) (p10694 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p1123 a b)) (p1113 a b)) (p8172 a b)) rfl
theorem p10697 : (c2495 a b) * TCGen.eval a b TCGen.A = (c3300 a b) := tc_inv a b (p10696 a b)
theorem p10698 : (c3131 a b) * TCGen.eval a b TCGen.A = (c3301 a b) := rfl
theorem p10699 : (c3301 a b) * TCGen.eval a b TCGen.a = (c3131 a b) := tc_inv a b (p10698 a b)
theorem p10701 : (c3135 a b) * TCGen.eval a b TCGen.a = (c3302 a b) := rfl
theorem p10702 : (c3302 a b) * TCGen.eval a b TCGen.A = (c3135 a b) := tc_inv a b (p10701 a b)
theorem p10703 : (c3302 a b) * TCGen.eval a b TCGen.b = (c3303 a b) := rfl
theorem p10704 : (c3303 a b) * TCGen.eval a b TCGen.B = (c3302 a b) := tc_inv a b (p10703 a b)
theorem p10705 : (c3303 a b) * TCGen.eval a b TCGen.b = (c3304 a b) := rfl
theorem p10706 : (c3304 a b) * TCGen.eval a b TCGen.B = (c3303 a b) := tc_inv a b (p10705 a b)
theorem p10707 : (c3304 a b) * TCGen.eval a b TCGen.a = (c3305 a b) := rfl
theorem p10708 : (c3305 a b) * TCGen.eval a b TCGen.A = (c3304 a b) := tc_inv a b (p10707 a b)
theorem p10709 : (c3305 a b) * TCGen.eval a b TCGen.a = (c3207 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p8513 a b)) (p155 a b)) (p8550 a b)) (p10126 a b)) (p10241 a b)) (p10701 a b)) (p10703 a b)) (p10705 a b)) (p10707 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p1088 a b)) (p310 a b)) (p308 a b)) (p1177 a b)) (p3237 a b)) (p10463 a b)) rfl
theorem p10710 : (c3207 a b) * TCGen.eval a b TCGen.A = (c3305 a b) := tc_inv a b (p10709 a b)
theorem p10711 : (c3302 a b) * TCGen.eval a b TCGen.B = (c3306 a b) := rfl
theorem p10712 : (c3306 a b) * TCGen.eval a b TCGen.b = (c3302 a b) := tc_inv a b (p10711 a b)
theorem p10713 : (c3306 a b) * TCGen.eval a b TCGen.B = (c3307 a b) := rfl
theorem p10714 : (c3307 a b) * TCGen.eval a b TCGen.b = (c3306 a b) := tc_inv a b (p10713 a b)
theorem p10715 : (c3307 a b) * TCGen.eval a b TCGen.a = (c3308 a b) := rfl
theorem p10716 : (c3308 a b) * TCGen.eval a b TCGen.A = (c3307 a b) := tc_inv a b (p10715 a b)
theorem p10717 : (c3308 a b) * TCGen.eval a b TCGen.a = (c3202 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p8513 a b)) (p155 a b)) (p8534 a b)) (p10232 a b)) (p10241 a b)) (p10701 a b)) (p10711 a b)) (p10713 a b)) (p10715 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p1123 a b)) (p1019 a b)) (p308 a b)) (p1177 a b)) (p10449 a b)) (p10451 a b)) rfl
theorem p10718 : (c3202 a b) * TCGen.eval a b TCGen.A = (c3308 a b) := tc_inv a b (p10717 a b)
theorem p10719 : (c2834 a b) * TCGen.eval a b TCGen.a = (c3309 a b) := rfl
theorem p10721 : (c3309 a b) * TCGen.eval a b TCGen.b = (c3310 a b) := rfl
theorem p10722 : (c3310 a b) * TCGen.eval a b TCGen.B = (c3309 a b) := tc_inv a b (p10721 a b)
theorem p10723 : (c3310 a b) * TCGen.eval a b TCGen.a = (c3311 a b) := rfl
theorem p10724 : (c3311 a b) * TCGen.eval a b TCGen.A = (c3310 a b) := tc_inv a b (p10723 a b)
theorem p10725 : (c3311 a b) * TCGen.eval a b TCGen.B = (c3312 a b) := rfl
theorem p10726 : (c3312 a b) * TCGen.eval a b TCGen.b = (c3311 a b) := tc_inv a b (p10725 a b)
theorem p10727 : (c3312 a b) * TCGen.eval a b TCGen.a = (c2487 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p8513 a b)) (p154 a b)) (p8491 a b)) (p647 a b)) (p466 a b)) (p654 a b)) (p9153 a b)) (p9325 a b)) (p10719 a b)) (p10721 a b)) (p10723 a b)) (p10725 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p1123 a b)) (p1113 a b)) (p8152 a b)) rfl
theorem p10728 : (c2487 a b) * TCGen.eval a b TCGen.A = (c3312 a b) := tc_inv a b (p10727 a b)
theorem p10729 : (c2616 a b) * TCGen.eval a b TCGen.b = (c3313 a b) := rfl
theorem p10730 : (c3313 a b) * TCGen.eval a b TCGen.B = (c2616 a b) := tc_inv a b (p10729 a b)
theorem p10731 : (c3313 a b) * TCGen.eval a b TCGen.a = (c3314 a b) := rfl
theorem p10732 : (c3314 a b) * TCGen.eval a b TCGen.A = (c3313 a b) := tc_inv a b (p10731 a b)
theorem p10733 : (c3314 a b) * TCGen.eval a b TCGen.b = (c1030 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p8513 a b)) (p154 a b)) (p152 a b)) (p4119 a b)) (p8575 a b)) (p8617 a b)) (p8619 a b)) (p10729 a b)) (p10731 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p1088 a b)) (p1066 a b)) (p1094 a b)) (p1198 a b)) (p3116 a b)) (p3063 a b)) rfl
theorem p10734 : (c1030 a b) * TCGen.eval a b TCGen.B = (c3314 a b) := tc_inv a b (p10733 a b)
theorem p10735 : (c691 a b) * TCGen.eval a b TCGen.B = (c3315 a b) := rfl
theorem p10736 : (c3315 a b) * TCGen.eval a b TCGen.b = (c691 a b) := tc_inv a b (p10735 a b)
theorem p10737 : (c3315 a b) * TCGen.eval a b TCGen.a = (c3316 a b) := rfl
theorem p10738 : (c3316 a b) * TCGen.eval a b TCGen.A = (c3315 a b) := tc_inv a b (p10737 a b)
theorem p10739 : (c3316 a b) * TCGen.eval a b TCGen.b = (c3317 a b) := rfl
theorem p10741 : (c3317 a b) * TCGen.eval a b TCGen.A = (c3318 a b) := rfl
theorem p10743 : (c3318 a b) * TCGen.eval a b TCGen.B = (c3319 a b) := rfl
theorem p10745 : (c3319 a b) * TCGen.eval a b TCGen.a = (c415 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p8513 a b)) (p154 a b)) (p152 a b)) (p365 a b)) (p367 a b)) (p2076 a b)) (p2074 a b)) (p10735 a b)) (p10737 a b)) (p10739 a b)) (p10741 a b)) (p10743 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p1123 a b)) (p1132 a b)) (p1140 a b)) rfl
theorem p10746 : (c415 a b) * TCGen.eval a b TCGen.A = (c3319 a b) := tc_inv a b (p10745 a b)
theorem p10747 : (c3062 a b) * TCGen.eval a b TCGen.b = (c3320 a b) := rfl
theorem p10748 : (c3320 a b) * TCGen.eval a b TCGen.B = (c3062 a b) := tc_inv a b (p10747 a b)
theorem p10749 : (c3320 a b) * TCGen.eval a b TCGen.a = (c3321 a b) := rfl
theorem p10751 : (c3321 a b) * TCGen.eval a b TCGen.b = (c2486 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p8513 a b)) (p154 a b)) (p8497 a b)) (p1027 a b)) (p1226 a b)) (p1228 a b)) (p10026 a b)) (p10747 a b)) (p10749 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c65 a b)) (p1088 a b)) (p310 a b)) (p1018 a b)) (p1113 a b)) (p8152 a b)) (p8150 a b)) rfl
theorem p10753 : (c1266 a b) * TCGen.eval a b TCGen.a = (c3322 a b) := rfl
theorem p10754 : (c3322 a b) * TCGen.eval a b TCGen.A = (c1266 a b) := tc_inv a b (p10753 a b)
theorem p10755 : (c3322 a b) * TCGen.eval a b TCGen.a = (c3323 a b) := rfl
theorem p10756 : (c3323 a b) * TCGen.eval a b TCGen.A = (c3322 a b) := tc_inv a b (p10755 a b)
theorem p10757 : (c3323 a b) * TCGen.eval a b TCGen.b = (c1356 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p166 a b)) (p42 a b)) (p167 a b)) (p171 a b)) (p606 a b)) (p3779 a b)) (p10753 a b)) (p10755 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p562 a b)) (p785 a b)) (p4072 a b)) rfl
theorem p10758 : (c1356 a b) * TCGen.eval a b TCGen.B = (c3323 a b) := tc_inv a b (p10757 a b)
theorem p10759 : (c1258 a b) * TCGen.eval a b TCGen.B = (c3324 a b) := rfl
theorem p10761 : (c3324 a b) * TCGen.eval a b TCGen.a = (c3325 a b) := rfl
theorem p10762 : (c3325 a b) * TCGen.eval a b TCGen.A = (c3324 a b) := tc_inv a b (p10761 a b)
theorem p10763 : (c3325 a b) * TCGen.eval a b TCGen.a = (c1261 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p166 a b)) (p42 a b)) (p524 a b)) (p526 a b)) (p3756 a b)) (p10759 a b)) (p10761 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p504 a b)) (p491 a b)) (p488 a b)) (p8555 a b)) rfl
theorem p10764 : (c1261 a b) * TCGen.eval a b TCGen.A = (c3325 a b) := tc_inv a b (p10763 a b)
theorem p10765 : (c1198 a b) * TCGen.eval a b TCGen.a = (c3326 a b) := rfl
theorem p10766 : (c3326 a b) * TCGen.eval a b TCGen.A = (c1198 a b) := tc_inv a b (p10765 a b)
theorem p10767 : (c3326 a b) * TCGen.eval a b TCGen.B = (c3327 a b) := rfl
theorem p10769 : (c3327 a b) * TCGen.eval a b TCGen.a = (c3328 a b) := rfl
theorem p10771 : (c3328 a b) * TCGen.eval a b TCGen.a = (c212 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p166 a b)) (p42 a b)) (p44 a b)) (p3557 a b)) (p3559 a b)) (p3561 a b)) (p10765 a b)) (p10767 a b)) (p10769 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p504 a b)) (p491 a b)) (p488 a b)) (p8552 a b)) (p546 a b)) (p548 a b)) rfl
theorem p10773 : (c1202 a b) * TCGen.eval a b TCGen.a = (c3329 a b) := rfl
theorem p10774 : (c3329 a b) * TCGen.eval a b TCGen.A = (c1202 a b) := tc_inv a b (p10773 a b)
theorem p10775 : (c3329 a b) * TCGen.eval a b TCGen.b = (c3330 a b) := rfl
theorem p10777 : (c3330 a b) * TCGen.eval a b TCGen.b = (c3331 a b) := rfl
theorem p10779 : (c3331 a b) * TCGen.eval a b TCGen.a = (c3332 a b) := rfl
theorem p10781 : (c3332 a b) * TCGen.eval a b TCGen.a = (c3333 a b) := rfl
theorem p10782 : (c3333 a b) * TCGen.eval a b TCGen.A = (c3332 a b) := tc_inv a b (p10781 a b)
theorem p10783 : (c3333 a b) * TCGen.eval a b TCGen.b = (c3334 a b) := rfl
theorem p10784 : (c3334 a b) * TCGen.eval a b TCGen.B = (c3333 a b) := tc_inv a b (p10783 a b)
theorem p10785 : (c3334 a b) * TCGen.eval a b TCGen.b = (c3335 a b) := rfl
theorem p10786 : (c3335 a b) * TCGen.eval a b TCGen.B = (c3334 a b) := tc_inv a b (p10785 a b)
theorem p10787 : (c3335 a b) * TCGen.eval a b TCGen.a = (c1338 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p166 a b)) (p42 a b)) (p167 a b)) (p3586 a b)) (p3614 a b)) (p10773 a b)) (p10775 a b)) (p10777 a b)) (p10779 a b)) (p10781 a b)) (p10783 a b)) (p10785 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p562 a b)) (p833 a b)) (p3995 a b)) rfl
theorem p10788 : (c1338 a b) * TCGen.eval a b TCGen.A = (c3335 a b) := tc_inv a b (p10787 a b)
theorem p10789 : (c3329 a b) * TCGen.eval a b TCGen.B = (c3336 a b) := rfl
theorem p10791 : (c3336 a b) * TCGen.eval a b TCGen.B = (c3337 a b) := rfl
theorem p10793 : (c3337 a b) * TCGen.eval a b TCGen.a = (c3338 a b) := rfl
theorem p10795 : (c3338 a b) * TCGen.eval a b TCGen.a = (c3339 a b) := rfl
theorem p10796 : (c3339 a b) * TCGen.eval a b TCGen.A = (c3338 a b) := tc_inv a b (p10795 a b)
theorem p10797 : (c3339 a b) * TCGen.eval a b TCGen.B = (c3340 a b) := rfl
theorem p10798 : (c3340 a b) * TCGen.eval a b TCGen.b = (c3339 a b) := tc_inv a b (p10797 a b)
theorem p10799 : (c3340 a b) * TCGen.eval a b TCGen.B = (c3335 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p166 a b)) (p42 a b)) (p524 a b)) (p594 a b)) (p3614 a b)) (p10773 a b)) (p10789 a b)) (p10791 a b)) (p10793 a b)) (p10795 a b)) (p10797 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p504 a b)) (p4011 a b)) (p3995 a b)) (p10788 a b)) rfl
theorem p10800 : (c3335 a b) * TCGen.eval a b TCGen.b = (c3340 a b) := tc_inv a b (p10799 a b)
theorem p10801 : (c1725 a b) * TCGen.eval a b TCGen.b = (c3341 a b) := rfl
theorem p10803 : (c3341 a b) * TCGen.eval a b TCGen.a = (c3342 a b) := rfl
theorem p10804 : (c3342 a b) * TCGen.eval a b TCGen.A = (c3341 a b) := tc_inv a b (p10803 a b)
theorem p10805 : (c3342 a b) * TCGen.eval a b TCGen.B = (c3343 a b) := rfl
theorem p10806 : (c3343 a b) * TCGen.eval a b TCGen.b = (c3342 a b) := tc_inv a b (p10805 a b)
theorem p10807 : (c3343 a b) * TCGen.eval a b TCGen.a = (c3344 a b) := rfl
theorem p10808 : (c3344 a b) * TCGen.eval a b TCGen.A = (c3343 a b) := tc_inv a b (p10807 a b)
theorem p10809 : (c3344 a b) * TCGen.eval a b TCGen.b = (c3345 a b) := rfl
theorem p10810 : (c3345 a b) * TCGen.eval a b TCGen.B = (c3344 a b) := tc_inv a b (p10809 a b)
theorem p10811 : (c3345 a b) * TCGen.eval a b TCGen.a = (c3008 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p166 a b)) (p187 a b)) (p189 a b)) (p400 a b)) (p5356 a b)) (p10801 a b)) (p10803 a b)) (p10805 a b)) (p10807 a b)) (p10809 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p504 a b)) (p491 a b)) (p4022 a b)) (p8585 a b)) (p9885 a b)) rfl
theorem p10812 : (c3008 a b) * TCGen.eval a b TCGen.A = (c3345 a b) := tc_inv a b (p10811 a b)
theorem p10813 : (c1259 a b) * TCGen.eval a b TCGen.b = (c3346 a b) := rfl
theorem p10814 : (c3346 a b) * TCGen.eval a b TCGen.B = (c1259 a b) := tc_inv a b (p10813 a b)
theorem p10815 : (c3346 a b) * TCGen.eval a b TCGen.A = (c3347 a b) := rfl
theorem p10816 : (c3347 a b) * TCGen.eval a b TCGen.a = (c3346 a b) := tc_inv a b (p10815 a b)
theorem p10817 : (c3347 a b) * TCGen.eval a b TCGen.b = (c3348 a b) := rfl
theorem p10818 : (c3348 a b) * TCGen.eval a b TCGen.B = (c3347 a b) := tc_inv a b (p10817 a b)
theorem p10819 : (c3348 a b) * TCGen.eval a b TCGen.a = (c3349 a b) := rfl
theorem p10820 : (c3349 a b) * TCGen.eval a b TCGen.A = (c3348 a b) := tc_inv a b (p10819 a b)
theorem p10821 : (c3349 a b) * TCGen.eval a b TCGen.b = (c3350 a b) := rfl
theorem p10822 : (c3350 a b) * TCGen.eval a b TCGen.B = (c3349 a b) := tc_inv a b (p10821 a b)
theorem p10823 : (c3350 a b) * TCGen.eval a b TCGen.A = (c3351 a b) := rfl
theorem p10824 : (c3351 a b) * TCGen.eval a b TCGen.a = (c3350 a b) := tc_inv a b (p10823 a b)
theorem p10825 : (c3351 a b) * TCGen.eval a b TCGen.b = (c1294 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p166 a b)) (p187 a b)) (p373 a b)) (p673 a b)) (p3758 a b)) (p10813 a b)) (p10815 a b)) (p10817 a b)) (p10819 a b)) (p10821 a b)) (p10823 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p562 a b)) (p564 a b)) (p3878 a b)) (p3874 a b)) rfl
theorem p10826 : (c1294 a b) * TCGen.eval a b TCGen.B = (c3351 a b) := tc_inv a b (p10825 a b)
theorem p10827 : (c1634 a b) * TCGen.eval a b TCGen.b = (c3352 a b) := rfl
theorem p10828 : (c3352 a b) * TCGen.eval a b TCGen.B = (c1634 a b) := tc_inv a b (p10827 a b)
theorem p10829 : (c3352 a b) * TCGen.eval a b TCGen.A = (c3353 a b) := rfl
theorem p10830 : (c3353 a b) * TCGen.eval a b TCGen.a = (c3352 a b) := tc_inv a b (p10829 a b)
theorem p10831 : (c3353 a b) * TCGen.eval a b TCGen.B = (c3354 a b) := rfl
theorem p10832 : (c3354 a b) * TCGen.eval a b TCGen.b = (c3353 a b) := tc_inv a b (p10831 a b)
theorem p10833 : (c3354 a b) * TCGen.eval a b TCGen.a = (c3355 a b) := rfl
theorem p10834 : (c3355 a b) * TCGen.eval a b TCGen.A = (c3354 a b) := tc_inv a b (p10833 a b)
theorem p10835 : (c3355 a b) * TCGen.eval a b TCGen.b = (c3356 a b) := rfl
theorem p10836 : (c3356 a b) * TCGen.eval a b TCGen.B = (c3355 a b) := tc_inv a b (p10835 a b)
theorem p10837 : (c3356 a b) * TCGen.eval a b TCGen.A = (c3357 a b) := rfl
theorem p10838 : (c3357 a b) * TCGen.eval a b TCGen.a = (c3356 a b) := tc_inv a b (p10837 a b)
theorem p10839 : (c3357 a b) * TCGen.eval a b TCGen.B = (c2999 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p166 a b)) (p187 a b)) (p373 a b)) (p663 a b)) (p5054 a b)) (p10827 a b)) (p10829 a b)) (p10831 a b)) (p10833 a b)) (p10835 a b)) (p10837 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p504 a b)) (p544 a b)) (p4101 a b)) (p9833 a b)) rfl
theorem p10840 : (c2999 a b) * TCGen.eval a b TCGen.b = (c3357 a b) := tc_inv a b (p10839 a b)
theorem p10841 : (c1354 a b) * TCGen.eval a b TCGen.B = (c3358 a b) := rfl
theorem p10843 : (c3358 a b) * TCGen.eval a b TCGen.B = (c296 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p166 a b)) (p41 a b)) (p56 a b)) (p383 a b)) (p189 a b)) (p400 a b)) (p6414 a b)) (p393 a b)) (p4061 a b)) (p10841 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c67 a b)) (p504 a b)) (p4011 a b)) (p832 a b)) (p785 a b)) (p783 a b)) rfl
theorem p10844 : (c296 a b) * TCGen.eval a b TCGen.b = (c3358 a b) := tc_inv a b (p10843 a b)
theorem p10845 : (c974 a b) * TCGen.eval a b TCGen.B = (c3359 a b) := rfl
theorem p10846 : (c3359 a b) * TCGen.eval a b TCGen.b = (c974 a b) := tc_inv a b (p10845 a b)
theorem p10847 : (c3359 a b) * TCGen.eval a b TCGen.a = (c1275 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p171 a b)) (p3601 a b)) (p2921 a b)) (p10845 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p3586 a b)) (p3576 a b)) (p3816 a b)) rfl
theorem p10848 : (c1275 a b) * TCGen.eval a b TCGen.A = (c3359 a b) := tc_inv a b (p10847 a b)
theorem p10849 : (c1001 a b) * TCGen.eval a b TCGen.B = (c3360 a b) := rfl
theorem p10850 : (c3360 a b) * TCGen.eval a b TCGen.b = (c1001 a b) := tc_inv a b (p10849 a b)
theorem p10851 : (c3360 a b) * TCGen.eval a b TCGen.a = (c3361 a b) := rfl
theorem p10852 : (c3361 a b) * TCGen.eval a b TCGen.A = (c3360 a b) := tc_inv a b (p10851 a b)
theorem p10853 : (c3361 a b) * TCGen.eval a b TCGen.a = (c1301 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p171 a b)) (p606 a b)) (p1255 a b)) (p2939 a b)) (p2991 a b)) (p10849 a b)) (p10851 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p3586 a b)) (p3576 a b)) (p3864 a b)) (p3894 a b)) rfl
theorem p10854 : (c1301 a b) * TCGen.eval a b TCGen.A = (c3361 a b) := tc_inv a b (p10853 a b)
theorem p10855 : (c2780 a b) * TCGen.eval a b TCGen.b = (c1214 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p171 a b)) (p186 a b)) (p605 a b)) (p1696 a b)) (p2913 a b)) (p9192 a b)) (p9190 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p168 a b)) (p524 a b)) (p821 a b)) (p3658 a b)) rfl
theorem p10856 : (c2780 a b) = (c1330 a b) := tc_col_i a b (p10855 a b) (p4218 a b) rfl
theorem p10857 : (c1330 a b) = (c2780 a b) := tc_sym (p10856 a b)
theorem p10858 : (c2780 a b) = (c1330 a b) := tc_sym (p10857 a b)
theorem p10859 : (c1330 a b) = (c2780 a b) := tc_sym (p10858 a b)
theorem p10860 : (c1505 a b) = (c2781 a b) := tc_col a b (p10859 a b) (p4534 a b) (p9189 a b)
theorem p10861 : (c2781 a b) = (c1505 a b) := tc_sym (p10860 a b)
theorem p10862 : (c1330 a b) = (c2780 a b) := tc_sym (p10858 a b)
theorem p10863 : (c312 a b) = (c2779 a b) := tc_col a b (p10862 a b) (p3961 a b) (p9188 a b)
theorem p10864 : (c2779 a b) = (c312 a b) := tc_sym (p10863 a b)
theorem p10865 : (c1505 a b) = (c2781 a b) := tc_sym (p10861 a b)
theorem p10866 : (c1505 a b) * TCGen.eval a b TCGen.B = (c971 a b) := tc_cong a b (p10865 a b) (p9191 a b) rfl
theorem p10868 : (c312 a b) = (c2779 a b) := tc_sym (p10864 a b)
theorem p10869 : (c312 a b) * TCGen.eval a b TCGen.A = (c2778 a b) := tc_cong a b (p10868 a b) (p9186 a b) rfl
theorem p10870 : (c2778 a b) * TCGen.eval a b TCGen.a = (c312 a b) := tc_inv a b (p10869 a b)
theorem p10871 : (c584 a b) * TCGen.eval a b TCGen.B = (c1505 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p171 a b)) (p3601 a b)) (p602 a b)) (p1696 a b)) (p1694 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p3586 a b)) (p595 a b)) (p821 a b)) (p819 a b)) (p3962 a b)) (p4534 a b)) rfl
theorem p10872 : (c584 a b) = (c1504 a b) := tc_col_i a b (p10871 a b) (p4532 a b) rfl
theorem p10873 : (c1504 a b) = (c584 a b) := tc_sym (p10872 a b)
theorem p10874 : (c584 a b) = (c1504 a b) := tc_sym (p10873 a b)
theorem p10875 : (c584 a b) * TCGen.eval a b TCGen.a = (c1503 a b) := tc_cong a b (p10874 a b) (p4530 a b) rfl
theorem p10877 : (c584 a b) = (c1504 a b) := tc_sym (p10873 a b)
theorem p10878 : (c584 a b) * TCGen.eval a b TCGen.B = (c1505 a b) := tc_cong a b (p10877 a b) (p4531 a b) rfl
theorem p10880 : (c956 a b) * TCGen.eval a b TCGen.a = (c3362 a b) := rfl
theorem p10881 : (c3362 a b) * TCGen.eval a b TCGen.A = (c956 a b) := tc_inv a b (p10880 a b)
theorem p10882 : (c3362 a b) * TCGen.eval a b TCGen.B = (c3363 a b) := rfl
theorem p10884 : (c3363 a b) * TCGen.eval a b TCGen.a = (c3364 a b) := rfl
theorem p10885 : (c3364 a b) * TCGen.eval a b TCGen.A = (c3363 a b) := tc_inv a b (p10884 a b)
theorem p10886 : (c3364 a b) * TCGen.eval a b TCGen.a = (c3365 a b) := rfl
theorem p10887 : (c3365 a b) * TCGen.eval a b TCGen.A = (c3364 a b) := tc_inv a b (p10886 a b)
theorem p10888 : (c3365 a b) * TCGen.eval a b TCGen.a = (c3366 a b) := rfl
theorem p10889 : (c3366 a b) * TCGen.eval a b TCGen.A = (c3365 a b) := tc_inv a b (p10888 a b)
theorem p10890 : (c3366 a b) * TCGen.eval a b TCGen.B = (c3367 a b) := rfl
theorem p10891 : (c3367 a b) * TCGen.eval a b TCGen.b = (c3366 a b) := tc_inv a b (p10890 a b)
theorem p10892 : (c3367 a b) * TCGen.eval a b TCGen.a = (c1292 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p171 a b)) (p606 a b)) (p3549 a b)) (p3551 a b)) (p2844 a b)) (p2846 a b)) (p10880 a b)) (p10882 a b)) (p10884 a b)) (p10886 a b)) (p10888 a b)) (p10890 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p3586 a b)) (p3576 a b)) (p3864 a b)) rfl
theorem p10893 : (c1292 a b) * TCGen.eval a b TCGen.A = (c3367 a b) := tc_inv a b (p10892 a b)
theorem p10894 : (c3322 a b) * TCGen.eval a b TCGen.b = (c3368 a b) := rfl
theorem p10895 : (c3368 a b) * TCGen.eval a b TCGen.B = (c3322 a b) := tc_inv a b (p10894 a b)
theorem p10896 : (c3368 a b) * TCGen.eval a b TCGen.A = (c3369 a b) := rfl
theorem p10897 : (c3369 a b) * TCGen.eval a b TCGen.a = (c3368 a b) := tc_inv a b (p10896 a b)
theorem p10898 : (c3368 a b) * TCGen.eval a b TCGen.a = (c597 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p171 a b)) (p606 a b)) (p3779 a b)) (p3777 a b)) (p3776 a b)) (p10753 a b)) (p10894 a b)) (p10896 a b)) (p10897 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p171 a b)) (p3601 a b)) (p3607 a b)) (p6575 a b)) (p6574 a b)) (p1815 a b)) rfl
theorem p10899 : (c597 a b) * TCGen.eval a b TCGen.A = (c3368 a b) := tc_inv a b (p10898 a b)
theorem p10900 : (c1266 a b) * TCGen.eval a b TCGen.b = (c3370 a b) := rfl
theorem p10901 : (c3370 a b) * TCGen.eval a b TCGen.B = (c1266 a b) := tc_inv a b (p10900 a b)
theorem p10902 : (c3370 a b) * TCGen.eval a b TCGen.a = (c3371 a b) := rfl
theorem p10903 : (c3371 a b) * TCGen.eval a b TCGen.A = (c3370 a b) := tc_inv a b (p10902 a b)
theorem p10904 : (c3371 a b) * TCGen.eval a b TCGen.a = (c3372 a b) := rfl
theorem p10905 : (c3372 a b) * TCGen.eval a b TCGen.A = (c3371 a b) := tc_inv a b (p10904 a b)
theorem p10906 : (c3372 a b) * TCGen.eval a b TCGen.b = (c3373 a b) := rfl
theorem p10907 : (c3373 a b) * TCGen.eval a b TCGen.B = (c3372 a b) := tc_inv a b (p10906 a b)
theorem p10908 : (c3373 a b) * TCGen.eval a b TCGen.b = (c3374 a b) := rfl
theorem p10909 : (c3374 a b) * TCGen.eval a b TCGen.B = (c3373 a b) := tc_inv a b (p10908 a b)
theorem p10910 : (c3374 a b) * TCGen.eval a b TCGen.a = (c3375 a b) := rfl
theorem p10911 : (c3375 a b) * TCGen.eval a b TCGen.A = (c3374 a b) := tc_inv a b (p10910 a b)
theorem p10912 : (c3375 a b) * TCGen.eval a b TCGen.a = (c3376 a b) := rfl
theorem p10913 : (c3376 a b) * TCGen.eval a b TCGen.A = (c3375 a b) := tc_inv a b (p10912 a b)
theorem p10914 : (c3376 a b) * TCGen.eval a b TCGen.b = (c1263 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p171 a b)) (p606 a b)) (p3779 a b)) (p10900 a b)) (p10902 a b)) (p10904 a b)) (p10906 a b)) (p10908 a b)) (p10910 a b)) (p10912 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p168 a b)) (p524 a b)) (p821 a b)) (p3655 a b)) (p3771 a b)) rfl
theorem p10915 : (c1263 a b) * TCGen.eval a b TCGen.B = (c3376 a b) := tc_inv a b (p10914 a b)
theorem p10916 : (c460 a b) * TCGen.eval a b TCGen.B = (c3377 a b) := rfl
theorem p10917 : (c3377 a b) * TCGen.eval a b TCGen.b = (c460 a b) := tc_inv a b (p10916 a b)
theorem p10918 : (c3377 a b) * TCGen.eval a b TCGen.a = (c3378 a b) := rfl
theorem p10920 : (c3378 a b) * TCGen.eval a b TCGen.a = (c3379 a b) := rfl
theorem p10922 : (c3379 a b) * TCGen.eval a b TCGen.B = (c3380 a b) := rfl
theorem p10924 : (c3380 a b) * TCGen.eval a b TCGen.B = (c3381 a b) := rfl
theorem p10925 : (c3381 a b) * TCGen.eval a b TCGen.b = (c3380 a b) := tc_inv a b (p10924 a b)
theorem p10926 : (c3381 a b) * TCGen.eval a b TCGen.a = (c3382 a b) := rfl
theorem p10927 : (c3382 a b) * TCGen.eval a b TCGen.A = (c3381 a b) := tc_inv a b (p10926 a b)
theorem p10928 : (c3382 a b) * TCGen.eval a b TCGen.a = (c3383 a b) := rfl
theorem p10929 : (c3383 a b) * TCGen.eval a b TCGen.A = (c3382 a b) := tc_inv a b (p10928 a b)
theorem p10930 : (c3383 a b) * TCGen.eval a b TCGen.B = (c3384 a b) := rfl
theorem p10931 : (c3384 a b) * TCGen.eval a b TCGen.b = (c3383 a b) := tc_inv a b (p10930 a b)
theorem p10932 : (c3384 a b) * TCGen.eval a b TCGen.B = (c1216 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p171 a b)) (p606 a b)) (p1255 a b)) (p10916 a b)) (p10918 a b)) (p10920 a b)) (p10922 a b)) (p10924 a b)) (p10926 a b)) (p10928 a b)) (p10930 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p3586 a b)) (p595 a b)) (p821 a b)) (p3655 a b)) rfl
theorem p10933 : (c1216 a b) * TCGen.eval a b TCGen.b = (c3384 a b) := tc_inv a b (p10932 a b)
theorem p10934 : (c919 a b) * TCGen.eval a b TCGen.b = (c3385 a b) := rfl
theorem p10935 : (c3385 a b) * TCGen.eval a b TCGen.B = (c919 a b) := tc_inv a b (p10934 a b)
theorem p10936 : (c3385 a b) * TCGen.eval a b TCGen.a = (c3386 a b) := rfl
theorem p10937 : (c3386 a b) * TCGen.eval a b TCGen.A = (c3385 a b) := tc_inv a b (p10936 a b)
theorem p10938 : (c3386 a b) * TCGen.eval a b TCGen.b = (c1398 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p171 a b)) (p186 a b)) (p182 a b)) (p1903 a b)) (p2663 a b)) (p2745 a b)) (p2747 a b)) (p10934 a b)) (p10936 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p168 a b)) (p44 a b)) (p3557 a b)) (p3676 a b)) (p3845 a b)) (p4173 a b)) rfl
theorem p10939 : (c1398 a b) * TCGen.eval a b TCGen.B = (c3386 a b) := tc_inv a b (p10938 a b)
theorem p10940 : (c2583 a b) * TCGen.eval a b TCGen.B = (c3387 a b) := rfl
theorem p10942 : (c3387 a b) * TCGen.eval a b TCGen.a = (c1205 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p171 a b)) (p186 a b)) (p182 a b)) (p364 a b)) (p2646 a b)) (p3019 a b)) (p9024 a b)) (p9764 a b)) (p3932 a b)) (p4724 a b)) (p8447 a b)) (p10940 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p3586 a b)) (p3614 a b)) (p3622 a b)) rfl
theorem p10944 : (c1236 a b) * TCGen.eval a b TCGen.b = (c3388 a b) := rfl
theorem p10945 : (c3388 a b) * TCGen.eval a b TCGen.B = (c1236 a b) := tc_inv a b (p10944 a b)
theorem p10946 : (c3388 a b) * TCGen.eval a b TCGen.b = (c3389 a b) := rfl
theorem p10947 : (c3389 a b) * TCGen.eval a b TCGen.B = (c3388 a b) := tc_inv a b (p10946 a b)
theorem p10948 : (c3389 a b) * TCGen.eval a b TCGen.a = (c3390 a b) := rfl
theorem p10949 : (c3390 a b) * TCGen.eval a b TCGen.A = (c3389 a b) := tc_inv a b (p10948 a b)
theorem p10950 : (c3390 a b) * TCGen.eval a b TCGen.b = (c1270 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p171 a b)) (p186 a b)) (p605 a b)) (p603 a b)) (p2921 a b)) (p3704 a b)) (p10944 a b)) (p10946 a b)) (p10948 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c68 a b)) (p168 a b)) (p524 a b)) (p594 a b)) (p3576 a b)) (p3806 a b)) (p3804 a b)) rfl
theorem p10951 : (c1270 a b) * TCGen.eval a b TCGen.B = (c3390 a b) := tc_inv a b (p10950 a b)
theorem p10952 : (c1275 a b) * TCGen.eval a b TCGen.a = (c3391 a b) := rfl
theorem p10955 : (c3359 a b) * TCGen.eval a b TCGen.B = (c3392 a b) := rfl
theorem p10956 : (c3392 a b) * TCGen.eval a b TCGen.b = (c3359 a b) := tc_inv a b (p10955 a b)
theorem p10958 : (c1335 a b) * TCGen.eval a b TCGen.b = (c954 a b) := tc_ded a b [TCGen.b, TCGen.b] [TCGen.B] [TCGen.b] TCGen.b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p3685 a b)) (p3975 a b)) (path_step a b (path_nil a b (c69 a b)) (p3551 a b)) rfl
theorem p10959 : (c1335 a b) = (c1326 a b) := tc_col_i a b (p10958 a b) (p3952 a b) rfl
theorem p10960 : (c1326 a b) = (c1335 a b) := tc_sym (p10959 a b)
theorem p10961 : (c1335 a b) = (c1326 a b) := tc_sym (p10960 a b)
theorem p10962 : (c1326 a b) = (c1335 a b) := tc_sym (p10961 a b)
theorem p10963 : (c1325 a b) = (c1227 a b) := tc_col a b (p10962 a b) (p3950 a b) (p3976 a b)
theorem p10964 : (c1227 a b) = (c1325 a b) := tc_sym (p10963 a b)
theorem p10965 : (c1325 a b) = (c1227 a b) := tc_sym (p10964 a b)
theorem p10966 : (c1227 a b) = (c1325 a b) := tc_sym (p10965 a b)
theorem p10967 : (c1225 a b) = (c1324 a b) := tc_col a b (p10966 a b) (p3683 a b) (p3948 a b)
theorem p10968 : (c1324 a b) = (c1225 a b) := tc_sym (p10967 a b)
theorem p10969 : (c1227 a b) = (c1325 a b) := tc_sym (p10965 a b)
theorem p10970 : (c1227 a b) * TCGen.eval a b TCGen.b = (c1326 a b) := tc_cong a b (p10969 a b) (p3949 a b) rfl
theorem p10971 : (c1326 a b) * TCGen.eval a b TCGen.B = (c1227 a b) := tc_inv a b (p10970 a b)
theorem p10972 : (c1225 a b) = (c1324 a b) := tc_sym (p10968 a b)
theorem p10973 : (c1332 a b) = (c1323 a b) := tc_col a b (p10972 a b) (p3966 a b) (p3946 a b)
theorem p10974 : (c1323 a b) = (c1332 a b) := tc_sym (p10973 a b)
theorem p10975 : (c1332 a b) = (c1323 a b) := tc_sym (p10974 a b)
theorem p10976 : (c1323 a b) = (c1332 a b) := tc_sym (p10975 a b)
theorem p10977 : (c1323 a b) * TCGen.eval a b TCGen.b = (c1225 a b) := tc_cong a b (p10976 a b) (p3967 a b) rfl
theorem p10978 : (c1225 a b) * TCGen.eval a b TCGen.B = (c1323 a b) := tc_inv a b (p10977 a b)
theorem p10979 : (c1203 a b) * TCGen.eval a b TCGen.a = (c3393 a b) := rfl
theorem p10980 : (c3393 a b) * TCGen.eval a b TCGen.A = (c1203 a b) := tc_inv a b (p10979 a b)
theorem p10981 : (c3393 a b) * TCGen.eval a b TCGen.b = (c1308 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p170 a b)) (p3586 a b)) (p3614 a b)) (p3616 a b)) (p10979 a b)) (path_step a b (path_step a b (path_nil a b (c69 a b)) (p3551 a b)) (p3910 a b)) rfl
theorem p10982 : (c1308 a b) * TCGen.eval a b TCGen.B = (c3393 a b) := tc_inv a b (p10981 a b)
theorem p10983 : (c987 a b) * TCGen.eval a b TCGen.a = (c3394 a b) := rfl
theorem p10984 : (c3394 a b) * TCGen.eval a b TCGen.A = (c987 a b) := tc_inv a b (p10983 a b)
theorem p10985 : (c3394 a b) * TCGen.eval a b TCGen.a = (c3395 a b) := rfl
theorem p10986 : (c3395 a b) * TCGen.eval a b TCGen.A = (c3394 a b) := tc_inv a b (p10985 a b)
theorem p10987 : (c3395 a b) * TCGen.eval a b TCGen.B = (c1226 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p170 a b)) (p171 a b)) (p3601 a b)) (p2921 a b)) (p2923 a b)) (p3612 a b)) (p10983 a b)) (p10985 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p3685 a b)) (p3683 a b)) (p3680 a b)) rfl
theorem p10988 : (c1226 a b) * TCGen.eval a b TCGen.b = (c3395 a b) := tc_inv a b (p10987 a b)
theorem p10989 : (c1255 a b) * TCGen.eval a b TCGen.a = (c3396 a b) := rfl
theorem p10990 : (c3396 a b) * TCGen.eval a b TCGen.A = (c1255 a b) := tc_inv a b (p10989 a b)
theorem p10991 : (c3396 a b) * TCGen.eval a b TCGen.b = (c3397 a b) := rfl
theorem p10992 : (c3397 a b) * TCGen.eval a b TCGen.B = (c3396 a b) := tc_inv a b (p10991 a b)
theorem p10993 : (c3397 a b) * TCGen.eval a b TCGen.b = (c3398 a b) := rfl
theorem p10994 : (c3398 a b) * TCGen.eval a b TCGen.B = (c3397 a b) := tc_inv a b (p10993 a b)
theorem p10995 : (c3398 a b) * TCGen.eval a b TCGen.a = (c1326 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p170 a b)) (p3586 a b)) (p595 a b)) (p526 a b)) (p528 a b)) (p3748 a b)) (p10989 a b)) (p10991 a b)) (p10993 a b)) (path_step a b (path_step a b (path_nil a b (c69 a b)) (p3551 a b)) (p3952 a b)) rfl
theorem p10996 : (c1326 a b) * TCGen.eval a b TCGen.A = (c3398 a b) := tc_inv a b (p10995 a b)
theorem p10997 : (c1260 a b) * TCGen.eval a b TCGen.a = (c3399 a b) := rfl
theorem p10999 : (c3399 a b) * TCGen.eval a b TCGen.B = (c3400 a b) := rfl
theorem p11001 : (c3400 a b) * TCGen.eval a b TCGen.B = (c3398 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p170 a b)) (p168 a b)) (p524 a b)) (p526 a b)) (p3553 a b)) (p3761 a b)) (p10997 a b)) (p10999 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p3685 a b)) (p10970 a b)) (p10996 a b)) rfl
theorem p11002 : (c3398 a b) * TCGen.eval a b TCGen.b = (c3400 a b) := tc_inv a b (p11001 a b)
theorem p11003 : (c1326 a b) * TCGen.eval a b TCGen.a = (c3401 a b) := rfl
theorem p11004 : (c3401 a b) * TCGen.eval a b TCGen.A = (c1326 a b) := tc_inv a b (p11003 a b)
theorem p11006 : (c3323 a b) * TCGen.eval a b TCGen.a = (c3402 a b) := rfl
theorem p11008 : (c3402 a b) * TCGen.eval a b TCGen.b = (c3403 a b) := rfl
theorem p11010 : (c3403 a b) * TCGen.eval a b TCGen.a = (c3404 a b) := rfl
theorem p11011 : (c3404 a b) * TCGen.eval a b TCGen.A = (c3403 a b) := tc_inv a b (p11010 a b)
theorem p11012 : (c3404 a b) * TCGen.eval a b TCGen.a = (c3405 a b) := rfl
theorem p11013 : (c3405 a b) * TCGen.eval a b TCGen.A = (c3404 a b) := tc_inv a b (p11012 a b)
theorem p11014 : (c3405 a b) * TCGen.eval a b TCGen.a = (c3406 a b) := rfl
theorem p11015 : (c3406 a b) * TCGen.eval a b TCGen.A = (c3405 a b) := tc_inv a b (p11014 a b)
theorem p11016 : (c3406 a b) * TCGen.eval a b TCGen.b = (c3407 a b) := rfl
theorem p11017 : (c3407 a b) * TCGen.eval a b TCGen.B = (c3406 a b) := tc_inv a b (p11016 a b)
theorem p11018 : (c3407 a b) * TCGen.eval a b TCGen.a = (c2072 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p170 a b)) (p171 a b)) (p606 a b)) (p3779 a b)) (p10753 a b)) (p10755 a b)) (p11006 a b)) (p11008 a b)) (p11010 a b)) (p11012 a b)) (p11014 a b)) (p11016 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p3551 a b)) (p3910 a b)) (p6539 a b)) rfl
theorem p11019 : (c2072 a b) * TCGen.eval a b TCGen.A = (c3407 a b) := tc_inv a b (p11018 a b)
theorem p11020 : (c1001 a b) * TCGen.eval a b TCGen.a = (c3408 a b) := rfl
theorem p11021 : (c3408 a b) * TCGen.eval a b TCGen.A = (c1001 a b) := tc_inv a b (p11020 a b)
theorem p11022 : (c3408 a b) * TCGen.eval a b TCGen.B = (c3409 a b) := rfl
theorem p11023 : (c3409 a b) * TCGen.eval a b TCGen.b = (c3408 a b) := tc_inv a b (p11022 a b)
theorem p11024 : (c3409 a b) * TCGen.eval a b TCGen.a = (c3410 a b) := rfl
theorem p11025 : (c3410 a b) * TCGen.eval a b TCGen.A = (c3409 a b) := tc_inv a b (p11024 a b)
theorem p11026 : (c3410 a b) * TCGen.eval a b TCGen.a = (c3411 a b) := rfl
theorem p11027 : (c3411 a b) * TCGen.eval a b TCGen.A = (c3410 a b) := tc_inv a b (p11026 a b)
theorem p11028 : (c3411 a b) * TCGen.eval a b TCGen.a = (c3412 a b) := rfl
theorem p11029 : (c3412 a b) * TCGen.eval a b TCGen.A = (c3411 a b) := tc_inv a b (p11028 a b)
theorem p11030 : (c3412 a b) * TCGen.eval a b TCGen.B = (c3413 a b) := rfl
theorem p11031 : (c3413 a b) * TCGen.eval a b TCGen.b = (c3412 a b) := tc_inv a b (p11030 a b)
theorem p11032 : (c3413 a b) * TCGen.eval a b TCGen.a = (c1226 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p170 a b)) (p171 a b)) (p606 a b)) (p1255 a b)) (p2939 a b)) (p2991 a b)) (p11020 a b)) (p11022 a b)) (p11024 a b)) (p11026 a b)) (p11028 a b)) (p11030 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p3685 a b)) (p3683 a b)) (p3680 a b)) rfl
theorem p11033 : (c1226 a b) * TCGen.eval a b TCGen.A = (c3413 a b) := tc_inv a b (p11032 a b)
theorem p11034 : (c951 a b) * TCGen.eval a b TCGen.b = (c3414 a b) := rfl
theorem p11035 : (c3414 a b) * TCGen.eval a b TCGen.B = (c951 a b) := tc_inv a b (p11034 a b)
theorem p11036 : (c3414 a b) * TCGen.eval a b TCGen.a = (c3415 a b) := rfl
theorem p11037 : (c3415 a b) * TCGen.eval a b TCGen.A = (c3414 a b) := tc_inv a b (p11036 a b)
theorem p11038 : (c3415 a b) * TCGen.eval a b TCGen.a = (c3416 a b) := rfl
theorem p11039 : (c3416 a b) * TCGen.eval a b TCGen.A = (c3415 a b) := tc_inv a b (p11038 a b)
theorem p11040 : (c3416 a b) * TCGen.eval a b TCGen.b = (c3417 a b) := rfl
theorem p11041 : (c3417 a b) * TCGen.eval a b TCGen.B = (c3416 a b) := tc_inv a b (p11040 a b)
theorem p11042 : (c3417 a b) * TCGen.eval a b TCGen.b = (c3418 a b) := rfl
theorem p11043 : (c3418 a b) * TCGen.eval a b TCGen.B = (c3417 a b) := tc_inv a b (p11042 a b)
theorem p11044 : (c3418 a b) * TCGen.eval a b TCGen.a = (c3398 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p170 a b)) (p171 a b)) (p186 a b)) (p605 a b)) (p1696 a b)) (p2729 a b)) (p2834 a b)) (p11034 a b)) (p11036 a b)) (p11038 a b)) (p11040 a b)) (p11042 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p3551 a b)) (p3952 a b)) (p10996 a b)) rfl
theorem p11045 : (c3398 a b) * TCGen.eval a b TCGen.A = (c3418 a b) := tc_inv a b (p11044 a b)
theorem p11046 : (c3359 a b) * TCGen.eval a b TCGen.A = (c3419 a b) := rfl
theorem p11047 : (c3419 a b) * TCGen.eval a b TCGen.a = (c3359 a b) := tc_inv a b (p11046 a b)
theorem p11049 : (c2136 a b) * TCGen.eval a b TCGen.B = (c3420 a b) := rfl
theorem p11050 : (c3420 a b) * TCGen.eval a b TCGen.b = (c2136 a b) := tc_inv a b (p11049 a b)
theorem p11051 : (c3420 a b) * TCGen.eval a b TCGen.a = (c3421 a b) := rfl
theorem p11052 : (c3421 a b) * TCGen.eval a b TCGen.A = (c3420 a b) := tc_inv a b (p11051 a b)
theorem p11053 : (c3421 a b) * TCGen.eval a b TCGen.a = (c3422 a b) := rfl
theorem p11055 : (c3422 a b) * TCGen.eval a b TCGen.B = (c3423 a b) := rfl
theorem p11057 : (c3423 a b) * TCGen.eval a b TCGen.B = (c3418 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p170 a b)) (p171 a b)) (p3601 a b)) (p602 a b)) (p1696 a b)) (p2729 a b)) (p7744 a b)) (p11049 a b)) (p11051 a b)) (p11053 a b)) (p11055 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p3685 a b)) (p10970 a b)) (p10996 a b)) (p11045 a b)) rfl
theorem p11058 : (c3418 a b) * TCGen.eval a b TCGen.b = (c3423 a b) := tc_inv a b (p11057 a b)
theorem p11059 : (c2739 a b) * TCGen.eval a b TCGen.b = (c3424 a b) := rfl
theorem p11061 : (c3424 a b) * TCGen.eval a b TCGen.a = (c3425 a b) := rfl
theorem p11063 : (c3425 a b) * TCGen.eval a b TCGen.B = (c3426 a b) := rfl
theorem p11064 : (c3426 a b) * TCGen.eval a b TCGen.b = (c3425 a b) := tc_inv a b (p11063 a b)
theorem p11065 : (c3426 a b) * TCGen.eval a b TCGen.a = (c3427 a b) := rfl
theorem p11066 : (c3427 a b) * TCGen.eval a b TCGen.A = (c3426 a b) := tc_inv a b (p11065 a b)
theorem p11067 : (c3427 a b) * TCGen.eval a b TCGen.b = (c3428 a b) := rfl
theorem p11068 : (c3428 a b) * TCGen.eval a b TCGen.B = (c3427 a b) := tc_inv a b (p11067 a b)
theorem p11069 : (c3428 a b) * TCGen.eval a b TCGen.a = (c3429 a b) := rfl
theorem p11070 : (c3429 a b) * TCGen.eval a b TCGen.A = (c3428 a b) := tc_inv a b (p11069 a b)
theorem p11071 : (c3429 a b) * TCGen.eval a b TCGen.B = (c3430 a b) := rfl
theorem p11072 : (c3430 a b) * TCGen.eval a b TCGen.b = (c3429 a b) := tc_inv a b (p11071 a b)
theorem p11073 : (c3430 a b) * TCGen.eval a b TCGen.a = (c1323 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p170 a b)) (p3586 a b)) (p3614 a b)) (p3622 a b)) (p9076 a b)) (p11059 a b)) (p11061 a b)) (p11063 a b)) (p11065 a b)) (p11067 a b)) (p11069 a b)) (p11071 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p3685 a b)) (p3683 a b)) (p10978 a b)) rfl
theorem p11074 : (c1323 a b) * TCGen.eval a b TCGen.A = (c3430 a b) := tc_inv a b (p11073 a b)
theorem p11075 : (c3391 a b) * TCGen.eval a b TCGen.b = (c3431 a b) := rfl
theorem p11077 : (c3431 a b) * TCGen.eval a b TCGen.A = (c3432 a b) := rfl
theorem p11079 : (c3432 a b) * TCGen.eval a b TCGen.b = (c3433 a b) := rfl
theorem p11081 : (c3433 a b) * TCGen.eval a b TCGen.a = (c3434 a b) := rfl
theorem p11082 : (c3434 a b) * TCGen.eval a b TCGen.A = (c3433 a b) := tc_inv a b (p11081 a b)
theorem p11083 : (c3434 a b) * TCGen.eval a b TCGen.b = (c3435 a b) := rfl
theorem p11084 : (c3435 a b) * TCGen.eval a b TCGen.B = (c3434 a b) := tc_inv a b (p11083 a b)
theorem p11085 : (c3435 a b) * TCGen.eval a b TCGen.A = (c3436 a b) := rfl
theorem p11086 : (c3436 a b) * TCGen.eval a b TCGen.a = (c3435 a b) := tc_inv a b (p11085 a b)
theorem p11087 : (c3436 a b) * TCGen.eval a b TCGen.b = (c3437 a b) := rfl
theorem p11088 : (c3437 a b) * TCGen.eval a b TCGen.B = (c3436 a b) := tc_inv a b (p11087 a b)
theorem p11089 : (c3437 a b) * TCGen.eval a b TCGen.a = (c3438 a b) := rfl
theorem p11090 : (c3438 a b) * TCGen.eval a b TCGen.A = (c3437 a b) := tc_inv a b (p11089 a b)
theorem p11091 : (c3438 a b) * TCGen.eval a b TCGen.b = (c955 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p170 a b)) (p3586 a b)) (p3576 a b)) (p3816 a b)) (p10952 a b)) (p11075 a b)) (p11077 a b)) (p11079 a b)) (p11081 a b)) (p11083 a b)) (p11085 a b)) (p11087 a b)) (p11089 a b)) (path_step a b (path_step a b (path_nil a b (c69 a b)) (p3551 a b)) (p2844 a b)) rfl
theorem p11092 : (c955 a b) * TCGen.eval a b TCGen.B = (c3438 a b) := tc_inv a b (p11091 a b)
theorem p11093 : (c1271 a b) * TCGen.eval a b TCGen.a = (c3439 a b) := rfl
theorem p11094 : (c3439 a b) * TCGen.eval a b TCGen.A = (c1271 a b) := tc_inv a b (p11093 a b)
theorem p11095 : (c3439 a b) * TCGen.eval a b TCGen.b = (c3440 a b) := rfl
theorem p11096 : (c3440 a b) * TCGen.eval a b TCGen.B = (c3439 a b) := tc_inv a b (p11095 a b)
theorem p11097 : (c3440 a b) * TCGen.eval a b TCGen.A = (c3441 a b) := rfl
theorem p11098 : (c3441 a b) * TCGen.eval a b TCGen.a = (c3440 a b) := tc_inv a b (p11097 a b)
theorem p11099 : (c3441 a b) * TCGen.eval a b TCGen.B = (c3442 a b) := rfl
theorem p11100 : (c3442 a b) * TCGen.eval a b TCGen.b = (c3441 a b) := tc_inv a b (p11099 a b)
theorem p11101 : (c3442 a b) * TCGen.eval a b TCGen.a = (c3443 a b) := rfl
theorem p11103 : (c3443 a b) * TCGen.eval a b TCGen.b = (c3444 a b) := rfl
theorem p11105 : (c3444 a b) * TCGen.eval a b TCGen.A = (c3445 a b) := rfl
theorem p11107 : (c3445 a b) * TCGen.eval a b TCGen.B = (c3446 a b) := rfl
theorem p11109 : (c3446 a b) * TCGen.eval a b TCGen.a = (c3447 a b) := rfl
theorem p11111 : (c3447 a b) * TCGen.eval a b TCGen.b = (c1243 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p170 a b)) (p3586 a b)) (p3576 a b)) (p3806 a b)) (p11093 a b)) (p11095 a b)) (p11097 a b)) (p11099 a b)) (p11101 a b)) (p11103 a b)) (p11105 a b)) (p11107 a b)) (p11109 a b)) (path_step a b (path_step a b (path_nil a b (c69 a b)) (p3685 a b)) (p3720 a b)) rfl
theorem p11113 : (c3393 a b) * TCGen.eval a b TCGen.B = (c3448 a b) := rfl
theorem p11115 : (c3448 a b) * TCGen.eval a b TCGen.B = (c1307 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p170 a b)) (p168 a b)) (p524 a b)) (p594 a b)) (p3614 a b)) (p3622 a b)) (p5316 a b)) (p3619 a b)) (p10979 a b)) (p11113 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c69 a b)) (p3685 a b)) (p10970 a b)) (p3951 a b)) (p3910 a b)) (p3908 a b)) rfl
theorem p11116 : (c1307 a b) * TCGen.eval a b TCGen.b = (c3448 a b) := tc_inv a b (p11115 a b)
theorem p11120 : (c1347 a b) * TCGen.eval a b TCGen.b = (c3450 a b) := rfl
theorem p11122 : (c3450 a b) * TCGen.eval a b TCGen.a = (c3451 a b) := rfl
theorem p11124 : (c3451 a b) * TCGen.eval a b TCGen.a = (c2086 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p606 a b)) (p3549 a b)) (p3685 a b)) (p3720 a b)) (p4043 a b)) (p11120 a b)) (p11122 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p3601 a b)) (p3607 a b)) (p6575 a b)) (p6573 a b)) rfl
theorem p11125 : (c2086 a b) * TCGen.eval a b TCGen.A = (c3451 a b) := tc_inv a b (p11124 a b)
theorem p11126 : (c3370 a b) * TCGen.eval a b TCGen.A = (c3452 a b) := rfl
theorem p11127 : (c3452 a b) * TCGen.eval a b TCGen.a = (c3370 a b) := tc_inv a b (p11126 a b)
theorem p11128 : (c3452 a b) * TCGen.eval a b TCGen.a = (c3377 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p606 a b)) (p3779 a b)) (p3777 a b)) (p3776 a b)) (p10900 a b)) (p11126 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p606 a b)) (p1255 a b)) (p1253 a b)) (p1252 a b)) (p10916 a b)) rfl
theorem p11129 : (c3370 a b) = (c3377 a b) := tc_col a b rfl (p11127 a b) (p11128 a b)
theorem p11130 : (c3377 a b) = (c3370 a b) := tc_sym (p11129 a b)
theorem p11131 : (c3370 a b) = (c3377 a b) := tc_sym (p11130 a b)
theorem p11132 : (c3371 a b) = (c3378 a b) := tc_col a b (p11131 a b) (p10902 a b) (p10918 a b)
theorem p11133 : (c3378 a b) = (c3371 a b) := tc_sym (p11132 a b)
theorem p11134 : (c3370 a b) = (c3377 a b) := tc_sym (p11130 a b)
theorem p11135 : (c3370 a b) * TCGen.eval a b TCGen.b = (c460 a b) := tc_cong a b (p11134 a b) (p10917 a b) rfl
theorem p11136 : (c460 a b) * TCGen.eval a b TCGen.B = (c3370 a b) := tc_inv a b (p11135 a b)
theorem p11137 : (c3371 a b) = (c3378 a b) := tc_sym (p11133 a b)
theorem p11138 : (c3372 a b) = (c3379 a b) := tc_col a b (p11137 a b) (p10904 a b) (p10920 a b)
theorem p11139 : (c3379 a b) = (c3372 a b) := tc_sym (p11138 a b)
theorem p11140 : (c3372 a b) = (c3379 a b) := tc_sym (p11139 a b)
theorem p11141 : (c3372 a b) * TCGen.eval a b TCGen.B = (c3380 a b) := tc_cong a b (p11140 a b) (p10922 a b) rfl
theorem p11142 : (c3380 a b) * TCGen.eval a b TCGen.b = (c3372 a b) := tc_inv a b (p11141 a b)
theorem p11143 : (c3371 a b) * TCGen.eval a b TCGen.b = (c2426 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p606 a b)) (p3779 a b)) (p10900 a b)) (p10902 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p3601 a b)) (p602 a b)) (p7730 a b)) (p7735 a b)) (p6385 a b)) (p7723 a b)) (p7947 a b)) rfl
theorem p11144 : (c2426 a b) * TCGen.eval a b TCGen.B = (c3371 a b) := tc_inv a b (p11143 a b)
theorem p11145 : (c3371 a b) * TCGen.eval a b TCGen.B = (c2415 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p606 a b)) (p1255 a b)) (p11136 a b)) (p10902 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p186 a b)) (p605 a b)) (p7730 a b)) (p2733 a b)) (p7727 a b)) (p7723 a b)) (p7922 a b)) rfl
theorem p11146 : (c2415 a b) * TCGen.eval a b TCGen.b = (c3371 a b) := tc_inv a b (p11145 a b)
theorem p11147 : (c3329 a b) * TCGen.eval a b TCGen.a = (c3453 a b) := rfl
theorem p11148 : (c3453 a b) * TCGen.eval a b TCGen.A = (c3329 a b) := tc_inv a b (p11147 a b)
theorem p11149 : (c3453 a b) * TCGen.eval a b TCGen.b = (c3454 a b) := rfl
theorem p11151 : (c3454 a b) * TCGen.eval a b TCGen.a = (c3455 a b) := rfl
theorem p11153 : (c3455 a b) * TCGen.eval a b TCGen.a = (c3456 a b) := rfl
theorem p11155 : (c3456 a b) * TCGen.eval a b TCGen.a = (c3457 a b) := rfl
theorem p11156 : (c3457 a b) * TCGen.eval a b TCGen.A = (c3456 a b) := tc_inv a b (p11155 a b)
theorem p11157 : (c3457 a b) * TCGen.eval a b TCGen.b = (c3458 a b) := rfl
theorem p11158 : (c3458 a b) * TCGen.eval a b TCGen.B = (c3457 a b) := tc_inv a b (p11157 a b)
theorem p11159 : (c3458 a b) * TCGen.eval a b TCGen.a = (c2087 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p606 a b)) (p3549 a b)) (p170 a b)) (p3586 a b)) (p3614 a b)) (p10773 a b)) (p11147 a b)) (p11149 a b)) (p11151 a b)) (p11153 a b)) (p11155 a b)) (p11157 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p3601 a b)) (p3607 a b)) (p6575 a b)) rfl
theorem p11160 : (c2087 a b) * TCGen.eval a b TCGen.A = (c3458 a b) := tc_inv a b (p11159 a b)
theorem p11161 : (c1244 a b) * TCGen.eval a b TCGen.a = (c458 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p606 a b)) (p3549 a b)) (p3685 a b)) (p3683 a b)) (p3682 a b)) (p3720 a b)) (p3722 a b)) (p3724 a b)) (p3725 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p606 a b)) (p1255 a b)) (p1253 a b)) (p6547 a b)) (p6546 a b)) (p1251 a b)) rfl
theorem p11162 : (c458 a b) * TCGen.eval a b TCGen.A = (c1244 a b) := tc_inv a b (p11161 a b)
theorem p11163 : (c3401 a b) * TCGen.eval a b TCGen.a = (c3459 a b) := rfl
theorem p11164 : (c3459 a b) * TCGen.eval a b TCGen.A = (c3401 a b) := tc_inv a b (p11163 a b)
theorem p11165 : (c3459 a b) * TCGen.eval a b TCGen.b = (c3460 a b) := rfl
theorem p11167 : (c3460 a b) * TCGen.eval a b TCGen.b = (c3461 a b) := rfl
theorem p11169 : (c3461 a b) * TCGen.eval a b TCGen.a = (c3462 a b) := rfl
theorem p11170 : (c3462 a b) * TCGen.eval a b TCGen.A = (c3461 a b) := tc_inv a b (p11169 a b)
theorem p11171 : (c3462 a b) * TCGen.eval a b TCGen.a = (c3420 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p606 a b)) (p3549 a b)) (p3685 a b)) (p10970 a b)) (p11003 a b)) (p11163 a b)) (p11165 a b)) (p11167 a b)) (p11169 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p3601 a b)) (p602 a b)) (p7730 a b)) (p2732 a b)) (p7744 a b)) (p11049 a b)) rfl
theorem p11172 : (c3420 a b) * TCGen.eval a b TCGen.A = (c3462 a b) := tc_inv a b (p11171 a b)
theorem p11173 : (c3438 a b) * TCGen.eval a b TCGen.a = (c3463 a b) := rfl
theorem p11174 : (c3463 a b) * TCGen.eval a b TCGen.A = (c3438 a b) := tc_inv a b (p11173 a b)
theorem p11175 : (c3463 a b) * TCGen.eval a b TCGen.B = (c1265 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p606 a b)) (p3549 a b)) (p3551 a b)) (p3910 a b)) (p3909 a b)) (p2844 a b)) (p11092 a b)) (p11090 a b)) (p11089 a b)) (p11173 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p606 a b)) (p3779 a b)) (p3777 a b)) (p3775 a b)) (p3774 a b)) rfl
theorem p11176 : (c1265 a b) * TCGen.eval a b TCGen.b = (c3463 a b) := tc_inv a b (p11175 a b)
theorem p11177 : (c3459 a b) * TCGen.eval a b TCGen.B = (c3464 a b) := rfl
theorem p11178 : (c3464 a b) * TCGen.eval a b TCGen.b = (c3459 a b) := tc_inv a b (p11177 a b)
theorem p11179 : (c3464 a b) * TCGen.eval a b TCGen.B = (c3465 a b) := rfl
theorem p11180 : (c3465 a b) * TCGen.eval a b TCGen.b = (c3464 a b) := tc_inv a b (p11179 a b)
theorem p11181 : (c3465 a b) * TCGen.eval a b TCGen.a = (c3466 a b) := rfl
theorem p11182 : (c3466 a b) * TCGen.eval a b TCGen.A = (c3465 a b) := tc_inv a b (p11181 a b)
theorem p11183 : (c3466 a b) * TCGen.eval a b TCGen.a = (c3414 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p606 a b)) (p3549 a b)) (p3551 a b)) (p3952 a b)) (p11003 a b)) (p11163 a b)) (p11177 a b)) (p11179 a b)) (p11181 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p186 a b)) (p605 a b)) (p7730 a b)) (p2732 a b)) (p2834 a b)) (p11034 a b)) rfl
theorem p11184 : (c3414 a b) * TCGen.eval a b TCGen.A = (c3466 a b) := tc_inv a b (p11183 a b)
theorem p11185 : (c3322 a b) * TCGen.eval a b TCGen.B = (c3467 a b) := rfl
theorem p11186 : (c3467 a b) * TCGen.eval a b TCGen.b = (c3322 a b) := tc_inv a b (p11185 a b)
theorem p11187 : (c3467 a b) * TCGen.eval a b TCGen.a = (c3468 a b) := rfl
theorem p11188 : (c3468 a b) * TCGen.eval a b TCGen.A = (c3467 a b) := tc_inv a b (p11187 a b)
theorem p11189 : (c3468 a b) * TCGen.eval a b TCGen.b = (c3469 a b) := rfl
theorem p11190 : (c3469 a b) * TCGen.eval a b TCGen.B = (c3468 a b) := tc_inv a b (p11189 a b)
theorem p11191 : (c3469 a b) * TCGen.eval a b TCGen.a = (c3470 a b) := rfl
theorem p11192 : (c3470 a b) * TCGen.eval a b TCGen.A = (c3469 a b) := tc_inv a b (p11191 a b)
theorem p11193 : (c3470 a b) * TCGen.eval a b TCGen.B = (c3471 a b) := rfl
theorem p11194 : (c3471 a b) * TCGen.eval a b TCGen.b = (c3470 a b) := tc_inv a b (p11193 a b)
theorem p11195 : (c3471 a b) * TCGen.eval a b TCGen.a = (c3472 a b) := rfl
theorem p11196 : (c3472 a b) * TCGen.eval a b TCGen.A = (c3471 a b) := tc_inv a b (p11195 a b)
theorem p11197 : (c3472 a b) * TCGen.eval a b TCGen.b = (c2662 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p606 a b)) (p3779 a b)) (p10753 a b)) (p11185 a b)) (p11187 a b)) (p11189 a b)) (p11191 a b)) (p11193 a b)) (p11195 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p186 a b)) (p182 a b)) (p364 a b)) (p362 a b)) (p3219 a b)) (p8837 a b)) rfl
theorem p11198 : (c2662 a b) * TCGen.eval a b TCGen.B = (c3472 a b) := tc_inv a b (p11197 a b)
theorem p11199 : (c3463 a b) * TCGen.eval a b TCGen.a = (c3473 a b) := rfl
theorem p11201 : (c3473 a b) * TCGen.eval a b TCGen.b = (c3474 a b) := rfl
theorem p11203 : (c3474 a b) * TCGen.eval a b TCGen.A = (c3475 a b) := rfl
theorem p11204 : (c3475 a b) * TCGen.eval a b TCGen.a = (c3474 a b) := tc_inv a b (p11203 a b)
theorem p11205 : (c3475 a b) * TCGen.eval a b TCGen.b = (c3476 a b) := rfl
theorem p11206 : (c3476 a b) * TCGen.eval a b TCGen.B = (c3475 a b) := tc_inv a b (p11205 a b)
theorem p11207 : (c3476 a b) * TCGen.eval a b TCGen.a = (c3477 a b) := rfl
theorem p11208 : (c3477 a b) * TCGen.eval a b TCGen.A = (c3476 a b) := tc_inv a b (p11207 a b)
theorem p11209 : (c3477 a b) * TCGen.eval a b TCGen.b = (c3478 a b) := rfl
theorem p11210 : (c3478 a b) * TCGen.eval a b TCGen.B = (c3477 a b) := tc_inv a b (p11209 a b)
theorem p11211 : (c3478 a b) * TCGen.eval a b TCGen.A = (c3479 a b) := rfl
theorem p11212 : (c3479 a b) * TCGen.eval a b TCGen.a = (c3478 a b) := tc_inv a b (p11211 a b)
theorem p11213 : (c3479 a b) * TCGen.eval a b TCGen.b = (c3419 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p606 a b)) (p3779 a b)) (p3777 a b)) (p11176 a b)) (p11199 a b)) (p11201 a b)) (p11203 a b)) (p11205 a b)) (p11207 a b)) (p11209 a b)) (p11211 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p3601 a b)) (p2921 a b)) (p10845 a b)) (p11046 a b)) rfl
theorem p11214 : (c3419 a b) * TCGen.eval a b TCGen.B = (c3479 a b) := tc_inv a b (p11213 a b)
theorem p11215 : (c982 a b) * TCGen.eval a b TCGen.b = (c3480 a b) := rfl
theorem p11216 : (c3480 a b) * TCGen.eval a b TCGen.B = (c982 a b) := tc_inv a b (p11215 a b)
theorem p11217 : (c3480 a b) * TCGen.eval a b TCGen.b = (c1004 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p606 a b)) (p3779 a b)) (p10900 a b)) (p11135 a b)) (p2939 a b)) (p11215 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p3601 a b)) (p602 a b)) (p604 a b)) (p182 a b)) (p364 a b)) (p1875 a b)) (p2862 a b)) (p2743 a b)) (p2999 a b)) rfl
theorem p11218 : (c1004 a b) * TCGen.eval a b TCGen.B = (c3480 a b) := tc_inv a b (p11217 a b)
theorem p11219 : (c3467 a b) * TCGen.eval a b TCGen.B = (c3481 a b) := rfl
theorem p11220 : (c3481 a b) * TCGen.eval a b TCGen.b = (c3467 a b) := tc_inv a b (p11219 a b)
theorem p11221 : (c3481 a b) * TCGen.eval a b TCGen.B = (c3368 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p606 a b)) (p1255 a b)) (p11136 a b)) (p10901 a b)) (p10753 a b)) (p11185 a b)) (p11219 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c70 a b)) (p186 a b)) (p605 a b)) (p603 a b)) (p3607 a b)) (p3609 a b)) (p1819 a b)) (p1812 a b)) (p10899 a b)) rfl
theorem p11222 : (c3368 a b) * TCGen.eval a b TCGen.b = (c3481 a b) := tc_inv a b (p11221 a b)
theorem p11223 : (c597 a b) * TCGen.eval a b TCGen.a = (c3482 a b) := rfl
theorem p11224 : (c3482 a b) * TCGen.eval a b TCGen.A = (c597 a b) := tc_inv a b (p11223 a b)
theorem p11226 : (c3388 a b) * TCGen.eval a b TCGen.a = (c3483 a b) := rfl
theorem p11227 : (c3483 a b) * TCGen.eval a b TCGen.A = (c3388 a b) := tc_inv a b (p11226 a b)
theorem p11228 : (c3483 a b) * TCGen.eval a b TCGen.b = (c3484 a b) := rfl
theorem p11229 : (c3484 a b) * TCGen.eval a b TCGen.B = (c3483 a b) := tc_inv a b (p11228 a b)
theorem p11230 : (c3484 a b) * TCGen.eval a b TCGen.b = (c618 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c72 a b)) (p183 a b)) (p605 a b)) (p603 a b)) (p2921 a b)) (p3704 a b)) (p10944 a b)) (p11226 a b)) (p11228 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c72 a b)) (p364 a b)) (p1875 a b)) (p1873 a b)) rfl
theorem p11231 : (c618 a b) * TCGen.eval a b TCGen.B = (c3484 a b) := tc_inv a b (p11230 a b)
theorem p11232 : (c3392 a b) * TCGen.eval a b TCGen.a = (c3485 a b) := rfl
theorem p11234 : (c3485 a b) * TCGen.eval a b TCGen.B = (c3486 a b) := rfl
theorem p11235 : (c3486 a b) * TCGen.eval a b TCGen.b = (c3485 a b) := tc_inv a b (p11234 a b)
theorem p11236 : (c3486 a b) * TCGen.eval a b TCGen.B = (c618 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c72 a b)) (p183 a b)) (p185 a b)) (p3601 a b)) (p2921 a b)) (p10845 a b)) (p10955 a b)) (p11232 a b)) (p11234 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c72 a b)) (p1903 a b)) (p2863 a b)) (p1873 a b)) rfl
theorem p11237 : (c618 a b) * TCGen.eval a b TCGen.b = (c3486 a b) := tc_inv a b (p11236 a b)
theorem p11238 : (c949 a b) * TCGen.eval a b TCGen.a = (c3487 a b) := rfl
theorem p11239 : (c3487 a b) * TCGen.eval a b TCGen.A = (c949 a b) := tc_inv a b (p11238 a b)
theorem p11240 : (c3487 a b) * TCGen.eval a b TCGen.b = (c3488 a b) := rfl
theorem p11242 : (c3488 a b) * TCGen.eval a b TCGen.a = (c3489 a b) := rfl
theorem p11244 : (c3489 a b) * TCGen.eval a b TCGen.a = (c925 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c72 a b)) (p183 a b)) (p88 a b)) (p30 a b)) (p311 a b)) (p2583 a b)) (p2829 a b)) (p11238 a b)) (p11240 a b)) (p11242 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c72 a b)) (p364 a b)) (p362 a b)) (p360 a b)) (p8750 a b)) (p2761 a b)) (p2763 a b)) rfl
theorem p11246 : (c1503 a b) * TCGen.eval a b TCGen.b = (c3490 a b) := rfl
theorem p11248 : (c3490 a b) * TCGen.eval a b TCGen.a = (c3491 a b) := rfl
theorem p11250 : (c3491 a b) * TCGen.eval a b TCGen.B = (c3492 a b) := rfl
theorem p11252 : (c3492 a b) * TCGen.eval a b TCGen.a = (c3493 a b) := rfl
theorem p11254 : (c3493 a b) * TCGen.eval a b TCGen.b = (c3494 a b) := rfl
theorem p11255 : (c3494 a b) * TCGen.eval a b TCGen.B = (c3493 a b) := tc_inv a b (p11254 a b)
theorem p11256 : (c3494 a b) * TCGen.eval a b TCGen.a = (c3495 a b) := rfl
theorem p11257 : (c3495 a b) * TCGen.eval a b TCGen.A = (c3494 a b) := tc_inv a b (p11256 a b)
theorem p11258 : (c3495 a b) * TCGen.eval a b TCGen.B = (c3496 a b) := rfl
theorem p11259 : (c3496 a b) * TCGen.eval a b TCGen.b = (c3495 a b) := tc_inv a b (p11258 a b)
theorem p11260 : (c3496 a b) * TCGen.eval a b TCGen.a = (c1004 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c72 a b)) (p183 a b)) (p605 a b)) (p1696 a b)) (p1694 a b)) (p10875 a b)) (p11246 a b)) (p11248 a b)) (p11250 a b)) (p11252 a b)) (p11254 a b)) (p11256 a b)) (p11258 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c72 a b)) (p1903 a b)) (p2743 a b)) (p2999 a b)) rfl
theorem p11261 : (c1004 a b) * TCGen.eval a b TCGen.A = (c3496 a b) := tc_inv a b (p11260 a b)
theorem p11262 : (c2230 a b) * TCGen.eval a b TCGen.b = (c3497 a b) := rfl
theorem p11263 : (c3497 a b) * TCGen.eval a b TCGen.B = (c2230 a b) := tc_inv a b (p11262 a b)
theorem p11264 : (c3497 a b) * TCGen.eval a b TCGen.a = (c3498 a b) := rfl
theorem p11265 : (c3498 a b) * TCGen.eval a b TCGen.A = (c3497 a b) := tc_inv a b (p11264 a b)
theorem p11266 : (c3498 a b) * TCGen.eval a b TCGen.b = (c3499 a b) := rfl
theorem p11267 : (c3499 a b) * TCGen.eval a b TCGen.B = (c3498 a b) := tc_inv a b (p11266 a b)
theorem p11268 : (c3499 a b) * TCGen.eval a b TCGen.A = (c3500 a b) := rfl
theorem p11269 : (c3500 a b) * TCGen.eval a b TCGen.a = (c3499 a b) := tc_inv a b (p11268 a b)
theorem p11270 : (c3500 a b) * TCGen.eval a b TCGen.b = (c925 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c72 a b)) (p183 a b)) (p605 a b)) (p7730 a b)) (p2733 a b)) (p2735 a b)) (p6951 a b)) (p7072 a b)) (p11262 a b)) (p11264 a b)) (p11266 a b)) (p11268 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c72 a b)) (p364 a b)) (p2646 a b)) (p2761 a b)) (p2763 a b)) rfl
theorem p11271 : (c925 a b) * TCGen.eval a b TCGen.B = (c3500 a b) := tc_inv a b (p11270 a b)
theorem p11272 : (c2400 a b) * TCGen.eval a b TCGen.A = (c3501 a b) := rfl
theorem p11273 : (c3501 a b) * TCGen.eval a b TCGen.a = (c2400 a b) := tc_inv a b (p11272 a b)
theorem p11274 : (c3501 a b) * TCGen.eval a b TCGen.B = (c3502 a b) := rfl
theorem p11275 : (c3502 a b) * TCGen.eval a b TCGen.b = (c3501 a b) := tc_inv a b (p11274 a b)
theorem p11276 : (c3502 a b) * TCGen.eval a b TCGen.a = (c3503 a b) := rfl
theorem p11277 : (c3503 a b) * TCGen.eval a b TCGen.A = (c3502 a b) := tc_inv a b (p11276 a b)
theorem p11278 : (c3503 a b) * TCGen.eval a b TCGen.b = (c3504 a b) := rfl
theorem p11279 : (c3504 a b) * TCGen.eval a b TCGen.B = (c3503 a b) := tc_inv a b (p11278 a b)
theorem p11280 : (c3504 a b) * TCGen.eval a b TCGen.A = (c3505 a b) := rfl
theorem p11281 : (c3505 a b) * TCGen.eval a b TCGen.a = (c3504 a b) := tc_inv a b (p11280 a b)
theorem p11282 : (c3505 a b) * TCGen.eval a b TCGen.B = (c3506 a b) := rfl
theorem p11283 : (c3506 a b) * TCGen.eval a b TCGen.b = (c3505 a b) := tc_inv a b (p11282 a b)
theorem p11284 : (c3506 a b) * TCGen.eval a b TCGen.a = (c992 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c72 a b)) (p183 a b)) (p605 a b)) (p7730 a b)) (p7735 a b)) (p7877 a b)) (p7879 a b)) (p11272 a b)) (p11274 a b)) (p11276 a b)) (p11278 a b)) (p11280 a b)) (p11282 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c72 a b)) (p1903 a b)) (p2663 a b)) (p2971 a b)) rfl
theorem p11285 : (c992 a b) * TCGen.eval a b TCGen.A = (c3506 a b) := tc_inv a b (p11284 a b)
theorem p11286 : (c2746 a b) * TCGen.eval a b TCGen.B = (c144 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c72 a b)) (p183 a b)) (p185 a b)) (p3601 a b)) (p602 a b)) (p1696 a b)) (p1694 a b)) (p10878 a b)) (p10866 a b)) (p2917 a b)) (p9089 a b)) (p9091 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c72 a b)) (p1903 a b)) (p2863 a b)) (p1874 a b)) (p362 a b)) rfl
theorem p11287 : (c2746 a b) = (c1089 a b) := tc_col_i a b (p11286 a b) (p3219 a b) rfl
theorem p11288 : (c1089 a b) = (c2746 a b) := tc_sym (p11287 a b)
theorem p11289 : (c2746 a b) = (c1089 a b) := tc_sym (p11288 a b)
theorem p11290 : (c1089 a b) = (c2746 a b) := tc_sym (p11289 a b)
theorem p11291 : (c1088 a b) = (c2747 a b) := tc_col a b (p11290 a b) (p3217 a b) (p9093 a b)
theorem p11292 : (c2747 a b) = (c1088 a b) := tc_sym (p11291 a b)
theorem p11293 : (c1089 a b) = (c2746 a b) := tc_sym (p11289 a b)
theorem p11294 : (c2751 a b) = (c2745 a b) := tc_col a b (p11293 a b) (p9105 a b) (p9092 a b)
theorem p11295 : (c2745 a b) = (c2751 a b) := tc_sym (p11294 a b)
theorem p11296 : (c2751 a b) = (c2745 a b) := tc_sym (p11295 a b)
theorem p11297 : (c1088 a b) = (c2747 a b) := tc_sym (p11292 a b)
theorem p11298 : (c1087 a b) = (c2748 a b) := tc_col a b (p11297 a b) (p3215 a b) (p9095 a b)
theorem p11299 : (c2748 a b) = (c1087 a b) := tc_sym (p11298 a b)
theorem p11300 : (c2745 a b) = (c2751 a b) := tc_sym (p11296 a b)
theorem p11301 : (c2745 a b) * TCGen.eval a b TCGen.B = (c1089 a b) := tc_cong a b (p11300 a b) (p9106 a b) rfl
theorem p11302 : (c1089 a b) * TCGen.eval a b TCGen.b = (c2745 a b) := tc_inv a b (p11301 a b)
theorem p11303 : (c1087 a b) = (c2748 a b) := tc_sym (p11299 a b)
theorem p11304 : (c1087 a b) * TCGen.eval a b TCGen.B = (c388 a b) := tc_cong a b (p11303 a b) (p9097 a b) rfl
theorem p11305 : (c388 a b) * TCGen.eval a b TCGen.b = (c1087 a b) := tc_inv a b (p11304 a b)
theorem p11306 : (c1276 a b) * TCGen.eval a b TCGen.a = (c73 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c73 a b)) (p189 a b)) (p191 a b)) (p3817 a b)) (path_nil a b (c73 a b)) rfl
theorem p11307 : (c1276 a b) = (c149 a b) := tc_col_i a b (p11306 a b) (p373 a b) rfl
theorem p11308 : (c149 a b) = (c1276 a b) := tc_sym (p11307 a b)
theorem p11309 : (c1276 a b) = (c149 a b) := tc_sym (p11308 a b)
theorem p11310 : (c149 a b) = (c1276 a b) := tc_sym (p11309 a b)
theorem p11311 : (c280 a b) = (c75 a b) := tc_col a b (p11310 a b) (p737 a b) (p3818 a b)
theorem p11312 : (c75 a b) = (c280 a b) := tc_sym (p11311 a b)
theorem p11313 : (c280 a b) = (c75 a b) := tc_sym (p11312 a b)
theorem p11314 : (c149 a b) = (c1276 a b) := tc_sym (p11309 a b)
theorem p11315 : (c256 a b) = (c1277 a b) := tc_col a b (p11314 a b) (p673 a b) (p3819 a b)
theorem p11316 : (c1277 a b) = (c256 a b) := tc_sym (p11315 a b)
theorem p11317 : (c149 a b) = (c1276 a b) := tc_sym (p11309 a b)
theorem p11318 : (c252 a b) = (c1649 a b) := tc_col a b (p11317 a b) (p663 a b) (p5122 a b)
theorem p11319 : (c1649 a b) = (c252 a b) := tc_sym (p11318 a b)
theorem p11320 : (c75 a b) = (c280 a b) := tc_sym (p11313 a b)
theorem p11321 : (c75 a b) * TCGen.eval a b TCGen.a = (c149 a b) := tc_cong a b (p11320 a b) (p736 a b) rfl
theorem p11322 : (c149 a b) * TCGen.eval a b TCGen.A = (c75 a b) := tc_inv a b (p11321 a b)
theorem p11323 : (c75 a b) = (c280 a b) := tc_sym (p11313 a b)
theorem p11324 : (c74 a b) = (c1213 a b) := tc_col a b (p11323 a b) (p192 a b) (p3643 a b)
theorem p11325 : (c1213 a b) = (c74 a b) := tc_sym (p11324 a b)
theorem p11326 : (c75 a b) = (c280 a b) := tc_sym (p11313 a b)
theorem p11327 : (c76 a b) = (c288 a b) := tc_col a b (p11326 a b) (p193 a b) (p765 a b)
theorem p11328 : (c288 a b) = (c76 a b) := tc_sym (p11327 a b)
theorem p11329 : (c75 a b) = (c280 a b) := tc_sym (p11313 a b)
theorem p11330 : (c91 a b) = (c279 a b) := tc_col a b (p11329 a b) (p388 a b) (p735 a b)
theorem p11331 : (c279 a b) = (c91 a b) := tc_sym (p11330 a b)
theorem p11332 : (c256 a b) = (c1277 a b) := tc_sym (p11316 a b)
theorem p11333 : (c1259 a b) = (c1278 a b) := tc_col a b (p11332 a b) (p3758 a b) (p3821 a b)
theorem p11334 : (c1278 a b) = (c1259 a b) := tc_sym (p11333 a b)
theorem p11335 : (c252 a b) = (c1649 a b) := tc_sym (p11319 a b)
theorem p11336 : (c1634 a b) = (c1650 a b) := tc_col a b (p11335 a b) (p5054 a b) (p5124 a b)
theorem p11337 : (c1650 a b) = (c1634 a b) := tc_sym (p11336 a b)
theorem p11338 : (c74 a b) = (c1213 a b) := tc_sym (p11325 a b)
theorem p11339 : (c150 a b) = (c1212 a b) := tc_col a b (p11338 a b) (p390 a b) (p3641 a b)
theorem p11340 : (c1212 a b) = (c150 a b) := tc_sym (p11339 a b)
theorem p11341 : (c74 a b) = (c1213 a b) := tc_sym (p11325 a b)
theorem p11342 : (c154 a b) = (c1601 a b) := tc_col a b (p11341 a b) (p400 a b) (p4969 a b)
theorem p11343 : (c1601 a b) = (c154 a b) := tc_sym (p11342 a b)
theorem p11344 : (c76 a b) = (c288 a b) := tc_sym (p11328 a b)
theorem p11345 : (c76 a b) * TCGen.eval a b TCGen.A = (c1200 a b) := tc_cong a b (p11344 a b) (p3568 a b) rfl
theorem p11346 : (c1200 a b) * TCGen.eval a b TCGen.a = (c76 a b) := tc_inv a b (p11345 a b)
theorem p11347 : (c76 a b) = (c288 a b) := tc_sym (p11328 a b)
theorem p11348 : (c77 a b) = (c278 a b) := tc_col a b (p11347 a b) (p195 a b) (p8275 a b)
theorem p11349 : (c278 a b) = (c77 a b) := tc_sym (p11348 a b)
theorem p11350 : (c91 a b) = (c279 a b) := tc_sym (p11331 a b)
theorem p11351 : (c91 a b) * TCGen.eval a b TCGen.A = (c1590 a b) := tc_cong a b (p11350 a b) (p4902 a b) rfl
theorem p11352 : (c1590 a b) * TCGen.eval a b TCGen.a = (c91 a b) := tc_inv a b (p11351 a b)
theorem p11353 : (c1259 a b) = (c1278 a b) := tc_sym (p11334 a b)
theorem p11354 : (c1259 a b) * TCGen.eval a b TCGen.a = (c1279 a b) := tc_cong a b (p11353 a b) (p3823 a b) rfl
theorem p11355 : (c1279 a b) * TCGen.eval a b TCGen.A = (c1259 a b) := tc_inv a b (p11354 a b)
theorem p11356 : (c1634 a b) = (c1650 a b) := tc_sym (p11337 a b)
theorem p11357 : (c1634 a b) * TCGen.eval a b TCGen.a = (c1651 a b) := tc_cong a b (p11356 a b) (p5126 a b) rfl
theorem p11358 : (c1651 a b) * TCGen.eval a b TCGen.A = (c1634 a b) := tc_inv a b (p11357 a b)
theorem p11359 : (c150 a b) = (c1212 a b) := tc_sym (p11340 a b)
theorem p11360 : (c1353 a b) = (c1211 a b) := tc_col a b (p11359 a b) (p4059 a b) (p3639 a b)
theorem p11361 : (c1211 a b) = (c1353 a b) := tc_sym (p11360 a b)
theorem p11362 : (c1353 a b) = (c1211 a b) := tc_sym (p11361 a b)
theorem p11363 : (c154 a b) = (c1601 a b) := tc_sym (p11343 a b)
theorem p11364 : (c1254 a b) = (c1600 a b) := tc_col a b (p11363 a b) (p3747 a b) (p4967 a b)
theorem p11365 : (c1600 a b) = (c1254 a b) := tc_sym (p11364 a b)
theorem p11366 : (c77 a b) = (c278 a b) := tc_sym (p11349 a b)
theorem p11367 : (c77 a b) * TCGen.eval a b TCGen.A = (c277 a b) := tc_cong a b (p11366 a b) (p731 a b) rfl
theorem p11368 : (c277 a b) * TCGen.eval a b TCGen.a = (c77 a b) := tc_inv a b (p11367 a b)
theorem p11369 : (c1211 a b) = (c1353 a b) := tc_sym (p11362 a b)
theorem p11370 : (c1211 a b) * TCGen.eval a b TCGen.a = (c150 a b) := tc_cong a b (p11369 a b) (p4060 a b) rfl
theorem p11371 : (c150 a b) * TCGen.eval a b TCGen.A = (c1211 a b) := tc_inv a b (p11370 a b)
theorem p11372 : (c1254 a b) = (c1600 a b) := tc_sym (p11365 a b)
theorem p11373 : (c1254 a b) * TCGen.eval a b TCGen.A = (c1599 a b) := tc_cong a b (p11372 a b) (p4965 a b) rfl
theorem p11374 : (c1599 a b) * TCGen.eval a b TCGen.a = (c1254 a b) := tc_inv a b (p11373 a b)
theorem p11375 : (c1336 a b) * TCGen.eval a b TCGen.b = (c3507 a b) := rfl
theorem p11376 : (c3507 a b) * TCGen.eval a b TCGen.B = (c1336 a b) := tc_inv a b (p11375 a b)
theorem p11377 : (c3507 a b) * TCGen.eval a b TCGen.A = (c3508 a b) := rfl
theorem p11378 : (c3508 a b) * TCGen.eval a b TCGen.a = (c3507 a b) := tc_inv a b (p11377 a b)
theorem p11379 : (c3507 a b) * TCGen.eval a b TCGen.a = (c1622 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c73 a b)) (p189 a b)) (p191 a b)) (p193 a b)) (p11345 a b)) (p11346 a b)) (p3978 a b)) (p11375 a b)) (p11377 a b)) (p11378 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c73 a b)) (p189 a b)) (p400 a b)) (p3747 a b)) (p11373 a b)) (p11374 a b)) (p5027 a b)) rfl
theorem p11380 : (c1622 a b) * TCGen.eval a b TCGen.A = (c3507 a b) := tc_inv a b (p11379 a b)
theorem p11381 : (c1709 a b) * TCGen.eval a b TCGen.B = (c3509 a b) := rfl
theorem p11382 : (c3509 a b) * TCGen.eval a b TCGen.b = (c1709 a b) := tc_inv a b (p11381 a b)
theorem p11383 : (c3509 a b) * TCGen.eval a b TCGen.A = (c3510 a b) := rfl
theorem p11384 : (c3510 a b) * TCGen.eval a b TCGen.a = (c3509 a b) := tc_inv a b (p11383 a b)
theorem p11385 : (c3509 a b) * TCGen.eval a b TCGen.a = (c3511 a b) := rfl
theorem p11386 : (c3511 a b) * TCGen.eval a b TCGen.A = (c3509 a b) := tc_inv a b (p11385 a b)
theorem p11387 : (c3511 a b) * TCGen.eval a b TCGen.B = (c1211 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c73 a b)) (p189 a b)) (p191 a b)) (p388 a b)) (p11351 a b)) (p11352 a b)) (p5274 a b)) (p11381 a b)) (p11383 a b)) (p11384 a b)) (p11385 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c73 a b)) (p189 a b)) (p390 a b)) (p11371 a b)) (p3637 a b)) (p3636 a b)) rfl
theorem p11388 : (c1211 a b) * TCGen.eval a b TCGen.b = (c3511 a b) := tc_inv a b (p11387 a b)
theorem p11389 : (c3358 a b) * TCGen.eval a b TCGen.a = (c3512 a b) := rfl
theorem p11390 : (c3512 a b) * TCGen.eval a b TCGen.A = (c3358 a b) := tc_inv a b (p11389 a b)
theorem p11391 : (c3512 a b) * TCGen.eval a b TCGen.b = (c3513 a b) := rfl
theorem p11392 : (c3513 a b) * TCGen.eval a b TCGen.B = (c3512 a b) := tc_inv a b (p11391 a b)
theorem p11393 : (c3513 a b) * TCGen.eval a b TCGen.a = (c3514 a b) := rfl
theorem p11394 : (c3514 a b) * TCGen.eval a b TCGen.A = (c3513 a b) := tc_inv a b (p11393 a b)
theorem p11395 : (c3514 a b) * TCGen.eval a b TCGen.B = (c3515 a b) := rfl
theorem p11396 : (c3515 a b) * TCGen.eval a b TCGen.b = (c3514 a b) := tc_inv a b (p11395 a b)
theorem p11397 : (c3515 a b) * TCGen.eval a b TCGen.a = (c2695 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c73 a b)) (p189 a b)) (p390 a b)) (p4061 a b)) (p10841 a b)) (p11389 a b)) (p11391 a b)) (p11393 a b)) (p11395 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c73 a b)) (p382 a b)) (p207 a b)) (p462 a b)) (p449 a b)) (p5307 a b)) (p8807 a b)) (p8962 a b)) rfl
theorem p11398 : (c2695 a b) * TCGen.eval a b TCGen.A = (c3515 a b) := tc_inv a b (p11397 a b)
theorem p11399 : (c3511 a b) * TCGen.eval a b TCGen.a = (c3516 a b) := rfl
theorem p11400 : (c3516 a b) * TCGen.eval a b TCGen.A = (c3511 a b) := tc_inv a b (p11399 a b)
theorem p11401 : (c3516 a b) * TCGen.eval a b TCGen.b = (c3517 a b) := rfl
theorem p11402 : (c3517 a b) * TCGen.eval a b TCGen.B = (c3516 a b) := tc_inv a b (p11401 a b)
theorem p11403 : (c3517 a b) * TCGen.eval a b TCGen.A = (c3518 a b) := rfl
theorem p11404 : (c3518 a b) * TCGen.eval a b TCGen.a = (c3517 a b) := tc_inv a b (p11403 a b)
theorem p11405 : (c3518 a b) * TCGen.eval a b TCGen.b = (c3519 a b) := rfl
theorem p11407 : (c3519 a b) * TCGen.eval a b TCGen.a = (c3520 a b) := rfl
theorem p11408 : (c3520 a b) * TCGen.eval a b TCGen.A = (c3519 a b) := tc_inv a b (p11407 a b)
theorem p11409 : (c3520 a b) * TCGen.eval a b TCGen.b = (c1331 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c73 a b)) (p189 a b)) (p390 a b)) (p11371 a b)) (p11388 a b)) (p11399 a b)) (p11401 a b)) (p11403 a b)) (p11405 a b)) (p11407 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c73 a b)) (p188 a b)) (p42 a b)) (p524 a b)) (p821 a b)) (p3658 a b)) (p3963 a b)) rfl
theorem p11410 : (c1331 a b) * TCGen.eval a b TCGen.B = (c3520 a b) := tc_inv a b (p11409 a b)
theorem p11411 : (c1211 a b) * TCGen.eval a b TCGen.B = (c3521 a b) := rfl
theorem p11412 : (c3521 a b) * TCGen.eval a b TCGen.b = (c1211 a b) := tc_inv a b (p11411 a b)
theorem p11413 : (c3521 a b) * TCGen.eval a b TCGen.a = (c3522 a b) := rfl
theorem p11414 : (c3522 a b) * TCGen.eval a b TCGen.A = (c3521 a b) := tc_inv a b (p11413 a b)
theorem p11415 : (c3522 a b) * TCGen.eval a b TCGen.b = (c3523 a b) := rfl
theorem p11416 : (c3523 a b) * TCGen.eval a b TCGen.B = (c3522 a b) := tc_inv a b (p11415 a b)
theorem p11417 : (c3523 a b) * TCGen.eval a b TCGen.A = (c3524 a b) := rfl
theorem p11418 : (c3524 a b) * TCGen.eval a b TCGen.a = (c3523 a b) := tc_inv a b (p11417 a b)
theorem p11419 : (c3524 a b) * TCGen.eval a b TCGen.B = (c3525 a b) := rfl
theorem p11420 : (c3525 a b) * TCGen.eval a b TCGen.b = (c3524 a b) := tc_inv a b (p11419 a b)
theorem p11421 : (c3525 a b) * TCGen.eval a b TCGen.a = (c3526 a b) := rfl
theorem p11422 : (c3526 a b) * TCGen.eval a b TCGen.A = (c3525 a b) := tc_inv a b (p11421 a b)
theorem p11423 : (c3526 a b) * TCGen.eval a b TCGen.b = (c661 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c73 a b)) (p189 a b)) (p390 a b)) (p11371 a b)) (p11411 a b)) (p11413 a b)) (p11415 a b)) (p11417 a b)) (p11419 a b)) (p11421 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c73 a b)) (p382 a b)) (p58 a b)) (p209 a b)) (p211 a b)) (p4887 a b)) (p1972 a b)) rfl
theorem p11424 : (c661 a b) * TCGen.eval a b TCGen.B = (c3526 a b) := tc_inv a b (p11423 a b)
theorem p11425 : (c3341 a b) * TCGen.eval a b TCGen.b = (c1743 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c73 a b)) (p189 a b)) (p390 a b)) (p392 a b)) (p6413 a b)) (p5356 a b)) (p10801 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c73 a b)) (p188 a b)) (p41 a b)) (p56 a b)) (p207 a b)) (p462 a b)) (p5304 a b)) (p842 a b)) (p5134 a b)) (p5406 a b)) rfl
theorem p11426 : (c1743 a b) * TCGen.eval a b TCGen.B = (c3341 a b) := tc_inv a b (p11425 a b)
theorem p11427 : (c1279 a b) * TCGen.eval a b TCGen.b = (c3527 a b) := rfl
theorem p11428 : (c3527 a b) * TCGen.eval a b TCGen.B = (c1279 a b) := tc_inv a b (p11427 a b)
theorem p11429 : (c3527 a b) * TCGen.eval a b TCGen.a = (c3528 a b) := rfl
theorem p11430 : (c3528 a b) * TCGen.eval a b TCGen.A = (c3527 a b) := tc_inv a b (p11429 a b)
theorem p11431 : (c3528 a b) * TCGen.eval a b TCGen.a = (c3529 a b) := rfl
theorem p11432 : (c3529 a b) * TCGen.eval a b TCGen.A = (c3528 a b) := tc_inv a b (p11431 a b)
theorem p11433 : (c3529 a b) * TCGen.eval a b TCGen.b = (c1599 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p191 a b)) (p11321 a b)) (p673 a b)) (p3758 a b)) (p11354 a b)) (p11427 a b)) (p11429 a b)) (p11431 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p400 a b)) (p3747 a b)) (p11373 a b)) rfl
theorem p11434 : (c1599 a b) * TCGen.eval a b TCGen.B = (c3529 a b) := tc_inv a b (p11433 a b)
theorem p11435 : (c1651 a b) * TCGen.eval a b TCGen.B = (c3530 a b) := rfl
theorem p11436 : (c3530 a b) * TCGen.eval a b TCGen.b = (c1651 a b) := tc_inv a b (p11435 a b)
theorem p11437 : (c3530 a b) * TCGen.eval a b TCGen.a = (c3531 a b) := rfl
theorem p11438 : (c3531 a b) * TCGen.eval a b TCGen.A = (c3530 a b) := tc_inv a b (p11437 a b)
theorem p11439 : (c3531 a b) * TCGen.eval a b TCGen.a = (c3532 a b) := rfl
theorem p11440 : (c3532 a b) * TCGen.eval a b TCGen.A = (c3531 a b) := tc_inv a b (p11439 a b)
theorem p11441 : (c3532 a b) * TCGen.eval a b TCGen.B = (c1210 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p191 a b)) (p11321 a b)) (p663 a b)) (p5054 a b)) (p11357 a b)) (p11435 a b)) (p11437 a b)) (p11439 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p390 a b)) (p11371 a b)) (p3637 a b)) rfl
theorem p11442 : (c1210 a b) * TCGen.eval a b TCGen.b = (c3532 a b) := tc_inv a b (p11441 a b)
theorem p11443 : (c3346 a b) * TCGen.eval a b TCGen.a = (c3533 a b) := rfl
theorem p11444 : (c3533 a b) * TCGen.eval a b TCGen.A = (c3346 a b) := tc_inv a b (p11443 a b)
theorem p11445 : (c3533 a b) * TCGen.eval a b TCGen.b = (c1590 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p191 a b)) (p11321 a b)) (p673 a b)) (p3556 a b)) (p3555 a b)) (p3758 a b)) (p10813 a b)) (p10815 a b)) (p10816 a b)) (p11443 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p191 a b)) (p388 a b)) (p11351 a b)) (p4900 a b)) (p4899 a b)) rfl
theorem p11446 : (c1590 a b) * TCGen.eval a b TCGen.B = (c3533 a b) := tc_inv a b (p11445 a b)
theorem p11447 : (c255 a b) * TCGen.eval a b TCGen.a = (c3534 a b) := rfl
theorem p11449 : (c3534 a b) * TCGen.eval a b TCGen.a = (c3535 a b) := rfl
theorem p11450 : (c3535 a b) * TCGen.eval a b TCGen.A = (c3534 a b) := tc_inv a b (p11449 a b)
theorem p11451 : (c3535 a b) * TCGen.eval a b TCGen.b = (c3536 a b) := rfl
theorem p11452 : (c3536 a b) * TCGen.eval a b TCGen.B = (c3535 a b) := tc_inv a b (p11451 a b)
theorem p11453 : (c3536 a b) * TCGen.eval a b TCGen.b = (c3537 a b) := rfl
theorem p11454 : (c3537 a b) * TCGen.eval a b TCGen.B = (c3536 a b) := tc_inv a b (p11453 a b)
theorem p11455 : (c3537 a b) * TCGen.eval a b TCGen.a = (c3538 a b) := rfl
theorem p11456 : (c3538 a b) * TCGen.eval a b TCGen.A = (c3537 a b) := tc_inv a b (p11455 a b)
theorem p11457 : (c3538 a b) * TCGen.eval a b TCGen.a = (c3539 a b) := rfl
theorem p11458 : (c3539 a b) * TCGen.eval a b TCGen.A = (c3538 a b) := tc_inv a b (p11457 a b)
theorem p11459 : (c3539 a b) * TCGen.eval a b TCGen.b = (c3540 a b) := rfl
theorem p11460 : (c3540 a b) * TCGen.eval a b TCGen.B = (c3539 a b) := tc_inv a b (p11459 a b)
theorem p11461 : (c3540 a b) * TCGen.eval a b TCGen.b = (c3541 a b) := rfl
theorem p11462 : (c3541 a b) * TCGen.eval a b TCGen.B = (c3540 a b) := tc_inv a b (p11461 a b)
theorem p11463 : (c3541 a b) * TCGen.eval a b TCGen.a = (c2054 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p191 a b)) (p11321 a b)) (p673 a b)) (p671 a b)) (p11447 a b)) (p11449 a b)) (p11451 a b)) (p11453 a b)) (p11455 a b)) (p11457 a b)) (p11459 a b)) (p11461 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p400 a b)) (p6414 a b)) (p6495 a b)) rfl
theorem p11464 : (c2054 a b) * TCGen.eval a b TCGen.A = (c3541 a b) := tc_inv a b (p11463 a b)
theorem p11465 : (c1634 a b) * TCGen.eval a b TCGen.B = (c3542 a b) := rfl
theorem p11466 : (c3542 a b) * TCGen.eval a b TCGen.b = (c1634 a b) := tc_inv a b (p11465 a b)
theorem p11467 : (c3542 a b) * TCGen.eval a b TCGen.A = (c3543 a b) := rfl
theorem p11468 : (c3543 a b) * TCGen.eval a b TCGen.a = (c3542 a b) := tc_inv a b (p11467 a b)
theorem p11469 : (c3542 a b) * TCGen.eval a b TCGen.a = (c3544 a b) := rfl
theorem p11470 : (c3544 a b) * TCGen.eval a b TCGen.A = (c3542 a b) := tc_inv a b (p11469 a b)
theorem p11471 : (c3544 a b) * TCGen.eval a b TCGen.B = (c1200 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p191 a b)) (p11321 a b)) (p663 a b)) (p3719 a b)) (p3718 a b)) (p5054 a b)) (p11465 a b)) (p11467 a b)) (p11468 a b)) (p11469 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p191 a b)) (p193 a b)) (p11345 a b)) (p3566 a b)) (p3565 a b)) rfl
theorem p11472 : (c1200 a b) * TCGen.eval a b TCGen.b = (c3544 a b) := tc_inv a b (p11471 a b)
theorem p11473 : (c251 a b) * TCGen.eval a b TCGen.a = (c3545 a b) := rfl
theorem p11474 : (c3545 a b) * TCGen.eval a b TCGen.A = (c251 a b) := tc_inv a b (p11473 a b)
theorem p11475 : (c3545 a b) * TCGen.eval a b TCGen.a = (c3546 a b) := rfl
theorem p11477 : (c3546 a b) * TCGen.eval a b TCGen.B = (c3547 a b) := rfl
theorem p11479 : (c3547 a b) * TCGen.eval a b TCGen.B = (c3548 a b) := rfl
theorem p11480 : (c3548 a b) * TCGen.eval a b TCGen.b = (c3547 a b) := tc_inv a b (p11479 a b)
theorem p11481 : (c3548 a b) * TCGen.eval a b TCGen.a = (c3549 a b) := rfl
theorem p11482 : (c3549 a b) * TCGen.eval a b TCGen.A = (c3548 a b) := tc_inv a b (p11481 a b)
theorem p11483 : (c3549 a b) * TCGen.eval a b TCGen.a = (c3550 a b) := rfl
theorem p11484 : (c3550 a b) * TCGen.eval a b TCGen.A = (c3549 a b) := tc_inv a b (p11483 a b)
theorem p11485 : (c3550 a b) * TCGen.eval a b TCGen.B = (c3551 a b) := rfl
theorem p11486 : (c3551 a b) * TCGen.eval a b TCGen.b = (c3550 a b) := tc_inv a b (p11485 a b)
theorem p11487 : (c3551 a b) * TCGen.eval a b TCGen.B = (c3541 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p191 a b)) (p11321 a b)) (p663 a b)) (p661 a b)) (p11473 a b)) (p11475 a b)) (p11477 a b)) (p11479 a b)) (p11481 a b)) (p11483 a b)) (p11485 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p390 a b)) (p392 a b)) (p6495 a b)) (p11464 a b)) rfl
theorem p11488 : (c3541 a b) * TCGen.eval a b TCGen.b = (c3551 a b) := tc_inv a b (p11487 a b)
theorem p11489 : (c1336 a b) * TCGen.eval a b TCGen.B = (c3552 a b) := rfl
theorem p11490 : (c3552 a b) * TCGen.eval a b TCGen.b = (c1336 a b) := tc_inv a b (p11489 a b)
theorem p11491 : (c3552 a b) * TCGen.eval a b TCGen.a = (c3553 a b) := rfl
theorem p11493 : (c3553 a b) * TCGen.eval a b TCGen.b = (c3554 a b) := rfl
theorem p11495 : (c3554 a b) * TCGen.eval a b TCGen.a = (c3555 a b) := rfl
theorem p11496 : (c3555 a b) * TCGen.eval a b TCGen.A = (c3554 a b) := tc_inv a b (p11495 a b)
theorem p11497 : (c3555 a b) * TCGen.eval a b TCGen.B = (c3556 a b) := rfl
theorem p11498 : (c3556 a b) * TCGen.eval a b TCGen.b = (c3555 a b) := tc_inv a b (p11497 a b)
theorem p11499 : (c3556 a b) * TCGen.eval a b TCGen.a = (c3557 a b) := rfl
theorem p11500 : (c3557 a b) * TCGen.eval a b TCGen.A = (c3556 a b) := tc_inv a b (p11499 a b)
theorem p11501 : (c3557 a b) * TCGen.eval a b TCGen.b = (c3558 a b) := rfl
theorem p11502 : (c3558 a b) * TCGen.eval a b TCGen.B = (c3557 a b) := tc_inv a b (p11501 a b)
theorem p11503 : (c3558 a b) * TCGen.eval a b TCGen.a = (c3559 a b) := rfl
theorem p11504 : (c3559 a b) * TCGen.eval a b TCGen.A = (c3558 a b) := tc_inv a b (p11503 a b)
theorem p11505 : (c3559 a b) * TCGen.eval a b TCGen.B = (c3560 a b) := rfl
theorem p11506 : (c3560 a b) * TCGen.eval a b TCGen.b = (c3559 a b) := tc_inv a b (p11505 a b)
theorem p11507 : (c3560 a b) * TCGen.eval a b TCGen.a = (c3521 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p191 a b)) (p193 a b)) (p3978 a b)) (p11489 a b)) (p11491 a b)) (p11493 a b)) (p11495 a b)) (p11497 a b)) (p11499 a b)) (p11501 a b)) (p11503 a b)) (p11505 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p390 a b)) (p11371 a b)) (p11411 a b)) rfl
theorem p11508 : (c3521 a b) * TCGen.eval a b TCGen.A = (c3560 a b) := tc_inv a b (p11507 a b)
theorem p11509 : (c3544 a b) * TCGen.eval a b TCGen.a = (c3561 a b) := rfl
theorem p11510 : (c3561 a b) * TCGen.eval a b TCGen.A = (c3544 a b) := tc_inv a b (p11509 a b)
theorem p11511 : (c3561 a b) * TCGen.eval a b TCGen.b = (c3562 a b) := rfl
theorem p11512 : (c3562 a b) * TCGen.eval a b TCGen.B = (c3561 a b) := tc_inv a b (p11511 a b)
theorem p11513 : (c3562 a b) * TCGen.eval a b TCGen.A = (c3563 a b) := rfl
theorem p11514 : (c3563 a b) * TCGen.eval a b TCGen.a = (c3562 a b) := tc_inv a b (p11513 a b)
theorem p11515 : (c3563 a b) * TCGen.eval a b TCGen.b = (c3564 a b) := rfl
theorem p11516 : (c3564 a b) * TCGen.eval a b TCGen.B = (c3563 a b) := tc_inv a b (p11515 a b)
theorem p11517 : (c3564 a b) * TCGen.eval a b TCGen.a = (c3565 a b) := rfl
theorem p11518 : (c3565 a b) * TCGen.eval a b TCGen.A = (c3564 a b) := tc_inv a b (p11517 a b)
theorem p11519 : (c3565 a b) * TCGen.eval a b TCGen.b = (c3566 a b) := rfl
theorem p11520 : (c3566 a b) * TCGen.eval a b TCGen.B = (c3565 a b) := tc_inv a b (p11519 a b)
theorem p11521 : (c3566 a b) * TCGen.eval a b TCGen.A = (c3567 a b) := rfl
theorem p11522 : (c3567 a b) * TCGen.eval a b TCGen.a = (c3566 a b) := tc_inv a b (p11521 a b)
theorem p11523 : (c3567 a b) * TCGen.eval a b TCGen.b = (c1727 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p191 a b)) (p193 a b)) (p11345 a b)) (p11472 a b)) (p11509 a b)) (p11511 a b)) (p11513 a b)) (p11515 a b)) (p11517 a b)) (p11519 a b)) (p11521 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p400 a b)) (p5356 a b)) (p5371 a b)) (p5367 a b)) rfl
theorem p11524 : (c1727 a b) * TCGen.eval a b TCGen.B = (c3567 a b) := tc_inv a b (p11523 a b)
theorem p11525 : (c1200 a b) * TCGen.eval a b TCGen.B = (c3568 a b) := rfl
theorem p11526 : (c3568 a b) * TCGen.eval a b TCGen.b = (c1200 a b) := tc_inv a b (p11525 a b)
theorem p11527 : (c3568 a b) * TCGen.eval a b TCGen.a = (c3569 a b) := rfl
theorem p11528 : (c3569 a b) * TCGen.eval a b TCGen.A = (c3568 a b) := tc_inv a b (p11527 a b)
theorem p11529 : (c3569 a b) * TCGen.eval a b TCGen.b = (c3570 a b) := rfl
theorem p11530 : (c3570 a b) * TCGen.eval a b TCGen.B = (c3569 a b) := tc_inv a b (p11529 a b)
theorem p11531 : (c3570 a b) * TCGen.eval a b TCGen.A = (c3571 a b) := rfl
theorem p11532 : (c3571 a b) * TCGen.eval a b TCGen.a = (c3570 a b) := tc_inv a b (p11531 a b)
theorem p11533 : (c3571 a b) * TCGen.eval a b TCGen.B = (c3572 a b) := rfl
theorem p11534 : (c3572 a b) * TCGen.eval a b TCGen.b = (c3571 a b) := tc_inv a b (p11533 a b)
theorem p11535 : (c3572 a b) * TCGen.eval a b TCGen.a = (c3573 a b) := rfl
theorem p11536 : (c3573 a b) * TCGen.eval a b TCGen.A = (c3572 a b) := tc_inv a b (p11535 a b)
theorem p11537 : (c3573 a b) * TCGen.eval a b TCGen.b = (c3574 a b) := rfl
theorem p11538 : (c3574 a b) * TCGen.eval a b TCGen.B = (c3573 a b) := tc_inv a b (p11537 a b)
theorem p11539 : (c3574 a b) * TCGen.eval a b TCGen.A = (c3575 a b) := rfl
theorem p11540 : (c3575 a b) * TCGen.eval a b TCGen.a = (c3574 a b) := tc_inv a b (p11539 a b)
theorem p11541 : (c3575 a b) * TCGen.eval a b TCGen.B = (c3576 a b) := rfl
theorem p11542 : (c3576 a b) * TCGen.eval a b TCGen.b = (c3575 a b) := tc_inv a b (p11541 a b)
theorem p11543 : (c3576 a b) * TCGen.eval a b TCGen.a = (c3358 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p191 a b)) (p193 a b)) (p11345 a b)) (p11525 a b)) (p11527 a b)) (p11529 a b)) (p11531 a b)) (p11533 a b)) (p11535 a b)) (p11537 a b)) (p11539 a b)) (p11541 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p390 a b)) (p4061 a b)) (p10841 a b)) rfl
theorem p11544 : (c3358 a b) * TCGen.eval a b TCGen.A = (c3576 a b) := tc_inv a b (p11543 a b)
theorem p11545 : (c1709 a b) * TCGen.eval a b TCGen.b = (c3577 a b) := rfl
theorem p11546 : (c3577 a b) * TCGen.eval a b TCGen.B = (c1709 a b) := tc_inv a b (p11545 a b)
theorem p11547 : (c3577 a b) * TCGen.eval a b TCGen.b = (c3578 a b) := rfl
theorem p11548 : (c3578 a b) * TCGen.eval a b TCGen.B = (c3577 a b) := tc_inv a b (p11547 a b)
theorem p11549 : (c3578 a b) * TCGen.eval a b TCGen.b = (c3579 a b) := rfl
theorem p11550 : (c3579 a b) * TCGen.eval a b TCGen.B = (c3578 a b) := tc_inv a b (p11549 a b)
theorem p11551 : (c3579 a b) * TCGen.eval a b TCGen.a = (c3580 a b) := rfl
theorem p11553 : (c3580 a b) * TCGen.eval a b TCGen.b = (c3581 a b) := rfl
theorem p11555 : (c3581 a b) * TCGen.eval a b TCGen.b = (c3521 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p191 a b)) (p193 a b)) (p195 a b)) (p8277 a b)) (p5274 a b)) (p11545 a b)) (p11547 a b)) (p11549 a b)) (p11551 a b)) (p11553 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p400 a b)) (p6414 a b)) (p393 a b)) (p11371 a b)) (p11411 a b)) rfl
theorem p11556 : (c3521 a b) * TCGen.eval a b TCGen.B = (c3581 a b) := tc_inv a b (p11555 a b)
theorem p11557 : (c3552 a b) * TCGen.eval a b TCGen.B = (c3582 a b) := rfl
theorem p11558 : (c3582 a b) * TCGen.eval a b TCGen.b = (c3552 a b) := tc_inv a b (p11557 a b)
theorem p11559 : (c3582 a b) * TCGen.eval a b TCGen.B = (c3583 a b) := rfl
theorem p11560 : (c3583 a b) * TCGen.eval a b TCGen.b = (c3582 a b) := tc_inv a b (p11559 a b)
theorem p11561 : (c3583 a b) * TCGen.eval a b TCGen.a = (c3584 a b) := rfl
theorem p11563 : (c3584 a b) * TCGen.eval a b TCGen.B = (c3585 a b) := rfl
theorem p11565 : (c3585 a b) * TCGen.eval a b TCGen.B = (c1253 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p191 a b)) (p388 a b)) (p8278 a b)) (p196 a b)) (p3978 a b)) (p11489 a b)) (p11557 a b)) (p11559 a b)) (p11561 a b)) (p11563 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c74 a b)) (p390 a b)) (p392 a b)) (p6413 a b)) (p3747 a b)) (p3745 a b)) rfl
theorem p11566 : (c1253 a b) * TCGen.eval a b TCGen.b = (c3585 a b) := tc_inv a b (p11565 a b)
theorem p11567 : (c3509 a b) * TCGen.eval a b TCGen.B = (c3586 a b) := rfl
theorem p11568 : (c3586 a b) * TCGen.eval a b TCGen.b = (c3509 a b) := tc_inv a b (p11567 a b)
theorem p11570 : (c1622 a b) * TCGen.eval a b TCGen.B = (c3587 a b) := rfl
theorem p11571 : (c3587 a b) * TCGen.eval a b TCGen.b = (c1622 a b) := tc_inv a b (p11570 a b)
theorem p11573 : (c3507 a b) * TCGen.eval a b TCGen.b = (c3588 a b) := rfl
theorem p11574 : (c3588 a b) * TCGen.eval a b TCGen.B = (c3507 a b) := tc_inv a b (p11573 a b)
theorem p11576 : (c3511 a b) * TCGen.eval a b TCGen.b = (c3589 a b) := rfl
theorem p11577 : (c3589 a b) * TCGen.eval a b TCGen.B = (c3511 a b) := tc_inv a b (p11576 a b)
theorem p11579 : (c1632 a b) * TCGen.eval a b TCGen.b = (c149 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p11321 a b)) (p673 a b)) (p3556 a b)) (p3555 a b)) (p671 a b)) (p669 a b)) (p668 a b)) (p5051 a b)) (p5049 a b)) (p5048 a b)) (path_step a b (path_nil a b (c75 a b)) (p11321 a b)) rfl
theorem p11580 : (c1632 a b) = (c252 a b) := tc_col_i a b (p11579 a b) (p663 a b) rfl
theorem p11581 : (c252 a b) = (c1632 a b) := tc_sym (p11580 a b)
theorem p11582 : (c1632 a b) = (c252 a b) := tc_sym (p11581 a b)
theorem p11583 : (c252 a b) = (c1632 a b) := tc_sym (p11582 a b)
theorem p11584 : (c1242 a b) = (c1631 a b) := tc_col a b (p11583 a b) (p3719 a b) (p5049 a b)
theorem p11585 : (c1631 a b) = (c1242 a b) := tc_sym (p11584 a b)
theorem p11586 : (c252 a b) = (c1632 a b) := tc_sym (p11582 a b)
theorem p11587 : (c251 a b) = (c255 a b) := tc_col a b (p11586 a b) (p661 a b) (p5050 a b)
theorem p11588 : (c255 a b) = (c251 a b) := tc_sym (p11587 a b)
theorem p11589 : (c1242 a b) = (c1631 a b) := tc_sym (p11585 a b)
theorem p11590 : (c1241 a b) = (c1630 a b) := tc_col a b (p11589 a b) (p3717 a b) (p5047 a b)
theorem p11591 : (c1630 a b) = (c1241 a b) := tc_sym (p11590 a b)
theorem p11592 : (c251 a b) = (c255 a b) := tc_sym (p11588 a b)
theorem p11593 : (c3545 a b) = (c3534 a b) := tc_col a b (p11592 a b) (p11473 a b) (p11447 a b)
theorem p11594 : (c3534 a b) = (c3545 a b) := tc_sym (p11593 a b)
theorem p11595 : (c3545 a b) = (c3534 a b) := tc_sym (p11594 a b)
theorem p11596 : (c251 a b) = (c255 a b) := tc_sym (p11588 a b)
theorem p11597 : (c250 a b) = (c254 a b) := tc_col a b (p11596 a b) (p659 a b) (p669 a b)
theorem p11598 : (c254 a b) = (c250 a b) := tc_sym (p11597 a b)
theorem p11599 : (c251 a b) = (c255 a b) := tc_sym (p11588 a b)
theorem p11600 : (c1257 a b) = (c256 a b) := tc_col a b (p11599 a b) (p3755 a b) (p670 a b)
theorem p11601 : (c256 a b) = (c1257 a b) := tc_sym (p11600 a b)
theorem p11602 : (c1257 a b) = (c256 a b) := tc_sym (p11601 a b)
theorem p11603 : (c1241 a b) = (c1630 a b) := tc_sym (p11591 a b)
theorem p11604 : (c1241 a b) * TCGen.eval a b TCGen.b = (c1610 a b) := tc_cong a b (p11603 a b) (p5045 a b) rfl
theorem p11605 : (c1610 a b) * TCGen.eval a b TCGen.B = (c1241 a b) := tc_inv a b (p11604 a b)
theorem p11606 : (c3534 a b) = (c3545 a b) := tc_sym (p11595 a b)
theorem p11607 : (c3535 a b) = (c3546 a b) := tc_col a b (p11606 a b) (p11449 a b) (p11475 a b)
theorem p11608 : (c3546 a b) = (c3535 a b) := tc_sym (p11607 a b)
theorem p11609 : (c3534 a b) = (c3545 a b) := tc_sym (p11595 a b)
theorem p11610 : (c3534 a b) * TCGen.eval a b TCGen.A = (c251 a b) := tc_cong a b (p11609 a b) (p11474 a b) rfl
theorem p11611 : (c251 a b) * TCGen.eval a b TCGen.a = (c3534 a b) := tc_inv a b (p11610 a b)
theorem p11612 : (c250 a b) = (c254 a b) := tc_sym (p11598 a b)
theorem p11613 : (c3128 a b) = (c253 a b) := tc_col a b (p11612 a b) (p10201 a b) (p667 a b)
theorem p11614 : (c253 a b) = (c3128 a b) := tc_sym (p11613 a b)
theorem p11615 : (c3128 a b) = (c253 a b) := tc_sym (p11614 a b)
theorem p11616 : (c250 a b) = (c254 a b) := tc_sym (p11598 a b)
theorem p11617 : (c249 a b) = (c2830 a b) := tc_col a b (p11616 a b) (p657 a b) (p9314 a b)
theorem p11618 : (c2830 a b) = (c249 a b) := tc_sym (p11617 a b)
theorem p11619 : (c256 a b) = (c1257 a b) := tc_sym (p11602 a b)
theorem p11620 : (c1195 a b) = (c1256 a b) := tc_col a b (p11619 a b) (p3556 a b) (p3753 a b)
theorem p11621 : (c1256 a b) = (c1195 a b) := tc_sym (p11620 a b)
theorem p11622 : (c256 a b) = (c1257 a b) := tc_sym (p11602 a b)
theorem p11623 : (c256 a b) * TCGen.eval a b TCGen.b = (c251 a b) := tc_cong a b (p11622 a b) (p3754 a b) rfl
theorem p11624 : (c251 a b) * TCGen.eval a b TCGen.B = (c256 a b) := tc_inv a b (p11623 a b)
theorem p11625 : (c3535 a b) = (c3546 a b) := tc_sym (p11608 a b)
theorem p11626 : (c3535 a b) * TCGen.eval a b TCGen.B = (c3547 a b) := tc_cong a b (p11625 a b) (p11477 a b) rfl
theorem p11627 : (c3547 a b) * TCGen.eval a b TCGen.b = (c3535 a b) := tc_inv a b (p11626 a b)
theorem p11628 : (c253 a b) = (c3128 a b) := tc_sym (p11615 a b)
theorem p11629 : (c2812 a b) = (c3129 a b) := tc_col a b (p11628 a b) (p9272 a b) (p10203 a b)
theorem p11630 : (c3129 a b) = (c2812 a b) := tc_sym (p11629 a b)
theorem p11631 : (c253 a b) = (c3128 a b) := tc_sym (p11615 a b)
theorem p11632 : (c253 a b) * TCGen.eval a b TCGen.B = (c250 a b) := tc_cong a b (p11631 a b) (p10202 a b) rfl
theorem p11633 : (c250 a b) * TCGen.eval a b TCGen.b = (c253 a b) := tc_inv a b (p11632 a b)
theorem p11634 : (c249 a b) = (c2830 a b) := tc_sym (p11618 a b)
theorem p11635 : (c2769 a b) = (c2831 a b) := tc_col a b (p11634 a b) (p9153 a b) (p9316 a b)
theorem p11636 : (c2831 a b) = (c2769 a b) := tc_sym (p11635 a b)
theorem p11637 : (c1195 a b) = (c1256 a b) := tc_sym (p11621 a b)
theorem p11638 : (c1260 a b) = (c1255 a b) := tc_col a b (p11637 a b) (p3761 a b) (p3751 a b)
theorem p11639 : (c1255 a b) = (c1260 a b) := tc_sym (p11638 a b)
theorem p11640 : (c1260 a b) = (c1255 a b) := tc_sym (p11639 a b)
theorem p11641 : (c2812 a b) = (c3129 a b) := tc_sym (p11630 a b)
theorem p11642 : (c2813 a b) = (c3130 a b) := tc_col a b (p11641 a b) (p9274 a b) (p10205 a b)
theorem p11643 : (c3130 a b) = (c2813 a b) := tc_sym (p11642 a b)
theorem p11644 : (c2769 a b) = (c2831 a b) := tc_sym (p11636 a b)
theorem p11645 : (c2834 a b) = (c2832 a b) := tc_col a b (p11644 a b) (p9325 a b) (p9318 a b)
theorem p11646 : (c2832 a b) = (c2834 a b) := tc_sym (p11645 a b)
theorem p11647 : (c2834 a b) = (c2832 a b) := tc_sym (p11646 a b)
theorem p11648 : (c1255 a b) = (c1260 a b) := tc_sym (p11640 a b)
theorem p11649 : (c3396 a b) = (c3399 a b) := tc_col a b (p11648 a b) (p10989 a b) (p10997 a b)
theorem p11650 : (c3399 a b) = (c3396 a b) := tc_sym (p11649 a b)
theorem p11651 : (c1255 a b) = (c1260 a b) := tc_sym (p11640 a b)
theorem p11652 : (c1255 a b) * TCGen.eval a b TCGen.b = (c1195 a b) := tc_cong a b (p11651 a b) (p3762 a b) rfl
theorem p11653 : (c1195 a b) * TCGen.eval a b TCGen.B = (c1255 a b) := tc_inv a b (p11652 a b)
theorem p11654 : (c2813 a b) = (c3130 a b) := tc_sym (p11643 a b)
theorem p11655 : (c3139 a b) = (c3137 a b) := tc_col a b (p11654 a b) (p10254 a b) (p10248 a b)
theorem p11656 : (c3137 a b) = (c3139 a b) := tc_sym (p11655 a b)
theorem p11657 : (c3139 a b) = (c3137 a b) := tc_sym (p11656 a b)
theorem p11658 : (c2813 a b) = (c3130 a b) := tc_sym (p11643 a b)
theorem p11659 : (c2813 a b) * TCGen.eval a b TCGen.b = (c571 a b) := tc_cong a b (p11658 a b) (p10207 a b) rfl
theorem p11660 : (c571 a b) * TCGen.eval a b TCGen.B = (c2813 a b) := tc_inv a b (p11659 a b)
theorem p11661 : (c2832 a b) = (c2834 a b) := tc_sym (p11647 a b)
theorem p11662 : (c2832 a b) * TCGen.eval a b TCGen.a = (c3309 a b) := tc_cong a b (p11661 a b) (p10719 a b) rfl
theorem p11663 : (c3309 a b) * TCGen.eval a b TCGen.A = (c2832 a b) := tc_inv a b (p11662 a b)
theorem p11664 : (c2832 a b) = (c2834 a b) := tc_sym (p11647 a b)
theorem p11665 : (c2843 a b) = (c2841 a b) := tc_col a b (p11664 a b) (p9377 a b) (p9371 a b)
theorem p11666 : (c2841 a b) = (c2843 a b) := tc_sym (p11665 a b)
theorem p11667 : (c2843 a b) = (c2841 a b) := tc_sym (p11666 a b)
theorem p11668 : (c2832 a b) = (c2834 a b) := tc_sym (p11647 a b)
theorem p11669 : (c2832 a b) * TCGen.eval a b TCGen.b = (c2769 a b) := tc_cong a b (p11668 a b) (p9326 a b) rfl
theorem p11670 : (c2769 a b) * TCGen.eval a b TCGen.B = (c2832 a b) := tc_inv a b (p11669 a b)
theorem p11671 : (c3396 a b) = (c3399 a b) := tc_sym (p11650 a b)
theorem p11672 : (c3396 a b) * TCGen.eval a b TCGen.B = (c3400 a b) := tc_cong a b (p11671 a b) (p10999 a b) rfl
theorem p11673 : (c3400 a b) * TCGen.eval a b TCGen.b = (c3396 a b) := tc_inv a b (p11672 a b)
theorem p11674 : (c3137 a b) = (c3139 a b) := tc_sym (p11657 a b)
theorem p11675 : (c3137 a b) * TCGen.eval a b TCGen.a = (c2813 a b) := tc_cong a b (p11674 a b) (p10253 a b) rfl
theorem p11676 : (c2813 a b) * TCGen.eval a b TCGen.A = (c3137 a b) := tc_inv a b (p11675 a b)
theorem p11677 : (c3137 a b) = (c3139 a b) := tc_sym (p11657 a b)
theorem p11678 : (c3137 a b) * TCGen.eval a b TCGen.b = (c3138 a b) := tc_cong a b (p11677 a b) (p10252 a b) rfl
theorem p11679 : (c3138 a b) * TCGen.eval a b TCGen.B = (c3137 a b) := tc_inv a b (p11678 a b)
theorem p11680 : (c2841 a b) = (c2843 a b) := tc_sym (p11667 a b)
theorem p11681 : (c2841 a b) * TCGen.eval a b TCGen.a = (c2832 a b) := tc_cong a b (p11680 a b) (p9376 a b) rfl
theorem p11682 : (c2832 a b) * TCGen.eval a b TCGen.A = (c2841 a b) := tc_inv a b (p11681 a b)
theorem p11683 : (c2841 a b) = (c2843 a b) := tc_sym (p11667 a b)
theorem p11684 : (c2841 a b) * TCGen.eval a b TCGen.b = (c2842 a b) := tc_cong a b (p11683 a b) (p9375 a b) rfl
theorem p11685 : (c2842 a b) * TCGen.eval a b TCGen.B = (c2841 a b) := tc_inv a b (p11684 a b)
theorem p11686 : (c3534 a b) * TCGen.eval a b TCGen.b = (c3590 a b) := rfl
theorem p11687 : (c3590 a b) * TCGen.eval a b TCGen.B = (c3534 a b) := tc_inv a b (p11686 a b)
theorem p11688 : (c3590 a b) * TCGen.eval a b TCGen.b = (c3591 a b) := rfl
theorem p11689 : (c3591 a b) * TCGen.eval a b TCGen.B = (c3590 a b) := tc_inv a b (p11688 a b)
theorem p11690 : (c3591 a b) * TCGen.eval a b TCGen.a = (c2523 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p11321 a b)) (p673 a b)) (p11623 a b)) (p11611 a b)) (p11686 a b)) (p11688 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p388 a b)) (p8278 a b)) (p11367 a b)) (p8296 a b)) (p8298 a b)) rfl
theorem p11691 : (c2523 a b) * TCGen.eval a b TCGen.A = (c3591 a b) := tc_inv a b (p11690 a b)
theorem p11692 : (c3534 a b) * TCGen.eval a b TCGen.B = (c3592 a b) := rfl
theorem p11693 : (c3592 a b) * TCGen.eval a b TCGen.b = (c3534 a b) := tc_inv a b (p11692 a b)
theorem p11694 : (c3592 a b) * TCGen.eval a b TCGen.B = (c3593 a b) := rfl
theorem p11695 : (c3593 a b) * TCGen.eval a b TCGen.b = (c3592 a b) := tc_inv a b (p11694 a b)
theorem p11696 : (c3593 a b) * TCGen.eval a b TCGen.a = (c2519 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p11321 a b)) (p663 a b)) (p661 a b)) (p11611 a b)) (p11692 a b)) (p11694 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p193 a b)) (p195 a b)) (p11367 a b)) (p8286 a b)) (p8288 a b)) rfl
theorem p11697 : (c2519 a b) * TCGen.eval a b TCGen.A = (c3593 a b) := tc_inv a b (p11696 a b)
theorem p11698 : (c1446 a b) * TCGen.eval a b TCGen.a = (c3594 a b) := rfl
theorem p11699 : (c3594 a b) * TCGen.eval a b TCGen.A = (c1446 a b) := tc_inv a b (p11698 a b)
theorem p11700 : (c3594 a b) * TCGen.eval a b TCGen.b = (c3595 a b) := rfl
theorem p11702 : (c3595 a b) * TCGen.eval a b TCGen.a = (c3596 a b) := rfl
theorem p11704 : (c3596 a b) * TCGen.eval a b TCGen.a = (c3597 a b) := rfl
theorem p11705 : (c3597 a b) * TCGen.eval a b TCGen.A = (c3596 a b) := tc_inv a b (p11704 a b)
theorem p11706 : (c3597 a b) * TCGen.eval a b TCGen.a = (c3598 a b) := rfl
theorem p11707 : (c3598 a b) * TCGen.eval a b TCGen.A = (c3597 a b) := tc_inv a b (p11706 a b)
theorem p11708 : (c3598 a b) * TCGen.eval a b TCGen.b = (c3599 a b) := rfl
theorem p11709 : (c3599 a b) * TCGen.eval a b TCGen.B = (c3598 a b) := tc_inv a b (p11708 a b)
theorem p11710 : (c3599 a b) * TCGen.eval a b TCGen.a = (c1589 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p11321 a b)) (p374 a b)) (p189 a b)) (p390 a b)) (p4061 a b)) (p4335 a b)) (p11698 a b)) (p11700 a b)) (p11702 a b)) (p11704 a b)) (p11706 a b)) (p11708 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p388 a b)) (p11351 a b)) (p4900 a b)) rfl
theorem p11711 : (c1589 a b) * TCGen.eval a b TCGen.A = (c3599 a b) := tc_inv a b (p11710 a b)
theorem p11712 : (c1736 a b) * TCGen.eval a b TCGen.a = (c3600 a b) := rfl
theorem p11714 : (c3600 a b) * TCGen.eval a b TCGen.B = (c3601 a b) := rfl
theorem p11716 : (c3601 a b) * TCGen.eval a b TCGen.a = (c3602 a b) := rfl
theorem p11718 : (c3602 a b) * TCGen.eval a b TCGen.a = (c3603 a b) := rfl
theorem p11719 : (c3603 a b) * TCGen.eval a b TCGen.A = (c3602 a b) := tc_inv a b (p11718 a b)
theorem p11720 : (c3603 a b) * TCGen.eval a b TCGen.a = (c3604 a b) := rfl
theorem p11721 : (c3604 a b) * TCGen.eval a b TCGen.A = (c3603 a b) := tc_inv a b (p11720 a b)
theorem p11722 : (c3604 a b) * TCGen.eval a b TCGen.B = (c3605 a b) := rfl
theorem p11723 : (c3605 a b) * TCGen.eval a b TCGen.b = (c3604 a b) := tc_inv a b (p11722 a b)
theorem p11724 : (c3605 a b) * TCGen.eval a b TCGen.a = (c1199 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p11321 a b)) (p374 a b)) (p189 a b)) (p400 a b)) (p5356 a b)) (p5390 a b)) (p11712 a b)) (p11714 a b)) (p11716 a b)) (p11718 a b)) (p11720 a b)) (p11722 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p193 a b)) (p11345 a b)) (p3566 a b)) rfl
theorem p11725 : (c1199 a b) * TCGen.eval a b TCGen.A = (c3605 a b) := tc_inv a b (p11724 a b)
theorem p11726 : (c1242 a b) * TCGen.eval a b TCGen.A = (c3606 a b) := rfl
theorem p11727 : (c3606 a b) * TCGen.eval a b TCGen.a = (c1242 a b) := tc_inv a b (p11726 a b)
theorem p11729 : (c1259 a b) * TCGen.eval a b TCGen.B = (c3607 a b) := rfl
theorem p11730 : (c3607 a b) * TCGen.eval a b TCGen.b = (c1259 a b) := tc_inv a b (p11729 a b)
theorem p11731 : (c3607 a b) * TCGen.eval a b TCGen.a = (c3608 a b) := rfl
theorem p11732 : (c3608 a b) * TCGen.eval a b TCGen.A = (c3607 a b) := tc_inv a b (p11731 a b)
theorem p11733 : (c3608 a b) * TCGen.eval a b TCGen.b = (c3609 a b) := rfl
theorem p11735 : (c3609 a b) * TCGen.eval a b TCGen.a = (c3610 a b) := rfl
theorem p11737 : (c3610 a b) * TCGen.eval a b TCGen.B = (c3611 a b) := rfl
theorem p11738 : (c3611 a b) * TCGen.eval a b TCGen.b = (c3610 a b) := tc_inv a b (p11737 a b)
theorem p11739 : (c3611 a b) * TCGen.eval a b TCGen.a = (c3612 a b) := rfl
theorem p11740 : (c3612 a b) * TCGen.eval a b TCGen.A = (c3611 a b) := tc_inv a b (p11739 a b)
theorem p11741 : (c3612 a b) * TCGen.eval a b TCGen.b = (c3613 a b) := rfl
theorem p11742 : (c3613 a b) * TCGen.eval a b TCGen.B = (c3612 a b) := tc_inv a b (p11741 a b)
theorem p11743 : (c3613 a b) * TCGen.eval a b TCGen.a = (c3614 a b) := rfl
theorem p11744 : (c3614 a b) * TCGen.eval a b TCGen.A = (c3613 a b) := tc_inv a b (p11743 a b)
theorem p11745 : (c3614 a b) * TCGen.eval a b TCGen.B = (c3615 a b) := rfl
theorem p11746 : (c3615 a b) * TCGen.eval a b TCGen.b = (c3614 a b) := tc_inv a b (p11745 a b)
theorem p11747 : (c3615 a b) * TCGen.eval a b TCGen.a = (c3568 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p11321 a b)) (p673 a b)) (p3758 a b)) (p11729 a b)) (p11731 a b)) (p11733 a b)) (p11735 a b)) (p11737 a b)) (p11739 a b)) (p11741 a b)) (p11743 a b)) (p11745 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p193 a b)) (p11345 a b)) (p11525 a b)) rfl
theorem p11748 : (c3568 a b) * TCGen.eval a b TCGen.A = (c3615 a b) := tc_inv a b (p11747 a b)
theorem p11749 : (c1258 a b) * TCGen.eval a b TCGen.b = (c3616 a b) := rfl
theorem p11751 : (c3616 a b) * TCGen.eval a b TCGen.A = (c3617 a b) := rfl
theorem p11753 : (c3617 a b) * TCGen.eval a b TCGen.b = (c3618 a b) := rfl
theorem p11754 : (c3618 a b) * TCGen.eval a b TCGen.B = (c3617 a b) := tc_inv a b (p11753 a b)
theorem p11755 : (c3618 a b) * TCGen.eval a b TCGen.a = (c3619 a b) := rfl
theorem p11756 : (c3619 a b) * TCGen.eval a b TCGen.A = (c3618 a b) := tc_inv a b (p11755 a b)
theorem p11757 : (c3619 a b) * TCGen.eval a b TCGen.b = (c3620 a b) := rfl
theorem p11758 : (c3620 a b) * TCGen.eval a b TCGen.B = (c3619 a b) := tc_inv a b (p11757 a b)
theorem p11759 : (c3620 a b) * TCGen.eval a b TCGen.A = (c3621 a b) := rfl
theorem p11760 : (c3621 a b) * TCGen.eval a b TCGen.a = (c3620 a b) := tc_inv a b (p11759 a b)
theorem p11761 : (c3621 a b) * TCGen.eval a b TCGen.b = (c3510 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p11321 a b)) (p673 a b)) (p3556 a b)) (p3554 a b)) (p3756 a b)) (p11749 a b)) (p11751 a b)) (p11753 a b)) (p11755 a b)) (p11757 a b)) (p11759 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p388 a b)) (p5274 a b)) (p11381 a b)) (p11383 a b)) rfl
theorem p11762 : (c3510 a b) * TCGen.eval a b TCGen.B = (c3621 a b) := tc_inv a b (p11761 a b)
theorem p11763 : (c3397 a b) * TCGen.eval a b TCGen.A = (c3622 a b) := rfl
theorem p11764 : (c3622 a b) * TCGen.eval a b TCGen.a = (c3397 a b) := tc_inv a b (p11763 a b)
theorem p11765 : (c3622 a b) * TCGen.eval a b TCGen.B = (c3623 a b) := rfl
theorem p11766 : (c3623 a b) * TCGen.eval a b TCGen.b = (c3622 a b) := tc_inv a b (p11765 a b)
theorem p11767 : (c3623 a b) * TCGen.eval a b TCGen.a = (c3624 a b) := rfl
theorem p11768 : (c3624 a b) * TCGen.eval a b TCGen.A = (c3623 a b) := tc_inv a b (p11767 a b)
theorem p11769 : (c3624 a b) * TCGen.eval a b TCGen.b = (c3625 a b) := rfl
theorem p11770 : (c3625 a b) * TCGen.eval a b TCGen.B = (c3624 a b) := tc_inv a b (p11769 a b)
theorem p11771 : (c3625 a b) * TCGen.eval a b TCGen.A = (c3626 a b) := rfl
theorem p11772 : (c3626 a b) * TCGen.eval a b TCGen.a = (c3625 a b) := tc_inv a b (p11771 a b)
theorem p11773 : (c3626 a b) * TCGen.eval a b TCGen.B = (c3627 a b) := rfl
theorem p11774 : (c3627 a b) * TCGen.eval a b TCGen.b = (c3626 a b) := tc_inv a b (p11773 a b)
theorem p11775 : (c3627 a b) * TCGen.eval a b TCGen.a = (c3552 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p11321 a b)) (p673 a b)) (p3556 a b)) (p11653 a b)) (p10989 a b)) (p10991 a b)) (p11763 a b)) (p11765 a b)) (p11767 a b)) (p11769 a b)) (p11771 a b)) (p11773 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p193 a b)) (p3978 a b)) (p11489 a b)) rfl
theorem p11776 : (c3552 a b) * TCGen.eval a b TCGen.A = (c3627 a b) := tc_inv a b (p11775 a b)
theorem p11777 : (c3352 a b) * TCGen.eval a b TCGen.b = (c3628 a b) := rfl
theorem p11778 : (c3628 a b) * TCGen.eval a b TCGen.B = (c3352 a b) := tc_inv a b (p11777 a b)
theorem p11779 : (c3628 a b) * TCGen.eval a b TCGen.b = (c3629 a b) := rfl
theorem p11780 : (c3629 a b) * TCGen.eval a b TCGen.B = (c3628 a b) := tc_inv a b (p11779 a b)
theorem p11781 : (c3629 a b) * TCGen.eval a b TCGen.a = (c3630 a b) := rfl
theorem p11783 : (c3630 a b) * TCGen.eval a b TCGen.b = (c3631 a b) := rfl
theorem p11785 : (c3631 a b) * TCGen.eval a b TCGen.b = (c3568 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p11321 a b)) (p673 a b)) (p11623 a b)) (p660 a b)) (p5054 a b)) (p10827 a b)) (p11777 a b)) (p11779 a b)) (p11781 a b)) (p11783 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p388 a b)) (p8278 a b)) (p196 a b)) (p11345 a b)) (p11525 a b)) rfl
theorem p11786 : (c3568 a b) * TCGen.eval a b TCGen.B = (c3631 a b) := tc_inv a b (p11785 a b)
theorem p11787 : (c3607 a b) * TCGen.eval a b TCGen.B = (c3632 a b) := rfl
theorem p11788 : (c3632 a b) * TCGen.eval a b TCGen.b = (c3607 a b) := tc_inv a b (p11787 a b)
theorem p11789 : (c3632 a b) * TCGen.eval a b TCGen.B = (c3633 a b) := rfl
theorem p11790 : (c3633 a b) * TCGen.eval a b TCGen.b = (c3632 a b) := tc_inv a b (p11789 a b)
theorem p11791 : (c3633 a b) * TCGen.eval a b TCGen.a = (c3634 a b) := rfl
theorem p11793 : (c3634 a b) * TCGen.eval a b TCGen.B = (c3635 a b) := rfl
theorem p11795 : (c3635 a b) * TCGen.eval a b TCGen.B = (c3636 a b) := rfl
theorem p11796 : (c3636 a b) * TCGen.eval a b TCGen.b = (c3635 a b) := tc_inv a b (p11795 a b)
theorem p11797 : (c3636 a b) * TCGen.eval a b TCGen.B = (c1590 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p11321 a b)) (p663 a b)) (p661 a b)) (p11624 a b)) (p3758 a b)) (p11729 a b)) (p11787 a b)) (p11789 a b)) (p11791 a b)) (p11793 a b)) (p11795 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c75 a b)) (p193 a b)) (p195 a b)) (p8277 a b)) (p11351 a b)) rfl
theorem p11798 : (c1590 a b) * TCGen.eval a b TCGen.b = (c3636 a b) := tc_inv a b (p11797 a b)
theorem p11799 : (c3533 a b) * TCGen.eval a b TCGen.a = (c3637 a b) := rfl
theorem p11800 : (c3637 a b) * TCGen.eval a b TCGen.A = (c3533 a b) := tc_inv a b (p11799 a b)
theorem p11802 : (c3542 a b) * TCGen.eval a b TCGen.B = (c3638 a b) := rfl
theorem p11803 : (c3638 a b) * TCGen.eval a b TCGen.b = (c3542 a b) := tc_inv a b (p11802 a b)
theorem p11805 : (c3533 a b) * TCGen.eval a b TCGen.B = (c3639 a b) := rfl
theorem p11806 : (c3639 a b) * TCGen.eval a b TCGen.b = (c3533 a b) := tc_inv a b (p11805 a b)
theorem p11808 : (c3346 a b) * TCGen.eval a b TCGen.b = (c3640 a b) := rfl
theorem p11809 : (c3640 a b) * TCGen.eval a b TCGen.B = (c3346 a b) := tc_inv a b (p11808 a b)
theorem p11811 : (c3544 a b) * TCGen.eval a b TCGen.b = (c3641 a b) := rfl
theorem p11812 : (c3641 a b) * TCGen.eval a b TCGen.B = (c3544 a b) := tc_inv a b (p11811 a b)
theorem p11814 : (c1337 a b) * TCGen.eval a b TCGen.a = (c1200 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p3980 a b)) (path_step a b (path_nil a b (c76 a b)) (p11345 a b)) rfl
theorem p11815 : (c1337 a b) = (c1199 a b) := tc_col_i a b (p11814 a b) (p3566 a b) rfl
theorem p11816 : (c1199 a b) = (c1337 a b) := tc_sym (p11815 a b)
theorem p11817 : (c1337 a b) = (c1199 a b) := tc_sym (p11816 a b)
theorem p11818 : (c1199 a b) = (c1337 a b) := tc_sym (p11817 a b)
theorem p11819 : (c3605 a b) = (c1336 a b) := tc_col a b (p11818 a b) (p11725 a b) (p3981 a b)
theorem p11820 : (c1336 a b) = (c3605 a b) := tc_sym (p11819 a b)
theorem p11821 : (c3605 a b) = (c1336 a b) := tc_sym (p11820 a b)
theorem p11822 : (c1199 a b) = (c1337 a b) := tc_sym (p11817 a b)
theorem p11823 : (c1198 a b) = (c1284 a b) := tc_col a b (p11822 a b) (p3564 a b) (p3982 a b)
theorem p11824 : (c1284 a b) = (c1198 a b) := tc_sym (p11823 a b)
theorem p11825 : (c1199 a b) = (c1337 a b) := tc_sym (p11817 a b)
theorem p11826 : (c1533 a b) = (c1422 a b) := tc_col a b (p11825 a b) (p4686 a b) (p4279 a b)
theorem p11827 : (c1422 a b) = (c1533 a b) := tc_sym (p11826 a b)
theorem p11828 : (c1533 a b) = (c1422 a b) := tc_sym (p11827 a b)
theorem p11829 : (c1336 a b) = (c3605 a b) := tc_sym (p11821 a b)
theorem p11830 : (c1336 a b) * TCGen.eval a b TCGen.a = (c1199 a b) := tc_cong a b (p11829 a b) (p11724 a b) rfl
theorem p11831 : (c1199 a b) * TCGen.eval a b TCGen.A = (c1336 a b) := tc_inv a b (p11830 a b)
theorem p11832 : (c1336 a b) = (c3605 a b) := tc_sym (p11821 a b)
theorem p11833 : (c3507 a b) = (c3604 a b) := tc_col a b (p11832 a b) (p11375 a b) (p11723 a b)
theorem p11834 : (c3604 a b) = (c3507 a b) := tc_sym (p11833 a b)
theorem p11835 : (c1198 a b) = (c1284 a b) := tc_sym (p11824 a b)
theorem p11836 : (c3326 a b) = (c1224 a b) := tc_col a b (p11835 a b) (p10765 a b) (p3843 a b)
theorem p11837 : (c1224 a b) = (c3326 a b) := tc_sym (p11836 a b)
theorem p11838 : (c3326 a b) = (c1224 a b) := tc_sym (p11837 a b)
theorem p11839 : (c1198 a b) = (c1284 a b) := tc_sym (p11824 a b)
theorem p11840 : (c1197 a b) = (c1349 a b) := tc_col a b (p11839 a b) (p3562 a b) (p4050 a b)
theorem p11841 : (c1349 a b) = (c1197 a b) := tc_sym (p11840 a b)
theorem p11842 : (c1198 a b) = (c1284 a b) := tc_sym (p11824 a b)
theorem p11843 : (c1528 a b) = (c1432 a b) := tc_col a b (p11842 a b) (p4674 a b) (p4303 a b)
theorem p11844 : (c1432 a b) = (c1528 a b) := tc_sym (p11843 a b)
theorem p11845 : (c1528 a b) = (c1432 a b) := tc_sym (p11844 a b)
theorem p11846 : (c1422 a b) = (c1533 a b) := tc_sym (p11828 a b)
theorem p11847 : (c1422 a b) * TCGen.eval a b TCGen.a = (c1534 a b) := tc_cong a b (p11846 a b) (p4688 a b) rfl
theorem p11848 : (c1534 a b) * TCGen.eval a b TCGen.A = (c1422 a b) := tc_inv a b (p11847 a b)
theorem p11849 : (c1422 a b) = (c1533 a b) := tc_sym (p11828 a b)
theorem p11850 : (c1422 a b) * TCGen.eval a b TCGen.b = (c1199 a b) := tc_cong a b (p11849 a b) (p4687 a b) rfl
theorem p11851 : (c1199 a b) * TCGen.eval a b TCGen.B = (c1422 a b) := tc_inv a b (p11850 a b)
theorem p11852 : (c3507 a b) = (c3604 a b) := tc_sym (p11834 a b)
theorem p11853 : (c3508 a b) = (c3603 a b) := tc_col a b (p11852 a b) (p11377 a b) (p11721 a b)
theorem p11854 : (c3603 a b) = (c3508 a b) := tc_sym (p11853 a b)
theorem p11855 : (c1224 a b) = (c3326 a b) := tc_sym (p11838 a b)
theorem p11856 : (c1224 a b) * TCGen.eval a b TCGen.A = (c1198 a b) := tc_cong a b (p11855 a b) (p10766 a b) rfl
theorem p11857 : (c1198 a b) * TCGen.eval a b TCGen.a = (c1224 a b) := tc_inv a b (p11856 a b)
theorem p11858 : (c1224 a b) = (c3326 a b) := tc_sym (p11838 a b)
theorem p11859 : (c1282 a b) = (c3327 a b) := tc_col a b (p11858 a b) (p3845 a b) (p10767 a b)
theorem p11860 : (c3327 a b) = (c1282 a b) := tc_sym (p11859 a b)
theorem p11861 : (c1197 a b) = (c1349 a b) := tc_sym (p11841 a b)
theorem p11862 : (c1225 a b) = (c1348 a b) := tc_col a b (p11861 a b) (p3678 a b) (p4048 a b)
theorem p11863 : (c1348 a b) = (c1225 a b) := tc_sym (p11862 a b)
theorem p11864 : (c1432 a b) = (c1528 a b) := tc_sym (p11845 a b)
theorem p11865 : (c1431 a b) = (c1529 a b) := tc_col a b (p11864 a b) (p4301 a b) (p4676 a b)
theorem p11866 : (c1529 a b) = (c1431 a b) := tc_sym (p11865 a b)
theorem p11867 : (c1432 a b) = (c1528 a b) := tc_sym (p11845 a b)
theorem p11868 : (c1432 a b) * TCGen.eval a b TCGen.B = (c1198 a b) := tc_cong a b (p11867 a b) (p4675 a b) rfl
theorem p11869 : (c1198 a b) * TCGen.eval a b TCGen.b = (c1432 a b) := tc_inv a b (p11868 a b)
theorem p11870 : (c3508 a b) = (c3603 a b) := tc_sym (p11854 a b)
theorem p11871 : (c3508 a b) * TCGen.eval a b TCGen.A = (c3602 a b) := tc_cong a b (p11870 a b) (p11719 a b) rfl
theorem p11872 : (c3602 a b) * TCGen.eval a b TCGen.a = (c3508 a b) := tc_inv a b (p11871 a b)
theorem p11873 : (c1282 a b) = (c3327 a b) := tc_sym (p11860 a b)
theorem p11874 : (c1398 a b) = (c3328 a b) := tc_col a b (p11873 a b) (p4173 a b) (p10769 a b)
theorem p11875 : (c3328 a b) = (c1398 a b) := tc_sym (p11874 a b)
theorem p11876 : (c1225 a b) = (c1348 a b) := tc_sym (p11863 a b)
theorem p11877 : (c1226 a b) = (c1347 a b) := tc_col a b (p11876 a b) (p3680 a b) (p4046 a b)
theorem p11878 : (c1347 a b) = (c1226 a b) := tc_sym (p11877 a b)
theorem p11879 : (c1431 a b) = (c1529 a b) := tc_sym (p11866 a b)
theorem p11880 : (c1431 a b) * TCGen.eval a b TCGen.a = (c1530 a b) := tc_cong a b (p11879 a b) (p4678 a b) rfl
theorem p11881 : (c1530 a b) * TCGen.eval a b TCGen.A = (c1431 a b) := tc_inv a b (p11880 a b)
theorem p11882 : (c1398 a b) = (c3328 a b) := tc_sym (p11875 a b)
theorem p11883 : (c1398 a b) * TCGen.eval a b TCGen.a = (c212 a b) := tc_cong a b (p11882 a b) (p10771 a b) rfl
theorem p11884 : (c212 a b) * TCGen.eval a b TCGen.A = (c1398 a b) := tc_inv a b (p11883 a b)
theorem p11885 : (c1226 a b) = (c1347 a b) := tc_sym (p11878 a b)
theorem p11886 : (c3413 a b) = (c1243 a b) := tc_col a b (p11885 a b) (p11033 a b) (p4044 a b)
theorem p11887 : (c1243 a b) = (c3413 a b) := tc_sym (p11886 a b)
theorem p11888 : (c3413 a b) = (c1243 a b) := tc_sym (p11887 a b)
theorem p11889 : (c1226 a b) = (c1347 a b) := tc_sym (p11878 a b)
theorem p11890 : (c3395 a b) = (c3450 a b) := tc_col a b (p11889 a b) (p10988 a b) (p11120 a b)
theorem p11891 : (c3450 a b) = (c3395 a b) := tc_sym (p11890 a b)
theorem p11892 : (c1243 a b) = (c3413 a b) := tc_sym (p11888 a b)
theorem p11893 : (c1243 a b) * TCGen.eval a b TCGen.a = (c1226 a b) := tc_cong a b (p11892 a b) (p11032 a b) rfl
theorem p11894 : (c1226 a b) * TCGen.eval a b TCGen.A = (c1243 a b) := tc_inv a b (p11893 a b)
theorem p11895 : (c1243 a b) = (c3413 a b) := tc_sym (p11888 a b)
theorem p11896 : (c1244 a b) = (c3412 a b) := tc_col a b (p11895 a b) (p3722 a b) (p11031 a b)
theorem p11897 : (c3412 a b) = (c1244 a b) := tc_sym (p11896 a b)
theorem p11898 : (c3395 a b) = (c3450 a b) := tc_sym (p11891 a b)
theorem p11899 : (c3395 a b) * TCGen.eval a b TCGen.a = (c3451 a b) := tc_cong a b (p11898 a b) (p11122 a b) rfl
theorem p11900 : (c3451 a b) * TCGen.eval a b TCGen.A = (c3395 a b) := tc_inv a b (p11899 a b)
theorem p11901 : (c1244 a b) = (c3412 a b) := tc_sym (p11897 a b)
theorem p11902 : (c1245 a b) = (c3411 a b) := tc_col a b (p11901 a b) (p3724 a b) (p11029 a b)
theorem p11903 : (c3411 a b) = (c1245 a b) := tc_sym (p11902 a b)
theorem p11904 : (c1245 a b) = (c3411 a b) := tc_sym (p11903 a b)
theorem p11905 : (c457 a b) = (c3410 a b) := tc_col a b (p11904 a b) (p10270 a b) (p11027 a b)
theorem p11906 : (c3410 a b) = (c457 a b) := tc_sym (p11905 a b)
theorem p11907 : (c457 a b) = (c3410 a b) := tc_sym (p11906 a b)
theorem p11908 : (c458 a b) = (c3409 a b) := tc_col a b (p11907 a b) (p1248 a b) (p11025 a b)
theorem p11909 : (c3409 a b) = (c458 a b) := tc_sym (p11908 a b)
theorem p11910 : (c458 a b) = (c3409 a b) := tc_sym (p11909 a b)
theorem p11911 : (c459 a b) = (c3408 a b) := tc_col a b (p11910 a b) (p1250 a b) (p11023 a b)
theorem p11912 : (c3408 a b) = (c459 a b) := tc_sym (p11911 a b)
theorem p11913 : (c459 a b) = (c3408 a b) := tc_sym (p11912 a b)
theorem p11914 : (c2075 a b) = (c1001 a b) := tc_col a b (p11913 a b) (p6547 a b) (p11021 a b)
theorem p11915 : (c1001 a b) = (c2075 a b) := tc_sym (p11914 a b)
theorem p11916 : (c2075 a b) = (c1001 a b) := tc_sym (p11915 a b)
theorem p11917 : (c1001 a b) = (c2075 a b) := tc_sym (p11916 a b)
theorem p11918 : (c1001 a b) * TCGen.eval a b TCGen.a = (c459 a b) := tc_cong a b (p11917 a b) (p6546 a b) rfl
theorem p11919 : (c459 a b) * TCGen.eval a b TCGen.A = (c1001 a b) := tc_inv a b (p11918 a b)
theorem p11920 : (c1001 a b) = (c2075 a b) := tc_sym (p11916 a b)
theorem p11921 : (c982 a b) = (c2074 a b) := tc_col a b (p11920 a b) (p2992 a b) (p6545 a b)
theorem p11922 : (c2074 a b) = (c982 a b) := tc_sym (p11921 a b)
theorem p11923 : (c982 a b) = (c2074 a b) := tc_sym (p11922 a b)
theorem p11924 : (c917 a b) = (c2073 a b) := tc_col a b (p11923 a b) (p2954 a b) (p6543 a b)
theorem p11925 : (c2073 a b) = (c917 a b) := tc_sym (p11924 a b)
theorem p11926 : (c917 a b) = (c2073 a b) := tc_sym (p11925 a b)
theorem p11927 : (c984 a b) = (c901 a b) := tc_col a b (p11926 a b) (p2950 a b) (p6541 a b)
theorem p11928 : (c901 a b) = (c984 a b) := tc_sym (p11927 a b)
theorem p11929 : (c984 a b) = (c901 a b) := tc_sym (p11928 a b)
theorem p11930 : (c901 a b) = (c984 a b) := tc_sym (p11929 a b)
theorem p11931 : (c901 a b) * TCGen.eval a b TCGen.a = (c917 a b) := tc_cong a b (p11930 a b) (p2951 a b) rfl
theorem p11932 : (c917 a b) * TCGen.eval a b TCGen.A = (c901 a b) := tc_inv a b (p11931 a b)
theorem p11933 : (c901 a b) = (c984 a b) := tc_sym (p11929 a b)
theorem p11934 : (c900 a b) = (c1049 a b) := tc_col a b (p11933 a b) (p2666 a b) (p3114 a b)
theorem p11935 : (c1049 a b) = (c900 a b) := tc_sym (p11934 a b)
theorem p11936 : (c901 a b) = (c984 a b) := tc_sym (p11929 a b)
theorem p11937 : (c902 a b) = (c2005 a b) := tc_col a b (p11936 a b) (p2667 a b) (p6280 a b)
theorem p11938 : (c2005 a b) = (c902 a b) := tc_sym (p11937 a b)
theorem p11939 : (c900 a b) = (c1049 a b) := tc_sym (p11935 a b)
theorem p11940 : (c918 a b) = (c1048 a b) := tc_col a b (p11939 a b) (p2745 a b) (p3112 a b)
theorem p11941 : (c1048 a b) = (c918 a b) := tc_sym (p11940 a b)
theorem p11942 : (c902 a b) = (c2005 a b) := tc_sym (p11938 a b)
theorem p11943 : (c903 a b) = (c2042 a b) := tc_col a b (p11942 a b) (p2669 a b) (p6466 a b)
theorem p11944 : (c2042 a b) = (c903 a b) := tc_sym (p11943 a b)
theorem p11945 : (c902 a b) = (c2005 a b) := tc_sym (p11938 a b)
theorem p11946 : (c2172 a b) = (c2004 a b) := tc_col a b (p11945 a b) (p6871 a b) (p6278 a b)
theorem p11947 : (c2004 a b) = (c2172 a b) := tc_sym (p11946 a b)
theorem p11948 : (c2172 a b) = (c2004 a b) := tc_sym (p11947 a b)
theorem p11949 : (c918 a b) = (c1048 a b) := tc_sym (p11941 a b)
theorem p11950 : (c919 a b) = (c1047 a b) := tc_col a b (p11949 a b) (p2747 a b) (p3110 a b)
theorem p11951 : (c1047 a b) = (c919 a b) := tc_sym (p11950 a b)
theorem p11952 : (c903 a b) = (c2042 a b) := tc_sym (p11944 a b)
theorem p11953 : (c2107 a b) = (c2043 a b) := tc_col a b (p11952 a b) (p6656 a b) (p6468 a b)
theorem p11954 : (c2043 a b) = (c2107 a b) := tc_sym (p11953 a b)
theorem p11955 : (c2107 a b) = (c2043 a b) := tc_sym (p11954 a b)
theorem p11956 : (c2004 a b) = (c2172 a b) := tc_sym (p11948 a b)
theorem p11957 : (c2004 a b) * TCGen.eval a b TCGen.a = (c902 a b) := tc_cong a b (p11956 a b) (p6870 a b) rfl
theorem p11958 : (c902 a b) * TCGen.eval a b TCGen.A = (c2004 a b) := tc_inv a b (p11957 a b)
theorem p11959 : (c2004 a b) = (c2172 a b) := tc_sym (p11948 a b)
theorem p11960 : (c2009 a b) = (c2171 a b) := tc_col a b (p11959 a b) (p6340 a b) (p6869 a b)
theorem p11961 : (c2171 a b) = (c2009 a b) := tc_sym (p11960 a b)
theorem p11962 : (c919 a b) = (c1047 a b) := tc_sym (p11951 a b)
theorem p11963 : (c919 a b) * TCGen.eval a b TCGen.A = (c215 a b) := tc_cong a b (p11962 a b) (p3108 a b) rfl
theorem p11964 : (c215 a b) * TCGen.eval a b TCGen.a = (c919 a b) := tc_inv a b (p11963 a b)
theorem p11965 : (c919 a b) = (c1047 a b) := tc_sym (p11951 a b)
theorem p11966 : (c919 a b) * TCGen.eval a b TCGen.B = (c1096 a b) := tc_cong a b (p11965 a b) (p3238 a b) rfl
theorem p11967 : (c1096 a b) * TCGen.eval a b TCGen.b = (c919 a b) := tc_inv a b (p11966 a b)
theorem p11968 : (c2043 a b) = (c2107 a b) := tc_sym (p11955 a b)
theorem p11969 : (c2044 a b) = (c2216 a b) := tc_col a b (p11968 a b) (p6470 a b) (p6981 a b)
theorem p11970 : (c2216 a b) = (c2044 a b) := tc_sym (p11969 a b)
theorem p11971 : (c2043 a b) = (c2107 a b) := tc_sym (p11955 a b)
theorem p11972 : (c2043 a b) * TCGen.eval a b TCGen.A = (c1985 a b) := tc_cong a b (p11971 a b) (p6654 a b) rfl
theorem p11973 : (c1985 a b) * TCGen.eval a b TCGen.a = (c2043 a b) := tc_inv a b (p11972 a b)
theorem p11974 : (c2043 a b) = (c2107 a b) := tc_sym (p11955 a b)
theorem p11975 : (c2043 a b) * TCGen.eval a b TCGen.b = (c903 a b) := tc_cong a b (p11974 a b) (p6655 a b) rfl
theorem p11976 : (c903 a b) * TCGen.eval a b TCGen.B = (c2043 a b) := tc_inv a b (p11975 a b)
theorem p11977 : (c2009 a b) = (c2171 a b) := tc_sym (p11961 a b)
theorem p11978 : (c2010 a b) = (c2170 a b) := tc_col a b (p11977 a b) (p6342 a b) (p6867 a b)
theorem p11979 : (c2170 a b) = (c2010 a b) := tc_sym (p11978 a b)
theorem p11980 : (c2044 a b) = (c2216 a b) := tc_sym (p11970 a b)
theorem p11981 : (c2044 a b) * TCGen.eval a b TCGen.B = (c2215 a b) := tc_cong a b (p11980 a b) (p6979 a b) rfl
theorem p11982 : (c2215 a b) * TCGen.eval a b TCGen.b = (c2044 a b) := tc_inv a b (p11981 a b)
theorem p11983 : (c2010 a b) = (c2170 a b) := tc_sym (p11979 a b)
theorem p11984 : (c2010 a b) * TCGen.eval a b TCGen.A = (c2016 a b) := tc_cong a b (p11983 a b) (p6865 a b) rfl
theorem p11985 : (c2016 a b) * TCGen.eval a b TCGen.a = (c2010 a b) := tc_inv a b (p11984 a b)
theorem p11986 : (c3553 a b) * TCGen.eval a b TCGen.B = (c3642 a b) := rfl
theorem p11987 : (c3642 a b) * TCGen.eval a b TCGen.b = (c3553 a b) := tc_inv a b (p11986 a b)
theorem p11988 : (c3642 a b) * TCGen.eval a b TCGen.a = (c2518 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11489 a b)) (p11491 a b)) (p11986 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p195 a b)) (p11367 a b)) (p8286 a b)) rfl
theorem p11989 : (c2518 a b) * TCGen.eval a b TCGen.A = (c3642 a b) := tc_inv a b (p11988 a b)
theorem p11990 : (c2380 a b) * TCGen.eval a b TCGen.a = (c80 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11830 a b)) (p11851 a b)) (p11847 a b)) (p4690 a b)) (p4692 a b)) (p7636 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p195 a b)) (p11367 a b)) (p8259 a b)) (p201 a b)) rfl
theorem p11991 : (c2380 a b) = (c502 a b) := tc_col_i a b (p11990 a b) (p1413 a b) rfl
theorem p11992 : (c502 a b) = (c2380 a b) := tc_sym (p11991 a b)
theorem p11993 : (c2380 a b) = (c502 a b) := tc_sym (p11992 a b)
theorem p11994 : (c502 a b) = (c2380 a b) := tc_sym (p11993 a b)
theorem p11995 : (c541 a b) = (c483 a b) := tc_col a b (p11994 a b) (p1568 a b) (p7637 a b)
theorem p11996 : (c483 a b) = (c541 a b) := tc_sym (p11995 a b)
theorem p11997 : (c541 a b) = (c483 a b) := tc_sym (p11996 a b)
theorem p11998 : (c502 a b) = (c2380 a b) := tc_sym (p11993 a b)
theorem p11999 : (c2438 a b) = (c2381 a b) := tc_col a b (p11998 a b) (p7979 a b) (p7638 a b)
theorem p12000 : (c2381 a b) = (c2438 a b) := tc_sym (p11999 a b)
theorem p12001 : (c2438 a b) = (c2381 a b) := tc_sym (p12000 a b)
theorem p12002 : (c483 a b) = (c541 a b) := tc_sym (p11997 a b)
theorem p12003 : (c483 a b) * TCGen.eval a b TCGen.a = (c502 a b) := tc_cong a b (p12002 a b) (p1567 a b) rfl
theorem p12004 : (c502 a b) * TCGen.eval a b TCGen.A = (c483 a b) := tc_inv a b (p12003 a b)
theorem p12005 : (c483 a b) = (c541 a b) := tc_sym (p11997 a b)
theorem p12006 : (c1535 a b) = (c1420 a b) := tc_col a b (p12005 a b) (p4693 a b) (p4272 a b)
theorem p12007 : (c1420 a b) = (c1535 a b) := tc_sym (p12006 a b)
theorem p12008 : (c1535 a b) = (c1420 a b) := tc_sym (p12007 a b)
theorem p12009 : (c483 a b) = (c541 a b) := tc_sym (p11997 a b)
theorem p12010 : (c484 a b) = (c540 a b) := tc_col a b (p12009 a b) (p1349 a b) (p1566 a b)
theorem p12011 : (c540 a b) = (c484 a b) := tc_sym (p12010 a b)
theorem p12015 : (c2381 a b) = (c2438 a b) := tc_sym (p12001 a b)
theorem p12016 : (c2381 a b) * TCGen.eval a b TCGen.A = (c1182 a b) := tc_cong a b (p12015 a b) (p7977 a b) rfl
theorem p12017 : (c1182 a b) * TCGen.eval a b TCGen.a = (c2381 a b) := tc_inv a b (p12016 a b)
theorem p12018 : (c2381 a b) = (c2438 a b) := tc_sym (p12001 a b)
theorem p12019 : (c2381 a b) * TCGen.eval a b TCGen.b = (c502 a b) := tc_cong a b (p12018 a b) (p7978 a b) rfl
theorem p12020 : (c502 a b) * TCGen.eval a b TCGen.B = (c2381 a b) := tc_inv a b (p12019 a b)
theorem p12021 : (c2381 a b) = (c2438 a b) := tc_sym (p12001 a b)
theorem p12022 : (c2381 a b) * TCGen.eval a b TCGen.B = (c2466 a b) := tc_cong a b (p12021 a b) (p8098 a b) rfl
theorem p12023 : (c2466 a b) * TCGen.eval a b TCGen.b = (c2381 a b) := tc_inv a b (p12022 a b)
theorem p12024 : (c1420 a b) = (c1535 a b) := tc_sym (p12008 a b)
theorem p12025 : (c1420 a b) * TCGen.eval a b TCGen.A = (c1534 a b) := tc_cong a b (p12024 a b) (p4691 a b) rfl
theorem p12026 : (c1534 a b) * TCGen.eval a b TCGen.a = (c1420 a b) := tc_inv a b (p12025 a b)
theorem p12027 : (c1420 a b) = (c1535 a b) := tc_sym (p12008 a b)
theorem p12028 : (c1420 a b) * TCGen.eval a b TCGen.B = (c483 a b) := tc_cong a b (p12027 a b) (p4692 a b) rfl
theorem p12029 : (c483 a b) * TCGen.eval a b TCGen.b = (c1420 a b) := tc_inv a b (p12028 a b)
theorem p12030 : (c484 a b) = (c540 a b) := tc_sym (p12011 a b)
theorem p12031 : (c485 a b) = (c866 a b) := tc_col a b (p12030 a b) (p1351 a b) (p2536 a b)
theorem p12032 : (c866 a b) = (c485 a b) := tc_sym (p12031 a b)
theorem p12033 : (c484 a b) = (c540 a b) := tc_sym (p12011 a b)
theorem p12034 : (c1564 a b) = (c539 a b) := tc_col a b (p12033 a b) (p4770 a b) (p1564 a b)
theorem p12035 : (c539 a b) = (c1564 a b) := tc_sym (p12034 a b)
theorem p12036 : (c1564 a b) = (c539 a b) := tc_sym (p12035 a b)
theorem p12037 : (c484 a b) = (c540 a b) := tc_sym (p12011 a b)
theorem p12038 : (c1532 a b) = (c1428 a b) := tc_col a b (p12037 a b) (p4685 a b) (p4434 a b)
theorem p12039 : (c1428 a b) = (c1532 a b) := tc_sym (p12038 a b)
theorem p12040 : (c1532 a b) = (c1428 a b) := tc_sym (p12039 a b)
theorem p12041 : (c485 a b) = (c866 a b) := tc_sym (p12032 a b)
theorem p12042 : (c744 a b) = (c867 a b) := tc_col a b (p12041 a b) (p2286 a b) (p2538 a b)
theorem p12043 : (c867 a b) = (c744 a b) := tc_sym (p12042 a b)
theorem p12044 : (c539 a b) = (c1564 a b) := tc_sym (p12036 a b)
theorem p12045 : (c539 a b) * TCGen.eval a b TCGen.a = (c484 a b) := tc_cong a b (p12044 a b) (p4769 a b) rfl
theorem p12046 : (c484 a b) * TCGen.eval a b TCGen.A = (c539 a b) := tc_inv a b (p12045 a b)
theorem p12047 : (c539 a b) = (c1564 a b) := tc_sym (p12036 a b)
theorem p12048 : (c551 a b) = (c1563 a b) := tc_col a b (p12047 a b) (p1613 a b) (p4768 a b)
theorem p12049 : (c1563 a b) = (c551 a b) := tc_sym (p12048 a b)
theorem p12050 : (c1428 a b) = (c1532 a b) := tc_sym (p12040 a b)
theorem p12051 : (c1428 a b) * TCGen.eval a b TCGen.b = (c484 a b) := tc_cong a b (p12050 a b) (p4684 a b) rfl
theorem p12052 : (c484 a b) * TCGen.eval a b TCGen.B = (c1428 a b) := tc_inv a b (p12051 a b)
theorem p12053 : (c1428 a b) = (c1532 a b) := tc_sym (p12040 a b)
theorem p12054 : (c1429 a b) = (c1531 a b) := tc_col a b (p12053 a b) (p4294 a b) (p4683 a b)
theorem p12055 : (c1531 a b) = (c1429 a b) := tc_sym (p12054 a b)
theorem p12056 : (c744 a b) = (c867 a b) := tc_sym (p12043 a b)
theorem p12057 : (c745 a b) = (c815 a b) := tc_col a b (p12056 a b) (p2200 a b) (p2540 a b)
theorem p12058 : (c815 a b) = (c745 a b) := tc_sym (p12057 a b)
theorem p12059 : (c551 a b) = (c1563 a b) := tc_sym (p12049 a b)
theorem p12060 : (c552 a b) = (c1562 a b) := tc_col a b (p12059 a b) (p1615 a b) (p4766 a b)
theorem p12061 : (c1562 a b) = (c552 a b) := tc_sym (p12060 a b)
theorem p12062 : (c1429 a b) = (c1531 a b) := tc_sym (p12055 a b)
theorem p12063 : (c1429 a b) * TCGen.eval a b TCGen.A = (c1530 a b) := tc_cong a b (p12062 a b) (p4681 a b) rfl
theorem p12065 : (c745 a b) = (c815 a b) := tc_sym (p12058 a b)
theorem p12066 : (c745 a b) * TCGen.eval a b TCGen.a = (c774 a b) := tc_cong a b (p12065 a b) (p2410 a b) rfl
theorem p12067 : (c774 a b) * TCGen.eval a b TCGen.A = (c745 a b) := tc_inv a b (p12066 a b)
theorem p12068 : (c552 a b) = (c1562 a b) := tc_sym (p12061 a b)
theorem p12069 : (c2957 a b) = (c111 a b) := tc_col a b (p12068 a b) (p9693 a b) (p8794 a b)
theorem p12070 : (c111 a b) = (c2957 a b) := tc_sym (p12069 a b)
theorem p12071 : (c2957 a b) = (c111 a b) := tc_sym (p12070 a b)
theorem p12072 : (c552 a b) = (c1562 a b) := tc_sym (p12061 a b)
theorem p12073 : (c2950 a b) = (c2836 a b) := tc_col a b (p12072 a b) (p9673 a b) (p9332 a b)
theorem p12074 : (c2836 a b) = (c2950 a b) := tc_sym (p12073 a b)
theorem p12075 : (c2950 a b) = (c2836 a b) := tc_sym (p12074 a b)
theorem p12076 : (c111 a b) = (c2957 a b) := tc_sym (p12071 a b)
theorem p12077 : (c111 a b) * TCGen.eval a b TCGen.a = (c552 a b) := tc_cong a b (p12076 a b) (p9692 a b) rfl
theorem p12078 : (c552 a b) * TCGen.eval a b TCGen.A = (c111 a b) := tc_inv a b (p12077 a b)
theorem p12079 : (c111 a b) = (c2957 a b) := tc_sym (p12071 a b)
theorem p12080 : (c110 a b) = (c2956 a b) := tc_col a b (p12079 a b) (p280 a b) (p9691 a b)
theorem p12081 : (c2956 a b) = (c110 a b) := tc_sym (p12080 a b)
theorem p12082 : (c2836 a b) = (c2950 a b) := tc_sym (p12075 a b)
theorem p12083 : (c2836 a b) * TCGen.eval a b TCGen.A = (c2949 a b) := tc_cong a b (p12082 a b) (p9671 a b) rfl
theorem p12084 : (c2949 a b) * TCGen.eval a b TCGen.a = (c2836 a b) := tc_inv a b (p12083 a b)
theorem p12085 : (c2836 a b) = (c2950 a b) := tc_sym (p12075 a b)
theorem p12086 : (c2836 a b) * TCGen.eval a b TCGen.b = (c552 a b) := tc_cong a b (p12085 a b) (p9672 a b) rfl
theorem p12087 : (c552 a b) * TCGen.eval a b TCGen.B = (c2836 a b) := tc_inv a b (p12086 a b)
theorem p12088 : (c110 a b) = (c2956 a b) := tc_sym (p12081 a b)
theorem p12089 : (c109 a b) = (c2955 a b) := tc_col a b (p12088 a b) (p278 a b) (p9689 a b)
theorem p12090 : (c2955 a b) = (c109 a b) := tc_sym (p12089 a b)
theorem p12091 : (c109 a b) = (c2955 a b) := tc_sym (p12090 a b)
theorem p12092 : (c109 a b) * TCGen.eval a b TCGen.A = (c2954 a b) := tc_cong a b (p12091 a b) (p9687 a b) rfl
theorem p12093 : (c2954 a b) * TCGen.eval a b TCGen.a = (c109 a b) := tc_inv a b (p12092 a b)
theorem p12094 : (c3588 a b) * TCGen.eval a b TCGen.A = (c3643 a b) := rfl
theorem p12095 : (c3643 a b) * TCGen.eval a b TCGen.a = (c3588 a b) := tc_inv a b (p12094 a b)
theorem p12096 : (c3643 a b) * TCGen.eval a b TCGen.a = (c3582 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11375 a b)) (p11377 a b)) (p11378 a b)) (p11573 a b)) (p12094 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11489 a b)) (p11776 a b)) (p11775 a b)) (p11557 a b)) rfl
theorem p12097 : (c3588 a b) = (c3582 a b) := tc_col a b rfl (p12095 a b) (p12096 a b)
theorem p12098 : (c3582 a b) = (c3588 a b) := tc_sym (p12097 a b)
theorem p12099 : (c3588 a b) = (c3582 a b) := tc_sym (p12098 a b)
theorem p12100 : (c3582 a b) = (c3588 a b) := tc_sym (p12099 a b)
theorem p12101 : (c3582 a b) * TCGen.eval a b TCGen.A = (c3643 a b) := tc_cong a b (p12100 a b) (p12094 a b) rfl
theorem p12102 : (c3643 a b) * TCGen.eval a b TCGen.a = (c3582 a b) := tc_inv a b (p12101 a b)
theorem p12103 : (c3582 a b) = (c3588 a b) := tc_sym (p12099 a b)
theorem p12104 : (c3583 a b) = (c3507 a b) := tc_col a b (p12103 a b) (p11559 a b) (p11574 a b)
theorem p12105 : (c3507 a b) = (c3583 a b) := tc_sym (p12104 a b)
theorem p12106 : (c3583 a b) = (c3507 a b) := tc_sym (p12105 a b)
theorem p12107 : (c3507 a b) = (c3583 a b) := tc_sym (p12106 a b)
theorem p12108 : (c1622 a b) = (c3584 a b) := tc_col a b (p12107 a b) (p11379 a b) (p11561 a b)
theorem p12109 : (c3584 a b) = (c1622 a b) := tc_sym (p12108 a b)
theorem p12110 : (c3507 a b) = (c3583 a b) := tc_sym (p12106 a b)
theorem p12111 : (c3507 a b) * TCGen.eval a b TCGen.b = (c3582 a b) := tc_cong a b (p12110 a b) (p11560 a b) rfl
theorem p12112 : (c3582 a b) * TCGen.eval a b TCGen.B = (c3507 a b) := tc_inv a b (p12111 a b)
theorem p12113 : (c1622 a b) = (c3584 a b) := tc_sym (p12109 a b)
theorem p12114 : (c3587 a b) = (c3585 a b) := tc_col a b (p12113 a b) (p11570 a b) (p11563 a b)
theorem p12115 : (c3585 a b) = (c3587 a b) := tc_sym (p12114 a b)
theorem p12116 : (c3587 a b) = (c3585 a b) := tc_sym (p12115 a b)
theorem p12117 : (c3585 a b) = (c3587 a b) := tc_sym (p12116 a b)
theorem p12118 : (c3585 a b) * TCGen.eval a b TCGen.b = (c1622 a b) := tc_cong a b (p12117 a b) (p11571 a b) rfl
theorem p12119 : (c1622 a b) * TCGen.eval a b TCGen.B = (c3585 a b) := tc_inv a b (p12118 a b)
theorem p12120 : (c3582 a b) * TCGen.eval a b TCGen.a = (c3644 a b) := rfl
theorem p12121 : (c3644 a b) * TCGen.eval a b TCGen.A = (c3582 a b) := tc_inv a b (p12120 a b)
theorem p12122 : (c3644 a b) * TCGen.eval a b TCGen.b = (c3645 a b) := rfl
theorem p12123 : (c3645 a b) * TCGen.eval a b TCGen.B = (c3644 a b) := tc_inv a b (p12122 a b)
theorem p12124 : (c3645 a b) * TCGen.eval a b TCGen.b = (c3646 a b) := rfl
theorem p12125 : (c3646 a b) * TCGen.eval a b TCGen.B = (c3645 a b) := tc_inv a b (p12124 a b)
theorem p12126 : (c3646 a b) * TCGen.eval a b TCGen.a = (c3639 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11375 a b)) (p12111 a b)) (p12120 a b)) (p12122 a b)) (p12124 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p194 a b)) (p388 a b)) (p11351 a b)) (p11446 a b)) (p11805 a b)) rfl
theorem p12127 : (c3639 a b) * TCGen.eval a b TCGen.A = (c3646 a b) := tc_inv a b (p12126 a b)
theorem p12128 : (c3644 a b) * TCGen.eval a b TCGen.B = (c3647 a b) := rfl
theorem p12129 : (c3647 a b) * TCGen.eval a b TCGen.b = (c3644 a b) := tc_inv a b (p12128 a b)
theorem p12130 : (c3647 a b) * TCGen.eval a b TCGen.B = (c3648 a b) := rfl
theorem p12131 : (c3648 a b) * TCGen.eval a b TCGen.b = (c3647 a b) := tc_inv a b (p12130 a b)
theorem p12132 : (c3648 a b) * TCGen.eval a b TCGen.a = (c3635 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11489 a b)) (p11557 a b)) (p12120 a b)) (p12128 a b)) (p12130 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p195 a b)) (p8277 a b)) (p11351 a b)) (p11798 a b)) (p11796 a b)) rfl
theorem p12133 : (c3635 a b) * TCGen.eval a b TCGen.A = (c3648 a b) := tc_inv a b (p12132 a b)
theorem p12134 : (c3561 a b) * TCGen.eval a b TCGen.a = (c3649 a b) := rfl
theorem p12135 : (c3649 a b) * TCGen.eval a b TCGen.A = (c3561 a b) := tc_inv a b (p12134 a b)
theorem p12136 : (c3649 a b) * TCGen.eval a b TCGen.a = (c3650 a b) := rfl
theorem p12137 : (c3650 a b) * TCGen.eval a b TCGen.A = (c3649 a b) := tc_inv a b (p12136 a b)
theorem p12138 : (c3650 a b) * TCGen.eval a b TCGen.b = (c3651 a b) := rfl
theorem p12139 : (c3651 a b) * TCGen.eval a b TCGen.B = (c3650 a b) := tc_inv a b (p12138 a b)
theorem p12140 : (c3651 a b) * TCGen.eval a b TCGen.a = (c3606 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11830 a b)) (p3565 a b)) (p11472 a b)) (p11509 a b)) (p12134 a b)) (p12136 a b)) (p12138 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p194 a b)) (p192 a b)) (p190 a b)) (p373 a b)) (p663 a b)) (p3719 a b)) (p11726 a b)) rfl
theorem p12141 : (c3606 a b) * TCGen.eval a b TCGen.A = (c3651 a b) := tc_inv a b (p12140 a b)
theorem p12142 : (c3569 a b) * TCGen.eval a b TCGen.a = (c3652 a b) := rfl
theorem p12144 : (c3652 a b) * TCGen.eval a b TCGen.a = (c3653 a b) := rfl
theorem p12145 : (c3653 a b) * TCGen.eval a b TCGen.A = (c3652 a b) := tc_inv a b (p12144 a b)
theorem p12146 : (c3653 a b) * TCGen.eval a b TCGen.B = (c3654 a b) := rfl
theorem p12147 : (c3654 a b) * TCGen.eval a b TCGen.b = (c3653 a b) := tc_inv a b (p12146 a b)
theorem p12148 : (c3654 a b) * TCGen.eval a b TCGen.a = (c3655 a b) := rfl
theorem p12149 : (c3655 a b) * TCGen.eval a b TCGen.A = (c3654 a b) := tc_inv a b (p12148 a b)
theorem p12150 : (c3655 a b) * TCGen.eval a b TCGen.a = (c3656 a b) := rfl
theorem p12151 : (c3656 a b) * TCGen.eval a b TCGen.A = (c3655 a b) := tc_inv a b (p12150 a b)
theorem p12152 : (c3656 a b) * TCGen.eval a b TCGen.a = (c2276 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11830 a b)) (p3565 a b)) (p11525 a b)) (p11527 a b)) (p12142 a b)) (p12144 a b)) (p12146 a b)) (p12148 a b)) (p12150 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p195 a b)) (p11367 a b)) (p8259 a b)) (p200 a b)) (p8265 a b)) rfl
theorem p12153 : (c2276 a b) * TCGen.eval a b TCGen.A = (c3656 a b) := tc_inv a b (p12152 a b)
theorem p12154 : (c1397 a b) * TCGen.eval a b TCGen.A = (c3657 a b) := rfl
theorem p12155 : (c3657 a b) * TCGen.eval a b TCGen.a = (c1397 a b) := tc_inv a b (p12154 a b)
theorem p12156 : (c1397 a b) * TCGen.eval a b TCGen.a = (c3658 a b) := rfl
theorem p12157 : (c3658 a b) * TCGen.eval a b TCGen.A = (c1397 a b) := tc_inv a b (p12156 a b)
theorem p12158 : (c3658 a b) * TCGen.eval a b TCGen.b = (c3659 a b) := rfl
theorem p12159 : (c3659 a b) * TCGen.eval a b TCGen.B = (c3658 a b) := tc_inv a b (p12158 a b)
theorem p12160 : (c3659 a b) * TCGen.eval a b TCGen.A = (c3660 a b) := rfl
theorem p12161 : (c3660 a b) * TCGen.eval a b TCGen.a = (c3659 a b) := tc_inv a b (p12160 a b)
theorem p12162 : (c3660 a b) * TCGen.eval a b TCGen.a = (c3627 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11830 a b)) (p3564 a b)) (p3562 a b)) (p3561 a b)) (p11857 a b)) (p4172 a b)) (p12154 a b)) (p12155 a b)) (p12156 a b)) (p12158 a b)) (p12160 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11489 a b)) (p11776 a b)) rfl
theorem p12163 : (c3659 a b) = (c3627 a b) := tc_col a b rfl (p12161 a b) (p12162 a b)
theorem p12164 : (c3627 a b) = (c3659 a b) := tc_sym (p12163 a b)
theorem p12165 : (c3659 a b) = (c3627 a b) := tc_sym (p12164 a b)
theorem p12166 : (c3627 a b) = (c3659 a b) := tc_sym (p12165 a b)
theorem p12167 : (c3627 a b) * TCGen.eval a b TCGen.A = (c3660 a b) := tc_cong a b (p12166 a b) (p12160 a b) rfl
theorem p12169 : (c3627 a b) = (c3659 a b) := tc_sym (p12165 a b)
theorem p12170 : (c3627 a b) * TCGen.eval a b TCGen.B = (c3658 a b) := tc_cong a b (p12169 a b) (p12159 a b) rfl
theorem p12171 : (c3658 a b) * TCGen.eval a b TCGen.b = (c3627 a b) := tc_inv a b (p12170 a b)
theorem p12172 : (c1432 a b) * TCGen.eval a b TCGen.a = (c3661 a b) := rfl
theorem p12173 : (c3661 a b) * TCGen.eval a b TCGen.A = (c1432 a b) := tc_inv a b (p12172 a b)
theorem p12174 : (c3661 a b) * TCGen.eval a b TCGen.a = (c3662 a b) := rfl
theorem p12175 : (c3662 a b) * TCGen.eval a b TCGen.A = (c3661 a b) := tc_inv a b (p12174 a b)
theorem p12176 : (c3662 a b) * TCGen.eval a b TCGen.b = (c3663 a b) := rfl
theorem p12177 : (c3663 a b) * TCGen.eval a b TCGen.B = (c3662 a b) := tc_inv a b (p12176 a b)
theorem p12178 : (c3663 a b) * TCGen.eval a b TCGen.b = (c3664 a b) := rfl
theorem p12179 : (c3664 a b) * TCGen.eval a b TCGen.B = (c3663 a b) := tc_inv a b (p12178 a b)
theorem p12180 : (c3664 a b) * TCGen.eval a b TCGen.a = (c3665 a b) := rfl
theorem p12181 : (c3665 a b) * TCGen.eval a b TCGen.A = (c3664 a b) := tc_inv a b (p12180 a b)
theorem p12182 : (c3665 a b) * TCGen.eval a b TCGen.a = (c1906 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11830 a b)) (p3564 a b)) (p11869 a b)) (p12172 a b)) (p12174 a b)) (p12176 a b)) (p12178 a b)) (p12180 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p194 a b)) (p388 a b)) (p11351 a b)) (p4900 a b)) (p4898 a b)) (p5962 a b)) rfl
theorem p12183 : (c1906 a b) * TCGen.eval a b TCGen.A = (c3665 a b) := tc_inv a b (p12182 a b)
theorem p12184 : (c1534 a b) * TCGen.eval a b TCGen.B = (c3666 a b) := rfl
theorem p12185 : (c3666 a b) * TCGen.eval a b TCGen.b = (c1534 a b) := tc_inv a b (p12184 a b)
theorem p12186 : (c3666 a b) * TCGen.eval a b TCGen.A = (c3667 a b) := rfl
theorem p12187 : (c3667 a b) * TCGen.eval a b TCGen.a = (c3666 a b) := tc_inv a b (p12186 a b)
theorem p12188 : (c3666 a b) * TCGen.eval a b TCGen.a = (c3668 a b) := rfl
theorem p12189 : (c3668 a b) * TCGen.eval a b TCGen.A = (c3666 a b) := tc_inv a b (p12188 a b)
theorem p12190 : (c3668 a b) * TCGen.eval a b TCGen.B = (c3508 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11830 a b)) (p11851 a b)) (p4277 a b)) (p4276 a b)) (p11847 a b)) (p12184 a b)) (p12186 a b)) (p12187 a b)) (p12188 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11375 a b)) (p11377 a b)) (p11871 a b)) (p11872 a b)) rfl
theorem p12191 : (c3508 a b) * TCGen.eval a b TCGen.b = (c3668 a b) := tc_inv a b (p12190 a b)
theorem p12192 : (c1422 a b) * TCGen.eval a b TCGen.B = (c3669 a b) := rfl
theorem p12193 : (c3669 a b) * TCGen.eval a b TCGen.b = (c1422 a b) := tc_inv a b (p12192 a b)
theorem p12194 : (c3669 a b) * TCGen.eval a b TCGen.a = (c3670 a b) := rfl
theorem p12196 : (c3670 a b) * TCGen.eval a b TCGen.a = (c3671 a b) := rfl
theorem p12198 : (c3671 a b) * TCGen.eval a b TCGen.B = (c3672 a b) := rfl
theorem p12200 : (c3672 a b) * TCGen.eval a b TCGen.B = (c3673 a b) := rfl
theorem p12201 : (c3673 a b) * TCGen.eval a b TCGen.b = (c3672 a b) := tc_inv a b (p12200 a b)
theorem p12202 : (c3673 a b) * TCGen.eval a b TCGen.a = (c3674 a b) := rfl
theorem p12203 : (c3674 a b) * TCGen.eval a b TCGen.A = (c3673 a b) := tc_inv a b (p12202 a b)
theorem p12204 : (c3674 a b) * TCGen.eval a b TCGen.a = (c3675 a b) := rfl
theorem p12205 : (c3675 a b) * TCGen.eval a b TCGen.A = (c3674 a b) := tc_inv a b (p12204 a b)
theorem p12206 : (c3675 a b) * TCGen.eval a b TCGen.B = (c1900 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11830 a b)) (p11851 a b)) (p12192 a b)) (p12194 a b)) (p12196 a b)) (p12198 a b)) (p12200 a b)) (p12202 a b)) (p12204 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p195 a b)) (p8277 a b)) (p11351 a b)) (p4900 a b)) (p5938 a b)) rfl
theorem p12207 : (c1900 a b) * TCGen.eval a b TCGen.b = (c3675 a b) := tc_inv a b (p12206 a b)
theorem p12208 : (c3585 a b) * TCGen.eval a b TCGen.a = (c3676 a b) := rfl
theorem p12210 : (c3676 a b) * TCGen.eval a b TCGen.b = (c3677 a b) := rfl
theorem p12212 : (c3677 a b) * TCGen.eval a b TCGen.a = (c3678 a b) := rfl
theorem p12213 : (c3678 a b) * TCGen.eval a b TCGen.A = (c3677 a b) := tc_inv a b (p12212 a b)
theorem p12214 : (c3678 a b) * TCGen.eval a b TCGen.B = (c3679 a b) := rfl
theorem p12215 : (c3679 a b) * TCGen.eval a b TCGen.b = (c3678 a b) := tc_inv a b (p12214 a b)
theorem p12216 : (c3679 a b) * TCGen.eval a b TCGen.a = (c3680 a b) := rfl
theorem p12217 : (c3680 a b) * TCGen.eval a b TCGen.A = (c3679 a b) := tc_inv a b (p12216 a b)
theorem p12218 : (c3680 a b) * TCGen.eval a b TCGen.b = (c3681 a b) := rfl
theorem p12219 : (c3681 a b) * TCGen.eval a b TCGen.B = (c3680 a b) := tc_inv a b (p12218 a b)
theorem p12220 : (c3681 a b) * TCGen.eval a b TCGen.a = (c3682 a b) := rfl
theorem p12221 : (c3682 a b) * TCGen.eval a b TCGen.A = (c3681 a b) := tc_inv a b (p12220 a b)
theorem p12222 : (c3682 a b) * TCGen.eval a b TCGen.B = (c3683 a b) := rfl
theorem p12223 : (c3683 a b) * TCGen.eval a b TCGen.b = (c3682 a b) := tc_inv a b (p12222 a b)
theorem p12224 : (c3683 a b) * TCGen.eval a b TCGen.a = (c2522 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11375 a b)) (p11379 a b)) (p12119 a b)) (p12208 a b)) (p12210 a b)) (p12212 a b)) (p12214 a b)) (p12216 a b)) (p12218 a b)) (p12220 a b)) (p12222 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p195 a b)) (p11367 a b)) (p8296 a b)) rfl
theorem p12225 : (c2522 a b) * TCGen.eval a b TCGen.A = (c3683 a b) := tc_inv a b (p12224 a b)
theorem p12226 : (c3668 a b) * TCGen.eval a b TCGen.a = (c3684 a b) := rfl
theorem p12227 : (c3684 a b) * TCGen.eval a b TCGen.A = (c3668 a b) := tc_inv a b (p12226 a b)
theorem p12228 : (c3684 a b) * TCGen.eval a b TCGen.b = (c3685 a b) := rfl
theorem p12229 : (c3685 a b) * TCGen.eval a b TCGen.B = (c3684 a b) := tc_inv a b (p12228 a b)
theorem p12230 : (c3685 a b) * TCGen.eval a b TCGen.A = (c3686 a b) := rfl
theorem p12231 : (c3686 a b) * TCGen.eval a b TCGen.a = (c3685 a b) := tc_inv a b (p12230 a b)
theorem p12232 : (c3686 a b) * TCGen.eval a b TCGen.b = (c3687 a b) := rfl
theorem p12233 : (c3687 a b) * TCGen.eval a b TCGen.B = (c3686 a b) := tc_inv a b (p12232 a b)
theorem p12234 : (c3687 a b) * TCGen.eval a b TCGen.a = (c3688 a b) := rfl
theorem p12235 : (c3688 a b) * TCGen.eval a b TCGen.A = (c3687 a b) := tc_inv a b (p12234 a b)
theorem p12236 : (c3688 a b) * TCGen.eval a b TCGen.b = (c1633 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11375 a b)) (p11377 a b)) (p12191 a b)) (p12226 a b)) (p12228 a b)) (p12230 a b)) (p12232 a b)) (p12234 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p194 a b)) (p11321 a b)) (p663 a b)) (p3719 a b)) (p4892 a b)) (p5052 a b)) rfl
theorem p12237 : (c1633 a b) * TCGen.eval a b TCGen.B = (c3688 a b) := tc_inv a b (p12236 a b)
theorem p12238 : (c3508 a b) * TCGen.eval a b TCGen.B = (c3689 a b) := rfl
theorem p12239 : (c3689 a b) * TCGen.eval a b TCGen.b = (c3508 a b) := tc_inv a b (p12238 a b)
theorem p12240 : (c3689 a b) * TCGen.eval a b TCGen.a = (c3690 a b) := rfl
theorem p12241 : (c3690 a b) * TCGen.eval a b TCGen.A = (c3689 a b) := tc_inv a b (p12240 a b)
theorem p12242 : (c3690 a b) * TCGen.eval a b TCGen.b = (c3691 a b) := rfl
theorem p12243 : (c3691 a b) * TCGen.eval a b TCGen.B = (c3690 a b) := tc_inv a b (p12242 a b)
theorem p12244 : (c3691 a b) * TCGen.eval a b TCGen.A = (c3692 a b) := rfl
theorem p12245 : (c3692 a b) * TCGen.eval a b TCGen.a = (c3691 a b) := tc_inv a b (p12244 a b)
theorem p12246 : (c3692 a b) * TCGen.eval a b TCGen.B = (c3693 a b) := rfl
theorem p12247 : (c3693 a b) * TCGen.eval a b TCGen.b = (c3692 a b) := tc_inv a b (p12246 a b)
theorem p12248 : (c3693 a b) * TCGen.eval a b TCGen.a = (c3694 a b) := rfl
theorem p12249 : (c3694 a b) * TCGen.eval a b TCGen.A = (c3693 a b) := tc_inv a b (p12248 a b)
theorem p12250 : (c3694 a b) * TCGen.eval a b TCGen.b = (c3695 a b) := rfl
theorem p12251 : (c3695 a b) * TCGen.eval a b TCGen.B = (c3694 a b) := tc_inv a b (p12250 a b)
theorem p12252 : (c3695 a b) * TCGen.eval a b TCGen.A = (c3696 a b) := rfl
theorem p12253 : (c3696 a b) * TCGen.eval a b TCGen.a = (c3695 a b) := tc_inv a b (p12252 a b)
theorem p12254 : (c3696 a b) * TCGen.eval a b TCGen.B = (c3697 a b) := rfl
theorem p12255 : (c3697 a b) * TCGen.eval a b TCGen.b = (c3696 a b) := tc_inv a b (p12254 a b)
theorem p12256 : (c3697 a b) * TCGen.eval a b TCGen.a = (c2275 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11375 a b)) (p11377 a b)) (p12238 a b)) (p12240 a b)) (p12242 a b)) (p12244 a b)) (p12246 a b)) (p12248 a b)) (p12250 a b)) (p12252 a b)) (p12254 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p195 a b)) (p197 a b)) (p7223 a b)) rfl
theorem p12257 : (c2275 a b) * TCGen.eval a b TCGen.A = (c3697 a b) := tc_inv a b (p12256 a b)
theorem p12258 : (c3554 a b) * TCGen.eval a b TCGen.b = (c3698 a b) := rfl
theorem p12260 : (c3698 a b) * TCGen.eval a b TCGen.b = (c3699 a b) := rfl
theorem p12261 : (c3699 a b) * TCGen.eval a b TCGen.B = (c3698 a b) := tc_inv a b (p12260 a b)
theorem p12262 : (c3699 a b) * TCGen.eval a b TCGen.a = (c3700 a b) := rfl
theorem p12263 : (c3700 a b) * TCGen.eval a b TCGen.A = (c3699 a b) := tc_inv a b (p12262 a b)
theorem p12264 : (c3700 a b) * TCGen.eval a b TCGen.b = (c2523 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p3978 a b)) (p11375 a b)) (p12111 a b)) (p11558 a b)) (p11491 a b)) (p11493 a b)) (p12258 a b)) (p12260 a b)) (p12262 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c76 a b)) (p194 a b)) (p388 a b)) (p8278 a b)) (p11367 a b)) (p8296 a b)) (p8298 a b)) rfl
theorem p12265 : (c2523 a b) * TCGen.eval a b TCGen.B = (c3700 a b) := tc_inv a b (p12264 a b)
theorem p12266 : (c3553 a b) * TCGen.eval a b TCGen.a = (c3701 a b) := rfl
theorem p12268 : (c2518 a b) * TCGen.eval a b TCGen.a = (c3702 a b) := rfl
theorem p12269 : (c3702 a b) * TCGen.eval a b TCGen.A = (c2518 a b) := tc_inv a b (p12268 a b)
theorem p12271 : (c3642 a b) * TCGen.eval a b TCGen.B = (c3703 a b) := rfl
theorem p12272 : (c3703 a b) * TCGen.eval a b TCGen.b = (c3642 a b) := tc_inv a b (p12271 a b)
theorem p12274 : (c2276 a b) * TCGen.eval a b TCGen.a = (c3704 a b) := rfl
theorem p12275 : (c3704 a b) * TCGen.eval a b TCGen.A = (c2276 a b) := tc_inv a b (p12274 a b)
theorem p12276 : (c3704 a b) * TCGen.eval a b TCGen.b = (c3615 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p197 a b)) (p8265 a b)) (p12274 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p196 a b)) (p11345 a b)) (p11525 a b)) (p11748 a b)) rfl
theorem p12277 : (c3615 a b) * TCGen.eval a b TCGen.B = (c3704 a b) := tc_inv a b (p12276 a b)
theorem p12278 : (c2275 a b) * TCGen.eval a b TCGen.a = (c3705 a b) := rfl
theorem p12279 : (c3705 a b) * TCGen.eval a b TCGen.A = (c2275 a b) := tc_inv a b (p12278 a b)
theorem p12280 : (c3705 a b) * TCGen.eval a b TCGen.B = (c3706 a b) := rfl
theorem p12281 : (c3706 a b) * TCGen.eval a b TCGen.b = (c3705 a b) := tc_inv a b (p12280 a b)
theorem p12282 : (c3706 a b) * TCGen.eval a b TCGen.a = (c3636 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p197 a b)) (p7223 a b)) (p12278 a b)) (p12280 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p8277 a b)) (p11351 a b)) (p11798 a b)) rfl
theorem p12283 : (c3636 a b) * TCGen.eval a b TCGen.A = (c3706 a b) := tc_inv a b (p12282 a b)
theorem p12288 : (c3702 a b) * TCGen.eval a b TCGen.a = (c3708 a b) := rfl
theorem p12289 : (c3708 a b) * TCGen.eval a b TCGen.A = (c3702 a b) := tc_inv a b (p12288 a b)
theorem p12290 : (c3708 a b) * TCGen.eval a b TCGen.a = (c3709 a b) := rfl
theorem p12291 : (c3709 a b) * TCGen.eval a b TCGen.A = (c3708 a b) := tc_inv a b (p12290 a b)
theorem p12292 : (c3709 a b) * TCGen.eval a b TCGen.b = (c3710 a b) := rfl
theorem p12293 : (c3710 a b) * TCGen.eval a b TCGen.B = (c3709 a b) := tc_inv a b (p12292 a b)
theorem p12294 : (c3710 a b) * TCGen.eval a b TCGen.a = (c3660 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p197 a b)) (p199 a b)) (p8260 a b)) (p8286 a b)) (p12268 a b)) (p12288 a b)) (p12290 a b)) (p12292 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p196 a b)) (p11345 a b)) (p3566 a b)) (p11831 a b)) (p11489 a b)) (p11776 a b)) (p12167 a b)) rfl
theorem p12295 : (c3660 a b) * TCGen.eval a b TCGen.A = (c3710 a b) := tc_inv a b (p12294 a b)
theorem p12296 : (c2522 a b) * TCGen.eval a b TCGen.a = (c3711 a b) := rfl
theorem p12297 : (c3711 a b) * TCGen.eval a b TCGen.A = (c2522 a b) := tc_inv a b (p12296 a b)
theorem p12298 : (c3711 a b) * TCGen.eval a b TCGen.a = (c3712 a b) := rfl
theorem p12299 : (c3712 a b) * TCGen.eval a b TCGen.A = (c3711 a b) := tc_inv a b (p12298 a b)
theorem p12300 : (c3712 a b) * TCGen.eval a b TCGen.a = (c3713 a b) := rfl
theorem p12301 : (c3713 a b) * TCGen.eval a b TCGen.A = (c3712 a b) := tc_inv a b (p12300 a b)
theorem p12302 : (c3713 a b) * TCGen.eval a b TCGen.B = (c3714 a b) := rfl
theorem p12303 : (c3714 a b) * TCGen.eval a b TCGen.b = (c3713 a b) := tc_inv a b (p12302 a b)
theorem p12304 : (c3714 a b) * TCGen.eval a b TCGen.a = (c3715 a b) := rfl
theorem p12305 : (c3715 a b) * TCGen.eval a b TCGen.A = (c3714 a b) := tc_inv a b (p12304 a b)
theorem p12306 : (c3715 a b) * TCGen.eval a b TCGen.a = (c3716 a b) := rfl
theorem p12307 : (c3716 a b) * TCGen.eval a b TCGen.A = (c3715 a b) := tc_inv a b (p12306 a b)
theorem p12308 : (c3716 a b) * TCGen.eval a b TCGen.a = (c3717 a b) := rfl
theorem p12309 : (c3717 a b) * TCGen.eval a b TCGen.A = (c3716 a b) := tc_inv a b (p12308 a b)
theorem p12310 : (c3717 a b) * TCGen.eval a b TCGen.B = (c3599 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p197 a b)) (p199 a b)) (p8260 a b)) (p8296 a b)) (p12296 a b)) (p12298 a b)) (p12300 a b)) (p12302 a b)) (p12304 a b)) (p12306 a b)) (p12308 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p8277 a b)) (p11351 a b)) (p4900 a b)) (p11711 a b)) rfl
theorem p12311 : (c3599 a b) * TCGen.eval a b TCGen.b = (c3717 a b) := tc_inv a b (p12310 a b)
theorem p12312 : (c2546 a b) * TCGen.eval a b TCGen.A = (c3718 a b) := rfl
theorem p12313 : (c3718 a b) * TCGen.eval a b TCGen.a = (c2546 a b) := tc_inv a b (p12312 a b)
theorem p12314 : (c2546 a b) * TCGen.eval a b TCGen.a = (c3719 a b) := rfl
theorem p12315 : (c3719 a b) * TCGen.eval a b TCGen.A = (c2546 a b) := tc_inv a b (p12314 a b)
theorem p12316 : (c3719 a b) * TCGen.eval a b TCGen.b = (c3720 a b) := rfl
theorem p12317 : (c3720 a b) * TCGen.eval a b TCGen.B = (c3719 a b) := tc_inv a b (p12316 a b)
theorem p12318 : (c3720 a b) * TCGen.eval a b TCGen.A = (c3721 a b) := rfl
theorem p12319 : (c3721 a b) * TCGen.eval a b TCGen.a = (c3720 a b) := tc_inv a b (p12318 a b)
theorem p12320 : (c3721 a b) * TCGen.eval a b TCGen.a = (c3697 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p197 a b)) (p199 a b)) (p201 a b)) (p1413 a b)) (p1414 a b)) (p1345 a b)) (p8352 a b)) (p12312 a b)) (p12313 a b)) (p12314 a b)) (p12316 a b)) (p12318 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p197 a b)) (p7223 a b)) (p12257 a b)) rfl
theorem p12321 : (c3720 a b) = (c3697 a b) := tc_col a b rfl (p12319 a b) (p12320 a b)
theorem p12322 : (c3697 a b) = (c3720 a b) := tc_sym (p12321 a b)
theorem p12323 : (c3720 a b) = (c3697 a b) := tc_sym (p12322 a b)
theorem p12324 : (c3697 a b) = (c3720 a b) := tc_sym (p12323 a b)
theorem p12325 : (c3697 a b) * TCGen.eval a b TCGen.A = (c3721 a b) := tc_cong a b (p12324 a b) (p12318 a b) rfl
theorem p12327 : (c3697 a b) = (c3720 a b) := tc_sym (p12323 a b)
theorem p12328 : (c3697 a b) * TCGen.eval a b TCGen.B = (c3719 a b) := tc_cong a b (p12327 a b) (p12317 a b) rfl
theorem p12329 : (c3719 a b) * TCGen.eval a b TCGen.b = (c3697 a b) := tc_inv a b (p12328 a b)
theorem p12330 : (c2526 a b) * TCGen.eval a b TCGen.A = (c3722 a b) := rfl
theorem p12331 : (c3722 a b) * TCGen.eval a b TCGen.a = (c2526 a b) := tc_inv a b (p12330 a b)
theorem p12332 : (c2527 a b) * TCGen.eval a b TCGen.B = (c3656 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p197 a b)) (p199 a b)) (p8272 a b)) (p1105 a b)) (p1104 a b)) (p1337 a b)) (p8306 a b)) (p12330 a b)) (p12331 a b)) (p8308 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p197 a b)) (p8265 a b)) (p12153 a b)) (p12151 a b)) (p12150 a b)) rfl
theorem p12333 : (c3656 a b) * TCGen.eval a b TCGen.b = (c2527 a b) := tc_inv a b (p12332 a b)
theorem p12334 : (c3704 a b) * TCGen.eval a b TCGen.B = (c3723 a b) := rfl
theorem p12336 : (c3723 a b) * TCGen.eval a b TCGen.a = (c3724 a b) := rfl
theorem p12338 : (c3724 a b) * TCGen.eval a b TCGen.b = (c3725 a b) := rfl
theorem p12340 : (c3725 a b) * TCGen.eval a b TCGen.a = (c3726 a b) := rfl
theorem p12341 : (c3726 a b) * TCGen.eval a b TCGen.A = (c3725 a b) := tc_inv a b (p12340 a b)
theorem p12342 : (c3726 a b) * TCGen.eval a b TCGen.B = (c3727 a b) := rfl
theorem p12343 : (c3727 a b) * TCGen.eval a b TCGen.b = (c3726 a b) := tc_inv a b (p12342 a b)
theorem p12344 : (c3727 a b) * TCGen.eval a b TCGen.a = (c3728 a b) := rfl
theorem p12345 : (c3728 a b) * TCGen.eval a b TCGen.A = (c3727 a b) := tc_inv a b (p12344 a b)
theorem p12346 : (c3728 a b) * TCGen.eval a b TCGen.b = (c3729 a b) := rfl
theorem p12347 : (c3729 a b) * TCGen.eval a b TCGen.B = (c3728 a b) := tc_inv a b (p12346 a b)
theorem p12348 : (c3729 a b) * TCGen.eval a b TCGen.a = (c3640 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p197 a b)) (p8265 a b)) (p12274 a b)) (p12334 a b)) (p12336 a b)) (p12338 a b)) (p12340 a b)) (p12342 a b)) (p12344 a b)) (p12346 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p8277 a b)) (p11351 a b)) (p11446 a b)) (p11444 a b)) (p11808 a b)) rfl
theorem p12349 : (c3640 a b) * TCGen.eval a b TCGen.A = (c3729 a b) := tc_inv a b (p12348 a b)
theorem p12350 : (c2527 a b) * TCGen.eval a b TCGen.a = (c3730 a b) := rfl
theorem p12351 : (c3730 a b) * TCGen.eval a b TCGen.A = (c2527 a b) := tc_inv a b (p12350 a b)
theorem p12352 : (c3730 a b) * TCGen.eval a b TCGen.b = (c3731 a b) := rfl
theorem p12353 : (c3731 a b) * TCGen.eval a b TCGen.B = (c3730 a b) := tc_inv a b (p12352 a b)
theorem p12354 : (c3731 a b) * TCGen.eval a b TCGen.A = (c3732 a b) := rfl
theorem p12355 : (c3732 a b) * TCGen.eval a b TCGen.a = (c3731 a b) := tc_inv a b (p12354 a b)
theorem p12356 : (c3732 a b) * TCGen.eval a b TCGen.b = (c3733 a b) := rfl
theorem p12357 : (c3733 a b) * TCGen.eval a b TCGen.B = (c3732 a b) := tc_inv a b (p12356 a b)
theorem p12358 : (c3733 a b) * TCGen.eval a b TCGen.a = (c3734 a b) := rfl
theorem p12359 : (c3734 a b) * TCGen.eval a b TCGen.A = (c3733 a b) := tc_inv a b (p12358 a b)
theorem p12360 : (c3734 a b) * TCGen.eval a b TCGen.b = (c3735 a b) := rfl
theorem p12361 : (c3735 a b) * TCGen.eval a b TCGen.B = (c3734 a b) := tc_inv a b (p12360 a b)
theorem p12362 : (c3735 a b) * TCGen.eval a b TCGen.A = (c3658 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p197 a b)) (p8265 a b)) (p12153 a b)) (p12333 a b)) (p12350 a b)) (p12352 a b)) (p12354 a b)) (p12356 a b)) (p12358 a b)) (p12360 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p196 a b)) (p3978 a b)) (p11489 a b)) (p11776 a b)) (p12170 a b)) rfl
theorem p12363 : (c3658 a b) * TCGen.eval a b TCGen.a = (c3735 a b) := tc_inv a b (p12362 a b)
theorem p12364 : (c3656 a b) * TCGen.eval a b TCGen.B = (c3736 a b) := rfl
theorem p12365 : (c3736 a b) * TCGen.eval a b TCGen.b = (c3656 a b) := tc_inv a b (p12364 a b)
theorem p12366 : (c3736 a b) * TCGen.eval a b TCGen.a = (c3737 a b) := rfl
theorem p12367 : (c3737 a b) * TCGen.eval a b TCGen.A = (c3736 a b) := tc_inv a b (p12366 a b)
theorem p12368 : (c3737 a b) * TCGen.eval a b TCGen.b = (c3738 a b) := rfl
theorem p12369 : (c3738 a b) * TCGen.eval a b TCGen.B = (c3737 a b) := tc_inv a b (p12368 a b)
theorem p12370 : (c3738 a b) * TCGen.eval a b TCGen.A = (c3739 a b) := rfl
theorem p12371 : (c3739 a b) * TCGen.eval a b TCGen.a = (c3738 a b) := tc_inv a b (p12370 a b)
theorem p12372 : (c3739 a b) * TCGen.eval a b TCGen.B = (c3740 a b) := rfl
theorem p12373 : (c3740 a b) * TCGen.eval a b TCGen.b = (c3739 a b) := tc_inv a b (p12372 a b)
theorem p12374 : (c3740 a b) * TCGen.eval a b TCGen.a = (c3741 a b) := rfl
theorem p12376 : (c3741 a b) * TCGen.eval a b TCGen.b = (c3742 a b) := rfl
theorem p12377 : (c3742 a b) * TCGen.eval a b TCGen.B = (c3741 a b) := tc_inv a b (p12376 a b)
theorem p12378 : (c3742 a b) * TCGen.eval a b TCGen.A = (c3743 a b) := rfl
theorem p12379 : (c3743 a b) * TCGen.eval a b TCGen.a = (c3742 a b) := tc_inv a b (p12378 a b)
theorem p12380 : (c3743 a b) * TCGen.eval a b TCGen.B = (c3510 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p197 a b)) (p8265 a b)) (p12153 a b)) (p12364 a b)) (p12366 a b)) (p12368 a b)) (p12370 a b)) (p12372 a b)) (p12374 a b)) (p12376 a b)) (p12378 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p8277 a b)) (p5274 a b)) (p11381 a b)) (p11383 a b)) rfl
theorem p12381 : (c3510 a b) * TCGen.eval a b TCGen.b = (c3743 a b) := tc_inv a b (p12380 a b)
theorem p12382 : (c3705 a b) * TCGen.eval a b TCGen.b = (c3744 a b) := rfl
theorem p12384 : (c3744 a b) * TCGen.eval a b TCGen.b = (c3745 a b) := rfl
theorem p12386 : (c3745 a b) * TCGen.eval a b TCGen.b = (c3746 a b) := rfl
theorem p12388 : (c3746 a b) * TCGen.eval a b TCGen.a = (c3747 a b) := rfl
theorem p12390 : (c3747 a b) * TCGen.eval a b TCGen.b = (c3639 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p197 a b)) (p8265 a b)) (p7225 a b)) (p7220 a b)) (p12278 a b)) (p12382 a b)) (p12384 a b)) (p12386 a b)) (p12388 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p196 a b)) (p194 a b)) (p388 a b)) (p11351 a b)) (p11446 a b)) (p11805 a b)) rfl
theorem p12392 : (c3723 a b) * TCGen.eval a b TCGen.B = (c3748 a b) := rfl
theorem p12393 : (c3748 a b) * TCGen.eval a b TCGen.b = (c3723 a b) := tc_inv a b (p12392 a b)
theorem p12394 : (c3748 a b) * TCGen.eval a b TCGen.B = (c3749 a b) := rfl
theorem p12395 : (c3749 a b) * TCGen.eval a b TCGen.b = (c3748 a b) := tc_inv a b (p12394 a b)
theorem p12396 : (c3749 a b) * TCGen.eval a b TCGen.a = (c3750 a b) := rfl
theorem p12397 : (c3750 a b) * TCGen.eval a b TCGen.A = (c3749 a b) := tc_inv a b (p12396 a b)
theorem p12398 : (c3750 a b) * TCGen.eval a b TCGen.B = (c3641 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p197 a b)) (p7223 a b)) (p7221 a b)) (p7224 a b)) (p12274 a b)) (p12334 a b)) (p12392 a b)) (p12394 a b)) (p12396 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c77 a b)) (p8277 a b)) (p389 a b)) (p193 a b)) (p11345 a b)) (p11472 a b)) (p11811 a b)) rfl
theorem p12399 : (c3641 a b) * TCGen.eval a b TCGen.b = (c3750 a b) := tc_inv a b (p12398 a b)
theorem p12400 : (c3705 a b) * TCGen.eval a b TCGen.a = (c3751 a b) := rfl
theorem p12402 : (c3636 a b) * TCGen.eval a b TCGen.a = (c3752 a b) := rfl
theorem p12403 : (c3752 a b) * TCGen.eval a b TCGen.A = (c3636 a b) := tc_inv a b (p12402 a b)
theorem p12405 : (c3704 a b) * TCGen.eval a b TCGen.a = (c3753 a b) := rfl
theorem p12411 : (c3708 a b) * TCGen.eval a b TCGen.b = (c3755 a b) := rfl
theorem p12412 : (c3755 a b) * TCGen.eval a b TCGen.B = (c3708 a b) := tc_inv a b (p12411 a b)
theorem p12413 : (c3755 a b) * TCGen.eval a b TCGen.a = (c3756 a b) := rfl
theorem p12414 : (c3756 a b) * TCGen.eval a b TCGen.A = (c3755 a b) := tc_inv a b (p12413 a b)
theorem p12415 : (c3756 a b) * TCGen.eval a b TCGen.a = (c3757 a b) := rfl
theorem p12416 : (c3757 a b) * TCGen.eval a b TCGen.A = (c3756 a b) := tc_inv a b (p12415 a b)
theorem p12417 : (c3757 a b) * TCGen.eval a b TCGen.b = (c3721 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p199 a b)) (p8260 a b)) (p8286 a b)) (p12268 a b)) (p12288 a b)) (p12411 a b)) (p12413 a b)) (p12415 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p7223 a b)) (p12257 a b)) (p12325 a b)) rfl
theorem p12418 : (c3721 a b) * TCGen.eval a b TCGen.B = (c3757 a b) := tc_inv a b (p12417 a b)
theorem p12419 : (c3712 a b) * TCGen.eval a b TCGen.B = (c3758 a b) := rfl
theorem p12420 : (c3758 a b) * TCGen.eval a b TCGen.b = (c3712 a b) := tc_inv a b (p12419 a b)
theorem p12421 : (c3758 a b) * TCGen.eval a b TCGen.a = (c3759 a b) := rfl
theorem p12422 : (c3759 a b) * TCGen.eval a b TCGen.A = (c3758 a b) := tc_inv a b (p12421 a b)
theorem p12423 : (c3759 a b) * TCGen.eval a b TCGen.a = (c3760 a b) := rfl
theorem p12424 : (c3760 a b) * TCGen.eval a b TCGen.A = (c3759 a b) := tc_inv a b (p12423 a b)
theorem p12425 : (c3760 a b) * TCGen.eval a b TCGen.B = (c3655 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p199 a b)) (p8260 a b)) (p8296 a b)) (p12296 a b)) (p12298 a b)) (p12419 a b)) (p12421 a b)) (p12423 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p8265 a b)) (p12153 a b)) (p12151 a b)) rfl
theorem p12426 : (c3655 a b) * TCGen.eval a b TCGen.b = (c3760 a b) := tc_inv a b (p12425 a b)
theorem p12427 : (c1710 a b) * TCGen.eval a b TCGen.a = (c3761 a b) := rfl
theorem p12428 : (c3761 a b) * TCGen.eval a b TCGen.A = (c1710 a b) := tc_inv a b (p12427 a b)
theorem p12429 : (c3761 a b) * TCGen.eval a b TCGen.b = (c3762 a b) := rfl
theorem p12431 : (c3762 a b) * TCGen.eval a b TCGen.a = (c3763 a b) := rfl
theorem p12433 : (c3763 a b) * TCGen.eval a b TCGen.a = (c3764 a b) := rfl
theorem p12435 : (c3764 a b) * TCGen.eval a b TCGen.a = (c3765 a b) := rfl
theorem p12436 : (c3765 a b) * TCGen.eval a b TCGen.A = (c3764 a b) := tc_inv a b (p12435 a b)
theorem p12437 : (c3765 a b) * TCGen.eval a b TCGen.b = (c3766 a b) := rfl
theorem p12439 : (c3766 a b) * TCGen.eval a b TCGen.a = (c3721 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p199 a b)) (p8260 a b)) (p11368 a b)) (p8277 a b)) (p5274 a b)) (p5276 a b)) (p12427 a b)) (p12429 a b)) (p12431 a b)) (p12433 a b)) (p12435 a b)) (p12437 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p7223 a b)) (p12257 a b)) (p12325 a b)) rfl
theorem p12441 : (c3702 a b) * TCGen.eval a b TCGen.b = (c3767 a b) := rfl
theorem p12442 : (c3767 a b) * TCGen.eval a b TCGen.B = (c3702 a b) := tc_inv a b (p12441 a b)
theorem p12443 : (c3767 a b) * TCGen.eval a b TCGen.A = (c3768 a b) := rfl
theorem p12444 : (c3768 a b) * TCGen.eval a b TCGen.a = (c3767 a b) := tc_inv a b (p12443 a b)
theorem p12445 : (c3767 a b) * TCGen.eval a b TCGen.a = (c2370 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p199 a b)) (p8260 a b)) (p8286 a b)) (p11989 a b)) (p11988 a b)) (p12268 a b)) (p12441 a b)) (p12443 a b)) (p12444 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p199 a b)) (p8272 a b)) (p1105 a b)) (p1103 a b)) (p1102 a b)) (p8285 a b)) rfl
theorem p12446 : (c2370 a b) * TCGen.eval a b TCGen.A = (c3767 a b) := tc_inv a b (p12445 a b)
theorem p12447 : (c2520 a b) * TCGen.eval a b TCGen.a = (c3769 a b) := rfl
theorem p12448 : (c3769 a b) * TCGen.eval a b TCGen.A = (c2520 a b) := tc_inv a b (p12447 a b)
theorem p12449 : (c3769 a b) * TCGen.eval a b TCGen.b = (c3770 a b) := rfl
theorem p12450 : (c3770 a b) * TCGen.eval a b TCGen.B = (c3769 a b) := tc_inv a b (p12449 a b)
theorem p12451 : (c3770 a b) * TCGen.eval a b TCGen.b = (c3771 a b) := rfl
theorem p12452 : (c3771 a b) * TCGen.eval a b TCGen.B = (c3770 a b) := tc_inv a b (p12451 a b)
theorem p12453 : (c3771 a b) * TCGen.eval a b TCGen.a = (c3772 a b) := rfl
theorem p12454 : (c3772 a b) * TCGen.eval a b TCGen.A = (c3771 a b) := tc_inv a b (p12453 a b)
theorem p12455 : (c3772 a b) * TCGen.eval a b TCGen.a = (c3773 a b) := rfl
theorem p12456 : (c3773 a b) * TCGen.eval a b TCGen.A = (c3772 a b) := tc_inv a b (p12455 a b)
theorem p12457 : (c3773 a b) * TCGen.eval a b TCGen.b = (c3774 a b) := rfl
theorem p12458 : (c3774 a b) * TCGen.eval a b TCGen.B = (c3773 a b) := tc_inv a b (p12457 a b)
theorem p12459 : (c3774 a b) * TCGen.eval a b TCGen.b = (c2111 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p199 a b)) (p8260 a b)) (p8286 a b)) (p8288 a b)) (p8290 a b)) (p12447 a b)) (p12449 a b)) (p12451 a b)) (p12453 a b)) (p12455 a b)) (p12457 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p7223 a b)) (p7221 a b)) (p6487 a b)) (p7210 a b)) rfl
theorem p12460 : (c2111 a b) * TCGen.eval a b TCGen.B = (c3774 a b) := tc_inv a b (p12459 a b)
theorem p12461 : (c3711 a b) * TCGen.eval a b TCGen.B = (c3775 a b) := rfl
theorem p12462 : (c3775 a b) * TCGen.eval a b TCGen.b = (c3711 a b) := tc_inv a b (p12461 a b)
theorem p12463 : (c3775 a b) * TCGen.eval a b TCGen.A = (c3776 a b) := rfl
theorem p12464 : (c3776 a b) * TCGen.eval a b TCGen.a = (c3775 a b) := tc_inv a b (p12463 a b)
theorem p12465 : (c3776 a b) * TCGen.eval a b TCGen.a = (c2362 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p199 a b)) (p8260 a b)) (p8296 a b)) (p12225 a b)) (p12224 a b)) (p12296 a b)) (p12461 a b)) (p12463 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p199 a b)) (p201 a b)) (p1413 a b)) (p12004 a b)) (p12003 a b)) (p7591 a b)) (p7589 a b)) rfl
theorem p12466 : (c3775 a b) = (c2362 a b) := tc_col a b rfl (p12464 a b) (p12465 a b)
theorem p12467 : (c2362 a b) = (c3775 a b) := tc_sym (p12466 a b)
theorem p12468 : (c3775 a b) = (c2362 a b) := tc_sym (p12467 a b)
theorem p12469 : (c2362 a b) = (c3775 a b) := tc_sym (p12468 a b)
theorem p12470 : (c2362 a b) * TCGen.eval a b TCGen.A = (c3776 a b) := tc_cong a b (p12469 a b) (p12463 a b) rfl
theorem p12471 : (c3776 a b) * TCGen.eval a b TCGen.a = (c2362 a b) := tc_inv a b (p12470 a b)
theorem p12472 : (c2362 a b) = (c3775 a b) := tc_sym (p12468 a b)
theorem p12473 : (c2362 a b) * TCGen.eval a b TCGen.b = (c3711 a b) := tc_cong a b (p12472 a b) (p12462 a b) rfl
theorem p12474 : (c3711 a b) * TCGen.eval a b TCGen.B = (c2362 a b) := tc_inv a b (p12473 a b)
theorem p12475 : (c2524 a b) * TCGen.eval a b TCGen.a = (c3777 a b) := rfl
theorem p12477 : (c3777 a b) * TCGen.eval a b TCGen.B = (c3778 a b) := rfl
theorem p12479 : (c3778 a b) * TCGen.eval a b TCGen.B = (c3779 a b) := rfl
theorem p12480 : (c3779 a b) * TCGen.eval a b TCGen.b = (c3778 a b) := tc_inv a b (p12479 a b)
theorem p12481 : (c3779 a b) * TCGen.eval a b TCGen.a = (c3780 a b) := rfl
theorem p12483 : (c3780 a b) * TCGen.eval a b TCGen.a = (c3781 a b) := rfl
theorem p12485 : (c3781 a b) * TCGen.eval a b TCGen.B = (c3782 a b) := rfl
theorem p12486 : (c3782 a b) * TCGen.eval a b TCGen.b = (c3781 a b) := tc_inv a b (p12485 a b)
theorem p12487 : (c3782 a b) * TCGen.eval a b TCGen.B = (c2111 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p199 a b)) (p8260 a b)) (p8296 a b)) (p8298 a b)) (p8300 a b)) (p12475 a b)) (p12477 a b)) (p12479 a b)) (p12481 a b)) (p12483 a b)) (p12485 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p8265 a b)) (p7225 a b)) (p6487 a b)) (p7210 a b)) rfl
theorem p12488 : (c2111 a b) * TCGen.eval a b TCGen.b = (c3782 a b) := tc_inv a b (p12487 a b)
theorem p12489 : (c2558 a b) * TCGen.eval a b TCGen.a = (c3783 a b) := rfl
theorem p12491 : (c3783 a b) * TCGen.eval a b TCGen.B = (c3784 a b) := rfl
theorem p12492 : (c3784 a b) * TCGen.eval a b TCGen.b = (c3783 a b) := tc_inv a b (p12491 a b)
theorem p12493 : (c3784 a b) * TCGen.eval a b TCGen.a = (c3785 a b) := rfl
theorem p12494 : (c3785 a b) * TCGen.eval a b TCGen.A = (c3784 a b) := tc_inv a b (p12493 a b)
theorem p12495 : (c3785 a b) * TCGen.eval a b TCGen.b = (c3786 a b) := rfl
theorem p12496 : (c3786 a b) * TCGen.eval a b TCGen.B = (c3785 a b) := tc_inv a b (p12495 a b)
theorem p12497 : (c3786 a b) * TCGen.eval a b TCGen.a = (c3787 a b) := rfl
theorem p12498 : (c3787 a b) * TCGen.eval a b TCGen.A = (c3786 a b) := tc_inv a b (p12497 a b)
theorem p12499 : (c3787 a b) * TCGen.eval a b TCGen.B = (c3788 a b) := rfl
theorem p12500 : (c3788 a b) * TCGen.eval a b TCGen.b = (c3787 a b) := tc_inv a b (p12499 a b)
theorem p12501 : (c3788 a b) * TCGen.eval a b TCGen.a = (c3736 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p199 a b)) (p201 a b)) (p1345 a b)) (p1415 a b)) (p1419 a b)) (p8383 a b)) (p12489 a b)) (p12491 a b)) (p12493 a b)) (p12495 a b)) (p12497 a b)) (p12499 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p8265 a b)) (p12153 a b)) (p12364 a b)) rfl
theorem p12502 : (c3736 a b) * TCGen.eval a b TCGen.A = (c3788 a b) := tc_inv a b (p12501 a b)
theorem p12503 : (c2363 a b) * TCGen.eval a b TCGen.a = (c3789 a b) := rfl
theorem p12504 : (c3789 a b) * TCGen.eval a b TCGen.A = (c2363 a b) := tc_inv a b (p12503 a b)
theorem p12505 : (c3789 a b) * TCGen.eval a b TCGen.b = (c3790 a b) := rfl
theorem p12506 : (c3790 a b) * TCGen.eval a b TCGen.B = (c3789 a b) := tc_inv a b (p12505 a b)
theorem p12507 : (c3790 a b) * TCGen.eval a b TCGen.A = (c3791 a b) := rfl
theorem p12509 : (c3791 a b) * TCGen.eval a b TCGen.b = (c3792 a b) := rfl
theorem p12510 : (c3792 a b) * TCGen.eval a b TCGen.B = (c3791 a b) := tc_inv a b (p12509 a b)
theorem p12511 : (c3792 a b) * TCGen.eval a b TCGen.a = (c3793 a b) := rfl
theorem p12512 : (c3793 a b) * TCGen.eval a b TCGen.A = (c3792 a b) := tc_inv a b (p12511 a b)
theorem p12513 : (c3793 a b) * TCGen.eval a b TCGen.b = (c3794 a b) := rfl
theorem p12514 : (c3794 a b) * TCGen.eval a b TCGen.B = (c3793 a b) := tc_inv a b (p12513 a b)
theorem p12515 : (c3794 a b) * TCGen.eval a b TCGen.A = (c3795 a b) := rfl
theorem p12516 : (c3795 a b) * TCGen.eval a b TCGen.a = (c3794 a b) := tc_inv a b (p12515 a b)
theorem p12517 : (c3795 a b) * TCGen.eval a b TCGen.b = (c3796 a b) := rfl
theorem p12518 : (c3796 a b) * TCGen.eval a b TCGen.B = (c3795 a b) := tc_inv a b (p12517 a b)
theorem p12519 : (c3796 a b) * TCGen.eval a b TCGen.a = (c3706 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p199 a b)) (p201 a b)) (p1413 a b)) (p7591 a b)) (p12503 a b)) (p12505 a b)) (p12507 a b)) (p12509 a b)) (p12511 a b)) (p12513 a b)) (p12515 a b)) (p12517 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p7223 a b)) (p12278 a b)) (p12280 a b)) rfl
theorem p12520 : (c3706 a b) * TCGen.eval a b TCGen.A = (c3796 a b) := tc_inv a b (p12519 a b)
theorem p12521 : (c2382 a b) * TCGen.eval a b TCGen.b = (c3797 a b) := rfl
theorem p12522 : (c3797 a b) * TCGen.eval a b TCGen.B = (c2382 a b) := tc_inv a b (p12521 a b)
theorem p12523 : (c3797 a b) * TCGen.eval a b TCGen.A = (c3798 a b) := rfl
theorem p12524 : (c3798 a b) * TCGen.eval a b TCGen.a = (c3797 a b) := tc_inv a b (p12523 a b)
theorem p12525 : (c3798 a b) * TCGen.eval a b TCGen.B = (c3799 a b) := rfl
theorem p12527 : (c3799 a b) * TCGen.eval a b TCGen.a = (c3800 a b) := rfl
theorem p12529 : (c3800 a b) * TCGen.eval a b TCGen.b = (c3801 a b) := rfl
theorem p12530 : (c3801 a b) * TCGen.eval a b TCGen.B = (c3800 a b) := tc_inv a b (p12529 a b)
theorem p12531 : (c3801 a b) * TCGen.eval a b TCGen.A = (c3802 a b) := rfl
theorem p12532 : (c3802 a b) * TCGen.eval a b TCGen.a = (c3801 a b) := tc_inv a b (p12531 a b)
theorem p12533 : (c3802 a b) * TCGen.eval a b TCGen.B = (c3803 a b) := rfl
theorem p12534 : (c3803 a b) * TCGen.eval a b TCGen.b = (c3802 a b) := tc_inv a b (p12533 a b)
theorem p12535 : (c3803 a b) * TCGen.eval a b TCGen.a = (c3723 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p199 a b)) (p201 a b)) (p1413 a b)) (p12020 a b)) (p7640 a b)) (p12521 a b)) (p12523 a b)) (p12525 a b)) (p12527 a b)) (p12529 a b)) (p12531 a b)) (p12533 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p8265 a b)) (p12274 a b)) (p12334 a b)) rfl
theorem p12536 : (c3723 a b) * TCGen.eval a b TCGen.A = (c3803 a b) := tc_inv a b (p12535 a b)
theorem p12537 : (c2557 a b) * TCGen.eval a b TCGen.b = (c3804 a b) := rfl
theorem p12539 : (c3804 a b) * TCGen.eval a b TCGen.a = (c3805 a b) := rfl
theorem p12541 : (c3805 a b) * TCGen.eval a b TCGen.b = (c3806 a b) := rfl
theorem p12543 : (c3806 a b) * TCGen.eval a b TCGen.b = (c3736 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p199 a b)) (p201 a b)) (p203 a b)) (p246 a b)) (p1337 a b)) (p1393 a b)) (p8380 a b)) (p12537 a b)) (p12539 a b)) (p12541 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p7223 a b)) (p7221 a b)) (p7224 a b)) (p12153 a b)) (p12364 a b)) rfl
theorem p12545 : (c2555 a b) * TCGen.eval a b TCGen.B = (c3807 a b) := rfl
theorem p12547 : (c3807 a b) * TCGen.eval a b TCGen.a = (c3808 a b) := rfl
theorem p12549 : (c3808 a b) * TCGen.eval a b TCGen.B = (c3809 a b) := rfl
theorem p12551 : (c3809 a b) * TCGen.eval a b TCGen.B = (c3696 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p199 a b)) (p8272 a b)) (p245 a b)) (p204 a b)) (p1345 a b)) (p1415 a b)) (p8374 a b)) (p12545 a b)) (p12547 a b)) (p12549 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c78 a b)) (p8265 a b)) (p7225 a b)) (p7220 a b)) (p12257 a b)) (p12255 a b)) rfl
theorem p12553 : (c3719 a b) * TCGen.eval a b TCGen.a = (c3810 a b) := rfl
theorem p12556 : (c3719 a b) * TCGen.eval a b TCGen.B = (c3811 a b) := rfl
theorem p12557 : (c3811 a b) * TCGen.eval a b TCGen.b = (c3719 a b) := tc_inv a b (p12556 a b)
theorem p12559 : (c1795 a b) * TCGen.eval a b TCGen.a = (c3812 a b) := rfl
theorem p12560 : (c3812 a b) * TCGen.eval a b TCGen.A = (c1795 a b) := tc_inv a b (p12559 a b)
theorem p12561 : (c3812 a b) * TCGen.eval a b TCGen.a = (c1793 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p8260 a b)) (p11368 a b)) (p8277 a b)) (p5274 a b)) (p5276 a b)) (p5566 a b)) (p12559 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p8272 a b)) (p1105 a b)) (p1103 a b)) (p5559 a b)) rfl
theorem p12563 : (c2519 a b) * TCGen.eval a b TCGen.b = (c2522 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p8260 a b)) (p8286 a b)) (p11989 a b)) (p11988 a b)) (p8288 a b)) (p11697 a b)) (p11696 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p8260 a b)) (p8296 a b)) (p12225 a b)) (p12224 a b)) rfl
theorem p12564 : (c2519 a b) = (c2523 a b) := tc_col_i a b (p12563 a b) (p8298 a b) rfl
theorem p12565 : (c2523 a b) = (c2519 a b) := tc_sym (p12564 a b)
theorem p12566 : (c2519 a b) = (c2523 a b) := tc_sym (p12565 a b)
theorem p12567 : (c2520 a b) = (c2524 a b) := tc_col a b (p12566 a b) (p8290 a b) (p8300 a b)
theorem p12568 : (c2524 a b) = (c2520 a b) := tc_sym (p12567 a b)
theorem p12569 : (c2519 a b) = (c2523 a b) := tc_sym (p12565 a b)
theorem p12570 : (c3593 a b) = (c3591 a b) := tc_col a b (p12569 a b) (p11697 a b) (p11691 a b)
theorem p12571 : (c3591 a b) = (c3593 a b) := tc_sym (p12570 a b)
theorem p12572 : (c3593 a b) = (c3591 a b) := tc_sym (p12571 a b)
theorem p12573 : (c2519 a b) = (c2523 a b) := tc_sym (p12565 a b)
theorem p12574 : (c2519 a b) * TCGen.eval a b TCGen.b = (c2522 a b) := tc_cong a b (p12573 a b) (p8299 a b) rfl
theorem p12575 : (c2522 a b) * TCGen.eval a b TCGen.B = (c2519 a b) := tc_inv a b (p12574 a b)
theorem p12576 : (c2519 a b) = (c2523 a b) := tc_sym (p12565 a b)
theorem p12577 : (c2518 a b) = (c3700 a b) := tc_col a b (p12576 a b) (p8289 a b) (p12265 a b)
theorem p12578 : (c3700 a b) = (c2518 a b) := tc_sym (p12577 a b)
theorem p12579 : (c2520 a b) = (c2524 a b) := tc_sym (p12568 a b)
theorem p12580 : (c3769 a b) = (c3777 a b) := tc_col a b (p12579 a b) (p12447 a b) (p12475 a b)
theorem p12581 : (c3777 a b) = (c3769 a b) := tc_sym (p12580 a b)
theorem p12582 : (c2520 a b) = (c2524 a b) := tc_sym (p12568 a b)
theorem p12583 : (c2520 a b) * TCGen.eval a b TCGen.B = (c2525 a b) := tc_cong a b (p12582 a b) (p8302 a b) rfl
theorem p12584 : (c2525 a b) * TCGen.eval a b TCGen.b = (c2520 a b) := tc_inv a b (p12583 a b)
theorem p12585 : (c3591 a b) = (c3593 a b) := tc_sym (p12572 a b)
theorem p12586 : (c3591 a b) * TCGen.eval a b TCGen.a = (c2519 a b) := tc_cong a b (p12585 a b) (p11696 a b) rfl
theorem p12587 : (c2519 a b) * TCGen.eval a b TCGen.A = (c3591 a b) := tc_inv a b (p12586 a b)
theorem p12588 : (c3591 a b) = (c3593 a b) := tc_sym (p12572 a b)
theorem p12589 : (c3591 a b) * TCGen.eval a b TCGen.b = (c3592 a b) := tc_cong a b (p12588 a b) (p11695 a b) rfl
theorem p12590 : (c3592 a b) * TCGen.eval a b TCGen.B = (c3591 a b) := tc_inv a b (p12589 a b)
theorem p12591 : (c2518 a b) = (c3700 a b) := tc_sym (p12578 a b)
theorem p12592 : (c3642 a b) = (c3699 a b) := tc_col a b (p12591 a b) (p11989 a b) (p12263 a b)
theorem p12593 : (c3699 a b) = (c3642 a b) := tc_sym (p12592 a b)
theorem p12594 : (c3769 a b) = (c3777 a b) := tc_sym (p12581 a b)
theorem p12595 : (c3769 a b) * TCGen.eval a b TCGen.B = (c3778 a b) := tc_cong a b (p12594 a b) (p12477 a b) rfl
theorem p12596 : (c3778 a b) * TCGen.eval a b TCGen.b = (c3769 a b) := tc_inv a b (p12595 a b)
theorem p12597 : (c3642 a b) = (c3699 a b) := tc_sym (p12593 a b)
theorem p12598 : (c3703 a b) = (c3698 a b) := tc_col a b (p12597 a b) (p12271 a b) (p12261 a b)
theorem p12599 : (c3698 a b) = (c3703 a b) := tc_sym (p12598 a b)
theorem p12600 : (c3703 a b) = (c3698 a b) := tc_sym (p12599 a b)
theorem p12601 : (c3698 a b) = (c3703 a b) := tc_sym (p12600 a b)
theorem p12602 : (c3698 a b) * TCGen.eval a b TCGen.b = (c3642 a b) := tc_cong a b (p12601 a b) (p12272 a b) rfl
theorem p12603 : (c3642 a b) * TCGen.eval a b TCGen.B = (c3698 a b) := tc_inv a b (p12602 a b)
theorem p12604 : (c3753 a b) * TCGen.eval a b TCGen.a = (c3813 a b) := rfl
theorem p12605 : (c3813 a b) * TCGen.eval a b TCGen.A = (c3753 a b) := tc_inv a b (p12604 a b)
theorem p12606 : (c3813 a b) * TCGen.eval a b TCGen.b = (c3814 a b) := rfl
theorem p12607 : (c3814 a b) * TCGen.eval a b TCGen.B = (c3813 a b) := tc_inv a b (p12606 a b)
theorem p12608 : (c3814 a b) * TCGen.eval a b TCGen.a = (c3815 a b) := rfl
theorem p12609 : (c3815 a b) * TCGen.eval a b TCGen.A = (c3814 a b) := tc_inv a b (p12608 a b)
theorem p12610 : (c3815 a b) * TCGen.eval a b TCGen.a = (c3816 a b) := rfl
theorem p12611 : (c3816 a b) * TCGen.eval a b TCGen.A = (c3815 a b) := tc_inv a b (p12610 a b)
theorem p12612 : (c3816 a b) * TCGen.eval a b TCGen.a = (c3817 a b) := rfl
theorem p12613 : (c3817 a b) * TCGen.eval a b TCGen.A = (c3816 a b) := tc_inv a b (p12612 a b)
theorem p12614 : (c3817 a b) * TCGen.eval a b TCGen.b = (c3818 a b) := rfl
theorem p12615 : (c3818 a b) * TCGen.eval a b TCGen.B = (c3817 a b) := tc_inv a b (p12614 a b)
theorem p12616 : (c3818 a b) * TCGen.eval a b TCGen.a = (c409 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p8260 a b)) (p11368 a b)) (p197 a b)) (p8265 a b)) (p12274 a b)) (p12405 a b)) (p12604 a b)) (p12606 a b)) (p12608 a b)) (p12610 a b)) (p12612 a b)) (p12614 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p8272 a b)) (p1105 a b)) (p1103 a b)) rfl
theorem p12617 : (c409 a b) * TCGen.eval a b TCGen.A = (c3818 a b) := tc_inv a b (p12616 a b)
theorem p12618 : (c3751 a b) * TCGen.eval a b TCGen.a = (c3819 a b) := rfl
theorem p12619 : (c3819 a b) * TCGen.eval a b TCGen.A = (c3751 a b) := tc_inv a b (p12618 a b)
theorem p12620 : (c3819 a b) * TCGen.eval a b TCGen.B = (c3820 a b) := rfl
theorem p12621 : (c3820 a b) * TCGen.eval a b TCGen.b = (c3819 a b) := tc_inv a b (p12620 a b)
theorem p12622 : (c3820 a b) * TCGen.eval a b TCGen.a = (c3821 a b) := rfl
theorem p12623 : (c3821 a b) * TCGen.eval a b TCGen.A = (c3820 a b) := tc_inv a b (p12622 a b)
theorem p12624 : (c3821 a b) * TCGen.eval a b TCGen.a = (c3718 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p8260 a b)) (p11368 a b)) (p197 a b)) (p7223 a b)) (p12278 a b)) (p12400 a b)) (p12618 a b)) (p12620 a b)) (p12622 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p201 a b)) (p1413 a b)) (p12004 a b)) (p1348 a b)) (p8352 a b)) (p12312 a b)) rfl
theorem p12625 : (c3718 a b) * TCGen.eval a b TCGen.A = (c3821 a b) := tc_inv a b (p12624 a b)
theorem p12626 : (c3577 a b) * TCGen.eval a b TCGen.A = (c3822 a b) := rfl
theorem p12627 : (c3822 a b) * TCGen.eval a b TCGen.a = (c3577 a b) := tc_inv a b (p12626 a b)
theorem p12628 : (c3577 a b) * TCGen.eval a b TCGen.a = (c3823 a b) := rfl
theorem p12630 : (c3823 a b) * TCGen.eval a b TCGen.b = (c3824 a b) := rfl
theorem p12631 : (c3824 a b) * TCGen.eval a b TCGen.B = (c3823 a b) := tc_inv a b (p12630 a b)
theorem p12632 : (c3824 a b) * TCGen.eval a b TCGen.A = (c3825 a b) := rfl
theorem p12633 : (c3825 a b) * TCGen.eval a b TCGen.a = (c3824 a b) := tc_inv a b (p12632 a b)
theorem p12634 : (c3825 a b) * TCGen.eval a b TCGen.a = (c3683 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p8260 a b)) (p11368 a b)) (p8277 a b)) (p11351 a b)) (p11352 a b)) (p5274 a b)) (p11545 a b)) (p12626 a b)) (p12627 a b)) (p12628 a b)) (p12630 a b)) (p12632 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p8260 a b)) (p8296 a b)) (p12225 a b)) rfl
theorem p12635 : (c3824 a b) = (c3683 a b) := tc_col a b rfl (p12633 a b) (p12634 a b)
theorem p12636 : (c3683 a b) = (c3824 a b) := tc_sym (p12635 a b)
theorem p12637 : (c3824 a b) = (c3683 a b) := tc_sym (p12636 a b)
theorem p12638 : (c3683 a b) = (c3824 a b) := tc_sym (p12637 a b)
theorem p12639 : (c3683 a b) * TCGen.eval a b TCGen.A = (c3825 a b) := tc_cong a b (p12638 a b) (p12632 a b) rfl
theorem p12641 : (c3683 a b) = (c3824 a b) := tc_sym (p12637 a b)
theorem p12642 : (c3683 a b) * TCGen.eval a b TCGen.B = (c3823 a b) := tc_cong a b (p12641 a b) (p12631 a b) rfl
theorem p12643 : (c3823 a b) * TCGen.eval a b TCGen.b = (c3683 a b) := tc_inv a b (p12642 a b)
theorem p12644 : (c3642 a b) * TCGen.eval a b TCGen.A = (c3826 a b) := rfl
theorem p12647 : (c3702 a b) * TCGen.eval a b TCGen.B = (c3827 a b) := rfl
theorem p12648 : (c3827 a b) * TCGen.eval a b TCGen.b = (c3702 a b) := tc_inv a b (p12647 a b)
theorem p12649 : (c3827 a b) * TCGen.eval a b TCGen.a = (c3828 a b) := rfl
theorem p12650 : (c3828 a b) * TCGen.eval a b TCGen.A = (c3827 a b) := tc_inv a b (p12649 a b)
theorem p12651 : (c3828 a b) * TCGen.eval a b TCGen.b = (c3829 a b) := rfl
theorem p12652 : (c3829 a b) * TCGen.eval a b TCGen.B = (c3828 a b) := tc_inv a b (p12651 a b)
theorem p12653 : (c3829 a b) * TCGen.eval a b TCGen.a = (c3830 a b) := rfl
theorem p12654 : (c3830 a b) * TCGen.eval a b TCGen.A = (c3829 a b) := tc_inv a b (p12653 a b)
theorem p12655 : (c3830 a b) * TCGen.eval a b TCGen.B = (c3831 a b) := rfl
theorem p12656 : (c3831 a b) * TCGen.eval a b TCGen.b = (c3830 a b) := tc_inv a b (p12655 a b)
theorem p12657 : (c3831 a b) * TCGen.eval a b TCGen.a = (c3832 a b) := rfl
theorem p12658 : (c3832 a b) * TCGen.eval a b TCGen.A = (c3831 a b) := tc_inv a b (p12657 a b)
theorem p12659 : (c3832 a b) * TCGen.eval a b TCGen.b = (c2444 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p8260 a b)) (p8286 a b)) (p12268 a b)) (p12647 a b)) (p12649 a b)) (p12651 a b)) (p12653 a b)) (p12655 a b)) (p12657 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p201 a b)) (p1413 a b)) (p12020 a b)) (p12016 a b)) (p7159 a b)) (p7994 a b)) rfl
theorem p12660 : (c2444 a b) * TCGen.eval a b TCGen.B = (c3832 a b) := tc_inv a b (p12659 a b)
theorem p12661 : (c3701 a b) * TCGen.eval a b TCGen.b = (c3833 a b) := rfl
theorem p12663 : (c3833 a b) * TCGen.eval a b TCGen.A = (c3834 a b) := rfl
theorem p12664 : (c3834 a b) * TCGen.eval a b TCGen.a = (c3833 a b) := tc_inv a b (p12663 a b)
theorem p12665 : (c3834 a b) * TCGen.eval a b TCGen.b = (c3835 a b) := rfl
theorem p12666 : (c3835 a b) * TCGen.eval a b TCGen.B = (c3834 a b) := tc_inv a b (p12665 a b)
theorem p12667 : (c3835 a b) * TCGen.eval a b TCGen.a = (c3836 a b) := rfl
theorem p12668 : (c3836 a b) * TCGen.eval a b TCGen.A = (c3835 a b) := tc_inv a b (p12667 a b)
theorem p12669 : (c3836 a b) * TCGen.eval a b TCGen.b = (c3837 a b) := rfl
theorem p12670 : (c3837 a b) * TCGen.eval a b TCGen.B = (c3836 a b) := tc_inv a b (p12669 a b)
theorem p12671 : (c3837 a b) * TCGen.eval a b TCGen.A = (c3838 a b) := rfl
theorem p12672 : (c3838 a b) * TCGen.eval a b TCGen.a = (c3837 a b) := tc_inv a b (p12671 a b)
theorem p12673 : (c3838 a b) * TCGen.eval a b TCGen.b = (c3722 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p8260 a b)) (p8286 a b)) (p11989 a b)) (p11987 a b)) (p12266 a b)) (p12661 a b)) (p12663 a b)) (p12665 a b)) (p12667 a b)) (p12669 a b)) (p12671 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p8272 a b)) (p1337 a b)) (p8306 a b)) (p12330 a b)) rfl
theorem p12674 : (c3722 a b) * TCGen.eval a b TCGen.B = (c3838 a b) := tc_inv a b (p12673 a b)
theorem p12675 : (c3698 a b) * TCGen.eval a b TCGen.a = (c3839 a b) := rfl
theorem p12677 : (c3839 a b) * TCGen.eval a b TCGen.b = (c3840 a b) := rfl
theorem p12679 : (c3840 a b) * TCGen.eval a b TCGen.A = (c3841 a b) := rfl
theorem p12681 : (c3841 a b) * TCGen.eval a b TCGen.B = (c3842 a b) := rfl
theorem p12682 : (c3842 a b) * TCGen.eval a b TCGen.b = (c3841 a b) := tc_inv a b (p12681 a b)
theorem p12683 : (c3842 a b) * TCGen.eval a b TCGen.a = (c3843 a b) := rfl
theorem p12684 : (c3843 a b) * TCGen.eval a b TCGen.A = (c3842 a b) := tc_inv a b (p12683 a b)
theorem p12685 : (c3843 a b) * TCGen.eval a b TCGen.b = (c3844 a b) := rfl
theorem p12686 : (c3844 a b) * TCGen.eval a b TCGen.B = (c3843 a b) := tc_inv a b (p12685 a b)
theorem p12687 : (c3844 a b) * TCGen.eval a b TCGen.A = (c3845 a b) := rfl
theorem p12688 : (c3845 a b) * TCGen.eval a b TCGen.a = (c3844 a b) := tc_inv a b (p12687 a b)
theorem p12689 : (c3845 a b) * TCGen.eval a b TCGen.B = (c504 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p8260 a b)) (p8286 a b)) (p11989 a b)) (p12603 a b)) (p12675 a b)) (p12677 a b)) (p12679 a b)) (p12681 a b)) (p12683 a b)) (p12685 a b)) (p12687 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p201 a b)) (p1345 a b)) (p1415 a b)) (p1417 a b)) rfl
theorem p12690 : (c504 a b) * TCGen.eval a b TCGen.b = (c3845 a b) := tc_inv a b (p12689 a b)
theorem p12691 : (c3711 a b) * TCGen.eval a b TCGen.b = (c3846 a b) := rfl
theorem p12692 : (c3846 a b) * TCGen.eval a b TCGen.B = (c3711 a b) := tc_inv a b (p12691 a b)
theorem p12693 : (c3846 a b) * TCGen.eval a b TCGen.b = (c2361 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p8260 a b)) (p8286 a b)) (p8288 a b)) (p12574 a b)) (p12296 a b)) (p12691 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p8272 a b)) (p245 a b)) (p204 a b)) (p1413 a b)) (p12020 a b)) (p12022 a b)) (p8254 a b)) (p7589 a b)) (p7587 a b)) rfl
theorem p12694 : (c2361 a b) * TCGen.eval a b TCGen.B = (c3846 a b) := tc_inv a b (p12693 a b)
theorem p12695 : (c3827 a b) * TCGen.eval a b TCGen.B = (c3847 a b) := rfl
theorem p12696 : (c3847 a b) * TCGen.eval a b TCGen.b = (c3827 a b) := tc_inv a b (p12695 a b)
theorem p12697 : (c3847 a b) * TCGen.eval a b TCGen.B = (c3767 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p8260 a b)) (p8296 a b)) (p12575 a b)) (p8289 a b)) (p12268 a b)) (p12647 a b)) (p12695 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c79 a b)) (p201 a b)) (p203 a b)) (p246 a b)) (p1105 a b)) (p7449 a b)) (p7123 a b)) (p7606 a b)) (p12446 a b)) rfl
theorem p12698 : (c3767 a b) * TCGen.eval a b TCGen.b = (c3847 a b) := tc_inv a b (p12697 a b)
theorem p12699 : (c2547 a b) * TCGen.eval a b TCGen.A = (c3848 a b) := rfl
theorem p12700 : (c3848 a b) * TCGen.eval a b TCGen.a = (c2547 a b) := tc_inv a b (p12699 a b)
theorem p12701 : (c3848 a b) * TCGen.eval a b TCGen.a = (c2555 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p1345 a b)) (p8352 a b)) (p12312 a b)) (p12313 a b)) (p8354 a b)) (p12699 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p1345 a b)) (p1415 a b)) (p1417 a b)) (p1418 a b)) (p8374 a b)) rfl
theorem p12702 : (c2547 a b) = (c2555 a b) := tc_col a b rfl (p12700 a b) (p12701 a b)
theorem p12703 : (c2555 a b) = (c2547 a b) := tc_sym (p12702 a b)
theorem p12704 : (c2547 a b) = (c2555 a b) := tc_sym (p12703 a b)
theorem p12705 : (c2548 a b) = (c503 a b) := tc_col a b (p12704 a b) (p8356 a b) (p8375 a b)
theorem p12706 : (c503 a b) = (c2548 a b) := tc_sym (p12705 a b)
theorem p12707 : (c2548 a b) = (c503 a b) := tc_sym (p12706 a b)
theorem p12708 : (c2547 a b) = (c2555 a b) := tc_sym (p12703 a b)
theorem p12709 : (c2546 a b) = (c3807 a b) := tc_col a b (p12708 a b) (p8355 a b) (p12545 a b)
theorem p12710 : (c3807 a b) = (c2546 a b) := tc_sym (p12709 a b)
theorem p12711 : (c503 a b) = (c2548 a b) := tc_sym (p12707 a b)
theorem p12712 : (c505 a b) = (c2549 a b) := tc_col a b (p12711 a b) (p1419 a b) (p8358 a b)
theorem p12713 : (c2549 a b) = (c505 a b) := tc_sym (p12712 a b)
theorem p12714 : (c503 a b) = (c2548 a b) := tc_sym (p12707 a b)
theorem p12715 : (c503 a b) * TCGen.eval a b TCGen.B = (c2547 a b) := tc_cong a b (p12714 a b) (p8357 a b) rfl
theorem p12716 : (c2547 a b) * TCGen.eval a b TCGen.b = (c503 a b) := tc_inv a b (p12715 a b)
theorem p12717 : (c2546 a b) = (c3807 a b) := tc_sym (p12710 a b)
theorem p12718 : (c3719 a b) = (c3808 a b) := tc_col a b (p12717 a b) (p12314 a b) (p12547 a b)
theorem p12719 : (c3808 a b) = (c3719 a b) := tc_sym (p12718 a b)
theorem p12720 : (c505 a b) = (c2549 a b) := tc_sym (p12713 a b)
theorem p12721 : (c2558 a b) = (c2550 a b) := tc_col a b (p12720 a b) (p8383 a b) (p8360 a b)
theorem p12722 : (c2550 a b) = (c2558 a b) := tc_sym (p12721 a b)
theorem p12723 : (c2558 a b) = (c2550 a b) := tc_sym (p12722 a b)
theorem p12724 : (c3719 a b) = (c3808 a b) := tc_sym (p12719 a b)
theorem p12725 : (c3811 a b) = (c3809 a b) := tc_col a b (p12724 a b) (p12556 a b) (p12549 a b)
theorem p12726 : (c3809 a b) = (c3811 a b) := tc_sym (p12725 a b)
theorem p12727 : (c3811 a b) = (c3809 a b) := tc_sym (p12726 a b)
theorem p12728 : (c2550 a b) = (c2558 a b) := tc_sym (p12723 a b)
theorem p12729 : (c2550 a b) * TCGen.eval a b TCGen.a = (c3783 a b) := tc_cong a b (p12728 a b) (p12489 a b) rfl
theorem p12730 : (c3783 a b) * TCGen.eval a b TCGen.A = (c2550 a b) := tc_inv a b (p12729 a b)
theorem p12731 : (c2550 a b) = (c2558 a b) := tc_sym (p12723 a b)
theorem p12732 : (c2550 a b) * TCGen.eval a b TCGen.B = (c505 a b) := tc_cong a b (p12731 a b) (p8384 a b) rfl
theorem p12733 : (c505 a b) * TCGen.eval a b TCGen.b = (c2550 a b) := tc_inv a b (p12732 a b)
theorem p12734 : (c3809 a b) = (c3811 a b) := tc_sym (p12727 a b)
theorem p12735 : (c3809 a b) * TCGen.eval a b TCGen.b = (c3719 a b) := tc_cong a b (p12734 a b) (p12557 a b) rfl
theorem p12736 : (c3719 a b) * TCGen.eval a b TCGen.B = (c3809 a b) := tc_inv a b (p12735 a b)
theorem p12737 : (c2547 a b) * TCGen.eval a b TCGen.a = (c3849 a b) := rfl
theorem p12738 : (c3849 a b) * TCGen.eval a b TCGen.A = (c2547 a b) := tc_inv a b (p12737 a b)
theorem p12739 : (c3849 a b) * TCGen.eval a b TCGen.b = (c3850 a b) := rfl
theorem p12740 : (c3850 a b) * TCGen.eval a b TCGen.B = (c3849 a b) := tc_inv a b (p12739 a b)
theorem p12741 : (c3850 a b) * TCGen.eval a b TCGen.b = (c3851 a b) := rfl
theorem p12743 : (c3851 a b) * TCGen.eval a b TCGen.a = (c2248 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p1345 a b)) (p8352 a b)) (p8354 a b)) (p12737 a b)) (p12739 a b)) (p12741 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p202 a b)) (p8272 a b)) (p1105 a b)) (p8285 a b)) (p7607 a b)) rfl
theorem p12744 : (c2248 a b) * TCGen.eval a b TCGen.A = (c3851 a b) := tc_inv a b (p12743 a b)
theorem p12745 : (c3849 a b) * TCGen.eval a b TCGen.B = (c3852 a b) := rfl
theorem p12746 : (c3852 a b) * TCGen.eval a b TCGen.b = (c3849 a b) := tc_inv a b (p12745 a b)
theorem p12747 : (c3852 a b) * TCGen.eval a b TCGen.B = (c3851 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p1345 a b)) (p1415 a b)) (p12715 a b)) (p12737 a b)) (p12745 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p203 a b)) (p246 a b)) (p1105 a b)) (p7449 a b)) (p7123 a b)) (p12744 a b)) rfl
theorem p12748 : (c3851 a b) * TCGen.eval a b TCGen.b = (c3852 a b) := tc_inv a b (p12747 a b)
theorem p12749 : (c3789 a b) * TCGen.eval a b TCGen.a = (c3853 a b) := rfl
theorem p12750 : (c3853 a b) * TCGen.eval a b TCGen.A = (c3789 a b) := tc_inv a b (p12749 a b)
theorem p12751 : (c3853 a b) * TCGen.eval a b TCGen.a = (c3854 a b) := rfl
theorem p12752 : (c3854 a b) * TCGen.eval a b TCGen.A = (c3853 a b) := tc_inv a b (p12751 a b)
theorem p12753 : (c3854 a b) * TCGen.eval a b TCGen.b = (c3855 a b) := rfl
theorem p12755 : (c3855 a b) * TCGen.eval a b TCGen.a = (c3825 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p1345 a b)) (p1347 a b)) (p12003 a b)) (p7591 a b)) (p12503 a b)) (p12749 a b)) (p12751 a b)) (p12753 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p202 a b)) (p200 a b)) (p198 a b)) (p11367 a b)) (p8296 a b)) (p12225 a b)) (p12639 a b)) rfl
theorem p12757 : (c1421 a b) * TCGen.eval a b TCGen.b = (c3856 a b) := rfl
theorem p12758 : (c3856 a b) * TCGen.eval a b TCGen.B = (c1421 a b) := tc_inv a b (p12757 a b)
theorem p12759 : (c3856 a b) * TCGen.eval a b TCGen.A = (c3857 a b) := rfl
theorem p12760 : (c3857 a b) * TCGen.eval a b TCGen.a = (c3856 a b) := tc_inv a b (p12759 a b)
theorem p12761 : (c3856 a b) * TCGen.eval a b TCGen.a = (c3858 a b) := rfl
theorem p12762 : (c3858 a b) * TCGen.eval a b TCGen.A = (c3856 a b) := tc_inv a b (p12761 a b)
theorem p12763 : (c3858 a b) * TCGen.eval a b TCGen.b = (c3859 a b) := rfl
theorem p12764 : (c3859 a b) * TCGen.eval a b TCGen.B = (c3858 a b) := tc_inv a b (p12763 a b)
theorem p12765 : (c3859 a b) * TCGen.eval a b TCGen.A = (c3860 a b) := rfl
theorem p12766 : (c3860 a b) * TCGen.eval a b TCGen.a = (c3859 a b) := tc_inv a b (p12765 a b)
theorem p12767 : (c3860 a b) * TCGen.eval a b TCGen.a = (c504 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p1345 a b)) (p1347 a b)) (p12029 a b)) (p12025 a b)) (p12026 a b)) (p4274 a b)) (p12757 a b)) (p12759 a b)) (p12760 a b)) (p12761 a b)) (p12763 a b)) (p12765 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p1345 a b)) (p1415 a b)) (p1417 a b)) rfl
theorem p12768 : (c3859 a b) = (c504 a b) := tc_col a b rfl (p12766 a b) (p12767 a b)
theorem p12769 : (c504 a b) = (c3859 a b) := tc_sym (p12768 a b)
theorem p12770 : (c3859 a b) = (c504 a b) := tc_sym (p12769 a b)
theorem p12771 : (c504 a b) = (c3859 a b) := tc_sym (p12770 a b)
theorem p12772 : (c504 a b) * TCGen.eval a b TCGen.A = (c3860 a b) := tc_cong a b (p12771 a b) (p12765 a b) rfl
theorem p12773 : (c3860 a b) * TCGen.eval a b TCGen.a = (c504 a b) := tc_inv a b (p12772 a b)
theorem p12774 : (c504 a b) = (c3859 a b) := tc_sym (p12770 a b)
theorem p12775 : (c504 a b) * TCGen.eval a b TCGen.B = (c3858 a b) := tc_cong a b (p12774 a b) (p12764 a b) rfl
theorem p12776 : (c3858 a b) * TCGen.eval a b TCGen.b = (c504 a b) := tc_inv a b (p12775 a b)
theorem p12777 : (c1420 a b) * TCGen.eval a b TCGen.b = (c3861 a b) := rfl
theorem p12778 : (c3861 a b) * TCGen.eval a b TCGen.B = (c1420 a b) := tc_inv a b (p12777 a b)
theorem p12779 : (c3861 a b) * TCGen.eval a b TCGen.a = (c3862 a b) := rfl
theorem p12781 : (c3862 a b) * TCGen.eval a b TCGen.a = (c3863 a b) := rfl
theorem p12782 : (c3863 a b) * TCGen.eval a b TCGen.A = (c3862 a b) := tc_inv a b (p12781 a b)
theorem p12783 : (c3863 a b) * TCGen.eval a b TCGen.b = (c3864 a b) := rfl
theorem p12784 : (c3864 a b) * TCGen.eval a b TCGen.B = (c3863 a b) := tc_inv a b (p12783 a b)
theorem p12785 : (c3864 a b) * TCGen.eval a b TCGen.b = (c3865 a b) := rfl
theorem p12786 : (c3865 a b) * TCGen.eval a b TCGen.B = (c3864 a b) := tc_inv a b (p12785 a b)
theorem p12787 : (c3865 a b) * TCGen.eval a b TCGen.a = (c3866 a b) := rfl
theorem p12788 : (c3866 a b) * TCGen.eval a b TCGen.A = (c3865 a b) := tc_inv a b (p12787 a b)
theorem p12789 : (c3866 a b) * TCGen.eval a b TCGen.a = (c3867 a b) := rfl
theorem p12790 : (c3867 a b) * TCGen.eval a b TCGen.A = (c3866 a b) := tc_inv a b (p12789 a b)
theorem p12791 : (c3867 a b) * TCGen.eval a b TCGen.b = (c1793 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p1345 a b)) (p1347 a b)) (p12029 a b)) (p12777 a b)) (p12779 a b)) (p12781 a b)) (p12783 a b)) (p12785 a b)) (p12787 a b)) (p12789 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p202 a b)) (p8272 a b)) (p1105 a b)) (p1103 a b)) (p5559 a b)) rfl
theorem p12792 : (c1793 a b) * TCGen.eval a b TCGen.B = (c3867 a b) := tc_inv a b (p12791 a b)
theorem p12793 : (c2590 a b) * TCGen.eval a b TCGen.B = (c3718 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p1345 a b)) (p1347 a b)) (p1349 a b)) (p12046 a b)) (p12045 a b)) (p1351 a b)) (p4438 a b)) (p4788 a b)) (p4787 a b)) (p8462 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p1345 a b)) (p8352 a b)) (p12312 a b)) (p12625 a b)) (p12624 a b)) rfl
theorem p12794 : (c3718 a b) * TCGen.eval a b TCGen.b = (c2590 a b) := tc_inv a b (p12793 a b)
theorem p12795 : (c1428 a b) * TCGen.eval a b TCGen.a = (c3868 a b) := rfl
theorem p12796 : (c3868 a b) * TCGen.eval a b TCGen.A = (c1428 a b) := tc_inv a b (p12795 a b)
theorem p12797 : (c3868 a b) * TCGen.eval a b TCGen.a = (c3869 a b) := rfl
theorem p12798 : (c3869 a b) * TCGen.eval a b TCGen.A = (c3868 a b) := tc_inv a b (p12797 a b)
theorem p12799 : (c3869 a b) * TCGen.eval a b TCGen.B = (c3870 a b) := rfl
theorem p12800 : (c3870 a b) * TCGen.eval a b TCGen.b = (c3869 a b) := tc_inv a b (p12799 a b)
theorem p12801 : (c3870 a b) * TCGen.eval a b TCGen.B = (c3871 a b) := rfl
theorem p12802 : (c3871 a b) * TCGen.eval a b TCGen.b = (c3870 a b) := tc_inv a b (p12801 a b)
theorem p12803 : (c3871 a b) * TCGen.eval a b TCGen.a = (c3220 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p1345 a b)) (p1347 a b)) (p1349 a b)) (p12052 a b)) (p12795 a b)) (p12797 a b)) (p12799 a b)) (p12801 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p203 a b)) (p246 a b)) (p1105 a b)) (p1103 a b)) (p1101 a b)) (p5673 a b)) (p10493 a b)) rfl
theorem p12804 : (c3220 a b) * TCGen.eval a b TCGen.A = (c3871 a b) := tc_inv a b (p12803 a b)
theorem p12805 : (c3809 a b) * TCGen.eval a b TCGen.a = (c3872 a b) := rfl
theorem p12807 : (c3872 a b) * TCGen.eval a b TCGen.b = (c3873 a b) := rfl
theorem p12808 : (c3873 a b) * TCGen.eval a b TCGen.B = (c3872 a b) := tc_inv a b (p12807 a b)
theorem p12809 : (c3873 a b) * TCGen.eval a b TCGen.a = (c3874 a b) := rfl
theorem p12810 : (c3874 a b) * TCGen.eval a b TCGen.A = (c3873 a b) := tc_inv a b (p12809 a b)
theorem p12811 : (c3874 a b) * TCGen.eval a b TCGen.B = (c3875 a b) := rfl
theorem p12812 : (c3875 a b) * TCGen.eval a b TCGen.b = (c3874 a b) := tc_inv a b (p12811 a b)
theorem p12813 : (c3875 a b) * TCGen.eval a b TCGen.a = (c3876 a b) := rfl
theorem p12814 : (c3876 a b) * TCGen.eval a b TCGen.A = (c3875 a b) := tc_inv a b (p12813 a b)
theorem p12815 : (c3876 a b) * TCGen.eval a b TCGen.b = (c3877 a b) := rfl
theorem p12816 : (c3877 a b) * TCGen.eval a b TCGen.B = (c3876 a b) := tc_inv a b (p12815 a b)
theorem p12817 : (c3877 a b) * TCGen.eval a b TCGen.a = (c468 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p1345 a b)) (p8352 a b)) (p12314 a b)) (p12736 a b)) (p12805 a b)) (p12807 a b)) (p12809 a b)) (p12811 a b)) (p12813 a b)) (p12815 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p203 a b)) (p1308 a b)) (p887 a b)) (p1275 a b)) (p1273 a b)) rfl
theorem p12818 : (c468 a b) * TCGen.eval a b TCGen.A = (c3877 a b) := tc_inv a b (p12817 a b)
theorem p12819 : (c2590 a b) * TCGen.eval a b TCGen.a = (c3878 a b) := rfl
theorem p12821 : (c3878 a b) * TCGen.eval a b TCGen.b = (c3879 a b) := rfl
theorem p12823 : (c3879 a b) * TCGen.eval a b TCGen.A = (c3880 a b) := rfl
theorem p12824 : (c3880 a b) * TCGen.eval a b TCGen.a = (c3879 a b) := tc_inv a b (p12823 a b)
theorem p12825 : (c3880 a b) * TCGen.eval a b TCGen.b = (c3881 a b) := rfl
theorem p12826 : (c3881 a b) * TCGen.eval a b TCGen.B = (c3880 a b) := tc_inv a b (p12825 a b)
theorem p12827 : (c3881 a b) * TCGen.eval a b TCGen.a = (c3882 a b) := rfl
theorem p12828 : (c3882 a b) * TCGen.eval a b TCGen.A = (c3881 a b) := tc_inv a b (p12827 a b)
theorem p12829 : (c3882 a b) * TCGen.eval a b TCGen.b = (c3883 a b) := rfl
theorem p12830 : (c3883 a b) * TCGen.eval a b TCGen.B = (c3882 a b) := tc_inv a b (p12829 a b)
theorem p12831 : (c3883 a b) * TCGen.eval a b TCGen.A = (c3823 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p1345 a b)) (p8352 a b)) (p12312 a b)) (p12794 a b)) (p12819 a b)) (p12821 a b)) (p12823 a b)) (p12825 a b)) (p12827 a b)) (p12829 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p202 a b)) (p8260 a b)) (p8296 a b)) (p12225 a b)) (p12642 a b)) rfl
theorem p12832 : (c3823 a b) * TCGen.eval a b TCGen.a = (c3883 a b) := tc_inv a b (p12831 a b)
theorem p12833 : (c3718 a b) * TCGen.eval a b TCGen.B = (c3884 a b) := rfl
theorem p12835 : (c3884 a b) * TCGen.eval a b TCGen.a = (c3885 a b) := rfl
theorem p12837 : (c3885 a b) * TCGen.eval a b TCGen.b = (c3886 a b) := rfl
theorem p12839 : (c3886 a b) * TCGen.eval a b TCGen.A = (c3887 a b) := rfl
theorem p12841 : (c3887 a b) * TCGen.eval a b TCGen.B = (c3888 a b) := rfl
theorem p12843 : (c3888 a b) * TCGen.eval a b TCGen.a = (c2951 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p1345 a b)) (p8352 a b)) (p12312 a b)) (p12833 a b)) (p12835 a b)) (p12837 a b)) (p12839 a b)) (p12841 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c80 a b)) (p203 a b)) (p205 a b)) (p103 a b)) (p1243 a b)) (p1241 a b)) (p7135 a b)) (p9676 a b)) rfl
theorem p12844 : (c2951 a b) * TCGen.eval a b TCGen.A = (c3888 a b) := tc_inv a b (p12843 a b)
theorem p12845 : (c536 a b) * TCGen.eval a b TCGen.a = (c3889 a b) := rfl
theorem p12847 : (c3889 a b) * TCGen.eval a b TCGen.b = (c3890 a b) := rfl
theorem p12849 : (c3890 a b) * TCGen.eval a b TCGen.a = (c3860 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c81 a b)) (p205 a b)) (p104 a b)) (p118 a b)) (p877 a b)) (p1327 a b)) (p1494 a b)) (p12845 a b)) (p12847 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c81 a b)) (p204 a b)) (p1413 a b)) (p12004 a b)) (p1348 a b)) (p1415 a b)) (p1417 a b)) (p12772 a b)) rfl
theorem p12851 : (c534 a b) * TCGen.eval a b TCGen.a = (c3891 a b) := rfl
theorem p12853 : (c3891 a b) * TCGen.eval a b TCGen.B = (c3892 a b) := rfl
theorem p12855 : (c3892 a b) * TCGen.eval a b TCGen.a = (c3893 a b) := rfl
theorem p12857 : (c3893 a b) * TCGen.eval a b TCGen.a = (c3894 a b) := rfl
theorem p12858 : (c3894 a b) * TCGen.eval a b TCGen.A = (c3893 a b) := tc_inv a b (p12857 a b)
theorem p12859 : (c3894 a b) * TCGen.eval a b TCGen.a = (c3895 a b) := rfl
theorem p12860 : (c3895 a b) * TCGen.eval a b TCGen.A = (c3894 a b) := tc_inv a b (p12859 a b)
theorem p12861 : (c3895 a b) * TCGen.eval a b TCGen.B = (c3818 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c81 a b)) (p205 a b)) (p104 a b)) (p118 a b)) (p887 a b)) (p1331 a b)) (p1489 a b)) (p12851 a b)) (p12853 a b)) (p12855 a b)) (p12857 a b)) (p12859 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c81 a b)) (p246 a b)) (p1105 a b)) (p1103 a b)) (p12617 a b)) rfl
theorem p12862 : (c3818 a b) * TCGen.eval a b TCGen.b = (c3895 a b) := tc_inv a b (p12861 a b)
theorem p12863 : (c2154 a b) * TCGen.eval a b TCGen.a = (c3896 a b) := rfl
theorem p12864 : (c3896 a b) * TCGen.eval a b TCGen.A = (c2154 a b) := tc_inv a b (p12863 a b)
theorem p12865 : (c3896 a b) * TCGen.eval a b TCGen.B = (c3897 a b) := rfl
theorem p12866 : (c3897 a b) * TCGen.eval a b TCGen.b = (c3896 a b) := tc_inv a b (p12865 a b)
theorem p12867 : (c3897 a b) * TCGen.eval a b TCGen.a = (c3898 a b) := rfl
theorem p12868 : (c3898 a b) * TCGen.eval a b TCGen.A = (c3897 a b) := tc_inv a b (p12867 a b)
theorem p12869 : (c3898 a b) * TCGen.eval a b TCGen.b = (c3899 a b) := rfl
theorem p12870 : (c3899 a b) * TCGen.eval a b TCGen.B = (c3898 a b) := tc_inv a b (p12869 a b)
theorem p12871 : (c3899 a b) * TCGen.eval a b TCGen.a = (c3847 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c81 a b)) (p205 a b)) (p115 a b)) (p1286 a b)) (p2505 a b)) (p7053 a b)) (p6766 a b)) (p12863 a b)) (p12865 a b)) (p12867 a b)) (p12869 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c81 a b)) (p246 a b)) (p1105 a b)) (p8285 a b)) (p12446 a b)) (p12698 a b)) rfl
theorem p12872 : (c3847 a b) * TCGen.eval a b TCGen.A = (c3899 a b) := tc_inv a b (p12871 a b)
theorem p12873 : (c3201 a b) * TCGen.eval a b TCGen.A = (c3900 a b) := rfl
theorem p12874 : (c3900 a b) * TCGen.eval a b TCGen.a = (c3201 a b) := tc_inv a b (p12873 a b)
theorem p12875 : (c3900 a b) * TCGen.eval a b TCGen.b = (c3901 a b) := rfl
theorem p12876 : (c3901 a b) * TCGen.eval a b TCGen.B = (c3900 a b) := tc_inv a b (p12875 a b)
theorem p12877 : (c3901 a b) * TCGen.eval a b TCGen.a = (c3902 a b) := rfl
theorem p12878 : (c3902 a b) * TCGen.eval a b TCGen.A = (c3901 a b) := tc_inv a b (p12877 a b)
theorem p12879 : (c3902 a b) * TCGen.eval a b TCGen.b = (c3903 a b) := rfl
theorem p12880 : (c3903 a b) * TCGen.eval a b TCGen.B = (c3902 a b) := tc_inv a b (p12879 a b)
theorem p12881 : (c3903 a b) * TCGen.eval a b TCGen.A = (c3858 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c81 a b)) (p205 a b)) (p115 a b)) (p1093 a b)) (p1091 a b)) (p7804 a b)) (p10449 a b)) (p12873 a b)) (p12875 a b)) (p12877 a b)) (p12879 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c81 a b)) (p204 a b)) (p1345 a b)) (p1415 a b)) (p1417 a b)) (p12775 a b)) rfl
theorem p12882 : (c3858 a b) * TCGen.eval a b TCGen.a = (c3903 a b) := tc_inv a b (p12881 a b)
theorem p12883 : (c3246 a b) * TCGen.eval a b TCGen.A = (c3904 a b) := rfl
theorem p12884 : (c3904 a b) * TCGen.eval a b TCGen.a = (c3246 a b) := tc_inv a b (p12883 a b)
theorem p12885 : (c3904 a b) * TCGen.eval a b TCGen.B = (c3905 a b) := rfl
theorem p12886 : (c3905 a b) * TCGen.eval a b TCGen.b = (c3904 a b) := tc_inv a b (p12885 a b)
theorem p12887 : (c3905 a b) * TCGen.eval a b TCGen.a = (c3906 a b) := rfl
theorem p12888 : (c3906 a b) * TCGen.eval a b TCGen.A = (c3905 a b) := tc_inv a b (p12887 a b)
theorem p12889 : (c3906 a b) * TCGen.eval a b TCGen.b = (c3907 a b) := rfl
theorem p12890 : (c3907 a b) * TCGen.eval a b TCGen.B = (c3906 a b) := tc_inv a b (p12889 a b)
theorem p12891 : (c3907 a b) * TCGen.eval a b TCGen.A = (c3908 a b) := rfl
theorem p12892 : (c3908 a b) * TCGen.eval a b TCGen.a = (c3907 a b) := tc_inv a b (p12891 a b)
theorem p12893 : (c3908 a b) * TCGen.eval a b TCGen.B = (c3722 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c81 a b)) (p205 a b)) (p115 a b)) (p1093 a b)) (p6333 a b)) (p7346 a b)) (p10559 a b)) (p12883 a b)) (p12885 a b)) (p12887 a b)) (p12889 a b)) (p12891 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c81 a b)) (p246 a b)) (p1337 a b)) (p8306 a b)) (p12330 a b)) rfl
theorem p12894 : (c3722 a b) * TCGen.eval a b TCGen.b = (c3908 a b) := tc_inv a b (p12893 a b)
theorem p12895 : (c1633 a b) * TCGen.eval a b TCGen.b = (c3909 a b) := rfl
theorem p12897 : (c3909 a b) * TCGen.eval a b TCGen.a = (c2729 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c82 a b)) (p208 a b)) (p58 a b)) (p582 a b)) (p4889 a b)) (p5052 a b)) (p12895 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c82 a b)) (p462 a b)) (p449 a b)) (p446 a b)) (p8784 a b)) (p9052 a b)) rfl
theorem p12898 : (c2729 a b) * TCGen.eval a b TCGen.A = (c3909 a b) := tc_inv a b (p12897 a b)
theorem p12899 : (c1637 a b) * TCGen.eval a b TCGen.a = (c3910 a b) := rfl
theorem p12900 : (c3910 a b) * TCGen.eval a b TCGen.A = (c1637 a b) := tc_inv a b (p12899 a b)
theorem p12901 : (c3910 a b) * TCGen.eval a b TCGen.a = (c3911 a b) := rfl
theorem p12902 : (c3911 a b) * TCGen.eval a b TCGen.A = (c3910 a b) := tc_inv a b (p12901 a b)
theorem p12903 : (c3911 a b) * TCGen.eval a b TCGen.B = (c1727 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c82 a b)) (p208 a b)) (p58 a b)) (p209 a b)) (p213 a b)) (p269 a b)) (p5064 a b)) (p12899 a b)) (p12901 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c82 a b)) (p845 a b)) (p5134 a b)) (p5367 a b)) rfl
theorem p12905 : (c1588 a b) * TCGen.eval a b TCGen.a = (c3912 a b) := rfl
theorem p12906 : (c3912 a b) * TCGen.eval a b TCGen.A = (c1588 a b) := tc_inv a b (p12905 a b)
theorem p12907 : (c3912 a b) * TCGen.eval a b TCGen.b = (c3913 a b) := rfl
theorem p12909 : (c3913 a b) * TCGen.eval a b TCGen.a = (c3914 a b) := rfl
theorem p12911 : (c3914 a b) * TCGen.eval a b TCGen.a = (c643 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c82 a b)) (p208 a b)) (p58 a b)) (p60 a b)) (p4854 a b)) (p4893 a b)) (p4895 a b)) (p12905 a b)) (p12907 a b)) (p12909 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c82 a b)) (p462 a b)) (p449 a b)) (p446 a b)) (p8781 a b)) (p1933 a b)) (p1931 a b)) rfl
theorem p12913 : (c1593 a b) * TCGen.eval a b TCGen.a = (c3915 a b) := rfl
theorem p12914 : (c3915 a b) * TCGen.eval a b TCGen.A = (c1593 a b) := tc_inv a b (p12913 a b)
theorem p12915 : (c3915 a b) * TCGen.eval a b TCGen.b = (c3916 a b) := rfl
theorem p12917 : (c3916 a b) * TCGen.eval a b TCGen.b = (c3917 a b) := rfl
theorem p12919 : (c3917 a b) * TCGen.eval a b TCGen.a = (c3918 a b) := rfl
theorem p12921 : (c3918 a b) * TCGen.eval a b TCGen.a = (c3919 a b) := rfl
theorem p12922 : (c3919 a b) * TCGen.eval a b TCGen.A = (c3918 a b) := tc_inv a b (p12921 a b)
theorem p12923 : (c3919 a b) * TCGen.eval a b TCGen.b = (c3920 a b) := rfl
theorem p12924 : (c3920 a b) * TCGen.eval a b TCGen.B = (c3919 a b) := tc_inv a b (p12923 a b)
theorem p12925 : (c3920 a b) * TCGen.eval a b TCGen.b = (c3921 a b) := rfl
theorem p12926 : (c3921 a b) * TCGen.eval a b TCGen.B = (c3920 a b) := tc_inv a b (p12925 a b)
theorem p12927 : (c3921 a b) * TCGen.eval a b TCGen.a = (c1204 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c82 a b)) (p208 a b)) (p58 a b)) (p582 a b)) (p584 a b)) (p4946 a b)) (p12913 a b)) (p12915 a b)) (p12917 a b)) (p12919 a b)) (p12921 a b)) (p12923 a b)) (p12925 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c82 a b)) (p462 a b)) (p5304 a b)) (p5313 a b)) rfl
theorem p12928 : (c1204 a b) * TCGen.eval a b TCGen.A = (c3921 a b) := tc_inv a b (p12927 a b)
theorem p12929 : (c3915 a b) * TCGen.eval a b TCGen.B = (c3922 a b) := rfl
theorem p12931 : (c3922 a b) * TCGen.eval a b TCGen.B = (c3923 a b) := rfl
theorem p12933 : (c3923 a b) * TCGen.eval a b TCGen.a = (c3924 a b) := rfl
theorem p12935 : (c3924 a b) * TCGen.eval a b TCGen.a = (c3925 a b) := rfl
theorem p12936 : (c3925 a b) * TCGen.eval a b TCGen.A = (c3924 a b) := tc_inv a b (p12935 a b)
theorem p12937 : (c3925 a b) * TCGen.eval a b TCGen.B = (c3926 a b) := rfl
theorem p12938 : (c3926 a b) * TCGen.eval a b TCGen.b = (c3925 a b) := tc_inv a b (p12937 a b)
theorem p12939 : (c3926 a b) * TCGen.eval a b TCGen.B = (c3921 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c82 a b)) (p208 a b)) (p58 a b)) (p209 a b)) (p4918 a b)) (p4946 a b)) (p12913 a b)) (p12929 a b)) (p12931 a b)) (p12933 a b)) (p12935 a b)) (p12937 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c82 a b)) (p845 a b)) (p843 a b)) (p5313 a b)) (p12928 a b)) rfl
theorem p12940 : (c3921 a b) * TCGen.eval a b TCGen.b = (c3926 a b) := tc_inv a b (p12939 a b)
theorem p12941 : (c2205 a b) * TCGen.eval a b TCGen.b = (c1592 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p213 a b)) (p4933 a b)) (p4939 a b)) (p6952 a b)) (p6954 a b)) (path_step a b (path_step a b (path_nil a b (c83 a b)) (p4918 a b)) (p4905 a b)) rfl
theorem p12942 : (c2205 a b) = (c1644 a b) := tc_col_i a b (p12941 a b) (p5111 a b) rfl
theorem p12943 : (c1644 a b) = (c2205 a b) := tc_sym (p12942 a b)
theorem p12944 : (c2205 a b) = (c1644 a b) := tc_sym (p12943 a b)
theorem p12945 : (c1644 a b) = (c2205 a b) := tc_sym (p12944 a b)
theorem p12946 : (c1644 a b) * TCGen.eval a b TCGen.A = (c2204 a b) := tc_cong a b (p12945 a b) (p6955 a b) rfl
theorem p12947 : (c2204 a b) * TCGen.eval a b TCGen.a = (c1644 a b) := tc_inv a b (p12946 a b)
theorem p12948 : (c1644 a b) = (c2205 a b) := tc_sym (p12944 a b)
theorem p12949 : (c1643 a b) = (c2206 a b) := tc_col a b (p12948 a b) (p5109 a b) (p6956 a b)
theorem p12950 : (c2206 a b) = (c1643 a b) := tc_sym (p12949 a b)
theorem p12951 : (c1643 a b) = (c2206 a b) := tc_sym (p12950 a b)
theorem p12952 : (c1643 a b) * TCGen.eval a b TCGen.a = (c2207 a b) := tc_cong a b (p12951 a b) (p6958 a b) rfl
theorem p12953 : (c2207 a b) * TCGen.eval a b TCGen.A = (c1643 a b) := tc_inv a b (p12952 a b)
theorem p12954 : (c785 a b) * TCGen.eval a b TCGen.b = (c3927 a b) := rfl
theorem p12955 : (c3927 a b) * TCGen.eval a b TCGen.B = (c785 a b) := tc_inv a b (p12954 a b)
theorem p12956 : (c3927 a b) * TCGen.eval a b TCGen.a = (c3928 a b) := rfl
theorem p12957 : (c3928 a b) * TCGen.eval a b TCGen.A = (c3927 a b) := tc_inv a b (p12956 a b)
theorem p12958 : (c3928 a b) * TCGen.eval a b TCGen.a = (c1664 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p213 a b)) (p269 a b)) (p271 a b)) (p2035 a b)) (p2312 a b)) (p12954 a b)) (p12956 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p4918 a b)) (p4905 a b)) (p5161 a b)) (p5159 a b)) rfl
theorem p12959 : (c1664 a b) * TCGen.eval a b TCGen.A = (c3928 a b) := tc_inv a b (p12958 a b)
theorem p12960 : (c117 a b) * TCGen.eval a b TCGen.b = (c2508 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p213 a b)) (p4933 a b)) (p592 a b)) (p291 a b)) (p293 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p4918 a b)) (p585 a b)) (p4903 a b)) (p5028 a b)) (p5251 a b)) (p8203 a b)) rfl
theorem p12961 : (c117 a b) = (c2509 a b) := tc_col_i a b (p12960 a b) (p8205 a b) rfl
theorem p12962 : (c2509 a b) = (c117 a b) := tc_sym (p12961 a b)
theorem p12963 : (c117 a b) = (c2509 a b) := tc_sym (p12962 a b)
theorem p12964 : (c117 a b) * TCGen.eval a b TCGen.a = (c2510 a b) := tc_cong a b (p12963 a b) (p8207 a b) rfl
theorem p12965 : (c2510 a b) * TCGen.eval a b TCGen.A = (c117 a b) := tc_inv a b (p12964 a b)
theorem p12966 : (c117 a b) = (c2509 a b) := tc_sym (p12962 a b)
theorem p12967 : (c117 a b) * TCGen.eval a b TCGen.b = (c2508 a b) := tc_cong a b (p12966 a b) (p8206 a b) rfl
theorem p12968 : (c2508 a b) * TCGen.eval a b TCGen.B = (c117 a b) := tc_inv a b (p12967 a b)
theorem p12969 : (c3316 a b) * TCGen.eval a b TCGen.B = (c1607 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p213 a b)) (p228 a b)) (p289 a b)) (p291 a b)) (p2069 a b)) (p10735 a b)) (p10737 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p210 a b)) (p582 a b)) (p4903 a b)) (p4996 a b)) rfl
theorem p12970 : (c3316 a b) = (c1700 a b) := tc_col_i a b (p12969 a b) (p5494 a b) rfl
theorem p12971 : (c1700 a b) = (c3316 a b) := tc_sym (p12970 a b)
theorem p12972 : (c3316 a b) = (c1700 a b) := tc_sym (p12971 a b)
theorem p12973 : (c1700 a b) = (c3316 a b) := tc_sym (p12972 a b)
theorem p12974 : (c2508 a b) = (c3315 a b) := tc_col a b (p12973 a b) (p8203 a b) (p10738 a b)
theorem p12975 : (c3315 a b) = (c2508 a b) := tc_sym (p12974 a b)
theorem p12976 : (c1700 a b) = (c3316 a b) := tc_sym (p12972 a b)
theorem p12977 : (c1623 a b) = (c3317 a b) := tc_col a b (p12976 a b) (p5250 a b) (p10739 a b)
theorem p12978 : (c3317 a b) = (c1623 a b) := tc_sym (p12977 a b)
theorem p12979 : (c2508 a b) = (c3315 a b) := tc_sym (p12975 a b)
theorem p12980 : (c2508 a b) * TCGen.eval a b TCGen.b = (c691 a b) := tc_cong a b (p12979 a b) (p10736 a b) rfl
theorem p12981 : (c691 a b) * TCGen.eval a b TCGen.B = (c2508 a b) := tc_inv a b (p12980 a b)
theorem p12982 : (c1623 a b) = (c3317 a b) := tc_sym (p12978 a b)
theorem p12983 : (c1684 a b) = (c3318 a b) := tc_col a b (p12982 a b) (p5213 a b) (p10741 a b)
theorem p12984 : (c3318 a b) = (c1684 a b) := tc_sym (p12983 a b)
theorem p12985 : (c1684 a b) = (c3318 a b) := tc_sym (p12984 a b)
theorem p12986 : (c1684 a b) * TCGen.eval a b TCGen.B = (c3319 a b) := tc_cong a b (p12985 a b) (p10743 a b) rfl
theorem p12988 : (c662 a b) * TCGen.eval a b TCGen.a = (c3929 a b) := rfl
theorem p12989 : (c3929 a b) * TCGen.eval a b TCGen.A = (c662 a b) := tc_inv a b (p12988 a b)
theorem p12990 : (c3929 a b) * TCGen.eval a b TCGen.b = (c3930 a b) := rfl
theorem p12992 : (c3930 a b) * TCGen.eval a b TCGen.a = (c3931 a b) := rfl
theorem p12993 : (c3931 a b) * TCGen.eval a b TCGen.A = (c3930 a b) := tc_inv a b (p12992 a b)
theorem p12994 : (c3931 a b) * TCGen.eval a b TCGen.a = (c3932 a b) := rfl
theorem p12995 : (c3932 a b) * TCGen.eval a b TCGen.A = (c3931 a b) := tc_inv a b (p12994 a b)
theorem p12996 : (c3932 a b) * TCGen.eval a b TCGen.a = (c3933 a b) := rfl
theorem p12997 : (c3933 a b) * TCGen.eval a b TCGen.A = (c3932 a b) := tc_inv a b (p12996 a b)
theorem p12998 : (c3933 a b) * TCGen.eval a b TCGen.b = (c3934 a b) := rfl
theorem p13000 : (c3934 a b) * TCGen.eval a b TCGen.a = (c1665 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p213 a b)) (p269 a b)) (p4885 a b)) (p4887 a b)) (p1972 a b)) (p1974 a b)) (p12988 a b)) (p12990 a b)) (p12992 a b)) (p12994 a b)) (p12996 a b)) (p12998 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p4918 a b)) (p4905 a b)) (p5161 a b)) rfl
theorem p13002 : (c107 a b) * TCGen.eval a b TCGen.b = (c3935 a b) := rfl
theorem p13003 : (c3935 a b) * TCGen.eval a b TCGen.B = (c107 a b) := tc_inv a b (p13002 a b)
theorem p13004 : (c3935 a b) * TCGen.eval a b TCGen.a = (c3936 a b) := rfl
theorem p13005 : (c3936 a b) * TCGen.eval a b TCGen.A = (c3935 a b) := tc_inv a b (p13004 a b)
theorem p13006 : (c3936 a b) * TCGen.eval a b TCGen.a = (c3937 a b) := rfl
theorem p13007 : (c3937 a b) * TCGen.eval a b TCGen.A = (c3936 a b) := tc_inv a b (p13006 a b)
theorem p13008 : (c3937 a b) * TCGen.eval a b TCGen.b = (c3938 a b) := rfl
theorem p13009 : (c3938 a b) * TCGen.eval a b TCGen.B = (c3937 a b) := tc_inv a b (p13008 a b)
theorem p13010 : (c3938 a b) * TCGen.eval a b TCGen.b = (c3939 a b) := rfl
theorem p13011 : (c3939 a b) * TCGen.eval a b TCGen.B = (c3938 a b) := tc_inv a b (p13010 a b)
theorem p13012 : (c3939 a b) * TCGen.eval a b TCGen.a = (c3940 a b) := rfl
theorem p13013 : (c3940 a b) * TCGen.eval a b TCGen.A = (c3939 a b) := tc_inv a b (p13012 a b)
theorem p13014 : (c3940 a b) * TCGen.eval a b TCGen.a = (c3941 a b) := rfl
theorem p13015 : (c3941 a b) * TCGen.eval a b TCGen.A = (c3940 a b) := tc_inv a b (p13014 a b)
theorem p13016 : (c3941 a b) * TCGen.eval a b TCGen.b = (c1872 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p213 a b)) (p269 a b)) (p271 a b)) (p13002 a b)) (p13004 a b)) (p13006 a b)) (p13008 a b)) (p13010 a b)) (p13012 a b)) (p13014 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p4918 a b)) (p585 a b)) (p4903 a b)) (p4993 a b)) (p5802 a b)) rfl
theorem p13017 : (c1872 a b) * TCGen.eval a b TCGen.B = (c3941 a b) := tc_inv a b (p13016 a b)
theorem p13018 : (c3910 a b) * TCGen.eval a b TCGen.B = (c3942 a b) := rfl
theorem p13019 : (c3942 a b) * TCGen.eval a b TCGen.b = (c3910 a b) := tc_inv a b (p13018 a b)
theorem p13020 : (c3942 a b) * TCGen.eval a b TCGen.A = (c3943 a b) := rfl
theorem p13021 : (c3943 a b) * TCGen.eval a b TCGen.a = (c3942 a b) := tc_inv a b (p13020 a b)
theorem p13022 : (c3943 a b) * TCGen.eval a b TCGen.a = (c1082 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p213 a b)) (p269 a b)) (p5064 a b)) (p5062 a b)) (p5061 a b)) (p12899 a b)) (p13018 a b)) (p13020 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p213 a b)) (p4933 a b)) (p2722 a b)) (p6133 a b)) (p6132 a b)) (p4941 a b)) (p3203 a b)) rfl
theorem p13023 : (c3942 a b) = (c1082 a b) := tc_col a b rfl (p13021 a b) (p13022 a b)
theorem p13024 : (c1082 a b) = (c3942 a b) := tc_sym (p13023 a b)
theorem p13025 : (c3942 a b) = (c1082 a b) := tc_sym (p13024 a b)
theorem p13026 : (c1082 a b) = (c3942 a b) := tc_sym (p13025 a b)
theorem p13027 : (c1082 a b) * TCGen.eval a b TCGen.A = (c3943 a b) := tc_cong a b (p13026 a b) (p13020 a b) rfl
theorem p13029 : (c1082 a b) = (c3942 a b) := tc_sym (p13025 a b)
theorem p13030 : (c1082 a b) * TCGen.eval a b TCGen.b = (c3910 a b) := tc_cong a b (p13029 a b) (p13019 a b) rfl
theorem p13031 : (c3910 a b) * TCGen.eval a b TCGen.B = (c1082 a b) := tc_inv a b (p13030 a b)
theorem p13032 : (c1637 a b) * TCGen.eval a b TCGen.B = (c3944 a b) := rfl
theorem p13033 : (c3944 a b) * TCGen.eval a b TCGen.b = (c1637 a b) := tc_inv a b (p13032 a b)
theorem p13034 : (c3944 a b) * TCGen.eval a b TCGen.a = (c3945 a b) := rfl
theorem p13036 : (c3945 a b) * TCGen.eval a b TCGen.a = (c3946 a b) := rfl
theorem p13038 : (c3946 a b) * TCGen.eval a b TCGen.B = (c3947 a b) := rfl
theorem p13040 : (c3947 a b) * TCGen.eval a b TCGen.B = (c3948 a b) := rfl
theorem p13041 : (c3948 a b) * TCGen.eval a b TCGen.b = (c3947 a b) := tc_inv a b (p13040 a b)
theorem p13042 : (c3948 a b) * TCGen.eval a b TCGen.a = (c3949 a b) := rfl
theorem p13043 : (c3949 a b) * TCGen.eval a b TCGen.A = (c3948 a b) := tc_inv a b (p13042 a b)
theorem p13044 : (c3949 a b) * TCGen.eval a b TCGen.a = (c3950 a b) := rfl
theorem p13045 : (c3950 a b) * TCGen.eval a b TCGen.A = (c3949 a b) := tc_inv a b (p13044 a b)
theorem p13046 : (c3950 a b) * TCGen.eval a b TCGen.B = (c1640 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p213 a b)) (p269 a b)) (p5064 a b)) (p13032 a b)) (p13034 a b)) (p13036 a b)) (p13038 a b)) (p13040 a b)) (p13042 a b)) (p13044 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p210 a b)) (p582 a b)) (p4903 a b)) (p4993 a b)) (p5072 a b)) rfl
theorem p13047 : (c1640 a b) * TCGen.eval a b TCGen.b = (c3950 a b) := tc_inv a b (p13046 a b)
theorem p13048 : (c683 a b) * TCGen.eval a b TCGen.B = (c3951 a b) := rfl
theorem p13049 : (c3951 a b) * TCGen.eval a b TCGen.b = (c683 a b) := tc_inv a b (p13048 a b)
theorem p13050 : (c3951 a b) * TCGen.eval a b TCGen.a = (c3952 a b) := rfl
theorem p13051 : (c3952 a b) * TCGen.eval a b TCGen.A = (c3951 a b) := tc_inv a b (p13050 a b)
theorem p13052 : (c3952 a b) * TCGen.eval a b TCGen.b = (c3953 a b) := rfl
theorem p13053 : (c3953 a b) * TCGen.eval a b TCGen.B = (c3952 a b) := tc_inv a b (p13052 a b)
theorem p13054 : (c3953 a b) * TCGen.eval a b TCGen.a = (c3954 a b) := rfl
theorem p13055 : (c3954 a b) * TCGen.eval a b TCGen.A = (c3953 a b) := tc_inv a b (p13054 a b)
theorem p13056 : (c3954 a b) * TCGen.eval a b TCGen.B = (c3955 a b) := rfl
theorem p13057 : (c3955 a b) * TCGen.eval a b TCGen.b = (c3954 a b) := tc_inv a b (p13056 a b)
theorem p13058 : (c3955 a b) * TCGen.eval a b TCGen.a = (c1255 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p213 a b)) (p4933 a b)) (p4939 a b)) (p13048 a b)) (p13050 a b)) (p13052 a b)) (p13054 a b)) (p13056 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p210 a b)) (p59 a b)) (p383 a b)) (p373 a b)) (p673 a b)) (p3556 a b)) (p11653 a b)) rfl
theorem p13059 : (c1255 a b) * TCGen.eval a b TCGen.A = (c3955 a b) := tc_inv a b (p13058 a b)
theorem p13060 : (c909 a b) * TCGen.eval a b TCGen.a = (c3956 a b) := rfl
theorem p13061 : (c3956 a b) * TCGen.eval a b TCGen.A = (c909 a b) := tc_inv a b (p13060 a b)
theorem p13062 : (c3956 a b) * TCGen.eval a b TCGen.b = (c3957 a b) := rfl
theorem p13064 : (c3957 a b) * TCGen.eval a b TCGen.A = (c3958 a b) := rfl
theorem p13065 : (c3958 a b) * TCGen.eval a b TCGen.a = (c3957 a b) := tc_inv a b (p13064 a b)
theorem p13066 : (c3958 a b) * TCGen.eval a b TCGen.b = (c3959 a b) := rfl
theorem p13067 : (c3959 a b) * TCGen.eval a b TCGen.B = (c3958 a b) := tc_inv a b (p13066 a b)
theorem p13068 : (c3959 a b) * TCGen.eval a b TCGen.a = (c3960 a b) := rfl
theorem p13069 : (c3960 a b) * TCGen.eval a b TCGen.A = (c3959 a b) := tc_inv a b (p13068 a b)

end BurnsideFiniteness.B24
