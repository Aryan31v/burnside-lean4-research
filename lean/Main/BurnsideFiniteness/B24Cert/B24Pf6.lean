import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf5

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p19764 : (c2489 a b) = (c3141 a b) := tc_col a b (p19763 a b) (p8158 a b) (p10257 a b)
theorem p19765 : (c3141 a b) = (c2489 a b) := tc_sym (p19764 a b)
theorem p19766 : (c1167 a b) = (c2495 a b) := tc_sym (p19762 a b)
theorem p19767 : (c1167 a b) * TCGen.eval a b TCGen.a = (c411 a b) := tc_cong a b (p19766 a b) (p8171 a b) rfl
theorem p19768 : (c411 a b) * TCGen.eval a b TCGen.A = (c1167 a b) := tc_inv a b (p19767 a b)
theorem p19769 : (c1167 a b) = (c2495 a b) := tc_sym (p19762 a b)
theorem p19770 : (c412 a b) = (c3300 a b) := tc_col a b (p19769 a b) (p3440 a b) (p10697 a b)
theorem p19771 : (c3300 a b) = (c412 a b) := tc_sym (p19770 a b)
theorem p19772 : (c1167 a b) = (c2495 a b) := tc_sym (p19762 a b)
theorem p19773 : (c1168 a b) = (c2500 a b) := tc_col a b (p19772 a b) (p3441 a b) (p8184 a b)
theorem p19774 : (c2500 a b) = (c1168 a b) := tc_sym (p19773 a b)
theorem p19775 : (c1167 a b) = (c2495 a b) := tc_sym (p19762 a b)
theorem p19776 : (c1174 a b) = (c2494 a b) := tc_col a b (p19775 a b) (p3456 a b) (p8170 a b)
theorem p19777 : (c2494 a b) = (c1174 a b) := tc_sym (p19776 a b)
theorem p19778 : (c2489 a b) = (c3141 a b) := tc_sym (p19765 a b)
theorem p19779 : (c3276 a b) = (c3142 a b) := tc_col a b (p19778 a b) (p10635 a b) (p10259 a b)
theorem p19780 : (c3142 a b) = (c3276 a b) := tc_sym (p19779 a b)
theorem p19781 : (c3276 a b) = (c3142 a b) := tc_sym (p19780 a b)
theorem p19782 : (c412 a b) = (c3300 a b) := tc_sym (p19771 a b)
theorem p19783 : (c413 a b) = (c3299 a b) := tc_col a b (p19782 a b) (p1134 a b) (p10695 a b)
theorem p19784 : (c3299 a b) = (c413 a b) := tc_sym (p19783 a b)
theorem p19785 : (c1168 a b) = (c2500 a b) := tc_sym (p19774 a b)
theorem p19786 : (c1168 a b) * TCGen.eval a b TCGen.A = (c3294 a b) := tc_cong a b (p19785 a b) (p10681 a b) rfl
theorem p19787 : (c3294 a b) * TCGen.eval a b TCGen.a = (c1168 a b) := tc_inv a b (p19786 a b)
theorem p19788 : (c1168 a b) = (c2500 a b) := tc_sym (p19774 a b)
theorem p19789 : (c1169 a b) = (c2499 a b) := tc_col a b (p19788 a b) (p3443 a b) (p8182 a b)
theorem p19790 : (c2499 a b) = (c1169 a b) := tc_sym (p19789 a b)
theorem p19791 : (c1174 a b) = (c2494 a b) := tc_sym (p19777 a b)
theorem p19792 : (c1175 a b) = (c2493 a b) := tc_col a b (p19791 a b) (p3458 a b) (p8168 a b)
theorem p19793 : (c2493 a b) = (c1175 a b) := tc_sym (p19792 a b)
theorem p19794 : (c3142 a b) = (c3276 a b) := tc_sym (p19781 a b)
theorem p19795 : (c3142 a b) * TCGen.eval a b TCGen.A = (c2489 a b) := tc_cong a b (p19794 a b) (p10636 a b) rfl
theorem p19796 : (c2489 a b) * TCGen.eval a b TCGen.a = (c3142 a b) := tc_inv a b (p19795 a b)
theorem p19797 : (c3142 a b) = (c3276 a b) := tc_sym (p19781 a b)
theorem p19798 : (c3142 a b) * TCGen.eval a b TCGen.b = (c3277 a b) := tc_cong a b (p19797 a b) (p10637 a b) rfl
theorem p19800 : (c413 a b) = (c3299 a b) := tc_sym (p19784 a b)
theorem p19801 : (c762 a b) = (c3298 a b) := tc_col a b (p19800 a b) (p2265 a b) (p10693 a b)
theorem p19802 : (c3298 a b) = (c762 a b) := tc_sym (p19801 a b)
theorem p19803 : (c1169 a b) = (c2499 a b) := tc_sym (p19790 a b)
theorem p19804 : (c1169 a b) * TCGen.eval a b TCGen.A = (c2498 a b) := tc_cong a b (p19803 a b) (p8180 a b) rfl
theorem p19805 : (c2498 a b) * TCGen.eval a b TCGen.a = (c1169 a b) := tc_inv a b (p19804 a b)
theorem p19806 : (c1175 a b) = (c2493 a b) := tc_sym (p19793 a b)
theorem p19807 : (c1175 a b) * TCGen.eval a b TCGen.A = (c2492 a b) := tc_cong a b (p19806 a b) (p8166 a b) rfl
theorem p19809 : (c762 a b) = (c3298 a b) := tc_sym (p19802 a b)
theorem p19810 : (c763 a b) = (c3297 a b) := tc_col a b (p19809 a b) (p2246 a b) (p10691 a b)
theorem p19811 : (c3297 a b) = (c763 a b) := tc_sym (p19810 a b)
theorem p19812 : (c763 a b) = (c3297 a b) := tc_sym (p19811 a b)
theorem p19813 : (c763 a b) * TCGen.eval a b TCGen.A = (c3296 a b) := tc_cong a b (p19812 a b) (p10689 a b) rfl
theorem p19814 : (c3296 a b) * TCGen.eval a b TCGen.a = (c763 a b) := tc_inv a b (p19813 a b)
theorem p19815 : (c4251 a b) * TCGen.eval a b TCGen.a = (c5262 a b) := rfl
theorem p19817 : (c5262 a b) * TCGen.eval a b TCGen.B = (c5263 a b) := rfl
theorem p19819 : (c5263 a b) * TCGen.eval a b TCGen.a = (c5264 a b) := rfl
theorem p19821 : (c5264 a b) * TCGen.eval a b TCGen.a = (c3558 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c122 a b)) (p304 a b)) (p19022 a b)) (p19018 a b)) (p19248 a b)) (p19688 a b)) (p19684 a b)) (p19815 a b)) (p19817 a b)) (p19819 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c122 a b)) (p6039 a b)) (p10683 a b)) (p19053 a b)) (p19641 a b)) (p5978 a b)) (p19651 a b)) rfl
theorem p19823 : (c1549 a b) * TCGen.eval a b TCGen.a = (c5265 a b) := rfl
theorem p19824 : (c5265 a b) * TCGen.eval a b TCGen.A = (c1549 a b) := tc_inv a b (p19823 a b)
theorem p19825 : (c5265 a b) * TCGen.eval a b TCGen.a = (c5266 a b) := rfl
theorem p19827 : (c5266 a b) * TCGen.eval a b TCGen.b = (c1925 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c122 a b)) (p304 a b)) (p19022 a b)) (p19063 a b)) (p19085 a b)) (p2316 a b)) (p3911 a b)) (p3913 a b)) (p14584 a b)) (p19823 a b)) (p19825 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c122 a b)) (p305 a b)) (p1180 a b)) (p1167 a b)) (p1164 a b)) (p6006 a b)) rfl
theorem p19828 : (c1925 a b) * TCGen.eval a b TCGen.B = (c5266 a b) := tc_inv a b (p19827 a b)
theorem p19829 : (c1264 a b) * TCGen.eval a b TCGen.A = (c5267 a b) := rfl
theorem p19830 : (c5267 a b) * TCGen.eval a b TCGen.a = (c1264 a b) := tc_inv a b (p19829 a b)
theorem p19832 : (c5266 a b) * TCGen.eval a b TCGen.B = (c1776 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c122 a b)) (p304 a b)) (p19022 a b)) (p567 a b)) (p3878 a b)) (p2316 a b)) (p3911 a b)) (p4694 a b)) (p4726 a b)) (p19823 a b)) (p19825 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c122 a b)) (p6039 a b)) (p5975 a b)) (p1167 a b)) (p1164 a b)) (p7853 a b)) rfl
theorem p19833 : (c1776 a b) * TCGen.eval a b TCGen.b = (c5266 a b) := tc_inv a b (p19832 a b)
theorem p19834 : (c2902 a b) * TCGen.eval a b TCGen.B = (c5268 a b) := rfl
theorem p19835 : (c5268 a b) * TCGen.eval a b TCGen.b = (c2902 a b) := tc_inv a b (p19834 a b)
theorem p19836 : (c5268 a b) * TCGen.eval a b TCGen.a = (c5269 a b) := rfl
theorem p19837 : (c5269 a b) * TCGen.eval a b TCGen.A = (c5268 a b) := tc_inv a b (p19836 a b)
theorem p19838 : (c5269 a b) * TCGen.eval a b TCGen.b = (c5270 a b) := rfl
theorem p19839 : (c5270 a b) * TCGen.eval a b TCGen.B = (c5269 a b) := tc_inv a b (p19838 a b)
theorem p19840 : (c5270 a b) * TCGen.eval a b TCGen.a = (c5271 a b) := rfl
theorem p19841 : (c5271 a b) * TCGen.eval a b TCGen.A = (c5270 a b) := tc_inv a b (p19840 a b)
theorem p19842 : (c5271 a b) * TCGen.eval a b TCGen.B = (c3015 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c122 a b)) (p304 a b)) (p18606 a b)) (p1941 a b)) (p1939 a b)) (p2228 a b)) (p9551 a b)) (p9553 a b)) (p19834 a b)) (p19836 a b)) (p19838 a b)) (p19840 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c122 a b)) (p6039 a b)) (p10683 a b)) (p10138 a b)) (p9900 a b)) rfl
theorem p19843 : (c3015 a b) * TCGen.eval a b TCGen.b = (c5271 a b) := tc_inv a b (p19842 a b)
theorem p19844 : (c3452 a b) * TCGen.eval a b TCGen.b = (c5272 a b) := rfl
theorem p19845 : (c5272 a b) * TCGen.eval a b TCGen.B = (c3452 a b) := tc_inv a b (p19844 a b)
theorem p19846 : (c5272 a b) * TCGen.eval a b TCGen.a = (c5273 a b) := rfl
theorem p19847 : (c5273 a b) * TCGen.eval a b TCGen.A = (c5272 a b) := tc_inv a b (p19846 a b)
theorem p19848 : (c5273 a b) * TCGen.eval a b TCGen.b = (c3283 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c122 a b)) (p304 a b)) (p18606 a b)) (p19116 a b)) (p19129 a b)) (p3776 a b)) (p10900 a b)) (p11126 a b)) (p19844 a b)) (p19846 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c122 a b)) (p305 a b)) (p307 a b)) (p1018 a b)) (p1113 a b)) (p8152 a b)) (p10651 a b)) rfl
theorem p19849 : (c3283 a b) * TCGen.eval a b TCGen.B = (c5273 a b) := tc_inv a b (p19848 a b)
theorem p19850 : (c3207 a b) * TCGen.eval a b TCGen.B = (c3201 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c122 a b)) (p304 a b)) (p302 a b)) (p19444 a b)) (p19446 a b)) (p1941 a b)) (p1939 a b)) (p2432 a b)) (p7783 a b)) (p3091 a b)) (p10463 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c122 a b)) (p6039 a b)) (p5975 a b)) (p1181 a b)) (p1177 a b)) (p10449 a b)) rfl
theorem p19851 : (c3207 a b) = (c3202 a b) := tc_col_i a b (p19850 a b) (p10451 a b) rfl
theorem p19852 : (c3202 a b) = (c3207 a b) := tc_sym (p19851 a b)
theorem p19853 : (c3207 a b) = (c3202 a b) := tc_sym (p19852 a b)
theorem p19854 : (c3202 a b) = (c3207 a b) := tc_sym (p19853 a b)
theorem p19855 : (c3203 a b) = (c3208 a b) := tc_col a b (p19854 a b) (p10453 a b) (p10465 a b)
theorem p19856 : (c3208 a b) = (c3203 a b) := tc_sym (p19855 a b)
theorem p19857 : (c3202 a b) = (c3207 a b) := tc_sym (p19853 a b)
theorem p19858 : (c3308 a b) = (c3305 a b) := tc_col a b (p19857 a b) (p10718 a b) (p10710 a b)
theorem p19859 : (c3305 a b) = (c3308 a b) := tc_sym (p19858 a b)
theorem p19860 : (c3308 a b) = (c3305 a b) := tc_sym (p19859 a b)
theorem p19861 : (c3202 a b) = (c3207 a b) := tc_sym (p19853 a b)
theorem p19862 : (c3202 a b) * TCGen.eval a b TCGen.b = (c1040 a b) := tc_cong a b (p19861 a b) (p10464 a b) rfl
theorem p19863 : (c1040 a b) * TCGen.eval a b TCGen.B = (c3202 a b) := tc_inv a b (p19862 a b)
theorem p19864 : (c3203 a b) = (c3208 a b) := tc_sym (p19856 a b)
theorem p19865 : (c3204 a b) = (c3209 a b) := tc_col a b (p19864 a b) (p10455 a b) (p10467 a b)
theorem p19866 : (c3209 a b) = (c3204 a b) := tc_sym (p19865 a b)
theorem p19867 : (c3305 a b) = (c3308 a b) := tc_sym (p19860 a b)
theorem p19868 : (c3305 a b) * TCGen.eval a b TCGen.a = (c3202 a b) := tc_cong a b (p19867 a b) (p10717 a b) rfl
theorem p19869 : (c3202 a b) * TCGen.eval a b TCGen.A = (c3305 a b) := tc_inv a b (p19868 a b)
theorem p19870 : (c3305 a b) = (c3308 a b) := tc_sym (p19860 a b)
theorem p19871 : (c3304 a b) = (c3307 a b) := tc_col a b (p19870 a b) (p10708 a b) (p10716 a b)
theorem p19872 : (c3307 a b) = (c3304 a b) := tc_sym (p19871 a b)
theorem p19873 : (c3204 a b) = (c3209 a b) := tc_sym (p19866 a b)
theorem p19874 : (c3204 a b) * TCGen.eval a b TCGen.B = (c3210 a b) := tc_cong a b (p19873 a b) (p10469 a b) rfl
theorem p19875 : (c3210 a b) * TCGen.eval a b TCGen.b = (c3204 a b) := tc_inv a b (p19874 a b)
theorem p19876 : (c3304 a b) = (c3307 a b) := tc_sym (p19872 a b)
theorem p19877 : (c3304 a b) * TCGen.eval a b TCGen.b = (c3306 a b) := tc_cong a b (p19876 a b) (p10714 a b) rfl
theorem p19879 : (c370 a b) * TCGen.eval a b TCGen.a = (c5274 a b) := rfl
theorem p19880 : (c5274 a b) * TCGen.eval a b TCGen.A = (c370 a b) := tc_inv a b (p19879 a b)
theorem p19881 : (c5274 a b) * TCGen.eval a b TCGen.b = (c5275 a b) := rfl
theorem p19882 : (c5275 a b) * TCGen.eval a b TCGen.B = (c5274 a b) := tc_inv a b (p19881 a b)
theorem p19883 : (c5275 a b) * TCGen.eval a b TCGen.a = (c5276 a b) := rfl
theorem p19884 : (c5276 a b) * TCGen.eval a b TCGen.A = (c5275 a b) := tc_inv a b (p19883 a b)
theorem p19885 : (c5276 a b) * TCGen.eval a b TCGen.a = (c1925 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c123 a b)) (p307 a b)) (p956 a b)) (p958 a b)) (p960 a b)) (p19879 a b)) (p19881 a b)) (p19883 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c123 a b)) (p1180 a b)) (p1167 a b)) (p1164 a b)) (p6006 a b)) rfl
theorem p19886 : (c1925 a b) * TCGen.eval a b TCGen.A = (c5276 a b) := tc_inv a b (p19885 a b)
theorem p19887 : (c3201 a b) * TCGen.eval a b TCGen.a = (c5277 a b) := rfl
theorem p19888 : (c5277 a b) * TCGen.eval a b TCGen.A = (c3201 a b) := tc_inv a b (p19887 a b)
theorem p19889 : (c5277 a b) * TCGen.eval a b TCGen.a = (c5278 a b) := rfl
theorem p19891 : (c5278 a b) * TCGen.eval a b TCGen.a = (c5279 a b) := rfl
theorem p19893 : (c5279 a b) * TCGen.eval a b TCGen.b = (c5280 a b) := rfl
theorem p19895 : (c5280 a b) * TCGen.eval a b TCGen.a = (c5281 a b) := rfl
theorem p19897 : (c5281 a b) * TCGen.eval a b TCGen.a = (c516 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c123 a b)) (p307 a b)) (p956 a b)) (p7804 a b)) (p10449 a b)) (p19887 a b)) (p19889 a b)) (p19891 a b)) (p19893 a b)) (p19895 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c123 a b)) (p1180 a b)) (p1167 a b)) (p1164 a b)) (p7833 a b)) (p1450 a b)) (p1448 a b)) rfl
theorem p19899 : (c370 a b) * TCGen.eval a b TCGen.b = (c5282 a b) := rfl
theorem p19900 : (c5282 a b) * TCGen.eval a b TCGen.B = (c370 a b) := tc_inv a b (p19899 a b)
theorem p19901 : (c5282 a b) * TCGen.eval a b TCGen.A = (c5283 a b) := rfl
theorem p19902 : (c5283 a b) * TCGen.eval a b TCGen.a = (c5282 a b) := tc_inv a b (p19901 a b)
theorem p19903 : (c5283 a b) * TCGen.eval a b TCGen.a = (c3312 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c123 a b)) (p307 a b)) (p956 a b)) (p958 a b)) (p7503 a b)) (p7502 a b)) (p960 a b)) (p19899 a b)) (p19901 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c123 a b)) (p307 a b)) (p1018 a b)) (p1113 a b)) (p19768 a b)) (p19767 a b)) (p8152 a b)) (p10728 a b)) rfl
theorem p19904 : (c5282 a b) = (c3312 a b) := tc_col a b rfl (p19902 a b) (p19903 a b)
theorem p19905 : (c3312 a b) = (c5282 a b) := tc_sym (p19904 a b)
theorem p19906 : (c5282 a b) = (c3312 a b) := tc_sym (p19905 a b)
theorem p19907 : (c3312 a b) = (c5282 a b) := tc_sym (p19906 a b)
theorem p19908 : (c3312 a b) * TCGen.eval a b TCGen.A = (c5283 a b) := tc_cong a b (p19907 a b) (p19901 a b) rfl
theorem p19909 : (c5283 a b) * TCGen.eval a b TCGen.a = (c3312 a b) := tc_inv a b (p19908 a b)
theorem p19910 : (c3312 a b) = (c5282 a b) := tc_sym (p19906 a b)
theorem p19911 : (c3312 a b) * TCGen.eval a b TCGen.B = (c370 a b) := tc_cong a b (p19910 a b) (p19900 a b) rfl
theorem p19912 : (c370 a b) * TCGen.eval a b TCGen.b = (c3312 a b) := tc_inv a b (p19911 a b)
theorem p19913 : (c2916 a b) * TCGen.eval a b TCGen.b = (c3510 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c123 a b)) (p307 a b)) (p956 a b)) (p958 a b)) (p1276 a b)) (p7346 a b)) (p8054 a b)) (p18426 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c123 a b)) (p1180 a b)) (p5974 a b)) (p10683 a b)) (p19053 a b)) (p11556 a b)) (p13831 a b)) (p11386 a b)) (p11383 a b)) rfl
theorem p19914 : (c2916 a b) = (c3621 a b) := tc_col_i a b (p19913 a b) (p11762 a b) rfl
theorem p19915 : (c3621 a b) = (c2916 a b) := tc_sym (p19914 a b)
theorem p19916 : (c2916 a b) = (c3621 a b) := tc_sym (p19915 a b)
theorem p19917 : (c2917 a b) = (c3620 a b) := tc_col a b (p19916 a b) (p9589 a b) (p11760 a b)
theorem p19918 : (c3620 a b) = (c2917 a b) := tc_sym (p19917 a b)
theorem p19919 : (c2916 a b) = (c3621 a b) := tc_sym (p19915 a b)
theorem p19920 : (c2916 a b) * TCGen.eval a b TCGen.A = (c4063 a b) := tc_cong a b (p19919 a b) (p13860 a b) rfl
theorem p19921 : (c4063 a b) * TCGen.eval a b TCGen.a = (c2916 a b) := tc_inv a b (p19920 a b)
theorem p19922 : (c2916 a b) = (c3621 a b) := tc_sym (p19915 a b)
theorem p19923 : (c2916 a b) * TCGen.eval a b TCGen.b = (c3510 a b) := tc_cong a b (p19922 a b) (p11761 a b) rfl
theorem p19924 : (c3510 a b) * TCGen.eval a b TCGen.B = (c2916 a b) := tc_inv a b (p19923 a b)
theorem p19925 : (c2917 a b) = (c3620 a b) := tc_sym (p19918 a b)
theorem p19926 : (c2918 a b) = (c3619 a b) := tc_col a b (p19925 a b) (p9591 a b) (p11758 a b)
theorem p19927 : (c3619 a b) = (c2918 a b) := tc_sym (p19926 a b)
theorem p19928 : (c2918 a b) = (c3619 a b) := tc_sym (p19927 a b)
theorem p19929 : (c2918 a b) * TCGen.eval a b TCGen.A = (c3618 a b) := tc_cong a b (p19928 a b) (p11756 a b) rfl
theorem p19930 : (c3618 a b) * TCGen.eval a b TCGen.a = (c2918 a b) := tc_inv a b (p19929 a b)
theorem p19931 : (c2449 a b) * TCGen.eval a b TCGen.B = (c3743 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c123 a b)) (p307 a b)) (p956 a b)) (p1090 a b)) (p6333 a b)) (p7346 a b)) (p8054 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c123 a b)) (p306 a b)) (p6039 a b)) (p10683 a b)) (p19053 a b)) (p11412 a b)) (p11388 a b)) (p11386 a b)) (p11383 a b)) (p12381 a b)) rfl
theorem p19932 : (c3743 a b) * TCGen.eval a b TCGen.b = (c2449 a b) := tc_inv a b (p19931 a b)
theorem p19933 : (c1826 a b) * TCGen.eval a b TCGen.a = (c4437 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c123 a b)) (p307 a b)) (p309 a b)) (p1066 a b)) (p1094 a b)) (p1096 a b)) (p5693 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c123 a b)) (p306 a b)) (p18827 a b)) (p19248 a b)) (p14267 a b)) (p14265 a b)) (p14235 a b)) (p14511 a b)) (p14649 a b)) (p15141 a b)) rfl
theorem p19934 : (c4437 a b) * TCGen.eval a b TCGen.A = (c1826 a b) := tc_inv a b (p19933 a b)
theorem p19935 : (c3269 a b) * TCGen.eval a b TCGen.b = (c4168 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c123 a b)) (p307 a b)) (p309 a b)) (p1089 a b)) (p1123 a b)) (p1132 a b)) (p1134 a b)) (p1136 a b)) (p1798 a b)) (p2146 a b)) (p10619 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c123 a b)) (p1180 a b)) (p5974 a b)) (p6038 a b)) (p18827 a b)) (p19248 a b)) rfl
theorem p19936 : (c3269 a b) = (c4337 a b) := tc_col_i a b (p19935 a b) (p14839 a b) rfl
theorem p19937 : (c4337 a b) = (c3269 a b) := tc_sym (p19936 a b)
theorem p19938 : (c3269 a b) = (c4337 a b) := tc_sym (p19937 a b)
theorem p19939 : (c3270 a b) = (c4339 a b) := tc_col a b (p19938 a b) (p10621 a b) (p14843 a b)
theorem p19940 : (c4339 a b) = (c3270 a b) := tc_sym (p19939 a b)
theorem p19941 : (c3269 a b) = (c4337 a b) := tc_sym (p19937 a b)
theorem p19942 : (c3269 a b) * TCGen.eval a b TCGen.A = (c4338 a b) := tc_cong a b (p19941 a b) (p14841 a b) rfl
theorem p19943 : (c4338 a b) * TCGen.eval a b TCGen.a = (c3269 a b) := tc_inv a b (p19942 a b)
theorem p19944 : (c3269 a b) = (c4337 a b) := tc_sym (p19937 a b)
theorem p19945 : (c3269 a b) * TCGen.eval a b TCGen.b = (c4168 a b) := tc_cong a b (p19944 a b) (p14840 a b) rfl
theorem p19946 : (c4168 a b) * TCGen.eval a b TCGen.B = (c3269 a b) := tc_inv a b (p19945 a b)
theorem p19947 : (c3270 a b) = (c4339 a b) := tc_sym (p19940 a b)
theorem p19948 : (c5248 a b) = (c4354 a b) := tc_col a b (p19947 a b) (p19657 a b) (p14879 a b)
theorem p19949 : (c4354 a b) = (c5248 a b) := tc_sym (p19948 a b)
theorem p19950 : (c5248 a b) = (c4354 a b) := tc_sym (p19949 a b)
theorem p19951 : (c3270 a b) = (c4339 a b) := tc_sym (p19940 a b)
theorem p19952 : (c3271 a b) = (c4180 a b) := tc_col a b (p19951 a b) (p10623 a b) (p14845 a b)
theorem p19953 : (c4180 a b) = (c3271 a b) := tc_sym (p19952 a b)
theorem p19954 : (c4354 a b) = (c5248 a b) := tc_sym (p19950 a b)
theorem p19955 : (c4354 a b) * TCGen.eval a b TCGen.A = (c3270 a b) := tc_cong a b (p19954 a b) (p19658 a b) rfl
theorem p19956 : (c3270 a b) * TCGen.eval a b TCGen.a = (c4354 a b) := tc_inv a b (p19955 a b)
theorem p19957 : (c4354 a b) = (c5248 a b) := tc_sym (p19950 a b)
theorem p19958 : (c4355 a b) = (c5249 a b) := tc_col a b (p19957 a b) (p14881 a b) (p19659 a b)
theorem p19959 : (c5249 a b) = (c4355 a b) := tc_sym (p19958 a b)
theorem p19960 : (c3271 a b) = (c4180 a b) := tc_sym (p19953 a b)
theorem p19961 : (c3272 a b) = (c4181 a b) := tc_col a b (p19960 a b) (p10625 a b) (p14299 a b)
theorem p19962 : (c4181 a b) = (c3272 a b) := tc_sym (p19961 a b)
theorem p19963 : (c3271 a b) = (c4180 a b) := tc_sym (p19953 a b)
theorem p19964 : (c3271 a b) * TCGen.eval a b TCGen.A = (c3167 a b) := tc_cong a b (p19963 a b) (p14298 a b) rfl
theorem p19965 : (c3167 a b) * TCGen.eval a b TCGen.a = (c3271 a b) := tc_inv a b (p19964 a b)
theorem p19966 : (c3271 a b) = (c4180 a b) := tc_sym (p19953 a b)
theorem p19967 : (c3271 a b) * TCGen.eval a b TCGen.B = (c4362 a b) := tc_cong a b (p19966 a b) (p14897 a b) rfl
theorem p19968 : (c4362 a b) * TCGen.eval a b TCGen.b = (c3271 a b) := tc_inv a b (p19967 a b)
theorem p19969 : (c4355 a b) = (c5249 a b) := tc_sym (p19959 a b)
theorem p19970 : (c4355 a b) * TCGen.eval a b TCGen.b = (c5250 a b) := tc_cong a b (p19969 a b) (p19661 a b) rfl
theorem p19971 : (c5250 a b) * TCGen.eval a b TCGen.B = (c4355 a b) := tc_inv a b (p19970 a b)
theorem p19972 : (c3272 a b) = (c4181 a b) := tc_sym (p19962 a b)
theorem p19973 : (c3272 a b) * TCGen.eval a b TCGen.a = (c3166 a b) := tc_cong a b (p19972 a b) (p14509 a b) rfl
theorem p19974 : (c3166 a b) * TCGen.eval a b TCGen.A = (c3272 a b) := tc_inv a b (p19973 a b)
theorem p19975 : (c3272 a b) = (c4181 a b) := tc_sym (p19962 a b)
theorem p19976 : (c3273 a b) = (c4260 a b) := tc_col a b (p19975 a b) (p10627 a b) (p14633 a b)
theorem p19977 : (c4260 a b) = (c3273 a b) := tc_sym (p19976 a b)
theorem p19978 : (c3272 a b) = (c4181 a b) := tc_sym (p19962 a b)
theorem p19979 : (c3272 a b) * TCGen.eval a b TCGen.B = (c4156 a b) := tc_cong a b (p19978 a b) (p14301 a b) rfl
theorem p19980 : (c4156 a b) * TCGen.eval a b TCGen.b = (c3272 a b) := tc_inv a b (p19979 a b)
theorem p19981 : (c3273 a b) = (c4260 a b) := tc_sym (p19977 a b)
theorem p19982 : (c3274 a b) = (c4261 a b) := tc_col a b (p19981 a b) (p10629 a b) (p14635 a b)
theorem p19983 : (c4261 a b) = (c3274 a b) := tc_sym (p19982 a b)
theorem p19984 : (c3273 a b) = (c4260 a b) := tc_sym (p19977 a b)
theorem p19985 : (c3273 a b) * TCGen.eval a b TCGen.A = (c4311 a b) := tc_cong a b (p19984 a b) (p14754 a b) rfl
theorem p19986 : (c4311 a b) * TCGen.eval a b TCGen.a = (c3273 a b) := tc_inv a b (p19985 a b)
theorem p19987 : (c3273 a b) = (c4260 a b) := tc_sym (p19977 a b)
theorem p19988 : (c3273 a b) * TCGen.eval a b TCGen.b = (c4240 a b) := tc_cong a b (p19987 a b) (p14763 a b) rfl
theorem p19989 : (c4240 a b) * TCGen.eval a b TCGen.B = (c3273 a b) := tc_inv a b (p19988 a b)
theorem p19990 : (c3274 a b) = (c4261 a b) := tc_sym (p19983 a b)
theorem p19991 : (c3274 a b) * TCGen.eval a b TCGen.a = (c4262 a b) := tc_cong a b (p19990 a b) (p14637 a b) rfl
theorem p19992 : (c4262 a b) * TCGen.eval a b TCGen.A = (c3274 a b) := tc_inv a b (p19991 a b)
theorem p19993 : (c3274 a b) = (c4261 a b) := tc_sym (p19983 a b)
theorem p19994 : (c3274 a b) * TCGen.eval a b TCGen.b = (c4312 a b) := tc_cong a b (p19993 a b) (p14771 a b) rfl
theorem p19995 : (c4312 a b) * TCGen.eval a b TCGen.B = (c3274 a b) := tc_inv a b (p19994 a b)
theorem p19996 : (c3274 a b) = (c4261 a b) := tc_sym (p19983 a b)
theorem p19997 : (c3275 a b) = (c4315 a b) := tc_col a b (p19996 a b) (p10631 a b) (p14779 a b)
theorem p19998 : (c4315 a b) = (c3275 a b) := tc_sym (p19997 a b)
theorem p19999 : (c3275 a b) = (c4315 a b) := tc_sym (p19998 a b)
theorem p20000 : (c1827 a b) = (c4609 a b) := tc_col a b (p19999 a b) (p10633 a b) (p15749 a b)
theorem p20001 : (c4609 a b) = (c1827 a b) := tc_sym (p20000 a b)
theorem p20002 : (c3275 a b) = (c4315 a b) := tc_sym (p19998 a b)
theorem p20003 : (c3275 a b) * TCGen.eval a b TCGen.B = (c4313 a b) := tc_cong a b (p20002 a b) (p15153 a b) rfl
theorem p20004 : (c4313 a b) * TCGen.eval a b TCGen.b = (c3275 a b) := tc_inv a b (p20003 a b)
theorem p20005 : (c1827 a b) = (c4609 a b) := tc_sym (p20001 a b)
theorem p20006 : (c1826 a b) = (c4608 a b) := tc_col a b (p20005 a b) (p5696 a b) (p15747 a b)
theorem p20007 : (c4608 a b) = (c1826 a b) := tc_sym (p20006 a b)
theorem p20008 : (c1826 a b) = (c4608 a b) := tc_sym (p20007 a b)
theorem p20009 : (c4628 a b) = (c4607 a b) := tc_col a b (p20008 a b) (p16001 a b) (p15745 a b)
theorem p20010 : (c4607 a b) = (c4628 a b) := tc_sym (p20009 a b)
theorem p20011 : (c4628 a b) = (c4607 a b) := tc_sym (p20010 a b)
theorem p20012 : (c4607 a b) = (c4628 a b) := tc_sym (p20011 a b)
theorem p20013 : (c4607 a b) * TCGen.eval a b TCGen.a = (c1826 a b) := tc_cong a b (p20012 a b) (p16002 a b) rfl
theorem p20015 : (c4607 a b) = (c4628 a b) := tc_sym (p20011 a b)
theorem p20016 : (c4607 a b) * TCGen.eval a b TCGen.A = (c5205 a b) := tc_cong a b (p20015 a b) (p18811 a b) rfl
theorem p20017 : (c5205 a b) * TCGen.eval a b TCGen.a = (c4607 a b) := tc_inv a b (p20016 a b)
theorem p20018 : (c4607 a b) = (c4628 a b) := tc_sym (p20011 a b)
theorem p20019 : (c4607 a b) * TCGen.eval a b TCGen.B = (c2664 a b) := tc_cong a b (p20018 a b) (p17997 a b) rfl
theorem p20020 : (c2664 a b) * TCGen.eval a b TCGen.b = (c4607 a b) := tc_inv a b (p20019 a b)
theorem p20021 : (c5278 a b) * TCGen.eval a b TCGen.b = (c5284 a b) := rfl
theorem p20023 : (c5284 a b) * TCGen.eval a b TCGen.a = (c5285 a b) := rfl
theorem p20024 : (c5285 a b) * TCGen.eval a b TCGen.A = (c5284 a b) := tc_inv a b (p20023 a b)
theorem p20025 : (c5285 a b) * TCGen.eval a b TCGen.a = (c1174 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c124 a b)) (p956 a b)) (p7804 a b)) (p10449 a b)) (p19887 a b)) (p19889 a b)) (p20021 a b)) (p20023 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c124 a b)) (p1018 a b)) (p1113 a b)) (p19768 a b)) (p3456 a b)) rfl
theorem p20026 : (c1174 a b) * TCGen.eval a b TCGen.A = (c5285 a b) := tc_inv a b (p20025 a b)
theorem p20027 : (c5277 a b) * TCGen.eval a b TCGen.b = (c2271 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c124 a b)) (p956 a b)) (p7804 a b)) (p10449 a b)) (p12873 a b)) (p12874 a b)) (p19887 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c124 a b)) (p956 a b)) (p1090 a b)) (p7822 a b)) (p1370 a b)) (p1369 a b)) (p7830 a b)) (p7183 a b)) (p7181 a b)) (p7180 a b)) rfl
theorem p20028 : (c2271 a b) * TCGen.eval a b TCGen.B = (c5277 a b) := tc_inv a b (p20027 a b)
theorem p20029 : (c1041 a b) * TCGen.eval a b TCGen.B = (c5286 a b) := rfl
theorem p20030 : (c5286 a b) * TCGen.eval a b TCGen.b = (c1041 a b) := tc_inv a b (p20029 a b)
theorem p20031 : (c5286 a b) * TCGen.eval a b TCGen.A = (c5287 a b) := rfl
theorem p20032 : (c5287 a b) * TCGen.eval a b TCGen.a = (c5286 a b) := tc_inv a b (p20031 a b)
theorem p20033 : (c5286 a b) * TCGen.eval a b TCGen.a = (c5288 a b) := rfl
theorem p20034 : (c5288 a b) * TCGen.eval a b TCGen.A = (c5286 a b) := tc_inv a b (p20033 a b)
theorem p20035 : (c5288 a b) * TCGen.eval a b TCGen.B = (c5289 a b) := rfl
theorem p20036 : (c5289 a b) * TCGen.eval a b TCGen.b = (c5288 a b) := tc_inv a b (p20035 a b)
theorem p20037 : (c5289 a b) * TCGen.eval a b TCGen.A = (c5290 a b) := rfl
theorem p20038 : (c5290 a b) * TCGen.eval a b TCGen.a = (c5289 a b) := tc_inv a b (p20037 a b)
theorem p20039 : (c5290 a b) * TCGen.eval a b TCGen.a = (c2330 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c124 a b)) (p956 a b)) (p7804 a b)) (p3237 a b)) (p3092 a b)) (p3091 a b)) (p3093 a b)) (p20029 a b)) (p20031 a b)) (p20032 a b)) (p20033 a b)) (p20035 a b)) (p20037 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c124 a b)) (p956 a b)) (p958 a b)) (p7503 a b)) rfl
theorem p20040 : (c5289 a b) = (c2330 a b) := tc_col a b rfl (p20038 a b) (p20039 a b)
theorem p20041 : (c2330 a b) = (c5289 a b) := tc_sym (p20040 a b)
theorem p20042 : (c5289 a b) = (c2330 a b) := tc_sym (p20041 a b)
theorem p20043 : (c2330 a b) = (c5289 a b) := tc_sym (p20042 a b)
theorem p20044 : (c2330 a b) * TCGen.eval a b TCGen.A = (c5290 a b) := tc_cong a b (p20043 a b) (p20037 a b) rfl
theorem p20045 : (c5290 a b) * TCGen.eval a b TCGen.a = (c2330 a b) := tc_inv a b (p20044 a b)
theorem p20046 : (c2330 a b) = (c5289 a b) := tc_sym (p20042 a b)
theorem p20047 : (c2331 a b) = (c5288 a b) := tc_col a b (p20046 a b) (p7507 a b) (p20036 a b)
theorem p20048 : (c5288 a b) = (c2331 a b) := tc_sym (p20047 a b)
theorem p20049 : (c2331 a b) = (c5288 a b) := tc_sym (p20048 a b)
theorem p20050 : (c2331 a b) * TCGen.eval a b TCGen.A = (c5286 a b) := tc_cong a b (p20049 a b) (p20034 a b) rfl
theorem p20051 : (c5286 a b) * TCGen.eval a b TCGen.a = (c2331 a b) := tc_inv a b (p20050 a b)
theorem p20052 : (c2331 a b) * TCGen.eval a b TCGen.a = (c5291 a b) := rfl
theorem p20053 : (c5291 a b) * TCGen.eval a b TCGen.A = (c2331 a b) := tc_inv a b (p20052 a b)
theorem p20054 : (c5291 a b) * TCGen.eval a b TCGen.b = (c5292 a b) := rfl
theorem p20055 : (c5292 a b) * TCGen.eval a b TCGen.B = (c5291 a b) := tc_inv a b (p20054 a b)
theorem p20056 : (c5292 a b) * TCGen.eval a b TCGen.A = (c5293 a b) := rfl
theorem p20057 : (c5293 a b) * TCGen.eval a b TCGen.a = (c5292 a b) := tc_inv a b (p20056 a b)
theorem p20058 : (c5293 a b) * TCGen.eval a b TCGen.b = (c5294 a b) := rfl
theorem p20059 : (c5294 a b) * TCGen.eval a b TCGen.B = (c5293 a b) := tc_inv a b (p20058 a b)
theorem p20060 : (c5294 a b) * TCGen.eval a b TCGen.a = (c5295 a b) := rfl
theorem p20061 : (c5295 a b) * TCGen.eval a b TCGen.A = (c5294 a b) := tc_inv a b (p20060 a b)
theorem p20062 : (c5295 a b) * TCGen.eval a b TCGen.b = (c5296 a b) := rfl
theorem p20063 : (c5296 a b) * TCGen.eval a b TCGen.B = (c5295 a b) := tc_inv a b (p20062 a b)
theorem p20064 : (c5296 a b) * TCGen.eval a b TCGen.A = (c5297 a b) := rfl
theorem p20065 : (c5297 a b) * TCGen.eval a b TCGen.a = (c5296 a b) := tc_inv a b (p20064 a b)
theorem p20066 : (c5297 a b) * TCGen.eval a b TCGen.b = (c3319 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c124 a b)) (p956 a b)) (p958 a b)) (p7503 a b)) (p7507 a b)) (p20052 a b)) (p20054 a b)) (p20056 a b)) (p20058 a b)) (p20060 a b)) (p20062 a b)) (p20064 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c124 a b)) (p1018 a b)) (p1132 a b)) (p1140 a b)) (p10746 a b)) rfl
theorem p20067 : (c3319 a b) * TCGen.eval a b TCGen.B = (c5297 a b) := tc_inv a b (p20066 a b)
theorem p20068 : (c371 a b) * TCGen.eval a b TCGen.B = (c5298 a b) := rfl
theorem p20069 : (c5298 a b) * TCGen.eval a b TCGen.b = (c371 a b) := tc_inv a b (p20068 a b)
theorem p20070 : (c5298 a b) * TCGen.eval a b TCGen.B = (c5299 a b) := rfl
theorem p20071 : (c5299 a b) * TCGen.eval a b TCGen.b = (c5298 a b) := tc_inv a b (p20070 a b)
theorem p20072 : (c5299 a b) * TCGen.eval a b TCGen.a = (c5300 a b) := rfl
theorem p20073 : (c5300 a b) * TCGen.eval a b TCGen.A = (c5299 a b) := tc_inv a b (p20072 a b)
theorem p20074 : (c5300 a b) * TCGen.eval a b TCGen.B = (c2488 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c124 a b)) (p956 a b)) (p1090 a b)) (p6333 a b)) (p1277 a b)) (p960 a b)) (p962 a b)) (p20068 a b)) (p20070 a b)) (p20072 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c124 a b)) (p309 a b)) (p1089 a b)) (p1123 a b)) (p1113 a b)) (p8158 a b)) (p8156 a b)) rfl
theorem p20075 : (c2488 a b) * TCGen.eval a b TCGen.b = (c5300 a b) := tc_inv a b (p20074 a b)
theorem p20076 : (c3487 a b) * TCGen.eval a b TCGen.a = (c125 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p2583 a b)) (p2829 a b)) (p11238 a b)) (path_nil a b (c125 a b)) rfl
theorem p20077 : (c3487 a b) = (c904 a b) := tc_col_i a b (p20076 a b) (p2673 a b) rfl
theorem p20078 : (c904 a b) = (c3487 a b) := tc_sym (p20077 a b)
theorem p20079 : (c3487 a b) = (c904 a b) := tc_sym (p20078 a b)
theorem p20080 : (c904 a b) = (c3487 a b) := tc_sym (p20079 a b)
theorem p20081 : (c928 a b) = (c949 a b) := tc_col a b (p20080 a b) (p2776 a b) (p11239 a b)
theorem p20082 : (c949 a b) = (c928 a b) := tc_sym (p20081 a b)
theorem p20083 : (c904 a b) = (c3487 a b) := tc_sym (p20079 a b)
theorem p20084 : (c926 a b) = (c3488 a b) := tc_col a b (p20083 a b) (p2779 a b) (p11240 a b)
theorem p20085 : (c3488 a b) = (c926 a b) := tc_sym (p20084 a b)
theorem p20086 : (c928 a b) = (c949 a b) := tc_sym (p20082 a b)
theorem p20087 : (c969 a b) = (c885 a b) := tc_col a b (p20086 a b) (p2910 a b) (p2830 a b)
theorem p20088 : (c885 a b) = (c969 a b) := tc_sym (p20087 a b)
theorem p20089 : (c969 a b) = (c885 a b) := tc_sym (p20088 a b)
theorem p20090 : (c928 a b) = (c949 a b) := tc_sym (p20082 a b)
theorem p20091 : (c956 a b) = (c2072 a b) := tc_col a b (p20090 a b) (p2849 a b) (p6536 a b)
theorem p20092 : (c2072 a b) = (c956 a b) := tc_sym (p20091 a b)
theorem p20093 : (c926 a b) = (c3488 a b) := tc_sym (p20085 a b)
theorem p20094 : (c932 a b) = (c3489 a b) := tc_col a b (p20093 a b) (p2789 a b) (p11242 a b)
theorem p20095 : (c3489 a b) = (c932 a b) := tc_sym (p20094 a b)
theorem p20096 : (c885 a b) = (c969 a b) := tc_sym (p20089 a b)
theorem p20097 : (c885 a b) * TCGen.eval a b TCGen.a = (c928 a b) := tc_cong a b (p20096 a b) (p2909 a b) rfl
theorem p20098 : (c928 a b) * TCGen.eval a b TCGen.A = (c885 a b) := tc_inv a b (p20097 a b)
theorem p20099 : (c885 a b) = (c969 a b) := tc_sym (p20089 a b)
theorem p20100 : (c639 a b) = (c968 a b) := tc_col a b (p20099 a b) (p2661 a b) (p2908 a b)
theorem p20101 : (c968 a b) = (c639 a b) := tc_sym (p20100 a b)
theorem p20102 : (c956 a b) = (c2072 a b) := tc_sym (p20092 a b)
theorem p20103 : (c3362 a b) = (c1308 a b) := tc_col a b (p20102 a b) (p10880 a b) (p6538 a b)
theorem p20104 : (c1308 a b) = (c3362 a b) := tc_sym (p20103 a b)
theorem p20105 : (c3362 a b) = (c1308 a b) := tc_sym (p20104 a b)
theorem p20106 : (c956 a b) = (c2072 a b) := tc_sym (p20092 a b)
theorem p20107 : (c955 a b) = (c3407 a b) := tc_col a b (p20106 a b) (p2847 a b) (p11019 a b)
theorem p20108 : (c3407 a b) = (c955 a b) := tc_sym (p20107 a b)
theorem p20109 : (c932 a b) = (c3489 a b) := tc_sym (p20095 a b)
theorem p20110 : (c932 a b) * TCGen.eval a b TCGen.a = (c925 a b) := tc_cong a b (p20109 a b) (p11244 a b) rfl
theorem p20111 : (c925 a b) * TCGen.eval a b TCGen.A = (c932 a b) := tc_inv a b (p20110 a b)
theorem p20112 : (c639 a b) = (c968 a b) := tc_sym (p20101 a b)
theorem p20113 : (c2031 a b) = (c967 a b) := tc_col a b (p20112 a b) (p6440 a b) (p2906 a b)
theorem p20114 : (c967 a b) = (c2031 a b) := tc_sym (p20113 a b)
theorem p20115 : (c2031 a b) = (c967 a b) := tc_sym (p20114 a b)
theorem p20116 : (c1308 a b) = (c3362 a b) := tc_sym (p20105 a b)
theorem p20117 : (c1308 a b) * TCGen.eval a b TCGen.A = (c956 a b) := tc_cong a b (p20116 a b) (p10881 a b) rfl
theorem p20118 : (c956 a b) * TCGen.eval a b TCGen.a = (c1308 a b) := tc_inv a b (p20117 a b)
theorem p20119 : (c1308 a b) = (c3362 a b) := tc_sym (p20105 a b)
theorem p20120 : (c3393 a b) = (c3363 a b) := tc_col a b (p20119 a b) (p10982 a b) (p10882 a b)
theorem p20121 : (c3363 a b) = (c3393 a b) := tc_sym (p20120 a b)
theorem p20122 : (c3393 a b) = (c3363 a b) := tc_sym (p20121 a b)
theorem p20123 : (c955 a b) = (c3407 a b) := tc_sym (p20108 a b)
theorem p20124 : (c3438 a b) = (c3406 a b) := tc_col a b (p20123 a b) (p11092 a b) (p11017 a b)
theorem p20125 : (c3406 a b) = (c3438 a b) := tc_sym (p20124 a b)
theorem p20126 : (c3438 a b) = (c3406 a b) := tc_sym (p20125 a b)
theorem p20127 : (c967 a b) = (c2031 a b) := tc_sym (p20115 a b)
theorem p20128 : (c967 a b) * TCGen.eval a b TCGen.a = (c639 a b) := tc_cong a b (p20127 a b) (p6439 a b) rfl
theorem p20129 : (c639 a b) * TCGen.eval a b TCGen.A = (c967 a b) := tc_inv a b (p20128 a b)
theorem p20130 : (c967 a b) = (c2031 a b) := tc_sym (p20115 a b)
theorem p20131 : (c950 a b) = (c2041 a b) := tc_col a b (p20130 a b) (p6251 a b) (p6465 a b)
theorem p20132 : (c2041 a b) = (c950 a b) := tc_sym (p20131 a b)
theorem p20133 : (c967 a b) = (c2031 a b) := tc_sym (p20115 a b)
theorem p20134 : (c1890 a b) = (c2030 a b) := tc_col a b (p20133 a b) (p17739 a b) (p6438 a b)
theorem p20135 : (c2030 a b) = (c1890 a b) := tc_sym (p20134 a b)
theorem p20139 : (c3363 a b) = (c3393 a b) := tc_sym (p20122 a b)
theorem p20140 : (c3363 a b) * TCGen.eval a b TCGen.A = (c1203 a b) := tc_cong a b (p20139 a b) (p10980 a b) rfl
theorem p20141 : (c1203 a b) * TCGen.eval a b TCGen.a = (c3363 a b) := tc_inv a b (p20140 a b)
theorem p20142 : (c3363 a b) = (c3393 a b) := tc_sym (p20122 a b)
theorem p20143 : (c3363 a b) * TCGen.eval a b TCGen.b = (c1308 a b) := tc_cong a b (p20142 a b) (p10981 a b) rfl
theorem p20144 : (c1308 a b) * TCGen.eval a b TCGen.B = (c3363 a b) := tc_inv a b (p20143 a b)
theorem p20145 : (c3363 a b) = (c3393 a b) := tc_sym (p20122 a b)
theorem p20146 : (c3363 a b) * TCGen.eval a b TCGen.B = (c3448 a b) := tc_cong a b (p20145 a b) (p11113 a b) rfl
theorem p20147 : (c3448 a b) * TCGen.eval a b TCGen.b = (c3363 a b) := tc_inv a b (p20146 a b)
theorem p20148 : (c3406 a b) = (c3438 a b) := tc_sym (p20126 a b)
theorem p20149 : (c3406 a b) * TCGen.eval a b TCGen.a = (c3463 a b) := tc_cong a b (p20148 a b) (p11173 a b) rfl
theorem p20150 : (c3463 a b) * TCGen.eval a b TCGen.A = (c3406 a b) := tc_inv a b (p20149 a b)
theorem p20151 : (c3406 a b) = (c3438 a b) := tc_sym (p20126 a b)
theorem p20152 : (c3405 a b) = (c3437 a b) := tc_col a b (p20151 a b) (p11015 a b) (p11090 a b)
theorem p20153 : (c3437 a b) = (c3405 a b) := tc_sym (p20152 a b)
theorem p20154 : (c3406 a b) = (c3438 a b) := tc_sym (p20126 a b)
theorem p20155 : (c3406 a b) * TCGen.eval a b TCGen.b = (c955 a b) := tc_cong a b (p20154 a b) (p11091 a b) rfl
theorem p20156 : (c955 a b) * TCGen.eval a b TCGen.B = (c3406 a b) := tc_inv a b (p20155 a b)
theorem p20157 : (c950 a b) = (c2041 a b) := tc_sym (p20132 a b)
theorem p20158 : (c2065 a b) = (c2040 a b) := tc_col a b (p20157 a b) (p6521 a b) (p6463 a b)
theorem p20159 : (c2040 a b) = (c2065 a b) := tc_sym (p20158 a b)
theorem p20160 : (c2065 a b) = (c2040 a b) := tc_sym (p20159 a b)
theorem p20161 : (c1890 a b) = (c2030 a b) := tc_sym (p20135 a b)
theorem p20162 : (c1890 a b) * TCGen.eval a b TCGen.A = (c1840 a b) := tc_cong a b (p20161 a b) (p17702 a b) rfl
theorem p20163 : (c1840 a b) * TCGen.eval a b TCGen.a = (c1890 a b) := tc_inv a b (p20162 a b)
theorem p20164 : (c3405 a b) = (c3437 a b) := tc_sym (p20153 a b)
theorem p20165 : (c3405 a b) * TCGen.eval a b TCGen.B = (c3436 a b) := tc_cong a b (p20164 a b) (p11088 a b) rfl
theorem p20166 : (c3436 a b) * TCGen.eval a b TCGen.b = (c3405 a b) := tc_inv a b (p20165 a b)
theorem p20167 : (c2040 a b) = (c2065 a b) := tc_sym (p20160 a b)
theorem p20168 : (c2040 a b) * TCGen.eval a b TCGen.a = (c2037 a b) := tc_cong a b (p20167 a b) (p13774 a b) rfl
theorem p20169 : (c2037 a b) * TCGen.eval a b TCGen.A = (c2040 a b) := tc_inv a b (p20168 a b)
theorem p20170 : (c2040 a b) = (c2065 a b) := tc_sym (p20160 a b)
theorem p20171 : (c2039 a b) = (c2064 a b) := tc_col a b (p20170 a b) (p6461 a b) (p6519 a b)
theorem p20172 : (c2064 a b) = (c2039 a b) := tc_sym (p20171 a b)
theorem p20173 : (c2040 a b) = (c2065 a b) := tc_sym (p20160 a b)
theorem p20174 : (c2040 a b) * TCGen.eval a b TCGen.b = (c950 a b) := tc_cong a b (p20173 a b) (p6520 a b) rfl
theorem p20175 : (c950 a b) * TCGen.eval a b TCGen.B = (c2040 a b) := tc_inv a b (p20174 a b)
theorem p20176 : (c2040 a b) = (c2065 a b) := tc_sym (p20160 a b)
theorem p20177 : (c2040 a b) * TCGen.eval a b TCGen.B = (c4764 a b) := tc_cong a b (p20176 a b) (p16357 a b) rfl
theorem p20178 : (c4764 a b) * TCGen.eval a b TCGen.b = (c2040 a b) := tc_inv a b (p20177 a b)
theorem p20179 : (c2039 a b) = (c2064 a b) := tc_sym (p20172 a b)
theorem p20180 : (c2039 a b) * TCGen.eval a b TCGen.B = (c2063 a b) := tc_cong a b (p20179 a b) (p6517 a b) rfl
theorem p20181 : (c2063 a b) * TCGen.eval a b TCGen.b = (c2039 a b) := tc_inv a b (p20180 a b)
theorem p20182 : (c887 a b) * TCGen.eval a b TCGen.B = (c1181 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p2583 a b)) (p2585 a b)) (p2587 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p313 a b)) (p2675 a b)) (p2898 a b)) (p3475 a b)) rfl
theorem p20183 : (c1181 a b) * TCGen.eval a b TCGen.b = (c887 a b) := tc_inv a b (p20182 a b)
theorem p20184 : (c1057 a b) * TCGen.eval a b TCGen.a = (c5301 a b) := rfl
theorem p20185 : (c5301 a b) * TCGen.eval a b TCGen.A = (c1057 a b) := tc_inv a b (p20184 a b)
theorem p20186 : (c5301 a b) * TCGen.eval a b TCGen.a = (c5302 a b) := rfl
theorem p20188 : (c5302 a b) * TCGen.eval a b TCGen.B = (c5303 a b) := rfl
theorem p20190 : (c5303 a b) * TCGen.eval a b TCGen.a = (c5304 a b) := rfl
theorem p20191 : (c5304 a b) * TCGen.eval a b TCGen.A = (c5303 a b) := tc_inv a b (p20190 a b)
theorem p20192 : (c5304 a b) * TCGen.eval a b TCGen.a = (c991 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p2583 a b)) (p20097 a b)) (p3134 a b)) (p20184 a b)) (p20186 a b)) (p20188 a b)) (p20190 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p313 a b)) (p2675 a b)) (p2938 a b)) (p2970 a b)) rfl
theorem p20193 : (c991 a b) * TCGen.eval a b TCGen.A = (c5304 a b) := tc_inv a b (p20192 a b)
theorem p20194 : (c638 a b) * TCGen.eval a b TCGen.a = (c5305 a b) := rfl
theorem p20195 : (c5305 a b) * TCGen.eval a b TCGen.A = (c638 a b) := tc_inv a b (p20194 a b)
theorem p20196 : (c5305 a b) * TCGen.eval a b TCGen.b = (c5306 a b) := rfl
theorem p20197 : (c5306 a b) * TCGen.eval a b TCGen.B = (c5305 a b) := tc_inv a b (p20196 a b)
theorem p20198 : (c5306 a b) * TCGen.eval a b TCGen.b = (c4641 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p2583 a b)) (p2661 a b)) (p1919 a b)) (p20194 a b)) (p20196 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p312 a b)) (p32 a b)) (p2657 a b)) (p2659 a b)) (p3046 a b)) (p16036 a b)) rfl
theorem p20199 : (c4641 a b) * TCGen.eval a b TCGen.B = (c5306 a b) := tc_inv a b (p20198 a b)
theorem p20200 : (c5305 a b) * TCGen.eval a b TCGen.B = (c5307 a b) := rfl
theorem p20201 : (c5307 a b) * TCGen.eval a b TCGen.b = (c5305 a b) := tc_inv a b (p20200 a b)
theorem p20202 : (c5307 a b) * TCGen.eval a b TCGen.B = (c4646 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p2583 a b)) (p2585 a b)) (p6411 a b)) (p20194 a b)) (p20200 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p313 a b)) (p2689 a b)) (p2657 a b)) (p3042 a b)) (p3040 a b)) (p16058 a b)) rfl
theorem p20203 : (c4646 a b) * TCGen.eval a b TCGen.b = (c5307 a b) := tc_inv a b (p20202 a b)
theorem p20204 : (c1104 a b) * TCGen.eval a b TCGen.a = (c126 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p2583 a b)) (p20097 a b)) (p2777 a b)) (p2805 a b)) (p2807 a b)) (p18636 a b)) (p18646 a b)) (p5852 a b)) (p5605 a b)) (p17916 a b)) (p17887 a b)) (p2718 a b)) (p3273 a b)) (p3275 a b)) (path_step a b (path_nil a b (c125 a b)) (p313 a b)) rfl
theorem p20205 : (c1104 a b) = (c905 a b) := tc_col_i a b (p20204 a b) (p2675 a b) rfl
theorem p20206 : (c905 a b) = (c1104 a b) := tc_sym (p20205 a b)
theorem p20207 : (c1104 a b) = (c905 a b) := tc_sym (p20206 a b)
theorem p20208 : (c905 a b) = (c1104 a b) := tc_sym (p20207 a b)
theorem p20209 : (c981 a b) = (c1103 a b) := tc_col a b (p20208 a b) (p2938 a b) (p3276 a b)
theorem p20210 : (c1103 a b) = (c981 a b) := tc_sym (p20209 a b)
theorem p20211 : (c905 a b) = (c1104 a b) := tc_sym (p20207 a b)
theorem p20212 : (c960 a b) = (c1105 a b) := tc_col a b (p20211 a b) (p2888 a b) (p3277 a b)
theorem p20213 : (c1105 a b) = (c960 a b) := tc_sym (p20212 a b)
theorem p20214 : (c981 a b) = (c1103 a b) := tc_sym (p20210 a b)
theorem p20215 : (c1046 a b) = (c906 a b) := tc_col a b (p20214 a b) (p3106 a b) (p3274 a b)
theorem p20216 : (c906 a b) = (c1046 a b) := tc_sym (p20215 a b)
theorem p20217 : (c1046 a b) = (c906 a b) := tc_sym (p20216 a b)
theorem p20218 : (c981 a b) = (c1103 a b) := tc_sym (p20210 a b)
theorem p20219 : (c991 a b) = (c2082 a b) := tc_col a b (p20218 a b) (p2970 a b) (p6562 a b)
theorem p20220 : (c2082 a b) = (c991 a b) := tc_sym (p20219 a b)
theorem p20221 : (c981 a b) = (c1103 a b) := tc_sym (p20210 a b)
theorem p20222 : (c980 a b) = (c2088 a b) := tc_col a b (p20221 a b) (p2936 a b) (p6576 a b)
theorem p20223 : (c2088 a b) = (c980 a b) := tc_sym (p20222 a b)
theorem p20224 : (c960 a b) = (c1105 a b) := tc_sym (p20213 a b)
theorem p20225 : (c1094 a b) = (c1106 a b) := tc_col a b (p20224 a b) (p3230 a b) (p3279 a b)
theorem p20226 : (c1106 a b) = (c1094 a b) := tc_sym (p20225 a b)
theorem p20227 : (c906 a b) = (c1046 a b) := tc_sym (p20217 a b)
theorem p20228 : (c906 a b) * TCGen.eval a b TCGen.a = (c981 a b) := tc_cong a b (p20227 a b) (p3105 a b) rfl
theorem p20229 : (c981 a b) * TCGen.eval a b TCGen.A = (c906 a b) := tc_inv a b (p20228 a b)
theorem p20230 : (c906 a b) = (c1046 a b) := tc_sym (p20217 a b)
theorem p20231 : (c909 a b) = (c1045 a b) := tc_col a b (p20230 a b) (p2723 a b) (p3104 a b)
theorem p20232 : (c1045 a b) = (c909 a b) := tc_sym (p20231 a b)
theorem p20233 : (c991 a b) = (c2082 a b) := tc_sym (p20220 a b)
theorem p20234 : (c991 a b) * TCGen.eval a b TCGen.a = (c5143 a b) := tc_cong a b (p20233 a b) (p18138 a b) rfl
theorem p20235 : (c5143 a b) * TCGen.eval a b TCGen.A = (c991 a b) := tc_inv a b (p20234 a b)
theorem p20236 : (c991 a b) = (c2082 a b) := tc_sym (p20220 a b)
theorem p20237 : (c990 a b) = (c2083 a b) := tc_col a b (p20236 a b) (p2968 a b) (p6564 a b)
theorem p20238 : (c2083 a b) = (c990 a b) := tc_sym (p20237 a b)
theorem p20239 : (c980 a b) = (c2088 a b) := tc_sym (p20223 a b)
theorem p20240 : (c979 a b) = (c2089 a b) := tc_col a b (p20239 a b) (p2934 a b) (p6578 a b)
theorem p20241 : (c2089 a b) = (c979 a b) := tc_sym (p20240 a b)
theorem p20242 : (c1094 a b) = (c1106 a b) := tc_sym (p20226 a b)
theorem p20243 : (c1094 a b) * TCGen.eval a b TCGen.a = (c1107 a b) := tc_cong a b (p20242 a b) (p3281 a b) rfl
theorem p20244 : (c1107 a b) * TCGen.eval a b TCGen.A = (c1094 a b) := tc_inv a b (p20243 a b)
theorem p20245 : (c909 a b) = (c1045 a b) := tc_sym (p20232 a b)
theorem p20246 : (c1082 a b) = (c1044 a b) := tc_col a b (p20245 a b) (p3203 a b) (p3102 a b)
theorem p20247 : (c1044 a b) = (c1082 a b) := tc_sym (p20246 a b)
theorem p20248 : (c1082 a b) = (c1044 a b) := tc_sym (p20247 a b)
theorem p20249 : (c990 a b) = (c2083 a b) := tc_sym (p20238 a b)
theorem p20250 : (c990 a b) * TCGen.eval a b TCGen.a = (c2084 a b) := tc_cong a b (p20249 a b) (p6566 a b) rfl
theorem p20251 : (c2084 a b) * TCGen.eval a b TCGen.A = (c990 a b) := tc_inv a b (p20250 a b)
theorem p20252 : (c979 a b) = (c2089 a b) := tc_sym (p20241 a b)
theorem p20253 : (c979 a b) * TCGen.eval a b TCGen.a = (c2090 a b) := tc_cong a b (p20252 a b) (p6580 a b) rfl
theorem p20254 : (c2090 a b) * TCGen.eval a b TCGen.A = (c979 a b) := tc_inv a b (p20253 a b)
theorem p20255 : (c1044 a b) = (c1082 a b) := tc_sym (p20248 a b)
theorem p20256 : (c1044 a b) * TCGen.eval a b TCGen.a = (c909 a b) := tc_cong a b (p20255 a b) (p3202 a b) rfl
theorem p20257 : (c909 a b) * TCGen.eval a b TCGen.A = (c1044 a b) := tc_inv a b (p20256 a b)
theorem p20258 : (c1044 a b) = (c1082 a b) := tc_sym (p20248 a b)
theorem p20259 : (c1043 a b) = (c3943 a b) := tc_col a b (p20258 a b) (p3100 a b) (p13027 a b)
theorem p20260 : (c3943 a b) = (c1043 a b) := tc_sym (p20259 a b)
theorem p20261 : (c1044 a b) = (c1082 a b) := tc_sym (p20248 a b)
theorem p20262 : (c1044 a b) * TCGen.eval a b TCGen.b = (c3910 a b) := tc_cong a b (p20261 a b) (p13030 a b) rfl
theorem p20263 : (c3910 a b) * TCGen.eval a b TCGen.B = (c1044 a b) := tc_inv a b (p20262 a b)
theorem p20264 : (c1044 a b) = (c1082 a b) := tc_sym (p20248 a b)
theorem p20265 : (c1044 a b) * TCGen.eval a b TCGen.B = (c1081 a b) := tc_cong a b (p20264 a b) (p3201 a b) rfl
theorem p20266 : (c1081 a b) * TCGen.eval a b TCGen.b = (c1044 a b) := tc_inv a b (p20265 a b)
theorem p20267 : (c1043 a b) = (c3943 a b) := tc_sym (p20260 a b)
theorem p20268 : (c1043 a b) * TCGen.eval a b TCGen.B = (c4695 a b) := tc_cong a b (p20267 a b) (p16178 a b) rfl
theorem p20269 : (c4695 a b) * TCGen.eval a b TCGen.b = (c1043 a b) := tc_inv a b (p20268 a b)
theorem p20270 : (c1307 a b) * TCGen.eval a b TCGen.a = (c5308 a b) := rfl
theorem p20271 : (c5308 a b) * TCGen.eval a b TCGen.A = (c1307 a b) := tc_inv a b (p20270 a b)
theorem p20272 : (c5308 a b) * TCGen.eval a b TCGen.b = (c5309 a b) := rfl
theorem p20273 : (c5309 a b) * TCGen.eval a b TCGen.B = (c5308 a b) := tc_inv a b (p20272 a b)
theorem p20274 : (c5309 a b) * TCGen.eval a b TCGen.A = (c5310 a b) := rfl
theorem p20275 : (c5310 a b) * TCGen.eval a b TCGen.a = (c5309 a b) := tc_inv a b (p20274 a b)
theorem p20276 : (c5310 a b) * TCGen.eval a b TCGen.a = (c1012 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p2583 a b)) (p20097 a b)) (p2849 a b)) (p2847 a b)) (p2846 a b)) (p20118 a b)) (p3908 a b)) (p3906 a b)) (p3905 a b)) (p20270 a b)) (p20272 a b)) (p20274 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p2583 a b)) (p2585 a b)) (p3018 a b)) rfl
theorem p20277 : (c5309 a b) = (c1012 a b) := tc_col a b rfl (p20275 a b) (p20276 a b)
theorem p20278 : (c1012 a b) = (c5309 a b) := tc_sym (p20277 a b)
theorem p20279 : (c5309 a b) = (c1012 a b) := tc_sym (p20278 a b)
theorem p20280 : (c1012 a b) = (c5309 a b) := tc_sym (p20279 a b)
theorem p20281 : (c1012 a b) * TCGen.eval a b TCGen.A = (c5310 a b) := tc_cong a b (p20280 a b) (p20274 a b) rfl
theorem p20282 : (c5310 a b) * TCGen.eval a b TCGen.a = (c1012 a b) := tc_inv a b (p20281 a b)
theorem p20283 : (c1012 a b) = (c5309 a b) := tc_sym (p20279 a b)
theorem p20284 : (c1012 a b) * TCGen.eval a b TCGen.B = (c5308 a b) := tc_cong a b (p20283 a b) (p20273 a b) rfl
theorem p20285 : (c5308 a b) * TCGen.eval a b TCGen.b = (c1012 a b) := tc_inv a b (p20284 a b)
theorem p20286 : (c1069 a b) * TCGen.eval a b TCGen.a = (c5311 a b) := rfl
theorem p20287 : (c5311 a b) * TCGen.eval a b TCGen.A = (c1069 a b) := tc_inv a b (p20286 a b)
theorem p20288 : (c5311 a b) * TCGen.eval a b TCGen.a = (c5312 a b) := rfl
theorem p20290 : (c5312 a b) * TCGen.eval a b TCGen.b = (c5313 a b) := rfl
theorem p20292 : (c5313 a b) * TCGen.eval a b TCGen.b = (c5314 a b) := rfl
theorem p20294 : (c5314 a b) * TCGen.eval a b TCGen.a = (c1099 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p2583 a b)) (p20097 a b)) (p2849 a b)) (p3173 a b)) (p20286 a b)) (p20288 a b)) (p20290 a b)) (p20292 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p312 a b)) (p32 a b)) (p2657 a b)) (p1077 a b)) (p2841 a b)) (p3256 a b)) (p3246 a b)) rfl
theorem p20295 : (c1099 a b) * TCGen.eval a b TCGen.A = (c5314 a b) := tc_inv a b (p20294 a b)
theorem p20296 : (c1057 a b) * TCGen.eval a b TCGen.A = (c5315 a b) := rfl
theorem p20297 : (c5315 a b) * TCGen.eval a b TCGen.a = (c1057 a b) := tc_inv a b (p20296 a b)
theorem p20298 : (c5301 a b) * TCGen.eval a b TCGen.B = (c5316 a b) := rfl
theorem p20299 : (c5316 a b) * TCGen.eval a b TCGen.b = (c5301 a b) := tc_inv a b (p20298 a b)
theorem p20300 : (c5316 a b) * TCGen.eval a b TCGen.A = (c5317 a b) := rfl
theorem p20301 : (c5317 a b) * TCGen.eval a b TCGen.a = (c5316 a b) := tc_inv a b (p20300 a b)
theorem p20302 : (c5316 a b) * TCGen.eval a b TCGen.a = (c5318 a b) := rfl
theorem p20303 : (c5318 a b) * TCGen.eval a b TCGen.A = (c5316 a b) := tc_inv a b (p20302 a b)
theorem p20304 : (c5318 a b) * TCGen.eval a b TCGen.B = (c967 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p2583 a b)) (p20097 a b)) (p3134 a b)) (p20296 a b)) (p20297 a b)) (p20184 a b)) (p20298 a b)) (p20300 a b)) (p20301 a b)) (p20302 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p2583 a b)) (p2661 a b)) (p20129 a b)) (p6251 a b)) (p6250 a b)) rfl
theorem p20305 : (c967 a b) * TCGen.eval a b TCGen.b = (c5318 a b) := tc_inv a b (p20304 a b)
theorem p20306 : (c1056 a b) * TCGen.eval a b TCGen.a = (c5319 a b) := rfl
theorem p20307 : (c5319 a b) * TCGen.eval a b TCGen.A = (c1056 a b) := tc_inv a b (p20306 a b)
theorem p20308 : (c5319 a b) * TCGen.eval a b TCGen.a = (c5320 a b) := rfl
theorem p20310 : (c5320 a b) * TCGen.eval a b TCGen.B = (c5321 a b) := rfl
theorem p20312 : (c5321 a b) * TCGen.eval a b TCGen.B = (c5314 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p2583 a b)) (p20097 a b)) (p3134 a b)) (p3132 a b)) (p20306 a b)) (p20308 a b)) (p20310 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p313 a b)) (p2689 a b)) (p2657 a b)) (p1077 a b)) (p974 a b)) (p3117 a b)) (p3246 a b)) (p20295 a b)) rfl
theorem p20313 : (c5314 a b) * TCGen.eval a b TCGen.b = (c5321 a b) := tc_inv a b (p20312 a b)
theorem p20314 : (c2035 a b) * TCGen.eval a b TCGen.b = (c5322 a b) := rfl
theorem p20315 : (c5322 a b) * TCGen.eval a b TCGen.B = (c2035 a b) := tc_inv a b (p20314 a b)
theorem p20316 : (c5322 a b) * TCGen.eval a b TCGen.a = (c5323 a b) := rfl
theorem p20318 : (c5323 a b) * TCGen.eval a b TCGen.B = (c5324 a b) := rfl
theorem p20320 : (c5324 a b) * TCGen.eval a b TCGen.a = (c5325 a b) := rfl
theorem p20322 : (c5325 a b) * TCGen.eval a b TCGen.b = (c4552 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p2583 a b)) (p2661 a b)) (p1920 a b)) (p397 a b)) (p6449 a b)) (p20314 a b)) (p20316 a b)) (p20318 a b)) (p20320 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p313 a b)) (p2675 a b)) (p2888 a b)) (p3060 a b)) (p15556 a b)) (p15498 a b)) rfl
theorem p20323 : (c4552 a b) * TCGen.eval a b TCGen.B = (c5325 a b) := tc_inv a b (p20322 a b)
theorem p20324 : (c5318 a b) * TCGen.eval a b TCGen.a = (c5326 a b) := rfl
theorem p20325 : (c5326 a b) * TCGen.eval a b TCGen.A = (c5318 a b) := tc_inv a b (p20324 a b)
theorem p20326 : (c5326 a b) * TCGen.eval a b TCGen.b = (c5327 a b) := rfl
theorem p20327 : (c5327 a b) * TCGen.eval a b TCGen.B = (c5326 a b) := tc_inv a b (p20326 a b)
theorem p20328 : (c5327 a b) * TCGen.eval a b TCGen.A = (c5328 a b) := rfl
theorem p20329 : (c5328 a b) * TCGen.eval a b TCGen.a = (c5327 a b) := tc_inv a b (p20328 a b)
theorem p20330 : (c5328 a b) * TCGen.eval a b TCGen.b = (c5329 a b) := rfl
theorem p20332 : (c5329 a b) * TCGen.eval a b TCGen.a = (c5330 a b) := rfl
theorem p20333 : (c5330 a b) * TCGen.eval a b TCGen.A = (c5329 a b) := tc_inv a b (p20332 a b)
theorem p20334 : (c5330 a b) * TCGen.eval a b TCGen.b = (c2078 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p2583 a b)) (p2661 a b)) (p20129 a b)) (p20305 a b)) (p20324 a b)) (p20326 a b)) (p20328 a b)) (p20330 a b)) (p20332 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p312 a b)) (p2640 a b)) (p364 a b)) (p362 a b)) (p2920 a b)) (p8787 a b)) rfl
theorem p20335 : (c2078 a b) * TCGen.eval a b TCGen.B = (c5330 a b) := tc_inv a b (p20334 a b)
theorem p20336 : (c4672 a b) * TCGen.eval a b TCGen.a = (c909 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p2583 a b)) (p2661 a b)) (p20129 a b)) (p17739 a b)) (p5884 a b)) (p5903 a b)) (p5141 a b)) (p5137 a b)) (p4956 a b)) (p5057 a b)) (p16126 a b)) (p16124 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p313 a b)) (p2715 a b)) (p2723 a b)) rfl
theorem p20337 : (c4672 a b) = (c1044 a b) := tc_col_i a b (p20336 a b) (p20257 a b) rfl
theorem p20338 : (c1044 a b) = (c4672 a b) := tc_sym (p20337 a b)
theorem p20339 : (c4672 a b) = (c1044 a b) := tc_sym (p20338 a b)
theorem p20340 : (c1044 a b) = (c4672 a b) := tc_sym (p20339 a b)
theorem p20341 : (c1043 a b) = (c4671 a b) := tc_col a b (p20340 a b) (p3100 a b) (p16122 a b)
theorem p20342 : (c4671 a b) = (c1043 a b) := tc_sym (p20341 a b)
theorem p20343 : (c1044 a b) = (c4672 a b) := tc_sym (p20339 a b)
theorem p20344 : (c3910 a b) = (c4673 a b) := tc_col a b (p20343 a b) (p20262 a b) (p16123 a b)
theorem p20345 : (c4673 a b) = (c3910 a b) := tc_sym (p20344 a b)
theorem p20346 : (c1043 a b) = (c4671 a b) := tc_sym (p20342 a b)
theorem p20347 : (c1042 a b) = (c3956 a b) := tc_col a b (p20346 a b) (p3098 a b) (p18708 a b)
theorem p20348 : (c3956 a b) = (c1042 a b) := tc_sym (p20347 a b)
theorem p20349 : (c3910 a b) = (c4673 a b) := tc_sym (p20345 a b)
theorem p20350 : (c3911 a b) = (c1635 a b) := tc_col a b (p20349 a b) (p12901 a b) (p16125 a b)
theorem p20351 : (c1635 a b) = (c3911 a b) := tc_sym (p20350 a b)
theorem p20352 : (c3911 a b) = (c1635 a b) := tc_sym (p20351 a b)
theorem p20353 : (c1042 a b) = (c3956 a b) := tc_sym (p20348 a b)
theorem p20354 : (c1042 a b) * TCGen.eval a b TCGen.A = (c909 a b) := tc_cong a b (p20353 a b) (p13061 a b) rfl
theorem p20355 : (c909 a b) * TCGen.eval a b TCGen.a = (c1042 a b) := tc_inv a b (p20354 a b)
theorem p20356 : (c1042 a b) = (c3956 a b) := tc_sym (p20348 a b)
theorem p20357 : (c1042 a b) * TCGen.eval a b TCGen.b = (c3957 a b) := tc_cong a b (p20356 a b) (p13062 a b) rfl
theorem p20358 : (c3957 a b) * TCGen.eval a b TCGen.B = (c1042 a b) := tc_inv a b (p20357 a b)
theorem p20359 : (c1635 a b) = (c3911 a b) := tc_sym (p20352 a b)
theorem p20360 : (c1636 a b) = (c3984 a b) := tc_col a b (p20359 a b) (p5059 a b) (p13156 a b)
theorem p20361 : (c3984 a b) = (c1636 a b) := tc_sym (p20360 a b)
theorem p20362 : (c1635 a b) = (c3911 a b) := tc_sym (p20352 a b)
theorem p20363 : (c1635 a b) * TCGen.eval a b TCGen.A = (c3910 a b) := tc_cong a b (p20362 a b) (p12902 a b) rfl
theorem p20364 : (c3910 a b) * TCGen.eval a b TCGen.a = (c1635 a b) := tc_inv a b (p20363 a b)
theorem p20365 : (c1635 a b) = (c3911 a b) := tc_sym (p20352 a b)
theorem p20366 : (c1596 a b) = (c1727 a b) := tc_col a b (p20365 a b) (p5058 a b) (p12903 a b)
theorem p20367 : (c1727 a b) = (c1596 a b) := tc_sym (p20366 a b)
theorem p20368 : (c1636 a b) = (c3984 a b) := tc_sym (p20361 a b)
theorem p20369 : (c4013 a b) = (c3985 a b) := tc_col a b (p20368 a b) (p13250 a b) (p13158 a b)
theorem p20370 : (c3985 a b) = (c4013 a b) := tc_sym (p20369 a b)
theorem p20371 : (c4013 a b) = (c3985 a b) := tc_sym (p20370 a b)
theorem p20372 : (c1596 a b) = (c1727 a b) := tc_sym (p20367 a b)
theorem p20373 : (c1597 a b) = (c1654 a b) := tc_col a b (p20372 a b) (p4958 a b) (p5368 a b)
theorem p20374 : (c1654 a b) = (c1597 a b) := tc_sym (p20373 a b)
theorem p20375 : (c1596 a b) = (c1727 a b) := tc_sym (p20367 a b)
theorem p20376 : (c945 a b) = (c1783 a b) := tc_col a b (p20375 a b) (p4957 a b) (p5530 a b)
theorem p20377 : (c1783 a b) = (c945 a b) := tc_sym (p20376 a b)
theorem p20378 : (c1596 a b) = (c1727 a b) := tc_sym (p20367 a b)
theorem p20379 : (c4743 a b) = (c3567 a b) := tc_col a b (p20378 a b) (p16308 a b) (p11524 a b)
theorem p20380 : (c3567 a b) = (c4743 a b) := tc_sym (p20379 a b)
theorem p20381 : (c4743 a b) = (c3567 a b) := tc_sym (p20380 a b)
theorem p20385 : (c3985 a b) = (c4013 a b) := tc_sym (p20371 a b)
theorem p20386 : (c3985 a b) * TCGen.eval a b TCGen.A = (c3988 a b) := tc_cong a b (p20385 a b) (p14141 a b) rfl
theorem p20387 : (c3988 a b) * TCGen.eval a b TCGen.a = (c3985 a b) := tc_inv a b (p20386 a b)
theorem p20388 : (c3985 a b) = (c4013 a b) := tc_sym (p20371 a b)
theorem p20389 : (c3985 a b) * TCGen.eval a b TCGen.b = (c1636 a b) := tc_cong a b (p20388 a b) (p13249 a b) rfl
theorem p20391 : (c3985 a b) = (c4013 a b) := tc_sym (p20371 a b)
theorem p20392 : (c3985 a b) * TCGen.eval a b TCGen.B = (c4713 a b) := tc_cong a b (p20391 a b) (p16221 a b) rfl
theorem p20394 : (c1597 a b) = (c1654 a b) := tc_sym (p20374 a b)
theorem p20395 : (c1597 a b) * TCGen.eval a b TCGen.a = (c323 a b) := tc_cong a b (p20394 a b) (p5135 a b) rfl
theorem p20396 : (c323 a b) * TCGen.eval a b TCGen.A = (c1597 a b) := tc_inv a b (p20395 a b)
theorem p20397 : (c1597 a b) = (c1654 a b) := tc_sym (p20374 a b)
theorem p20398 : (c1598 a b) = (c1725 a b) := tc_col a b (p20397 a b) (p4960 a b) (p5370 a b)
theorem p20399 : (c1725 a b) = (c1598 a b) := tc_sym (p20398 a b)
theorem p20400 : (c1597 a b) = (c1654 a b) := tc_sym (p20374 a b)
theorem p20401 : (c1597 a b) * TCGen.eval a b TCGen.B = (c1743 a b) := tc_cong a b (p20400 a b) (p5406 a b) rfl
theorem p20402 : (c1743 a b) * TCGen.eval a b TCGen.b = (c1597 a b) := tc_inv a b (p20401 a b)
theorem p20403 : (c945 a b) = (c1783 a b) := tc_sym (p20377 a b)
theorem p20404 : (c1655 a b) = (c1782 a b) := tc_col a b (p20403 a b) (p5136 a b) (p5528 a b)
theorem p20405 : (c1782 a b) = (c1655 a b) := tc_sym (p20404 a b)
theorem p20406 : (c3567 a b) = (c4743 a b) := tc_sym (p20381 a b)
theorem p20407 : (c3567 a b) * TCGen.eval a b TCGen.A = (c4742 a b) := tc_cong a b (p20406 a b) (p16306 a b) rfl
theorem p20408 : (c4742 a b) * TCGen.eval a b TCGen.a = (c3567 a b) := tc_inv a b (p20407 a b)
theorem p20409 : (c3567 a b) = (c4743 a b) := tc_sym (p20381 a b)
theorem p20410 : (c3567 a b) * TCGen.eval a b TCGen.b = (c1596 a b) := tc_cong a b (p20409 a b) (p16307 a b) rfl
theorem p20411 : (c1596 a b) * TCGen.eval a b TCGen.B = (c3567 a b) := tc_inv a b (p20410 a b)
theorem p20412 : (c1598 a b) = (c1725 a b) := tc_sym (p20399 a b)
theorem p20413 : (c1599 a b) = (c1736 a b) := tc_col a b (p20412 a b) (p4962 a b) (p5390 a b)
theorem p20414 : (c1736 a b) = (c1599 a b) := tc_sym (p20413 a b)
theorem p20415 : (c1598 a b) = (c1725 a b) := tc_sym (p20399 a b)
theorem p20416 : (c1598 a b) * TCGen.eval a b TCGen.A = (c154 a b) := tc_cong a b (p20415 a b) (p5357 a b) rfl
theorem p20417 : (c154 a b) * TCGen.eval a b TCGen.a = (c1598 a b) := tc_inv a b (p20416 a b)
theorem p20418 : (c1598 a b) = (c1725 a b) := tc_sym (p20399 a b)
theorem p20419 : (c1598 a b) * TCGen.eval a b TCGen.b = (c3341 a b) := tc_cong a b (p20418 a b) (p10801 a b) rfl
theorem p20420 : (c3341 a b) * TCGen.eval a b TCGen.B = (c1598 a b) := tc_inv a b (p20419 a b)
theorem p20421 : (c1655 a b) = (c1782 a b) := tc_sym (p20405 a b)
theorem p20422 : (c1656 a b) = (c1781 a b) := tc_col a b (p20421 a b) (p5138 a b) (p5526 a b)
theorem p20423 : (c1781 a b) = (c1656 a b) := tc_sym (p20422 a b)
theorem p20424 : (c1599 a b) = (c1736 a b) := tc_sym (p20414 a b)
theorem p20425 : (c1254 a b) = (c3600 a b) := tc_col a b (p20424 a b) (p11374 a b) (p11712 a b)
theorem p20426 : (c3600 a b) = (c1254 a b) := tc_sym (p20425 a b)
theorem p20427 : (c1599 a b) = (c1736 a b) := tc_sym (p20414 a b)
theorem p20428 : (c1599 a b) * TCGen.eval a b TCGen.b = (c1737 a b) := tc_cong a b (p20427 a b) (p5392 a b) rfl
theorem p20429 : (c1737 a b) * TCGen.eval a b TCGen.B = (c1599 a b) := tc_inv a b (p20428 a b)
theorem p20430 : (c1656 a b) = (c1781 a b) := tc_sym (p20423 a b)
theorem p20431 : (c1656 a b) * TCGen.eval a b TCGen.A = (c1761 a b) := tc_cong a b (p20430 a b) (p5524 a b) rfl
theorem p20432 : (c1761 a b) * TCGen.eval a b TCGen.a = (c1656 a b) := tc_inv a b (p20431 a b)
theorem p20433 : (c1656 a b) = (c1781 a b) := tc_sym (p20423 a b)
theorem p20434 : (c1656 a b) * TCGen.eval a b TCGen.B = (c1823 a b) := tc_cong a b (p20433 a b) (p5633 a b) rfl
theorem p20435 : (c1823 a b) * TCGen.eval a b TCGen.b = (c1656 a b) := tc_inv a b (p20434 a b)
theorem p20436 : (c1254 a b) = (c3600 a b) := tc_sym (p20426 a b)
theorem p20437 : (c1622 a b) = (c3601 a b) := tc_col a b (p20436 a b) (p5027 a b) (p11714 a b)
theorem p20438 : (c3601 a b) = (c1622 a b) := tc_sym (p20437 a b)
theorem p20439 : (c1622 a b) = (c3601 a b) := tc_sym (p20438 a b)
theorem p20440 : (c1621 a b) = (c3602 a b) := tc_col a b (p20439 a b) (p5025 a b) (p11716 a b)
theorem p20441 : (c3602 a b) = (c1621 a b) := tc_sym (p20440 a b)
theorem p20442 : (c1621 a b) = (c3602 a b) := tc_sym (p20441 a b)
theorem p20443 : (c1621 a b) * TCGen.eval a b TCGen.a = (c3508 a b) := tc_cong a b (p20442 a b) (p11872 a b) rfl
theorem p20444 : (c3508 a b) * TCGen.eval a b TCGen.A = (c1621 a b) := tc_inv a b (p20443 a b)
theorem p20445 : (c888 a b) * TCGen.eval a b TCGen.b = (c1180 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p2583 a b)) (p2661 a b)) (p1919 a b)) (p6410 a b)) (p2587 a b)) (p2589 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c125 a b)) (p312 a b)) (p32 a b)) (p2688 a b)) (p2675 a b)) (p2888 a b)) (p2886 a b)) (p15581 a b)) (p3475 a b)) (p3473 a b)) rfl
theorem p20446 : (c1180 a b) * TCGen.eval a b TCGen.B = (c888 a b) := tc_inv a b (p20445 a b)
theorem p20447 : (c887 a b) * TCGen.eval a b TCGen.a = (c5331 a b) := rfl
theorem p20448 : (c5331 a b) * TCGen.eval a b TCGen.A = (c887 a b) := tc_inv a b (p20447 a b)
theorem p20449 : (c964 a b) * TCGen.eval a b TCGen.a = (c5332 a b) := rfl
theorem p20450 : (c5332 a b) * TCGen.eval a b TCGen.A = (c964 a b) := tc_inv a b (p20449 a b)
theorem p20452 : (c5143 a b) * TCGen.eval a b TCGen.a = (c5333 a b) := rfl
theorem p20453 : (c5333 a b) * TCGen.eval a b TCGen.A = (c5143 a b) := tc_inv a b (p20452 a b)
theorem p20454 : (c5333 a b) * TCGen.eval a b TCGen.b = (c5334 a b) := rfl
theorem p20455 : (c5334 a b) * TCGen.eval a b TCGen.B = (c5333 a b) := tc_inv a b (p20454 a b)
theorem p20456 : (c5334 a b) * TCGen.eval a b TCGen.a = (c5315 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p2715 a b)) (p20228 a b)) (p2970 a b)) (p20234 a b)) (p20452 a b)) (p20454 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p314 a b)) (p2673 a b)) (p2776 a b)) (p3134 a b)) (p20296 a b)) rfl
theorem p20457 : (c5315 a b) * TCGen.eval a b TCGen.A = (c5334 a b) := tc_inv a b (p20456 a b)
theorem p20458 : (c980 a b) * TCGen.eval a b TCGen.a = (c5335 a b) := rfl
theorem p20459 : (c5335 a b) * TCGen.eval a b TCGen.A = (c980 a b) := tc_inv a b (p20458 a b)
theorem p20460 : (c5335 a b) * TCGen.eval a b TCGen.a = (c1031 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p2715 a b)) (p20228 a b)) (p2936 a b)) (p20458 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p2689 a b)) (p2657 a b)) (p1077 a b)) (p974 a b)) (p976 a b)) (p13648 a b)) (p3065 a b)) rfl
theorem p20461 : (c1031 a b) * TCGen.eval a b TCGen.A = (c5335 a b) := tc_inv a b (p20460 a b)
theorem p20462 : (c5332 a b) * TCGen.eval a b TCGen.a = (c5336 a b) := rfl
theorem p20464 : (c5336 a b) * TCGen.eval a b TCGen.a = (c5337 a b) := rfl
theorem p20466 : (c5337 a b) * TCGen.eval a b TCGen.b = (c5338 a b) := rfl
theorem p20467 : (c5338 a b) * TCGen.eval a b TCGen.B = (c5337 a b) := tc_inv a b (p20466 a b)
theorem p20468 : (c5338 a b) * TCGen.eval a b TCGen.a = (c5310 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p2715 a b)) (p20228 a b)) (p2937 a b)) (p2898 a b)) (p20449 a b)) (p20462 a b)) (p20464 a b)) (p20466 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p314 a b)) (p2673 a b)) (p2776 a b)) (p20098 a b)) (p2585 a b)) (p3018 a b)) (p20281 a b)) rfl
theorem p20469 : (c5310 a b) * TCGen.eval a b TCGen.A = (c5338 a b) := tc_inv a b (p20468 a b)
theorem p20470 : (c5143 a b) * TCGen.eval a b TCGen.b = (c5339 a b) := rfl
theorem p20471 : (c5339 a b) * TCGen.eval a b TCGen.B = (c5143 a b) := tc_inv a b (p20470 a b)
theorem p20472 : (c5339 a b) * TCGen.eval a b TCGen.A = (c5340 a b) := rfl
theorem p20473 : (c5340 a b) * TCGen.eval a b TCGen.a = (c5339 a b) := tc_inv a b (p20472 a b)
theorem p20474 : (c5339 a b) * TCGen.eval a b TCGen.a = (c1081 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p2715 a b)) (p20228 a b)) (p2970 a b)) (p20193 a b)) (p20192 a b)) (p20234 a b)) (p20470 a b)) (p20472 a b)) (p20473 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p2715 a b)) (p2723 a b)) (p20257 a b)) (p3100 a b)) (p3099 a b)) (p20265 a b)) rfl
theorem p20475 : (c1081 a b) * TCGen.eval a b TCGen.A = (c5339 a b) := tc_inv a b (p20474 a b)
theorem p20476 : (c5335 a b) * TCGen.eval a b TCGen.B = (c1880 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p2715 a b)) (p20228 a b)) (p2936 a b)) (p3070 a b)) (p3069 a b)) (p20458 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p2715 a b)) (p2717 a b)) (p17888 a b)) (p17917 a b)) (p17916 a b)) (p5815 a b)) (p5817 a b)) (p15425 a b)) (p15426 a b)) rfl
theorem p20477 : (c1880 a b) * TCGen.eval a b TCGen.b = (c5335 a b) := tc_inv a b (p20476 a b)
theorem p20478 : (c1812 a b) * TCGen.eval a b TCGen.B = (c5341 a b) := rfl
theorem p20479 : (c5341 a b) * TCGen.eval a b TCGen.b = (c1812 a b) := tc_inv a b (p20478 a b)
theorem p20480 : (c5341 a b) * TCGen.eval a b TCGen.a = (c5342 a b) := rfl
theorem p20481 : (c5342 a b) * TCGen.eval a b TCGen.A = (c5341 a b) := tc_inv a b (p20480 a b)
theorem p20482 : (c5342 a b) * TCGen.eval a b TCGen.b = (c5343 a b) := rfl
theorem p20483 : (c5343 a b) * TCGen.eval a b TCGen.B = (c5342 a b) := tc_inv a b (p20482 a b)
theorem p20484 : (c5343 a b) * TCGen.eval a b TCGen.a = (c5344 a b) := rfl
theorem p20485 : (c5344 a b) * TCGen.eval a b TCGen.A = (c5343 a b) := tc_inv a b (p20484 a b)
theorem p20486 : (c5344 a b) * TCGen.eval a b TCGen.B = (c5345 a b) := rfl
theorem p20487 : (c5345 a b) * TCGen.eval a b TCGen.b = (c5344 a b) := tc_inv a b (p20486 a b)
theorem p20488 : (c5345 a b) * TCGen.eval a b TCGen.a = (c5346 a b) := rfl
theorem p20489 : (c5346 a b) * TCGen.eval a b TCGen.A = (c5345 a b) := tc_inv a b (p20488 a b)
theorem p20490 : (c5346 a b) * TCGen.eval a b TCGen.b = (c5347 a b) := rfl
theorem p20491 : (c5347 a b) * TCGen.eval a b TCGen.B = (c5346 a b) := tc_inv a b (p20490 a b)
theorem p20492 : (c5347 a b) * TCGen.eval a b TCGen.a = (c1025 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p2715 a b)) (p2717 a b)) (p18661 a b)) (p20478 a b)) (p20480 a b)) (p20482 a b)) (p20484 a b)) (p20486 a b)) (p20488 a b)) (p20490 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p2689 a b)) (p2657 a b)) (p2659 a b)) (p2750 a b)) (p3049 a b)) rfl
theorem p20493 : (c1025 a b) * TCGen.eval a b TCGen.A = (c5347 a b) := tc_inv a b (p20492 a b)
theorem p20494 : (c5122 a b) * TCGen.eval a b TCGen.A = (c5348 a b) := rfl
theorem p20496 : (c5348 a b) * TCGen.eval a b TCGen.b = (c5349 a b) := rfl
theorem p20498 : (c5349 a b) * TCGen.eval a b TCGen.a = (c5350 a b) := rfl
theorem p20499 : (c5350 a b) * TCGen.eval a b TCGen.A = (c5349 a b) := tc_inv a b (p20498 a b)
theorem p20500 : (c5350 a b) * TCGen.eval a b TCGen.b = (c5351 a b) := rfl
theorem p20501 : (c5351 a b) * TCGen.eval a b TCGen.B = (c5350 a b) := tc_inv a b (p20500 a b)
theorem p20502 : (c5351 a b) * TCGen.eval a b TCGen.A = (c5308 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p2715 a b)) (p2717 a b)) (p17888 a b)) (p5815 a b)) (p17856 a b)) (p17477 a b)) (p20494 a b)) (p20496 a b)) (p20498 a b)) (p20500 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p314 a b)) (p2583 a b)) (p2585 a b)) (p3018 a b)) (p20284 a b)) rfl
theorem p20503 : (c5308 a b) * TCGen.eval a b TCGen.a = (c5351 a b) := tc_inv a b (p20502 a b)
theorem p20504 : (c3957 a b) * TCGen.eval a b TCGen.b = (c5352 a b) := rfl
theorem p20505 : (c5352 a b) * TCGen.eval a b TCGen.B = (c3957 a b) := tc_inv a b (p20504 a b)
theorem p20506 : (c5352 a b) * TCGen.eval a b TCGen.b = (c5353 a b) := rfl
theorem p20507 : (c5353 a b) * TCGen.eval a b TCGen.B = (c5352 a b) := tc_inv a b (p20506 a b)
theorem p20508 : (c5353 a b) * TCGen.eval a b TCGen.a = (c5354 a b) := rfl
theorem p20509 : (c5354 a b) * TCGen.eval a b TCGen.A = (c5353 a b) := tc_inv a b (p20508 a b)
theorem p20510 : (c5354 a b) * TCGen.eval a b TCGen.b = (c1024 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p2715 a b)) (p2717 a b)) (p2719 a b)) (p4941 a b)) (p20355 a b)) (p20357 a b)) (p20504 a b)) (p20506 a b)) (p20508 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p314 a b)) (p312 a b)) (p32 a b)) (p2657 a b)) (p2659 a b)) (p3046 a b)) rfl
theorem p20511 : (c1024 a b) * TCGen.eval a b TCGen.B = (c5354 a b) := tc_inv a b (p20510 a b)
theorem p20512 : (c5341 a b) * TCGen.eval a b TCGen.B = (c999 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p2715 a b)) (p2723 a b)) (p4942 a b)) (p2720 a b)) (p18661 a b)) (p20478 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c126 a b)) (p2689 a b)) (p33 a b)) (p311 a b)) (p2673 a b)) (p2779 a b)) (p5849 a b)) (p3029 a b)) (p2990 a b)) (p2988 a b)) rfl
theorem p20513 : (c999 a b) * TCGen.eval a b TCGen.b = (c5341 a b) := tc_inv a b (p20512 a b)
theorem p20514 : (c1093 a b) * TCGen.eval a b TCGen.a = (c545 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c129 a b)) (p3055 a b)) (p3228 a b)) (path_step a b (path_nil a b (c129 a b)) (p1598 a b)) rfl
theorem p20515 : (c1093 a b) = (c1062 a b) := tc_col_i a b (p20514 a b) (p3150 a b) rfl
theorem p20516 : (c1062 a b) = (c1093 a b) := tc_sym (p20515 a b)
theorem p20517 : (c1093 a b) = (c1062 a b) := tc_sym (p20516 a b)
theorem p20518 : (c1062 a b) = (c1093 a b) := tc_sym (p20517 a b)
theorem p20519 : (c1109 a b) = (c1027 a b) := tc_col a b (p20518 a b) (p3288 a b) (p3229 a b)
theorem p20520 : (c1027 a b) = (c1109 a b) := tc_sym (p20519 a b)
theorem p20521 : (c1109 a b) = (c1027 a b) := tc_sym (p20520 a b)
theorem p20522 : (c1062 a b) = (c1093 a b) := tc_sym (p20517 a b)
theorem p20523 : (c1098 a b) = (c2490 a b) := tc_col a b (p20522 a b) (p3245 a b) (p8159 a b)
theorem p20524 : (c2490 a b) = (c1098 a b) := tc_sym (p20523 a b)
theorem p20528 : (c1027 a b) = (c1109 a b) := tc_sym (p20521 a b)
theorem p20529 : (c1027 a b) * TCGen.eval a b TCGen.a = (c1062 a b) := tc_cong a b (p20528 a b) (p3287 a b) rfl
theorem p20530 : (c1062 a b) * TCGen.eval a b TCGen.A = (c1027 a b) := tc_inv a b (p20529 a b)
theorem p20531 : (c1027 a b) = (c1109 a b) := tc_sym (p20521 a b)
theorem p20532 : (c1028 a b) = (c1108 a b) := tc_col a b (p20531 a b) (p3057 a b) (p3286 a b)
theorem p20533 : (c1108 a b) = (c1028 a b) := tc_sym (p20532 a b)
theorem p20534 : (c1027 a b) = (c1109 a b) := tc_sym (p20521 a b)
theorem p20535 : (c1070 a b) = (c4571 a b) := tc_col a b (p20534 a b) (p3174 a b) (p15911 a b)
theorem p20536 : (c4571 a b) = (c1070 a b) := tc_sym (p20535 a b)
theorem p20537 : (c1098 a b) = (c2490 a b) := tc_sym (p20524 a b)
theorem p20538 : (c1177 a b) = (c2491 a b) := tc_col a b (p20537 a b) (p3465 a b) (p8161 a b)
theorem p20539 : (c2491 a b) = (c1177 a b) := tc_sym (p20538 a b)
theorem p20543 : (c1028 a b) = (c1108 a b) := tc_sym (p20533 a b)
theorem p20544 : (c4447 a b) = (c1107 a b) := tc_col a b (p20543 a b) (p15569 a b) (p3284 a b)
theorem p20545 : (c1107 a b) = (c4447 a b) := tc_sym (p20544 a b)
theorem p20546 : (c4447 a b) = (c1107 a b) := tc_sym (p20545 a b)
theorem p20547 : (c1070 a b) = (c4571 a b) := tc_sym (p20536 a b)
theorem p20548 : (c1149 a b) = (c4570 a b) := tc_col a b (p20547 a b) (p3391 a b) (p15649 a b)
theorem p20549 : (c4570 a b) = (c1149 a b) := tc_sym (p20548 a b)
theorem p20550 : (c1177 a b) = (c2491 a b) := tc_sym (p20539 a b)
theorem p20551 : (c1177 a b) * TCGen.eval a b TCGen.a = (c2492 a b) := tc_cong a b (p20550 a b) (p8163 a b) rfl
theorem p20552 : (c2492 a b) * TCGen.eval a b TCGen.A = (c1177 a b) := tc_inv a b (p20551 a b)
theorem p20556 : (c1107 a b) = (c4447 a b) := tc_sym (p20546 a b)
theorem p20557 : (c1107 a b) * TCGen.eval a b TCGen.a = (c1028 a b) := tc_cong a b (p20556 a b) (p15568 a b) rfl
theorem p20558 : (c1028 a b) * TCGen.eval a b TCGen.A = (c1107 a b) := tc_inv a b (p20557 a b)
theorem p20559 : (c1107 a b) = (c4447 a b) := tc_sym (p20546 a b)
theorem p20560 : (c1107 a b) * TCGen.eval a b TCGen.b = (c4448 a b) := tc_cong a b (p20559 a b) (p15571 a b) rfl
theorem p20561 : (c4448 a b) * TCGen.eval a b TCGen.B = (c1107 a b) := tc_inv a b (p20560 a b)
theorem p20562 : (c1107 a b) = (c4447 a b) := tc_sym (p20546 a b)
theorem p20563 : (c1107 a b) * TCGen.eval a b TCGen.B = (c4446 a b) := tc_cong a b (p20562 a b) (p15193 a b) rfl
theorem p20565 : (c1149 a b) = (c4570 a b) := tc_sym (p20549 a b)
theorem p20566 : (c4528 a b) = (c4389 a b) := tc_col a b (p20565 a b) (p15442 a b) (p15647 a b)
theorem p20567 : (c4389 a b) = (c4528 a b) := tc_sym (p20566 a b)
theorem p20568 : (c4528 a b) = (c4389 a b) := tc_sym (p20567 a b)
theorem p20569 : (c4389 a b) = (c4528 a b) := tc_sym (p20568 a b)
theorem p20570 : (c4389 a b) * TCGen.eval a b TCGen.a = (c1149 a b) := tc_cong a b (p20569 a b) (p15441 a b) rfl
theorem p20571 : (c1149 a b) * TCGen.eval a b TCGen.A = (c4389 a b) := tc_inv a b (p20570 a b)
theorem p20572 : (c4389 a b) = (c4528 a b) := tc_sym (p20568 a b)
theorem p20573 : (c4390 a b) = (c4527 a b) := tc_col a b (p20572 a b) (p15018 a b) (p15440 a b)
theorem p20574 : (c4527 a b) = (c4390 a b) := tc_sym (p20573 a b)
theorem p20575 : (c4390 a b) = (c4527 a b) := tc_sym (p20574 a b)
theorem p20576 : (c4390 a b) * TCGen.eval a b TCGen.A = (c4526 a b) := tc_cong a b (p20575 a b) (p15438 a b) rfl
theorem p20578 : (c1098 a b) * TCGen.eval a b TCGen.a = (c5355 a b) := rfl
theorem p20579 : (c5355 a b) * TCGen.eval a b TCGen.A = (c1098 a b) := tc_inv a b (p20578 a b)
theorem p20580 : (c5355 a b) * TCGen.eval a b TCGen.a = (c1096 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c129 a b)) (p3055 a b)) (p20529 a b)) (p3245 a b)) (p20578 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c129 a b)) (p2701 a b)) (p35 a b)) (p2657 a b)) (p2659 a b)) (p2750 a b)) (p2747 a b)) (p11966 a b)) rfl
theorem p20581 : (c1096 a b) * TCGen.eval a b TCGen.A = (c5355 a b) := tc_inv a b (p20580 a b)
theorem p20582 : (c1172 a b) * TCGen.eval a b TCGen.a = (c5356 a b) := rfl
theorem p20583 : (c5356 a b) * TCGen.eval a b TCGen.A = (c1172 a b) := tc_inv a b (p20582 a b)
theorem p20584 : (c5356 a b) * TCGen.eval a b TCGen.a = (c5357 a b) := rfl
theorem p20586 : (c5357 a b) * TCGen.eval a b TCGen.B = (c5358 a b) := rfl
theorem p20587 : (c5358 a b) * TCGen.eval a b TCGen.b = (c5357 a b) := tc_inv a b (p20586 a b)
theorem p20588 : (c5358 a b) * TCGen.eval a b TCGen.a = (c1804 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c129 a b)) (p3055 a b)) (p20529 a b)) (p3452 a b)) (p20582 a b)) (p20584 a b)) (p20586 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c129 a b)) (p321 a b)) (p266 a b)) (p15783 a b)) (p15818 a b)) (p15814 a b)) rfl
theorem p20589 : (c1804 a b) * TCGen.eval a b TCGen.A = (c5358 a b) := tc_inv a b (p20588 a b)
theorem p20590 : (c2919 a b) * TCGen.eval a b TCGen.a = (c1058 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c129 a b)) (p3055 a b)) (p20529 a b)) (p3151 a b)) (p2704 a b)) (p3186 a b)) (p9595 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c129 a b)) (p2701 a b)) (p35 a b)) (p2657 a b)) (p1077 a b)) (p2841 a b)) (p2839 a b)) (p2837 a b)) (p7753 a b)) (p3135 a b)) rfl
theorem p20591 : (c2919 a b) = (c1059 a b) := tc_col_i a b (p20590 a b) (p3137 a b) rfl
theorem p20592 : (c1059 a b) = (c2919 a b) := tc_sym (p20591 a b)
theorem p20593 : (c2919 a b) = (c1059 a b) := tc_sym (p20592 a b)
theorem p20594 : (c1059 a b) = (c2919 a b) := tc_sym (p20593 a b)
theorem p20595 : (c1059 a b) * TCGen.eval a b TCGen.A = (c1075 a b) := tc_cong a b (p20594 a b) (p9596 a b) rfl
theorem p20596 : (c1075 a b) * TCGen.eval a b TCGen.a = (c1059 a b) := tc_inv a b (p20595 a b)
theorem p20597 : (c1059 a b) = (c2919 a b) := tc_sym (p20593 a b)
theorem p20598 : (c1059 a b) * TCGen.eval a b TCGen.b = (c2920 a b) := tc_cong a b (p20597 a b) (p9597 a b) rfl
theorem p20599 : (c2920 a b) * TCGen.eval a b TCGen.B = (c1059 a b) := tc_inv a b (p20598 a b)
theorem p20600 : (c5355 a b) * TCGen.eval a b TCGen.b = (c5359 a b) := rfl
theorem p20601 : (c5359 a b) * TCGen.eval a b TCGen.B = (c5355 a b) := tc_inv a b (p20600 a b)
theorem p20602 : (c5359 a b) * TCGen.eval a b TCGen.A = (c5360 a b) := rfl
theorem p20603 : (c5360 a b) * TCGen.eval a b TCGen.a = (c5359 a b) := tc_inv a b (p20602 a b)
theorem p20604 : (c5359 a b) * TCGen.eval a b TCGen.a = (c4467 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c129 a b)) (p3055 a b)) (p20529 a b)) (p3245 a b)) (p3243 a b)) (p3242 a b)) (p20578 a b)) (p20600 a b)) (p20602 a b)) (p20603 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c129 a b)) (p3055 a b)) (p3174 a b)) (p3391 a b)) (p20571 a b)) (p20570 a b)) (p15243 a b)) rfl
theorem p20605 : (c4467 a b) * TCGen.eval a b TCGen.A = (c5359 a b) := tc_inv a b (p20604 a b)
theorem p20606 : (c5356 a b) * TCGen.eval a b TCGen.B = (c5361 a b) := rfl
theorem p20608 : (c5361 a b) * TCGen.eval a b TCGen.A = (c5362 a b) := rfl
theorem p20609 : (c5362 a b) * TCGen.eval a b TCGen.a = (c5361 a b) := tc_inv a b (p20608 a b)
theorem p20610 : (c5361 a b) * TCGen.eval a b TCGen.a = (c4448 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c129 a b)) (p3055 a b)) (p20529 a b)) (p3452 a b)) (p16018 a b)) (p16017 a b)) (p20582 a b)) (p20606 a b)) (p20608 a b)) (p20609 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c129 a b)) (p3055 a b)) (p3057 a b)) (p20558 a b)) (p20244 a b)) (p20243 a b)) (p20560 a b)) rfl
theorem p20612 : (c959 a b) * TCGen.eval a b TCGen.a = (c5363 a b) := rfl
theorem p20613 : (c5363 a b) * TCGen.eval a b TCGen.A = (c959 a b) := tc_inv a b (p20612 a b)
theorem p20614 : (c5363 a b) * TCGen.eval a b TCGen.b = (c5364 a b) := rfl
theorem p20615 : (c5364 a b) * TCGen.eval a b TCGen.B = (c5363 a b) := tc_inv a b (p20614 a b)
theorem p20616 : (c5364 a b) * TCGen.eval a b TCGen.a = (c5365 a b) := rfl
theorem p20617 : (c5365 a b) * TCGen.eval a b TCGen.A = (c5364 a b) := tc_inv a b (p20616 a b)
theorem p20618 : (c5365 a b) * TCGen.eval a b TCGen.B = (c5366 a b) := rfl
theorem p20619 : (c5366 a b) * TCGen.eval a b TCGen.b = (c5365 a b) := tc_inv a b (p20618 a b)
theorem p20620 : (c5366 a b) * TCGen.eval a b TCGen.a = (c2521 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c129 a b)) (p3055 a b)) (p3057 a b)) (p3059 a b)) (p2886 a b)) (p20612 a b)) (p20614 a b)) (p20616 a b)) (p20618 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c129 a b)) (p321 a b)) (p266 a b)) (p15803 a b)) (p15799 a b)) (p879 a b)) (p1355 a b)) (p8295 a b)) rfl
theorem p20621 : (c2521 a b) * TCGen.eval a b TCGen.A = (c5366 a b) := tc_inv a b (p20620 a b)
theorem p20622 : (c4448 a b) * TCGen.eval a b TCGen.a = (c5367 a b) := rfl
theorem p20624 : (c5367 a b) * TCGen.eval a b TCGen.b = (c5368 a b) := rfl
theorem p20625 : (c5368 a b) * TCGen.eval a b TCGen.B = (c5367 a b) := tc_inv a b (p20624 a b)
theorem p20626 : (c5368 a b) * TCGen.eval a b TCGen.A = (c5369 a b) := rfl
theorem p20627 : (c5369 a b) * TCGen.eval a b TCGen.a = (c5368 a b) := tc_inv a b (p20626 a b)
theorem p20628 : (c5369 a b) * TCGen.eval a b TCGen.b = (c5370 a b) := rfl
theorem p20629 : (c5370 a b) * TCGen.eval a b TCGen.B = (c5369 a b) := tc_inv a b (p20628 a b)
theorem p20630 : (c5370 a b) * TCGen.eval a b TCGen.a = (c5371 a b) := rfl
theorem p20631 : (c5371 a b) * TCGen.eval a b TCGen.A = (c5370 a b) := tc_inv a b (p20630 a b)
theorem p20632 : (c5371 a b) * TCGen.eval a b TCGen.b = (c842 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c129 a b)) (p3055 a b)) (p3057 a b)) (p20558 a b)) (p20560 a b)) (p20622 a b)) (p20624 a b)) (p20626 a b)) (p20628 a b)) (p20630 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c129 a b)) (p2701 a b)) (p337 a b)) (p2841 a b)) (p2839 a b)) (p7770 a b)) (p2474 a b)) rfl
theorem p20633 : (c842 a b) * TCGen.eval a b TCGen.B = (c5371 a b) := tc_inv a b (p20632 a b)
theorem p20634 : (c4446 a b) * TCGen.eval a b TCGen.a = (c5372 a b) := rfl
theorem p20636 : (c5372 a b) * TCGen.eval a b TCGen.b = (c5373 a b) := rfl
theorem p20638 : (c5373 a b) * TCGen.eval a b TCGen.A = (c5374 a b) := rfl
theorem p20640 : (c5374 a b) * TCGen.eval a b TCGen.B = (c5375 a b) := rfl
theorem p20642 : (c5375 a b) * TCGen.eval a b TCGen.a = (c5376 a b) := rfl
theorem p20644 : (c5376 a b) * TCGen.eval a b TCGen.b = (c5377 a b) := rfl
theorem p20646 : (c5377 a b) * TCGen.eval a b TCGen.A = (c1825 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c129 a b)) (p3055 a b)) (p3057 a b)) (p20558 a b)) (p20563 a b)) (p20634 a b)) (p20636 a b)) (p20638 a b)) (p20640 a b)) (p20642 a b)) (p20644 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c129 a b)) (p321 a b)) (p988 a b)) (p3083 a b)) (p15868 a b)) (p15873 a b)) rfl
theorem p20647 : (c1825 a b) * TCGen.eval a b TCGen.a = (c5377 a b) := tc_inv a b (p20646 a b)
theorem p20648 : (c3482 a b) * TCGen.eval a b TCGen.b = (c709 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p1810 a b)) (p1812 a b)) (p11223 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p1779 a b)) (p1746 a b)) (p1934 a b)) (p2112 a b)) rfl
theorem p20649 : (c3482 a b) = (c757 a b) := tc_col_i a b (p20648 a b) (p7414 a b) rfl
theorem p20650 : (c757 a b) = (c3482 a b) := tc_sym (p20649 a b)
theorem p20651 : (c3482 a b) = (c757 a b) := tc_sym (p20650 a b)
theorem p20652 : (c757 a b) = (c3482 a b) := tc_sym (p20651 a b)
theorem p20653 : (c757 a b) * TCGen.eval a b TCGen.A = (c597 a b) := tc_cong a b (p20652 a b) (p11224 a b) rfl
theorem p20654 : (c597 a b) * TCGen.eval a b TCGen.a = (c757 a b) := tc_inv a b (p20653 a b)
theorem p20655 : (c700 a b) * TCGen.eval a b TCGen.a = (c5378 a b) := rfl
theorem p20656 : (c5378 a b) * TCGen.eval a b TCGen.A = (c700 a b) := tc_inv a b (p20655 a b)
theorem p20657 : (c5378 a b) * TCGen.eval a b TCGen.a = (c746 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p1810 a b)) (p19236 a b)) (p2092 a b)) (p20655 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p1779 a b)) (p1746 a b)) (p1535 a b)) (p2196 a b)) (p2283 a b)) (p12067 a b)) (p2202 a b)) rfl
theorem p20658 : (c746 a b) * TCGen.eval a b TCGen.A = (c5378 a b) := tc_inv a b (p20657 a b)
theorem p20659 : (c689 a b) * TCGen.eval a b TCGen.a = (c5379 a b) := rfl
theorem p20660 : (c5379 a b) * TCGen.eval a b TCGen.A = (c689 a b) := tc_inv a b (p20659 a b)
theorem p20661 : (c5379 a b) * TCGen.eval a b TCGen.a = (c5380 a b) := rfl
theorem p20662 : (c5380 a b) * TCGen.eval a b TCGen.A = (c5379 a b) := tc_inv a b (p20661 a b)
theorem p20663 : (c5380 a b) * TCGen.eval a b TCGen.B = (c4206 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p1810 a b)) (p19236 a b)) (p2066 a b)) (p20659 a b)) (p20661 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p324 a b)) (p581 a b)) (p1855 a b)) (p2304 a b)) (p14206 a b)) (p14405 a b)) rfl
theorem p20664 : (c4206 a b) * TCGen.eval a b TCGen.b = (c5380 a b) := tc_inv a b (p20663 a b)
theorem p20665 : (c5378 a b) * TCGen.eval a b TCGen.b = (c5159 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p1810 a b)) (p19236 a b)) (p2092 a b)) (p2207 a b)) (p2206 a b)) (p20655 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p1810 a b)) (p1818 a b)) (p2328 a b)) (p19552 a b)) (p19551 a b)) (p14263 a b)) (p19173 a b)) (p18489 a b)) (p18488 a b)) rfl
theorem p20666 : (c5159 a b) * TCGen.eval a b TCGen.B = (c5378 a b) := tc_inv a b (p20665 a b)
theorem p20667 : (c5379 a b) * TCGen.eval a b TCGen.B = (c5381 a b) := rfl
theorem p20668 : (c5381 a b) * TCGen.eval a b TCGen.b = (c5379 a b) := tc_inv a b (p20667 a b)
theorem p20669 : (c5381 a b) * TCGen.eval a b TCGen.A = (c5382 a b) := rfl
theorem p20670 : (c5382 a b) * TCGen.eval a b TCGen.a = (c5381 a b) := tc_inv a b (p20669 a b)
theorem p20671 : (c5381 a b) * TCGen.eval a b TCGen.a = (c3481 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p1810 a b)) (p19236 a b)) (p2066 a b)) (p14174 a b)) (p14173 a b)) (p20659 a b)) (p20667 a b)) (p20669 a b)) (p20670 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p1810 a b)) (p1812 a b)) (p19286 a b)) (p2237 a b)) (p2236 a b)) (p19291 a b)) rfl
theorem p20672 : (c3481 a b) * TCGen.eval a b TCGen.A = (c5381 a b) := tc_inv a b (p20671 a b)
theorem p20673 : (c757 a b) * TCGen.eval a b TCGen.B = (c5383 a b) := rfl
theorem p20674 : (c5383 a b) * TCGen.eval a b TCGen.b = (c757 a b) := tc_inv a b (p20673 a b)
theorem p20675 : (c5383 a b) * TCGen.eval a b TCGen.a = (c5384 a b) := rfl
theorem p20676 : (c5384 a b) * TCGen.eval a b TCGen.A = (c5383 a b) := tc_inv a b (p20675 a b)
theorem p20677 : (c5384 a b) * TCGen.eval a b TCGen.b = (c5385 a b) := rfl
theorem p20678 : (c5385 a b) * TCGen.eval a b TCGen.B = (c5384 a b) := tc_inv a b (p20677 a b)
theorem p20679 : (c5385 a b) * TCGen.eval a b TCGen.a = (c5386 a b) := rfl
theorem p20680 : (c5386 a b) * TCGen.eval a b TCGen.A = (c5385 a b) := tc_inv a b (p20679 a b)
theorem p20681 : (c5386 a b) * TCGen.eval a b TCGen.B = (c5387 a b) := rfl
theorem p20682 : (c5387 a b) * TCGen.eval a b TCGen.b = (c5386 a b) := tc_inv a b (p20681 a b)
theorem p20683 : (c5387 a b) * TCGen.eval a b TCGen.a = (c5388 a b) := rfl
theorem p20684 : (c5388 a b) * TCGen.eval a b TCGen.A = (c5387 a b) := tc_inv a b (p20683 a b)
theorem p20685 : (c5388 a b) * TCGen.eval a b TCGen.b = (c5389 a b) := rfl
theorem p20686 : (c5389 a b) * TCGen.eval a b TCGen.B = (c5388 a b) := tc_inv a b (p20685 a b)
theorem p20687 : (c5389 a b) * TCGen.eval a b TCGen.a = (c730 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p1810 a b)) (p1812 a b)) (p20654 a b)) (p20673 a b)) (p20675 a b)) (p20677 a b)) (p20679 a b)) (p20681 a b)) (p20683 a b)) (p20685 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p324 a b)) (p581 a b)) (p1858 a b)) (p1845 a b)) (p4583 a b)) rfl
theorem p20688 : (c730 a b) * TCGen.eval a b TCGen.A = (c5389 a b) := tc_inv a b (p20687 a b)
theorem p20689 : (c3481 a b) * TCGen.eval a b TCGen.a = (c5390 a b) := rfl
theorem p20690 : (c5390 a b) * TCGen.eval a b TCGen.A = (c3481 a b) := tc_inv a b (p20689 a b)
theorem p20691 : (c5390 a b) * TCGen.eval a b TCGen.b = (c5391 a b) := rfl
theorem p20692 : (c5391 a b) * TCGen.eval a b TCGen.B = (c5390 a b) := tc_inv a b (p20691 a b)
theorem p20693 : (c5391 a b) * TCGen.eval a b TCGen.A = (c5392 a b) := rfl
theorem p20694 : (c5392 a b) * TCGen.eval a b TCGen.a = (c5391 a b) := tc_inv a b (p20693 a b)
theorem p20695 : (c5392 a b) * TCGen.eval a b TCGen.b = (c5393 a b) := rfl
theorem p20696 : (c5393 a b) * TCGen.eval a b TCGen.B = (c5392 a b) := tc_inv a b (p20695 a b)
theorem p20697 : (c5393 a b) * TCGen.eval a b TCGen.a = (c3291 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p1810 a b)) (p1812 a b)) (p19286 a b)) (p19291 a b)) (p20689 a b)) (p20691 a b)) (p20693 a b)) (p20695 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p1779 a b)) (p22 a b)) (p1790 a b)) (p1796 a b)) (p1137 a b)) (p2520 a b)) (p10669 a b)) rfl
theorem p20698 : (c3291 a b) * TCGen.eval a b TCGen.A = (c5393 a b) := tc_inv a b (p20697 a b)
theorem p20699 : (c1411 a b) * TCGen.eval a b TCGen.a = (c5394 a b) := rfl
theorem p20701 : (c5394 a b) * TCGen.eval a b TCGen.b = (c2094 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p1810 a b)) (p1812 a b)) (p19286 a b)) (p19294 a b)) (p10755 a b)) (p10757 a b)) (p4240 a b)) (p4238 a b)) (p20699 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p324 a b)) (p249 a b)) (p1747 a b)) (p14116 a b)) (p14156 a b)) (p14152 a b)) rfl
theorem p20703 : (c2872 a b) * TCGen.eval a b TCGen.b = (c5395 a b) := rfl
theorem p20704 : (c5395 a b) * TCGen.eval a b TCGen.B = (c2872 a b) := tc_inv a b (p20703 a b)
theorem p20705 : (c5395 a b) * TCGen.eval a b TCGen.b = (c1320 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p1810 a b)) (p1812 a b)) (p1814 a b)) (p3609 a b)) (p3940 a b)) (p19576 a b)) (p20703 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p1779 a b)) (p21 a b)) (p247 a b)) (p581 a b)) (p1858 a b)) (p4572 a b)) (p2167 a b)) (p19590 a b)) rfl
theorem p20706 : (c1320 a b) * TCGen.eval a b TCGen.B = (c5395 a b) := tc_inv a b (p20705 a b)
theorem p20707 : (c5383 a b) * TCGen.eval a b TCGen.B = (c5396 a b) := rfl
theorem p20708 : (c5396 a b) * TCGen.eval a b TCGen.b = (c5383 a b) := tc_inv a b (p20707 a b)
theorem p20709 : (c5396 a b) * TCGen.eval a b TCGen.B = (c5397 a b) := rfl
theorem p20710 : (c5397 a b) * TCGen.eval a b TCGen.b = (c5396 a b) := tc_inv a b (p20709 a b)
theorem p20711 : (c5397 a b) * TCGen.eval a b TCGen.a = (c5398 a b) := rfl
theorem p20712 : (c5398 a b) * TCGen.eval a b TCGen.A = (c5397 a b) := tc_inv a b (p20711 a b)
theorem p20713 : (c5398 a b) * TCGen.eval a b TCGen.B = (c738 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p1810 a b)) (p1818 a b)) (p3610 a b)) (p1815 a b)) (p20654 a b)) (p20673 a b)) (p20707 a b)) (p20709 a b)) (p20711 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c130 a b)) (p324 a b)) (p248 a b)) (p20 a b)) (p1746 a b)) (p1885 a b)) (p2181 a b)) rfl
theorem p20714 : (c738 a b) * TCGen.eval a b TCGen.b = (c5398 a b) := tc_inv a b (p20713 a b)
theorem p20715 : (c796 a b) * TCGen.eval a b TCGen.a = (c414 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c133 a b)) (p1904 a b)) (p2337 a b)) (path_step a b (path_nil a b (c133 a b)) (p1796 a b)) rfl
theorem p20716 : (c796 a b) = (c766 a b) := tc_col_i a b (p20715 a b) (p2259 a b) rfl
theorem p20717 : (c766 a b) = (c796 a b) := tc_sym (p20716 a b)
theorem p20718 : (c796 a b) = (c766 a b) := tc_sym (p20717 a b)
theorem p20719 : (c766 a b) = (c796 a b) := tc_sym (p20718 a b)
theorem p20720 : (c812 a b) = (c632 a b) := tc_col a b (p20719 a b) (p2397 a b) (p2338 a b)
theorem p20721 : (c632 a b) = (c812 a b) := tc_sym (p20720 a b)
theorem p20722 : (c812 a b) = (c632 a b) := tc_sym (p20721 a b)
theorem p20723 : (c766 a b) = (c796 a b) := tc_sym (p20718 a b)
theorem p20724 : (c884 a b) = (c2565 a b) := tc_col a b (p20723 a b) (p2582 a b) (p8404 a b)
theorem p20725 : (c2565 a b) = (c884 a b) := tc_sym (p20724 a b)
theorem p20726 : (c766 a b) = (c796 a b) := tc_sym (p20718 a b)
theorem p20727 : (c801 a b) = (c2571 a b) := tc_col a b (p20726 a b) (p2352 a b) (p8418 a b)
theorem p20728 : (c2571 a b) = (c801 a b) := tc_sym (p20727 a b)
theorem p20729 : (c632 a b) = (c812 a b) := tc_sym (p20722 a b)
theorem p20730 : (c632 a b) * TCGen.eval a b TCGen.a = (c766 a b) := tc_cong a b (p20729 a b) (p2396 a b) rfl
theorem p20731 : (c766 a b) * TCGen.eval a b TCGen.A = (c632 a b) := tc_inv a b (p20730 a b)
theorem p20732 : (c632 a b) = (c812 a b) := tc_sym (p20722 a b)
theorem p20733 : (c739 a b) = (c811 a b) := tc_col a b (p20732 a b) (p2184 a b) (p2395 a b)
theorem p20734 : (c811 a b) = (c739 a b) := tc_sym (p20733 a b)
theorem p20735 : (c884 a b) = (c2565 a b) := tc_sym (p20725 a b)
theorem p20736 : (c883 a b) = (c2566 a b) := tc_col a b (p20735 a b) (p2580 a b) (p8406 a b)
theorem p20737 : (c2566 a b) = (c883 a b) := tc_sym (p20736 a b)
theorem p20738 : (c801 a b) = (c2571 a b) := tc_sym (p20728 a b)
theorem p20739 : (c879 a b) = (c2572 a b) := tc_col a b (p20738 a b) (p2570 a b) (p8420 a b)
theorem p20740 : (c2572 a b) = (c879 a b) := tc_sym (p20739 a b)
theorem p20741 : (c739 a b) = (c811 a b) := tc_sym (p20734 a b)
theorem p20742 : (c849 a b) = (c810 a b) := tc_col a b (p20741 a b) (p2491 a b) (p2393 a b)
theorem p20743 : (c810 a b) = (c849 a b) := tc_sym (p20742 a b)
theorem p20744 : (c849 a b) = (c810 a b) := tc_sym (p20743 a b)
theorem p20745 : (c883 a b) = (c2566 a b) := tc_sym (p20737 a b)
theorem p20746 : (c883 a b) * TCGen.eval a b TCGen.a = (c2567 a b) := tc_cong a b (p20745 a b) (p8408 a b) rfl
theorem p20748 : (c879 a b) = (c2572 a b) := tc_sym (p20740 a b)
theorem p20749 : (c879 a b) * TCGen.eval a b TCGen.a = (c2573 a b) := tc_cong a b (p20748 a b) (p8422 a b) rfl
theorem p20750 : (c2573 a b) * TCGen.eval a b TCGen.A = (c879 a b) := tc_inv a b (p20749 a b)
theorem p20751 : (c810 a b) = (c849 a b) := tc_sym (p20744 a b)
theorem p20752 : (c810 a b) * TCGen.eval a b TCGen.a = (c739 a b) := tc_cong a b (p20751 a b) (p2490 a b) rfl
theorem p20753 : (c739 a b) * TCGen.eval a b TCGen.A = (c810 a b) := tc_inv a b (p20752 a b)
theorem p20754 : (c810 a b) = (c849 a b) := tc_sym (p20744 a b)
theorem p20755 : (c810 a b) * TCGen.eval a b TCGen.B = (c848 a b) := tc_cong a b (p20754 a b) (p2489 a b) rfl
theorem p20756 : (c848 a b) * TCGen.eval a b TCGen.b = (c810 a b) := tc_inv a b (p20755 a b)
theorem p20757 : (c634 a b) * TCGen.eval a b TCGen.b = (c890 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p1904 a b)) (p1906 a b)) (p1908 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p331 a b)) (p1336 a b)) (p1809 a b)) (p2596 a b)) rfl
theorem p20758 : (c890 a b) * TCGen.eval a b TCGen.B = (c634 a b) := tc_inv a b (p20757 a b)
theorem p20759 : (c884 a b) * TCGen.eval a b TCGen.a = (c5399 a b) := rfl
theorem p20760 : (c5399 a b) * TCGen.eval a b TCGen.A = (c884 a b) := tc_inv a b (p20759 a b)
theorem p20761 : (c5399 a b) * TCGen.eval a b TCGen.a = (c5400 a b) := rfl
theorem p20763 : (c5400 a b) * TCGen.eval a b TCGen.b = (c5401 a b) := rfl
theorem p20764 : (c5401 a b) * TCGen.eval a b TCGen.B = (c5400 a b) := tc_inv a b (p20763 a b)
theorem p20765 : (c5401 a b) * TCGen.eval a b TCGen.a = (c5402 a b) := rfl
theorem p20766 : (c5402 a b) * TCGen.eval a b TCGen.A = (c5401 a b) := tc_inv a b (p20765 a b)
theorem p20767 : (c5402 a b) * TCGen.eval a b TCGen.a = (c822 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p1904 a b)) (p20730 a b)) (p2582 a b)) (p20759 a b)) (p20761 a b)) (p20763 a b)) (p20765 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p331 a b)) (p1336 a b)) (p2431 a b)) (p2429 a b)) rfl
theorem p20768 : (c822 a b) * TCGen.eval a b TCGen.A = (c5402 a b) := tc_inv a b (p20767 a b)
theorem p20769 : (c801 a b) * TCGen.eval a b TCGen.a = (c5403 a b) := rfl
theorem p20770 : (c5403 a b) * TCGen.eval a b TCGen.A = (c801 a b) := tc_inv a b (p20769 a b)
theorem p20771 : (c5403 a b) * TCGen.eval a b TCGen.a = (c799 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p1904 a b)) (p20730 a b)) (p2352 a b)) (p20769 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p1789 a b)) (p23 a b)) (p1746 a b)) (p1885 a b)) (p1883 a b)) (p1880 a b)) (p13767 a b)) rfl
theorem p20772 : (c799 a b) * TCGen.eval a b TCGen.A = (c5403 a b) := tc_inv a b (p20771 a b)
theorem p20773 : (c633 a b) * TCGen.eval a b TCGen.A = (c5404 a b) := rfl
theorem p20774 : (c5404 a b) * TCGen.eval a b TCGen.a = (c633 a b) := tc_inv a b (p20773 a b)
theorem p20775 : (c793 a b) * TCGen.eval a b TCGen.A = (c5405 a b) := rfl
theorem p20776 : (c5405 a b) * TCGen.eval a b TCGen.a = (c793 a b) := tc_inv a b (p20775 a b)
theorem p20778 : (c549 a b) * TCGen.eval a b TCGen.a = (c134 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p1904 a b)) (p20730 a b)) (p2260 a b)) (p1798 a b)) (p2146 a b)) (p18832 a b)) (p19411 a b)) (p18592 a b)) (p18585 a b)) (p18223 a b)) (p2617 a b)) (p2215 a b)) (p1605 a b)) (p1607 a b)) (path_step a b (path_nil a b (c133 a b)) (p331 a b)) rfl
theorem p20779 : (c549 a b) = (c478 a b) := tc_col_i a b (p20778 a b) (p1336 a b) rfl
theorem p20780 : (c478 a b) = (c549 a b) := tc_sym (p20779 a b)
theorem p20781 : (c549 a b) = (c478 a b) := tc_sym (p20780 a b)
theorem p20782 : (c478 a b) = (c549 a b) := tc_sym (p20781 a b)
theorem p20783 : (c823 a b) = (c548 a b) := tc_col a b (p20782 a b) (p2431 a b) (p1608 a b)
theorem p20784 : (c548 a b) = (c823 a b) := tc_sym (p20783 a b)
theorem p20785 : (c823 a b) = (c548 a b) := tc_sym (p20784 a b)
theorem p20786 : (c478 a b) = (c549 a b) := tc_sym (p20781 a b)
theorem p20787 : (c477 a b) = (c550 a b) := tc_col a b (p20786 a b) (p1334 a b) (p1609 a b)
theorem p20788 : (c550 a b) = (c477 a b) := tc_sym (p20787 a b)
theorem p20789 : (c548 a b) = (c823 a b) := tc_sym (p20785 a b)
theorem p20790 : (c548 a b) * TCGen.eval a b TCGen.a = (c478 a b) := tc_cong a b (p20789 a b) (p2430 a b) rfl
theorem p20791 : (c478 a b) * TCGen.eval a b TCGen.A = (c548 a b) := tc_inv a b (p20790 a b)
theorem p20792 : (c548 a b) = (c823 a b) := tc_sym (p20785 a b)
theorem p20793 : (c535 a b) = (c873 a b) := tc_col a b (p20792 a b) (p1606 a b) (p2555 a b)
theorem p20794 : (c873 a b) = (c535 a b) := tc_sym (p20793 a b)
theorem p20795 : (c548 a b) = (c823 a b) := tc_sym (p20785 a b)
theorem p20796 : (c2559 a b) = (c833 a b) := tc_col a b (p20795 a b) (p8386 a b) (p2455 a b)
theorem p20797 : (c833 a b) = (c2559 a b) := tc_sym (p20796 a b)
theorem p20798 : (c2559 a b) = (c833 a b) := tc_sym (p20797 a b)
theorem p20799 : (c548 a b) = (c823 a b) := tc_sym (p20785 a b)
theorem p20800 : (c548 a b) * TCGen.eval a b TCGen.B = (c822 a b) := tc_cong a b (p20799 a b) (p2429 a b) rfl
theorem p20801 : (c822 a b) * TCGen.eval a b TCGen.b = (c548 a b) := tc_inv a b (p20800 a b)
theorem p20802 : (c477 a b) = (c550 a b) := tc_sym (p20788 a b)
theorem p20803 : (c534 a b) = (c501 a b) := tc_col a b (p20802 a b) (p1489 a b) (p1611 a b)
theorem p20804 : (c501 a b) = (c534 a b) := tc_sym (p20803 a b)
theorem p20805 : (c534 a b) = (c501 a b) := tc_sym (p20804 a b)
theorem p20806 : (c535 a b) = (c873 a b) := tc_sym (p20794 a b)
theorem p20807 : (c748 a b) = (c872 a b) := tc_col a b (p20806 a b) (p2208 a b) (p2553 a b)
theorem p20808 : (c872 a b) = (c748 a b) := tc_sym (p20807 a b)
theorem p20809 : (c833 a b) = (c2559 a b) := tc_sym (p20798 a b)
theorem p20810 : (c2958 a b) = (c2560 a b) := tc_col a b (p20809 a b) (p9694 a b) (p8388 a b)
theorem p20811 : (c2560 a b) = (c2958 a b) := tc_sym (p20810 a b)
theorem p20812 : (c2958 a b) = (c2560 a b) := tc_sym (p20811 a b)
theorem p20813 : (c833 a b) = (c2559 a b) := tc_sym (p20798 a b)
theorem p20814 : (c865 a b) = (c2900 a b) := tc_col a b (p20813 a b) (p2535 a b) (p9550 a b)
theorem p20815 : (c2900 a b) = (c865 a b) := tc_sym (p20814 a b)
theorem p20816 : (c833 a b) = (c2559 a b) := tc_sym (p20798 a b)
theorem p20817 : (c833 a b) * TCGen.eval a b TCGen.B = (c548 a b) := tc_cong a b (p20816 a b) (p8387 a b) rfl
theorem p20818 : (c548 a b) * TCGen.eval a b TCGen.b = (c833 a b) := tc_inv a b (p20817 a b)
theorem p20819 : (c501 a b) = (c534 a b) := tc_sym (p20805 a b)
theorem p20820 : (c469 a b) = (c3891 a b) := tc_col a b (p20819 a b) (p1409 a b) (p12851 a b)
theorem p20821 : (c3891 a b) = (c469 a b) := tc_sym (p20820 a b)
theorem p20822 : (c501 a b) = (c534 a b) := tc_sym (p20805 a b)
theorem p20823 : (c501 a b) * TCGen.eval a b TCGen.A = (c477 a b) := tc_cong a b (p20822 a b) (p1490 a b) rfl
theorem p20824 : (c477 a b) * TCGen.eval a b TCGen.a = (c501 a b) := tc_inv a b (p20823 a b)
theorem p20825 : (c501 a b) = (c534 a b) := tc_sym (p20805 a b)
theorem p20826 : (c5147 a b) = (c1573 a b) := tc_col a b (p20825 a b) (p18149 a b) (p4789 a b)
theorem p20827 : (c1573 a b) = (c5147 a b) := tc_sym (p20826 a b)
theorem p20828 : (c5147 a b) = (c1573 a b) := tc_sym (p20827 a b)
theorem p20829 : (c501 a b) = (c534 a b) := tc_sym (p20805 a b)
theorem p20830 : (c2440 a b) = (c2376 a b) := tc_col a b (p20829 a b) (p7985 a b) (p7624 a b)
theorem p20831 : (c2376 a b) = (c2440 a b) := tc_sym (p20830 a b)
theorem p20832 : (c2440 a b) = (c2376 a b) := tc_sym (p20831 a b)
theorem p20833 : (c748 a b) = (c872 a b) := tc_sym (p20808 a b)
theorem p20834 : (c1419 a b) = (c871 a b) := tc_col a b (p20833 a b) (p4255 a b) (p2551 a b)
theorem p20835 : (c871 a b) = (c1419 a b) := tc_sym (p20834 a b)
theorem p20836 : (c1419 a b) = (c871 a b) := tc_sym (p20835 a b)
theorem p20837 : (c2560 a b) = (c2958 a b) := tc_sym (p20812 a b)
theorem p20838 : (c2560 a b) * TCGen.eval a b TCGen.A = (c833 a b) := tc_cong a b (p20837 a b) (p9695 a b) rfl
theorem p20839 : (c833 a b) * TCGen.eval a b TCGen.a = (c2560 a b) := tc_inv a b (p20838 a b)
theorem p20840 : (c2560 a b) = (c2958 a b) := tc_sym (p20812 a b)
theorem p20841 : (c2852 a b) = (c2959 a b) := tc_col a b (p20840 a b) (p9399 a b) (p9696 a b)
theorem p20842 : (c2959 a b) = (c2852 a b) := tc_sym (p20841 a b)
theorem p20843 : (c865 a b) = (c2900 a b) := tc_sym (p20815 a b)
theorem p20844 : (c2835 a b) = (c2899 a b) := tc_col a b (p20843 a b) (p9328 a b) (p9548 a b)
theorem p20845 : (c2899 a b) = (c2835 a b) := tc_sym (p20844 a b)
theorem p20846 : (c469 a b) = (c3891 a b) := tc_sym (p20821 a b)
theorem p20847 : (c499 a b) = (c3892 a b) := tc_col a b (p20846 a b) (p1411 a b) (p12853 a b)
theorem p20848 : (c3892 a b) = (c499 a b) := tc_sym (p20847 a b)
theorem p20849 : (c1573 a b) = (c5147 a b) := tc_sym (p20828 a b)
theorem p20850 : (c1574 a b) = (c5146 a b) := tc_col a b (p20849 a b) (p4791 a b) (p18147 a b)
theorem p20851 : (c5146 a b) = (c1574 a b) := tc_sym (p20850 a b)
theorem p20852 : (c1573 a b) = (c5147 a b) := tc_sym (p20828 a b)
theorem p20853 : (c1573 a b) * TCGen.eval a b TCGen.B = (c501 a b) := tc_cong a b (p20852 a b) (p18148 a b) rfl
theorem p20854 : (c501 a b) * TCGen.eval a b TCGen.b = (c1573 a b) := tc_inv a b (p20853 a b)
theorem p20855 : (c2376 a b) = (c2440 a b) := tc_sym (p20832 a b)
theorem p20856 : (c2376 a b) * TCGen.eval a b TCGen.A = (c2439 a b) := tc_cong a b (p20855 a b) (p7983 a b) rfl
theorem p20857 : (c2439 a b) * TCGen.eval a b TCGen.a = (c2376 a b) := tc_inv a b (p20856 a b)
theorem p20858 : (c2376 a b) = (c2440 a b) := tc_sym (p20832 a b)
theorem p20859 : (c2376 a b) * TCGen.eval a b TCGen.b = (c501 a b) := tc_cong a b (p20858 a b) (p7984 a b) rfl
theorem p20860 : (c501 a b) * TCGen.eval a b TCGen.B = (c2376 a b) := tc_inv a b (p20859 a b)
theorem p20861 : (c871 a b) = (c1419 a b) := tc_sym (p20836 a b)
theorem p20862 : (c871 a b) * TCGen.eval a b TCGen.a = (c748 a b) := tc_cong a b (p20861 a b) (p4256 a b) rfl
theorem p20863 : (c748 a b) * TCGen.eval a b TCGen.A = (c871 a b) := tc_inv a b (p20862 a b)
theorem p20864 : (c871 a b) = (c1419 a b) := tc_sym (p20836 a b)
theorem p20865 : (c870 a b) = (c1478 a b) := tc_col a b (p20864 a b) (p2549 a b) (p4470 a b)
theorem p20866 : (c1478 a b) = (c870 a b) := tc_sym (p20865 a b)
theorem p20867 : (c871 a b) = (c1419 a b) := tc_sym (p20836 a b)
theorem p20868 : (c871 a b) * TCGen.eval a b TCGen.b = (c2394 a b) := tc_cong a b (p20867 a b) (p7672 a b) rfl
theorem p20869 : (c2394 a b) * TCGen.eval a b TCGen.B = (c871 a b) := tc_inv a b (p20868 a b)
theorem p20870 : (c871 a b) = (c1419 a b) := tc_sym (p20836 a b)
theorem p20871 : (c871 a b) * TCGen.eval a b TCGen.B = (c1462 a b) := tc_cong a b (p20870 a b) (p4375 a b) rfl
theorem p20872 : (c1462 a b) * TCGen.eval a b TCGen.b = (c871 a b) := tc_inv a b (p20871 a b)
theorem p20873 : (c2852 a b) = (c2959 a b) := tc_sym (p20842 a b)
theorem p20874 : (c2944 a b) = (c2960 a b) := tc_col a b (p20873 a b) (p9653 a b) (p9698 a b)
theorem p20875 : (c2960 a b) = (c2944 a b) := tc_sym (p20874 a b)
theorem p20876 : (c2835 a b) = (c2899 a b) := tc_sym (p20845 a b)
theorem p20877 : (c2926 a b) = (c2898 a b) := tc_col a b (p20876 a b) (p9612 a b) (p9546 a b)
theorem p20878 : (c2898 a b) = (c2926 a b) := tc_sym (p20877 a b)
theorem p20879 : (c2926 a b) = (c2898 a b) := tc_sym (p20878 a b)
theorem p20880 : (c499 a b) = (c3892 a b) := tc_sym (p20848 a b)
theorem p20881 : (c578 a b) = (c3893 a b) := tc_col a b (p20880 a b) (p1680 a b) (p12855 a b)
theorem p20882 : (c3893 a b) = (c578 a b) := tc_sym (p20881 a b)
theorem p20883 : (c1574 a b) = (c5146 a b) := tc_sym (p20851 a b)
theorem p20884 : (c1574 a b) * TCGen.eval a b TCGen.B = (c5145 a b) := tc_cong a b (p20883 a b) (p18145 a b) rfl
theorem p20885 : (c5145 a b) * TCGen.eval a b TCGen.b = (c1574 a b) := tc_inv a b (p20884 a b)
theorem p20886 : (c870 a b) = (c1478 a b) := tc_sym (p20866 a b)
theorem p20887 : (c1402 a b) = (c1477 a b) := tc_col a b (p20886 a b) (p4185 a b) (p4468 a b)
theorem p20888 : (c1477 a b) = (c1402 a b) := tc_sym (p20887 a b)
theorem p20889 : (c2944 a b) = (c2960 a b) := tc_sym (p20875 a b)
theorem p20890 : (c2944 a b) * TCGen.eval a b TCGen.a = (c2961 a b) := tc_cong a b (p20889 a b) (p9700 a b) rfl
theorem p20891 : (c2961 a b) * TCGen.eval a b TCGen.A = (c2944 a b) := tc_inv a b (p20890 a b)
theorem p20892 : (c2898 a b) = (c2926 a b) := tc_sym (p20879 a b)
theorem p20893 : (c2898 a b) * TCGen.eval a b TCGen.a = (c2835 a b) := tc_cong a b (p20892 a b) (p9611 a b) rfl
theorem p20894 : (c2835 a b) * TCGen.eval a b TCGen.A = (c2898 a b) := tc_inv a b (p20893 a b)
theorem p20895 : (c2898 a b) = (c2926 a b) := tc_sym (p20879 a b)
theorem p20896 : (c2898 a b) * TCGen.eval a b TCGen.B = (c2925 a b) := tc_cong a b (p20895 a b) (p9610 a b) rfl
theorem p20897 : (c2925 a b) * TCGen.eval a b TCGen.b = (c2898 a b) := tc_inv a b (p20896 a b)
theorem p20898 : (c578 a b) = (c3893 a b) := tc_sym (p20882 a b)
theorem p20899 : (c578 a b) * TCGen.eval a b TCGen.a = (c498 a b) := tc_cong a b (p20898 a b) (p13630 a b) rfl
theorem p20900 : (c498 a b) * TCGen.eval a b TCGen.A = (c578 a b) := tc_inv a b (p20899 a b)
theorem p20901 : (c1402 a b) = (c1477 a b) := tc_sym (p20888 a b)
theorem p20902 : (c1499 a b) = (c1476 a b) := tc_col a b (p20901 a b) (p4520 a b) (p4466 a b)
theorem p20903 : (c1476 a b) = (c1499 a b) := tc_sym (p20902 a b)
theorem p20904 : (c1499 a b) = (c1476 a b) := tc_sym (p20903 a b)
theorem p20905 : (c1476 a b) = (c1499 a b) := tc_sym (p20904 a b)
theorem p20906 : (c1476 a b) * TCGen.eval a b TCGen.a = (c1402 a b) := tc_cong a b (p20905 a b) (p4519 a b) rfl
theorem p20907 : (c1402 a b) * TCGen.eval a b TCGen.A = (c1476 a b) := tc_inv a b (p20906 a b)
theorem p20908 : (c1476 a b) = (c1499 a b) := tc_sym (p20904 a b)
theorem p20909 : (c1476 a b) * TCGen.eval a b TCGen.B = (c1498 a b) := tc_cong a b (p20908 a b) (p4518 a b) rfl
theorem p20910 : (c1498 a b) * TCGen.eval a b TCGen.b = (c1476 a b) := tc_inv a b (p20909 a b)
theorem p20911 : (c3292 a b) * TCGen.eval a b TCGen.a = (c762 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p1904 a b)) (p20730 a b)) (p2260 a b)) (p1137 a b)) (p2520 a b)) (p10673 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p1789 a b)) (p23 a b)) (p1746 a b)) (p1535 a b)) (p1985 a b)) (p1983 a b)) (p1981 a b)) (p6826 a b)) (p2244 a b)) rfl
theorem p20912 : (c3292 a b) = (c763 a b) := tc_col_i a b (p20911 a b) (p2246 a b) rfl
theorem p20913 : (c763 a b) = (c3292 a b) := tc_sym (p20912 a b)
theorem p20914 : (c3292 a b) = (c763 a b) := tc_sym (p20913 a b)
theorem p20915 : (c763 a b) = (c3292 a b) := tc_sym (p20914 a b)
theorem p20916 : (c3296 a b) = (c861 a b) := tc_col a b (p20915 a b) (p19813 a b) (p10674 a b)
theorem p20917 : (c861 a b) = (c3296 a b) := tc_sym (p20916 a b)
theorem p20918 : (c3296 a b) = (c861 a b) := tc_sym (p20917 a b)
theorem p20919 : (c861 a b) = (c3296 a b) := tc_sym (p20918 a b)
theorem p20920 : (c861 a b) * TCGen.eval a b TCGen.a = (c763 a b) := tc_cong a b (p20919 a b) (p19814 a b) rfl
theorem p20921 : (c763 a b) * TCGen.eval a b TCGen.A = (c861 a b) := tc_inv a b (p20920 a b)
theorem p20922 : (c861 a b) = (c3296 a b) := tc_sym (p20918 a b)
theorem p20923 : (c2506 a b) = (c3295 a b) := tc_col a b (p20922 a b) (p10447 a b) (p10687 a b)
theorem p20924 : (c3295 a b) = (c2506 a b) := tc_sym (p20923 a b)
theorem p20925 : (c2506 a b) = (c3295 a b) := tc_sym (p20924 a b)
theorem p20926 : (c3107 a b) = (c3000 a b) := tc_col a b (p20925 a b) (p10149 a b) (p10685 a b)
theorem p20927 : (c3000 a b) = (c3107 a b) := tc_sym (p20926 a b)
theorem p20928 : (c3107 a b) = (c3000 a b) := tc_sym (p20927 a b)
theorem p20929 : (c3000 a b) = (c3107 a b) := tc_sym (p20928 a b)
theorem p20930 : (c3000 a b) * TCGen.eval a b TCGen.a = (c2506 a b) := tc_cong a b (p20929 a b) (p10148 a b) rfl
theorem p20931 : (c2506 a b) * TCGen.eval a b TCGen.A = (c3000 a b) := tc_inv a b (p20930 a b)
theorem p20932 : (c3000 a b) = (c3107 a b) := tc_sym (p20928 a b)
theorem p20933 : (c462 a b) = (c3252 a b) := tc_col a b (p20932 a b) (p9835 a b) (p10578 a b)
theorem p20934 : (c3252 a b) = (c462 a b) := tc_sym (p20933 a b)
theorem p20935 : (c3000 a b) = (c3107 a b) := tc_sym (p20928 a b)
theorem p20936 : (c2626 a b) = (c2648 a b) := tc_col a b (p20935 a b) (p9836 a b) (p10147 a b)
theorem p20937 : (c2648 a b) = (c2626 a b) := tc_sym (p20936 a b)
theorem p20938 : (c462 a b) = (c3252 a b) := tc_sym (p20934 a b)
theorem p20939 : (c2941 a b) = (c3251 a b) := tc_col a b (p20938 a b) (p18399 a b) (p10576 a b)
theorem p20940 : (c3251 a b) = (c2941 a b) := tc_sym (p20939 a b)
theorem p20941 : (c2626 a b) = (c2648 a b) := tc_sym (p20937 a b)
theorem p20942 : (c894 a b) = (c3069 a b) := tc_col a b (p20941 a b) (p8651 a b) (p10044 a b)
theorem p20943 : (c3069 a b) = (c894 a b) := tc_sym (p20942 a b)
theorem p20944 : (c2626 a b) = (c2648 a b) := tc_sym (p20937 a b)
theorem p20945 : (c3013 a b) = (c2600 a b) := tc_col a b (p20944 a b) (p9897 a b) (p8706 a b)
theorem p20946 : (c2600 a b) = (c3013 a b) := tc_sym (p20945 a b)
theorem p20947 : (c3013 a b) = (c2600 a b) := tc_sym (p20946 a b)
theorem p20948 : (c2941 a b) = (c3251 a b) := tc_sym (p20940 a b)
theorem p20949 : (c3154 a b) = (c3250 a b) := tc_col a b (p20948 a b) (p18395 a b) (p10574 a b)
theorem p20950 : (c3250 a b) = (c3154 a b) := tc_sym (p20949 a b)
theorem p20951 : (c894 a b) = (c3069 a b) := tc_sym (p20943 a b)
theorem p20952 : (c719 a b) = (c3070 a b) := tc_col a b (p20951 a b) (p8653 a b) (p10046 a b)
theorem p20953 : (c3070 a b) = (c719 a b) := tc_sym (p20952 a b)
theorem p20954 : (c2600 a b) = (c3013 a b) := tc_sym (p20947 a b)
theorem p20955 : (c2600 a b) * TCGen.eval a b TCGen.a = (c2626 a b) := tc_cong a b (p20954 a b) (p9896 a b) rfl
theorem p20956 : (c2626 a b) * TCGen.eval a b TCGen.A = (c2600 a b) := tc_inv a b (p20955 a b)
theorem p20957 : (c2600 a b) = (c3013 a b) := tc_sym (p20947 a b)
theorem p20958 : (c2601 a b) = (c3012 a b) := tc_col a b (p20957 a b) (p8571 a b) (p9895 a b)
theorem p20959 : (c3012 a b) = (c2601 a b) := tc_sym (p20958 a b)
theorem p20960 : (c3154 a b) = (c3250 a b) := tc_sym (p20950 a b)
theorem p20961 : (c3154 a b) * TCGen.eval a b TCGen.A = (c3168 a b) := tc_cong a b (p20960 a b) (p15896 a b) rfl
theorem p20962 : (c3168 a b) * TCGen.eval a b TCGen.a = (c3154 a b) := tc_inv a b (p20961 a b)
theorem p20963 : (c719 a b) = (c3070 a b) := tc_sym (p20953 a b)
theorem p20964 : (c2309 a b) = (c3071 a b) := tc_col a b (p20963 a b) (p18268 a b) (p10048 a b)
theorem p20965 : (c3071 a b) = (c2309 a b) := tc_sym (p20964 a b)
theorem p20966 : (c2601 a b) = (c3012 a b) := tc_sym (p20959 a b)
theorem p20967 : (c3115 a b) = (c3011 a b) := tc_col a b (p20966 a b) (p10170 a b) (p9893 a b)
theorem p20968 : (c3011 a b) = (c3115 a b) := tc_sym (p20967 a b)
theorem p20969 : (c3115 a b) = (c3011 a b) := tc_sym (p20968 a b)
theorem p20970 : (c2309 a b) = (c3071 a b) := tc_sym (p20965 a b)
theorem p20971 : (c2309 a b) * TCGen.eval a b TCGen.a = (c2453 a b) := tc_cong a b (p20970 a b) (p18285 a b) rfl
theorem p20972 : (c2453 a b) * TCGen.eval a b TCGen.A = (c2309 a b) := tc_inv a b (p20971 a b)
theorem p20973 : (c3011 a b) = (c3115 a b) := tc_sym (p20969 a b)
theorem p20974 : (c3011 a b) * TCGen.eval a b TCGen.a = (c2601 a b) := tc_cong a b (p20973 a b) (p10171 a b) rfl
theorem p20975 : (c2601 a b) * TCGen.eval a b TCGen.A = (c3011 a b) := tc_inv a b (p20974 a b)
theorem p20976 : (c884 a b) * TCGen.eval a b TCGen.A = (c5406 a b) := rfl
theorem p20977 : (c5406 a b) * TCGen.eval a b TCGen.a = (c884 a b) := tc_inv a b (p20976 a b)
theorem p20978 : (c5399 a b) * TCGen.eval a b TCGen.b = (c5407 a b) := rfl
theorem p20979 : (c5407 a b) * TCGen.eval a b TCGen.B = (c5399 a b) := tc_inv a b (p20978 a b)
theorem p20980 : (c5407 a b) * TCGen.eval a b TCGen.A = (c5408 a b) := rfl
theorem p20981 : (c5408 a b) * TCGen.eval a b TCGen.a = (c5407 a b) := tc_inv a b (p20980 a b)
theorem p20982 : (c5407 a b) * TCGen.eval a b TCGen.a = (c848 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p1904 a b)) (p20730 a b)) (p2582 a b)) (p20976 a b)) (p20977 a b)) (p20759 a b)) (p20978 a b)) (p20980 a b)) (p20981 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p1904 a b)) (p2184 a b)) (p20753 a b)) (p19341 a b)) (p19340 a b)) (p20755 a b)) rfl
theorem p20983 : (c848 a b) * TCGen.eval a b TCGen.A = (c5407 a b) := tc_inv a b (p20982 a b)
theorem p20984 : (c5403 a b) * TCGen.eval a b TCGen.B = (c5409 a b) := rfl
theorem p20985 : (c5409 a b) * TCGen.eval a b TCGen.b = (c5403 a b) := tc_inv a b (p20984 a b)
theorem p20986 : (c5409 a b) * TCGen.eval a b TCGen.A = (c5410 a b) := rfl
theorem p20987 : (c5410 a b) * TCGen.eval a b TCGen.a = (c5409 a b) := tc_inv a b (p20986 a b)
theorem p20988 : (c5409 a b) * TCGen.eval a b TCGen.a = (c5411 a b) := rfl
theorem p20989 : (c5411 a b) * TCGen.eval a b TCGen.A = (c5409 a b) := tc_inv a b (p20988 a b)
theorem p20990 : (c5411 a b) * TCGen.eval a b TCGen.B = (c5412 a b) := rfl
theorem p20991 : (c5412 a b) * TCGen.eval a b TCGen.b = (c5411 a b) := tc_inv a b (p20990 a b)
theorem p20992 : (c5412 a b) * TCGen.eval a b TCGen.A = (c5413 a b) := rfl
theorem p20993 : (c5413 a b) * TCGen.eval a b TCGen.a = (c5412 a b) := tc_inv a b (p20992 a b)
theorem p20994 : (c5413 a b) * TCGen.eval a b TCGen.a = (c5404 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p1904 a b)) (p20730 a b)) (p2352 a b)) (p2350 a b)) (p2349 a b)) (p20769 a b)) (p20984 a b)) (p20986 a b)) (p20987 a b)) (p20988 a b)) (p20990 a b)) (p20992 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p1904 a b)) (p1906 a b)) (p20773 a b)) rfl
theorem p20995 : (c5412 a b) = (c5404 a b) := tc_col a b rfl (p20993 a b) (p20994 a b)
theorem p20996 : (c5404 a b) = (c5412 a b) := tc_sym (p20995 a b)
theorem p20997 : (c5412 a b) = (c5404 a b) := tc_sym (p20996 a b)
theorem p20998 : (c5404 a b) = (c5412 a b) := tc_sym (p20997 a b)
theorem p20999 : (c5404 a b) * TCGen.eval a b TCGen.A = (c5413 a b) := tc_cong a b (p20998 a b) (p20992 a b) rfl
theorem p21000 : (c5413 a b) * TCGen.eval a b TCGen.a = (c5404 a b) := tc_inv a b (p20999 a b)
theorem p21001 : (c5404 a b) = (c5412 a b) := tc_sym (p20997 a b)
theorem p21002 : (c5404 a b) * TCGen.eval a b TCGen.b = (c5411 a b) := tc_cong a b (p21001 a b) (p20991 a b) rfl
theorem p21003 : (c5411 a b) * TCGen.eval a b TCGen.B = (c5404 a b) := tc_inv a b (p21002 a b)
theorem p21004 : (c5411 a b) * TCGen.eval a b TCGen.a = (c5414 a b) := rfl
theorem p21005 : (c5414 a b) * TCGen.eval a b TCGen.A = (c5411 a b) := tc_inv a b (p21004 a b)
theorem p21006 : (c5414 a b) * TCGen.eval a b TCGen.b = (c5415 a b) := rfl
theorem p21007 : (c5415 a b) * TCGen.eval a b TCGen.B = (c5414 a b) := tc_inv a b (p21006 a b)
theorem p21008 : (c5415 a b) * TCGen.eval a b TCGen.A = (c5416 a b) := rfl
theorem p21009 : (c5416 a b) * TCGen.eval a b TCGen.a = (c5415 a b) := tc_inv a b (p21008 a b)
theorem p21010 : (c5416 a b) * TCGen.eval a b TCGen.b = (c5417 a b) := rfl
theorem p21011 : (c5417 a b) * TCGen.eval a b TCGen.B = (c5416 a b) := tc_inv a b (p21010 a b)
theorem p21012 : (c5417 a b) * TCGen.eval a b TCGen.a = (c5418 a b) := rfl
theorem p21013 : (c5418 a b) * TCGen.eval a b TCGen.A = (c5417 a b) := tc_inv a b (p21012 a b)
theorem p21014 : (c5418 a b) * TCGen.eval a b TCGen.b = (c4653 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p1904 a b)) (p1906 a b)) (p20773 a b)) (p21002 a b)) (p21004 a b)) (p21006 a b)) (p21008 a b)) (p21010 a b)) (p21012 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p331 a b)) (p1491 a b)) (p2214 a b)) (p2618 a b)) (p18537 a b)) (p18454 a b)) rfl
theorem p21015 : (c4653 a b) * TCGen.eval a b TCGen.B = (c5418 a b) := tc_inv a b (p21014 a b)
theorem p21016 : (c5404 a b) * TCGen.eval a b TCGen.B = (c5419 a b) := rfl
theorem p21017 : (c5419 a b) * TCGen.eval a b TCGen.b = (c5404 a b) := tc_inv a b (p21016 a b)
theorem p21018 : (c5419 a b) * TCGen.eval a b TCGen.a = (c5420 a b) := rfl
theorem p21020 : (c5420 a b) * TCGen.eval a b TCGen.b = (c5421 a b) := rfl
theorem p21022 : (c5421 a b) * TCGen.eval a b TCGen.A = (c5422 a b) := rfl
theorem p21024 : (c5422 a b) * TCGen.eval a b TCGen.B = (c5423 a b) := rfl
theorem p21026 : (c5423 a b) * TCGen.eval a b TCGen.a = (c5424 a b) := rfl
theorem p21028 : (c5424 a b) * TCGen.eval a b TCGen.b = (c5425 a b) := rfl
theorem p21030 : (c5425 a b) * TCGen.eval a b TCGen.A = (c5426 a b) := rfl
theorem p21032 : (c5426 a b) * TCGen.eval a b TCGen.B = (c774 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p1904 a b)) (p1906 a b)) (p20773 a b)) (p21016 a b)) (p21018 a b)) (p21020 a b)) (p21022 a b)) (p21024 a b)) (p21026 a b)) (p21028 a b)) (p21030 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p1789 a b)) (p342 a b)) (p2196 a b)) (p2283 a b)) rfl
theorem p21033 : (c774 a b) * TCGen.eval a b TCGen.b = (c5426 a b) := tc_inv a b (p21032 a b)
theorem p21034 : (c635 a b) * TCGen.eval a b TCGen.B = (c889 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p1904 a b)) (p2184 a b)) (p14564 a b)) (p2330 a b)) (p1908 a b)) (p1910 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c133 a b)) (p1789 a b)) (p24 a b)) (p334 a b)) (p1336 a b)) (p1334 a b)) (p1471 a b)) (p1473 a b)) (p2596 a b)) (p2594 a b)) rfl
theorem p21035 : (c889 a b) * TCGen.eval a b TCGen.b = (c635 a b) := tc_inv a b (p21034 a b)
theorem p21036 : (c634 a b) * TCGen.eval a b TCGen.a = (c5427 a b) := rfl
theorem p21037 : (c5427 a b) * TCGen.eval a b TCGen.A = (c634 a b) := tc_inv a b (p21036 a b)
theorem p21039 : (c2539 a b) * TCGen.eval a b TCGen.a = (c5428 a b) := rfl
theorem p21040 : (c5428 a b) * TCGen.eval a b TCGen.A = (c2539 a b) := tc_inv a b (p21039 a b)
theorem p21041 : (c5428 a b) * TCGen.eval a b TCGen.B = (c5429 a b) := rfl
theorem p21043 : (c5429 a b) * TCGen.eval a b TCGen.a = (c5406 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c134 a b)) (p1491 a b)) (p1605 a b)) (p20800 a b)) (p8337 a b)) (p21039 a b)) (p21041 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c134 a b)) (p332 a b)) (p1796 a b)) (p2259 a b)) (p2582 a b)) (p20976 a b)) rfl
theorem p21045 : (c1578 a b) * TCGen.eval a b TCGen.a = (c5430 a b) := rfl
theorem p21046 : (c5430 a b) * TCGen.eval a b TCGen.A = (c1578 a b) := tc_inv a b (p21045 a b)
theorem p21047 : (c5430 a b) * TCGen.eval a b TCGen.a = (c5431 a b) := rfl
theorem p21049 : (c5431 a b) * TCGen.eval a b TCGen.B = (c5432 a b) := rfl
theorem p21051 : (c5432 a b) * TCGen.eval a b TCGen.a = (c5413 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c134 a b)) (p1491 a b)) (p1605 a b)) (p20790 a b)) (p1809 a b)) (p4801 a b)) (p21045 a b)) (p21047 a b)) (p21049 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c134 a b)) (p332 a b)) (p1796 a b)) (p2259 a b)) (p20731 a b)) (p1906 a b)) (p20773 a b)) (p20999 a b)) rfl
theorem p21053 : (c832 a b) * TCGen.eval a b TCGen.a = (c5433 a b) := rfl
theorem p21054 : (c5433 a b) * TCGen.eval a b TCGen.A = (c832 a b) := tc_inv a b (p21053 a b)
theorem p21055 : (c5433 a b) * TCGen.eval a b TCGen.a = (c5434 a b) := rfl
theorem p21056 : (c5434 a b) * TCGen.eval a b TCGen.A = (c5433 a b) := tc_inv a b (p21055 a b)
theorem p21057 : (c5434 a b) * TCGen.eval a b TCGen.b = (c5435 a b) := rfl
theorem p21058 : (c5435 a b) * TCGen.eval a b TCGen.B = (c5434 a b) := tc_inv a b (p21057 a b)
theorem p21059 : (c5435 a b) * TCGen.eval a b TCGen.b = (c5436 a b) := rfl
theorem p21061 : (c5436 a b) * TCGen.eval a b TCGen.a = (c4138 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c134 a b)) (p1491 a b)) (p1605 a b)) (p20818 a b)) (p2453 a b)) (p21053 a b)) (p21055 a b)) (p21057 a b)) (p21059 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c134 a b)) (p333 a b)) (p25 a b)) (p23 a b)) (p1746 a b)) (p1934 a b)) (p2158 a b)) (p14185 a b)) rfl
theorem p21062 : (c4138 a b) * TCGen.eval a b TCGen.A = (c5436 a b) := tc_inv a b (p21061 a b)
theorem p21063 : (c2538 a b) * TCGen.eval a b TCGen.a = (c2394 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c134 a b)) (p1491 a b)) (p1605 a b)) (p20800 a b)) (p20768 a b)) (p20767 a b)) (p8337 a b)) (p8335 a b)) (p8333 a b)) (p8332 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c134 a b)) (p1491 a b)) (p2208 a b)) (p20863 a b)) (p2549 a b)) (p2548 a b)) (p20868 a b)) rfl
theorem p21064 : (c2394 a b) * TCGen.eval a b TCGen.A = (c2538 a b) := tc_inv a b (p21063 a b)
theorem p21065 : (c821 a b) * TCGen.eval a b TCGen.a = (c5437 a b) := rfl
theorem p21066 : (c5437 a b) * TCGen.eval a b TCGen.A = (c821 a b) := tc_inv a b (p21065 a b)
theorem p21067 : (c5437 a b) * TCGen.eval a b TCGen.a = (c5438 a b) := rfl
theorem p21068 : (c5438 a b) * TCGen.eval a b TCGen.A = (c5437 a b) := tc_inv a b (p21067 a b)
theorem p21069 : (c5438 a b) * TCGen.eval a b TCGen.B = (c5439 a b) := rfl
theorem p21070 : (c5439 a b) * TCGen.eval a b TCGen.b = (c5438 a b) := tc_inv a b (p21069 a b)
theorem p21071 : (c5439 a b) * TCGen.eval a b TCGen.B = (c5440 a b) := rfl
theorem p21072 : (c5440 a b) * TCGen.eval a b TCGen.b = (c5439 a b) := tc_inv a b (p21071 a b)
theorem p21073 : (c5440 a b) * TCGen.eval a b TCGen.a = (c4140 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c134 a b)) (p1491 a b)) (p1605 a b)) (p20800 a b)) (p2427 a b)) (p21065 a b)) (p21067 a b)) (p21069 a b)) (p21071 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c134 a b)) (p332 a b)) (p1789 a b)) (p23 a b)) (p1746 a b)) (p1885 a b)) (p2181 a b)) (p14191 a b)) rfl
theorem p21074 : (c4140 a b) * TCGen.eval a b TCGen.A = (c5440 a b) := tc_inv a b (p21073 a b)
theorem p21075 : (c1406 a b) * TCGen.eval a b TCGen.a = (c5441 a b) := rfl
theorem p21076 : (c5441 a b) * TCGen.eval a b TCGen.A = (c1406 a b) := tc_inv a b (p21075 a b)
theorem p21077 : (c5441 a b) * TCGen.eval a b TCGen.B = (c5442 a b) := rfl
theorem p21078 : (c5442 a b) * TCGen.eval a b TCGen.b = (c5441 a b) := tc_inv a b (p21077 a b)
theorem p21079 : (c5442 a b) * TCGen.eval a b TCGen.a = (c5443 a b) := rfl
theorem p21080 : (c5443 a b) * TCGen.eval a b TCGen.A = (c5442 a b) := tc_inv a b (p21079 a b)
theorem p21081 : (c5443 a b) * TCGen.eval a b TCGen.b = (c5444 a b) := rfl
theorem p21082 : (c5444 a b) * TCGen.eval a b TCGen.B = (c5443 a b) := tc_inv a b (p21081 a b)
theorem p21083 : (c5444 a b) * TCGen.eval a b TCGen.a = (c860 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c134 a b)) (p1491 a b)) (p2208 a b)) (p4261 a b)) (p3953 a b)) (p4219 a b)) (p4221 a b)) (p21075 a b)) (p21077 a b)) (p21079 a b)) (p21081 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c134 a b)) (p332 a b)) (p1796 a b)) (p1137 a b)) (p2265 a b)) (p2519 a b)) rfl
theorem p21084 : (c860 a b) * TCGen.eval a b TCGen.A = (c5444 a b) := tc_inv a b (p21083 a b)
theorem p21085 : (c1462 a b) * TCGen.eval a b TCGen.a = (c5445 a b) := rfl
theorem p21086 : (c5445 a b) * TCGen.eval a b TCGen.A = (c1462 a b) := tc_inv a b (p21085 a b)
theorem p21087 : (c5445 a b) * TCGen.eval a b TCGen.b = (c5446 a b) := rfl
theorem p21088 : (c5446 a b) * TCGen.eval a b TCGen.B = (c5445 a b) := tc_inv a b (p21087 a b)
theorem p21089 : (c5446 a b) * TCGen.eval a b TCGen.A = (c5447 a b) := rfl
theorem p21090 : (c5447 a b) * TCGen.eval a b TCGen.a = (c5446 a b) := tc_inv a b (p21089 a b)
theorem p21091 : (c5447 a b) * TCGen.eval a b TCGen.B = (c5448 a b) := rfl
theorem p21092 : (c5448 a b) * TCGen.eval a b TCGen.b = (c5447 a b) := tc_inv a b (p21091 a b)
theorem p21093 : (c5448 a b) * TCGen.eval a b TCGen.a = (c5449 a b) := rfl
theorem p21094 : (c5449 a b) * TCGen.eval a b TCGen.A = (c5448 a b) := tc_inv a b (p21093 a b)
theorem p21095 : (c5449 a b) * TCGen.eval a b TCGen.b = (c5450 a b) := rfl
theorem p21096 : (c5450 a b) * TCGen.eval a b TCGen.B = (c5449 a b) := tc_inv a b (p21095 a b)
theorem p21097 : (c5450 a b) * TCGen.eval a b TCGen.A = (c5451 a b) := rfl
theorem p21098 : (c5451 a b) * TCGen.eval a b TCGen.a = (c5450 a b) := tc_inv a b (p21097 a b)
theorem p21099 : (c5451 a b) * TCGen.eval a b TCGen.B = (c810 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c134 a b)) (p1491 a b)) (p2208 a b)) (p20863 a b)) (p20871 a b)) (p21085 a b)) (p21087 a b)) (p21089 a b)) (p21091 a b)) (p21093 a b)) (p21095 a b)) (p21097 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c134 a b)) (p332 a b)) (p1904 a b)) (p2184 a b)) (p20753 a b)) rfl
theorem p21100 : (c810 a b) * TCGen.eval a b TCGen.b = (c5451 a b) := tc_inv a b (p21099 a b)
theorem p21101 : (c1566 a b) * TCGen.eval a b TCGen.b = (c5297 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c134 a b)) (p1491 a b)) (p2208 a b)) (p2210 a b)) (p4556 a b)) (p4771 a b)) (p4773 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c134 a b)) (p333 a b)) (p25 a b)) (p1790 a b)) (p1796 a b)) (p1137 a b)) (p1135 a b)) (p1140 a b)) (p10746 a b)) (p20067 a b)) rfl
theorem p21102 : (c5297 a b) * TCGen.eval a b TCGen.B = (c1566 a b) := tc_inv a b (p21101 a b)
theorem p21103 : (c1020 a b) * TCGen.eval a b TCGen.b = (c162 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c136 a b)) (p1076 a b)) (p3042 a b)) (p7792 a b)) (p7791 a b)) (p3040 a b)) (p16058 a b)) (p16057 a b)) (p3038 a b)) (p3036 a b)) (p3035 a b)) (path_step a b (path_nil a b (c136 a b)) (p1076 a b)) rfl
theorem p21104 : (c1020 a b) = (c216 a b) := tc_col_i a b (p21103 a b) (p2659 a b) rfl
theorem p21105 : (c216 a b) = (c1020 a b) := tc_sym (p21104 a b)
theorem p21106 : (c1020 a b) = (c216 a b) := tc_sym (p21105 a b)
theorem p21107 : (c216 a b) = (c1020 a b) := tc_sym (p21106 a b)
theorem p21108 : (c918 a b) = (c1019 a b) := tc_col a b (p21107 a b) (p2750 a b) (p3036 a b)
theorem p21109 : (c1019 a b) = (c918 a b) := tc_sym (p21108 a b)
theorem p21110 : (c216 a b) = (c1020 a b) := tc_sym (p21106 a b)
theorem p21111 : (c1024 a b) = (c1021 a b) := tc_col a b (p21110 a b) (p3046 a b) (p3037 a b)
theorem p21112 : (c1021 a b) = (c1024 a b) := tc_sym (p21111 a b)
theorem p21113 : (c1024 a b) = (c1021 a b) := tc_sym (p21112 a b)
theorem p21114 : (c918 a b) = (c1019 a b) := tc_sym (p21109 a b)
theorem p21115 : (c1025 a b) = (c1018 a b) := tc_col a b (p21114 a b) (p3049 a b) (p3034 a b)
theorem p21116 : (c1018 a b) = (c1025 a b) := tc_sym (p21115 a b)
theorem p21117 : (c1025 a b) = (c1018 a b) := tc_sym (p21116 a b)
theorem p21118 : (c1021 a b) = (c1024 a b) := tc_sym (p21113 a b)
theorem p21119 : (c1114 a b) = (c1125 a b) := tc_col a b (p21118 a b) (p3299 a b) (p3336 a b)
theorem p21120 : (c1125 a b) = (c1114 a b) := tc_sym (p21119 a b)
theorem p21121 : (c1021 a b) = (c1024 a b) := tc_sym (p21113 a b)
theorem p21122 : (c4646 a b) = (c4641 a b) := tc_col a b (p21121 a b) (p16058 a b) (p16036 a b)
theorem p21123 : (c4641 a b) = (c4646 a b) := tc_sym (p21122 a b)
theorem p21124 : (c4646 a b) = (c4641 a b) := tc_sym (p21123 a b)
theorem p21125 : (c1021 a b) = (c1024 a b) := tc_sym (p21113 a b)
theorem p21126 : (c1021 a b) * TCGen.eval a b TCGen.b = (c216 a b) := tc_cong a b (p21125 a b) (p3047 a b) rfl
theorem p21127 : (c216 a b) * TCGen.eval a b TCGen.B = (c1021 a b) := tc_inv a b (p21126 a b)
theorem p21128 : (c1021 a b) = (c1024 a b) := tc_sym (p21113 a b)
theorem p21129 : (c1022 a b) = (c5354 a b) := tc_col a b (p21128 a b) (p3039 a b) (p20511 a b)
theorem p21130 : (c5354 a b) = (c1022 a b) := tc_sym (p21129 a b)
theorem p21131 : (c1018 a b) = (c1025 a b) := tc_sym (p21117 a b)
theorem p21132 : (c1018 a b) * TCGen.eval a b TCGen.A = (c5347 a b) := tc_cong a b (p21131 a b) (p20493 a b) rfl
theorem p21133 : (c5347 a b) * TCGen.eval a b TCGen.a = (c1018 a b) := tc_inv a b (p21132 a b)
theorem p21134 : (c1018 a b) = (c1025 a b) := tc_sym (p21117 a b)
theorem p21135 : (c1018 a b) * TCGen.eval a b TCGen.B = (c918 a b) := tc_cong a b (p21134 a b) (p3050 a b) rfl
theorem p21136 : (c918 a b) * TCGen.eval a b TCGen.b = (c1018 a b) := tc_inv a b (p21135 a b)
theorem p21137 : (c1114 a b) = (c1125 a b) := tc_sym (p21120 a b)
theorem p21138 : (c1115 a b) = (c1126 a b) := tc_col a b (p21137 a b) (p3301 a b) (p3338 a b)
theorem p21139 : (c1126 a b) = (c1115 a b) := tc_sym (p21138 a b)
theorem p21140 : (c4641 a b) = (c4646 a b) := tc_sym (p21124 a b)
theorem p21141 : (c4641 a b) * TCGen.eval a b TCGen.a = (c1021 a b) := tc_cong a b (p21140 a b) (p16057 a b) rfl
theorem p21142 : (c1021 a b) * TCGen.eval a b TCGen.A = (c4641 a b) := tc_inv a b (p21141 a b)
theorem p21143 : (c4641 a b) = (c4646 a b) := tc_sym (p21124 a b)
theorem p21144 : (c4640 a b) = (c4645 a b) := tc_col a b (p21143 a b) (p16034 a b) (p16056 a b)
theorem p21145 : (c4645 a b) = (c4640 a b) := tc_sym (p21144 a b)
theorem p21146 : (c4641 a b) = (c4646 a b) := tc_sym (p21124 a b)
theorem p21147 : (c4641 a b) * TCGen.eval a b TCGen.b = (c5307 a b) := tc_cong a b (p21146 a b) (p20203 a b) rfl
theorem p21148 : (c5307 a b) * TCGen.eval a b TCGen.B = (c4641 a b) := tc_inv a b (p21147 a b)
theorem p21149 : (c1022 a b) = (c5354 a b) := tc_sym (p21130 a b)
theorem p21150 : (c1041 a b) = (c5353 a b) := tc_col a b (p21149 a b) (p7792 a b) (p20509 a b)
theorem p21151 : (c5353 a b) = (c1041 a b) := tc_sym (p21150 a b)
theorem p21152 : (c1115 a b) = (c1126 a b) := tc_sym (p21139 a b)
theorem p21153 : (c1115 a b) * TCGen.eval a b TCGen.B = (c1127 a b) := tc_cong a b (p21152 a b) (p3340 a b) rfl
theorem p21154 : (c1127 a b) * TCGen.eval a b TCGen.b = (c1115 a b) := tc_inv a b (p21153 a b)
theorem p21155 : (c4640 a b) = (c4645 a b) := tc_sym (p21145 a b)
theorem p21156 : (c4640 a b) * TCGen.eval a b TCGen.b = (c4644 a b) := tc_cong a b (p21155 a b) (p16054 a b) rfl
theorem p21157 : (c4644 a b) * TCGen.eval a b TCGen.B = (c4640 a b) := tc_inv a b (p21156 a b)
theorem p21158 : (c1041 a b) = (c5353 a b) := tc_sym (p21151 a b)
theorem p21159 : (c5286 a b) = (c5352 a b) := tc_col a b (p21158 a b) (p20029 a b) (p20507 a b)
theorem p21160 : (c5352 a b) = (c5286 a b) := tc_sym (p21159 a b)
theorem p21161 : (c5286 a b) = (c5352 a b) := tc_sym (p21160 a b)
theorem p21162 : (c5286 a b) * TCGen.eval a b TCGen.B = (c3957 a b) := tc_cong a b (p21161 a b) (p20505 a b) rfl
theorem p21163 : (c3957 a b) * TCGen.eval a b TCGen.b = (c5286 a b) := tc_inv a b (p21162 a b)
theorem p21164 : (c1114 a b) * TCGen.eval a b TCGen.b = (c5452 a b) := rfl
theorem p21165 : (c5452 a b) * TCGen.eval a b TCGen.B = (c1114 a b) := tc_inv a b (p21164 a b)
theorem p21166 : (c5452 a b) * TCGen.eval a b TCGen.b = (c5453 a b) := rfl
theorem p21167 : (c5453 a b) * TCGen.eval a b TCGen.B = (c5452 a b) := tc_inv a b (p21166 a b)
theorem p21168 : (c5453 a b) * TCGen.eval a b TCGen.a = (c5454 a b) := rfl
theorem p21169 : (c5454 a b) * TCGen.eval a b TCGen.A = (c5453 a b) := tc_inv a b (p21168 a b)
theorem p21170 : (c5454 a b) * TCGen.eval a b TCGen.b = (c5455 a b) := rfl
theorem p21171 : (c5455 a b) * TCGen.eval a b TCGen.B = (c5454 a b) := tc_inv a b (p21170 a b)
theorem p21172 : (c5455 a b) * TCGen.eval a b TCGen.b = (c1099 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c136 a b)) (p1076 a b)) (p3042 a b)) (p3040 a b)) (p3299 a b)) (p21164 a b)) (p21166 a b)) (p21168 a b)) (p21170 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c136 a b)) (p2841 a b)) (p3256 a b)) (p3246 a b)) rfl
theorem p21173 : (c1099 a b) * TCGen.eval a b TCGen.B = (c5455 a b) := tc_inv a b (p21172 a b)
theorem p21174 : (c1114 a b) * TCGen.eval a b TCGen.B = (c5456 a b) := rfl
theorem p21175 : (c5456 a b) * TCGen.eval a b TCGen.b = (c1114 a b) := tc_inv a b (p21174 a b)
theorem p21176 : (c5456 a b) * TCGen.eval a b TCGen.B = (c5457 a b) := rfl
theorem p21178 : (c5457 a b) * TCGen.eval a b TCGen.a = (c5458 a b) := rfl
theorem p21180 : (c5458 a b) * TCGen.eval a b TCGen.B = (c5459 a b) := rfl
theorem p21182 : (c5459 a b) * TCGen.eval a b TCGen.B = (c1099 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c136 a b)) (p1076 a b)) (p2659 a b)) (p21127 a b)) (p3299 a b)) (p21174 a b)) (p21176 a b)) (p21178 a b)) (p21180 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c136 a b)) (p974 a b)) (p3117 a b)) (p3246 a b)) rfl
theorem p21184 : (c4211 a b) * TCGen.eval a b TCGen.a = (c5460 a b) := rfl
theorem p21185 : (c5460 a b) * TCGen.eval a b TCGen.A = (c4211 a b) := tc_inv a b (p21184 a b)
theorem p21186 : (c5460 a b) * TCGen.eval a b TCGen.B = (c5461 a b) := rfl
theorem p21187 : (c5461 a b) * TCGen.eval a b TCGen.b = (c5460 a b) := tc_inv a b (p21186 a b)
theorem p21188 : (c5461 a b) * TCGen.eval a b TCGen.a = (c1141 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c136 a b)) (p1076 a b)) (p3042 a b)) (p3089 a b)) (p18752 a b)) (p19655 a b)) (p19421 a b)) (p14611 a b)) (p14613 a b)) (p14615 a b)) (p14421 a b)) (p21184 a b)) (p21186 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c136 a b)) (p974 a b)) (p976 a b)) (p3372 a b)) rfl
theorem p21189 : (c1141 a b) * TCGen.eval a b TCGen.A = (c5461 a b) := tc_inv a b (p21188 a b)
theorem p21190 : (c1043 a b) * TCGen.eval a b TCGen.b = (c5462 a b) := rfl
theorem p21191 : (c5462 a b) * TCGen.eval a b TCGen.B = (c1043 a b) := tc_inv a b (p21190 a b)
theorem p21192 : (c5462 a b) * TCGen.eval a b TCGen.A = (c5463 a b) := rfl
theorem p21193 : (c5463 a b) * TCGen.eval a b TCGen.a = (c5462 a b) := tc_inv a b (p21192 a b)
theorem p21194 : (c5463 a b) * TCGen.eval a b TCGen.b = (c5464 a b) := rfl
theorem p21195 : (c5464 a b) * TCGen.eval a b TCGen.B = (c5463 a b) := tc_inv a b (p21194 a b)
theorem p21196 : (c5464 a b) * TCGen.eval a b TCGen.a = (c5465 a b) := rfl
theorem p21197 : (c5465 a b) * TCGen.eval a b TCGen.A = (c5464 a b) := tc_inv a b (p21196 a b)
theorem p21198 : (c5465 a b) * TCGen.eval a b TCGen.b = (c5466 a b) := rfl
theorem p21199 : (c5466 a b) * TCGen.eval a b TCGen.B = (c5465 a b) := tc_inv a b (p21198 a b)
theorem p21200 : (c5466 a b) * TCGen.eval a b TCGen.A = (c5467 a b) := rfl
theorem p21201 : (c5467 a b) * TCGen.eval a b TCGen.a = (c5466 a b) := tc_inv a b (p21200 a b)
theorem p21202 : (c5467 a b) * TCGen.eval a b TCGen.b = (c1059 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c136 a b)) (p1076 a b)) (p3042 a b)) (p7792 a b)) (p3095 a b)) (p3097 a b)) (p21190 a b)) (p21192 a b)) (p21194 a b)) (p21196 a b)) (p21198 a b)) (p21200 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c136 a b)) (p2841 a b)) (p3071 a b)) (p3135 a b)) (p3137 a b)) rfl
theorem p21203 : (c1059 a b) * TCGen.eval a b TCGen.B = (c5467 a b) := tc_inv a b (p21202 a b)
theorem p21204 : (c215 a b) * TCGen.eval a b TCGen.b = (c5468 a b) := rfl
theorem p21205 : (c5468 a b) * TCGen.eval a b TCGen.B = (c215 a b) := tc_inv a b (p21204 a b)
theorem p21206 : (c5468 a b) * TCGen.eval a b TCGen.b = (c5469 a b) := rfl
theorem p21207 : (c5469 a b) * TCGen.eval a b TCGen.B = (c5468 a b) := tc_inv a b (p21206 a b)
theorem p21208 : (c5469 a b) * TCGen.eval a b TCGen.b = (c5470 a b) := rfl
theorem p21209 : (c5470 a b) * TCGen.eval a b TCGen.B = (c5469 a b) := tc_inv a b (p21208 a b)
theorem p21210 : (c5470 a b) * TCGen.eval a b TCGen.a = (c5471 a b) := rfl
theorem p21212 : (c5471 a b) * TCGen.eval a b TCGen.b = (c5472 a b) := rfl
theorem p21214 : (c5472 a b) * TCGen.eval a b TCGen.b = (c1141 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c136 a b)) (p1076 a b)) (p3042 a b)) (p3040 a b)) (p21126 a b)) (p557 a b)) (p21204 a b)) (p21206 a b)) (p21208 a b)) (p21210 a b)) (p21212 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c136 a b)) (p2841 a b)) (p3256 a b)) (p3118 a b)) (p976 a b)) (p3372 a b)) rfl
theorem p21215 : (c1141 a b) * TCGen.eval a b TCGen.B = (c5472 a b) := tc_inv a b (p21214 a b)
theorem p21216 : (c214 a b) * TCGen.eval a b TCGen.B = (c5473 a b) := rfl
theorem p21217 : (c5473 a b) * TCGen.eval a b TCGen.b = (c214 a b) := tc_inv a b (p21216 a b)
theorem p21219 : (c378 a b) * TCGen.eval a b TCGen.b = (c5474 a b) := rfl
theorem p21220 : (c5474 a b) * TCGen.eval a b TCGen.B = (c378 a b) := tc_inv a b (p21219 a b)
theorem p21222 : (c5398 a b) * TCGen.eval a b TCGen.b = (c169 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c138 a b)) (p1534 a b)) (p1885 a b)) (p1883 a b)) (p1882 a b)) (p2181 a b)) (p14191 a b)) (p14190 a b)) (p20714 a b)) (p20712 a b)) (p20711 a b)) (path_step a b (path_nil a b (c138 a b)) (p1534 a b)) rfl
theorem p21223 : (c5398 a b) = (c645 a b) := tc_col_i a b (p21222 a b) (p1934 a b) rfl
theorem p21224 : (c645 a b) = (c5398 a b) := tc_sym (p21223 a b)
theorem p21225 : (c5398 a b) = (c645 a b) := tc_sym (p21224 a b)
theorem p21226 : (c645 a b) = (c5398 a b) := tc_sym (p21225 a b)
theorem p21227 : (c709 a b) = (c5397 a b) := tc_col a b (p21226 a b) (p2112 a b) (p20712 a b)
theorem p21228 : (c5397 a b) = (c709 a b) := tc_sym (p21227 a b)
theorem p21229 : (c645 a b) = (c5398 a b) := tc_sym (p21225 a b)
theorem p21230 : (c729 a b) = (c738 a b) := tc_col a b (p21229 a b) (p2158 a b) (p20713 a b)
theorem p21231 : (c738 a b) = (c729 a b) := tc_sym (p21230 a b)
theorem p21232 : (c709 a b) = (c5397 a b) := tc_sym (p21228 a b)
theorem p21233 : (c708 a b) = (c5396 a b) := tc_col a b (p21232 a b) (p2110 a b) (p20710 a b)
theorem p21234 : (c5396 a b) = (c708 a b) := tc_sym (p21233 a b)
theorem p21235 : (c729 a b) = (c738 a b) := tc_sym (p21231 a b)
theorem p21236 : (c827 a b) = (c816 a b) := tc_col a b (p21235 a b) (p2440 a b) (p2414 a b)
theorem p21237 : (c816 a b) = (c827 a b) := tc_sym (p21236 a b)
theorem p21238 : (c827 a b) = (c816 a b) := tc_sym (p21237 a b)
theorem p21239 : (c729 a b) = (c738 a b) := tc_sym (p21231 a b)
theorem p21240 : (c4138 a b) = (c4140 a b) := tc_col a b (p21239 a b) (p14185 a b) (p14191 a b)
theorem p21241 : (c4140 a b) = (c4138 a b) := tc_sym (p21240 a b)
theorem p21242 : (c729 a b) = (c738 a b) := tc_sym (p21231 a b)
theorem p21243 : (c728 a b) = (c623 a b) := tc_col a b (p21242 a b) (p2156 a b) (p2182 a b)
theorem p21244 : (c623 a b) = (c728 a b) := tc_sym (p21243 a b)
theorem p21245 : (c728 a b) = (c623 a b) := tc_sym (p21244 a b)
theorem p21246 : (c708 a b) = (c5396 a b) := tc_sym (p21234 a b)
theorem p21247 : (c708 a b) * TCGen.eval a b TCGen.b = (c5383 a b) := tc_cong a b (p21246 a b) (p20708 a b) rfl
theorem p21248 : (c5383 a b) * TCGen.eval a b TCGen.B = (c708 a b) := tc_inv a b (p21247 a b)
theorem p21249 : (c816 a b) = (c827 a b) := tc_sym (p21238 a b)
theorem p21250 : (c817 a b) = (c828 a b) := tc_col a b (p21249 a b) (p2416 a b) (p2442 a b)
theorem p21251 : (c828 a b) = (c817 a b) := tc_sym (p21250 a b)
theorem p21252 : (c816 a b) = (c827 a b) := tc_sym (p21238 a b)
theorem p21253 : (c816 a b) * TCGen.eval a b TCGen.A = (c729 a b) := tc_cong a b (p21252 a b) (p2441 a b) rfl
theorem p21254 : (c729 a b) * TCGen.eval a b TCGen.a = (c816 a b) := tc_inv a b (p21253 a b)
theorem p21255 : (c4138 a b) = (c4140 a b) := tc_sym (p21241 a b)
theorem p21256 : (c5436 a b) = (c5440 a b) := tc_col a b (p21255 a b) (p21062 a b) (p21074 a b)
theorem p21257 : (c5440 a b) = (c5436 a b) := tc_sym (p21256 a b)
theorem p21258 : (c4138 a b) = (c4140 a b) := tc_sym (p21241 a b)
theorem p21259 : (c4138 a b) * TCGen.eval a b TCGen.b = (c4139 a b) := tc_cong a b (p21258 a b) (p14189 a b) rfl
theorem p21260 : (c4139 a b) * TCGen.eval a b TCGen.B = (c4138 a b) := tc_inv a b (p21259 a b)
theorem p21261 : (c623 a b) = (c728 a b) := tc_sym (p21245 a b)
theorem p21262 : (c621 a b) = (c727 a b) := tc_col a b (p21261 a b) (p1883 a b) (p2154 a b)
theorem p21263 : (c727 a b) = (c621 a b) := tc_sym (p21262 a b)
theorem p21264 : (c623 a b) = (c728 a b) := tc_sym (p21245 a b)
theorem p21265 : (c623 a b) * TCGen.eval a b TCGen.b = (c729 a b) := tc_cong a b (p21264 a b) (p2155 a b) rfl
theorem p21266 : (c729 a b) * TCGen.eval a b TCGen.B = (c623 a b) := tc_inv a b (p21265 a b)
theorem p21267 : (c817 a b) = (c828 a b) := tc_sym (p21251 a b)
theorem p21268 : (c817 a b) * TCGen.eval a b TCGen.B = (c829 a b) := tc_cong a b (p21267 a b) (p2444 a b) rfl
theorem p21269 : (c829 a b) * TCGen.eval a b TCGen.b = (c817 a b) := tc_inv a b (p21268 a b)
theorem p21270 : (c5436 a b) = (c5440 a b) := tc_sym (p21257 a b)
theorem p21271 : (c5436 a b) * TCGen.eval a b TCGen.b = (c5439 a b) := tc_cong a b (p21270 a b) (p21072 a b) rfl
theorem p21273 : (c621 a b) = (c727 a b) := tc_sym (p21263 a b)
theorem p21274 : (c735 a b) = (c726 a b) := tc_col a b (p21273 a b) (p2172 a b) (p2152 a b)
theorem p21275 : (c726 a b) = (c735 a b) := tc_sym (p21274 a b)
theorem p21276 : (c735 a b) = (c726 a b) := tc_sym (p21275 a b)
theorem p21277 : (c726 a b) = (c735 a b) := tc_sym (p21276 a b)
theorem p21278 : (c726 a b) * TCGen.eval a b TCGen.b = (c621 a b) := tc_cong a b (p21277 a b) (p2173 a b) rfl
theorem p21279 : (c621 a b) * TCGen.eval a b TCGen.B = (c726 a b) := tc_inv a b (p21278 a b)
theorem p21280 : (c816 a b) * TCGen.eval a b TCGen.b = (c5475 a b) := rfl
theorem p21281 : (c5475 a b) * TCGen.eval a b TCGen.B = (c816 a b) := tc_inv a b (p21280 a b)
theorem p21282 : (c5475 a b) * TCGen.eval a b TCGen.b = (c5476 a b) := rfl
theorem p21283 : (c5476 a b) * TCGen.eval a b TCGen.B = (c5475 a b) := tc_inv a b (p21282 a b)
theorem p21284 : (c5476 a b) * TCGen.eval a b TCGen.a = (c5477 a b) := rfl
theorem p21285 : (c5477 a b) * TCGen.eval a b TCGen.A = (c5476 a b) := tc_inv a b (p21284 a b)
theorem p21286 : (c5477 a b) * TCGen.eval a b TCGen.b = (c5478 a b) := rfl
theorem p21287 : (c5478 a b) * TCGen.eval a b TCGen.B = (c5477 a b) := tc_inv a b (p21286 a b)
theorem p21288 : (c5478 a b) * TCGen.eval a b TCGen.b = (c802 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c138 a b)) (p1534 a b)) (p1885 a b)) (p21265 a b)) (p21254 a b)) (p21280 a b)) (p21282 a b)) (p21284 a b)) (p21286 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c138 a b)) (p2196 a b)) (p2365 a b)) (p2355 a b)) rfl
theorem p21289 : (c802 a b) * TCGen.eval a b TCGen.B = (c5478 a b) := tc_inv a b (p21288 a b)
theorem p21290 : (c816 a b) * TCGen.eval a b TCGen.B = (c5479 a b) := rfl
theorem p21291 : (c5479 a b) * TCGen.eval a b TCGen.b = (c816 a b) := tc_inv a b (p21290 a b)
theorem p21292 : (c5479 a b) * TCGen.eval a b TCGen.B = (c5480 a b) := rfl
theorem p21293 : (c5480 a b) * TCGen.eval a b TCGen.b = (c5479 a b) := tc_inv a b (p21292 a b)
theorem p21294 : (c5480 a b) * TCGen.eval a b TCGen.a = (c5481 a b) := rfl
theorem p21296 : (c5481 a b) * TCGen.eval a b TCGen.B = (c5482 a b) := rfl
theorem p21297 : (c5482 a b) * TCGen.eval a b TCGen.b = (c5481 a b) := tc_inv a b (p21296 a b)
theorem p21298 : (c5482 a b) * TCGen.eval a b TCGen.B = (c802 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c138 a b)) (p1534 a b)) (p1934 a b)) (p2158 a b)) (p21254 a b)) (p21290 a b)) (p21292 a b)) (p21294 a b)) (p21296 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c138 a b)) (p1985 a b)) (p2267 a b)) (p2355 a b)) rfl
theorem p21299 : (c802 a b) * TCGen.eval a b TCGen.b = (c5482 a b) := tc_inv a b (p21298 a b)
theorem p21300 : (c640 a b) * TCGen.eval a b TCGen.B = (c5483 a b) := rfl
theorem p21301 : (c5483 a b) * TCGen.eval a b TCGen.b = (c640 a b) := tc_inv a b (p21300 a b)
theorem p21302 : (c5483 a b) * TCGen.eval a b TCGen.a = (c5484 a b) := rfl
theorem p21304 : (c5484 a b) * TCGen.eval a b TCGen.b = (c4567 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c138 a b)) (p1534 a b)) (p1885 a b)) (p1922 a b)) (p21300 a b)) (p21302 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c138 a b)) (p1985 a b)) (p1983 a b)) (p2492 a b)) (p18177 a b)) (p8348 a b)) (p8350 a b)) (p3271 a b)) (p15382 a b)) (p15596 a b)) (p15594 a b)) rfl
theorem p21305 : (c4567 a b) * TCGen.eval a b TCGen.B = (c5484 a b) := tc_inv a b (p21304 a b)
theorem p21306 : (c726 a b) * TCGen.eval a b TCGen.a = (c2272 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c138 a b)) (p1534 a b)) (p1885 a b)) (p1883 a b)) (p21279 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c138 a b)) (p1985 a b)) (p2188 a b)) (p2456 a b)) (p17319 a b)) (p6854 a b)) (p8021 a b)) (p6765 a b)) (p7054 a b)) (p2504 a b)) (p1369 a b)) (p7830 a b)) rfl
theorem p21307 : (c726 a b) = (c2271 a b) := tc_col_i a b (p21306 a b) (p7183 a b) rfl
theorem p21308 : (c2271 a b) = (c726 a b) := tc_sym (p21307 a b)
theorem p21309 : (c726 a b) = (c2271 a b) := tc_sym (p21308 a b)
theorem p21310 : (c726 a b) * TCGen.eval a b TCGen.a = (c2272 a b) := tc_cong a b (p21309 a b) (p7182 a b) rfl
theorem p21311 : (c2272 a b) * TCGen.eval a b TCGen.A = (c726 a b) := tc_inv a b (p21310 a b)
theorem p21312 : (c726 a b) = (c2271 a b) := tc_sym (p21308 a b)
theorem p21313 : (c726 a b) * TCGen.eval a b TCGen.A = (c2270 a b) := tc_cong a b (p21312 a b) (p7181 a b) rfl
theorem p21314 : (c2270 a b) * TCGen.eval a b TCGen.a = (c726 a b) := tc_inv a b (p21313 a b)
theorem p21315 : (c726 a b) = (c2271 a b) := tc_sym (p21308 a b)
theorem p21316 : (c725 a b) = (c5277 a b) := tc_col a b (p21315 a b) (p2150 a b) (p20028 a b)
theorem p21317 : (c5277 a b) = (c725 a b) := tc_sym (p21316 a b)
theorem p21318 : (c725 a b) = (c5277 a b) := tc_sym (p21317 a b)
theorem p21319 : (c4775 a b) = (c5278 a b) := tc_col a b (p21318 a b) (p16408 a b) (p19889 a b)
theorem p21320 : (c5278 a b) = (c4775 a b) := tc_sym (p21319 a b)
theorem p21321 : (c725 a b) = (c5277 a b) := tc_sym (p21317 a b)
theorem p21322 : (c725 a b) * TCGen.eval a b TCGen.A = (c3201 a b) := tc_cong a b (p21321 a b) (p19888 a b) rfl
theorem p21323 : (c3201 a b) * TCGen.eval a b TCGen.a = (c725 a b) := tc_inv a b (p21322 a b)
theorem p21324 : (c4775 a b) = (c5278 a b) := tc_sym (p21320 a b)
theorem p21325 : (c4776 a b) = (c5279 a b) := tc_col a b (p21324 a b) (p16410 a b) (p19891 a b)
theorem p21326 : (c5279 a b) = (c4776 a b) := tc_sym (p21325 a b)
theorem p21327 : (c4775 a b) = (c5278 a b) := tc_sym (p21320 a b)
theorem p21328 : (c4775 a b) * TCGen.eval a b TCGen.b = (c5284 a b) := tc_cong a b (p21327 a b) (p20021 a b) rfl
theorem p21329 : (c5284 a b) * TCGen.eval a b TCGen.B = (c4775 a b) := tc_inv a b (p21328 a b)
theorem p21330 : (c4776 a b) = (c5279 a b) := tc_sym (p21326 a b)
theorem p21331 : (c4777 a b) = (c5280 a b) := tc_col a b (p21330 a b) (p16412 a b) (p19893 a b)
theorem p21332 : (c5280 a b) = (c4777 a b) := tc_sym (p21331 a b)
theorem p21333 : (c4777 a b) = (c5280 a b) := tc_sym (p21332 a b)
theorem p21334 : (c4689 a b) = (c5281 a b) := tc_col a b (p21333 a b) (p16414 a b) (p19895 a b)
theorem p21335 : (c5281 a b) = (c4689 a b) := tc_sym (p21334 a b)
theorem p21336 : (c4689 a b) = (c5281 a b) := tc_sym (p21335 a b)
theorem p21337 : (c4029 a b) = (c516 a b) := tc_col a b (p21336 a b) (p16163 a b) (p19897 a b)
theorem p21338 : (c516 a b) = (c4029 a b) := tc_sym (p21337 a b)
theorem p21339 : (c4029 a b) = (c516 a b) := tc_sym (p21338 a b)
theorem p21340 : (c516 a b) = (c4029 a b) := tc_sym (p21339 a b)
theorem p21341 : (c517 a b) = (c4030 a b) := tc_col a b (p21340 a b) (p1447 a b) (p13349 a b)
theorem p21342 : (c4030 a b) = (c517 a b) := tc_sym (p21341 a b)
theorem p21343 : (c516 a b) = (c4029 a b) := tc_sym (p21339 a b)
theorem p21344 : (c516 a b) * TCGen.eval a b TCGen.A = (c4689 a b) := tc_cong a b (p21343 a b) (p16164 a b) rfl
theorem p21345 : (c4689 a b) * TCGen.eval a b TCGen.a = (c516 a b) := tc_inv a b (p21344 a b)
theorem p21346 : (c516 a b) = (c4029 a b) := tc_sym (p21339 a b)
theorem p21347 : (c516 a b) * TCGen.eval a b TCGen.b = (c108 a b) := tc_cong a b (p21346 a b) (p13348 a b) rfl
theorem p21348 : (c108 a b) * TCGen.eval a b TCGen.B = (c516 a b) := tc_inv a b (p21347 a b)
theorem p21349 : (c516 a b) = (c4029 a b) := tc_sym (p21339 a b)
theorem p21350 : (c515 a b) = (c4706 a b) := tc_col a b (p21349 a b) (p1446 a b) (p16204 a b)
theorem p21351 : (c4706 a b) = (c515 a b) := tc_sym (p21350 a b)
theorem p21352 : (c517 a b) = (c4030 a b) := tc_sym (p21342 a b)
theorem p21353 : (c517 a b) * TCGen.eval a b TCGen.a = (c4725 a b) := tc_cong a b (p21352 a b) (p16257 a b) rfl
theorem p21354 : (c4725 a b) * TCGen.eval a b TCGen.A = (c517 a b) := tc_inv a b (p21353 a b)
theorem p21355 : (c517 a b) = (c4030 a b) := tc_sym (p21342 a b)
theorem p21356 : (c518 a b) = (c4031 a b) := tc_col a b (p21355 a b) (p1449 a b) (p13351 a b)
theorem p21357 : (c4031 a b) = (c518 a b) := tc_sym (p21356 a b)
theorem p21358 : (c517 a b) = (c4030 a b) := tc_sym (p21342 a b)
theorem p21359 : (c517 a b) * TCGen.eval a b TCGen.B = (c4816 a b) := tc_cong a b (p21358 a b) (p16513 a b) rfl
theorem p21360 : (c4816 a b) * TCGen.eval a b TCGen.b = (c517 a b) := tc_inv a b (p21359 a b)
theorem p21361 : (c515 a b) = (c4706 a b) := tc_sym (p21351 a b)
theorem p21362 : (c514 a b) = (c4782 a b) := tc_col a b (p21361 a b) (p1444 a b) (p16430 a b)
theorem p21363 : (c4782 a b) = (c514 a b) := tc_sym (p21362 a b)
theorem p21364 : (c515 a b) = (c4706 a b) := tc_sym (p21351 a b)
theorem p21365 : (c515 a b) * TCGen.eval a b TCGen.A = (c4781 a b) := tc_cong a b (p21364 a b) (p16427 a b) rfl
theorem p21366 : (c4781 a b) * TCGen.eval a b TCGen.a = (c515 a b) := tc_inv a b (p21365 a b)
theorem p21367 : (c515 a b) = (c4706 a b) := tc_sym (p21351 a b)
theorem p21368 : (c515 a b) * TCGen.eval a b TCGen.B = (c109 a b) := tc_cong a b (p21367 a b) (p16398 a b) rfl
theorem p21369 : (c109 a b) * TCGen.eval a b TCGen.b = (c515 a b) := tc_inv a b (p21368 a b)
theorem p21370 : (c518 a b) = (c4031 a b) := tc_sym (p21357 a b)
theorem p21371 : (c426 a b) = (c4032 a b) := tc_col a b (p21370 a b) (p1451 a b) (p13353 a b)
theorem p21372 : (c4032 a b) = (c426 a b) := tc_sym (p21371 a b)
theorem p21373 : (c514 a b) = (c4782 a b) := tc_sym (p21363 a b)
theorem p21374 : (c514 a b) * TCGen.eval a b TCGen.a = (c4887 a b) := tc_cong a b (p21373 a b) (p16735 a b) rfl
theorem p21375 : (c4887 a b) * TCGen.eval a b TCGen.A = (c514 a b) := tc_inv a b (p21374 a b)
theorem p21376 : (c514 a b) = (c4782 a b) := tc_sym (p21363 a b)
theorem p21377 : (c513 a b) = (c4868 a b) := tc_col a b (p21376 a b) (p1442 a b) (p16684 a b)
theorem p21378 : (c4868 a b) = (c513 a b) := tc_sym (p21377 a b)
theorem p21379 : (c426 a b) = (c4032 a b) := tc_sym (p21372 a b)
theorem p21380 : (c1911 a b) = (c4033 a b) := tc_col a b (p21379 a b) (p5974 a b) (p13355 a b)
theorem p21381 : (c4033 a b) = (c1911 a b) := tc_sym (p21380 a b)
theorem p21382 : (c513 a b) = (c4868 a b) := tc_sym (p21378 a b)
theorem p21383 : (c505 a b) = (c4867 a b) := tc_col a b (p21382 a b) (p1440 a b) (p16682 a b)
theorem p21384 : (c4867 a b) = (c505 a b) := tc_sym (p21383 a b)
theorem p21385 : (c1911 a b) = (c4033 a b) := tc_sym (p21381 a b)
theorem p21386 : (c1912 a b) = (c4034 a b) := tc_col a b (p21385 a b) (p5976 a b) (p13357 a b)
theorem p21387 : (c4034 a b) = (c1912 a b) := tc_sym (p21386 a b)
theorem p21388 : (c505 a b) = (c4867 a b) := tc_sym (p21384 a b)
theorem p21389 : (c2550 a b) = (c4866 a b) := tc_col a b (p21388 a b) (p12733 a b) (p16680 a b)
theorem p21390 : (c4866 a b) = (c2550 a b) := tc_sym (p21389 a b)
theorem p21391 : (c1912 a b) = (c4034 a b) := tc_sym (p21387 a b)
theorem p21392 : (c1913 a b) = (c4035 a b) := tc_col a b (p21391 a b) (p5978 a b) (p13359 a b)
theorem p21393 : (c4035 a b) = (c1913 a b) := tc_sym (p21392 a b)
theorem p21394 : (c2550 a b) = (c4866 a b) := tc_sym (p21390 a b)
theorem p21395 : (c3783 a b) = (c4865 a b) := tc_col a b (p21394 a b) (p12729 a b) (p16678 a b)
theorem p21396 : (c4865 a b) = (c3783 a b) := tc_sym (p21395 a b)
theorem p21397 : (c1913 a b) = (c4035 a b) := tc_sym (p21393 a b)
theorem p21398 : (c3558 a b) = (c4036 a b) := tc_col a b (p21397 a b) (p19651 a b) (p13361 a b)
theorem p21399 : (c4036 a b) = (c3558 a b) := tc_sym (p21398 a b)
theorem p21400 : (c3783 a b) = (c4865 a b) := tc_sym (p21396 a b)
theorem p21401 : (c3784 a b) = (c4864 a b) := tc_col a b (p21400 a b) (p12491 a b) (p16676 a b)
theorem p21402 : (c4864 a b) = (c3784 a b) := tc_sym (p21401 a b)
theorem p21403 : (c3558 a b) = (c4036 a b) := tc_sym (p21399 a b)
theorem p21404 : (c3557 a b) = (c4037 a b) := tc_col a b (p21403 a b) (p11502 a b) (p13363 a b)
theorem p21405 : (c4037 a b) = (c3557 a b) := tc_sym (p21404 a b)
theorem p21406 : (c3784 a b) = (c4864 a b) := tc_sym (p21402 a b)
theorem p21407 : (c5207 a b) = (c4863 a b) := tc_col a b (p21406 a b) (p18817 a b) (p16674 a b)
theorem p21408 : (c4863 a b) = (c5207 a b) := tc_sym (p21407 a b)
theorem p21409 : (c5207 a b) = (c4863 a b) := tc_sym (p21408 a b)
theorem p21410 : (c3557 a b) = (c4037 a b) := tc_sym (p21405 a b)
theorem p21411 : (c3557 a b) * TCGen.eval a b TCGen.a = (c3951 a b) := tc_cong a b (p21410 a b) (p13365 a b) rfl
theorem p21412 : (c3951 a b) * TCGen.eval a b TCGen.A = (c3557 a b) := tc_inv a b (p21411 a b)
theorem p21413 : (c3557 a b) = (c4037 a b) := tc_sym (p21405 a b)
theorem p21414 : (c3556 a b) = (c5040 a b) := tc_col a b (p21413 a b) (p11500 a b) (p18725 a b)
theorem p21415 : (c5040 a b) = (c3556 a b) := tc_sym (p21414 a b)
theorem p21416 : (c3557 a b) = (c4037 a b) := tc_sym (p21405 a b)
theorem p21417 : (c3557 a b) * TCGen.eval a b TCGen.B = (c4862 a b) := tc_cong a b (p21416 a b) (p18452 a b) rfl
theorem p21418 : (c4862 a b) * TCGen.eval a b TCGen.b = (c3557 a b) := tc_inv a b (p21417 a b)
theorem p21419 : (c4863 a b) = (c5207 a b) := tc_sym (p21409 a b)
theorem p21420 : (c4863 a b) * TCGen.eval a b TCGen.a = (c3784 a b) := tc_cong a b (p21419 a b) (p18816 a b) rfl
theorem p21422 : (c4863 a b) = (c5207 a b) := tc_sym (p21409 a b)
theorem p21423 : (c4863 a b) * TCGen.eval a b TCGen.B = (c3558 a b) := tc_cong a b (p21422 a b) (p19654 a b) rfl
theorem p21424 : (c3558 a b) * TCGen.eval a b TCGen.b = (c4863 a b) := tc_inv a b (p21423 a b)
theorem p21425 : (c3556 a b) = (c5040 a b) := tc_sym (p21415 a b)
theorem p21426 : (c3556 a b) * TCGen.eval a b TCGen.A = (c5039 a b) := tc_cong a b (p21425 a b) (p17171 a b) rfl
theorem p21427 : (c5039 a b) * TCGen.eval a b TCGen.a = (c3556 a b) := tc_inv a b (p21426 a b)
theorem p21428 : (c5483 a b) * TCGen.eval a b TCGen.B = (c5485 a b) := rfl
theorem p21430 : (c5485 a b) * TCGen.eval a b TCGen.B = (c5486 a b) := rfl
theorem p21432 : (c5486 a b) * TCGen.eval a b TCGen.a = (c5487 a b) := rfl
theorem p21434 : (c5487 a b) * TCGen.eval a b TCGen.B = (c5488 a b) := rfl
theorem p21435 : (c5488 a b) * TCGen.eval a b TCGen.b = (c5487 a b) := tc_inv a b (p21434 a b)
theorem p21436 : (c5488 a b) * TCGen.eval a b TCGen.B = (c5426 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c138 a b)) (p1534 a b)) (p1934 a b)) (p2158 a b)) (p21266 a b)) (p1922 a b)) (p21300 a b)) (p21428 a b)) (p21430 a b)) (p21432 a b)) (p21434 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c138 a b)) (p1985 a b)) (p2267 a b)) (p2364 a b)) (p2283 a b)) (p21033 a b)) rfl
theorem p21437 : (c5426 a b) * TCGen.eval a b TCGen.b = (c5488 a b) := tc_inv a b (p21436 a b)
theorem p21438 : (c813 a b) * TCGen.eval a b TCGen.B = (c5489 a b) := rfl
theorem p21439 : (c5489 a b) * TCGen.eval a b TCGen.b = (c813 a b) := tc_inv a b (p21438 a b)
theorem p21441 : (c641 a b) * TCGen.eval a b TCGen.b = (c5490 a b) := rfl
theorem p21442 : (c5490 a b) * TCGen.eval a b TCGen.B = (c641 a b) := tc_inv a b (p21441 a b)
theorem p21444 : (c5330 a b) * TCGen.eval a b TCGen.a = (c2761 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p359 a b)) (p2920 a b)) (p8787 a b)) (p20335 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p8937 a b)) (p8636 a b)) (p9134 a b)) rfl
theorem p21445 : (c2761 a b) * TCGen.eval a b TCGen.A = (c5330 a b) := tc_inv a b (p21444 a b)
theorem p21446 : (c931 a b) * TCGen.eval a b TCGen.a = (c5491 a b) := rfl
theorem p21448 : (c5491 a b) * TCGen.eval a b TCGen.a = (c2630 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p359 a b)) (p361 a b)) (p1875 a b)) (p2869 a b)) (p2753 a b)) (p2874 a b)) (p21446 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p8937 a b)) (p8636 a b)) (p8634 a b)) (p8951 a b)) rfl
theorem p21449 : (c2630 a b) * TCGen.eval a b TCGen.A = (c5491 a b) := tc_inv a b (p21448 a b)
theorem p21450 : (c4520 a b) * TCGen.eval a b TCGen.b = (c2934 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p359 a b)) (p3219 a b)) (p18121 a b)) (p7460 a b)) (p15861 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p358 a b)) (p8732 a b)) (p8865 a b)) (p9001 a b)) (p9363 a b)) (p9630 a b)) rfl
theorem p21451 : (c2934 a b) * TCGen.eval a b TCGen.B = (c4520 a b) := tc_inv a b (p21450 a b)
theorem p21452 : (c1924 a b) * TCGen.eval a b TCGen.a = (c2786 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p359 a b)) (p2920 a b)) (p18118 a b)) (p7460 a b)) (p7462 a b)) (p15836 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p8937 a b)) (p8637 a b)) (p8865 a b)) (p9208 a b)) (p9206 a b)) rfl
theorem p21453 : (c1924 a b) = (c2934 a b) := tc_col_i a b (p21452 a b) (p9630 a b) rfl
theorem p21454 : (c2934 a b) = (c1924 a b) := tc_sym (p21453 a b)
theorem p21455 : (c1924 a b) = (c2934 a b) := tc_sym (p21454 a b)
theorem p21456 : (c1924 a b) * TCGen.eval a b TCGen.a = (c2786 a b) := tc_cong a b (p21455 a b) (p9629 a b) rfl
theorem p21457 : (c2786 a b) * TCGen.eval a b TCGen.A = (c1924 a b) := tc_inv a b (p21456 a b)
theorem p21458 : (c1924 a b) = (c2934 a b) := tc_sym (p21454 a b)
theorem p21459 : (c420 a b) = (c2933 a b) := tc_col a b (p21458 a b) (p15837 a b) (p9628 a b)
theorem p21460 : (c2933 a b) = (c420 a b) := tc_sym (p21459 a b)
theorem p21461 : (c1924 a b) = (c2934 a b) := tc_sym (p21454 a b)
theorem p21462 : (c4521 a b) = (c4520 a b) := tc_col a b (p21461 a b) (p15410 a b) (p21451 a b)
theorem p21463 : (c4520 a b) = (c4521 a b) := tc_sym (p21462 a b)
theorem p21464 : (c4521 a b) = (c4520 a b) := tc_sym (p21463 a b)
theorem p21465 : (c420 a b) = (c2933 a b) := tc_sym (p21460 a b)
theorem p21466 : (c421 a b) = (c2932 a b) := tc_col a b (p21465 a b) (p1154 a b) (p9626 a b)
theorem p21467 : (c2932 a b) = (c421 a b) := tc_sym (p21466 a b)
theorem p21468 : (c4520 a b) = (c4521 a b) := tc_sym (p21464 a b)
theorem p21469 : (c4512 a b) = (c4509 a b) := tc_col a b (p21468 a b) (p15408 a b) (p15412 a b)
theorem p21470 : (c4509 a b) = (c4512 a b) := tc_sym (p21469 a b)
theorem p21471 : (c4512 a b) = (c4509 a b) := tc_sym (p21470 a b)
theorem p21472 : (c4520 a b) = (c4521 a b) := tc_sym (p21464 a b)
theorem p21473 : (c4520 a b) * TCGen.eval a b TCGen.b = (c1924 a b) := tc_cong a b (p21472 a b) (p15411 a b) rfl
theorem p21474 : (c1924 a b) * TCGen.eval a b TCGen.B = (c4520 a b) := tc_inv a b (p21473 a b)
theorem p21475 : (c421 a b) = (c2932 a b) := tc_sym (p21467 a b)
theorem p21476 : (c519 a b) = (c2931 a b) := tc_col a b (p21475 a b) (p1453 a b) (p9624 a b)
theorem p21477 : (c2931 a b) = (c519 a b) := tc_sym (p21476 a b)
theorem p21478 : (c4509 a b) = (c4512 a b) := tc_sym (p21471 a b)
theorem p21479 : (c4509 a b) * TCGen.eval a b TCGen.A = (c4520 a b) := tc_cong a b (p21478 a b) (p15409 a b) rfl
theorem p21480 : (c4520 a b) * TCGen.eval a b TCGen.a = (c4509 a b) := tc_inv a b (p21479 a b)
theorem p21481 : (c4509 a b) = (c4512 a b) := tc_sym (p21471 a b)
theorem p21482 : (c4508 a b) = (c4360 a b) := tc_col a b (p21481 a b) (p15347 a b) (p15356 a b)
theorem p21483 : (c4360 a b) = (c4508 a b) := tc_sym (p21482 a b)
theorem p21484 : (c4508 a b) = (c4360 a b) := tc_sym (p21483 a b)
theorem p21485 : (c519 a b) = (c2931 a b) := tc_sym (p21477 a b)
theorem p21486 : (c1433 a b) = (c2930 a b) := tc_col a b (p21485 a b) (p15970 a b) (p9622 a b)
theorem p21487 : (c2930 a b) = (c1433 a b) := tc_sym (p21486 a b)
theorem p21488 : (c4360 a b) = (c4508 a b) := tc_sym (p21484 a b)
theorem p21489 : (c4402 a b) = (c4507 a b) := tc_col a b (p21488 a b) (p15055 a b) (p15345 a b)
theorem p21490 : (c4507 a b) = (c4402 a b) := tc_sym (p21489 a b)
theorem p21491 : (c4360 a b) = (c4508 a b) := tc_sym (p21484 a b)
theorem p21492 : (c4360 a b) * TCGen.eval a b TCGen.B = (c4509 a b) := tc_cong a b (p21491 a b) (p15346 a b) rfl
theorem p21494 : (c1433 a b) = (c2930 a b) := tc_sym (p21487 a b)
theorem p21495 : (c1434 a b) = (c2929 a b) := tc_col a b (p21494 a b) (p4306 a b) (p9620 a b)
theorem p21496 : (c2929 a b) = (c1434 a b) := tc_sym (p21495 a b)
theorem p21497 : (c4402 a b) = (c4507 a b) := tc_sym (p21490 a b)
theorem p21498 : (c4513 a b) = (c4506 a b) := tc_col a b (p21497 a b) (p15358 a b) (p15343 a b)
theorem p21499 : (c4506 a b) = (c4513 a b) := tc_sym (p21498 a b)
theorem p21500 : (c4513 a b) = (c4506 a b) := tc_sym (p21499 a b)
theorem p21501 : (c1434 a b) = (c2929 a b) := tc_sym (p21496 a b)
theorem p21502 : (c1435 a b) = (c2928 a b) := tc_col a b (p21501 a b) (p4308 a b) (p9618 a b)
theorem p21503 : (c2928 a b) = (c1435 a b) := tc_sym (p21502 a b)
theorem p21504 : (c4506 a b) = (c4513 a b) := tc_sym (p21500 a b)
theorem p21505 : (c4506 a b) * TCGen.eval a b TCGen.B = (c4402 a b) := tc_cong a b (p21504 a b) (p15359 a b) rfl
theorem p21506 : (c4402 a b) * TCGen.eval a b TCGen.b = (c4506 a b) := tc_inv a b (p21505 a b)
theorem p21507 : (c1435 a b) = (c2928 a b) := tc_sym (p21503 a b)
theorem p21508 : (c1436 a b) = (c2927 a b) := tc_col a b (p21507 a b) (p4310 a b) (p9616 a b)
theorem p21509 : (c2927 a b) = (c1436 a b) := tc_sym (p21508 a b)
theorem p21510 : (c1436 a b) = (c2927 a b) := tc_sym (p21509 a b)
theorem p21511 : (c1436 a b) * TCGen.eval a b TCGen.A = (c1541 a b) := tc_cong a b (p21510 a b) (p9614 a b) rfl
theorem p21512 : (c1541 a b) * TCGen.eval a b TCGen.a = (c1436 a b) := tc_inv a b (p21511 a b)
theorem p21513 : (c3499 a b) * TCGen.eval a b TCGen.a = (c5492 a b) := rfl
theorem p21514 : (c5492 a b) * TCGen.eval a b TCGen.A = (c3499 a b) := tc_inv a b (p21513 a b)
theorem p21515 : (c5492 a b) * TCGen.eval a b TCGen.a = (c5493 a b) := rfl
theorem p21516 : (c5493 a b) * TCGen.eval a b TCGen.A = (c5492 a b) := tc_inv a b (p21515 a b)
theorem p21517 : (c5493 a b) * TCGen.eval a b TCGen.B = (c5494 a b) := rfl
theorem p21518 : (c5494 a b) * TCGen.eval a b TCGen.b = (c5493 a b) := tc_inv a b (p21517 a b)
theorem p21519 : (c5494 a b) * TCGen.eval a b TCGen.a = (c2621 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p359 a b)) (p361 a b)) (p2646 a b)) (p2761 a b)) (p2765 a b)) (p2789 a b)) (p20110 a b)) (p11271 a b)) (p11269 a b)) (p21513 a b)) (p21515 a b)) (p21517 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p8937 a b)) (p8636 a b)) (p8634 a b)) rfl
theorem p21520 : (c2621 a b) * TCGen.eval a b TCGen.A = (c5494 a b) := tc_inv a b (p21519 a b)
theorem p21521 : (c902 a b) * TCGen.eval a b TCGen.b = (c5495 a b) := rfl
theorem p21522 : (c5495 a b) * TCGen.eval a b TCGen.B = (c902 a b) := tc_inv a b (p21521 a b)
theorem p21523 : (c5495 a b) * TCGen.eval a b TCGen.a = (c5496 a b) := rfl
theorem p21524 : (c5496 a b) * TCGen.eval a b TCGen.A = (c5495 a b) := tc_inv a b (p21523 a b)
theorem p21525 : (c5496 a b) * TCGen.eval a b TCGen.a = (c5497 a b) := rfl
theorem p21526 : (c5497 a b) * TCGen.eval a b TCGen.A = (c5496 a b) := tc_inv a b (p21525 a b)
theorem p21527 : (c5497 a b) * TCGen.eval a b TCGen.b = (c2652 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p359 a b)) (p361 a b)) (p363 a b)) (p1903 a b)) (p2663 a b)) (p2665 a b)) (p2667 a b)) (p21521 a b)) (p21523 a b)) (p21525 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p358 a b)) (p8732 a b)) (p8865 a b)) (p13302 a b)) (p8801 a b)) rfl
theorem p21528 : (c2652 a b) * TCGen.eval a b TCGen.B = (c5497 a b) := tc_inv a b (p21527 a b)
theorem p21529 : (c961 a b) * TCGen.eval a b TCGen.A = (c5498 a b) := rfl
theorem p21530 : (c5498 a b) * TCGen.eval a b TCGen.a = (c961 a b) := tc_inv a b (p21529 a b)
theorem p21531 : (c961 a b) * TCGen.eval a b TCGen.a = (c5499 a b) := rfl
theorem p21532 : (c5499 a b) * TCGen.eval a b TCGen.A = (c961 a b) := tc_inv a b (p21531 a b)
theorem p21533 : (c5499 a b) * TCGen.eval a b TCGen.B = (c2347 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p359 a b)) (p361 a b)) (p1875 a b)) (p1873 a b)) (p1872 a b)) (p2869 a b)) (p2889 a b)) (p21529 a b)) (p21530 a b)) (p21531 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p359 a b)) (p3219 a b)) (p18109 a b)) (p18111 a b)) (p18112 a b)) rfl
theorem p21534 : (c2347 a b) * TCGen.eval a b TCGen.b = (c5499 a b) := tc_inv a b (p21533 a b)
theorem p21535 : (c901 a b) * TCGen.eval a b TCGen.B = (c5500 a b) := rfl
theorem p21536 : (c5500 a b) * TCGen.eval a b TCGen.b = (c901 a b) := tc_inv a b (p21535 a b)
theorem p21537 : (c5500 a b) * TCGen.eval a b TCGen.B = (c5501 a b) := rfl
theorem p21538 : (c5501 a b) * TCGen.eval a b TCGen.b = (c5500 a b) := tc_inv a b (p21537 a b)
theorem p21539 : (c5501 a b) * TCGen.eval a b TCGen.a = (c5502 a b) := rfl
theorem p21541 : (c5502 a b) * TCGen.eval a b TCGen.a = (c5503 a b) := rfl
theorem p21543 : (c5503 a b) * TCGen.eval a b TCGen.B = (c5504 a b) := rfl
theorem p21544 : (c5504 a b) * TCGen.eval a b TCGen.b = (c5503 a b) := tc_inv a b (p21543 a b)
theorem p21545 : (c5504 a b) * TCGen.eval a b TCGen.B = (c2651 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p359 a b)) (p361 a b)) (p1875 a b)) (p2862 a b)) (p2663 a b)) (p2665 a b)) (p21535 a b)) (p21537 a b)) (p21539 a b)) (p21541 a b)) (p21543 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p8937 a b)) (p8637 a b)) (p8865 a b)) (p13302 a b)) rfl
theorem p21546 : (c2651 a b) * TCGen.eval a b TCGen.b = (c5504 a b) := tc_inv a b (p21545 a b)
theorem p21547 : (c5292 a b) * TCGen.eval a b TCGen.a = (c5505 a b) := rfl
theorem p21548 : (c5505 a b) * TCGen.eval a b TCGen.A = (c5292 a b) := tc_inv a b (p21547 a b)
theorem p21549 : (c5505 a b) * TCGen.eval a b TCGen.B = (c5506 a b) := rfl
theorem p21550 : (c5506 a b) * TCGen.eval a b TCGen.b = (c5505 a b) := tc_inv a b (p21549 a b)
theorem p21551 : (c5506 a b) * TCGen.eval a b TCGen.a = (c2758 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p359 a b)) (p3219 a b)) (p3217 a b)) (p3215 a b)) (p18018 a b)) (p7051 a b)) (p7496 a b)) (p7504 a b)) (p20052 a b)) (p20054 a b)) (p21547 a b)) (p21549 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p8937 a b)) (p8636 a b)) (p9126 a b)) rfl
theorem p21552 : (c2758 a b) * TCGen.eval a b TCGen.A = (c5506 a b) := tc_inv a b (p21551 a b)
theorem p21553 : (c5499 a b) * TCGen.eval a b TCGen.a = (c5507 a b) := rfl
theorem p21555 : (c5507 a b) * TCGen.eval a b TCGen.b = (c5508 a b) := rfl
theorem p21556 : (c5508 a b) * TCGen.eval a b TCGen.B = (c5507 a b) := tc_inv a b (p21555 a b)
theorem p21557 : (c5508 a b) * TCGen.eval a b TCGen.A = (c5509 a b) := rfl
theorem p21558 : (c5509 a b) * TCGen.eval a b TCGen.a = (c5508 a b) := tc_inv a b (p21557 a b)
theorem p21559 : (c5509 a b) * TCGen.eval a b TCGen.b = (c5510 a b) := rfl
theorem p21560 : (c5510 a b) * TCGen.eval a b TCGen.B = (c5509 a b) := tc_inv a b (p21559 a b)
theorem p21561 : (c5510 a b) * TCGen.eval a b TCGen.a = (c5511 a b) := rfl
theorem p21562 : (c5511 a b) * TCGen.eval a b TCGen.A = (c5510 a b) := tc_inv a b (p21561 a b)
theorem p21563 : (c5511 a b) * TCGen.eval a b TCGen.b = (c2833 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p359 a b)) (p3219 a b)) (p18109 a b)) (p21534 a b)) (p21553 a b)) (p21555 a b)) (p21557 a b)) (p21559 a b)) (p21561 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p358 a b)) (p133 a b)) (p8723 a b)) (p973 a b)) (p9167 a b)) (p9322 a b)) rfl
theorem p21564 : (c2833 a b) * TCGen.eval a b TCGen.B = (c5511 a b) := tc_inv a b (p21563 a b)
theorem p21565 : (c3472 a b) * TCGen.eval a b TCGen.a = (c5512 a b) := rfl
theorem p21566 : (c5512 a b) * TCGen.eval a b TCGen.A = (c3472 a b) := tc_inv a b (p21565 a b)
theorem p21567 : (c5512 a b) * TCGen.eval a b TCGen.b = (c5513 a b) := rfl
theorem p21569 : (c5513 a b) * TCGen.eval a b TCGen.A = (c5514 a b) := rfl
theorem p21571 : (c5514 a b) * TCGen.eval a b TCGen.B = (c5515 a b) := rfl
theorem p21573 : (c5515 a b) * TCGen.eval a b TCGen.a = (c5516 a b) := rfl
theorem p21575 : (c5516 a b) * TCGen.eval a b TCGen.b = (c5517 a b) := rfl
theorem p21577 : (c5517 a b) * TCGen.eval a b TCGen.A = (c5518 a b) := rfl
theorem p21579 : (c5518 a b) * TCGen.eval a b TCGen.B = (c5519 a b) := rfl
theorem p21581 : (c5519 a b) * TCGen.eval a b TCGen.a = (c2696 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p359 a b)) (p3219 a b)) (p18109 a b)) (p18114 a b)) (p21565 a b)) (p21567 a b)) (p21569 a b)) (p21571 a b)) (p21573 a b)) (p21575 a b)) (p21577 a b)) (p21579 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p8937 a b)) (p8943 a b)) (p8963 a b)) rfl
theorem p21583 : (c2723 a b) * TCGen.eval a b TCGen.b = (c5520 a b) := rfl
theorem p21584 : (c5520 a b) * TCGen.eval a b TCGen.B = (c2723 a b) := tc_inv a b (p21583 a b)
theorem p21585 : (c5520 a b) * TCGen.eval a b TCGen.b = (c5521 a b) := rfl
theorem p21586 : (c5521 a b) * TCGen.eval a b TCGen.B = (c5520 a b) := tc_inv a b (p21585 a b)
theorem p21587 : (c5521 a b) * TCGen.eval a b TCGen.a = (c5522 a b) := rfl
theorem p21588 : (c5522 a b) * TCGen.eval a b TCGen.A = (c5521 a b) := tc_inv a b (p21587 a b)
theorem p21589 : (c5522 a b) * TCGen.eval a b TCGen.b = (c2757 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p359 a b)) (p3219 a b)) (p18121 a b)) (p18117 a b)) (p8787 a b)) (p9037 a b)) (p21583 a b)) (p21585 a b)) (p21587 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c143 a b)) (p358 a b)) (p8732 a b)) (p8638 a b)) (p8636 a b)) (p9126 a b)) (p9124 a b)) rfl
theorem p21590 : (c2757 a b) * TCGen.eval a b TCGen.B = (c5522 a b) := tc_inv a b (p21589 a b)
theorem p21591 : (c2761 a b) * TCGen.eval a b TCGen.a = (c5523 a b) := rfl
theorem p21592 : (c5523 a b) * TCGen.eval a b TCGen.A = (c2761 a b) := tc_inv a b (p21591 a b)
theorem p21594 : (c5330 a b) * TCGen.eval a b TCGen.B = (c5524 a b) := rfl
theorem p21595 : (c5524 a b) * TCGen.eval a b TCGen.b = (c5330 a b) := tc_inv a b (p21594 a b)
theorem p21597 : (c2794 a b) * TCGen.eval a b TCGen.b = (c5525 a b) := rfl
theorem p21599 : (c5525 a b) * TCGen.eval a b TCGen.a = (c5526 a b) := rfl
theorem p21600 : (c5526 a b) * TCGen.eval a b TCGen.A = (c5525 a b) := tc_inv a b (p21599 a b)
theorem p21601 : (c5526 a b) * TCGen.eval a b TCGen.a = (c5527 a b) := rfl
theorem p21602 : (c5527 a b) * TCGen.eval a b TCGen.A = (c5526 a b) := tc_inv a b (p21601 a b)
theorem p21603 : (c5527 a b) * TCGen.eval a b TCGen.b = (c972 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p361 a b)) (p2646 a b)) (p3019 a b)) (p9053 a b)) (p9228 a b)) (p21597 a b)) (p21599 a b)) (p21601 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p2920 a b)) (p2918 a b)) (p2915 a b)) rfl
theorem p21604 : (c972 a b) * TCGen.eval a b TCGen.B = (c5527 a b) := tc_inv a b (p21603 a b)
theorem p21605 : (c932 a b) * TCGen.eval a b TCGen.B = (c5528 a b) := rfl
theorem p21606 : (c5528 a b) * TCGen.eval a b TCGen.b = (c932 a b) := tc_inv a b (p21605 a b)
theorem p21607 : (c5528 a b) * TCGen.eval a b TCGen.a = (c5529 a b) := rfl
theorem p21608 : (c5529 a b) * TCGen.eval a b TCGen.A = (c5528 a b) := tc_inv a b (p21607 a b)
theorem p21609 : (c5529 a b) * TCGen.eval a b TCGen.a = (c5530 a b) := rfl
theorem p21610 : (c5530 a b) * TCGen.eval a b TCGen.A = (c5529 a b) := tc_inv a b (p21609 a b)
theorem p21611 : (c5530 a b) * TCGen.eval a b TCGen.B = (c2767 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p361 a b)) (p2646 a b)) (p2761 a b)) (p2765 a b)) (p2789 a b)) (p21605 a b)) (p21607 a b)) (p21609 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p3219 a b)) (p18109 a b)) (p18111 a b)) rfl
theorem p21612 : (c2767 a b) * TCGen.eval a b TCGen.b = (c5530 a b) := tc_inv a b (p21611 a b)
theorem p21613 : (c1018 a b) * TCGen.eval a b TCGen.a = (c5531 a b) := rfl
theorem p21614 : (c5531 a b) * TCGen.eval a b TCGen.A = (c1018 a b) := tc_inv a b (p21613 a b)
theorem p21615 : (c5531 a b) * TCGen.eval a b TCGen.b = (c2349 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p361 a b)) (p363 a b)) (p1903 a b)) (p2663 a b)) (p2745 a b)) (p21136 a b)) (p21613 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p2920 a b)) (p18118 a b)) (p7459 a b)) (p7558 a b)) rfl
theorem p21617 : (c5531 a b) * TCGen.eval a b TCGen.B = (c491 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p361 a b)) (p1875 a b)) (p2862 a b)) (p2663 a b)) (p2971 a b)) (p3031 a b)) (p21613 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p3219 a b)) (p18121 a b)) (p7459 a b)) (p7457 a b)) rfl
theorem p21618 : (c5531 a b) = (c1495 a b) := tc_col_i a b (p21617 a b) (p7368 a b) rfl
theorem p21619 : (c1495 a b) = (c5531 a b) := tc_sym (p21618 a b)
theorem p21620 : (c5531 a b) = (c1495 a b) := tc_sym (p21619 a b)
theorem p21621 : (c1495 a b) = (c5531 a b) := tc_sym (p21620 a b)
theorem p21622 : (c2274 a b) = (c1018 a b) := tc_col a b (p21621 a b) (p7191 a b) (p21614 a b)
theorem p21623 : (c1018 a b) = (c2274 a b) := tc_sym (p21622 a b)
theorem p21624 : (c2274 a b) = (c1018 a b) := tc_sym (p21623 a b)
theorem p21625 : (c1495 a b) = (c5531 a b) := tc_sym (p21620 a b)
theorem p21626 : (c2338 a b) = (c2349 a b) := tc_col a b (p21625 a b) (p7532 a b) (p21615 a b)
theorem p21627 : (c2349 a b) = (c2338 a b) := tc_sym (p21626 a b)
theorem p21628 : (c1018 a b) = (c2274 a b) := tc_sym (p21624 a b)
theorem p21629 : (c1018 a b) * TCGen.eval a b TCGen.a = (c1495 a b) := tc_cong a b (p21628 a b) (p7190 a b) rfl
theorem p21630 : (c1495 a b) * TCGen.eval a b TCGen.A = (c1018 a b) := tc_inv a b (p21629 a b)
theorem p21631 : (c1018 a b) = (c2274 a b) := tc_sym (p21624 a b)
theorem p21632 : (c5347 a b) = (c2273 a b) := tc_col a b (p21631 a b) (p21132 a b) (p7189 a b)
theorem p21633 : (c2273 a b) = (c5347 a b) := tc_sym (p21632 a b)
theorem p21634 : (c5347 a b) = (c2273 a b) := tc_sym (p21633 a b)
theorem p21635 : (c2338 a b) = (c2349 a b) := tc_sym (p21627 a b)
theorem p21636 : (c2339 a b) = (c2350 a b) := tc_col a b (p21635 a b) (p7534 a b) (p7560 a b)
theorem p21637 : (c2350 a b) = (c2339 a b) := tc_sym (p21636 a b)
theorem p21638 : (c2338 a b) = (c2349 a b) := tc_sym (p21627 a b)
theorem p21639 : (c2465 a b) = (c2458 a b) := tc_col a b (p21638 a b) (p8097 a b) (p8079 a b)
theorem p21640 : (c2458 a b) = (c2465 a b) := tc_sym (p21639 a b)
theorem p21641 : (c2465 a b) = (c2458 a b) := tc_sym (p21640 a b)
theorem p21642 : (c2338 a b) = (c2349 a b) := tc_sym (p21627 a b)
theorem p21643 : (c2338 a b) * TCGen.eval a b TCGen.b = (c2325 a b) := tc_cong a b (p21642 a b) (p7559 a b) rfl
theorem p21644 : (c2325 a b) * TCGen.eval a b TCGen.B = (c2338 a b) := tc_inv a b (p21643 a b)
theorem p21645 : (c2273 a b) = (c5347 a b) := tc_sym (p21634 a b)
theorem p21646 : (c2273 a b) * TCGen.eval a b TCGen.a = (c1018 a b) := tc_cong a b (p21645 a b) (p21133 a b) rfl
theorem p21647 : (c1018 a b) * TCGen.eval a b TCGen.A = (c2273 a b) := tc_inv a b (p21646 a b)
theorem p21648 : (c2273 a b) = (c5347 a b) := tc_sym (p21634 a b)
theorem p21649 : (c2273 a b) * TCGen.eval a b TCGen.B = (c5346 a b) := tc_cong a b (p21648 a b) (p20491 a b) rfl
theorem p21650 : (c5346 a b) * TCGen.eval a b TCGen.b = (c2273 a b) := tc_inv a b (p21649 a b)
theorem p21651 : (c2339 a b) = (c2350 a b) := tc_sym (p21637 a b)
theorem p21652 : (c2340 a b) = (c2351 a b) := tc_col a b (p21651 a b) (p7536 a b) (p7562 a b)
theorem p21653 : (c2351 a b) = (c2340 a b) := tc_sym (p21652 a b)
theorem p21654 : (c2458 a b) = (c2465 a b) := tc_sym (p21641 a b)
theorem p21655 : (c2458 a b) * TCGen.eval a b TCGen.a = (c2338 a b) := tc_cong a b (p21654 a b) (p8096 a b) rfl
theorem p21656 : (c2338 a b) * TCGen.eval a b TCGen.A = (c2458 a b) := tc_inv a b (p21655 a b)
theorem p21660 : (c2340 a b) = (c2351 a b) := tc_sym (p21653 a b)
theorem p21661 : (c2340 a b) * TCGen.eval a b TCGen.B = (c2352 a b) := tc_cong a b (p21660 a b) (p7564 a b) rfl
theorem p21662 : (c2352 a b) * TCGen.eval a b TCGen.b = (c2340 a b) := tc_inv a b (p21661 a b)
theorem p21666 : (c2666 a b) * TCGen.eval a b TCGen.a = (c5532 a b) := rfl
theorem p21668 : (c5532 a b) * TCGen.eval a b TCGen.b = (c5533 a b) := rfl
theorem p21670 : (c5533 a b) * TCGen.eval a b TCGen.a = (c5534 a b) := rfl
theorem p21672 : (c5534 a b) * TCGen.eval a b TCGen.a = (c5329 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p361 a b)) (p2646 a b)) (p8751 a b)) (p8937 a b)) (p8943 a b)) (p8855 a b)) (p21666 a b)) (p21668 a b)) (p21670 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p2920 a b)) (p2918 a b)) (p2915 a b)) (p7763 a b)) (p20335 a b)) (p20333 a b)) rfl
theorem p21673 : (c5329 a b) * TCGen.eval a b TCGen.A = (c5534 a b) := tc_inv a b (p21672 a b)
theorem p21674 : (c2731 a b) * TCGen.eval a b TCGen.a = (c3484 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p361 a b)) (p2646 a b)) (p3019 a b)) (p9024 a b)) (p9023 a b)) (p9053 a b)) (p9055 a b)) (p9057 a b)) (p9058 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p361 a b)) (p1875 a b)) (p1873 a b)) (p1871 a b)) (p1870 a b)) (p11231 a b)) rfl
theorem p21675 : (c3484 a b) * TCGen.eval a b TCGen.A = (c2731 a b) := tc_inv a b (p21674 a b)
theorem p21676 : (c1014 a b) * TCGen.eval a b TCGen.a = (c5535 a b) := rfl
theorem p21677 : (c5535 a b) * TCGen.eval a b TCGen.A = (c1014 a b) := tc_inv a b (p21676 a b)
theorem p21678 : (c5535 a b) * TCGen.eval a b TCGen.a = (c5536 a b) := rfl
theorem p21680 : (c5536 a b) * TCGen.eval a b TCGen.b = (c5537 a b) := rfl
theorem p21681 : (c5537 a b) * TCGen.eval a b TCGen.B = (c5536 a b) := tc_inv a b (p21680 a b)
theorem p21682 : (c5537 a b) * TCGen.eval a b TCGen.b = (c5538 a b) := rfl
theorem p21683 : (c5538 a b) * TCGen.eval a b TCGen.B = (c5537 a b) := tc_inv a b (p21682 a b)
theorem p21684 : (c5538 a b) * TCGen.eval a b TCGen.a = (c5539 a b) := rfl
theorem p21686 : (c5539 a b) * TCGen.eval a b TCGen.a = (c5540 a b) := rfl
theorem p21688 : (c5540 a b) * TCGen.eval a b TCGen.b = (c5541 a b) := rfl
theorem p21689 : (c5541 a b) * TCGen.eval a b TCGen.B = (c5540 a b) := tc_inv a b (p21688 a b)
theorem p21690 : (c5541 a b) * TCGen.eval a b TCGen.b = (c2345 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p361 a b)) (p2646 a b)) (p3019 a b)) (p3021 a b)) (p21676 a b)) (p21678 a b)) (p21680 a b)) (p21682 a b)) (p21684 a b)) (p21686 a b)) (p21688 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p2920 a b)) (p18118 a b)) (p7459 a b)) (p7548 a b)) rfl
theorem p21691 : (c2345 a b) * TCGen.eval a b TCGen.B = (c5541 a b) := tc_inv a b (p21690 a b)
theorem p21692 : (c5536 a b) * TCGen.eval a b TCGen.B = (c5542 a b) := rfl
theorem p21693 : (c5542 a b) * TCGen.eval a b TCGen.b = (c5536 a b) := tc_inv a b (p21692 a b)
theorem p21694 : (c5542 a b) * TCGen.eval a b TCGen.B = (c5543 a b) := rfl
theorem p21695 : (c5543 a b) * TCGen.eval a b TCGen.b = (c5542 a b) := tc_inv a b (p21694 a b)
theorem p21696 : (c5543 a b) * TCGen.eval a b TCGen.a = (c5544 a b) := rfl
theorem p21697 : (c5544 a b) * TCGen.eval a b TCGen.A = (c5543 a b) := tc_inv a b (p21696 a b)
theorem p21698 : (c5544 a b) * TCGen.eval a b TCGen.a = (c5545 a b) := rfl
theorem p21699 : (c5545 a b) * TCGen.eval a b TCGen.A = (c5544 a b) := tc_inv a b (p21698 a b)
theorem p21700 : (c5545 a b) * TCGen.eval a b TCGen.B = (c5546 a b) := rfl
theorem p21701 : (c5546 a b) * TCGen.eval a b TCGen.b = (c5545 a b) := tc_inv a b (p21700 a b)
theorem p21702 : (c5546 a b) * TCGen.eval a b TCGen.B = (c2345 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p361 a b)) (p2646 a b)) (p2761 a b)) (p5860 a b)) (p21676 a b)) (p21678 a b)) (p21692 a b)) (p21694 a b)) (p21696 a b)) (p21698 a b)) (p21700 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p3219 a b)) (p18121 a b)) (p7459 a b)) (p7548 a b)) rfl
theorem p21703 : (c2345 a b) * TCGen.eval a b TCGen.b = (c5546 a b) := tc_inv a b (p21702 a b)
theorem p21704 : (c5499 a b) * TCGen.eval a b TCGen.b = (c5547 a b) := rfl
theorem p21706 : (c5547 a b) * TCGen.eval a b TCGen.b = (c3472 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p361 a b)) (p363 a b)) (p1903 a b)) (p2863 a b)) (p2869 a b)) (p2879 a b)) (p2881 a b)) (p15587 a b)) (p21531 a b)) (p21704 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c144 a b)) (p2920 a b)) (p18118 a b)) (p18120 a b)) (p18109 a b)) (p18114 a b)) rfl
theorem p21707 : (c3472 a b) * TCGen.eval a b TCGen.B = (c5547 a b) := tc_inv a b (p21706 a b)
theorem p21708 : (c2667 a b) * TCGen.eval a b TCGen.a = (c5548 a b) := rfl
theorem p21709 : (c5548 a b) * TCGen.eval a b TCGen.A = (c2667 a b) := tc_inv a b (p21708 a b)
theorem p21710 : (c5548 a b) * TCGen.eval a b TCGen.a = (c616 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p2646 a b)) (p8751 a b)) (p8937 a b)) (p8943 a b)) (p8855 a b)) (p8857 a b)) (p21708 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p1875 a b)) (p1873 a b)) (p1871 a b)) (p1869 a b)) rfl
theorem p21711 : (c616 a b) * TCGen.eval a b TCGen.A = (c5548 a b) := tc_inv a b (p21710 a b)
theorem p21712 : (c1014 a b) * TCGen.eval a b TCGen.A = (c5549 a b) := rfl
theorem p21713 : (c5549 a b) * TCGen.eval a b TCGen.a = (c1014 a b) := tc_inv a b (p21712 a b)
theorem p21715 : (c5535 a b) * TCGen.eval a b TCGen.b = (c5550 a b) := rfl
theorem p21717 : (c5550 a b) * TCGen.eval a b TCGen.b = (c5551 a b) := rfl
theorem p21719 : (c5551 a b) * TCGen.eval a b TCGen.a = (c3480 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p2646 a b)) (p3019 a b)) (p3021 a b)) (p21676 a b)) (p21715 a b)) (p21717 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p1875 a b)) (p2862 a b)) (p2743 a b)) (p2999 a b)) (p11218 a b)) rfl
theorem p21720 : (c3480 a b) * TCGen.eval a b TCGen.A = (c5551 a b) := tc_inv a b (p21719 a b)
theorem p21721 : (c5535 a b) * TCGen.eval a b TCGen.B = (c5552 a b) := rfl
theorem p21723 : (c5552 a b) * TCGen.eval a b TCGen.B = (c5551 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p2646 a b)) (p2761 a b)) (p5860 a b)) (p21676 a b)) (p21721 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p363 a b)) (p1903 a b)) (p2743 a b)) (p2953 a b)) (p11215 a b)) (p21720 a b)) rfl
theorem p21724 : (c5551 a b) * TCGen.eval a b TCGen.b = (c5552 a b) := tc_inv a b (p21723 a b)
theorem p21725 : (c5135 a b) * TCGen.eval a b TCGen.a = (c5553 a b) := rfl
theorem p21726 : (c5553 a b) * TCGen.eval a b TCGen.A = (c5135 a b) := tc_inv a b (p21725 a b)
theorem p21727 : (c5553 a b) * TCGen.eval a b TCGen.a = (c5554 a b) := rfl
theorem p21729 : (c5554 a b) * TCGen.eval a b TCGen.a = (c5555 a b) := rfl
theorem p21730 : (c5555 a b) * TCGen.eval a b TCGen.A = (c5554 a b) := tc_inv a b (p21729 a b)
theorem p21731 : (c5555 a b) * TCGen.eval a b TCGen.b = (c5556 a b) := rfl
theorem p21732 : (c5556 a b) * TCGen.eval a b TCGen.B = (c5555 a b) := tc_inv a b (p21731 a b)
theorem p21733 : (c5556 a b) * TCGen.eval a b TCGen.a = (c617 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p2646 a b)) (p8751 a b)) (p359 a b)) (p3219 a b)) (p3217 a b)) (p18083 a b)) (p17961 a b)) (p17963 a b)) (p21725 a b)) (p21727 a b)) (p21729 a b)) (p21731 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p1875 a b)) (p1873 a b)) (p1871 a b)) rfl
theorem p21734 : (c617 a b) * TCGen.eval a b TCGen.A = (c5556 a b) := tc_inv a b (p21733 a b)
theorem p21735 : (c2692 a b) * TCGen.eval a b TCGen.A = (c5557 a b) := rfl
theorem p21736 : (c5557 a b) * TCGen.eval a b TCGen.a = (c2692 a b) := tc_inv a b (p21735 a b)
theorem p21737 : (c2692 a b) * TCGen.eval a b TCGen.a = (c3500 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p2646 a b)) (p8751 a b)) (p8937 a b)) (p8636 a b)) (p8635 a b)) (p8943 a b)) (p8953 a b)) (p21735 a b)) (p21736 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p2646 a b)) (p2761 a b)) (p2763 a b)) (p20111 a b)) (p20110 a b)) (p11271 a b)) rfl
theorem p21738 : (c3500 a b) * TCGen.eval a b TCGen.A = (c2692 a b) := tc_inv a b (p21737 a b)
theorem p21739 : (c5503 a b) * TCGen.eval a b TCGen.a = (c5558 a b) := rfl
theorem p21740 : (c5558 a b) * TCGen.eval a b TCGen.A = (c5503 a b) := tc_inv a b (p21739 a b)
theorem p21741 : (c5558 a b) * TCGen.eval a b TCGen.a = (c5501 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p2646 a b)) (p8751 a b)) (p8937 a b)) (p8637 a b)) (p8459 a b)) (p8799 a b)) (p21546 a b)) (p21544 a b)) (p21739 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p1875 a b)) (p2862 a b)) (p2743 a b)) (p11932 a b)) (p21535 a b)) (p21537 a b)) rfl
theorem p21742 : (c5501 a b) * TCGen.eval a b TCGen.A = (c5558 a b) := tc_inv a b (p21741 a b)
theorem p21743 : (c5497 a b) * TCGen.eval a b TCGen.a = (c5559 a b) := rfl
theorem p21745 : (c5559 a b) * TCGen.eval a b TCGen.a = (c5495 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p2646 a b)) (p8751 a b)) (p358 a b)) (p8732 a b)) (p8459 a b)) (p8799 a b)) (p8801 a b)) (p21528 a b)) (p21743 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p363 a b)) (p1903 a b)) (p2743 a b)) (p11932 a b)) (p2667 a b)) (p21521 a b)) rfl
theorem p21746 : (c5495 a b) * TCGen.eval a b TCGen.A = (c5559 a b) := tc_inv a b (p21745 a b)
theorem p21747 : (c2730 a b) * TCGen.eval a b TCGen.B = (c5560 a b) := rfl
theorem p21748 : (c5560 a b) * TCGen.eval a b TCGen.b = (c2730 a b) := tc_inv a b (p21747 a b)
theorem p21749 : (c5560 a b) * TCGen.eval a b TCGen.a = (c5561 a b) := rfl
theorem p21750 : (c5561 a b) * TCGen.eval a b TCGen.A = (c5560 a b) := tc_inv a b (p21749 a b)
theorem p21751 : (c5561 a b) * TCGen.eval a b TCGen.b = (c5562 a b) := rfl
theorem p21752 : (c5562 a b) * TCGen.eval a b TCGen.B = (c5561 a b) := tc_inv a b (p21751 a b)
theorem p21753 : (c5562 a b) * TCGen.eval a b TCGen.a = (c5563 a b) := rfl
theorem p21754 : (c5563 a b) * TCGen.eval a b TCGen.A = (c5562 a b) := tc_inv a b (p21753 a b)
theorem p21755 : (c5563 a b) * TCGen.eval a b TCGen.B = (c5287 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p2646 a b)) (p3019 a b)) (p9053 a b)) (p21747 a b)) (p21749 a b)) (p21751 a b)) (p21753 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p363 a b)) (p2641 a b)) (p32 a b)) (p2657 a b)) (p3042 a b)) (p7792 a b)) (p20029 a b)) (p20031 a b)) rfl
theorem p21756 : (c5287 a b) * TCGen.eval a b TCGen.b = (c5563 a b) := tc_inv a b (p21755 a b)
theorem p21757 : (c2965 a b) * TCGen.eval a b TCGen.A = (c5564 a b) := rfl
theorem p21758 : (c5564 a b) * TCGen.eval a b TCGen.a = (c2965 a b) := tc_inv a b (p21757 a b)
theorem p21759 : (c5564 a b) * TCGen.eval a b TCGen.b = (c5565 a b) := rfl
theorem p21761 : (c5565 a b) * TCGen.eval a b TCGen.a = (c5566 a b) := rfl
theorem p21763 : (c5566 a b) * TCGen.eval a b TCGen.b = (c5567 a b) := rfl
theorem p21764 : (c5567 a b) * TCGen.eval a b TCGen.B = (c5566 a b) := tc_inv a b (p21763 a b)
theorem p21765 : (c5567 a b) * TCGen.eval a b TCGen.A = (c5568 a b) := rfl
theorem p21766 : (c5568 a b) * TCGen.eval a b TCGen.a = (c5567 a b) := tc_inv a b (p21765 a b)
theorem p21767 : (c5568 a b) * TCGen.eval a b TCGen.b = (c5498 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p2646 a b)) (p3019 a b)) (p9024 a b)) (p9020 a b)) (p8823 a b)) (p9726 a b)) (p21757 a b)) (p21759 a b)) (p21761 a b)) (p21763 a b)) (p21765 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p1875 a b)) (p2869 a b)) (p2889 a b)) (p21529 a b)) rfl
theorem p21768 : (c5498 a b) * TCGen.eval a b TCGen.B = (c5568 a b) := tc_inv a b (p21767 a b)
theorem p21769 : (c5560 a b) * TCGen.eval a b TCGen.B = (c5569 a b) := rfl
theorem p21770 : (c5569 a b) * TCGen.eval a b TCGen.b = (c5560 a b) := tc_inv a b (p21769 a b)
theorem p21771 : (c5569 a b) * TCGen.eval a b TCGen.B = (c5570 a b) := rfl
theorem p21772 : (c5570 a b) * TCGen.eval a b TCGen.b = (c5569 a b) := tc_inv a b (p21771 a b)
theorem p21773 : (c5570 a b) * TCGen.eval a b TCGen.a = (c5571 a b) := rfl
theorem p21774 : (c5571 a b) * TCGen.eval a b TCGen.A = (c5570 a b) := tc_inv a b (p21773 a b)
theorem p21775 : (c5571 a b) * TCGen.eval a b TCGen.B = (c3485 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p2646 a b)) (p2761 a b)) (p5860 a b)) (p3022 a b)) (p9053 a b)) (p21747 a b)) (p21769 a b)) (p21771 a b)) (p21773 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c145 a b)) (p363 a b)) (p1903 a b)) (p2863 a b)) (p1873 a b)) (p11237 a b)) (p11235 a b)) rfl
theorem p21776 : (c3485 a b) * TCGen.eval a b TCGen.b = (c5571 a b) := tc_inv a b (p21775 a b)
theorem p21777 : (c3484 a b) * TCGen.eval a b TCGen.a = (c5572 a b) := rfl
theorem p21778 : (c5572 a b) * TCGen.eval a b TCGen.A = (c3484 a b) := tc_inv a b (p21777 a b)
theorem p21780 : (c2731 a b) * TCGen.eval a b TCGen.b = (c5573 a b) := rfl
theorem p21781 : (c5573 a b) * TCGen.eval a b TCGen.B = (c2731 a b) := tc_inv a b (p21780 a b)
theorem p21783 : (c711 a b) * TCGen.eval a b TCGen.a = (c3064 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p367 a b)) (p2076 a b)) (p2113 a b)) (p2115 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p9850 a b)) (p9856 a b)) (p10033 a b)) rfl
theorem p21784 : (c3064 a b) * TCGen.eval a b TCGen.A = (c711 a b) := tc_inv a b (p21783 a b)
theorem p21785 : (c616 a b) * TCGen.eval a b TCGen.a = (c5574 a b) := rfl
theorem p21786 : (c5574 a b) * TCGen.eval a b TCGen.A = (c616 a b) := tc_inv a b (p21785 a b)
theorem p21787 : (c5574 a b) * TCGen.eval a b TCGen.a = (c2667 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p367 a b)) (p369 a b)) (p1860 a b)) (p1862 a b)) (p1864 a b)) (p1866 a b)) (p21785 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p9850 a b)) (p9856 a b)) (p8862 a b)) (p8860 a b)) rfl
theorem p21789 : (c1573 a b) * TCGen.eval a b TCGen.a = (c3103 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p367 a b)) (p2076 a b)) (p18297 a b)) (p20857 a b)) (p20859 a b)) (p20854 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p9850 a b)) (p8624 a b)) (p4121 a b)) (p9971 a b)) (p10135 a b)) rfl
theorem p21790 : (c3103 a b) * TCGen.eval a b TCGen.A = (c1573 a b) := tc_inv a b (p21789 a b)
theorem p21791 : (c2376 a b) * TCGen.eval a b TCGen.B = (c5575 a b) := rfl
theorem p21792 : (c5575 a b) * TCGen.eval a b TCGen.b = (c2376 a b) := tc_inv a b (p21791 a b)
theorem p21793 : (c5575 a b) * TCGen.eval a b TCGen.B = (c1573 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p367 a b)) (p2131 a b)) (p18294 a b)) (p20857 a b)) (p21791 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p366 a b)) (p4119 a b)) (p4121 a b)) (p4123 a b)) (p10240 a b)) (p21790 a b)) rfl
theorem p21794 : (c1573 a b) * TCGen.eval a b TCGen.b = (c5575 a b) := tc_inv a b (p21793 a b)
theorem p21795 : (c609 a b) * TCGen.eval a b TCGen.b = (c5576 a b) := rfl
theorem p21796 : (c5576 a b) * TCGen.eval a b TCGen.B = (c609 a b) := tc_inv a b (p21795 a b)
theorem p21797 : (c5576 a b) * TCGen.eval a b TCGen.a = (c5577 a b) := rfl
theorem p21798 : (c5577 a b) * TCGen.eval a b TCGen.A = (c5576 a b) := tc_inv a b (p21797 a b)
theorem p21799 : (c5577 a b) * TCGen.eval a b TCGen.a = (c5578 a b) := rfl
theorem p21800 : (c5578 a b) * TCGen.eval a b TCGen.A = (c5577 a b) := tc_inv a b (p21799 a b)
theorem p21801 : (c5578 a b) * TCGen.eval a b TCGen.a = (c5579 a b) := rfl
theorem p21802 : (c5579 a b) * TCGen.eval a b TCGen.A = (c5578 a b) := tc_inv a b (p21801 a b)
theorem p21803 : (c5579 a b) * TCGen.eval a b TCGen.b = (c5580 a b) := rfl
theorem p21804 : (c5580 a b) * TCGen.eval a b TCGen.B = (c5579 a b) := tc_inv a b (p21803 a b)
theorem p21805 : (c5580 a b) * TCGen.eval a b TCGen.a = (c2668 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p367 a b)) (p369 a b)) (p1735 a b)) (p1840 a b)) (p1844 a b)) (p2169 a b)) (p14097 a b)) (p21795 a b)) (p21797 a b)) (p21799 a b)) (p21801 a b)) (p21803 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p9850 a b)) (p9856 a b)) (p8862 a b)) rfl
theorem p21806 : (c2668 a b) * TCGen.eval a b TCGen.A = (c5580 a b) := tc_inv a b (p21805 a b)
theorem p21807 : (c667 a b) * TCGen.eval a b TCGen.A = (c5581 a b) := rfl
theorem p21808 : (c5581 a b) * TCGen.eval a b TCGen.a = (c667 a b) := tc_inv a b (p21807 a b)
theorem p21809 : (c667 a b) * TCGen.eval a b TCGen.a = (c3091 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p367 a b)) (p369 a b)) (p1860 a b)) (p1986 a b)) (p1987 a b)) (p1862 a b)) (p2003 a b)) (p21807 a b)) (p21808 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p367 a b)) (p2131 a b)) (p18282 a b)) (p20972 a b)) (p20971 a b)) (p18290 a b)) rfl
theorem p21810 : (c4755 a b) = (c3091 a b) := tc_col a b rfl (p16335 a b) (p21809 a b)
theorem p21811 : (c3091 a b) = (c4755 a b) := tc_sym (p21810 a b)
theorem p21812 : (c4755 a b) = (c3091 a b) := tc_sym (p21811 a b)
theorem p21813 : (c3091 a b) = (c4755 a b) := tc_sym (p21812 a b)
theorem p21814 : (c3091 a b) * TCGen.eval a b TCGen.A = (c667 a b) := tc_cong a b (p21813 a b) (p16336 a b) rfl
theorem p21815 : (c667 a b) * TCGen.eval a b TCGen.a = (c3091 a b) := tc_inv a b (p21814 a b)
theorem p21816 : (c3091 a b) = (c4755 a b) := tc_sym (p21812 a b)
theorem p21817 : (c3091 a b) * TCGen.eval a b TCGen.B = (c4756 a b) := tc_cong a b (p21816 a b) (p16337 a b) rfl
theorem p21818 : (c4756 a b) * TCGen.eval a b TCGen.b = (c3091 a b) := tc_inv a b (p21817 a b)
theorem p21819 : (c4746 a b) * TCGen.eval a b TCGen.b = (c5582 a b) := rfl
theorem p21820 : (c5582 a b) * TCGen.eval a b TCGen.B = (c4746 a b) := tc_inv a b (p21819 a b)
theorem p21821 : (c5582 a b) * TCGen.eval a b TCGen.a = (c5583 a b) := rfl
theorem p21822 : (c5583 a b) * TCGen.eval a b TCGen.A = (c5582 a b) := tc_inv a b (p21821 a b)
theorem p21823 : (c5583 a b) * TCGen.eval a b TCGen.a = (c5584 a b) := rfl
theorem p21824 : (c5584 a b) * TCGen.eval a b TCGen.A = (c5583 a b) := tc_inv a b (p21823 a b)
theorem p21825 : (c5584 a b) * TCGen.eval a b TCGen.b = (c3224 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p367 a b)) (p369 a b)) (p1860 a b)) (p1995 a b)) (p1753 a b)) (p1755 a b)) (p16316 a b)) (p21819 a b)) (p21821 a b)) (p21823 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p9850 a b)) (p8624 a b)) (p4121 a b)) (p13783 a b)) (p13791 a b)) rfl
theorem p21826 : (c3224 a b) * TCGen.eval a b TCGen.B = (c5584 a b) := tc_inv a b (p21825 a b)
theorem p21827 : (c594 a b) * TCGen.eval a b TCGen.B = (c5585 a b) := rfl
theorem p21828 : (c5585 a b) * TCGen.eval a b TCGen.b = (c594 a b) := tc_inv a b (p21827 a b)
theorem p21829 : (c5585 a b) * TCGen.eval a b TCGen.a = (c5586 a b) := rfl
theorem p21831 : (c5586 a b) * TCGen.eval a b TCGen.a = (c5587 a b) := rfl
theorem p21832 : (c5587 a b) * TCGen.eval a b TCGen.A = (c5586 a b) := tc_inv a b (p21831 a b)
theorem p21833 : (c5587 a b) * TCGen.eval a b TCGen.B = (c2604 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p367 a b)) (p369 a b)) (p371 a b)) (p1751 a b)) (p1753 a b)) (p1755 a b)) (p1757 a b)) (p21827 a b)) (p21829 a b)) (p21831 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p366 a b)) (p4119 a b)) (p4121 a b)) (p13783 a b)) (p8579 a b)) rfl
theorem p21834 : (c2604 a b) * TCGen.eval a b TCGen.b = (c5587 a b) := tc_inv a b (p21833 a b)
theorem p21835 : (c5061 a b) * TCGen.eval a b TCGen.a = (c5588 a b) := rfl
theorem p21836 : (c5588 a b) * TCGen.eval a b TCGen.A = (c5061 a b) := tc_inv a b (p21835 a b)
theorem p21837 : (c5588 a b) * TCGen.eval a b TCGen.b = (c5589 a b) := rfl
theorem p21838 : (c5589 a b) * TCGen.eval a b TCGen.B = (c5588 a b) := tc_inv a b (p21837 a b)
theorem p21839 : (c5589 a b) * TCGen.eval a b TCGen.a = (c5590 a b) := rfl
theorem p21840 : (c5590 a b) * TCGen.eval a b TCGen.A = (c5589 a b) := tc_inv a b (p21839 a b)
theorem p21841 : (c5590 a b) * TCGen.eval a b TCGen.B = (c5591 a b) := rfl
theorem p21842 : (c5591 a b) * TCGen.eval a b TCGen.b = (c5590 a b) := tc_inv a b (p21841 a b)
theorem p21843 : (c5591 a b) * TCGen.eval a b TCGen.a = (c5592 a b) := rfl
theorem p21844 : (c5592 a b) * TCGen.eval a b TCGen.A = (c5591 a b) := tc_inv a b (p21843 a b)
theorem p21845 : (c5592 a b) * TCGen.eval a b TCGen.b = (c3325 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p367 a b)) (p2076 a b)) (p2113 a b)) (p17235 a b)) (p21835 a b)) (p21837 a b)) (p21839 a b)) (p21841 a b)) (p21843 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p366 a b)) (p150 a b)) (p486 a b)) (p488 a b)) (p8555 a b)) (p10764 a b)) rfl
theorem p21846 : (c3325 a b) * TCGen.eval a b TCGen.B = (c5592 a b) := tc_inv a b (p21845 a b)
theorem p21847 : (c5138 a b) * TCGen.eval a b TCGen.B = (c5593 a b) := rfl
theorem p21848 : (c5593 a b) * TCGen.eval a b TCGen.b = (c5138 a b) := tc_inv a b (p21847 a b)
theorem p21849 : (c5593 a b) * TCGen.eval a b TCGen.a = (c5594 a b) := rfl
theorem p21851 : (c5594 a b) * TCGen.eval a b TCGen.B = (c3067 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p367 a b)) (p2131 a b)) (p18294 a b)) (p18296 a b)) (p2113 a b)) (p17235 a b)) (p17972 a b)) (p21847 a b)) (p21849 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c146 a b)) (p366 a b)) (p4119 a b)) (p8623 a b)) (p9856 a b)) (p10043 a b)) (p10041 a b)) rfl
theorem p21853 : (c3064 a b) * TCGen.eval a b TCGen.a = (c5595 a b) := rfl
theorem p21854 : (c5595 a b) * TCGen.eval a b TCGen.A = (c3064 a b) := tc_inv a b (p21853 a b)
theorem p21856 : (c734 a b) * TCGen.eval a b TCGen.b = (c5596 a b) := rfl
theorem p21857 : (c5596 a b) * TCGen.eval a b TCGen.B = (c734 a b) := tc_inv a b (p21856 a b)
theorem p21858 : (c5596 a b) * TCGen.eval a b TCGen.a = (c2307 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p369 a b)) (p1735 a b)) (p1840 a b)) (p1844 a b)) (p2169 a b)) (p21856 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p2131 a b)) (p18282 a b)) (p20972 a b)) (p7313 a b)) (p7311 a b)) rfl
theorem p21859 : (c2307 a b) * TCGen.eval a b TCGen.A = (c5596 a b) := tc_inv a b (p21858 a b)
theorem p21860 : (c3112 a b) * TCGen.eval a b TCGen.B = (c5597 a b) := rfl
theorem p21862 : (c5597 a b) * TCGen.eval a b TCGen.a = (c5598 a b) := rfl
theorem p21863 : (c5598 a b) * TCGen.eval a b TCGen.A = (c5597 a b) := tc_inv a b (p21862 a b)
theorem p21864 : (c5598 a b) * TCGen.eval a b TCGen.a = (c5112 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p369 a b)) (p1735 a b)) (p2093 a b)) (p2095 a b)) (p10162 a b)) (p21860 a b)) (p21862 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p2076 a b)) (p2074 a b)) (p2071 a b)) (p17407 a b)) rfl
theorem p21865 : (c5112 a b) * TCGen.eval a b TCGen.A = (c5598 a b) := tc_inv a b (p21864 a b)
theorem p21866 : (c2344 a b) * TCGen.eval a b TCGen.B = (c2356 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p369 a b)) (p371 a b)) (p1751 a b)) (p1753 a b)) (p1878 a b)) (p21279 a b)) (p21310 a b)) (p7547 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p2076 a b)) (p18297 a b)) (p7981 a b)) rfl
theorem p21867 : (c2344 a b) = (c2355 a b) := tc_col_i a b (p21866 a b) (p7573 a b) rfl
theorem p21868 : (c2355 a b) = (c2344 a b) := tc_sym (p21867 a b)
theorem p21869 : (c2344 a b) = (c2355 a b) := tc_sym (p21868 a b)
theorem p21870 : (c2461 a b) = (c2454 a b) := tc_col a b (p21869 a b) (p8086 a b) (p8068 a b)
theorem p21871 : (c2454 a b) = (c2461 a b) := tc_sym (p21870 a b)
theorem p21872 : (c2461 a b) = (c2454 a b) := tc_sym (p21871 a b)
theorem p21873 : (c2344 a b) = (c2355 a b) := tc_sym (p21868 a b)
theorem p21874 : (c2343 a b) = (c2354 a b) := tc_col a b (p21873 a b) (p7545 a b) (p7571 a b)
theorem p21875 : (c2354 a b) = (c2343 a b) := tc_sym (p21874 a b)
theorem p21876 : (c2344 a b) = (c2355 a b) := tc_sym (p21868 a b)
theorem p21877 : (c2344 a b) * TCGen.eval a b TCGen.B = (c2356 a b) := tc_cong a b (p21876 a b) (p7572 a b) rfl
theorem p21878 : (c2356 a b) * TCGen.eval a b TCGen.b = (c2344 a b) := tc_inv a b (p21877 a b)
theorem p21882 : (c2454 a b) = (c2461 a b) := tc_sym (p21872 a b)
theorem p21883 : (c2454 a b) * TCGen.eval a b TCGen.A = (c2344 a b) := tc_cong a b (p21882 a b) (p8087 a b) rfl
theorem p21884 : (c2344 a b) * TCGen.eval a b TCGen.a = (c2454 a b) := tc_inv a b (p21883 a b)
theorem p21885 : (c2343 a b) = (c2354 a b) := tc_sym (p21875 a b)
theorem p21886 : (c2342 a b) = (c2353 a b) := tc_col a b (p21885 a b) (p7543 a b) (p7569 a b)
theorem p21887 : (c2353 a b) = (c2342 a b) := tc_sym (p21886 a b)
theorem p21891 : (c2342 a b) = (c2353 a b) := tc_sym (p21887 a b)
theorem p21892 : (c2342 a b) * TCGen.eval a b TCGen.b = (c2352 a b) := tc_cong a b (p21891 a b) (p7567 a b) rfl
theorem p21893 : (c2352 a b) * TCGen.eval a b TCGen.B = (c2342 a b) := tc_inv a b (p21892 a b)
theorem p21894 : (c2619 a b) * TCGen.eval a b TCGen.a = (c5599 a b) := rfl
theorem p21895 : (c5599 a b) * TCGen.eval a b TCGen.A = (c2619 a b) := tc_inv a b (p21894 a b)
theorem p21896 : (c5599 a b) * TCGen.eval a b TCGen.B = (c5600 a b) := rfl
theorem p21898 : (c5600 a b) * TCGen.eval a b TCGen.a = (c5601 a b) := rfl
theorem p21900 : (c5601 a b) * TCGen.eval a b TCGen.a = (c712 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p369 a b)) (p1735 a b)) (p8525 a b)) (p9850 a b)) (p8625 a b)) (p8627 a b)) (p21894 a b)) (p21896 a b)) (p21898 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p2076 a b)) (p2074 a b)) (p2071 a b)) (p8565 a b)) (p2115 a b)) (p2117 a b)) rfl
theorem p21901 : (c712 a b) * TCGen.eval a b TCGen.A = (c5601 a b) := tc_inv a b (p21900 a b)
theorem p21902 : (c730 a b) * TCGen.eval a b TCGen.a = (c5602 a b) := rfl
theorem p21903 : (c5602 a b) * TCGen.eval a b TCGen.A = (c730 a b) := tc_inv a b (p21902 a b)
theorem p21904 : (c5602 a b) * TCGen.eval a b TCGen.a = (c5603 a b) := rfl
theorem p21906 : (c5603 a b) * TCGen.eval a b TCGen.b = (c5604 a b) := rfl
theorem p21907 : (c5604 a b) * TCGen.eval a b TCGen.B = (c5603 a b) := tc_inv a b (p21906 a b)
theorem p21908 : (c5604 a b) * TCGen.eval a b TCGen.b = (c5605 a b) := rfl
theorem p21909 : (c5605 a b) * TCGen.eval a b TCGen.B = (c5604 a b) := tc_inv a b (p21908 a b)
theorem p21910 : (c5605 a b) * TCGen.eval a b TCGen.a = (c5606 a b) := rfl
theorem p21912 : (c5606 a b) * TCGen.eval a b TCGen.a = (c5607 a b) := rfl
theorem p21913 : (c5607 a b) * TCGen.eval a b TCGen.A = (c5606 a b) := tc_inv a b (p21912 a b)
theorem p21914 : (c5607 a b) * TCGen.eval a b TCGen.b = (c5608 a b) := rfl
theorem p21915 : (c5608 a b) * TCGen.eval a b TCGen.B = (c5607 a b) := tc_inv a b (p21914 a b)
theorem p21916 : (c5608 a b) * TCGen.eval a b TCGen.b = (c2377 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p369 a b)) (p1735 a b)) (p1840 a b)) (p4583 a b)) (p21902 a b)) (p21904 a b)) (p21906 a b)) (p21908 a b)) (p21910 a b)) (p21912 a b)) (p21914 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p2131 a b)) (p18294 a b)) (p7981 a b)) (p7629 a b)) rfl
theorem p21917 : (c2377 a b) * TCGen.eval a b TCGen.B = (c5608 a b) := tc_inv a b (p21916 a b)
theorem p21918 : (c702 a b) * TCGen.eval a b TCGen.B = (c5609 a b) := rfl
theorem p21919 : (c5609 a b) * TCGen.eval a b TCGen.b = (c702 a b) := tc_inv a b (p21918 a b)
theorem p21920 : (c5609 a b) * TCGen.eval a b TCGen.A = (c5610 a b) := rfl
theorem p21921 : (c5610 a b) * TCGen.eval a b TCGen.a = (c5609 a b) := tc_inv a b (p21920 a b)
theorem p21922 : (c5609 a b) * TCGen.eval a b TCGen.a = (c4043 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p369 a b)) (p1735 a b)) (p2093 a b)) (p9903 a b)) (p9902 a b)) (p2095 a b)) (p21918 a b)) (p21920 a b)) (p21921 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p369 a b)) (p1860 a b)) (p1986 a b)) (p2760 a b)) (p2759 a b)) (p13386 a b)) rfl
theorem p21923 : (c4043 a b) * TCGen.eval a b TCGen.A = (c5609 a b) := tc_inv a b (p21922 a b)
theorem p21924 : (c5603 a b) * TCGen.eval a b TCGen.B = (c5611 a b) := rfl
theorem p21925 : (c5611 a b) * TCGen.eval a b TCGen.b = (c5603 a b) := tc_inv a b (p21924 a b)
theorem p21926 : (c5611 a b) * TCGen.eval a b TCGen.B = (c5612 a b) := rfl
theorem p21927 : (c5612 a b) * TCGen.eval a b TCGen.b = (c5611 a b) := tc_inv a b (p21926 a b)
theorem p21928 : (c5612 a b) * TCGen.eval a b TCGen.a = (c5613 a b) := rfl
theorem p21930 : (c5613 a b) * TCGen.eval a b TCGen.a = (c5614 a b) := rfl
theorem p21931 : (c5614 a b) * TCGen.eval a b TCGen.A = (c5613 a b) := tc_inv a b (p21930 a b)
theorem p21932 : (c5614 a b) * TCGen.eval a b TCGen.B = (c5615 a b) := rfl
theorem p21933 : (c5615 a b) * TCGen.eval a b TCGen.b = (c5614 a b) := tc_inv a b (p21932 a b)
theorem p21934 : (c5615 a b) * TCGen.eval a b TCGen.B = (c2377 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p369 a b)) (p1735 a b)) (p2093 a b)) (p2159 a b)) (p21902 a b)) (p21904 a b)) (p21924 a b)) (p21926 a b)) (p21928 a b)) (p21930 a b)) (p21932 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p2076 a b)) (p18297 a b)) (p7981 a b)) (p7629 a b)) rfl
theorem p21935 : (c2377 a b) * TCGen.eval a b TCGen.b = (c5615 a b) := tc_inv a b (p21934 a b)
theorem p21936 : (c4368 a b) * TCGen.eval a b TCGen.b = (c4584 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p369 a b)) (p1860 a b)) (p1862 a b)) (p2011 a b)) (p14912 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p2076 a b)) (p2074 a b)) (p17793 a b)) (p1270 a b)) (p8373 a b)) (p15622 a b)) (p10515 a b)) (p15389 a b)) (p15695 a b)) (p15693 a b)) rfl
theorem p21937 : (c4584 a b) * TCGen.eval a b TCGen.B = (c4368 a b) := tc_inv a b (p21936 a b)
theorem p21938 : (c4043 a b) * TCGen.eval a b TCGen.a = (c5616 a b) := rfl
theorem p21939 : (c5616 a b) * TCGen.eval a b TCGen.A = (c4043 a b) := tc_inv a b (p21938 a b)
theorem p21940 : (c5616 a b) * TCGen.eval a b TCGen.b = (c5617 a b) := rfl
theorem p21941 : (c5617 a b) * TCGen.eval a b TCGen.B = (c5616 a b) := tc_inv a b (p21940 a b)
theorem p21942 : (c5617 a b) * TCGen.eval a b TCGen.A = (c5618 a b) := rfl
theorem p21943 : (c5618 a b) * TCGen.eval a b TCGen.a = (c5617 a b) := tc_inv a b (p21942 a b)
theorem p21944 : (c5618 a b) * TCGen.eval a b TCGen.b = (c5619 a b) := rfl
theorem p21945 : (c5619 a b) * TCGen.eval a b TCGen.B = (c5618 a b) := tc_inv a b (p21944 a b)
theorem p21946 : (c5619 a b) * TCGen.eval a b TCGen.a = (c5620 a b) := rfl
theorem p21947 : (c5620 a b) * TCGen.eval a b TCGen.A = (c5619 a b) := tc_inv a b (p21946 a b)
theorem p21948 : (c5620 a b) * TCGen.eval a b TCGen.b = (c5621 a b) := rfl
theorem p21949 : (c5621 a b) * TCGen.eval a b TCGen.B = (c5620 a b) := tc_inv a b (p21948 a b)
theorem p21950 : (c5621 a b) * TCGen.eval a b TCGen.A = (c5622 a b) := rfl
theorem p21951 : (c5622 a b) * TCGen.eval a b TCGen.a = (c5621 a b) := tc_inv a b (p21950 a b)
theorem p21952 : (c5622 a b) * TCGen.eval a b TCGen.b = (c2626 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p369 a b)) (p1860 a b)) (p1986 a b)) (p13386 a b)) (p21938 a b)) (p21940 a b)) (p21942 a b)) (p21944 a b)) (p21946 a b)) (p21948 a b)) (p21950 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p2131 a b)) (p2133 a b)) (p8654 a b)) (p8650 a b)) rfl
theorem p21953 : (c2626 a b) * TCGen.eval a b TCGen.B = (c5622 a b) := tc_inv a b (p21952 a b)
theorem p21954 : (c4041 a b) * TCGen.eval a b TCGen.a = (c5623 a b) := rfl
theorem p21955 : (c5623 a b) * TCGen.eval a b TCGen.A = (c4041 a b) := tc_inv a b (p21954 a b)
theorem p21956 : (c5623 a b) * TCGen.eval a b TCGen.b = (c5624 a b) := rfl
theorem p21957 : (c5624 a b) * TCGen.eval a b TCGen.B = (c5623 a b) := tc_inv a b (p21956 a b)
theorem p21958 : (c5624 a b) * TCGen.eval a b TCGen.A = (c5625 a b) := rfl
theorem p21959 : (c5625 a b) * TCGen.eval a b TCGen.a = (c5624 a b) := tc_inv a b (p21958 a b)
theorem p21960 : (c5625 a b) * TCGen.eval a b TCGen.B = (c5626 a b) := rfl
theorem p21961 : (c5626 a b) * TCGen.eval a b TCGen.b = (c5625 a b) := tc_inv a b (p21960 a b)
theorem p21962 : (c5626 a b) * TCGen.eval a b TCGen.a = (c5627 a b) := rfl
theorem p21963 : (c5627 a b) * TCGen.eval a b TCGen.A = (c5626 a b) := tc_inv a b (p21962 a b)
theorem p21964 : (c5627 a b) * TCGen.eval a b TCGen.b = (c5628 a b) := rfl
theorem p21965 : (c5628 a b) * TCGen.eval a b TCGen.B = (c5627 a b) := tc_inv a b (p21964 a b)
theorem p21966 : (c5628 a b) * TCGen.eval a b TCGen.A = (c5629 a b) := rfl
theorem p21967 : (c5629 a b) * TCGen.eval a b TCGen.a = (c5628 a b) := tc_inv a b (p21966 a b)
theorem p21968 : (c5629 a b) * TCGen.eval a b TCGen.B = (c5060 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p369 a b)) (p1860 a b)) (p1986 a b)) (p13380 a b)) (p21954 a b)) (p21956 a b)) (p21958 a b)) (p21960 a b)) (p21962 a b)) (p21964 a b)) (p21966 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p2076 a b)) (p2113 a b)) (p17235 a b)) (p17233 a b)) rfl
theorem p21969 : (c5060 a b) * TCGen.eval a b TCGen.b = (c5629 a b) := tc_inv a b (p21968 a b)
theorem p21970 : (c4756 a b) * TCGen.eval a b TCGen.B = (c4051 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p369 a b)) (p371 a b)) (p1751 a b)) (p1996 a b)) (p1862 a b)) (p2011 a b)) (p14547 a b)) (p2006 a b)) (p21815 a b)) (p21817 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c147 a b)) (p2076 a b)) (p18297 a b)) (p18293 a b)) (p18282 a b)) (p18287 a b)) rfl
theorem p21971 : (c4051 a b) * TCGen.eval a b TCGen.b = (c4756 a b) := tc_inv a b (p21970 a b)
theorem p21976 : (c5602 a b) * TCGen.eval a b TCGen.b = (c4734 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p1735 a b)) (p1840 a b)) (p4583 a b)) (p21902 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p371 a b)) (p1751 a b)) (p1876 a b)) (p2049 a b)) (p19261 a b)) (p19257 a b)) (p16291 a b)) rfl
theorem p21978 : (c5602 a b) * TCGen.eval a b TCGen.B = (c4700 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p1735 a b)) (p2093 a b)) (p2159 a b)) (p21902 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p1860 a b)) (p1995 a b)) (p1876 a b)) (p19221 a b)) (p4714 a b)) (p19257 a b)) (p16190 a b)) rfl
theorem p21979 : (c4700 a b) * TCGen.eval a b TCGen.b = (c5602 a b) := tc_inv a b (p21978 a b)
theorem p21980 : (c3090 a b) * TCGen.eval a b TCGen.a = (c5631 a b) := rfl
theorem p21981 : (c5631 a b) * TCGen.eval a b TCGen.A = (c3090 a b) := tc_inv a b (p21980 a b)
theorem p21982 : (c5631 a b) * TCGen.eval a b TCGen.a = (c5632 a b) := rfl
theorem p21983 : (c5632 a b) * TCGen.eval a b TCGen.A = (c5631 a b) := tc_inv a b (p21982 a b)
theorem p21984 : (c5632 a b) * TCGen.eval a b TCGen.B = (c5633 a b) := rfl
theorem p21985 : (c5633 a b) * TCGen.eval a b TCGen.b = (c5632 a b) := tc_inv a b (p21984 a b)
theorem p21986 : (c5633 a b) * TCGen.eval a b TCGen.a = (c923 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p1735 a b)) (p8525 a b)) (p367 a b)) (p2131 a b)) (p2133 a b)) (p18268 a b)) (p20971 a b)) (p18290 a b)) (p10105 a b)) (p21980 a b)) (p21982 a b)) (p21984 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p1860 a b)) (p1986 a b)) (p2760 a b)) rfl
theorem p21987 : (c923 a b) * TCGen.eval a b TCGen.A = (c5633 a b) := tc_inv a b (p21986 a b)
theorem p21988 : (c5587 a b) * TCGen.eval a b TCGen.a = (c5634 a b) := rfl
theorem p21989 : (c5634 a b) * TCGen.eval a b TCGen.A = (c5587 a b) := tc_inv a b (p21988 a b)
theorem p21990 : (c5634 a b) * TCGen.eval a b TCGen.a = (c5585 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p1735 a b)) (p8525 a b)) (p366 a b)) (p4119 a b)) (p8575 a b)) (p8577 a b)) (p8579 a b)) (p21834 a b)) (p21988 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p371 a b)) (p1751 a b)) (p1876 a b)) (p13710 a b)) (p1757 a b)) (p21827 a b)) rfl
theorem p21991 : (c5585 a b) * TCGen.eval a b TCGen.A = (c5634 a b) := tc_inv a b (p21990 a b)
theorem p21992 : (c3005 a b) * TCGen.eval a b TCGen.a = (c5576 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p1735 a b)) (p8525 a b)) (p9850 a b)) (p9856 a b)) (p9855 a b)) (p8625 a b)) (p9876 a b)) (p17373 a b)) (p17372 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p1735 a b)) (p1840 a b)) (p1842 a b)) (p14098 a b)) (p14097 a b)) (p21795 a b)) rfl
theorem p21993 : (c5576 a b) * TCGen.eval a b TCGen.A = (c3005 a b) := tc_inv a b (p21992 a b)
theorem p21994 : (c5584 a b) * TCGen.eval a b TCGen.a = (c5635 a b) := rfl
theorem p21996 : (c5635 a b) * TCGen.eval a b TCGen.a = (c5582 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p1735 a b)) (p8525 a b)) (p9850 a b)) (p8624 a b)) (p8575 a b)) (p8577 a b)) (p13791 a b)) (p21826 a b)) (p21994 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p1860 a b)) (p1995 a b)) (p1876 a b)) (p13710 a b)) (p16316 a b)) (p21819 a b)) rfl
theorem p21997 : (c5582 a b) * TCGen.eval a b TCGen.A = (c5635 a b) := tc_inv a b (p21996 a b)
theorem p21998 : (c5237 a b) * TCGen.eval a b TCGen.a = (c5636 a b) := rfl
theorem p22000 : (c5636 a b) * TCGen.eval a b TCGen.B = (c5637 a b) := rfl
theorem p22001 : (c5637 a b) * TCGen.eval a b TCGen.b = (c5636 a b) := tc_inv a b (p22000 a b)
theorem p22002 : (c5637 a b) * TCGen.eval a b TCGen.a = (c5638 a b) := rfl
theorem p22003 : (c5638 a b) * TCGen.eval a b TCGen.A = (c5637 a b) := tc_inv a b (p22002 a b)
theorem p22004 : (c5638 a b) * TCGen.eval a b TCGen.b = (c5639 a b) := rfl
theorem p22005 : (c5639 a b) * TCGen.eval a b TCGen.B = (c5638 a b) := tc_inv a b (p22004 a b)
theorem p22006 : (c5639 a b) * TCGen.eval a b TCGen.a = (c5640 a b) := rfl
theorem p22007 : (c5640 a b) * TCGen.eval a b TCGen.A = (c5639 a b) := tc_inv a b (p22006 a b)
theorem p22008 : (c5640 a b) * TCGen.eval a b TCGen.B = (c5641 a b) := rfl
theorem p22009 : (c5641 a b) * TCGen.eval a b TCGen.b = (c5640 a b) := tc_inv a b (p22008 a b)
theorem p22010 : (c5641 a b) * TCGen.eval a b TCGen.a = (c4041 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p1735 a b)) (p1840 a b)) (p1844 a b)) (p4572 a b)) (p14376 a b)) (p19383 a b)) (p21998 a b)) (p22000 a b)) (p22002 a b)) (p22004 a b)) (p22006 a b)) (p22008 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p1860 a b)) (p1986 a b)) (p13380 a b)) rfl
theorem p22011 : (c4041 a b) * TCGen.eval a b TCGen.A = (c5641 a b) := tc_inv a b (p22010 a b)
theorem p22012 : (c5577 a b) * TCGen.eval a b TCGen.b = (c5642 a b) := rfl
theorem p22013 : (c5642 a b) * TCGen.eval a b TCGen.B = (c5577 a b) := tc_inv a b (p22012 a b)
theorem p22014 : (c5642 a b) * TCGen.eval a b TCGen.A = (c5643 a b) := rfl
theorem p22015 : (c5643 a b) * TCGen.eval a b TCGen.a = (c5642 a b) := tc_inv a b (p22014 a b)
theorem p22016 : (c5643 a b) * TCGen.eval a b TCGen.b = (c2192 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p1735 a b)) (p1840 a b)) (p1842 a b)) (p21795 a b)) (p21797 a b)) (p22012 a b)) (p22014 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p371 a b)) (p225 a b)) (p289 a b)) (p543 a b)) (p6811 a b)) (p1830 a b)) (p17643 a b)) (p17599 a b)) rfl
theorem p22017 : (c2192 a b) * TCGen.eval a b TCGen.B = (c5643 a b) := tc_inv a b (p22016 a b)
theorem p22018 : (c3334 a b) * TCGen.eval a b TCGen.a = (c670 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p1735 a b)) (p1840 a b)) (p1842 a b)) (p10322 a b)) (p19965 a b)) (p10624 a b)) (p10622 a b)) (p10620 a b)) (p18832 a b)) (p4950 a b)) (p10788 a b)) (p10786 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p1860 a b)) (p1862 a b)) (p2011 a b)) rfl
theorem p22020 : (c703 a b) * TCGen.eval a b TCGen.b = (c5644 a b) := rfl
theorem p22021 : (c5644 a b) * TCGen.eval a b TCGen.B = (c703 a b) := tc_inv a b (p22020 a b)
theorem p22022 : (c5644 a b) * TCGen.eval a b TCGen.b = (c5645 a b) := rfl
theorem p22023 : (c5645 a b) * TCGen.eval a b TCGen.B = (c5644 a b) := tc_inv a b (p22022 a b)
theorem p22024 : (c5645 a b) * TCGen.eval a b TCGen.a = (c5646 a b) := rfl
theorem p22025 : (c5646 a b) * TCGen.eval a b TCGen.A = (c5645 a b) := tc_inv a b (p22024 a b)
theorem p22026 : (c5646 a b) * TCGen.eval a b TCGen.b = (c4040 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p1735 a b)) (p1840 a b)) (p4583 a b)) (p2160 a b)) (p2095 a b)) (p2097 a b)) (p22020 a b)) (p22022 a b)) (p22024 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c148 a b)) (p371 a b)) (p1751 a b)) (p1996 a b)) (p1986 a b)) (p13380 a b)) (p13378 a b)) rfl
theorem p22027 : (c4040 a b) * TCGen.eval a b TCGen.B = (c5646 a b) := tc_inv a b (p22026 a b)
theorem p22028 : (c5609 a b) * TCGen.eval a b TCGen.B = (c5647 a b) := rfl
theorem p22029 : (c5647 a b) * TCGen.eval a b TCGen.b = (c5609 a b) := tc_inv a b (p22028 a b)
theorem p22031 : (c1446 a b) * TCGen.eval a b TCGen.b = (c5648 a b) := rfl
theorem p22033 : (c5648 a b) * TCGen.eval a b TCGen.a = (c5649 a b) := rfl
theorem p22035 : (c5649 a b) * TCGen.eval a b TCGen.a = (c5650 a b) := rfl
theorem p22037 : (c5650 a b) * TCGen.eval a b TCGen.b = (c3606 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c149 a b)) (p374 a b)) (p189 a b)) (p390 a b)) (p4061 a b)) (p4335 a b)) (p22031 a b)) (p22033 a b)) (p22035 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c149 a b)) (p663 a b)) (p3719 a b)) (p11726 a b)) rfl
theorem p22038 : (c3606 a b) * TCGen.eval a b TCGen.B = (c5650 a b) := tc_inv a b (p22037 a b)
theorem p22039 : (c3529 a b) * TCGen.eval a b TCGen.a = (c5651 a b) := rfl
theorem p22040 : (c5651 a b) * TCGen.eval a b TCGen.A = (c3529 a b) := tc_inv a b (p22039 a b)
theorem p22041 : (c5651 a b) * TCGen.eval a b TCGen.a = (c5652 a b) := rfl
theorem p22042 : (c5652 a b) * TCGen.eval a b TCGen.A = (c5651 a b) := tc_inv a b (p22041 a b)
theorem p22043 : (c5652 a b) * TCGen.eval a b TCGen.B = (c1316 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c149 a b)) (p374 a b)) (p189 a b)) (p400 a b)) (p20417 a b)) (p4962 a b)) (p11434 a b)) (p22039 a b)) (p22041 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c149 a b)) (p673 a b)) (p3556 a b)) (p3928 a b)) rfl
theorem p22044 : (c1316 a b) * TCGen.eval a b TCGen.b = (c5652 a b) := tc_inv a b (p22043 a b)
theorem p22045 : (c5322 a b) * TCGen.eval a b TCGen.b = (c5653 a b) := rfl
theorem p22047 : (c5653 a b) * TCGen.eval a b TCGen.a = (c5654 a b) := rfl
theorem p22049 : (c5654 a b) * TCGen.eval a b TCGen.a = (c5655 a b) := rfl
theorem p22050 : (c5655 a b) * TCGen.eval a b TCGen.A = (c5654 a b) := tc_inv a b (p22049 a b)
theorem p22051 : (c5655 a b) * TCGen.eval a b TCGen.b = (c5656 a b) := rfl
theorem p22053 : (c5656 a b) * TCGen.eval a b TCGen.b = (c5657 a b) := rfl
theorem p22055 : (c5657 a b) * TCGen.eval a b TCGen.a = (c250 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c149 a b)) (p374 a b)) (p189 a b)) (p390 a b)) (p392 a b)) (p394 a b)) (p6449 a b)) (p20314 a b)) (p22045 a b)) (p22047 a b)) (p22049 a b)) (p22051 a b)) (p22053 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c149 a b)) (p663 a b)) (p661 a b)) (p659 a b)) rfl
theorem p22056 : (c250 a b) * TCGen.eval a b TCGen.A = (c5657 a b) := tc_inv a b (p22055 a b)
theorem p22057 : (c2035 a b) * TCGen.eval a b TCGen.B = (c5658 a b) := rfl
theorem p22058 : (c5658 a b) * TCGen.eval a b TCGen.b = (c2035 a b) := tc_inv a b (p22057 a b)
theorem p22059 : (c5658 a b) * TCGen.eval a b TCGen.B = (c5659 a b) := rfl
theorem p22061 : (c5659 a b) * TCGen.eval a b TCGen.a = (c5660 a b) := rfl
theorem p22063 : (c5660 a b) * TCGen.eval a b TCGen.a = (c5661 a b) := rfl
theorem p22065 : (c5661 a b) * TCGen.eval a b TCGen.B = (c5662 a b) := rfl
theorem p22067 : (c5662 a b) * TCGen.eval a b TCGen.B = (c5657 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c149 a b)) (p374 a b)) (p189 a b)) (p400 a b)) (p6414 a b)) (p394 a b)) (p6449 a b)) (p22057 a b)) (p22059 a b)) (p22061 a b)) (p22063 a b)) (p22065 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c149 a b)) (p673 a b)) (p11623 a b)) (p659 a b)) (p22056 a b)) rfl
theorem p22068 : (c5657 a b) * TCGen.eval a b TCGen.b = (c5662 a b) := tc_inv a b (p22067 a b)
theorem p22069 : (c1656 a b) * TCGen.eval a b TCGen.b = (c5663 a b) := rfl
theorem p22070 : (c5663 a b) * TCGen.eval a b TCGen.B = (c1656 a b) := tc_inv a b (p22069 a b)
theorem p22071 : (c5663 a b) * TCGen.eval a b TCGen.a = (c5664 a b) := rfl
theorem p22072 : (c5664 a b) * TCGen.eval a b TCGen.A = (c5663 a b) := tc_inv a b (p22071 a b)
theorem p22073 : (c5664 a b) * TCGen.eval a b TCGen.b = (c5665 a b) := rfl
theorem p22075 : (c5665 a b) * TCGen.eval a b TCGen.A = (c5666 a b) := rfl
theorem p22077 : (c5666 a b) * TCGen.eval a b TCGen.b = (c3543 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c149 a b)) (p374 a b)) (p382 a b)) (p207 a b)) (p845 a b)) (p2820 a b)) (p5136 a b)) (p5138 a b)) (p22069 a b)) (p22071 a b)) (p22073 a b)) (p22075 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c149 a b)) (p663 a b)) (p5054 a b)) (p11465 a b)) (p11467 a b)) rfl
theorem p22078 : (c3543 a b) * TCGen.eval a b TCGen.B = (c5666 a b) := tc_inv a b (p22077 a b)
theorem p22079 : (c2691 a b) * TCGen.eval a b TCGen.B = (c5667 a b) := rfl
theorem p22080 : (c5667 a b) * TCGen.eval a b TCGen.b = (c2691 a b) := tc_inv a b (p22079 a b)
theorem p22081 : (c5667 a b) * TCGen.eval a b TCGen.a = (c5668 a b) := rfl
theorem p22082 : (c5668 a b) * TCGen.eval a b TCGen.A = (c5667 a b) := tc_inv a b (p22081 a b)
theorem p22083 : (c5668 a b) * TCGen.eval a b TCGen.b = (c5669 a b) := rfl
theorem p22084 : (c5669 a b) * TCGen.eval a b TCGen.B = (c5668 a b) := tc_inv a b (p22083 a b)
theorem p22085 : (c5669 a b) * TCGen.eval a b TCGen.A = (c5670 a b) := rfl
theorem p22086 : (c5670 a b) * TCGen.eval a b TCGen.a = (c5669 a b) := tc_inv a b (p22085 a b)
theorem p22087 : (c5670 a b) * TCGen.eval a b TCGen.B = (c5671 a b) := rfl
theorem p22088 : (c5671 a b) * TCGen.eval a b TCGen.b = (c5670 a b) := tc_inv a b (p22087 a b)
theorem p22089 : (c5671 a b) * TCGen.eval a b TCGen.a = (c3607 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c149 a b)) (p374 a b)) (p382 a b)) (p207 a b)) (p462 a b)) (p846 a b)) (p5426 a b)) (p8923 a b)) (p22079 a b)) (p22081 a b)) (p22083 a b)) (p22085 a b)) (p22087 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c149 a b)) (p673 a b)) (p3758 a b)) (p11729 a b)) rfl
theorem p22090 : (c3607 a b) * TCGen.eval a b TCGen.A = (c5671 a b) := tc_inv a b (p22089 a b)
theorem p22091 : (c3594 a b) * TCGen.eval a b TCGen.a = (c150 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p4061 a b)) (p4335 a b)) (p11698 a b)) (path_nil a b (c150 a b)) rfl
theorem p22092 : (c3594 a b) = (c1211 a b) := tc_col_i a b (p22091 a b) (p11371 a b) rfl
theorem p22093 : (c1211 a b) = (c3594 a b) := tc_sym (p22092 a b)
theorem p22094 : (c3594 a b) = (c1211 a b) := tc_sym (p22093 a b)
theorem p22095 : (c1211 a b) = (c3594 a b) := tc_sym (p22094 a b)
theorem p22096 : (c1210 a b) = (c1446 a b) := tc_col a b (p22095 a b) (p3637 a b) (p11699 a b)
theorem p22097 : (c1446 a b) = (c1210 a b) := tc_sym (p22096 a b)
theorem p22098 : (c1211 a b) = (c3594 a b) := tc_sym (p22094 a b)
theorem p22099 : (c3511 a b) = (c3595 a b) := tc_col a b (p22098 a b) (p11388 a b) (p11700 a b)
theorem p22100 : (c3595 a b) = (c3511 a b) := tc_sym (p22099 a b)
theorem p22101 : (c1210 a b) = (c1446 a b) := tc_sym (p22097 a b)
theorem p22102 : (c1209 a b) = (c1354 a b) := tc_col a b (p22101 a b) (p3635 a b) (p4334 a b)
theorem p22103 : (c1354 a b) = (c1209 a b) := tc_sym (p22102 a b)
theorem p22104 : (c1210 a b) = (c1446 a b) := tc_sym (p22097 a b)
theorem p22105 : (c3532 a b) = (c5648 a b) := tc_col a b (p22104 a b) (p11442 a b) (p22031 a b)
theorem p22106 : (c5648 a b) = (c3532 a b) := tc_sym (p22105 a b)
theorem p22107 : (c1210 a b) = (c1446 a b) := tc_sym (p22097 a b)
theorem p22108 : (c1210 a b) * TCGen.eval a b TCGen.B = (c1445 a b) := tc_cong a b (p22107 a b) (p4333 a b) rfl
theorem p22109 : (c1445 a b) * TCGen.eval a b TCGen.b = (c1210 a b) := tc_inv a b (p22108 a b)
theorem p22110 : (c3511 a b) = (c3595 a b) := tc_sym (p22100 a b)
theorem p22111 : (c3516 a b) = (c3596 a b) := tc_col a b (p22110 a b) (p11399 a b) (p11702 a b)
theorem p22112 : (c3596 a b) = (c3516 a b) := tc_sym (p22111 a b)
theorem p22113 : (c1209 a b) = (c1354 a b) := tc_sym (p22103 a b)
theorem p22114 : (c1209 a b) * TCGen.eval a b TCGen.A = (c150 a b) := tc_cong a b (p22113 a b) (p4062 a b) rfl
theorem p22115 : (c150 a b) * TCGen.eval a b TCGen.a = (c1209 a b) := tc_inv a b (p22114 a b)
theorem p22116 : (c1209 a b) = (c1354 a b) := tc_sym (p22103 a b)
theorem p22117 : (c1208 a b) = (c297 a b) := tc_col a b (p22116 a b) (p3633 a b) (p4076 a b)
theorem p22118 : (c297 a b) = (c1208 a b) := tc_sym (p22117 a b)
theorem p22119 : (c1208 a b) = (c297 a b) := tc_sym (p22118 a b)
theorem p22120 : (c1209 a b) = (c1354 a b) := tc_sym (p22103 a b)
theorem p22121 : (c1209 a b) * TCGen.eval a b TCGen.B = (c3358 a b) := tc_cong a b (p22120 a b) (p10841 a b) rfl
theorem p22122 : (c3358 a b) * TCGen.eval a b TCGen.b = (c1209 a b) := tc_inv a b (p22121 a b)
theorem p22123 : (c3532 a b) = (c5648 a b) := tc_sym (p22106 a b)
theorem p22124 : (c3532 a b) * TCGen.eval a b TCGen.a = (c5649 a b) := tc_cong a b (p22123 a b) (p22033 a b) rfl
theorem p22125 : (c5649 a b) * TCGen.eval a b TCGen.A = (c3532 a b) := tc_inv a b (p22124 a b)
theorem p22126 : (c3516 a b) = (c3596 a b) := tc_sym (p22112 a b)
theorem p22127 : (c3516 a b) * TCGen.eval a b TCGen.a = (c3510 a b) := tc_cong a b (p22126 a b) (p13530 a b) rfl
theorem p22128 : (c3510 a b) * TCGen.eval a b TCGen.A = (c3516 a b) := tc_inv a b (p22127 a b)
theorem p22129 : (c297 a b) = (c1208 a b) := tc_sym (p22119 a b)
theorem p22130 : (c1356 a b) = (c1207 a b) := tc_col a b (p22129 a b) (p4072 a b) (p3631 a b)
theorem p22131 : (c1207 a b) = (c1356 a b) := tc_sym (p22130 a b)
theorem p22132 : (c1356 a b) = (c1207 a b) := tc_sym (p22131 a b)
theorem p22133 : (c297 a b) = (c1208 a b) := tc_sym (p22119 a b)
theorem p22134 : (c297 a b) * TCGen.eval a b TCGen.B = (c1209 a b) := tc_cong a b (p22133 a b) (p3632 a b) rfl
theorem p22135 : (c1209 a b) * TCGen.eval a b TCGen.b = (c297 a b) := tc_inv a b (p22134 a b)
theorem p22136 : (c1207 a b) = (c1356 a b) := tc_sym (p22132 a b)
theorem p22137 : (c1207 a b) * TCGen.eval a b TCGen.a = (c297 a b) := tc_cong a b (p22136 a b) (p4073 a b) rfl
theorem p22138 : (c297 a b) * TCGen.eval a b TCGen.A = (c1207 a b) := tc_inv a b (p22137 a b)
theorem p22139 : (c1207 a b) = (c1356 a b) := tc_sym (p22132 a b)
theorem p22140 : (c219 a b) = (c1412 a b) := tc_col a b (p22139 a b) (p3629 a b) (p4240 a b)
theorem p22141 : (c1412 a b) = (c219 a b) := tc_sym (p22140 a b)
theorem p22142 : (c1207 a b) = (c1356 a b) := tc_sym (p22132 a b)
theorem p22143 : (c1264 a b) = (c3323 a b) := tc_col a b (p22142 a b) (p3772 a b) (p10758 a b)
theorem p22144 : (c3323 a b) = (c1264 a b) := tc_sym (p22143 a b)
theorem p22145 : (c219 a b) = (c1412 a b) := tc_sym (p22141 a b)
theorem p22146 : (c787 a b) = (c1411 a b) := tc_col a b (p22145 a b) (p3878 a b) (p4238 a b)
theorem p22147 : (c1411 a b) = (c787 a b) := tc_sym (p22146 a b)
theorem p22148 : (c1264 a b) = (c3323 a b) := tc_sym (p22144 a b)
theorem p22149 : (c1265 a b) = (c3402 a b) := tc_col a b (p22148 a b) (p3774 a b) (p11006 a b)
theorem p22150 : (c3402 a b) = (c1265 a b) := tc_sym (p22149 a b)
theorem p22151 : (c1264 a b) = (c3323 a b) := tc_sym (p22144 a b)
theorem p22152 : (c5267 a b) = (c3322 a b) := tc_col a b (p22151 a b) (p19829 a b) (p10756 a b)
theorem p22153 : (c3322 a b) = (c5267 a b) := tc_sym (p22152 a b)
theorem p22154 : (c5267 a b) = (c3322 a b) := tc_sym (p22153 a b)
theorem p22155 : (c787 a b) = (c1411 a b) := tc_sym (p22147 a b)
theorem p22156 : (c786 a b) = (c5394 a b) := tc_col a b (p22155 a b) (p2316 a b) (p20699 a b)
theorem p22157 : (c5394 a b) = (c786 a b) := tc_sym (p22156 a b)
theorem p22158 : (c787 a b) = (c1411 a b) := tc_sym (p22147 a b)
theorem p22159 : (c1294 a b) = (c1410 a b) := tc_col a b (p22158 a b) (p3874 a b) (p4236 a b)
theorem p22160 : (c1410 a b) = (c1294 a b) := tc_sym (p22159 a b)
theorem p22161 : (c1265 a b) = (c3402 a b) := tc_sym (p22150 a b)
theorem p22162 : (c3463 a b) = (c3403 a b) := tc_col a b (p22161 a b) (p11176 a b) (p11008 a b)
theorem p22163 : (c3403 a b) = (c3463 a b) := tc_sym (p22162 a b)
theorem p22164 : (c3463 a b) = (c3403 a b) := tc_sym (p22163 a b)
theorem p22165 : (c3322 a b) = (c5267 a b) := tc_sym (p22154 a b)
theorem p22166 : (c3322 a b) * TCGen.eval a b TCGen.a = (c1264 a b) := tc_cong a b (p22165 a b) (p19830 a b) rfl
theorem p22167 : (c1264 a b) * TCGen.eval a b TCGen.A = (c3322 a b) := tc_inv a b (p22166 a b)
theorem p22168 : (c786 a b) = (c5394 a b) := tc_sym (p22157 a b)
theorem p22169 : (c1392 a b) = (c2094 a b) := tc_col a b (p22168 a b) (p4621 a b) (p20701 a b)
theorem p22170 : (c2094 a b) = (c1392 a b) := tc_sym (p22169 a b)
theorem p22171 : (c1294 a b) = (c1410 a b) := tc_sym (p22160 a b)
theorem p22172 : (c1294 a b) * TCGen.eval a b TCGen.A = (c1309 a b) := tc_cong a b (p22171 a b) (p4234 a b) rfl
theorem p22173 : (c1309 a b) * TCGen.eval a b TCGen.a = (c1294 a b) := tc_inv a b (p22172 a b)
theorem p22174 : (c1294 a b) = (c1410 a b) := tc_sym (p22160 a b)
theorem p22175 : (c1294 a b) * TCGen.eval a b TCGen.b = (c1460 a b) := tc_cong a b (p22174 a b) (p4368 a b) rfl
theorem p22176 : (c1460 a b) * TCGen.eval a b TCGen.B = (c1294 a b) := tc_inv a b (p22175 a b)
theorem p22177 : (c3403 a b) = (c3463 a b) := tc_sym (p22164 a b)
theorem p22178 : (c3404 a b) = (c3473 a b) := tc_col a b (p22177 a b) (p11010 a b) (p11199 a b)
theorem p22179 : (c3473 a b) = (c3404 a b) := tc_sym (p22178 a b)
theorem p22180 : (c3403 a b) = (c3463 a b) := tc_sym (p22164 a b)
theorem p22181 : (c3403 a b) * TCGen.eval a b TCGen.A = (c3406 a b) := tc_cong a b (p22180 a b) (p20150 a b) rfl
theorem p22182 : (c3406 a b) * TCGen.eval a b TCGen.a = (c3403 a b) := tc_inv a b (p22181 a b)
theorem p22183 : (c3403 a b) = (c3463 a b) := tc_sym (p22164 a b)
theorem p22184 : (c3403 a b) * TCGen.eval a b TCGen.B = (c1265 a b) := tc_cong a b (p22183 a b) (p11175 a b) rfl
theorem p22185 : (c1265 a b) * TCGen.eval a b TCGen.b = (c3403 a b) := tc_inv a b (p22184 a b)
theorem p22186 : (c1392 a b) = (c2094 a b) := tc_sym (p22170 a b)
theorem p22187 : (c1480 a b) = (c2032 a b) := tc_col a b (p22186 a b) (p4616 a b) (p7712 a b)
theorem p22188 : (c2032 a b) = (c1480 a b) := tc_sym (p22187 a b)
theorem p22189 : (c1392 a b) = (c2094 a b) := tc_sym (p22170 a b)
theorem p22190 : (c1514 a b) = (c2034 a b) := tc_col a b (p22189 a b) (p4605 a b) (p14153 a b)
theorem p22191 : (c2034 a b) = (c1514 a b) := tc_sym (p22190 a b)
theorem p22192 : (c3404 a b) = (c3473 a b) := tc_sym (p22179 a b)
theorem p22193 : (c3404 a b) * TCGen.eval a b TCGen.b = (c3474 a b) := tc_cong a b (p22192 a b) (p11201 a b) rfl
theorem p22194 : (c3474 a b) * TCGen.eval a b TCGen.B = (c3404 a b) := tc_inv a b (p22193 a b)
theorem p22195 : (c1480 a b) = (c2032 a b) := tc_sym (p22188 a b)
theorem p22196 : (c1481 a b) = (c2033 a b) := tc_col a b (p22195 a b) (p4477 a b) (p6443 a b)
theorem p22197 : (c2033 a b) = (c1481 a b) := tc_sym (p22196 a b)
theorem p22198 : (c1480 a b) = (c2032 a b) := tc_sym (p22188 a b)
theorem p22199 : (c1515 a b) = (c914 a b) := tc_col a b (p22198 a b) (p4632 a b) (p7714 a b)
theorem p22200 : (c914 a b) = (c1515 a b) := tc_sym (p22199 a b)
theorem p22201 : (c1515 a b) = (c914 a b) := tc_sym (p22200 a b)
theorem p22202 : (c1480 a b) = (c2032 a b) := tc_sym (p22188 a b)
theorem p22203 : (c1517 a b) = (c2191 a b) := tc_col a b (p22202 a b) (p4638 a b) (p7717 a b)
theorem p22204 : (c2191 a b) = (c1517 a b) := tc_sym (p22203 a b)
theorem p22205 : (c1514 a b) = (c2034 a b) := tc_sym (p22191 a b)
theorem p22206 : (c1514 a b) * TCGen.eval a b TCGen.A = (c1481 a b) := tc_cong a b (p22205 a b) (p6446 a b) (p22197 a b)
theorem p22207 : (c1481 a b) * TCGen.eval a b TCGen.a = (c1514 a b) := tc_inv a b (p22206 a b)
theorem p22208 : (c1514 a b) = (c2034 a b) := tc_sym (p22191 a b)
theorem p22209 : (c1514 a b) * TCGen.eval a b TCGen.b = (c4237 a b) := tc_cong a b (p22208 a b) (p14483 a b) rfl
theorem p22210 : (c4237 a b) * TCGen.eval a b TCGen.B = (c1514 a b) := tc_inv a b (p22209 a b)
theorem p22211 : (c1514 a b) = (c2034 a b) := tc_sym (p22191 a b)
theorem p22212 : (c1514 a b) * TCGen.eval a b TCGen.B = (c677 a b) := tc_cong a b (p22211 a b) (p14155 a b) rfl
theorem p22213 : (c677 a b) * TCGen.eval a b TCGen.b = (c1514 a b) := tc_inv a b (p22212 a b)
theorem p22214 : (c1481 a b) = (c2033 a b) := tc_sym (p22197 a b)
theorem p22215 : (c1490 a b) = (c2413 a b) := tc_col a b (p22214 a b) (p4624 a b) (p7915 a b)
theorem p22216 : (c2413 a b) = (c1490 a b) := tc_sym (p22215 a b)
theorem p22217 : (c914 a b) = (c1515 a b) := tc_sym (p22201 a b)
theorem p22218 : (c2203 a b) = (c1516 a b) := tc_col a b (p22217 a b) (p6951 a b) (p4634 a b)
theorem p22219 : (c1516 a b) = (c2203 a b) := tc_sym (p22218 a b)
theorem p22220 : (c2203 a b) = (c1516 a b) := tc_sym (p22219 a b)
theorem p22221 : (c914 a b) = (c1515 a b) := tc_sym (p22201 a b)
theorem p22222 : (c914 a b) * TCGen.eval a b TCGen.B = (c1480 a b) := tc_cong a b (p22221 a b) (p4633 a b) rfl
theorem p22223 : (c1480 a b) * TCGen.eval a b TCGen.b = (c914 a b) := tc_inv a b (p22222 a b)
theorem p22224 : (c1517 a b) = (c2191 a b) := tc_sym (p22204 a b)
theorem p22225 : (c1517 a b) * TCGen.eval a b TCGen.a = (c2416 a b) := tc_cong a b (p22224 a b) (p7923 a b) rfl
theorem p22226 : (c2416 a b) * TCGen.eval a b TCGen.A = (c1517 a b) := tc_inv a b (p22225 a b)
theorem p22227 : (c1517 a b) = (c2191 a b) := tc_sym (p22204 a b)
theorem p22228 : (c1517 a b) * TCGen.eval a b TCGen.A = (c2190 a b) := tc_cong a b (p22227 a b) (p6921 a b) rfl
theorem p22229 : (c2190 a b) * TCGen.eval a b TCGen.a = (c1517 a b) := tc_inv a b (p22228 a b)
theorem p22230 : (c1490 a b) = (c2413 a b) := tc_sym (p22216 a b)
theorem p22231 : (c1490 a b) * TCGen.eval a b TCGen.a = (c2415 a b) := tc_cong a b (p22230 a b) (p7919 a b) rfl
theorem p22232 : (c2415 a b) * TCGen.eval a b TCGen.A = (c1490 a b) := tc_inv a b (p22231 a b)
theorem p22233 : (c1490 a b) = (c2413 a b) := tc_sym (p22216 a b)
theorem p22234 : (c1490 a b) * TCGen.eval a b TCGen.A = (c2414 a b) := tc_cong a b (p22233 a b) (p7917 a b) rfl
theorem p22235 : (c2414 a b) * TCGen.eval a b TCGen.a = (c1490 a b) := tc_inv a b (p22234 a b)
theorem p22236 : (c1516 a b) = (c2203 a b) := tc_sym (p22220 a b)
theorem p22237 : (c856 a b) = (c2397 a b) := tc_col a b (p22236 a b) (p4636 a b) (p7871 a b)
theorem p22238 : (c2397 a b) = (c856 a b) := tc_sym (p22237 a b)
theorem p22239 : (c1516 a b) = (c2203 a b) := tc_sym (p22220 a b)
theorem p22240 : (c1516 a b) * TCGen.eval a b TCGen.A = (c2230 a b) := tc_cong a b (p22239 a b) (p7072 a b) rfl
theorem p22241 : (c2230 a b) * TCGen.eval a b TCGen.a = (c1516 a b) := tc_inv a b (p22240 a b)
theorem p22242 : (c1516 a b) = (c2203 a b) := tc_sym (p22220 a b)
theorem p22243 : (c1517 a b) = (c2202 a b) := tc_col a b (p22242 a b) (p4641 a b) (p6949 a b)
theorem p22244 : (c2202 a b) = (c1517 a b) := tc_sym (p22243 a b)
theorem p22245 : (c1516 a b) = (c2203 a b) := tc_sym (p22220 a b)
theorem p22246 : (c1516 a b) * TCGen.eval a b TCGen.B = (c914 a b) := tc_cong a b (p22245 a b) (p6950 a b) rfl
theorem p22247 : (c914 a b) * TCGen.eval a b TCGen.b = (c1516 a b) := tc_inv a b (p22246 a b)
theorem p22248 : (c856 a b) = (c2397 a b) := tc_sym (p22238 a b)
theorem p22249 : (c856 a b) * TCGen.eval a b TCGen.a = (c2398 a b) := tc_cong a b (p22248 a b) (p7873 a b) rfl
theorem p22250 : (c2398 a b) * TCGen.eval a b TCGen.A = (c856 a b) := tc_inv a b (p22249 a b)
theorem p22251 : (c856 a b) = (c2397 a b) := tc_sym (p22238 a b)
theorem p22252 : (c857 a b) = (c2406 a b) := tc_col a b (p22251 a b) (p2508 a b) (p7897 a b)
theorem p22253 : (c2406 a b) = (c857 a b) := tc_sym (p22252 a b)
theorem p22254 : (c1517 a b) = (c2202 a b) := tc_sym (p22244 a b)
theorem p22255 : (c2416 a b) = (c2408 a b) := tc_col a b (p22254 a b) (p22225 a b) (p7903 a b)
theorem p22256 : (c2408 a b) = (c2416 a b) := tc_sym (p22255 a b)
theorem p22257 : (c2416 a b) = (c2408 a b) := tc_sym (p22256 a b)
theorem p22258 : (c1517 a b) = (c2202 a b) := tc_sym (p22244 a b)
theorem p22259 : (c2190 a b) = (c2201 a b) := tc_col a b (p22258 a b) (p22228 a b) (p6947 a b)
theorem p22260 : (c2201 a b) = (c2190 a b) := tc_sym (p22259 a b)
theorem p22261 : (c857 a b) = (c2406 a b) := tc_sym (p22253 a b)
theorem p22262 : (c2590 a b) = (c2136 a b) := tc_col a b (p22261 a b) (p8462 a b) (p7901 a b)
theorem p22263 : (c2136 a b) = (c2590 a b) := tc_sym (p22262 a b)
theorem p22264 : (c2590 a b) = (c2136 a b) := tc_sym (p22263 a b)
theorem p22268 : (c2408 a b) = (c2416 a b) := tc_sym (p22257 a b)
theorem p22269 : (c2409 a b) = (c2417 a b) := tc_col a b (p22268 a b) (p7905 a b) (p7925 a b)
theorem p22270 : (c2417 a b) = (c2409 a b) := tc_sym (p22269 a b)
theorem p22271 : (c2408 a b) = (c2416 a b) := tc_sym (p22257 a b)
theorem p22272 : (c2408 a b) * TCGen.eval a b TCGen.A = (c1517 a b) := tc_cong a b (p22271 a b) (p22226 a b) rfl
theorem p22273 : (c1517 a b) * TCGen.eval a b TCGen.a = (c2408 a b) := tc_inv a b (p22272 a b)
theorem p22274 : (c2190 a b) = (c2201 a b) := tc_sym (p22260 a b)
theorem p22275 : (c2189 a b) = (c2200 a b) := tc_col a b (p22274 a b) (p6919 a b) (p6945 a b)
theorem p22276 : (c2200 a b) = (c2189 a b) := tc_sym (p22275 a b)
theorem p22277 : (c2136 a b) = (c2590 a b) := tc_sym (p22264 a b)
theorem p22278 : (c2135 a b) = (c3878 a b) := tc_col a b (p22277 a b) (p6722 a b) (p12819 a b)
theorem p22279 : (c3878 a b) = (c2135 a b) := tc_sym (p22278 a b)
theorem p22280 : (c2136 a b) = (c2590 a b) := tc_sym (p22264 a b)
theorem p22281 : (c2136 a b) * TCGen.eval a b TCGen.A = (c857 a b) := tc_cong a b (p22280 a b) (p8463 a b) rfl
theorem p22282 : (c857 a b) * TCGen.eval a b TCGen.a = (c2136 a b) := tc_inv a b (p22281 a b)
theorem p22283 : (c2136 a b) = (c2590 a b) := tc_sym (p22264 a b)
theorem p22284 : (c911 a b) = (c2591 a b) := tc_col a b (p22283 a b) (p7745 a b) (p8464 a b)
theorem p22285 : (c2591 a b) = (c911 a b) := tc_sym (p22284 a b)
theorem p22286 : (c2136 a b) = (c2590 a b) := tc_sym (p22264 a b)
theorem p22287 : (c3420 a b) = (c3718 a b) := tc_col a b (p22286 a b) (p11049 a b) (p12793 a b)
theorem p22288 : (c3718 a b) = (c3420 a b) := tc_sym (p22287 a b)
theorem p22289 : (c2409 a b) = (c2417 a b) := tc_sym (p22270 a b)
theorem p22290 : (c2409 a b) * TCGen.eval a b TCGen.B = (c2418 a b) := tc_cong a b (p22289 a b) (p7927 a b) rfl
theorem p22291 : (c2418 a b) * TCGen.eval a b TCGen.b = (c2409 a b) := tc_inv a b (p22290 a b)
theorem p22292 : (c2189 a b) = (c2200 a b) := tc_sym (p22276 a b)
theorem p22293 : (c2189 a b) * TCGen.eval a b TCGen.b = (c2199 a b) := tc_cong a b (p22292 a b) (p6943 a b) rfl
theorem p22294 : (c2199 a b) * TCGen.eval a b TCGen.B = (c2189 a b) := tc_inv a b (p22293 a b)
theorem p22295 : (c2135 a b) = (c3878 a b) := tc_sym (p22279 a b)
theorem p22296 : (c2135 a b) * TCGen.eval a b TCGen.b = (c3879 a b) := tc_cong a b (p22295 a b) (p12821 a b) rfl
theorem p22297 : (c3879 a b) * TCGen.eval a b TCGen.B = (c2135 a b) := tc_inv a b (p22296 a b)
theorem p22298 : (c2135 a b) = (c3878 a b) := tc_sym (p22279 a b)
theorem p22299 : (c2134 a b) = (c4904 a b) := tc_col a b (p22298 a b) (p6720 a b) (p16883 a b)
theorem p22300 : (c4904 a b) = (c2134 a b) := tc_sym (p22299 a b)
theorem p22301 : (c911 a b) = (c2591 a b) := tc_sym (p22285 a b)
theorem p22302 : (c585 a b) = (c2592 a b) := tc_col a b (p22301 a b) (p2730 a b) (p8466 a b)
theorem p22303 : (c2592 a b) = (c585 a b) := tc_sym (p22302 a b)
theorem p22304 : (c3420 a b) = (c3718 a b) := tc_sym (p22288 a b)
theorem p22305 : (c3421 a b) = (c2546 a b) := tc_col a b (p22304 a b) (p11051 a b) (p12313 a b)
theorem p22306 : (c2546 a b) = (c3421 a b) := tc_sym (p22305 a b)
theorem p22307 : (c3421 a b) = (c2546 a b) := tc_sym (p22306 a b)
theorem p22308 : (c3420 a b) = (c3718 a b) := tc_sym (p22288 a b)
theorem p22309 : (c3462 a b) = (c3821 a b) := tc_col a b (p22308 a b) (p11172 a b) (p12625 a b)
theorem p22310 : (c3821 a b) = (c3462 a b) := tc_sym (p22309 a b)
theorem p22311 : (c3420 a b) = (c3718 a b) := tc_sym (p22288 a b)
theorem p22312 : (c3420 a b) * TCGen.eval a b TCGen.B = (c3884 a b) := tc_cong a b (p22311 a b) (p12833 a b) rfl
theorem p22314 : (c2134 a b) = (c4904 a b) := tc_sym (p22300 a b)
theorem p22315 : (c2134 a b) * TCGen.eval a b TCGen.a = (c4829 a b) := tc_cong a b (p22314 a b) (p16775 a b) rfl
theorem p22316 : (c4829 a b) * TCGen.eval a b TCGen.A = (c2134 a b) := tc_inv a b (p22315 a b)
theorem p22317 : (c2134 a b) = (c4904 a b) := tc_sym (p22300 a b)
theorem p22318 : (c2133 a b) = (c4956 a b) := tc_col a b (p22317 a b) (p6718 a b) (p16953 a b)
theorem p22319 : (c4956 a b) = (c2133 a b) := tc_sym (p22318 a b)
theorem p22320 : (c2134 a b) = (c4904 a b) := tc_sym (p22300 a b)
theorem p22321 : (c2134 a b) * TCGen.eval a b TCGen.B = (c4903 a b) := tc_cong a b (p22320 a b) (p16774 a b) rfl
theorem p22322 : (c4903 a b) * TCGen.eval a b TCGen.b = (c2134 a b) := tc_inv a b (p22321 a b)
theorem p22323 : (c585 a b) = (c2592 a b) := tc_sym (p22303 a b)
theorem p22324 : (c521 a b) = (c2593 a b) := tc_col a b (p22323 a b) (p19466 a b) (p8468 a b)
theorem p22325 : (c2593 a b) = (c521 a b) := tc_sym (p22324 a b)
theorem p22326 : (c2546 a b) = (c3421 a b) := tc_sym (p22307 a b)
theorem p22327 : (c3719 a b) = (c3422 a b) := tc_col a b (p22326 a b) (p12314 a b) (p11053 a b)
theorem p22328 : (c3422 a b) = (c3719 a b) := tc_sym (p22327 a b)
theorem p22329 : (c3719 a b) = (c3422 a b) := tc_sym (p22328 a b)
theorem p22330 : (c2546 a b) = (c3421 a b) := tc_sym (p22307 a b)
theorem p22331 : (c2546 a b) * TCGen.eval a b TCGen.A = (c3420 a b) := tc_cong a b (p22330 a b) (p11052 a b) rfl
theorem p22332 : (c3420 a b) * TCGen.eval a b TCGen.a = (c2546 a b) := tc_inv a b (p22331 a b)
theorem p22333 : (c3462 a b) = (c3821 a b) := tc_sym (p22310 a b)
theorem p22334 : (c3461 a b) = (c3820 a b) := tc_col a b (p22333 a b) (p11170 a b) (p12623 a b)
theorem p22335 : (c3820 a b) = (c3461 a b) := tc_sym (p22334 a b)
theorem p22336 : (c2133 a b) = (c4956 a b) := tc_sym (p22319 a b)
theorem p22337 : (c2133 a b) * TCGen.eval a b TCGen.b = (c4955 a b) := tc_cong a b (p22336 a b) (p16951 a b) rfl
theorem p22338 : (c4955 a b) * TCGen.eval a b TCGen.B = (c2133 a b) := tc_inv a b (p22337 a b)
theorem p22339 : (c521 a b) = (c2593 a b) := tc_sym (p22325 a b)
theorem p22340 : (c791 a b) = (c2594 a b) := tc_col a b (p22339 a b) (p19132 a b) (p8470 a b)
theorem p22341 : (c2594 a b) = (c791 a b) := tc_sym (p22340 a b)
theorem p22342 : (c3422 a b) = (c3719 a b) := tc_sym (p22329 a b)
theorem p22343 : (c3422 a b) * TCGen.eval a b TCGen.a = (c3810 a b) := tc_cong a b (p22342 a b) (p12553 a b) rfl
theorem p22345 : (c3422 a b) = (c3719 a b) := tc_sym (p22329 a b)
theorem p22346 : (c3422 a b) * TCGen.eval a b TCGen.A = (c2546 a b) := tc_cong a b (p22345 a b) (p12315 a b) rfl
theorem p22348 : (c3422 a b) = (c3719 a b) := tc_sym (p22329 a b)
theorem p22349 : (c3422 a b) * TCGen.eval a b TCGen.b = (c3697 a b) := tc_cong a b (p22348 a b) (p12329 a b) rfl
theorem p22350 : (c3697 a b) * TCGen.eval a b TCGen.B = (c3422 a b) := tc_inv a b (p22349 a b)
theorem p22351 : (c3422 a b) = (c3719 a b) := tc_sym (p22329 a b)
theorem p22352 : (c3423 a b) = (c3809 a b) := tc_col a b (p22351 a b) (p11055 a b) (p12736 a b)
theorem p22353 : (c3809 a b) = (c3423 a b) := tc_sym (p22352 a b)
theorem p22354 : (c3461 a b) = (c3820 a b) := tc_sym (p22335 a b)
theorem p22355 : (c3461 a b) * TCGen.eval a b TCGen.b = (c3819 a b) := tc_cong a b (p22354 a b) (p12621 a b) rfl
theorem p22356 : (c3819 a b) * TCGen.eval a b TCGen.B = (c3461 a b) := tc_inv a b (p22355 a b)
theorem p22357 : (c791 a b) = (c2594 a b) := tc_sym (p22341 a b)
theorem p22358 : (c3038 a b) = (c2595 a b) := tc_col a b (p22357 a b) (p19134 a b) (p8472 a b)
theorem p22359 : (c2595 a b) = (c3038 a b) := tc_sym (p22358 a b)
theorem p22360 : (c3038 a b) = (c2595 a b) := tc_sym (p22359 a b)
theorem p22361 : (c3423 a b) = (c3809 a b) := tc_sym (p22353 a b)
theorem p22362 : (c3423 a b) * TCGen.eval a b TCGen.a = (c3872 a b) := tc_cong a b (p22361 a b) (p12805 a b) rfl
theorem p22363 : (c3872 a b) * TCGen.eval a b TCGen.A = (c3423 a b) := tc_inv a b (p22362 a b)
theorem p22364 : (c3423 a b) = (c3809 a b) := tc_sym (p22353 a b)
theorem p22365 : (c3418 a b) = (c3696 a b) := tc_col a b (p22364 a b) (p11057 a b) (p12551 a b)
theorem p22366 : (c3696 a b) = (c3418 a b) := tc_sym (p22365 a b)
theorem p22367 : (c2595 a b) = (c3038 a b) := tc_sym (p22360 a b)
theorem p22368 : (c2595 a b) * TCGen.eval a b TCGen.a = (c3491 a b) := tc_cong a b (p22367 a b) (p19525 a b) rfl
theorem p22370 : (c2595 a b) = (c3038 a b) := tc_sym (p22360 a b)
theorem p22371 : (c2448 a b) = (c3037 a b) := tc_col a b (p22370 a b) (p8474 a b) (p9966 a b)
theorem p22372 : (c3037 a b) = (c2448 a b) := tc_sym (p22371 a b)
theorem p22373 : (c2595 a b) = (c3038 a b) := tc_sym (p22360 a b)
theorem p22374 : (c2595 a b) * TCGen.eval a b TCGen.b = (c5165 a b) := tc_cong a b (p22373 a b) (p18505 a b) rfl
theorem p22375 : (c5165 a b) * TCGen.eval a b TCGen.B = (c2595 a b) := tc_inv a b (p22374 a b)
theorem p22376 : (c2595 a b) = (c3038 a b) := tc_sym (p22360 a b)
theorem p22377 : (c2595 a b) * TCGen.eval a b TCGen.B = (c791 a b) := tc_cong a b (p22376 a b) (p19135 a b) rfl
theorem p22378 : (c791 a b) * TCGen.eval a b TCGen.b = (c2595 a b) := tc_inv a b (p22377 a b)
theorem p22379 : (c3418 a b) = (c3696 a b) := tc_sym (p22366 a b)
theorem p22380 : (c3398 a b) = (c3695 a b) := tc_col a b (p22379 a b) (p11044 a b) (p12253 a b)
theorem p22381 : (c3695 a b) = (c3398 a b) := tc_sym (p22380 a b)
theorem p22382 : (c3418 a b) = (c3696 a b) := tc_sym (p22366 a b)
theorem p22383 : (c3418 a b) * TCGen.eval a b TCGen.A = (c4119 a b) := tc_cong a b (p22382 a b) (p14036 a b) rfl
theorem p22384 : (c4119 a b) * TCGen.eval a b TCGen.a = (c3418 a b) := tc_inv a b (p22383 a b)
theorem p22385 : (c3418 a b) = (c3696 a b) := tc_sym (p22366 a b)
theorem p22386 : (c3417 a b) = (c3697 a b) := tc_col a b (p22385 a b) (p11043 a b) (p12254 a b)
theorem p22387 : (c3697 a b) = (c3417 a b) := tc_sym (p22386 a b)
theorem p22388 : (c2448 a b) = (c3037 a b) := tc_sym (p22372 a b)
theorem p22389 : (c2447 a b) = (c3036 a b) := tc_col a b (p22388 a b) (p8052 a b) (p9964 a b)
theorem p22390 : (c3036 a b) = (c2447 a b) := tc_sym (p22389 a b)
theorem p22391 : (c3398 a b) = (c3695 a b) := tc_sym (p22381 a b)
theorem p22392 : (c3397 a b) = (c3694 a b) := tc_col a b (p22391 a b) (p10994 a b) (p12251 a b)
theorem p22393 : (c3694 a b) = (c3397 a b) := tc_sym (p22392 a b)
theorem p22394 : (c3417 a b) = (c3697 a b) := tc_sym (p22387 a b)
theorem p22395 : (c3417 a b) * TCGen.eval a b TCGen.a = (c2275 a b) := tc_cong a b (p22394 a b) (p12256 a b) rfl
theorem p22396 : (c2275 a b) * TCGen.eval a b TCGen.A = (c3417 a b) := tc_inv a b (p22395 a b)
theorem p22397 : (c3417 a b) = (c3697 a b) := tc_sym (p22387 a b)
theorem p22398 : (c3417 a b) * TCGen.eval a b TCGen.A = (c3721 a b) := tc_cong a b (p22397 a b) (p12325 a b) rfl
theorem p22399 : (c3721 a b) * TCGen.eval a b TCGen.a = (c3417 a b) := tc_inv a b (p22398 a b)
theorem p22400 : (c3417 a b) = (c3697 a b) := tc_sym (p22387 a b)
theorem p22401 : (c3416 a b) = (c3422 a b) := tc_col a b (p22400 a b) (p11041 a b) (p22350 a b)
theorem p22402 : (c3422 a b) = (c3416 a b) := tc_sym (p22401 a b)
theorem p22403 : (c2447 a b) = (c3036 a b) := tc_sym (p22390 a b)
theorem p22404 : (c2447 a b) * TCGen.eval a b TCGen.A = (c3035 a b) := tc_cong a b (p22403 a b) (p9962 a b) rfl
theorem p22405 : (c3035 a b) * TCGen.eval a b TCGen.a = (c2447 a b) := tc_inv a b (p22404 a b)
theorem p22406 : (c3397 a b) = (c3694 a b) := tc_sym (p22393 a b)
theorem p22407 : (c3622 a b) = (c3693 a b) := tc_col a b (p22406 a b) (p11763 a b) (p12249 a b)
theorem p22408 : (c3693 a b) = (c3622 a b) := tc_sym (p22407 a b)
theorem p22409 : (c3416 a b) = (c3422 a b) := tc_sym (p22402 a b)
theorem p22410 : (c3416 a b) * TCGen.eval a b TCGen.a = (c3810 a b) := tc_cong a b (p22409 a b) (p22343 a b) rfl
theorem p22411 : (c3810 a b) * TCGen.eval a b TCGen.A = (c3416 a b) := tc_inv a b (p22410 a b)
theorem p22412 : (c3416 a b) = (c3422 a b) := tc_sym (p22402 a b)
theorem p22413 : (c3415 a b) = (c2546 a b) := tc_col a b (p22412 a b) (p11039 a b) (p22346 a b)
theorem p22414 : (c2546 a b) = (c3415 a b) := tc_sym (p22413 a b)
theorem p22415 : (c3415 a b) = (c2546 a b) := tc_sym (p22414 a b)
theorem p22416 : (c3416 a b) = (c3422 a b) := tc_sym (p22402 a b)
theorem p22417 : (c3416 a b) * TCGen.eval a b TCGen.B = (c3423 a b) := tc_cong a b (p22416 a b) (p11055 a b) rfl
theorem p22418 : (c3423 a b) * TCGen.eval a b TCGen.b = (c3416 a b) := tc_inv a b (p22417 a b)
theorem p22419 : (c3622 a b) = (c3693 a b) := tc_sym (p22408 a b)
theorem p22420 : (c3622 a b) * TCGen.eval a b TCGen.b = (c3692 a b) := tc_cong a b (p22419 a b) (p12247 a b) rfl
theorem p22422 : (c2546 a b) = (c3415 a b) := tc_sym (p22415 a b)
theorem p22423 : (c2546 a b) * TCGen.eval a b TCGen.a = (c3416 a b) := tc_cong a b (p22422 a b) (p11038 a b) rfl
theorem p22424 : (c3416 a b) * TCGen.eval a b TCGen.A = (c2546 a b) := tc_inv a b (p22423 a b)
theorem p22425 : (c2546 a b) = (c3415 a b) := tc_sym (p22415 a b)
theorem p22426 : (c3420 a b) = (c3414 a b) := tc_col a b (p22425 a b) (p22331 a b) (p11037 a b)
theorem p22427 : (c3414 a b) = (c3420 a b) := tc_sym (p22426 a b)
theorem p22428 : (c3420 a b) = (c3414 a b) := tc_sym (p22427 a b)
theorem p22429 : (c3414 a b) = (c3420 a b) := tc_sym (p22428 a b)
theorem p22430 : (c3414 a b) * TCGen.eval a b TCGen.a = (c2546 a b) := tc_cong a b (p22429 a b) (p22332 a b) rfl
theorem p22431 : (c2546 a b) * TCGen.eval a b TCGen.A = (c3414 a b) := tc_inv a b (p22430 a b)
theorem p22432 : (c3414 a b) = (c3420 a b) := tc_sym (p22428 a b)
theorem p22433 : (c3466 a b) = (c3462 a b) := tc_col a b (p22432 a b) (p11184 a b) (p11172 a b)
theorem p22434 : (c3462 a b) = (c3466 a b) := tc_sym (p22433 a b)
theorem p22435 : (c3466 a b) = (c3462 a b) := tc_sym (p22434 a b)
theorem p22436 : (c3414 a b) = (c3420 a b) := tc_sym (p22428 a b)
theorem p22437 : (c3414 a b) * TCGen.eval a b TCGen.b = (c2136 a b) := tc_cong a b (p22436 a b) (p11050 a b) rfl
theorem p22438 : (c2136 a b) * TCGen.eval a b TCGen.B = (c3414 a b) := tc_inv a b (p22437 a b)
theorem p22439 : (c3414 a b) = (c3420 a b) := tc_sym (p22428 a b)
theorem p22440 : (c951 a b) = (c3884 a b) := tc_col a b (p22439 a b) (p11035 a b) (p22312 a b)
theorem p22441 : (c3884 a b) = (c951 a b) := tc_sym (p22440 a b)
theorem p22442 : (c3462 a b) = (c3466 a b) := tc_sym (p22435 a b)
theorem p22443 : (c3462 a b) * TCGen.eval a b TCGen.a = (c3414 a b) := tc_cong a b (p22442 a b) (p11183 a b) rfl
theorem p22444 : (c3414 a b) * TCGen.eval a b TCGen.A = (c3462 a b) := tc_inv a b (p22443 a b)
theorem p22445 : (c3462 a b) = (c3466 a b) := tc_sym (p22435 a b)
theorem p22446 : (c3461 a b) = (c3465 a b) := tc_col a b (p22445 a b) (p11170 a b) (p11182 a b)
theorem p22447 : (c3465 a b) = (c3461 a b) := tc_sym (p22446 a b)
theorem p22448 : (c3462 a b) = (c3466 a b) := tc_sym (p22435 a b)
theorem p22449 : (c3462 a b) * TCGen.eval a b TCGen.B = (c5168 a b) := tc_cong a b (p22448 a b) (p18513 a b) rfl
theorem p22450 : (c5168 a b) * TCGen.eval a b TCGen.b = (c3462 a b) := tc_inv a b (p22449 a b)
theorem p22451 : (c951 a b) = (c3884 a b) := tc_sym (p22441 a b)
theorem p22452 : (c952 a b) = (c3885 a b) := tc_col a b (p22451 a b) (p2836 a b) (p12835 a b)
theorem p22453 : (c3885 a b) = (c952 a b) := tc_sym (p22452 a b)
theorem p22454 : (c3461 a b) = (c3465 a b) := tc_sym (p22447 a b)
theorem p22455 : (c3819 a b) = (c3464 a b) := tc_col a b (p22454 a b) (p22355 a b) (p11180 a b)
theorem p22456 : (c3464 a b) = (c3819 a b) := tc_sym (p22455 a b)
theorem p22457 : (c3819 a b) = (c3464 a b) := tc_sym (p22456 a b)
theorem p22458 : (c952 a b) = (c3885 a b) := tc_sym (p22453 a b)
theorem p22459 : (c850 a b) = (c3886 a b) := tc_col a b (p22458 a b) (p17255 a b) (p12837 a b)
theorem p22460 : (c3886 a b) = (c850 a b) := tc_sym (p22459 a b)
theorem p22461 : (c3464 a b) = (c3819 a b) := tc_sym (p22457 a b)
theorem p22462 : (c3464 a b) * TCGen.eval a b TCGen.A = (c3751 a b) := tc_cong a b (p22461 a b) (p12619 a b) rfl
theorem p22463 : (c3751 a b) * TCGen.eval a b TCGen.a = (c3464 a b) := tc_inv a b (p22462 a b)
theorem p22464 : (c3464 a b) = (c3819 a b) := tc_sym (p22457 a b)
theorem p22465 : (c3464 a b) * TCGen.eval a b TCGen.B = (c3461 a b) := tc_cong a b (p22464 a b) (p22356 a b) rfl
theorem p22467 : (c850 a b) = (c3886 a b) := tc_sym (p22460 a b)
theorem p22468 : (c2544 a b) = (c3887 a b) := tc_col a b (p22467 a b) (p18177 a b) (p12839 a b)
theorem p22469 : (c3887 a b) = (c2544 a b) := tc_sym (p22468 a b)
theorem p22470 : (c2544 a b) = (c3887 a b) := tc_sym (p22469 a b)
theorem p22471 : (c5192 a b) = (c3888 a b) := tc_col a b (p22470 a b) (p18780 a b) (p12841 a b)
theorem p22472 : (c3888 a b) = (c5192 a b) := tc_sym (p22471 a b)
theorem p22473 : (c5192 a b) = (c3888 a b) := tc_sym (p22472 a b)
theorem p22474 : (c3888 a b) = (c5192 a b) := tc_sym (p22473 a b)
theorem p22475 : (c3888 a b) * TCGen.eval a b TCGen.b = (c2544 a b) := tc_cong a b (p22474 a b) (p18779 a b) rfl
theorem p22476 : (c2544 a b) * TCGen.eval a b TCGen.B = (c3888 a b) := tc_inv a b (p22475 a b)
theorem p22477 : (c3888 a b) = (c5192 a b) := tc_sym (p22473 a b)
theorem p22478 : (c4918 a b) = (c5191 a b) := tc_col a b (p22477 a b) (p16810 a b) (p18778 a b)
theorem p22479 : (c5191 a b) = (c4918 a b) := tc_sym (p22478 a b)
theorem p22480 : (c4918 a b) = (c5191 a b) := tc_sym (p22479 a b)
theorem p22481 : (c4917 a b) = (c5190 a b) := tc_col a b (p22480 a b) (p16808 a b) (p18776 a b)
theorem p22482 : (c5190 a b) = (c4917 a b) := tc_sym (p22481 a b)
theorem p22483 : (c4917 a b) = (c5190 a b) := tc_sym (p22482 a b)
theorem p22484 : (c4917 a b) * TCGen.eval a b TCGen.A = (c5189 a b) := tc_cong a b (p22483 a b) (p18774 a b) rfl
theorem p22485 : (c5189 a b) * TCGen.eval a b TCGen.a = (c4917 a b) := tc_inv a b (p22484 a b)
theorem p22486 : (c3512 a b) * TCGen.eval a b TCGen.B = (c5672 a b) := rfl
theorem p22487 : (c5672 a b) * TCGen.eval a b TCGen.b = (c3512 a b) := tc_inv a b (p22486 a b)
theorem p22488 : (c5672 a b) * TCGen.eval a b TCGen.a = (c2059 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p22115 a b)) (p22121 a b)) (p11389 a b)) (p22486 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p392 a b)) (p6495 a b)) (p6507 a b)) rfl
theorem p22489 : (c2059 a b) * TCGen.eval a b TCGen.A = (c5672 a b) := tc_inv a b (p22488 a b)
theorem p22490 : (c1445 a b) * TCGen.eval a b TCGen.a = (c5673 a b) := rfl
theorem p22491 : (c5673 a b) * TCGen.eval a b TCGen.A = (c1445 a b) := tc_inv a b (p22490 a b)
theorem p22492 : (c5673 a b) * TCGen.eval a b TCGen.a = (c5674 a b) := rfl
theorem p22494 : (c5674 a b) * TCGen.eval a b TCGen.B = (c5675 a b) := rfl
theorem p22496 : (c5675 a b) * TCGen.eval a b TCGen.a = (c5676 a b) := rfl
theorem p22498 : (c5676 a b) * TCGen.eval a b TCGen.a = (c3551 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p22115 a b)) (p3634 a b)) (p22108 a b)) (p22490 a b)) (p22492 a b)) (p22494 a b)) (p22496 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p392 a b)) (p6495 a b)) (p11464 a b)) (p11488 a b)) rfl
theorem p22500 : (c296 a b) * TCGen.eval a b TCGen.a = (c5677 a b) := rfl
theorem p22501 : (c5677 a b) * TCGen.eval a b TCGen.A = (c296 a b) := tc_inv a b (p22500 a b)
theorem p22502 : (c5677 a b) * TCGen.eval a b TCGen.b = (c5678 a b) := rfl
theorem p22504 : (c5678 a b) * TCGen.eval a b TCGen.b = (c5679 a b) := rfl
theorem p22506 : (c5679 a b) * TCGen.eval a b TCGen.a = (c3585 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p22115 a b)) (p22135 a b)) (p783 a b)) (p22500 a b)) (p22502 a b)) (p22504 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p391 a b)) (p400 a b)) (p3747 a b)) (p5027 a b)) (p12119 a b)) rfl
theorem p22507 : (c3585 a b) * TCGen.eval a b TCGen.A = (c5679 a b) := tc_inv a b (p22506 a b)
theorem p22508 : (c5677 a b) * TCGen.eval a b TCGen.B = (c5680 a b) := rfl
theorem p22510 : (c5680 a b) * TCGen.eval a b TCGen.B = (c5679 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p22115 a b)) (p22121 a b)) (p10843 a b)) (p22500 a b)) (p22508 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p392 a b)) (p6413 a b)) (p3747 a b)) (p3745 a b)) (p11566 a b)) (p22507 a b)) rfl
theorem p22511 : (c5679 a b) * TCGen.eval a b TCGen.b = (c5680 a b) := tc_inv a b (p22510 a b)
theorem p22512 : (c2108 a b) * TCGen.eval a b TCGen.a = (c151 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p22115 a b)) (p3634 a b)) (p3636 a b)) (p11411 a b)) (p19052 a b)) (p10682 a b)) (p5976 a b)) (p19202 a b)) (p6250 a b)) (p20128 a b)) (p1920 a b)) (p397 a b)) (p6449 a b)) (p6657 a b)) (path_step a b (path_nil a b (c150 a b)) (p392 a b)) rfl
theorem p22513 : (c2108 a b) = (c2054 a b) := tc_col_i a b (p22512 a b) (p6495 a b) rfl
theorem p22514 : (c2054 a b) = (c2108 a b) := tc_sym (p22513 a b)
theorem p22515 : (c2108 a b) = (c2054 a b) := tc_sym (p22514 a b)
theorem p22516 : (c2054 a b) = (c2108 a b) := tc_sym (p22515 a b)
theorem p22517 : (c3541 a b) = (c2035 a b) := tc_col a b (p22516 a b) (p11464 a b) (p6658 a b)
theorem p22518 : (c2035 a b) = (c3541 a b) := tc_sym (p22517 a b)
theorem p22519 : (c3541 a b) = (c2035 a b) := tc_sym (p22518 a b)
theorem p22520 : (c2054 a b) = (c2108 a b) := tc_sym (p22515 a b)
theorem p22521 : (c2059 a b) = (c2109 a b) := tc_col a b (p22520 a b) (p6507 a b) (p6659 a b)
theorem p22522 : (c2109 a b) = (c2059 a b) := tc_sym (p22521 a b)
theorem p22526 : (c2035 a b) = (c3541 a b) := tc_sym (p22519 a b)
theorem p22527 : (c2035 a b) * TCGen.eval a b TCGen.a = (c2054 a b) := tc_cong a b (p22526 a b) (p11463 a b) rfl
theorem p22528 : (c2054 a b) * TCGen.eval a b TCGen.A = (c2035 a b) := tc_inv a b (p22527 a b)
theorem p22529 : (c2035 a b) = (c3541 a b) := tc_sym (p22519 a b)
theorem p22530 : (c5322 a b) = (c3551 a b) := tc_col a b (p22529 a b) (p20314 a b) (p11488 a b)
theorem p22531 : (c3551 a b) = (c5322 a b) := tc_sym (p22530 a b)
theorem p22532 : (c5322 a b) = (c3551 a b) := tc_sym (p22531 a b)
theorem p22533 : (c2035 a b) = (c3541 a b) := tc_sym (p22519 a b)
theorem p22534 : (c5658 a b) = (c3540 a b) := tc_col a b (p22533 a b) (p22057 a b) (p11462 a b)
theorem p22535 : (c3540 a b) = (c5658 a b) := tc_sym (p22534 a b)
theorem p22536 : (c5658 a b) = (c3540 a b) := tc_sym (p22535 a b)
theorem p22537 : (c2059 a b) = (c2109 a b) := tc_sym (p22522 a b)
theorem p22538 : (c2052 a b) = (c2110 a b) := tc_col a b (p22537 a b) (p7216 a b) (p6661 a b)
theorem p22539 : (c2110 a b) = (c2052 a b) := tc_sym (p22538 a b)
theorem p22540 : (c3551 a b) = (c5322 a b) := tc_sym (p22532 a b)
theorem p22541 : (c3551 a b) * TCGen.eval a b TCGen.a = (c5323 a b) := tc_cong a b (p22540 a b) (p20316 a b) rfl
theorem p22542 : (c5323 a b) * TCGen.eval a b TCGen.A = (c3551 a b) := tc_inv a b (p22541 a b)
theorem p22543 : (c3551 a b) = (c5322 a b) := tc_sym (p22532 a b)
theorem p22544 : (c3550 a b) = (c5653 a b) := tc_col a b (p22543 a b) (p11486 a b) (p22045 a b)
theorem p22545 : (c5653 a b) = (c3550 a b) := tc_sym (p22544 a b)
theorem p22546 : (c3551 a b) = (c5322 a b) := tc_sym (p22532 a b)
theorem p22547 : (c3551 a b) * TCGen.eval a b TCGen.B = (c2035 a b) := tc_cong a b (p22546 a b) (p20315 a b) rfl
theorem p22548 : (c2035 a b) * TCGen.eval a b TCGen.b = (c3551 a b) := tc_inv a b (p22547 a b)
theorem p22549 : (c3540 a b) = (c5658 a b) := tc_sym (p22536 a b)
theorem p22550 : (c3540 a b) * TCGen.eval a b TCGen.b = (c2035 a b) := tc_cong a b (p22549 a b) (p22058 a b) rfl
theorem p22551 : (c2035 a b) * TCGen.eval a b TCGen.B = (c3540 a b) := tc_inv a b (p22550 a b)
theorem p22552 : (c3540 a b) = (c5658 a b) := tc_sym (p22536 a b)
theorem p22553 : (c3539 a b) = (c5659 a b) := tc_col a b (p22552 a b) (p11460 a b) (p22059 a b)
theorem p22554 : (c5659 a b) = (c3539 a b) := tc_sym (p22553 a b)
theorem p22555 : (c2052 a b) = (c2110 a b) := tc_sym (p22539 a b)
theorem p22556 : (c2052 a b) * TCGen.eval a b TCGen.a = (c2111 a b) := tc_cong a b (p22555 a b) (p6663 a b) rfl
theorem p22557 : (c2111 a b) * TCGen.eval a b TCGen.A = (c2052 a b) := tc_inv a b (p22556 a b)
theorem p22558 : (c3550 a b) = (c5653 a b) := tc_sym (p22545 a b)
theorem p22559 : (c3550 a b) * TCGen.eval a b TCGen.a = (c5654 a b) := tc_cong a b (p22558 a b) (p22047 a b) rfl
theorem p22561 : (c3539 a b) = (c5659 a b) := tc_sym (p22554 a b)
theorem p22562 : (c3539 a b) * TCGen.eval a b TCGen.a = (c5660 a b) := tc_cong a b (p22561 a b) (p22061 a b) rfl
theorem p22563 : (c5660 a b) * TCGen.eval a b TCGen.A = (c3539 a b) := tc_inv a b (p22562 a b)
theorem p22564 : (c5649 a b) * TCGen.eval a b TCGen.b = (c5681 a b) := rfl
theorem p22566 : (c5681 a b) * TCGen.eval a b TCGen.A = (c5682 a b) := rfl
theorem p22567 : (c5682 a b) * TCGen.eval a b TCGen.a = (c5681 a b) := tc_inv a b (p22566 a b)
theorem p22568 : (c5681 a b) * TCGen.eval a b TCGen.a = (c5683 a b) := rfl
theorem p22570 : (c5683 a b) * TCGen.eval a b TCGen.b = (c5684 a b) := rfl
theorem p22571 : (c5684 a b) * TCGen.eval a b TCGen.B = (c5683 a b) := tc_inv a b (p22570 a b)
theorem p22572 : (c5684 a b) * TCGen.eval a b TCGen.A = (c5685 a b) := rfl
theorem p22573 : (c5685 a b) * TCGen.eval a b TCGen.a = (c5684 a b) := tc_inv a b (p22572 a b)
theorem p22574 : (c5685 a b) * TCGen.eval a b TCGen.a = (c3576 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p22115 a b)) (p3634 a b)) (p11442 a b)) (p11440 a b)) (p11439 a b)) (p22124 a b)) (p22564 a b)) (p22566 a b)) (p22567 a b)) (p22568 a b)) (p22570 a b)) (p22572 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p22115 a b)) (p22121 a b)) (p11544 a b)) rfl
theorem p22575 : (c5684 a b) = (c3576 a b) := tc_col a b rfl (p22573 a b) (p22574 a b)
theorem p22576 : (c3576 a b) = (c5684 a b) := tc_sym (p22575 a b)
theorem p22577 : (c5684 a b) = (c3576 a b) := tc_sym (p22576 a b)
theorem p22578 : (c3576 a b) = (c5684 a b) := tc_sym (p22577 a b)
theorem p22579 : (c3576 a b) * TCGen.eval a b TCGen.A = (c5685 a b) := tc_cong a b (p22578 a b) (p22572 a b) rfl
theorem p22580 : (c5685 a b) * TCGen.eval a b TCGen.a = (c3576 a b) := tc_inv a b (p22579 a b)
theorem p22581 : (c3576 a b) = (c5684 a b) := tc_sym (p22577 a b)
theorem p22582 : (c3576 a b) * TCGen.eval a b TCGen.B = (c5683 a b) := tc_cong a b (p22581 a b) (p22571 a b) rfl
theorem p22583 : (c5683 a b) * TCGen.eval a b TCGen.b = (c3576 a b) := tc_inv a b (p22582 a b)
theorem p22584 : (c3532 a b) * TCGen.eval a b TCGen.b = (c5686 a b) := rfl
theorem p22585 : (c5686 a b) * TCGen.eval a b TCGen.B = (c3532 a b) := tc_inv a b (p22584 a b)
theorem p22586 : (c5686 a b) * TCGen.eval a b TCGen.a = (c5687 a b) := rfl
theorem p22588 : (c5687 a b) * TCGen.eval a b TCGen.a = (c5688 a b) := rfl
theorem p22590 : (c5688 a b) * TCGen.eval a b TCGen.b = (c5689 a b) := rfl
theorem p22592 : (c5689 a b) * TCGen.eval a b TCGen.b = (c5690 a b) := rfl
theorem p22594 : (c5690 a b) * TCGen.eval a b TCGen.a = (c5691 a b) := rfl
theorem p22595 : (c5691 a b) * TCGen.eval a b TCGen.A = (c5690 a b) := tc_inv a b (p22594 a b)
theorem p22596 : (c5691 a b) * TCGen.eval a b TCGen.a = (c5692 a b) := rfl
theorem p22597 : (c5692 a b) * TCGen.eval a b TCGen.A = (c5691 a b) := tc_inv a b (p22596 a b)
theorem p22598 : (c5692 a b) * TCGen.eval a b TCGen.b = (c3529 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p22115 a b)) (p3634 a b)) (p11442 a b)) (p22584 a b)) (p22586 a b)) (p22588 a b)) (p22590 a b)) (p22592 a b)) (p22594 a b)) (p22596 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p391 a b)) (p400 a b)) (p3747 a b)) (p11373 a b)) (p11434 a b)) rfl
theorem p22599 : (c3529 a b) * TCGen.eval a b TCGen.B = (c5692 a b) := tc_inv a b (p22598 a b)
theorem p22600 : (c5673 a b) * TCGen.eval a b TCGen.B = (c1544 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p22115 a b)) (p3634 a b)) (p22108 a b)) (p4331 a b)) (p4330 a b)) (p22490 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p22115 a b)) (p22135 a b)) (p22138 a b)) (p3629 a b)) (p3628 a b)) (p4710 a b)) (p4712 a b)) (p19214 a b)) (p19215 a b)) rfl
theorem p22601 : (c5673 a b) = (c1545 a b) := tc_col_i a b (p22600 a b) (p4714 a b) rfl
theorem p22602 : (c1545 a b) = (c5673 a b) := tc_sym (p22601 a b)
theorem p22603 : (c5673 a b) = (c1545 a b) := tc_sym (p22602 a b)
theorem p22604 : (c1545 a b) = (c5673 a b) := tc_sym (p22603 a b)
theorem p22605 : (c1546 a b) = (c5674 a b) := tc_col a b (p22604 a b) (p4716 a b) (p22492 a b)
theorem p22606 : (c5674 a b) = (c1546 a b) := tc_sym (p22605 a b)
theorem p22607 : (c1545 a b) = (c5673 a b) := tc_sym (p22603 a b)
theorem p22608 : (c4701 a b) = (c1445 a b) := tc_col a b (p22607 a b) (p19257 a b) (p22491 a b)
theorem p22609 : (c1445 a b) = (c4701 a b) := tc_sym (p22608 a b)
theorem p22610 : (c4701 a b) = (c1445 a b) := tc_sym (p22609 a b)
theorem p22611 : (c1546 a b) = (c5674 a b) := tc_sym (p22606 a b)
theorem p22612 : (c4716 a b) = (c5675 a b) := tc_col a b (p22611 a b) (p19303 a b) (p22494 a b)
theorem p22613 : (c5675 a b) = (c4716 a b) := tc_sym (p22612 a b)
theorem p22614 : (c1445 a b) = (c4701 a b) := tc_sym (p22610 a b)
theorem p22615 : (c1445 a b) * TCGen.eval a b TCGen.a = (c1545 a b) := tc_cong a b (p22614 a b) (p19258 a b) rfl
theorem p22616 : (c1545 a b) * TCGen.eval a b TCGen.A = (c1445 a b) := tc_inv a b (p22615 a b)
theorem p22617 : (c1445 a b) = (c4701 a b) := tc_sym (p22610 a b)
theorem p22618 : (c1444 a b) = (c4736 a b) := tc_col a b (p22617 a b) (p4331 a b) (p16288 a b)
theorem p22619 : (c4736 a b) = (c1444 a b) := tc_sym (p22618 a b)
theorem p22620 : (c1445 a b) = (c4701 a b) := tc_sym (p22610 a b)
theorem p22621 : (c1210 a b) = (c4700 a b) := tc_col a b (p22620 a b) (p22109 a b) (p16190 a b)
theorem p22622 : (c4700 a b) = (c1210 a b) := tc_sym (p22621 a b)
theorem p22623 : (c1445 a b) = (c4701 a b) := tc_sym (p22610 a b)
theorem p22624 : (c1445 a b) * TCGen.eval a b TCGen.B = (c4734 a b) := tc_cong a b (p22623 a b) (p16291 a b) rfl
theorem p22625 : (c4734 a b) * TCGen.eval a b TCGen.b = (c1445 a b) := tc_inv a b (p22624 a b)
theorem p22626 : (c4716 a b) = (c5675 a b) := tc_sym (p22613 a b)
theorem p22627 : (c4667 a b) = (c5676 a b) := tc_col a b (p22626 a b) (p16232 a b) (p22496 a b)
theorem p22628 : (c5676 a b) = (c4667 a b) := tc_sym (p22627 a b)
theorem p22629 : (c1444 a b) = (c4736 a b) := tc_sym (p22619 a b)
theorem p22630 : (c1443 a b) = (c4828 a b) := tc_col a b (p22629 a b) (p4329 a b) (p16546 a b)
theorem p22631 : (c4828 a b) = (c1443 a b) := tc_sym (p22630 a b)
theorem p22632 : (c1210 a b) = (c4700 a b) := tc_sym (p22622 a b)
theorem p22633 : (c1211 a b) = (c4699 a b) := tc_col a b (p22632 a b) (p3636 a b) (p16188 a b)
theorem p22634 : (c4699 a b) = (c1211 a b) := tc_sym (p22633 a b)
theorem p22635 : (c1210 a b) = (c4700 a b) := tc_sym (p22622 a b)
theorem p22636 : (c3532 a b) = (c5602 a b) := tc_col a b (p22635 a b) (p11442 a b) (p21979 a b)
theorem p22637 : (c5602 a b) = (c3532 a b) := tc_sym (p22636 a b)
theorem p22638 : (c4667 a b) = (c5676 a b) := tc_sym (p22628 a b)
theorem p22639 : (c4773 a b) = (c3551 a b) := tc_col a b (p22638 a b) (p16379 a b) (p22498 a b)
theorem p22640 : (c3551 a b) = (c4773 a b) := tc_sym (p22639 a b)
theorem p22641 : (c4773 a b) = (c3551 a b) := tc_sym (p22640 a b)
theorem p22642 : (c1443 a b) = (c4828 a b) := tc_sym (p22631 a b)
theorem p22643 : (c1443 a b) * TCGen.eval a b TCGen.A = (c4827 a b) := tc_cong a b (p22642 a b) (p16544 a b) rfl
theorem p22644 : (c4827 a b) * TCGen.eval a b TCGen.a = (c1443 a b) := tc_inv a b (p22643 a b)
theorem p22645 : (c1211 a b) = (c4699 a b) := tc_sym (p22634 a b)
theorem p22646 : (c3521 a b) = (c4698 a b) := tc_col a b (p22645 a b) (p11411 a b) (p16186 a b)
theorem p22647 : (c4698 a b) = (c3521 a b) := tc_sym (p22646 a b)
theorem p22648 : (c3532 a b) = (c5602 a b) := tc_sym (p22637 a b)
theorem p22649 : (c5649 a b) = (c5603 a b) := tc_col a b (p22648 a b) (p22124 a b) (p21904 a b)
theorem p22650 : (c5603 a b) = (c5649 a b) := tc_sym (p22649 a b)
theorem p22651 : (c5649 a b) = (c5603 a b) := tc_sym (p22650 a b)
theorem p22652 : (c3532 a b) = (c5602 a b) := tc_sym (p22637 a b)
theorem p22653 : (c3531 a b) = (c730 a b) := tc_col a b (p22652 a b) (p11440 a b) (p21903 a b)
theorem p22654 : (c730 a b) = (c3531 a b) := tc_sym (p22653 a b)
theorem p22655 : (c3531 a b) = (c730 a b) := tc_sym (p22654 a b)
theorem p22656 : (c3532 a b) = (c5602 a b) := tc_sym (p22637 a b)
theorem p22657 : (c5686 a b) = (c4734 a b) := tc_col a b (p22656 a b) (p22584 a b) (p21976 a b)
theorem p22658 : (c4734 a b) = (c5686 a b) := tc_sym (p22657 a b)
theorem p22659 : (c5686 a b) = (c4734 a b) := tc_sym (p22658 a b)
theorem p22660 : (c3551 a b) = (c4773 a b) := tc_sym (p22641 a b)
theorem p22661 : (c3551 a b) * TCGen.eval a b TCGen.A = (c4667 a b) := tc_cong a b (p22660 a b) (p16380 a b) rfl
theorem p22662 : (c4667 a b) * TCGen.eval a b TCGen.a = (c3551 a b) := tc_inv a b (p22661 a b)
theorem p22663 : (c3551 a b) = (c4773 a b) := tc_sym (p22641 a b)
theorem p22664 : (c3550 a b) = (c4809 a b) := tc_col a b (p22663 a b) (p11486 a b) (p16496 a b)
theorem p22665 : (c4809 a b) = (c3550 a b) := tc_sym (p22664 a b)
theorem p22666 : (c3521 a b) = (c4698 a b) := tc_sym (p22647 a b)
theorem p22667 : (c1912 a b) = (c4697 a b) := tc_col a b (p22666 a b) (p19641 a b) (p16184 a b)
theorem p22668 : (c4697 a b) = (c1912 a b) := tc_sym (p22667 a b)
theorem p22669 : (c5603 a b) = (c5649 a b) := tc_sym (p22651 a b)
theorem p22670 : (c5603 a b) * TCGen.eval a b TCGen.a = (c5650 a b) := tc_cong a b (p22669 a b) (p22035 a b) rfl
theorem p22671 : (c5650 a b) * TCGen.eval a b TCGen.A = (c5603 a b) := tc_inv a b (p22670 a b)
theorem p22672 : (c5603 a b) = (c5649 a b) := tc_sym (p22651 a b)
theorem p22673 : (c5603 a b) * TCGen.eval a b TCGen.A = (c3532 a b) := tc_cong a b (p22672 a b) (p22125 a b) rfl
theorem p22674 : (c3532 a b) * TCGen.eval a b TCGen.a = (c5603 a b) := tc_inv a b (p22673 a b)
theorem p22675 : (c5603 a b) = (c5649 a b) := tc_sym (p22651 a b)
theorem p22676 : (c5604 a b) = (c5681 a b) := tc_col a b (p22675 a b) (p21906 a b) (p22564 a b)
theorem p22677 : (c5681 a b) = (c5604 a b) := tc_sym (p22676 a b)
theorem p22678 : (c730 a b) = (c3531 a b) := tc_sym (p22655 a b)
theorem p22679 : (c730 a b) * TCGen.eval a b TCGen.a = (c3532 a b) := tc_cong a b (p22678 a b) (p11439 a b) rfl
theorem p22680 : (c3532 a b) * TCGen.eval a b TCGen.A = (c730 a b) := tc_inv a b (p22679 a b)
theorem p22681 : (c730 a b) = (c3531 a b) := tc_sym (p22655 a b)
theorem p22682 : (c5389 a b) = (c3530 a b) := tc_col a b (p22681 a b) (p20688 a b) (p11438 a b)
theorem p22683 : (c3530 a b) = (c5389 a b) := tc_sym (p22682 a b)
theorem p22684 : (c5389 a b) = (c3530 a b) := tc_sym (p22683 a b)
theorem p22685 : (c4734 a b) = (c5686 a b) := tc_sym (p22659 a b)
theorem p22686 : (c4734 a b) * TCGen.eval a b TCGen.a = (c5687 a b) := tc_cong a b (p22685 a b) (p22586 a b) rfl
theorem p22687 : (c5687 a b) * TCGen.eval a b TCGen.A = (c4734 a b) := tc_inv a b (p22686 a b)
theorem p22688 : (c4734 a b) = (c5686 a b) := tc_sym (p22659 a b)
theorem p22689 : (c4734 a b) * TCGen.eval a b TCGen.B = (c3532 a b) := tc_cong a b (p22688 a b) (p22585 a b) rfl
theorem p22690 : (c3532 a b) * TCGen.eval a b TCGen.b = (c4734 a b) := tc_inv a b (p22689 a b)
theorem p22691 : (c3550 a b) = (c4809 a b) := tc_sym (p22665 a b)
theorem p22692 : (c3549 a b) = (c4810 a b) := tc_col a b (p22691 a b) (p11484 a b) (p16498 a b)
theorem p22693 : (c4810 a b) = (c3549 a b) := tc_sym (p22692 a b)
theorem p22694 : (c1912 a b) = (c4697 a b) := tc_sym (p22668 a b)
theorem p22695 : (c1913 a b) = (c4696 a b) := tc_col a b (p22694 a b) (p5978 a b) (p16182 a b)
theorem p22696 : (c4696 a b) = (c1913 a b) := tc_sym (p22695 a b)
theorem p22697 : (c5604 a b) = (c5681 a b) := tc_sym (p22677 a b)
theorem p22698 : (c5604 a b) * TCGen.eval a b TCGen.a = (c5683 a b) := tc_cong a b (p22697 a b) (p22568 a b) rfl
theorem p22699 : (c5683 a b) * TCGen.eval a b TCGen.A = (c5604 a b) := tc_inv a b (p22698 a b)
theorem p22700 : (c5604 a b) = (c5681 a b) := tc_sym (p22677 a b)
theorem p22701 : (c5604 a b) * TCGen.eval a b TCGen.A = (c5682 a b) := tc_cong a b (p22700 a b) (p22566 a b) rfl
theorem p22702 : (c5682 a b) * TCGen.eval a b TCGen.a = (c5604 a b) := tc_inv a b (p22701 a b)
theorem p22703 : (c3530 a b) = (c5389 a b) := tc_sym (p22684 a b)
theorem p22704 : (c3530 a b) * TCGen.eval a b TCGen.a = (c730 a b) := tc_cong a b (p22703 a b) (p20687 a b) rfl
theorem p22705 : (c730 a b) * TCGen.eval a b TCGen.A = (c3530 a b) := tc_inv a b (p22704 a b)
theorem p22706 : (c3530 a b) = (c5389 a b) := tc_sym (p22684 a b)
theorem p22707 : (c3530 a b) * TCGen.eval a b TCGen.B = (c5388 a b) := tc_cong a b (p22706 a b) (p20686 a b) rfl
theorem p22708 : (c5388 a b) * TCGen.eval a b TCGen.b = (c3530 a b) := tc_inv a b (p22707 a b)
theorem p22709 : (c3549 a b) = (c4810 a b) := tc_sym (p22693 a b)
theorem p22710 : (c3549 a b) * TCGen.eval a b TCGen.b = (c4811 a b) := tc_cong a b (p22709 a b) (p16500 a b) rfl
theorem p22712 : (c1913 a b) = (c4696 a b) := tc_sym (p22696 a b)
theorem p22713 : (c1914 a b) = (c4233 a b) := tc_col a b (p22712 a b) (p5980 a b) (p16180 a b)
theorem p22714 : (c4233 a b) = (c1914 a b) := tc_sym (p22713 a b)
theorem p22715 : (c1914 a b) = (c4233 a b) := tc_sym (p22714 a b)
theorem p22716 : (c1914 a b) * TCGen.eval a b TCGen.a = (c4329 a b) := tc_cong a b (p22715 a b) (p14821 a b) rfl
theorem p22717 : (c4329 a b) * TCGen.eval a b TCGen.A = (c1914 a b) := tc_inv a b (p22716 a b)
theorem p22718 : (c1914 a b) = (c4233 a b) := tc_sym (p22714 a b)
theorem p22719 : (c1914 a b) * TCGen.eval a b TCGen.b = (c4167 a b) := tc_cong a b (p22718 a b) (p14472 a b) rfl
theorem p22720 : (c4167 a b) * TCGen.eval a b TCGen.B = (c1914 a b) := tc_inv a b (p22719 a b)
theorem p22721 : (c1914 a b) = (c4233 a b) := tc_sym (p22714 a b)
theorem p22722 : (c1915 a b) = (c4154 a b) := tc_col a b (p22721 a b) (p5982 a b) (p14471 a b)
theorem p22723 : (c4154 a b) = (c1915 a b) := tc_sym (p22722 a b)
theorem p22724 : (c1915 a b) = (c4154 a b) := tc_sym (p22723 a b)
theorem p22725 : (c1916 a b) = (c4160 a b) := tc_col a b (p22724 a b) (p5984 a b) (p14248 a b)
theorem p22726 : (c4160 a b) = (c1916 a b) := tc_sym (p22725 a b)
theorem p22727 : (c1915 a b) = (c4154 a b) := tc_sym (p22723 a b)
theorem p22728 : (c1915 a b) * TCGen.eval a b TCGen.A = (c1801 a b) := tc_cong a b (p22727 a b) (p14225 a b) rfl
theorem p22729 : (c1801 a b) * TCGen.eval a b TCGen.a = (c1915 a b) := tc_inv a b (p22728 a b)
theorem p22730 : (c1915 a b) = (c4154 a b) := tc_sym (p22723 a b)
theorem p22731 : (c1915 a b) * TCGen.eval a b TCGen.B = (c4135 a b) := tc_cong a b (p22730 a b) (p14239 a b) rfl
theorem p22732 : (c4135 a b) * TCGen.eval a b TCGen.b = (c1915 a b) := tc_inv a b (p22731 a b)
theorem p22733 : (c1916 a b) = (c4160 a b) := tc_sym (p22726 a b)
theorem p22734 : (c1916 a b) * TCGen.eval a b TCGen.a = (c1800 a b) := tc_cong a b (p22733 a b) (p14599 a b) rfl
theorem p22735 : (c1800 a b) * TCGen.eval a b TCGen.A = (c1916 a b) := tc_inv a b (p22734 a b)
theorem p22736 : (c1916 a b) = (c4160 a b) := tc_sym (p22726 a b)
theorem p22737 : (c1917 a b) = (c4161 a b) := tc_col a b (p22736 a b) (p5986 a b) (p14250 a b)
theorem p22738 : (c4161 a b) = (c1917 a b) := tc_sym (p22737 a b)
theorem p22739 : (c1917 a b) = (c4161 a b) := tc_sym (p22738 a b)
theorem p22740 : (c1918 a b) = (c4326 a b) := tc_col a b (p22739 a b) (p5988 a b) (p14805 a b)
theorem p22741 : (c4326 a b) = (c1918 a b) := tc_sym (p22740 a b)
theorem p22742 : (c1917 a b) = (c4161 a b) := tc_sym (p22738 a b)
theorem p22743 : (c1917 a b) * TCGen.eval a b TCGen.A = (c4162 a b) := tc_cong a b (p22742 a b) (p14252 a b) rfl
theorem p22744 : (c4162 a b) * TCGen.eval a b TCGen.a = (c1917 a b) := tc_inv a b (p22743 a b)
theorem p22745 : (c1918 a b) = (c4326 a b) := tc_sym (p22741 a b)
theorem p22746 : (c1918 a b) * TCGen.eval a b TCGen.b = (c4267 a b) := tc_cong a b (p22745 a b) (p14820 a b) rfl
theorem p22747 : (c4267 a b) * TCGen.eval a b TCGen.B = (c1918 a b) := tc_inv a b (p22746 a b)
theorem p22748 : (c5688 a b) * TCGen.eval a b TCGen.B = (c5693 a b) := rfl
theorem p22750 : (c5693 a b) * TCGen.eval a b TCGen.B = (c5694 a b) := rfl
theorem p22751 : (c5694 a b) * TCGen.eval a b TCGen.b = (c5693 a b) := tc_inv a b (p22750 a b)
theorem p22752 : (c5694 a b) * TCGen.eval a b TCGen.a = (c5695 a b) := rfl
theorem p22753 : (c5695 a b) * TCGen.eval a b TCGen.A = (c5694 a b) := tc_inv a b (p22752 a b)
theorem p22754 : (c5695 a b) * TCGen.eval a b TCGen.a = (c5696 a b) := rfl
theorem p22755 : (c5696 a b) * TCGen.eval a b TCGen.A = (c5695 a b) := tc_inv a b (p22754 a b)
theorem p22756 : (c5696 a b) * TCGen.eval a b TCGen.B = (c1737 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p22115 a b)) (p3634 a b)) (p22108 a b)) (p22624 a b)) (p22686 a b)) (p22588 a b)) (p22748 a b)) (p22750 a b)) (p22752 a b)) (p22754 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p392 a b)) (p6413 a b)) (p3747 a b)) (p11373 a b)) (p20428 a b)) rfl
theorem p22757 : (c1737 a b) * TCGen.eval a b TCGen.b = (c5696 a b) := tc_inv a b (p22756 a b)
theorem p22758 : (c1339 a b) * TCGen.eval a b TCGen.a = (c5697 a b) := rfl
theorem p22759 : (c5697 a b) * TCGen.eval a b TCGen.A = (c1339 a b) := tc_inv a b (p22758 a b)
theorem p22760 : (c5697 a b) * TCGen.eval a b TCGen.B = (c5698 a b) := rfl
theorem p22762 : (c5698 a b) * TCGen.eval a b TCGen.a = (c5699 a b) := rfl
theorem p22764 : (c5699 a b) * TCGen.eval a b TCGen.b = (c5700 a b) := rfl
theorem p22766 : (c5700 a b) * TCGen.eval a b TCGen.a = (c5701 a b) := rfl
theorem p22767 : (c5701 a b) * TCGen.eval a b TCGen.A = (c5700 a b) := tc_inv a b (p22766 a b)
theorem p22768 : (c5701 a b) * TCGen.eval a b TCGen.B = (c5702 a b) := rfl
theorem p22769 : (c5702 a b) * TCGen.eval a b TCGen.b = (c5701 a b) := tc_inv a b (p22768 a b)
theorem p22770 : (c5702 a b) * TCGen.eval a b TCGen.a = (c2053 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p22115 a b)) (p22135 a b)) (p784 a b)) (p833 a b)) (p4006 a b)) (p4023 a b)) (p22758 a b)) (p22760 a b)) (p22762 a b)) (p22764 a b)) (p22766 a b)) (p22768 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p392 a b)) (p6495 a b)) (p6493 a b)) rfl
theorem p22771 : (c2053 a b) * TCGen.eval a b TCGen.A = (c5702 a b) := tc_inv a b (p22770 a b)
theorem p22772 : (c4790 a b) * TCGen.eval a b TCGen.A = (c5703 a b) := rfl
theorem p22773 : (c5703 a b) * TCGen.eval a b TCGen.a = (c4790 a b) := tc_inv a b (p22772 a b)
theorem p22774 : (c5703 a b) * TCGen.eval a b TCGen.b = (c5704 a b) := rfl
theorem p22775 : (c5704 a b) * TCGen.eval a b TCGen.B = (c5703 a b) := tc_inv a b (p22774 a b)
theorem p22776 : (c5704 a b) * TCGen.eval a b TCGen.a = (c5705 a b) := rfl
theorem p22777 : (c5705 a b) * TCGen.eval a b TCGen.A = (c5704 a b) := tc_inv a b (p22776 a b)
theorem p22778 : (c5705 a b) * TCGen.eval a b TCGen.b = (c3637 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p22115 a b)) (p22135 a b)) (p22138 a b)) (p4710 a b)) (p19209 a b)) (p16451 a b)) (p22772 a b)) (p22774 a b)) (p22776 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p391 a b)) (p191 a b)) (p388 a b)) (p11351 a b)) (p11446 a b)) (p11799 a b)) rfl
theorem p22779 : (c3637 a b) * TCGen.eval a b TCGen.B = (c5705 a b) := tc_inv a b (p22778 a b)
theorem p22780 : (c3406 a b) * TCGen.eval a b TCGen.B = (c661 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p22115 a b)) (p22135 a b)) (p22138 a b)) (p3772 a b)) (p3774 a b)) (p22185 a b)) (p22181 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p392 a b)) (p394 a b)) (p6420 a b)) (p1750 a b)) (p1748 a b)) (p14084 a b)) (p1977 a b)) (p1975 a b)) rfl
theorem p22781 : (c3406 a b) = (c3988 a b) := tc_col_i a b (p22780 a b) (p14147 a b) rfl
theorem p22782 : (c3988 a b) = (c3406 a b) := tc_sym (p22781 a b)
theorem p22783 : (c3406 a b) = (c3988 a b) := tc_sym (p22782 a b)
theorem p22784 : (c3403 a b) = (c3985 a b) := tc_col a b (p22783 a b) (p22182 a b) (p20387 a b)
theorem p22785 : (c3985 a b) = (c3403 a b) := tc_sym (p22784 a b)
theorem p22792 : (c3406 a b) = (c3988 a b) := tc_sym (p22782 a b)
theorem p22793 : (c3406 a b) * TCGen.eval a b TCGen.B = (c661 a b) := tc_cong a b (p22792 a b) (p14146 a b) rfl
theorem p22794 : (c661 a b) * TCGen.eval a b TCGen.b = (c3406 a b) := tc_inv a b (p22793 a b)
theorem p22798 : (c3403 a b) = (c3985 a b) := tc_sym (p22785 a b)
theorem p22799 : (c3403 a b) * TCGen.eval a b TCGen.b = (c1636 a b) := tc_cong a b (p22798 a b) (p20389 a b) rfl
theorem p22800 : (c1636 a b) * TCGen.eval a b TCGen.B = (c3403 a b) := tc_inv a b (p22799 a b)
theorem p22801 : (c3403 a b) = (c3985 a b) := tc_sym (p22785 a b)
theorem p22802 : (c1265 a b) = (c4713 a b) := tc_col a b (p22801 a b) (p22184 a b) (p20392 a b)
theorem p22803 : (c4713 a b) = (c1265 a b) := tc_sym (p22802 a b)
theorem p22804 : (c1265 a b) = (c4713 a b) := tc_sym (p22803 a b)
theorem p22805 : (c1264 a b) = (c4723 a b) := tc_col a b (p22804 a b) (p3775 a b) (p16252 a b)
theorem p22806 : (c4723 a b) = (c1264 a b) := tc_sym (p22805 a b)
theorem p22807 : (c1264 a b) = (c4723 a b) := tc_sym (p22806 a b)
theorem p22808 : (c5261 a b) = (c4722 a b) := tc_col a b (p22807 a b) (p19752 a b) (p16250 a b)
theorem p22809 : (c4722 a b) = (c5261 a b) := tc_sym (p22808 a b)
theorem p22810 : (c5261 a b) = (c4722 a b) := tc_sym (p22809 a b)
theorem p22811 : (c4722 a b) = (c5261 a b) := tc_sym (p22810 a b)
theorem p22812 : (c4722 a b) * TCGen.eval a b TCGen.b = (c1264 a b) := tc_cong a b (p22811 a b) (p19753 a b) rfl
theorem p22813 : (c1264 a b) * TCGen.eval a b TCGen.B = (c4722 a b) := tc_inv a b (p22812 a b)
theorem p22814 : (c3513 a b) * TCGen.eval a b TCGen.b = (c5706 a b) := rfl
theorem p22815 : (c5706 a b) * TCGen.eval a b TCGen.B = (c3513 a b) := tc_inv a b (p22814 a b)
theorem p22816 : (c5706 a b) * TCGen.eval a b TCGen.b = (c5672 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p22115 a b)) (p22135 a b)) (p783 a b)) (p10844 a b)) (p11389 a b)) (p11391 a b)) (p22814 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c150 a b)) (p391 a b)) (p400 a b)) (p6414 a b)) (p6495 a b)) (p6493 a b)) (p6491 a b)) (p7215 a b)) (p22489 a b)) rfl
theorem p22817 : (c5672 a b) * TCGen.eval a b TCGen.B = (c5706 a b) := tc_inv a b (p22816 a b)
theorem p22818 : (c3512 a b) * TCGen.eval a b TCGen.a = (c5707 a b) := rfl
theorem p22819 : (c5707 a b) * TCGen.eval a b TCGen.A = (c3512 a b) := tc_inv a b (p22818 a b)
theorem p22820 : (c2059 a b) * TCGen.eval a b TCGen.a = (c5708 a b) := rfl
theorem p22821 : (c5708 a b) * TCGen.eval a b TCGen.A = (c2059 a b) := tc_inv a b (p22820 a b)
theorem p22823 : (c2071 a b) * TCGen.eval a b TCGen.a = (c1253 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p394 a b)) (p6420 a b)) (p1964 a b)) (p6535 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p6413 a b)) (p3747 a b)) (p3745 a b)) rfl
theorem p22824 : (c2071 a b) = (c4081 a b) := tc_col_i a b (p22823 a b) (p13902 a b) rfl
theorem p22825 : (c4081 a b) = (c2071 a b) := tc_sym (p22824 a b)
theorem p22826 : (c2071 a b) = (c4081 a b) := tc_sym (p22825 a b)
theorem p22827 : (c2071 a b) * TCGen.eval a b TCGen.a = (c1253 a b) := tc_cong a b (p22826 a b) (p13901 a b) rfl
theorem p22828 : (c1253 a b) * TCGen.eval a b TCGen.A = (c2071 a b) := tc_inv a b (p22827 a b)
theorem p22829 : (c2071 a b) = (c4081 a b) := tc_sym (p22825 a b)
theorem p22830 : (c4266 a b) = (c4080 a b) := tc_col a b (p22829 a b) (p14648 a b) (p13900 a b)
theorem p22831 : (c4080 a b) = (c4266 a b) := tc_sym (p22830 a b)
theorem p22832 : (c4266 a b) = (c4080 a b) := tc_sym (p22831 a b)
theorem p22833 : (c4080 a b) = (c4266 a b) := tc_sym (p22832 a b)
theorem p22834 : (c4079 a b) = (c4265 a b) := tc_col a b (p22833 a b) (p13898 a b) (p14646 a b)
theorem p22835 : (c4265 a b) = (c4079 a b) := tc_sym (p22834 a b)
theorem p22836 : (c4080 a b) = (c4266 a b) := tc_sym (p22832 a b)
theorem p22837 : (c4080 a b) * TCGen.eval a b TCGen.b = (c2071 a b) := tc_cong a b (p22836 a b) (p14647 a b) rfl
theorem p22838 : (c2071 a b) * TCGen.eval a b TCGen.B = (c4080 a b) := tc_inv a b (p22837 a b)
theorem p22839 : (c4079 a b) = (c4265 a b) := tc_sym (p22835 a b)
theorem p22840 : (c4079 a b) * TCGen.eval a b TCGen.A = (c4264 a b) := tc_cong a b (p22839 a b) (p14644 a b) rfl
theorem p22841 : (c4264 a b) * TCGen.eval a b TCGen.a = (c4079 a b) := tc_inv a b (p22840 a b)
theorem p22842 : (c4079 a b) = (c4265 a b) := tc_sym (p22835 a b)
theorem p22843 : (c4079 a b) * TCGen.eval a b TCGen.B = (c5169 a b) := tc_cong a b (p22842 a b) (p19068 a b) rfl
theorem p22844 : (c5169 a b) * TCGen.eval a b TCGen.b = (c4079 a b) := tc_inv a b (p22843 a b)
theorem p22845 : (c5323 a b) * TCGen.eval a b TCGen.a = (c5709 a b) := rfl
theorem p22847 : (c5709 a b) * TCGen.eval a b TCGen.b = (c5710 a b) := rfl
theorem p22849 : (c5710 a b) * TCGen.eval a b TCGen.a = (c1444 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p394 a b)) (p6449 a b)) (p22548 a b)) (p22541 a b)) (p22845 a b)) (p22847 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p393 a b)) (p11371 a b)) (p3637 a b)) (p22108 a b)) (p4331 a b)) rfl
theorem p22851 : (c3540 a b) * TCGen.eval a b TCGen.a = (c5711 a b) := rfl
theorem p22852 : (c5711 a b) * TCGen.eval a b TCGen.A = (c3540 a b) := tc_inv a b (p22851 a b)
theorem p22853 : (c5711 a b) * TCGen.eval a b TCGen.a = (c5712 a b) := rfl
theorem p22854 : (c5712 a b) * TCGen.eval a b TCGen.A = (c5711 a b) := tc_inv a b (p22853 a b)
theorem p22855 : (c5712 a b) * TCGen.eval a b TCGen.B = (c5713 a b) := rfl
theorem p22856 : (c5713 a b) * TCGen.eval a b TCGen.b = (c5712 a b) := tc_inv a b (p22855 a b)
theorem p22857 : (c5713 a b) * TCGen.eval a b TCGen.a = (c1738 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p394 a b)) (p6449 a b)) (p22551 a b)) (p22851 a b)) (p22853 a b)) (p22855 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p6413 a b)) (p3747 a b)) (p11373 a b)) (p20428 a b)) (p5394 a b)) rfl
theorem p22858 : (c1738 a b) * TCGen.eval a b TCGen.A = (c5713 a b) := tc_inv a b (p22857 a b)
theorem p22859 : (c5708 a b) * TCGen.eval a b TCGen.a = (c5714 a b) := rfl
theorem p22860 : (c5714 a b) * TCGen.eval a b TCGen.A = (c5708 a b) := tc_inv a b (p22859 a b)
theorem p22861 : (c5714 a b) * TCGen.eval a b TCGen.a = (c5715 a b) := rfl
theorem p22862 : (c5715 a b) * TCGen.eval a b TCGen.A = (c5714 a b) := tc_inv a b (p22861 a b)
theorem p22863 : (c5715 a b) * TCGen.eval a b TCGen.b = (c5716 a b) := rfl
theorem p22864 : (c5716 a b) * TCGen.eval a b TCGen.B = (c5715 a b) := tc_inv a b (p22863 a b)
theorem p22865 : (c5716 a b) * TCGen.eval a b TCGen.a = (c5685 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p394 a b)) (p6449 a b)) (p22527 a b)) (p6507 a b)) (p22820 a b)) (p22859 a b)) (p22861 a b)) (p22863 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p393 a b)) (p11371 a b)) (p3637 a b)) (p3635 a b)) (p22121 a b)) (p11544 a b)) (p22579 a b)) rfl
theorem p22866 : (c5685 a b) * TCGen.eval a b TCGen.A = (c5716 a b) := tc_inv a b (p22865 a b)
theorem p22867 : (c2053 a b) * TCGen.eval a b TCGen.a = (c5717 a b) := rfl
theorem p22868 : (c5717 a b) * TCGen.eval a b TCGen.A = (c2053 a b) := tc_inv a b (p22867 a b)
theorem p22869 : (c5717 a b) * TCGen.eval a b TCGen.a = (c5718 a b) := rfl
theorem p22871 : (c5718 a b) * TCGen.eval a b TCGen.a = (c5719 a b) := rfl
theorem p22872 : (c5719 a b) * TCGen.eval a b TCGen.A = (c5718 a b) := tc_inv a b (p22871 a b)
theorem p22873 : (c5719 a b) * TCGen.eval a b TCGen.B = (c5720 a b) := rfl
theorem p22875 : (c5720 a b) * TCGen.eval a b TCGen.a = (c5721 a b) := rfl
theorem p22877 : (c5721 a b) * TCGen.eval a b TCGen.a = (c5722 a b) := rfl
theorem p22878 : (c5722 a b) * TCGen.eval a b TCGen.A = (c5721 a b) := tc_inv a b (p22877 a b)
theorem p22879 : (c5722 a b) * TCGen.eval a b TCGen.a = (c3341 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p394 a b)) (p6449 a b)) (p22527 a b)) (p6493 a b)) (p22867 a b)) (p22869 a b)) (p22871 a b)) (p22873 a b)) (p22875 a b)) (p22877 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p6413 a b)) (p3747 a b)) (p11373 a b)) (p4963 a b)) (p20419 a b)) rfl
theorem p22880 : (c3341 a b) * TCGen.eval a b TCGen.A = (c5722 a b) := tc_inv a b (p22879 a b)
theorem p22881 : (c5323 a b) * TCGen.eval a b TCGen.b = (c1074 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p394 a b)) (p6449 a b)) (p22548 a b)) (p22661 a b)) (p22662 a b)) (p22541 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p394 a b)) (p6420 a b)) (p1750 a b)) (p14116 a b)) (p14115 a b)) (p6430 a b)) (p6426 a b)) (p14393 a b)) (p14392 a b)) rfl
theorem p22882 : (c5323 a b) = (c4185 a b) := tc_col_i a b (p22881 a b) (p14341 a b) rfl
theorem p22883 : (c4185 a b) = (c5323 a b) := tc_sym (p22882 a b)
theorem p22884 : (c5323 a b) = (c4185 a b) := tc_sym (p22883 a b)
theorem p22885 : (c4185 a b) = (c5323 a b) := tc_sym (p22884 a b)
theorem p22886 : (c4185 a b) * TCGen.eval a b TCGen.a = (c5709 a b) := tc_cong a b (p22885 a b) (p22845 a b) rfl
theorem p22887 : (c5709 a b) * TCGen.eval a b TCGen.A = (c4185 a b) := tc_inv a b (p22886 a b)
theorem p22888 : (c4185 a b) = (c5323 a b) := tc_sym (p22884 a b)
theorem p22889 : (c4285 a b) = (c3551 a b) := tc_col a b (p22888 a b) (p14692 a b) (p22542 a b)
theorem p22890 : (c3551 a b) = (c4285 a b) := tc_sym (p22889 a b)
theorem p22891 : (c4285 a b) = (c3551 a b) := tc_sym (p22890 a b)
theorem p22892 : (c4185 a b) = (c5323 a b) := tc_sym (p22884 a b)
theorem p22893 : (c4184 a b) = (c5324 a b) := tc_col a b (p22892 a b) (p14339 a b) (p20318 a b)
theorem p22894 : (c5324 a b) = (c4184 a b) := tc_sym (p22893 a b)
theorem p22895 : (c3551 a b) = (c4285 a b) := tc_sym (p22891 a b)
theorem p22896 : (c3551 a b) * TCGen.eval a b TCGen.a = (c4185 a b) := tc_cong a b (p22895 a b) (p14691 a b) rfl
theorem p22897 : (c4185 a b) * TCGen.eval a b TCGen.A = (c3551 a b) := tc_inv a b (p22896 a b)
theorem p22898 : (c3551 a b) = (c4285 a b) := tc_sym (p22891 a b)
theorem p22899 : (c3550 a b) = (c4284 a b) := tc_col a b (p22898 a b) (p11486 a b) (p14690 a b)
theorem p22900 : (c4284 a b) = (c3550 a b) := tc_sym (p22899 a b)
theorem p22901 : (c4184 a b) = (c5324 a b) := tc_sym (p22894 a b)
theorem p22902 : (c4184 a b) * TCGen.eval a b TCGen.a = (c5325 a b) := tc_cong a b (p22901 a b) (p20320 a b) rfl
theorem p22903 : (c5325 a b) * TCGen.eval a b TCGen.A = (c4184 a b) := tc_inv a b (p22902 a b)
theorem p22904 : (c3550 a b) = (c4284 a b) := tc_sym (p22900 a b)
theorem p22905 : (c3549 a b) = (c4283 a b) := tc_col a b (p22904 a b) (p11484 a b) (p14688 a b)
theorem p22906 : (c4283 a b) = (c3549 a b) := tc_sym (p22905 a b)
theorem p22907 : (c3549 a b) = (c4283 a b) := tc_sym (p22906 a b)
theorem p22908 : (c3549 a b) * TCGen.eval a b TCGen.B = (c4282 a b) := tc_cong a b (p22907 a b) (p14686 a b) rfl
theorem p22910 : (c3540 a b) * TCGen.eval a b TCGen.A = (c5723 a b) := rfl
theorem p22911 : (c5723 a b) * TCGen.eval a b TCGen.a = (c3540 a b) := tc_inv a b (p22910 a b)
theorem p22912 : (c5711 a b) * TCGen.eval a b TCGen.B = (c5724 a b) := rfl
theorem p22913 : (c5724 a b) * TCGen.eval a b TCGen.b = (c5711 a b) := tc_inv a b (p22912 a b)
theorem p22914 : (c5724 a b) * TCGen.eval a b TCGen.A = (c5725 a b) := rfl
theorem p22915 : (c5725 a b) * TCGen.eval a b TCGen.a = (c5724 a b) := tc_inv a b (p22914 a b)
theorem p22916 : (c5725 a b) * TCGen.eval a b TCGen.a = (c637 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p394 a b)) (p6449 a b)) (p22551 a b)) (p22910 a b)) (p22911 a b)) (p22851 a b)) (p22912 a b)) (p22914 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p394 a b)) (p396 a b)) (p1921 a b)) (p20129 a b)) (p20128 a b)) (p1919 a b)) (p1917 a b)) rfl
theorem p22917 : (c5724 a b) = (c637 a b) := tc_col a b rfl (p22915 a b) (p22916 a b)
theorem p22918 : (c637 a b) = (c5724 a b) := tc_sym (p22917 a b)
theorem p22919 : (c5724 a b) = (c637 a b) := tc_sym (p22918 a b)
theorem p22920 : (c637 a b) = (c5724 a b) := tc_sym (p22919 a b)
theorem p22921 : (c637 a b) * TCGen.eval a b TCGen.A = (c5725 a b) := tc_cong a b (p22920 a b) (p22914 a b) rfl
theorem p22922 : (c5725 a b) * TCGen.eval a b TCGen.a = (c637 a b) := tc_inv a b (p22921 a b)
theorem p22923 : (c637 a b) = (c5724 a b) := tc_sym (p22919 a b)
theorem p22924 : (c637 a b) * TCGen.eval a b TCGen.b = (c5711 a b) := tc_cong a b (p22923 a b) (p22913 a b) rfl
theorem p22925 : (c5711 a b) * TCGen.eval a b TCGen.B = (c637 a b) := tc_inv a b (p22924 a b)
theorem p22926 : (c2037 a b) * TCGen.eval a b TCGen.b = (c5726 a b) := rfl
theorem p22927 : (c5726 a b) * TCGen.eval a b TCGen.B = (c2037 a b) := tc_inv a b (p22926 a b)
theorem p22928 : (c5726 a b) * TCGen.eval a b TCGen.a = (c5727 a b) := rfl
theorem p22929 : (c5727 a b) * TCGen.eval a b TCGen.A = (c5726 a b) := tc_inv a b (p22928 a b)
theorem p22930 : (c5727 a b) * TCGen.eval a b TCGen.B = (c5728 a b) := rfl
theorem p22931 : (c5728 a b) * TCGen.eval a b TCGen.b = (c5727 a b) := tc_inv a b (p22930 a b)
theorem p22932 : (c5728 a b) * TCGen.eval a b TCGen.a = (c5729 a b) := rfl
theorem p22933 : (c5729 a b) * TCGen.eval a b TCGen.A = (c5728 a b) := tc_inv a b (p22932 a b)
theorem p22934 : (c5729 a b) * TCGen.eval a b TCGen.b = (c3643 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p394 a b)) (p396 a b)) (p2831 a b)) (p20175 a b)) (p20168 a b)) (p22926 a b)) (p22928 a b)) (p22930 a b)) (p22932 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p6413 a b)) (p3747 a b)) (p5027 a b)) (p11380 a b)) (p12111 a b)) (p12101 a b)) rfl
theorem p22935 : (c3643 a b) * TCGen.eval a b TCGen.B = (c5729 a b) := tc_inv a b (p22934 a b)
theorem p22936 : (c5306 a b) * TCGen.eval a b TCGen.A = (c5730 a b) := rfl
theorem p22937 : (c5730 a b) * TCGen.eval a b TCGen.a = (c5306 a b) := tc_inv a b (p22936 a b)
theorem p22938 : (c5730 a b) * TCGen.eval a b TCGen.b = (c5731 a b) := rfl
theorem p22939 : (c5731 a b) * TCGen.eval a b TCGen.B = (c5730 a b) := tc_inv a b (p22938 a b)
theorem p22940 : (c5731 a b) * TCGen.eval a b TCGen.a = (c5732 a b) := rfl
theorem p22941 : (c5732 a b) * TCGen.eval a b TCGen.A = (c5731 a b) := tc_inv a b (p22940 a b)
theorem p22942 : (c5732 a b) * TCGen.eval a b TCGen.b = (c5733 a b) := rfl
theorem p22943 : (c5733 a b) * TCGen.eval a b TCGen.B = (c5732 a b) := tc_inv a b (p22942 a b)
theorem p22944 : (c5733 a b) * TCGen.eval a b TCGen.A = (c5683 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p394 a b)) (p396 a b)) (p1921 a b)) (p1919 a b)) (p20194 a b)) (p20196 a b)) (p22936 a b)) (p22938 a b)) (p22940 a b)) (p22942 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p393 a b)) (p22115 a b)) (p22121 a b)) (p11544 a b)) (p22582 a b)) rfl
theorem p22945 : (c5683 a b) * TCGen.eval a b TCGen.a = (c5733 a b) := tc_inv a b (p22944 a b)
theorem p22946 : (c4277 a b) * TCGen.eval a b TCGen.b = (c2071 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p394 a b)) (p396 a b)) (p398 a b)) (p409 a b)) (p1964 a b)) (p6160 a b)) (p14674 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p393 a b)) (p391 a b)) (p400 a b)) (p3747 a b)) (p5027 a b)) (p12119 a b)) (p11565 a b)) (p22828 a b)) rfl
theorem p22947 : (c4277 a b) = (c4080 a b) := tc_col_i a b (p22946 a b) (p22838 a b) rfl
theorem p22948 : (c4080 a b) = (c4277 a b) := tc_sym (p22947 a b)
theorem p22949 : (c4277 a b) = (c4080 a b) := tc_sym (p22948 a b)
theorem p22950 : (c4080 a b) = (c4277 a b) := tc_sym (p22949 a b)
theorem p22951 : (c4079 a b) = (c4276 a b) := tc_col a b (p22950 a b) (p13898 a b) (p14672 a b)
theorem p22952 : (c4276 a b) = (c4079 a b) := tc_sym (p22951 a b)
theorem p22953 : (c4080 a b) = (c4277 a b) := tc_sym (p22949 a b)
theorem p22954 : (c4080 a b) * TCGen.eval a b TCGen.B = (c1985 a b) := tc_cong a b (p22953 a b) (p14673 a b) rfl
theorem p22955 : (c1985 a b) * TCGen.eval a b TCGen.b = (c4080 a b) := tc_inv a b (p22954 a b)
theorem p22956 : (c4079 a b) = (c4276 a b) := tc_sym (p22952 a b)
theorem p22957 : (c4264 a b) = (c4275 a b) := tc_col a b (p22956 a b) (p22840 a b) (p14670 a b)
theorem p22958 : (c4275 a b) = (c4264 a b) := tc_sym (p22957 a b)
theorem p22959 : (c4264 a b) = (c4275 a b) := tc_sym (p22958 a b)
theorem p22960 : (c4264 a b) * TCGen.eval a b TCGen.b = (c4274 a b) := tc_cong a b (p22959 a b) (p14668 a b) rfl
theorem p22961 : (c4274 a b) * TCGen.eval a b TCGen.B = (c4264 a b) := tc_inv a b (p22960 a b)
theorem p22962 : (c4764 a b) * TCGen.eval a b TCGen.B = (c1912 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p394 a b)) (p6420 a b)) (p408 a b)) (p399 a b)) (p2831 a b)) (p20175 a b)) (p20177 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c151 a b)) (p6413 a b)) (p401 a b)) (p390 a b)) (p11371 a b)) (p11388 a b)) (p13832 a b)) (p11555 a b)) (p19641 a b)) rfl
theorem p22963 : (c4764 a b) = (c1913 a b) := tc_col_i a b (p22962 a b) (p5978 a b) rfl
theorem p22964 : (c1913 a b) = (c4764 a b) := tc_sym (p22963 a b)
theorem p22965 : (c4764 a b) = (c1913 a b) := tc_sym (p22964 a b)
theorem p22966 : (c1913 a b) = (c4764 a b) := tc_sym (p22965 a b)
theorem p22967 : (c1914 a b) = (c4765 a b) := tc_col a b (p22966 a b) (p5980 a b) (p16359 a b)
theorem p22968 : (c4765 a b) = (c1914 a b) := tc_sym (p22967 a b)
theorem p22969 : (c1913 a b) = (c4764 a b) := tc_sym (p22965 a b)
theorem p22970 : (c1913 a b) * TCGen.eval a b TCGen.b = (c2040 a b) := tc_cong a b (p22969 a b) (p20178 a b) rfl
theorem p22971 : (c2040 a b) * TCGen.eval a b TCGen.B = (c1913 a b) := tc_inv a b (p22970 a b)
theorem p22972 : (c1914 a b) = (c4765 a b) := tc_sym (p22968 a b)
theorem p22973 : (c4167 a b) = (c4766 a b) := tc_col a b (p22972 a b) (p22719 a b) (p16361 a b)
theorem p22974 : (c4766 a b) = (c4167 a b) := tc_sym (p22973 a b)
theorem p22975 : (c4167 a b) = (c4766 a b) := tc_sym (p22974 a b)
theorem p22976 : (c4220 a b) = (c4767 a b) := tc_col a b (p22975 a b) (p14441 a b) (p16363 a b)
theorem p22977 : (c4767 a b) = (c4220 a b) := tc_sym (p22976 a b)
theorem p22978 : (c4220 a b) = (c4767 a b) := tc_sym (p22977 a b)
theorem p22979 : (c4220 a b) * TCGen.eval a b TCGen.B = (c4768 a b) := tc_cong a b (p22978 a b) (p16365 a b) rfl
theorem p22980 : (c4768 a b) * TCGen.eval a b TCGen.b = (c4220 a b) := tc_inv a b (p22979 a b)
theorem p22981 : (c5714 a b) * TCGen.eval a b TCGen.b = (c4149 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p6449 a b)) (p22527 a b)) (p6507 a b)) (p22820 a b)) (p22859 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p6420 a b)) (p1750 a b)) (p14116 a b)) (p14125 a b)) (p14213 a b)) (p14210 a b)) rfl
theorem p22982 : (c4149 a b) * TCGen.eval a b TCGen.B = (c5714 a b) := tc_inv a b (p22981 a b)
theorem p22983 : (c5718 a b) * TCGen.eval a b TCGen.B = (c5317 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p6449 a b)) (p22527 a b)) (p6493 a b)) (p22867 a b)) (p22869 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p396 a b)) (p1921 a b)) (p20129 a b)) (p20305 a b)) (p20303 a b)) (p20300 a b)) rfl
theorem p22984 : (c5317 a b) * TCGen.eval a b TCGen.b = (c5718 a b) := tc_inv a b (p22983 a b)
theorem p22985 : (c3550 a b) * TCGen.eval a b TCGen.b = (c3540 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p6449 a b)) (p22548 a b)) (p22661 a b)) (p22662 a b)) (p11486 a b)) (p11484 a b)) (p11483 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p6449 a b)) (p22551 a b)) (p22910 a b)) (p22911 a b)) rfl
theorem p22986 : (c3550 a b) = (c3539 a b) := tc_col_i a b (p22985 a b) (p11460 a b) rfl
theorem p22987 : (c3539 a b) = (c3550 a b) := tc_sym (p22986 a b)

end BurnsideFiniteness.B24
