import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf17

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p58697 : (c9071 a b) = (c9334 a b) := tc_sym (p58696 a b)
theorem p58698 : (c9540 a b) = (c9335 a b) := tc_col a b (p58697 a b) (p56703 a b) (p51002 a b)
theorem p58699 : (c9335 a b) = (c9540 a b) := tc_sym (p58698 a b)
theorem p58700 : (c9540 a b) = (c9335 a b) := tc_sym (p58699 a b)
theorem p58701 : (c9335 a b) = (c9540 a b) := tc_sym (p58700 a b)
theorem p58702 : (c9335 a b) * TCGen.eval a b TCGen.a = (c9541 a b) := tc_cong a b (p58701 a b) (p53028 a b) rfl
theorem p58703 : (c9541 a b) * TCGen.eval a b TCGen.A = (c9335 a b) := tc_inv a b (p58702 a b)
theorem p58704 : (c9335 a b) = (c9540 a b) := tc_sym (p58700 a b)
theorem p58705 : (c9335 a b) * TCGen.eval a b TCGen.B = (c9071 a b) := tc_cong a b (p58704 a b) (p56704 a b) rfl
theorem p58706 : (c9071 a b) * TCGen.eval a b TCGen.b = (c9335 a b) := tc_inv a b (p58705 a b)
theorem p58707 : (c7877 a b) * TCGen.eval a b TCGen.B = (c10028 a b) := rfl
theorem p58708 : (c10028 a b) * TCGen.eval a b TCGen.b = (c7877 a b) := tc_inv a b (p58707 a b)
theorem p58709 : (c10028 a b) * TCGen.eval a b TCGen.A = (c10029 a b) := rfl
theorem p58710 : (c10029 a b) * TCGen.eval a b TCGen.a = (c10028 a b) := tc_inv a b (p58709 a b)
theorem p58711 : (c10028 a b) * TCGen.eval a b TCGen.a = (c9909 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c730 a b)) (p22679 a b)) (p22674 a b)) (p21924 a b)) (p57836 a b)) (p57837 a b)) (p57833 a b)) (p58707 a b)) (p58709 a b)) (p58710 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c730 a b)) (p22679 a b)) (p22690 a b)) (p16278 a b)) (p54295 a b)) (p54294 a b)) (p57447 a b)) rfl
theorem p58712 : (c9909 a b) * TCGen.eval a b TCGen.A = (c10028 a b) := tc_inv a b (p58711 a b)
theorem p58713 : (c9909 a b) * TCGen.eval a b TCGen.a = (c9439 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c730 a b)) (p22679 a b)) (p22690 a b)) (p16278 a b)) (p57447 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c730 a b)) (p4582 a b)) (p1844 a b)) (p4572 a b)) (p4559 a b)) (p2211 a b)) (p4261 a b)) (p3953 a b)) (p4200 a b)) (p4446 a b)) (p16956 a b)) (p52162 a b)) rfl
theorem p58714 : (c9439 a b) * TCGen.eval a b TCGen.A = (c9909 a b) := tc_inv a b (p58713 a b)
theorem p58715 : (c7930 a b) * TCGen.eval a b TCGen.b = (c9890 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c734 a b)) (p14097 a b)) (p21795 a b)) (p41348 a b)) (p41337 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c734 a b)) (p6369 a b)) (p38469 a b)) (p27607 a b)) (p38489 a b)) (p51787 a b)) (p57343 a b)) (p57339 a b)) rfl
theorem p58716 : (c9890 a b) * TCGen.eval a b TCGen.B = (c7930 a b) := tc_inv a b (p58715 a b)
theorem p58717 : (c9741 a b) * TCGen.eval a b TCGen.B = (c9893 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c734 a b)) (p14097 a b)) (p10322 a b)) (p41345 a b)) (p41337 a b)) (p55426 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c734 a b)) (p36417 a b)) (p51754 a b)) (p27607 a b)) (p56745 a b)) (p56741 a b)) (p57343 a b)) rfl
theorem p58718 : (c9893 a b) * TCGen.eval a b TCGen.b = (c9741 a b) := tc_inv a b (p58717 a b)
theorem p58719 : (c3961 a b) * TCGen.eval a b TCGen.a = (c10030 a b) := rfl
theorem p58720 : (c10030 a b) * TCGen.eval a b TCGen.A = (c3961 a b) := tc_inv a b (p58719 a b)
theorem p58721 : (c10030 a b) * TCGen.eval a b TCGen.b = (c9979 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c734 a b)) (p14097 a b)) (p21795 a b)) (p21797 a b)) (p41327 a b)) (p58719 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c734 a b)) (p36417 a b)) (p4371 a b)) (p22176 a b)) (p22172 a b)) (p3913 a b)) (p3915 a b)) (p54020 a b)) (p54010 a b)) (p56669 a b)) (p58214 a b)) rfl
theorem p58722 : (c9979 a b) * TCGen.eval a b TCGen.B = (c10030 a b) := tc_inv a b (p58721 a b)
theorem p58723 : (c9926 a b) * TCGen.eval a b TCGen.a = (c10031 a b) := rfl
theorem p58724 : (c10031 a b) * TCGen.eval a b TCGen.A = (c9926 a b) := tc_inv a b (p58723 a b)
theorem p58725 : (c10031 a b) * TCGen.eval a b TCGen.a = (c8462 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c739 a b)) (p2186 a b)) (p2339 a b)) (p36047 a b)) (p4027 a b)) (p51016 a b)) (p57610 a b)) (p58723 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c739 a b)) (p14564 a b)) (p20775 a b)) (p55510 a b)) (p43752 a b)) rfl
theorem p58726 : (c8462 a b) * TCGen.eval a b TCGen.A = (c10031 a b) := tc_inv a b (p58725 a b)
theorem p58727 : (c9468 a b) * TCGen.eval a b TCGen.A = (c9989 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c743 a b)) (p2198 a b)) (p2506 a b)) (p4637 a b)) (p4641 a b)) (p22273 a b)) (p52260 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c743 a b)) (p2365 a b)) (p2269 a b)) (p2378 a b)) (p40869 a b)) (p21915 a b)) (p39920 a b)) (p34299 a b)) (p34297 a b)) (p58355 a b)) rfl
theorem p58728 : (c9989 a b) * TCGen.eval a b TCGen.a = (c9468 a b) := tc_inv a b (p58727 a b)
theorem p58729 : (c8202 a b) * TCGen.eval a b TCGen.b = (c10032 a b) := rfl
theorem p58730 : (c10032 a b) * TCGen.eval a b TCGen.B = (c8202 a b) := tc_inv a b (p58729 a b)
theorem p58731 : (c10032 a b) * TCGen.eval a b TCGen.b = (c8219 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c744 a b)) (p2200 a b)) (p8448 a b)) (p55759 a b)) (p57169 a b)) (p58729 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c744 a b)) (p2285 a b)) (p4438 a b)) (p4788 a b)) (p30945 a b)) (p42011 a b)) (p42009 a b)) rfl
theorem p58732 : (c8219 a b) * TCGen.eval a b TCGen.B = (c10032 a b) := tc_inv a b (p58731 a b)
theorem p58733 : (c3088 a b) * TCGen.eval a b TCGen.b = (c10033 a b) := rfl
theorem p58734 : (c10033 a b) * TCGen.eval a b TCGen.B = (c3088 a b) := tc_inv a b (p58733 a b)
theorem p58735 : (c10033 a b) * TCGen.eval a b TCGen.b = (c10034 a b) := rfl
theorem p58736 : (c10034 a b) * TCGen.eval a b TCGen.B = (c10033 a b) := tc_inv a b (p58735 a b)
theorem p58737 : (c10034 a b) * TCGen.eval a b TCGen.a = (c6157 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c744 a b)) (p2200 a b)) (p12066 a b)) (p50970 a b)) (p8689 a b)) (p8691 a b)) (p56522 a b)) (p58733 a b)) (p58735 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c744 a b)) (p2285 a b)) (p4438 a b)) (p4788 a b)) (p45431 a b)) (p6720 a b)) (p22321 a b)) (p44684 a b)) rfl
theorem p58738 : (c6157 a b) * TCGen.eval a b TCGen.A = (c10034 a b) := tc_inv a b (p58737 a b)
theorem p58739 : (c8330 a b) * TCGen.eval a b TCGen.a = (c6157 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c744 a b)) (p2200 a b)) (p12066 a b)) (p2412 a b)) (p55046 a b)) (p8691 a b)) (p56522 a b)) (p10099 a b)) (p42645 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c744 a b)) (p2506 a b)) (p2508 a b)) (p4788 a b)) (p45431 a b)) (p22296 a b)) (p52341 a b)) (p44684 a b)) rfl
theorem p58740 : (c8330 a b) = (c10034 a b) := tc_col_i a b (p58739 a b) (p58738 a b) rfl
theorem p58741 : (c10034 a b) = (c8330 a b) := tc_sym (p58740 a b)
theorem p58742 : (c8330 a b) = (c10034 a b) := tc_sym (p58741 a b)
theorem p58743 : (c8330 a b) * TCGen.eval a b TCGen.a = (c6157 a b) := tc_cong a b (p58742 a b) (p58737 a b) rfl
theorem p58744 : (c6157 a b) * TCGen.eval a b TCGen.A = (c8330 a b) := tc_inv a b (p58743 a b)
theorem p58745 : (c8330 a b) = (c10034 a b) := tc_sym (p58741 a b)
theorem p58746 : (c8330 a b) * TCGen.eval a b TCGen.B = (c10033 a b) := tc_cong a b (p58745 a b) (p58736 a b) rfl
theorem p58747 : (c10033 a b) * TCGen.eval a b TCGen.b = (c8330 a b) := tc_inv a b (p58746 a b)
theorem p58748 : (c9750 a b) * TCGen.eval a b TCGen.b = (c10035 a b) := rfl
theorem p58749 : (c10035 a b) * TCGen.eval a b TCGen.B = (c9750 a b) := tc_inv a b (p58748 a b)
theorem p58750 : (c10035 a b) * TCGen.eval a b TCGen.a = (c9819 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c744 a b)) (p2200 a b)) (p8448 a b)) (p49459 a b)) (p49414 a b)) (p55724 a b)) (p58748 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c744 a b)) (p2506 a b)) (p4637 a b)) (p22246 a b)) (p2736 a b)) (p7727 a b)) (p7723 a b)) (p7947 a b)) (p53317 a b)) (p56369 a b)) rfl
theorem p58751 : (c9819 a b) * TCGen.eval a b TCGen.A = (c10035 a b) := tc_inv a b (p58750 a b)
theorem p58752 : (c2585 a b) * TCGen.eval a b TCGen.B = (c10036 a b) := rfl
theorem p58753 : (c10036 a b) * TCGen.eval a b TCGen.b = (c2585 a b) := tc_inv a b (p58752 a b)
theorem p58754 : (c10036 a b) * TCGen.eval a b TCGen.a = (c10037 a b) := rfl
theorem p58756 : (c10037 a b) * TCGen.eval a b TCGen.b = (c10038 a b) := rfl
theorem p58758 : (c10038 a b) * TCGen.eval a b TCGen.A = (c10039 a b) := rfl
theorem p58760 : (c10039 a b) * TCGen.eval a b TCGen.B = (c10040 a b) := rfl
theorem p58762 : (c10040 a b) * TCGen.eval a b TCGen.a = (c10041 a b) := rfl
theorem p58764 : (c10041 a b) * TCGen.eval a b TCGen.b = (c10042 a b) := rfl
theorem p58766 : (c10042 a b) * TCGen.eval a b TCGen.A = (c10043 a b) := rfl
theorem p58768 : (c10043 a b) * TCGen.eval a b TCGen.B = (c9952 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c744 a b)) (p2200 a b)) (p8448 a b)) (p8450 a b)) (p58752 a b)) (p58754 a b)) (p58756 a b)) (p58758 a b)) (p58760 a b)) (p58762 a b)) (p58764 a b)) (p58766 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c744 a b)) (p2506 a b)) (p47461 a b)) (p47477 a b)) (p58002 a b)) rfl
theorem p58770 : (c778 a b) * TCGen.eval a b TCGen.a = (c7485 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c745 a b)) (p12066 a b)) (p2284 a b)) (p2365 a b)) (p2269 a b)) (p2271 a b)) (p2370 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c745 a b)) (p8448 a b)) (p8450 a b)) (p57686 a b)) (p55789 a b)) (p33148 a b)) rfl
theorem p58771 : (c7485 a b) * TCGen.eval a b TCGen.A = (c778 a b) := tc_inv a b (p58770 a b)
theorem p58772 : (c9839 a b) * TCGen.eval a b TCGen.a = (c8208 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c745 a b)) (p12066 a b)) (p50970 a b)) (p8689 a b)) (p8691 a b)) (p8693 a b)) (p56486 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c745 a b)) (p2202 a b)) (p41973 a b)) (p41971 a b)) (p5775 a b)) (p41974 a b)) rfl
theorem p58773 : (c8208 a b) * TCGen.eval a b TCGen.A = (c9839 a b) := tc_inv a b (p58772 a b)
theorem p58774 : (c8208 a b) * TCGen.eval a b TCGen.B = (c9752 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c745 a b)) (p12066 a b)) (p2412 a b)) (p55046 a b)) (p8691 a b)) (p56464 a b)) (p56489 a b)) (p58772 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c745 a b)) (p8448 a b)) (p55759 a b)) (p41971 a b)) (p57781 a b)) rfl
theorem p58775 : (c9752 a b) * TCGen.eval a b TCGen.b = (c8208 a b) := tc_inv a b (p58774 a b)
theorem p58776 : (c9974 a b) * TCGen.eval a b TCGen.b = (c2585 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c745 a b)) (p12066 a b)) (p50970 a b)) (p8688 a b)) (p18271 a b)) (p20971 a b)) (p18287 a b)) (p56079 a b)) (p30433 a b)) (p52855 a b)) (p37747 a b)) (p52863 a b)) (p52617 a b)) (p58193 a b)) (path_step a b (path_step a b (path_nil a b (c745 a b)) (p8448 a b)) (p8450 a b)) rfl
theorem p58777 : (c9974 a b) = (c10036 a b) := tc_col_i a b (p58776 a b) (p58752 a b) rfl
theorem p58778 : (c10036 a b) = (c9974 a b) := tc_sym (p58777 a b)
theorem p58779 : (c9974 a b) = (c10036 a b) := tc_sym (p58778 a b)
theorem p58780 : (c9974 a b) * TCGen.eval a b TCGen.a = (c10037 a b) := tc_cong a b (p58779 a b) (p58754 a b) rfl
theorem p58781 : (c10037 a b) * TCGen.eval a b TCGen.A = (c9974 a b) := tc_inv a b (p58780 a b)
theorem p58782 : (c9974 a b) = (c10036 a b) := tc_sym (p58778 a b)
theorem p58783 : (c9974 a b) * TCGen.eval a b TCGen.b = (c2585 a b) := tc_cong a b (p58782 a b) (p58753 a b) rfl
theorem p58784 : (c2585 a b) * TCGen.eval a b TCGen.B = (c9974 a b) := tc_inv a b (p58783 a b)
theorem p58785 : (c9189 a b) * TCGen.eval a b TCGen.b = (c10044 a b) := rfl
theorem p58786 : (c10044 a b) * TCGen.eval a b TCGen.B = (c9189 a b) := tc_inv a b (p58785 a b)
theorem p58787 : (c10044 a b) * TCGen.eval a b TCGen.a = (c8162 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c745 a b)) (p12066 a b)) (p50970 a b)) (p50963 a b)) (p55868 a b)) (p50368 a b)) (p49695 a b)) (p49693 a b)) (p58785 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c745 a b)) (p2202 a b)) (p2204 a b)) (p54042 a b)) (p6919 a b)) (p6917 a b)) (p41689 a b)) (p41691 a b)) rfl
theorem p58788 : (c8162 a b) * TCGen.eval a b TCGen.A = (c10044 a b) := tc_inv a b (p58787 a b)
theorem p58789 : (c9806 a b) * TCGen.eval a b TCGen.b = (c10045 a b) := rfl
theorem p58790 : (c10045 a b) * TCGen.eval a b TCGen.B = (c9806 a b) := tc_inv a b (p58789 a b)
theorem p58791 : (c10045 a b) * TCGen.eval a b TCGen.A = (c8136 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c745 a b)) (p12066 a b)) (p50970 a b)) (p50963 a b)) (p24261 a b)) (p56329 a b)) (p58789 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c745 a b)) (p8448 a b)) (p49459 a b)) (p49414 a b)) (p55727 a b)) (p50936 a b)) (p21000 a b)) (p50931 a b)) (p41473 a b)) (p41487 a b)) rfl
theorem p58792 : (c8136 a b) * TCGen.eval a b TCGen.a = (c10045 a b) := tc_inv a b (p58791 a b)
theorem p58793 : (c8680 a b) * TCGen.eval a b TCGen.a = (c9940 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c746 a b)) (p2204 a b)) (p2206 a b)) (p20655 a b)) (p20665 a b)) (p19174 a b)) (p14261 a b)) (p34420 a b)) (p45266 a b)) (p46327 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c746 a b)) (p41973 a b)) (p41971 a b)) (p5774 a b)) (p41953 a b)) (p57802 a b)) (p57798 a b)) rfl
theorem p58794 : (c9940 a b) * TCGen.eval a b TCGen.A = (c8680 a b) := tc_inv a b (p58793 a b)
theorem p58795 : (c8126 a b) * TCGen.eval a b TCGen.A = (c10046 a b) := rfl
theorem p58796 : (c10046 a b) * TCGen.eval a b TCGen.a = (c8126 a b) := tc_inv a b (p58795 a b)
theorem p58797 : (c10046 a b) * TCGen.eval a b TCGen.b = (c9940 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c746 a b)) (p2204 a b)) (p38111 a b)) (p50806 a b)) (p39081 a b)) (p12867 a b)) (p12869 a b)) (p19717 a b)) (p14652 a b)) (p14515 a b)) (p53803 a b)) (p58795 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c746 a b)) (p41973 a b)) (p57169 a b)) (p57802 a b)) (p57798 a b)) rfl
theorem p58798 : (c9940 a b) * TCGen.eval a b TCGen.B = (c10046 a b) := tc_inv a b (p58797 a b)
theorem p58799 : (c9922 a b) * TCGen.eval a b TCGen.B = (c7330 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c747 a b)) (p2206 a b)) (p20655 a b)) (p53970 a b)) (p53972 a b)) (p57558 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c747 a b)) (p38111 a b)) (p50806 a b)) (p12654 a b)) (p57375 a b)) (p32119 a b)) (p32116 a b)) rfl
theorem p58800 : (c7330 a b) * TCGen.eval a b TCGen.b = (c9922 a b) := tc_inv a b (p58799 a b)
theorem p58801 : (c9772 a b) * TCGen.eval a b TCGen.b = (c10047 a b) := rfl
theorem p58803 : (c10047 a b) * TCGen.eval a b TCGen.a = (c10048 a b) := rfl
theorem p58805 : (c10048 a b) * TCGen.eval a b TCGen.a = (c10049 a b) := rfl
theorem p58806 : (c10049 a b) * TCGen.eval a b TCGen.A = (c10048 a b) := tc_inv a b (p58805 a b)
theorem p58807 : (c10049 a b) * TCGen.eval a b TCGen.b = (c10050 a b) := rfl
theorem p58808 : (c10050 a b) * TCGen.eval a b TCGen.B = (c10049 a b) := tc_inv a b (p58807 a b)
theorem p58809 : (c10050 a b) * TCGen.eval a b TCGen.b = (c10051 a b) := rfl
theorem p58810 : (c10051 a b) * TCGen.eval a b TCGen.B = (c10050 a b) := tc_inv a b (p58809 a b)
theorem p58811 : (c10051 a b) * TCGen.eval a b TCGen.a = (c9935 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c747 a b)) (p2206 a b)) (p20655 a b)) (p20665 a b)) (p45728 a b)) (p42477 a b)) (p3897 a b)) (p55855 a b)) (p58801 a b)) (p58803 a b)) (p58805 a b)) (p58807 a b)) (p58809 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c747 a b)) (p54042 a b)) (p54052 a b)) (p57670 a b)) rfl
theorem p58812 : (c9935 a b) * TCGen.eval a b TCGen.A = (c10051 a b) := tc_inv a b (p58811 a b)
theorem p58813 : (c1304 a b) * TCGen.eval a b TCGen.B = (c10052 a b) := rfl
theorem p58814 : (c10052 a b) * TCGen.eval a b TCGen.b = (c1304 a b) := tc_inv a b (p58813 a b)
theorem p58815 : (c10052 a b) * TCGen.eval a b TCGen.a = (c10053 a b) := rfl
theorem p58817 : (c10053 a b) * TCGen.eval a b TCGen.a = (c10054 a b) := rfl
theorem p58819 : (c10054 a b) * TCGen.eval a b TCGen.B = (c10055 a b) := rfl
theorem p58820 : (c10055 a b) * TCGen.eval a b TCGen.b = (c10054 a b) := tc_inv a b (p58819 a b)
theorem p58821 : (c10055 a b) * TCGen.eval a b TCGen.B = (c10051 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c747 a b)) (p2206 a b)) (p20655 a b)) (p53970 a b)) (p53992 a b)) (p42477 a b)) (p3897 a b)) (p3899 a b)) (p58813 a b)) (p58815 a b)) (p58817 a b)) (p58819 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c747 a b)) (p38111 a b)) (p51006 a b)) (p57670 a b)) (p58812 a b)) rfl
theorem p58822 : (c10051 a b) * TCGen.eval a b TCGen.b = (c10055 a b) := tc_inv a b (p58821 a b)
theorem p58823 : (c1458 a b) * TCGen.eval a b TCGen.B = (c6537 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c748 a b)) (p4261 a b)) (p2546 a b)) (p4185 a b)) (p4187 a b)) (p4362 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c748 a b)) (p2210 a b)) (p29318 a b)) (p28508 a b)) (p11777 a b)) (p35809 a b)) (p35811 a b)) rfl
theorem p58824 : (c6537 a b) * TCGen.eval a b TCGen.b = (c1458 a b) := tc_inv a b (p58823 a b)
theorem p58825 : (c9772 a b) * TCGen.eval a b TCGen.a = (c1468 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c748 a b)) (p4261 a b)) (p2546 a b)) (p3895 a b)) (p42478 a b)) (p42477 a b)) (p3897 a b)) (p55855 a b)) (p55853 a b)) (p55852 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c748 a b)) (p4261 a b)) (p3953 a b)) (p4200 a b)) (p4492 a b)) (p4491 a b)) (p4446 a b)) rfl
theorem p58826 : (c9772 a b) = (c4957 a b) := tc_col_i a b (p58825 a b) (p16954 a b) rfl
theorem p58827 : (c4957 a b) = (c9772 a b) := tc_sym (p58826 a b)
theorem p58828 : (c9772 a b) = (c4957 a b) := tc_sym (p58827 a b)
theorem p58829 : (c4957 a b) = (c9772 a b) := tc_sym (p58828 a b)
theorem p58830 : (c8072 a b) = (c9771 a b) := tc_col a b (p58829 a b) (p45980 a b) (p55853 a b)
theorem p58831 : (c9771 a b) = (c8072 a b) := tc_sym (p58830 a b)
theorem p58832 : (c4957 a b) = (c9772 a b) := tc_sym (p58828 a b)
theorem p58833 : (c7198 a b) = (c10047 a b) := tc_col a b (p58832 a b) (p30538 a b) (p58801 a b)
theorem p58834 : (c10047 a b) = (c7198 a b) := tc_sym (p58833 a b)
theorem p58835 : (c4957 a b) = (c9772 a b) := tc_sym (p58828 a b)
theorem p58836 : (c4957 a b) * TCGen.eval a b TCGen.B = (c1303 a b) := tc_cong a b (p58835 a b) (p55854 a b) rfl
theorem p58837 : (c1303 a b) * TCGen.eval a b TCGen.b = (c4957 a b) := tc_inv a b (p58836 a b)
theorem p58838 : (c8072 a b) = (c9771 a b) := tc_sym (p58831 a b)
theorem p58839 : (c8075 a b) = (c9770 a b) := tc_col a b (p58838 a b) (p40830 a b) (p55851 a b)
theorem p58840 : (c9770 a b) = (c8075 a b) := tc_sym (p58839 a b)
theorem p58841 : (c7198 a b) = (c10047 a b) := tc_sym (p58834 a b)
theorem p58842 : (c7198 a b) * TCGen.eval a b TCGen.a = (c10048 a b) := tc_cong a b (p58841 a b) (p58803 a b) rfl
theorem p58843 : (c10048 a b) * TCGen.eval a b TCGen.A = (c7198 a b) := tc_inv a b (p58842 a b)
theorem p58844 : (c8075 a b) = (c9770 a b) := tc_sym (p58840 a b)
theorem p58845 : (c8984 a b) = (c9769 a b) := tc_col a b (p58844 a b) (p47870 a b) (p55849 a b)
theorem p58846 : (c9769 a b) = (c8984 a b) := tc_sym (p58845 a b)
theorem p58847 : (c8984 a b) = (c9769 a b) := tc_sym (p58846 a b)
theorem p58848 : (c8985 a b) = (c9768 a b) := tc_col a b (p58847 a b) (p47872 a b) (p55847 a b)
theorem p58849 : (c9768 a b) = (c8985 a b) := tc_sym (p58848 a b)
theorem p58850 : (c8985 a b) = (c9768 a b) := tc_sym (p58849 a b)
theorem p58851 : (c8985 a b) * TCGen.eval a b TCGen.A = (c9767 a b) := tc_cong a b (p58850 a b) (p55845 a b) rfl
theorem p58853 : (c1455 a b) * TCGen.eval a b TCGen.a = (c8615 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c748 a b)) (p4261 a b)) (p2546 a b)) (p3895 a b)) (p4354 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c748 a b)) (p2209 a b)) (p2214 a b)) (p2618 a b)) (p18222 a b)) (p5251 a b)) (p5493 a b)) (p4983 a b)) (p4980 a b)) (p5405 a b)) (p29256 a b)) (p45031 a b)) rfl
theorem p58854 : (c8615 a b) * TCGen.eval a b TCGen.A = (c1455 a b) := tc_inv a b (p58853 a b)
theorem p58855 : (c8769 a b) * TCGen.eval a b TCGen.b = (c7125 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c750 a b)) (p4771 a b)) (p4773 a b)) (p18597 a b)) (p40969 a b)) (p48485 a b)) (p40232 a b)) (p46476 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c750 a b)) (p4557 a b)) (p4560 a b)) (p2167 a b)) (p19590 a b)) (p20706 a b)) (p29584 a b)) (p22510 a b)) (p29561 a b)) rfl
theorem p58856 : (c7125 a b) * TCGen.eval a b TCGen.B = (c8769 a b) := tc_inv a b (p58855 a b)
theorem p58857 : (c8561 a b) * TCGen.eval a b TCGen.a = (c8567 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c755 a b)) (p7412 a b)) (p2111 a b)) (p1936 a b)) (p2432 a b)) (p2436 a b)) (p2474 a b)) (p23291 a b)) (p23320 a b)) (p23318 a b)) (p54263 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c755 a b)) (p40608 a b)) (p7961 a b)) (p49811 a b)) (p9556 a b)) (p51360 a b)) rfl
theorem p58858 : (c8561 a b) = (c8870 a b) := tc_col_i a b (p58857 a b) (p51356 a b) rfl
theorem p58859 : (c8870 a b) = (c8561 a b) := tc_sym (p58858 a b)
theorem p58860 : (c8561 a b) = (c8870 a b) := tc_sym (p58859 a b)
theorem p58861 : (c8561 a b) * TCGen.eval a b TCGen.a = (c8567 a b) := tc_cong a b (p58860 a b) (p51357 a b) rfl
theorem p58862 : (c8567 a b) * TCGen.eval a b TCGen.A = (c8561 a b) := tc_inv a b (p58861 a b)
theorem p58866 : (c8561 a b) = (c8870 a b) := tc_sym (p58859 a b)
theorem p58867 : (c8562 a b) = (c8929 a b) := tc_col a b (p58866 a b) (p44791 a b) (p47667 a b)
theorem p58868 : (c8929 a b) = (c8562 a b) := tc_sym (p58867 a b)
theorem p58869 : (c8561 a b) = (c8870 a b) := tc_sym (p58859 a b)
theorem p58870 : (c8561 a b) * TCGen.eval a b TCGen.B = (c8860 a b) := tc_cong a b (p58869 a b) (p47011 a b) rfl
theorem p58871 : (c8860 a b) * TCGen.eval a b TCGen.b = (c8561 a b) := tc_inv a b (p58870 a b)
theorem p58872 : (c8562 a b) = (c8929 a b) := tc_sym (p58868 a b)
theorem p58873 : (c8563 a b) = (c9635 a b) := tc_col a b (p58872 a b) (p44793 a b) (p54093 a b)
theorem p58874 : (c9635 a b) = (c8563 a b) := tc_sym (p58873 a b)
theorem p58875 : (c8562 a b) = (c8929 a b) := tc_sym (p58868 a b)
theorem p58876 : (c8562 a b) * TCGen.eval a b TCGen.b = (c8914 a b) := tc_cong a b (p58875 a b) (p47403 a b) rfl
theorem p58877 : (c8914 a b) * TCGen.eval a b TCGen.B = (c8562 a b) := tc_inv a b (p58876 a b)
theorem p58878 : (c8563 a b) = (c9635 a b) := tc_sym (p58874 a b)
theorem p58879 : (c8563 a b) * TCGen.eval a b TCGen.b = (c9339 a b) := tc_cong a b (p58878 a b) (p54095 a b) rfl
theorem p58880 : (c9339 a b) * TCGen.eval a b TCGen.B = (c8563 a b) := tc_inv a b (p58879 a b)
theorem p58881 : (c9807 a b) * TCGen.eval a b TCGen.b = (c5558 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c755 a b)) (p7412 a b)) (p2110 a b)) (p42682 a b)) (p8045 a b)) (p45709 a b)) (p41487 a b)) (p58792 a b)) (p58790 a b)) (p56331 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c755 a b)) (p40608 a b)) (p7961 a b)) (p7963 a b)) (p2670 a b)) (p21521 a b)) (p55360 a b)) rfl
theorem p58882 : (c9807 a b) = (c6044 a b) := tc_col_i a b (p58881 a b) (p55367 a b) rfl
theorem p58883 : (c6044 a b) = (c9807 a b) := tc_sym (p58882 a b)
theorem p58884 : (c9807 a b) = (c6044 a b) := tc_sym (p58883 a b)
theorem p58885 : (c6044 a b) = (c9807 a b) := tc_sym (p58884 a b)
theorem p58886 : (c6045 a b) = (c9806 a b) := tc_col a b (p58885 a b) (p24218 a b) (p56332 a b)
theorem p58887 : (c9806 a b) = (c6045 a b) := tc_sym (p58886 a b)
theorem p58888 : (c6044 a b) = (c9807 a b) := tc_sym (p58884 a b)
theorem p58889 : (c6044 a b) * TCGen.eval a b TCGen.B = (c9808 a b) := tc_cong a b (p58888 a b) (p56333 a b) rfl
theorem p58890 : (c9808 a b) * TCGen.eval a b TCGen.b = (c6044 a b) := tc_inv a b (p58889 a b)
theorem p58891 : (c6045 a b) = (c9806 a b) := tc_sym (p58887 a b)
theorem p58892 : (c6045 a b) * TCGen.eval a b TCGen.A = (c6062 a b) := tc_cong a b (p58891 a b) (p56330 a b) rfl
theorem p58893 : (c6062 a b) * TCGen.eval a b TCGen.a = (c6045 a b) := tc_inv a b (p58892 a b)
theorem p58894 : (c6045 a b) = (c9806 a b) := tc_sym (p58887 a b)
theorem p58895 : (c6045 a b) * TCGen.eval a b TCGen.b = (c10045 a b) := tc_cong a b (p58894 a b) (p58789 a b) rfl
theorem p58896 : (c10045 a b) * TCGen.eval a b TCGen.B = (c6045 a b) := tc_inv a b (p58895 a b)
theorem p58897 : (c6045 a b) = (c9806 a b) := tc_sym (p58887 a b)
theorem p58898 : (c6045 a b) * TCGen.eval a b TCGen.B = (c9813 a b) := tc_cong a b (p58897 a b) (p56351 a b) rfl
theorem p58899 : (c9813 a b) * TCGen.eval a b TCGen.b = (c6045 a b) := tc_inv a b (p58898 a b)
theorem p58900 : (c8559 a b) * TCGen.eval a b TCGen.a = (c9857 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c757 a b)) (p2234 a b)) (p2236 a b)) (p19291 a b)) (p20689 a b)) (p53214 a b)) (p57662 a b)) (p57660 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c757 a b)) (p20673 a b)) (p30548 a b)) (p54010 a b)) (p56673 a b)) rfl
theorem p58901 : (c9857 a b) * TCGen.eval a b TCGen.A = (c8559 a b) := tc_inv a b (p58900 a b)
theorem p58902 : (c4525 a b) * TCGen.eval a b TCGen.b = (c10056 a b) := rfl
theorem p58903 : (c10056 a b) * TCGen.eval a b TCGen.B = (c4525 a b) := tc_inv a b (p58902 a b)
theorem p58904 : (c10056 a b) * TCGen.eval a b TCGen.a = (c10057 a b) := rfl
theorem p58905 : (c10057 a b) * TCGen.eval a b TCGen.A = (c10056 a b) := tc_inv a b (p58904 a b)
theorem p58906 : (c10057 a b) * TCGen.eval a b TCGen.b = (c8704 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c757 a b)) (p2234 a b)) (p50882 a b)) (p25162 a b)) (p6758 a b)) (p6691 a b)) (p6693 a b)) (p38832 a b)) (p58902 a b)) (p58904 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c757 a b)) (p20673 a b)) (p20675 a b)) (p54004 a b)) (p45426 a b)) (p42011 a b)) (p45767 a b)) rfl
theorem p58907 : (c8704 a b) * TCGen.eval a b TCGen.B = (c10057 a b) := tc_inv a b (p58906 a b)
theorem p58908 : (c4544 a b) * TCGen.eval a b TCGen.a = (c10058 a b) := rfl
theorem p58909 : (c10058 a b) * TCGen.eval a b TCGen.A = (c4544 a b) := tc_inv a b (p58908 a b)
theorem p58910 : (c10058 a b) * TCGen.eval a b TCGen.b = (c10059 a b) := rfl
theorem p58911 : (c10059 a b) * TCGen.eval a b TCGen.B = (c10058 a b) := tc_inv a b (p58910 a b)
theorem p58912 : (c10059 a b) * TCGen.eval a b TCGen.b = (c9637 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c758 a b)) (p2236 a b)) (p19291 a b)) (p11220 a b)) (p11187 a b)) (p11189 a b)) (p35540 a b)) (p58908 a b)) (p58910 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c758 a b)) (p50885 a b)) (p25166 a b)) (p54160 a b)) rfl
theorem p58914 : (c10058 a b) * TCGen.eval a b TCGen.B = (c10060 a b) := rfl
theorem p58915 : (c10060 a b) * TCGen.eval a b TCGen.b = (c10058 a b) := tc_inv a b (p58914 a b)
theorem p58916 : (c10060 a b) * TCGen.eval a b TCGen.B = (c9637 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c758 a b)) (p2236 a b)) (p19294 a b)) (p11185 a b)) (p11187 a b)) (p35851 a b)) (p43810 a b)) (p58908 a b)) (p58914 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c758 a b)) (p50882 a b)) (p25163 a b)) (p54160 a b)) rfl
theorem p58917 : (c9637 a b) * TCGen.eval a b TCGen.b = (c10060 a b) := tc_inv a b (p58916 a b)
theorem p58918 : (c9556 a b) * TCGen.eval a b TCGen.B = (c10061 a b) := rfl
theorem p58919 : (c10061 a b) * TCGen.eval a b TCGen.b = (c9556 a b) := tc_inv a b (p58918 a b)
theorem p58920 : (c10061 a b) * TCGen.eval a b TCGen.a = (c9586 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c758 a b)) (p2236 a b)) (p19291 a b)) (p20689 a b)) (p49099 a b)) (p4247 a b)) (p53206 a b)) (p53210 a b)) (p58918 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c758 a b)) (p50882 a b)) (p25162 a b)) (p8040 a b)) (p6336 a b)) (p25361 a b)) (p25359 a b)) (p53653 a b)) rfl
theorem p58921 : (c9586 a b) * TCGen.eval a b TCGen.A = (c10061 a b) := tc_inv a b (p58920 a b)
theorem p58922 : (c7870 a b) * TCGen.eval a b TCGen.a = (c10062 a b) := rfl
theorem p58923 : (c10062 a b) * TCGen.eval a b TCGen.A = (c7870 a b) := tc_inv a b (p58922 a b)
theorem p58924 : (c10062 a b) * TCGen.eval a b TCGen.b = (c10063 a b) := rfl
theorem p58925 : (c10063 a b) * TCGen.eval a b TCGen.B = (c10062 a b) := tc_inv a b (p58924 a b)
theorem p58926 : (c10063 a b) * TCGen.eval a b TCGen.A = (c2910 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c758 a b)) (p2236 a b)) (p19291 a b)) (p20672 a b)) (p20668 a b)) (p38496 a b)) (p4319 a b)) (p4317 a b)) (p38549 a b)) (p58922 a b)) (p58924 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c758 a b)) (p50885 a b)) (p25167 a b)) (p23287 a b)) (p49811 a b)) (p40709 a b)) rfl
theorem p58927 : (c2910 a b) * TCGen.eval a b TCGen.a = (c10063 a b) := tc_inv a b (p58926 a b)
theorem p58928 : (c9934 a b) * TCGen.eval a b TCGen.A = (c1482 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c758 a b)) (p2236 a b)) (p19291 a b)) (p20672 a b)) (p31216 a b)) (p57663 a b)) (p57665 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c758 a b)) (p50882 a b)) (p50875 a b)) (p50686 a b)) (p50663 a b)) (p14589 a b)) (p31388 a b)) (p22210 a b)) (p22206 a b)) (p4479 a b)) rfl
theorem p58929 : (c9934 a b) = (c9576 a b) := tc_col_i a b (p58928 a b) (p53341 a b) rfl
theorem p58930 : (c9576 a b) = (c9934 a b) := tc_sym (p58929 a b)
theorem p58931 : (c9934 a b) = (c9576 a b) := tc_sym (p58930 a b)
theorem p58932 : (c9576 a b) = (c9934 a b) := tc_sym (p58931 a b)
theorem p58933 : (c9869 a b) = (c9935 a b) := tc_col a b (p58932 a b) (p56795 a b) (p57667 a b)
theorem p58934 : (c9935 a b) = (c9869 a b) := tc_sym (p58933 a b)
theorem p58935 : (c9576 a b) = (c9934 a b) := tc_sym (p58931 a b)
theorem p58936 : (c9831 a b) = (c9933 a b) := tc_col a b (p58935 a b) (p56459 a b) (p57666 a b)
theorem p58937 : (c9933 a b) = (c9831 a b) := tc_sym (p58936 a b)
theorem p58938 : (c9869 a b) = (c9935 a b) := tc_sym (p58934 a b)
theorem p58939 : (c9869 a b) * TCGen.eval a b TCGen.a = (c9336 a b) := tc_cong a b (p58938 a b) (p57669 a b) rfl
theorem p58940 : (c9336 a b) * TCGen.eval a b TCGen.A = (c9869 a b) := tc_inv a b (p58939 a b)
theorem p58941 : (c9869 a b) = (c9935 a b) := tc_sym (p58934 a b)
theorem p58942 : (c9870 a b) = (c10051 a b) := tc_col a b (p58941 a b) (p56797 a b) (p58812 a b)
theorem p58943 : (c10051 a b) = (c9870 a b) := tc_sym (p58942 a b)
theorem p58944 : (c9869 a b) = (c9935 a b) := tc_sym (p58934 a b)
theorem p58945 : (c9869 a b) * TCGen.eval a b TCGen.b = (c9936 a b) := tc_cong a b (p58944 a b) (p57674 a b) rfl
theorem p58946 : (c9936 a b) * TCGen.eval a b TCGen.B = (c9869 a b) := tc_inv a b (p58945 a b)
theorem p58947 : (c9831 a b) = (c9933 a b) := tc_sym (p58937 a b)
theorem p58948 : (c9831 a b) * TCGen.eval a b TCGen.A = (c7229 a b) := tc_cong a b (p58947 a b) (p57664 a b) rfl
theorem p58949 : (c7229 a b) * TCGen.eval a b TCGen.a = (c9831 a b) := tc_inv a b (p58948 a b)
theorem p58950 : (c9831 a b) = (c9933 a b) := tc_sym (p58937 a b)
theorem p58951 : (c9831 a b) * TCGen.eval a b TCGen.B = (c9936 a b) := tc_cong a b (p58950 a b) (p57671 a b) rfl
theorem p58952 : (c9936 a b) * TCGen.eval a b TCGen.b = (c9831 a b) := tc_inv a b (p58951 a b)
theorem p58953 : (c9870 a b) = (c10051 a b) := tc_sym (p58943 a b)
theorem p58954 : (c5781 a b) = (c10055 a b) := tc_col a b (p58953 a b) (p56799 a b) (p58822 a b)
theorem p58955 : (c10055 a b) = (c5781 a b) := tc_sym (p58954 a b)
theorem p58956 : (c9870 a b) = (c10051 a b) := tc_sym (p58943 a b)
theorem p58957 : (c9870 a b) * TCGen.eval a b TCGen.B = (c10050 a b) := tc_cong a b (p58956 a b) (p58810 a b) rfl
theorem p58958 : (c10050 a b) * TCGen.eval a b TCGen.b = (c9870 a b) := tc_inv a b (p58957 a b)
theorem p58959 : (c5781 a b) = (c10055 a b) := tc_sym (p58955 a b)
theorem p58960 : (c5781 a b) * TCGen.eval a b TCGen.b = (c10054 a b) := tc_cong a b (p58959 a b) (p58820 a b) rfl
theorem p58961 : (c10054 a b) * TCGen.eval a b TCGen.B = (c5781 a b) := tc_inv a b (p58960 a b)
theorem p58962 : (c9989 a b) * TCGen.eval a b TCGen.B = (c9631 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c758 a b)) (p2236 a b)) (p19294 a b)) (p11185 a b)) (p11219 a b)) (p20689 a b)) (p49099 a b)) (p7446 a b)) (p49105 a b)) (p34292 a b)) (p34294 a b)) (p58355 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c758 a b)) (p50882 a b)) (p25163 a b)) (p25165 a b)) (p54080 a b)) rfl
theorem p58963 : (c9989 a b) = (c9993 a b) := tc_col_i a b (p58962 a b) (p58366 a b) rfl
theorem p58964 : (c9993 a b) = (c9989 a b) := tc_sym (p58963 a b)
theorem p58965 : (c9989 a b) = (c9993 a b) := tc_sym (p58964 a b)
theorem p58966 : (c9988 a b) = (c9992 a b) := tc_col a b (p58965 a b) (p58353 a b) (p58364 a b)
theorem p58967 : (c9992 a b) = (c9988 a b) := tc_sym (p58966 a b)
theorem p58968 : (c9989 a b) = (c9993 a b) := tc_sym (p58964 a b)
theorem p58969 : (c9989 a b) * TCGen.eval a b TCGen.B = (c9631 a b) := tc_cong a b (p58968 a b) (p58365 a b) rfl
theorem p58970 : (c9631 a b) * TCGen.eval a b TCGen.b = (c9989 a b) := tc_inv a b (p58969 a b)
theorem p58971 : (c9988 a b) = (c9992 a b) := tc_sym (p58967 a b)
theorem p58972 : (c9987 a b) = (c9991 a b) := tc_col a b (p58971 a b) (p58351 a b) (p58362 a b)
theorem p58973 : (c9991 a b) = (c9987 a b) := tc_sym (p58972 a b)
theorem p58974 : (c9987 a b) = (c9991 a b) := tc_sym (p58973 a b)
theorem p58975 : (c9987 a b) * TCGen.eval a b TCGen.b = (c7115 a b) := tc_cong a b (p58974 a b) (p58360 a b) rfl
theorem p58976 : (c7115 a b) * TCGen.eval a b TCGen.B = (c9987 a b) := tc_inv a b (p58975 a b)
theorem p58977 : (c9857 a b) * TCGen.eval a b TCGen.a = (c10064 a b) := rfl
theorem p58978 : (c10064 a b) * TCGen.eval a b TCGen.A = (c9857 a b) := tc_inv a b (p58977 a b)
theorem p58979 : (c10064 a b) * TCGen.eval a b TCGen.a = (c9932 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c759 a b)) (p19285 a b)) (p20654 a b)) (p20673 a b)) (p20675 a b)) (p53998 a b)) (p56673 a b)) (p58977 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c759 a b)) (p19291 a b)) (p20672 a b)) (p20669 a b)) (p57662 a b)) rfl
theorem p58980 : (c9932 a b) * TCGen.eval a b TCGen.A = (c10064 a b) := tc_inv a b (p58979 a b)
theorem p58981 : (c8627 a b) * TCGen.eval a b TCGen.a = (c4947 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c759 a b)) (p19285 a b)) (p1814 a b)) (p30904 a b)) (p2925 a b)) (p37142 a b)) (p4537 a b)) (p37129 a b)) (p45067 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c759 a b)) (p19294 a b)) (p22166 a b)) (p43491 a b)) (p43487 a b)) (p53917 a b)) (p55700 a b)) (p16931 a b)) rfl
theorem p58982 : (c4947 a b) * TCGen.eval a b TCGen.A = (c8627 a b) := tc_inv a b (p58981 a b)
theorem p58983 : (c9766 a b) * TCGen.eval a b TCGen.a = (c8359 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c762 a b)) (p2266 a b)) (p2520 a b)) (p20920 a b)) (p43969 a b)) (p13973 a b)) (p8100 a b)) (p48919 a b)) (p49375 a b)) (p55840 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c762 a b)) (p2519 a b)) (p21084 a b)) (p42913 a b)) (p43917 a b)) (p27228 a b)) (p42926 a b)) rfl
theorem p58984 : (c9766 a b) = (c9837 a b) := tc_col_i a b (p58983 a b) (p57260 a b) rfl
theorem p58985 : (c9837 a b) = (c9766 a b) := tc_sym (p58984 a b)
theorem p58986 : (c9766 a b) = (c9837 a b) := tc_sym (p58985 a b)
theorem p58987 : (c9766 a b) * TCGen.eval a b TCGen.a = (c8359 a b) := tc_cong a b (p58986 a b) (p57261 a b) rfl
theorem p58988 : (c8359 a b) * TCGen.eval a b TCGen.A = (c9766 a b) := tc_inv a b (p58987 a b)
theorem p58989 : (c9766 a b) = (c9837 a b) := tc_sym (p58985 a b)
theorem p58990 : (c9767 a b) = (c9903 a b) := tc_col a b (p58989 a b) (p55842 a b) (p57415 a b)
theorem p58991 : (c9903 a b) = (c9767 a b) := tc_sym (p58990 a b)
theorem p58995 : (c9767 a b) = (c9903 a b) := tc_sym (p58991 a b)
theorem p58996 : (c9767 a b) * TCGen.eval a b TCGen.b = (c9899 a b) := tc_cong a b (p58995 a b) (p57413 a b) rfl
theorem p58997 : (c9899 a b) * TCGen.eval a b TCGen.B = (c9767 a b) := tc_inv a b (p58996 a b)
theorem p58998 : (c9055 a b) * TCGen.eval a b TCGen.b = (c10065 a b) := rfl
theorem p58999 : (c10065 a b) * TCGen.eval a b TCGen.B = (c9055 a b) := tc_inv a b (p58998 a b)
theorem p59000 : (c10065 a b) * TCGen.eval a b TCGen.a = (c10066 a b) := rfl
theorem p59001 : (c10066 a b) * TCGen.eval a b TCGen.A = (c10065 a b) := tc_inv a b (p59000 a b)
theorem p59002 : (c10066 a b) * TCGen.eval a b TCGen.a = (c10067 a b) := rfl
theorem p59003 : (c10067 a b) * TCGen.eval a b TCGen.A = (c10066 a b) := tc_inv a b (p59002 a b)
theorem p59004 : (c10067 a b) * TCGen.eval a b TCGen.b = (c6753 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c762 a b)) (p2266 a b)) (p2520 a b)) (p10447 a b)) (p8196 a b)) (p39464 a b)) (p39601 a b)) (p48372 a b)) (p58998 a b)) (p59000 a b)) (p59002 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c762 a b)) (p2245 a b)) (p2456 a b)) (p17319 a b)) (p17316 a b)) (p27250 a b)) rfl
theorem p59005 : (c6753 a b) * TCGen.eval a b TCGen.B = (c10067 a b) := tc_inv a b (p59004 a b)
theorem p59006 : (c7967 a b) * TCGen.eval a b TCGen.B = (c10068 a b) := rfl
theorem p59007 : (c10068 a b) * TCGen.eval a b TCGen.b = (c7967 a b) := tc_inv a b (p59006 a b)
theorem p59008 : (c10068 a b) * TCGen.eval a b TCGen.a = (c10069 a b) := rfl
theorem p59009 : (c10069 a b) * TCGen.eval a b TCGen.A = (c10068 a b) := tc_inv a b (p59008 a b)
theorem p59010 : (c10069 a b) * TCGen.eval a b TCGen.a = (c10070 a b) := rfl
theorem p59012 : (c10070 a b) * TCGen.eval a b TCGen.B = (c6739 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c762 a b)) (p2266 a b)) (p2520 a b)) (p10669 a b)) (p10671 a b)) (p39464 a b)) (p39601 a b)) (p39599 a b)) (p59006 a b)) (p59008 a b)) (p59010 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c762 a b)) (p2519 a b)) (p2517 a b)) (p17319 a b)) (p17316 a b)) (p27217 a b)) rfl
theorem p59014 : (c9663 a b) * TCGen.eval a b TCGen.a = (c8285 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c762 a b)) (p2266 a b)) (p1136 a b)) (p2259 a b)) (p2582 a b)) (p36195 a b)) (p9868 a b)) (p36150 a b)) (p54335 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c762 a b)) (p2245 a b)) (p6827 a b)) (p17633 a b)) (p37866 a b)) (p43556 a b)) (p52439 a b)) (p42424 a b)) rfl
theorem p59015 : (c8285 a b) * TCGen.eval a b TCGen.A = (c9663 a b) := tc_inv a b (p59014 a b)
theorem p59016 : (c6745 a b) * TCGen.eval a b TCGen.b = (c8493 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c763 a b)) (p2247 a b)) (p2519 a b)) (p27226 a b)) (p27228 a b)) (p27230 a b)) (path_step a b (path_step a b (path_nil a b (c763 a b)) (p43969 a b)) (p43955 a b)) rfl
theorem p59017 : (c6745 a b) = (c9142 a b) := tc_col_i a b (p59016 a b) (p49375 a b) rfl
theorem p59018 : (c9142 a b) = (c6745 a b) := tc_sym (p59017 a b)
theorem p59019 : (c6745 a b) = (c9142 a b) := tc_sym (p59018 a b)
theorem p59020 : (c9884 a b) = (c9766 a b) := tc_col a b (p59019 a b) (p57287 a b) (p55840 a b)
theorem p59021 : (c9766 a b) = (c9884 a b) := tc_sym (p59020 a b)
theorem p59022 : (c9884 a b) = (c9766 a b) := tc_sym (p59021 a b)
theorem p59023 : (c6745 a b) = (c9142 a b) := tc_sym (p59018 a b)
theorem p59024 : (c6745 a b) * TCGen.eval a b TCGen.b = (c8493 a b) := tc_cong a b (p59023 a b) (p49376 a b) rfl
theorem p59025 : (c8493 a b) * TCGen.eval a b TCGen.B = (c6745 a b) := tc_inv a b (p59024 a b)
theorem p59026 : (c6745 a b) = (c9142 a b) := tc_sym (p59018 a b)
theorem p59027 : (c6746 a b) = (c9137 a b) := tc_col a b (p59026 a b) (p27232 a b) (p55882 a b)
theorem p59028 : (c9137 a b) = (c6746 a b) := tc_sym (p59027 a b)
theorem p59029 : (c9766 a b) = (c9884 a b) := tc_sym (p59022 a b)
theorem p59030 : (c9766 a b) * TCGen.eval a b TCGen.A = (c6745 a b) := tc_cong a b (p59029 a b) (p57288 a b) rfl
theorem p59031 : (c6745 a b) * TCGen.eval a b TCGen.a = (c9766 a b) := tc_inv a b (p59030 a b)
theorem p59032 : (c9766 a b) = (c9884 a b) := tc_sym (p59022 a b)
theorem p59033 : (c9767 a b) = (c9885 a b) := tc_col a b (p59032 a b) (p55842 a b) (p57289 a b)
theorem p59034 : (c9885 a b) = (c9767 a b) := tc_sym (p59033 a b)
theorem p59039 : (c6746 a b) = (c9137 a b) := tc_sym (p59028 a b)
theorem p59040 : (c6747 a b) = (c9138 a b) := tc_col a b (p59039 a b) (p27234 a b) (p49363 a b)
theorem p59041 : (c9138 a b) = (c6747 a b) := tc_sym (p59040 a b)
theorem p59042 : (c6746 a b) = (c9137 a b) := tc_sym (p59028 a b)
theorem p59043 : (c6746 a b) * TCGen.eval a b TCGen.A = (c4924 a b) := tc_cong a b (p59042 a b) (p51081 a b) rfl
theorem p59044 : (c4924 a b) * TCGen.eval a b TCGen.a = (c6746 a b) := tc_inv a b (p59043 a b)
theorem p59045 : (c6746 a b) = (c9137 a b) := tc_sym (p59028 a b)
theorem p59046 : (c6746 a b) * TCGen.eval a b TCGen.B = (c9136 a b) := tc_cong a b (p59045 a b) (p49362 a b) rfl
theorem p59047 : (c9136 a b) * TCGen.eval a b TCGen.b = (c6746 a b) := tc_inv a b (p59046 a b)
theorem p59048 : (c9767 a b) = (c9885 a b) := tc_sym (p59034 a b)
theorem p59049 : (c9899 a b) = (c9886 a b) := tc_col a b (p59048 a b) (p58996 a b) (p57291 a b)
theorem p59050 : (c9886 a b) = (c9899 a b) := tc_sym (p59049 a b)
theorem p59051 : (c9899 a b) = (c9886 a b) := tc_sym (p59050 a b)
theorem p59055 : (c6747 a b) = (c9138 a b) := tc_sym (p59041 a b)
theorem p59056 : (c6747 a b) * TCGen.eval a b TCGen.a = (c4925 a b) := tc_cong a b (p59055 a b) (p51060 a b) rfl
theorem p59057 : (c4925 a b) * TCGen.eval a b TCGen.A = (c6747 a b) := tc_inv a b (p59056 a b)
theorem p59058 : (c9886 a b) = (c9899 a b) := tc_sym (p59051 a b)
theorem p59059 : (c9886 a b) * TCGen.eval a b TCGen.A = (c9898 a b) := tc_cong a b (p59058 a b) (p57401 a b) rfl
theorem p59061 : (c9886 a b) = (c9899 a b) := tc_sym (p59051 a b)
theorem p59062 : (c9886 a b) * TCGen.eval a b TCGen.B = (c9767 a b) := tc_cong a b (p59061 a b) (p58997 a b) rfl
theorem p59063 : (c9767 a b) * TCGen.eval a b TCGen.b = (c9886 a b) := tc_inv a b (p59062 a b)
theorem p59064 : (c8193 a b) * TCGen.eval a b TCGen.a = (c9419 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c763 a b)) (p2247 a b)) (p2519 a b)) (p2517 a b)) (p2458 a b)) (p2460 a b)) (p41846 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c763 a b)) (p43969 a b)) (p13972 a b)) (p44184 a b)) (p58135 a b)) (p51865 a b)) rfl
theorem p59065 : (c9419 a b) * TCGen.eval a b TCGen.A = (c8193 a b) := tc_inv a b (p59064 a b)
theorem p59066 : (c9419 a b) * TCGen.eval a b TCGen.B = (c10071 a b) := rfl
theorem p59067 : (c10071 a b) * TCGen.eval a b TCGen.b = (c9419 a b) := tc_inv a b (p59066 a b)
theorem p59068 : (c10071 a b) * TCGen.eval a b TCGen.B = (c8516 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c763 a b)) (p2247 a b)) (p2245 a b)) (p2456 a b)) (p2458 a b)) (p18157 a b)) (p50863 a b)) (p59064 a b)) (p59066 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c763 a b)) (p43986 a b)) (p13969 a b)) (p44184 a b)) rfl
theorem p59069 : (c8516 a b) * TCGen.eval a b TCGen.b = (c10071 a b) := tc_inv a b (p59068 a b)
theorem p59070 : (c7024 a b) * TCGen.eval a b TCGen.a = (c10072 a b) := rfl
theorem p59071 : (c10072 a b) * TCGen.eval a b TCGen.A = (c7024 a b) := tc_inv a b (p59070 a b)
theorem p59072 : (c10072 a b) * TCGen.eval a b TCGen.b = (c9164 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c763 a b)) (p2247 a b)) (p2519 a b)) (p21084 a b)) (p42916 a b)) (p42890 a b)) (p27198 a b)) (p22007 a b)) (p29523 a b)) (p59070 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c763 a b)) (p43969 a b)) (p13973 a b)) (p8254 a b)) (p7589 a b)) (p7587 a b)) (p49437 a b)) rfl
theorem p59073 : (c9164 a b) * TCGen.eval a b TCGen.B = (c10072 a b) := tc_inv a b (p59072 a b)
theorem p59074 : (c5443 a b) * TCGen.eval a b TCGen.a = (c8988 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c763 a b)) (p2247 a b)) (p2519 a b)) (p21084 a b)) (p21082 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c763 a b)) (p43986 a b)) (p43989 a b)) (p43994 a b)) (p58301 a b)) (p41436 a b)) (p7544 a b)) (p21877 a b)) (p7629 a b)) (p21935 a b)) (p43028 a b)) (p47881 a b)) rfl
theorem p59075 : (c8988 a b) * TCGen.eval a b TCGen.A = (c5443 a b) := tc_inv a b (p59074 a b)
theorem p59076 : (c7399 a b) * TCGen.eval a b TCGen.b = (c5608 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c767 a b)) (p2269 a b)) (p2271 a b)) (p2273 a b)) (p34101 a b)) (p34102 a b)) (p37853 a b)) (p12426 a b)) (p12424 a b)) (p12423 a b)) (p37862 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c767 a b)) (p2269 a b)) (p2378 a b)) (p40869 a b)) (p40866 a b)) (p40867 a b)) rfl
theorem p59077 : (c7399 a b) = (c5607 a b) := tc_col_i a b (p59076 a b) (p21915 a b) rfl
theorem p59078 : (c5607 a b) = (c7399 a b) := tc_sym (p59077 a b)
theorem p59079 : (c7399 a b) = (c5607 a b) := tc_sym (p59078 a b)
theorem p59080 : (c5607 a b) = (c7399 a b) := tc_sym (p59079 a b)
theorem p59081 : (c7739 a b) = (c3758 a b) := tc_col a b (p59080 a b) (p39920 a b) (p43658 a b)
theorem p59082 : (c3758 a b) = (c7739 a b) := tc_sym (p59081 a b)
theorem p59083 : (c7739 a b) = (c3758 a b) := tc_sym (p59082 a b)
theorem p59084 : (c5607 a b) = (c7399 a b) := tc_sym (p59079 a b)
theorem p59085 : (c5606 a b) = (c3760 a b) := tc_col a b (p59084 a b) (p21913 a b) (p37863 a b)
theorem p59086 : (c3760 a b) = (c5606 a b) := tc_sym (p59085 a b)
theorem p59087 : (c5606 a b) = (c3760 a b) := tc_sym (p59086 a b)
theorem p59088 : (c3758 a b) = (c7739 a b) := tc_sym (p59083 a b)
theorem p59089 : (c3759 a b) = (c5605 a b) := tc_col a b (p59088 a b) (p12421 a b) (p34300 a b)
theorem p59090 : (c5605 a b) = (c3759 a b) := tc_sym (p59089 a b)
theorem p59091 : (c3758 a b) = (c7739 a b) := tc_sym (p59083 a b)
theorem p59092 : (c3758 a b) * TCGen.eval a b TCGen.A = (c5607 a b) := tc_cong a b (p59091 a b) (p39921 a b) rfl
theorem p59093 : (c5607 a b) * TCGen.eval a b TCGen.a = (c3758 a b) := tc_inv a b (p59092 a b)
theorem p59094 : (c3758 a b) = (c7739 a b) := tc_sym (p59083 a b)
theorem p59095 : (c3758 a b) * TCGen.eval a b TCGen.B = (c7738 a b) := tc_cong a b (p59094 a b) (p34299 a b) rfl
theorem p59096 : (c7738 a b) * TCGen.eval a b TCGen.b = (c3758 a b) := tc_inv a b (p59095 a b)
theorem p59097 : (c3760 a b) = (c5606 a b) := tc_sym (p59087 a b)
theorem p59098 : (c3760 a b) * TCGen.eval a b TCGen.a = (c5607 a b) := tc_cong a b (p59097 a b) (p21912 a b) rfl
theorem p59099 : (c5607 a b) * TCGen.eval a b TCGen.A = (c3760 a b) := tc_inv a b (p59098 a b)
theorem p59100 : (c3760 a b) = (c5606 a b) := tc_sym (p59087 a b)
theorem p59101 : (c3760 a b) * TCGen.eval a b TCGen.b = (c8726 a b) := tc_cong a b (p59100 a b) (p48831 a b) rfl
theorem p59102 : (c8726 a b) * TCGen.eval a b TCGen.B = (c3760 a b) := tc_inv a b (p59101 a b)
theorem p59103 : (c3759 a b) = (c5605 a b) := tc_sym (p59090 a b)
theorem p59104 : (c3759 a b) * TCGen.eval a b TCGen.b = (c5611 a b) := tc_cong a b (p59103 a b) (p48834 a b) rfl
theorem p59105 : (c5611 a b) * TCGen.eval a b TCGen.B = (c3759 a b) := tc_inv a b (p59104 a b)
theorem p59106 : (c3759 a b) = (c5605 a b) := tc_sym (p59090 a b)
theorem p59107 : (c3759 a b) * TCGen.eval a b TCGen.B = (c5604 a b) := tc_cong a b (p59106 a b) (p21909 a b) rfl
theorem p59108 : (c5604 a b) * TCGen.eval a b TCGen.b = (c3759 a b) := tc_inv a b (p59107 a b)
theorem p59109 : (c7485 a b) * TCGen.eval a b TCGen.B = (c10073 a b) := rfl
theorem p59110 : (c10073 a b) * TCGen.eval a b TCGen.b = (c7485 a b) := tc_inv a b (p59109 a b)
theorem p59111 : (c10073 a b) * TCGen.eval a b TCGen.A = (c10074 a b) := rfl
theorem p59112 : (c10074 a b) * TCGen.eval a b TCGen.a = (c10073 a b) := tc_inv a b (p59111 a b)
theorem p59113 : (c10074 a b) * TCGen.eval a b TCGen.a = (c9106 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c767 a b)) (p2269 a b)) (p2271 a b)) (p2370 a b)) (p34092 a b)) (p34093 a b)) (p58770 a b)) (p59109 a b)) (p59111 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c767 a b)) (p2269 a b)) (p2372 a b)) (p49521 a b)) (p47631 a b)) (p47630 a b)) (p47788 a b)) (p49535 a b)) rfl
theorem p59114 : (c10073 a b) = (c9106 a b) := tc_col a b rfl (p59112 a b) (p59113 a b)
theorem p59115 : (c9106 a b) = (c10073 a b) := tc_sym (p59114 a b)
theorem p59116 : (c10073 a b) = (c9106 a b) := tc_sym (p59115 a b)
theorem p59117 : (c9106 a b) = (c10073 a b) := tc_sym (p59116 a b)
theorem p59118 : (c9106 a b) * TCGen.eval a b TCGen.A = (c10074 a b) := tc_cong a b (p59117 a b) (p59111 a b) rfl
theorem p59119 : (c10074 a b) * TCGen.eval a b TCGen.a = (c9106 a b) := tc_inv a b (p59118 a b)
theorem p59120 : (c9106 a b) = (c10073 a b) := tc_sym (p59116 a b)
theorem p59121 : (c9106 a b) * TCGen.eval a b TCGen.b = (c7485 a b) := tc_cong a b (p59120 a b) (p59110 a b) rfl
theorem p59122 : (c7485 a b) * TCGen.eval a b TCGen.B = (c9106 a b) := tc_inv a b (p59121 a b)
theorem p59123 : (c9165 a b) * TCGen.eval a b TCGen.b = (c4994 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c767 a b)) (p2269 a b)) (p2372 a b)) (p49521 a b)) (p47788 a b)) (p51679 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c767 a b)) (p2268 a b)) (p2188 a b)) (p2456 a b)) (p17319 a b)) (p6853 a b)) (p17164 a b)) (p26758 a b)) (p26684 a b)) (p55189 a b)) (p17046 a b)) rfl
theorem p59124 : (c4994 a b) * TCGen.eval a b TCGen.B = (c9165 a b) := tc_inv a b (p59123 a b)
theorem p59125 : (c9084 a b) * TCGen.eval a b TCGen.a = (c9249 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c768 a b)) (p2271 a b)) (p37889 a b)) (p37899 a b)) (p12340 a b)) (p50861 a b)) (p57204 a b)) (p57750 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c768 a b)) (p2378 a b)) (p40869 a b)) (p40866 a b)) (p50377 a b)) rfl
theorem p59126 : (c9249 a b) * TCGen.eval a b TCGen.A = (c9084 a b) := tc_inv a b (p59125 a b)
theorem p59127 : (c2369 a b) * TCGen.eval a b TCGen.a = (c10075 a b) := rfl
theorem p59128 : (c10075 a b) * TCGen.eval a b TCGen.A = (c2369 a b) := tc_inv a b (p59127 a b)
theorem p59129 : (c10075 a b) * TCGen.eval a b TCGen.b = (c10076 a b) := rfl
theorem p59131 : (c10076 a b) * TCGen.eval a b TCGen.b = (c10077 a b) := rfl
theorem p59132 : (c10077 a b) * TCGen.eval a b TCGen.B = (c10076 a b) := tc_inv a b (p59131 a b)
theorem p59133 : (c10077 a b) * TCGen.eval a b TCGen.a = (c5364 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c768 a b)) (p2271 a b)) (p37889 a b)) (p37899 a b)) (p54964 a b)) (p7605 a b)) (p59127 a b)) (p59129 a b)) (p59131 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c768 a b)) (p2378 a b)) (p2380 a b)) (p36318 a b)) (p50055 a b)) (p3468 a b)) (p40957 a b)) (p20617 a b)) rfl
theorem p59134 : (c5364 a b) * TCGen.eval a b TCGen.A = (c10077 a b) := tc_inv a b (p59133 a b)
theorem p59135 : (c10075 a b) * TCGen.eval a b TCGen.B = (c10078 a b) := rfl
theorem p59136 : (c10078 a b) * TCGen.eval a b TCGen.b = (c10075 a b) := tc_inv a b (p59135 a b)
theorem p59137 : (c10078 a b) * TCGen.eval a b TCGen.B = (c10077 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c768 a b)) (p2271 a b)) (p37889 a b)) (p49570 a b)) (p7260 a b)) (p7605 a b)) (p59127 a b)) (p59135 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c768 a b)) (p2372 a b)) (p2374 a b)) (p36318 a b)) (p50055 a b)) (p40846 a b)) (p40771 a b)) (p20617 a b)) (p59134 a b)) rfl
theorem p59138 : (c10077 a b) * TCGen.eval a b TCGen.b = (c10078 a b) := tc_inv a b (p59137 a b)
theorem p59139 : (c9133 a b) * TCGen.eval a b TCGen.b = (c1443 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c768 a b)) (p2271 a b)) (p2273 a b)) (p37853 a b)) (p49212 a b)) (p49210 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c768 a b)) (p2372 a b)) (p49521 a b)) (p47684 a b)) (p50475 a b)) (p40852 a b)) (p15685 a b)) (p45756 a b)) (p43180 a b)) (p4324 a b)) (p4326 a b)) rfl
theorem p59140 : (c9133 a b) = (c7795 a b) := tc_col_i a b (p59139 a b) (p37343 a b) rfl
theorem p59141 : (c7795 a b) = (c9133 a b) := tc_sym (p59140 a b)
theorem p59142 : (c9133 a b) = (c7795 a b) := tc_sym (p59141 a b)
theorem p59143 : (c7795 a b) = (c9133 a b) := tc_sym (p59142 a b)
theorem p59144 : (c9708 a b) = (c9134 a b) := tc_col a b (p59143 a b) (p54860 a b) (p49209 a b)
theorem p59145 : (c9134 a b) = (c9708 a b) := tc_sym (p59144 a b)
theorem p59146 : (c9708 a b) = (c9134 a b) := tc_sym (p59145 a b)
theorem p59147 : (c7795 a b) = (c9133 a b) := tc_sym (p59142 a b)
theorem p59148 : (c7794 a b) = (c9132 a b) := tc_col a b (p59147 a b) (p37341 a b) (p49208 a b)
theorem p59149 : (c9132 a b) = (c7794 a b) := tc_sym (p59148 a b)
theorem p59150 : (c9134 a b) = (c9708 a b) := tc_sym (p59146 a b)
theorem p59151 : (c9134 a b) * TCGen.eval a b TCGen.a = (c7795 a b) := tc_cong a b (p59150 a b) (p54859 a b) rfl
theorem p59152 : (c7795 a b) * TCGen.eval a b TCGen.A = (c9134 a b) := tc_inv a b (p59151 a b)
theorem p59153 : (c9134 a b) = (c9708 a b) := tc_sym (p59146 a b)
theorem p59154 : (c9134 a b) * TCGen.eval a b TCGen.A = (c9095 a b) := tc_cong a b (p59153 a b) (p54858 a b) rfl
theorem p59155 : (c9095 a b) * TCGen.eval a b TCGen.a = (c9134 a b) := tc_inv a b (p59154 a b)
theorem p59156 : (c7794 a b) = (c9132 a b) := tc_sym (p59149 a b)
theorem p59157 : (c7793 a b) = (c9131 a b) := tc_col a b (p59156 a b) (p37339 a b) (p49206 a b)
theorem p59158 : (c9131 a b) = (c7793 a b) := tc_sym (p59157 a b)
theorem p59159 : (c7793 a b) = (c9131 a b) := tc_sym (p59158 a b)
theorem p59160 : (c7793 a b) * TCGen.eval a b TCGen.B = (c7976 a b) := tc_cong a b (p59159 a b) (p49204 a b) rfl
theorem p59161 : (c7976 a b) * TCGen.eval a b TCGen.b = (c7793 a b) := tc_inv a b (p59160 a b)
theorem p59162 : (c5701 a b) * TCGen.eval a b TCGen.a = (c9924 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c768 a b)) (p2271 a b)) (p2273 a b)) (p34101 a b)) (p7225 a b)) (p6488 a b)) (p6490 a b)) (p22771 a b)) (p22769 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c768 a b)) (p2378 a b)) (p40874 a b)) (p55869 a b)) (p45533 a b)) (p51848 a b)) (p16966 a b)) (p57565 a b)) rfl
theorem p59163 : (c9924 a b) * TCGen.eval a b TCGen.A = (c5701 a b) := tc_inv a b (p59162 a b)
theorem p59164 : (c7485 a b) * TCGen.eval a b TCGen.b = (c10079 a b) := rfl
theorem p59165 : (c10079 a b) * TCGen.eval a b TCGen.B = (c7485 a b) := tc_inv a b (p59164 a b)
theorem p59166 : (c10079 a b) * TCGen.eval a b TCGen.b = (c8826 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c768 a b)) (p2271 a b)) (p2273 a b)) (p2275 a b)) (p14330 a b)) (p58770 a b)) (p59164 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c768 a b)) (p2378 a b)) (p2380 a b)) (p2375 a b)) (p49521 a b)) (p47684 a b)) (p47793 a b)) (p47791 a b)) (p49535 a b)) (p49548 a b)) rfl
theorem p59168 : (c9134 a b) * TCGen.eval a b TCGen.B = (c8726 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c768 a b)) (p2271 a b)) (p2370 a b)) (p14331 a b)) (p2276 a b)) (p37853 a b)) (p49212 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c768 a b)) (p2372 a b)) (p2374 a b)) (p2381 a b)) (p40869 a b)) (p21916 a b)) (p21935 a b)) (p48826 a b)) (p59099 a b)) (p59101 a b)) rfl
theorem p59169 : (c8726 a b) * TCGen.eval a b TCGen.b = (c9134 a b) := tc_inv a b (p59168 a b)
theorem p59170 : (c2369 a b) * TCGen.eval a b TCGen.b = (c10080 a b) := rfl
theorem p59171 : (c10080 a b) * TCGen.eval a b TCGen.B = (c2369 a b) := tc_inv a b (p59170 a b)
theorem p59172 : (c10080 a b) * TCGen.eval a b TCGen.b = (c10081 a b) := rfl
theorem p59173 : (c10081 a b) * TCGen.eval a b TCGen.B = (c10080 a b) := tc_inv a b (p59172 a b)
theorem p59174 : (c10081 a b) * TCGen.eval a b TCGen.a = (c4183 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c769 a b)) (p37889 a b)) (p37899 a b)) (p54964 a b)) (p7605 a b)) (p59170 a b)) (p59172 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c769 a b)) (p2370 a b)) (p14331 a b)) (p37886 a b)) (p34050 a b)) (p15015 a b)) rfl
theorem p59175 : (c4183 a b) * TCGen.eval a b TCGen.A = (c10081 a b) := tc_inv a b (p59174 a b)
theorem p59176 : (c2368 a b) * TCGen.eval a b TCGen.B = (c10081 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c769 a b)) (p37889 a b)) (p49570 a b)) (p7260 a b)) (p7605 a b)) (p7603 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c769 a b)) (p2273 a b)) (p2275 a b)) (p37886 a b)) (p34047 a b)) (p14334 a b)) (p59175 a b)) rfl
theorem p59177 : (c10081 a b) * TCGen.eval a b TCGen.b = (c2368 a b) := tc_inv a b (p59176 a b)
theorem p59178 : (c9165 a b) * TCGen.eval a b TCGen.a = (c10074 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c769 a b)) (p37889 a b)) (p2356 a b)) (p2269 a b)) (p2372 a b)) (p34113 a b)) (p36257 a b)) (p47630 a b)) (p47788 a b)) (p51679 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c769 a b)) (p2370 a b)) (p34092 a b)) (p36432 a b)) (p33148 a b)) (p59122 a b)) (p59118 a b)) rfl
theorem p59179 : (c10074 a b) * TCGen.eval a b TCGen.A = (c9165 a b) := tc_inv a b (p59178 a b)
theorem p59180 : (c7751 a b) * TCGen.eval a b TCGen.a = (c9106 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c769 a b)) (p37889 a b)) (p37899 a b)) (p57196 a b)) (p18156 a b)) (p26805 a b)) (p27217 a b)) (p27215 a b)) (p27211 a b)) (p26843 a b)) (p53856 a b)) (p53729 a b)) (p34328 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c769 a b)) (p2370 a b)) (p58770 a b)) (p59122 a b)) rfl
theorem p59181 : (c7751 a b) = (c10074 a b) := tc_col_i a b (p59180 a b) (p59118 a b) rfl
theorem p59182 : (c10074 a b) = (c7751 a b) := tc_sym (p59181 a b)
theorem p59183 : (c7751 a b) = (c10074 a b) := tc_sym (p59182 a b)
theorem p59184 : (c7751 a b) * TCGen.eval a b TCGen.a = (c9106 a b) := tc_cong a b (p59183 a b) (p59119 a b) rfl
theorem p59185 : (c9106 a b) * TCGen.eval a b TCGen.A = (c7751 a b) := tc_inv a b (p59184 a b)
theorem p59186 : (c7751 a b) = (c10074 a b) := tc_sym (p59182 a b)
theorem p59187 : (c7751 a b) * TCGen.eval a b TCGen.A = (c9165 a b) := tc_cong a b (p59186 a b) (p59179 a b) rfl
theorem p59188 : (c9165 a b) * TCGen.eval a b TCGen.a = (c7751 a b) := tc_inv a b (p59187 a b)
theorem p59189 : (c7794 a b) * TCGen.eval a b TCGen.a = (c4182 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c770 a b)) (p37853 a b)) (p49212 a b)) (p59151 a b)) (p37341 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c770 a b)) (p2275 a b)) (p37886 a b)) (p34047 a b)) rfl
theorem p59190 : (c4182 a b) * TCGen.eval a b TCGen.A = (c7794 a b) := tc_inv a b (p59189 a b)
theorem p59191 : (c8726 a b) * TCGen.eval a b TCGen.A = (c10082 a b) := rfl
theorem p59192 : (c10082 a b) * TCGen.eval a b TCGen.a = (c8726 a b) := tc_inv a b (p59191 a b)
theorem p59194 : (c8728 a b) * TCGen.eval a b TCGen.b = (c7554 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c770 a b)) (p37853 a b)) (p12426 a b)) (p59101 a b)) (p45910 a b)) (p45912 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c770 a b)) (p2274 a b)) (p2370 a b)) (p34092 a b)) (p11742 a b)) (p55774 a b)) (p55770 a b)) rfl
theorem p59195 : (c7554 a b) * TCGen.eval a b TCGen.B = (c8728 a b) := tc_inv a b (p59194 a b)
theorem p59196 : (c8727 a b) * TCGen.eval a b TCGen.B = (c7553 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c770 a b)) (p37853 a b)) (p49212 a b)) (p59168 a b)) (p45910 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c770 a b)) (p2275 a b)) (p14330 a b)) (p34092 a b)) (p38656 a b)) (p31918 a b)) (p55770 a b)) (p33349 a b)) rfl
theorem p59197 : (c7553 a b) * TCGen.eval a b TCGen.b = (c8727 a b) := tc_inv a b (p59196 a b)
theorem p59198 : (c2529 a b) * TCGen.eval a b TCGen.a = (c7908 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c770 a b)) (p37853 a b)) (p12150 a b)) (p12333 a b)) (p8310 a b)) (p8312 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c770 a b)) (p2274 a b)) (p2370 a b)) (p34092 a b)) (p36432 a b)) (p55790 a b)) (p35365 a b)) (p57697 a b)) (p37225 a b)) (p57511 a b)) (p57505 a b)) rfl
theorem p59199 : (c7908 a b) * TCGen.eval a b TCGen.A = (c2529 a b) := tc_inv a b (p59198 a b)
theorem p59200 : (c9092 a b) * TCGen.eval a b TCGen.a = (c9246 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c770 a b)) (p37853 a b)) (p12426 a b)) (p59098 a b)) (p48825 a b)) (p43028 a b)) (p48858 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c770 a b)) (p2275 a b)) (p37886 a b)) (p34050 a b)) (p34561 a b)) (p34313 a b)) (p33861 a b)) (p35851 a b)) (p15452 a b)) (p50364 a b)) rfl
theorem p59201 : (c9246 a b) * TCGen.eval a b TCGen.A = (c9092 a b) := tc_inv a b (p59200 a b)
theorem p59202 : (c7877 a b) * TCGen.eval a b TCGen.b = (c9988 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c770 a b)) (p37853 a b)) (p12426 a b)) (p12424 a b)) (p59104 a b)) (p57833 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c770 a b)) (p2274 a b)) (p37889 a b)) (p49570 a b)) (p47449 a b)) (p7067 a b)) (p7069 a b)) (p28447 a b)) (p28445 a b)) (p58976 a b)) (p58350 a b)) rfl
theorem p59203 : (c9988 a b) * TCGen.eval a b TCGen.B = (c7877 a b) := tc_inv a b (p59202 a b)
theorem p59204 : (c8784 a b) * TCGen.eval a b TCGen.B = (c7485 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c771 a b)) (p2277 a b)) (p2279 a b)) (p34045 a b)) (p34050 a b)) (p56872 a b)) (p58295 a b)) (p58291 a b)) (p57168 a b)) (p46532 a b)) (p48852 a b)) (p58215 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c771 a b)) (p14330 a b)) (p34092 a b)) (p36432 a b)) (p33148 a b)) rfl
theorem p59205 : (c8784 a b) = (c10079 a b) := tc_col_i a b (p59204 a b) (p59164 a b) rfl
theorem p59206 : (c10079 a b) = (c8784 a b) := tc_sym (p59205 a b)
theorem p59207 : (c8784 a b) = (c10079 a b) := tc_sym (p59206 a b)
theorem p59208 : (c8783 a b) = (c8826 a b) := tc_col a b (p59207 a b) (p46529 a b) (p59166 a b)
theorem p59209 : (c8826 a b) = (c8783 a b) := tc_sym (p59208 a b)
theorem p59210 : (c8784 a b) = (c10079 a b) := tc_sym (p59206 a b)
theorem p59211 : (c8784 a b) * TCGen.eval a b TCGen.B = (c7485 a b) := tc_cong a b (p59210 a b) (p59165 a b) rfl
theorem p59212 : (c7485 a b) * TCGen.eval a b TCGen.b = (c8784 a b) := tc_inv a b (p59211 a b)
theorem p59213 : (c8783 a b) = (c8826 a b) := tc_sym (p59209 a b)
theorem p59214 : (c8783 a b) * TCGen.eval a b TCGen.a = (c3423 a b) := tc_cong a b (p59213 a b) (p46740 a b) rfl
theorem p59215 : (c3423 a b) * TCGen.eval a b TCGen.A = (c8783 a b) := tc_inv a b (p59214 a b)
theorem p59216 : (c8783 a b) = (c8826 a b) := tc_sym (p59209 a b)
theorem p59217 : (c8782 a b) = (c9104 a b) := tc_col a b (p59216 a b) (p46527 a b) (p49544 a b)
theorem p59218 : (c9104 a b) = (c8782 a b) := tc_sym (p59217 a b)
theorem p59219 : (c8783 a b) = (c8826 a b) := tc_sym (p59209 a b)
theorem p59220 : (c8783 a b) * TCGen.eval a b TCGen.b = (c9106 a b) := tc_cong a b (p59219 a b) (p49547 a b) rfl
theorem p59221 : (c9106 a b) * TCGen.eval a b TCGen.B = (c8783 a b) := tc_inv a b (p59220 a b)
theorem p59222 : (c8782 a b) = (c9104 a b) := tc_sym (p59218 a b)
theorem p59223 : (c8845 a b) = (c6852 a b) := tc_col a b (p59222 a b) (p46915 a b) (p57748 a b)
theorem p59224 : (c6852 a b) = (c8845 a b) := tc_sym (p59223 a b)
theorem p59225 : (c8845 a b) = (c6852 a b) := tc_sym (p59224 a b)
theorem p59226 : (c8782 a b) = (c9104 a b) := tc_sym (p59218 a b)
theorem p59227 : (c8797 a b) = (c9512 a b) := tc_col a b (p59226 a b) (p46574 a b) (p52828 a b)
theorem p59228 : (c9512 a b) = (c8797 a b) := tc_sym (p59227 a b)
theorem p59229 : (c6852 a b) = (c8845 a b) := tc_sym (p59225 a b)
theorem p59230 : (c6043 a b) = (c8846 a b) := tc_col a b (p59229 a b) (p27522 a b) (p46917 a b)
theorem p59231 : (c8846 a b) = (c6043 a b) := tc_sym (p59230 a b)
theorem p59232 : (c6852 a b) = (c8845 a b) := tc_sym (p59225 a b)
theorem p59233 : (c6852 a b) * TCGen.eval a b TCGen.B = (c8782 a b) := tc_cong a b (p59232 a b) (p46916 a b) rfl
theorem p59234 : (c8782 a b) * TCGen.eval a b TCGen.b = (c6852 a b) := tc_inv a b (p59233 a b)
theorem p59235 : (c8797 a b) = (c9512 a b) := tc_sym (p59228 a b)
theorem p59236 : (c8798 a b) = (c9511 a b) := tc_col a b (p59235 a b) (p46576 a b) (p52826 a b)
theorem p59237 : (c9511 a b) = (c8798 a b) := tc_sym (p59236 a b)
theorem p59238 : (c6043 a b) = (c8846 a b) := tc_sym (p59231 a b)
theorem p59239 : (c9413 a b) = (c8797 a b) := tc_col a b (p59238 a b) (p51712 a b) (p49501 a b)
theorem p59240 : (c8797 a b) = (c9413 a b) := tc_sym (p59239 a b)
theorem p59241 : (c9413 a b) = (c8797 a b) := tc_sym (p59240 a b)
theorem p59242 : (c8798 a b) = (c9511 a b) := tc_sym (p59237 a b)
theorem p59243 : (c8798 a b) * TCGen.eval a b TCGen.A = (c1571 a b) := tc_cong a b (p59242 a b) (p52824 a b) rfl
theorem p59244 : (c1571 a b) * TCGen.eval a b TCGen.a = (c8798 a b) := tc_inv a b (p59243 a b)
theorem p59245 : (c8798 a b) = (c9511 a b) := tc_sym (p59237 a b)
theorem p59246 : (c8798 a b) * TCGen.eval a b TCGen.b = (c4987 a b) := tc_cong a b (p59245 a b) (p52880 a b) rfl
theorem p59247 : (c4987 a b) * TCGen.eval a b TCGen.B = (c8798 a b) := tc_inv a b (p59246 a b)
theorem p59248 : (c8798 a b) = (c9511 a b) := tc_sym (p59237 a b)
theorem p59249 : (c8798 a b) * TCGen.eval a b TCGen.B = (c9946 a b) := tc_cong a b (p59248 a b) (p57947 a b) rfl
theorem p59250 : (c9946 a b) * TCGen.eval a b TCGen.b = (c8798 a b) := tc_inv a b (p59249 a b)
theorem p59251 : (c8797 a b) = (c9413 a b) := tc_sym (p59241 a b)
theorem p59252 : (c8798 a b) = (c9412 a b) := tc_col a b (p59251 a b) (p46576 a b) (p51710 a b)
theorem p59253 : (c9412 a b) = (c8798 a b) := tc_sym (p59252 a b)
theorem p59254 : (c8797 a b) = (c9413 a b) := tc_sym (p59241 a b)
theorem p59255 : (c8797 a b) * TCGen.eval a b TCGen.B = (c6043 a b) := tc_cong a b (p59254 a b) (p51711 a b) rfl
theorem p59256 : (c6043 a b) * TCGen.eval a b TCGen.b = (c8797 a b) := tc_inv a b (p59255 a b)
theorem p59257 : (c8798 a b) = (c9412 a b) := tc_sym (p59253 a b)
theorem p59258 : (c9946 a b) = (c9411 a b) := tc_col a b (p59257 a b) (p59249 a b) (p51708 a b)
theorem p59259 : (c9411 a b) = (c9946 a b) := tc_sym (p59258 a b)
theorem p59260 : (c9946 a b) = (c9411 a b) := tc_sym (p59259 a b)
theorem p59261 : (c9411 a b) = (c9946 a b) := tc_sym (p59260 a b)
theorem p59262 : (c9411 a b) * TCGen.eval a b TCGen.b = (c8798 a b) := tc_cong a b (p59261 a b) (p59250 a b) rfl
theorem p59263 : (c8798 a b) * TCGen.eval a b TCGen.B = (c9411 a b) := tc_inv a b (p59262 a b)
theorem p59264 : (c9411 a b) = (c9946 a b) := tc_sym (p59260 a b)
theorem p59265 : (c9411 a b) * TCGen.eval a b TCGen.B = (c4986 a b) := tc_cong a b (p59264 a b) (p57949 a b) rfl
theorem p59266 : (c4986 a b) * TCGen.eval a b TCGen.b = (c9411 a b) := tc_inv a b (p59265 a b)
theorem p59267 : (c7322 a b) * TCGen.eval a b TCGen.a = (c10083 a b) := rfl
theorem p59268 : (c10083 a b) * TCGen.eval a b TCGen.A = (c7322 a b) := tc_inv a b (p59267 a b)
theorem p59270 : (c7793 a b) * TCGen.eval a b TCGen.b = (c10084 a b) := rfl
theorem p59271 : (c10084 a b) * TCGen.eval a b TCGen.B = (c7793 a b) := tc_inv a b (p59270 a b)
theorem p59272 : (c10084 a b) * TCGen.eval a b TCGen.a = (c10085 a b) := rfl
theorem p59274 : (c10085 a b) * TCGen.eval a b TCGen.a = (c10086 a b) := rfl
theorem p59275 : (c10086 a b) * TCGen.eval a b TCGen.A = (c10085 a b) := tc_inv a b (p59274 a b)
theorem p59276 : (c10086 a b) * TCGen.eval a b TCGen.b = (c4691 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c772 a b)) (p2279 a b)) (p34045 a b)) (p34047 a b)) (p43734 a b)) (p37336 a b)) (p59270 a b)) (p59272 a b)) (p59274 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c772 a b)) (p34059 a b)) (p13840 a b)) (p57098 a b)) rfl
theorem p59277 : (c4691 a b) * TCGen.eval a b TCGen.B = (c10086 a b) := tc_inv a b (p59276 a b)
theorem p59278 : (c10083 a b) * TCGen.eval a b TCGen.a = (c4057 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c772 a b)) (p2279 a b)) (p34045 a b)) (p37885 a b)) (p14330 a b)) (p58770 a b)) (p33149 a b)) (p36433 a b)) (p38656 a b)) (p48387 a b)) (p8104 a b)) (p55605 a b)) (p31915 a b)) (p59267 a b)) (path_step a b (path_step a b (path_nil a b (c772 a b)) (p34059 a b)) (p13840 a b)) rfl
theorem p59279 : (c10083 a b) = (c4691 a b) := tc_col_i a b (p59278 a b) (p57098 a b) rfl
theorem p59280 : (c4691 a b) = (c10083 a b) := tc_sym (p59279 a b)
theorem p59281 : (c10083 a b) = (c4691 a b) := tc_sym (p59280 a b)
theorem p59282 : (c4691 a b) = (c10083 a b) := tc_sym (p59281 a b)
theorem p59283 : (c4691 a b) * TCGen.eval a b TCGen.A = (c7322 a b) := tc_cong a b (p59282 a b) (p59268 a b) rfl
theorem p59284 : (c7322 a b) * TCGen.eval a b TCGen.a = (c4691 a b) := tc_inv a b (p59283 a b)
theorem p59285 : (c5879 a b) * TCGen.eval a b TCGen.a = (c6928 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c772 a b)) (p2279 a b)) (p34045 a b)) (p34047 a b)) (p14334 a b)) (p14336 a b)) (p22902 a b)) (p20322 a b)) (p15496 a b)) (p35060 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c772 a b)) (p34059 a b)) (p32096 a b)) (p11470 a b)) (p11467 a b)) (p22078 a b)) (p38790 a b)) rfl
theorem p59286 : (c5879 a b) = (c6926 a b) := tc_col_i a b (p59285 a b) (p27775 a b) rfl
theorem p59287 : (c6926 a b) = (c5879 a b) := tc_sym (p59286 a b)
theorem p59288 : (c5879 a b) = (c6926 a b) := tc_sym (p59287 a b)
theorem p59289 : (c5879 a b) * TCGen.eval a b TCGen.a = (c6928 a b) := tc_cong a b (p59288 a b) (p27774 a b) rfl
theorem p59291 : (c5879 a b) = (c6926 a b) := tc_sym (p59287 a b)
theorem p59292 : (c4551 a b) = (c6927 a b) := tc_col a b (p59291 a b) (p35061 a b) (p27772 a b)
theorem p59293 : (c6927 a b) = (c4551 a b) := tc_sym (p59292 a b)
theorem p59297 : (c5879 a b) = (c6926 a b) := tc_sym (p59287 a b)
theorem p59298 : (c5879 a b) * TCGen.eval a b TCGen.B = (c5928 a b) := tc_cong a b (p59297 a b) (p38440 a b) rfl
theorem p59299 : (c5928 a b) * TCGen.eval a b TCGen.b = (c5879 a b) := tc_inv a b (p59298 a b)
theorem p59300 : (c4551 a b) = (c6927 a b) := tc_sym (p59293 a b)
theorem p59301 : (c4550 a b) = (c7018 a b) := tc_col a b (p59300 a b) (p15494 a b) (p52567 a b)
theorem p59302 : (c7018 a b) = (c4550 a b) := tc_sym (p59301 a b)
theorem p59303 : (c4550 a b) = (c7018 a b) := tc_sym (p59302 a b)
theorem p59304 : (c4550 a b) * TCGen.eval a b TCGen.A = (c6928 a b) := tc_cong a b (p59303 a b) (p28004 a b) rfl
theorem p59305 : (c6928 a b) * TCGen.eval a b TCGen.a = (c4550 a b) := tc_inv a b (p59304 a b)
theorem p59306 : (c4550 a b) = (c7018 a b) := tc_sym (p59302 a b)
theorem p59307 : (c4550 a b) * TCGen.eval a b TCGen.b = (c9947 a b) := tc_cong a b (p59306 a b) (p57951 a b) rfl
theorem p59308 : (c9947 a b) * TCGen.eval a b TCGen.B = (c4550 a b) := tc_inv a b (p59307 a b)
theorem p59309 : (c9811 a b) * TCGen.eval a b TCGen.a = (c7015 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c772 a b)) (p2279 a b)) (p34045 a b)) (p34050 a b)) (p15015 a b)) (p14336 a b)) (p22902 a b)) (p57013 a b)) (p56346 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c772 a b)) (p34056 a b)) (p11472 a b)) (p11470 a b)) (p11467 a b)) (p32165 a b)) (p23716 a b)) (p38879 a b)) rfl
theorem p59311 : (c4903 a b) * TCGen.eval a b TCGen.a = (c8329 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c774 a b)) (p2284 a b)) (p2198 a b)) (p2506 a b)) (p2508 a b)) (p22282 a b)) (p6722 a b)) (p22296 a b)) (p52341 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c774 a b)) (p2412 a b)) (p55046 a b)) (p56461 a b)) (p10101 a b)) (p10099 a b)) (p42645 a b)) (p42643 a b)) rfl
theorem p59312 : (c4903 a b) = (c9493 a b) := tc_col_i a b (p59311 a b) (p52673 a b) rfl
theorem p59313 : (c9493 a b) = (c4903 a b) := tc_sym (p59312 a b)
theorem p59314 : (c4903 a b) = (c9493 a b) := tc_sym (p59313 a b)
theorem p59315 : (c4903 a b) * TCGen.eval a b TCGen.a = (c8329 a b) := tc_cong a b (p59314 a b) (p52674 a b) rfl
theorem p59316 : (c8329 a b) * TCGen.eval a b TCGen.A = (c4903 a b) := tc_inv a b (p59315 a b)
theorem p59317 : (c4903 a b) = (c9493 a b) := tc_sym (p59313 a b)
theorem p59318 : (c3879 a b) = (c9494 a b) := tc_col a b (p59317 a b) (p52342 a b) (p52675 a b)
theorem p59319 : (c9494 a b) = (c3879 a b) := tc_sym (p59318 a b)
theorem p59320 : (c3879 a b) = (c9494 a b) := tc_sym (p59319 a b)
theorem p59321 : (c4084 a b) = (c9495 a b) := tc_col a b (p59320 a b) (p52351 a b) (p52677 a b)
theorem p59322 : (c9495 a b) = (c4084 a b) := tc_sym (p59321 a b)
theorem p59323 : (c4084 a b) = (c9495 a b) := tc_sym (p59322 a b)
theorem p59324 : (c4085 a b) = (c9496 a b) := tc_col a b (p59323 a b) (p13909 a b) (p52679 a b)
theorem p59325 : (c9496 a b) = (c4085 a b) := tc_sym (p59324 a b)
theorem p59326 : (c4085 a b) = (c9496 a b) := tc_sym (p59325 a b)
theorem p59327 : (c8773 a b) = (c9497 a b) := tc_col a b (p59326 a b) (p47292 a b) (p52681 a b)
theorem p59328 : (c9497 a b) = (c8773 a b) := tc_sym (p59327 a b)
theorem p59329 : (c8773 a b) = (c9497 a b) := tc_sym (p59328 a b)
theorem p59330 : (c8773 a b) * TCGen.eval a b TCGen.B = (c7980 a b) := tc_cong a b (p59329 a b) (p52683 a b) rfl
theorem p59331 : (c7980 a b) * TCGen.eval a b TCGen.b = (c8773 a b) := tc_inv a b (p59330 a b)
theorem p59332 : (c6446 a b) * TCGen.eval a b TCGen.A = (c10087 a b) := rfl
theorem p59333 : (c10087 a b) * TCGen.eval a b TCGen.a = (c6446 a b) := tc_inv a b (p59332 a b)
theorem p59335 : (c10037 a b) * TCGen.eval a b TCGen.B = (c9090 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c778 a b)) (p58770 a b)) (p33149 a b)) (p55790 a b)) (p57688 a b)) (p57689 a b)) (p57685 a b)) (p58784 a b)) (p58194 a b)) (p58193 a b)) (p58780 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c778 a b)) (p58770 a b)) (p59212 a b)) (p58216 a b)) (p48853 a b)) (p48852 a b)) rfl
theorem p59336 : (c10037 a b) = (c8346 a b) := tc_col_i a b (p59335 a b) (p58176 a b) rfl
theorem p59337 : (c8346 a b) = (c10037 a b) := tc_sym (p59336 a b)
theorem p59338 : (c10037 a b) = (c8346 a b) := tc_sym (p59337 a b)
theorem p59339 : (c8346 a b) = (c10037 a b) := tc_sym (p59338 a b)
theorem p59340 : (c8345 a b) = (c9974 a b) := tc_col a b (p59339 a b) (p42785 a b) (p58781 a b)
theorem p59341 : (c9974 a b) = (c8345 a b) := tc_sym (p59340 a b)
theorem p59342 : (c8346 a b) = (c10037 a b) := tc_sym (p59338 a b)
theorem p59343 : (c8347 a b) = (c10038 a b) := tc_col a b (p59342 a b) (p42786 a b) (p58756 a b)
theorem p59344 : (c10038 a b) = (c8347 a b) := tc_sym (p59343 a b)
theorem p59345 : (c8345 a b) = (c9974 a b) := tc_sym (p59341 a b)
theorem p59346 : (c8345 a b) * TCGen.eval a b TCGen.A = (c9480 a b) := tc_cong a b (p59345 a b) (p58194 a b) rfl
theorem p59347 : (c9480 a b) * TCGen.eval a b TCGen.a = (c8345 a b) := tc_inv a b (p59346 a b)
theorem p59348 : (c8345 a b) = (c9974 a b) := tc_sym (p59341 a b)
theorem p59349 : (c9971 a b) = (c2585 a b) := tc_col a b (p59348 a b) (p58160 a b) (p58783 a b)
theorem p59350 : (c2585 a b) = (c9971 a b) := tc_sym (p59349 a b)
theorem p59351 : (c9971 a b) = (c2585 a b) := tc_sym (p59350 a b)
theorem p59352 : (c8345 a b) = (c9974 a b) := tc_sym (p59341 a b)
theorem p59353 : (c8344 a b) = (c5851 a b) := tc_col a b (p59352 a b) (p42783 a b) (p58195 a b)
theorem p59354 : (c5851 a b) = (c8344 a b) := tc_sym (p59353 a b)
theorem p59355 : (c8344 a b) = (c5851 a b) := tc_sym (p59354 a b)
theorem p59356 : (c8347 a b) = (c10038 a b) := tc_sym (p59344 a b)
theorem p59357 : (c2446 a b) = (c10039 a b) := tc_col a b (p59356 a b) (p42788 a b) (p58758 a b)
theorem p59358 : (c10039 a b) = (c2446 a b) := tc_sym (p59357 a b)
theorem p59359 : (c2585 a b) = (c9971 a b) := tc_sym (p59351 a b)
theorem p59360 : (c7571 a b) = (c9970 a b) := tc_col a b (p59359 a b) (p57686 a b) (p58158 a b)
theorem p59361 : (c9970 a b) = (c7571 a b) := tc_sym (p59360 a b)
theorem p59362 : (c2585 a b) = (c9971 a b) := tc_sym (p59351 a b)
theorem p59363 : (c2585 a b) * TCGen.eval a b TCGen.B = (c8345 a b) := tc_cong a b (p59362 a b) (p58159 a b) rfl
theorem p59364 : (c8345 a b) * TCGen.eval a b TCGen.b = (c2585 a b) := tc_inv a b (p59363 a b)
theorem p59365 : (c5851 a b) = (c8344 a b) := tc_sym (p59355 a b)
theorem p59366 : (c5895 a b) = (c8326 a b) := tc_col a b (p59365 a b) (p23523 a b) (p42781 a b)
theorem p59367 : (c8326 a b) = (c5895 a b) := tc_sym (p59366 a b)
theorem p59368 : (c5851 a b) = (c8344 a b) := tc_sym (p59355 a b)
theorem p59369 : (c5851 a b) * TCGen.eval a b TCGen.b = (c8345 a b) := tc_cong a b (p59368 a b) (p42782 a b) rfl
theorem p59370 : (c8345 a b) * TCGen.eval a b TCGen.B = (c5851 a b) := tc_inv a b (p59369 a b)
theorem p59371 : (c2446 a b) = (c10039 a b) := tc_sym (p59358 a b)
theorem p59372 : (c2445 a b) = (c10040 a b) := tc_col a b (p59371 a b) (p8045 a b) (p58760 a b)
theorem p59373 : (c10040 a b) = (c2445 a b) := tc_sym (p59372 a b)
theorem p59374 : (c7571 a b) = (c9970 a b) := tc_sym (p59361 a b)
theorem p59375 : (c4481 a b) = (c9969 a b) := tc_col a b (p59374 a b) (p35365 a b) (p58156 a b)
theorem p59376 : (c9969 a b) = (c4481 a b) := tc_sym (p59375 a b)
theorem p59377 : (c5895 a b) = (c8326 a b) := tc_sym (p59367 a b)
theorem p59378 : (c5895 a b) * TCGen.eval a b TCGen.b = (c7563 a b) := tc_cong a b (p59377 a b) (p42600 a b) rfl
theorem p59379 : (c7563 a b) * TCGen.eval a b TCGen.B = (c5895 a b) := tc_inv a b (p59378 a b)
theorem p59380 : (c5895 a b) = (c8326 a b) := tc_sym (p59367 a b)
theorem p59381 : (c5895 a b) * TCGen.eval a b TCGen.B = (c3425 a b) := tc_cong a b (p59380 a b) (p42599 a b) rfl
theorem p59382 : (c3425 a b) * TCGen.eval a b TCGen.b = (c5895 a b) := tc_inv a b (p59381 a b)
theorem p59383 : (c2445 a b) = (c10040 a b) := tc_sym (p59373 a b)
theorem p59384 : (c8131 a b) = (c10041 a b) := tc_col a b (p59383 a b) (p45709 a b) (p58762 a b)
theorem p59385 : (c10041 a b) = (c8131 a b) := tc_sym (p59384 a b)
theorem p59386 : (c4481 a b) = (c9969 a b) := tc_sym (p59376 a b)
theorem p59387 : (c5504 a b) = (c9968 a b) := tc_col a b (p59386 a b) (p57697 a b) (p58154 a b)
theorem p59388 : (c9968 a b) = (c5504 a b) := tc_sym (p59387 a b)
theorem p59389 : (c8131 a b) = (c10041 a b) := tc_sym (p59385 a b)
theorem p59390 : (c8136 a b) = (c10042 a b) := tc_col a b (p59389 a b) (p41487 a b) (p58764 a b)
theorem p59391 : (c10042 a b) = (c8136 a b) := tc_sym (p59390 a b)
theorem p59392 : (c5504 a b) = (c9968 a b) := tc_sym (p59388 a b)
theorem p59393 : (c5497 a b) = (c9967 a b) := tc_col a b (p59392 a b) (p55382 a b) (p58152 a b)
theorem p59394 : (c9967 a b) = (c5497 a b) := tc_sym (p59393 a b)
theorem p59395 : (c8136 a b) = (c10042 a b) := tc_sym (p59391 a b)
theorem p59396 : (c9392 a b) = (c10043 a b) := tc_col a b (p59395 a b) (p51564 a b) (p58766 a b)
theorem p59397 : (c10043 a b) = (c9392 a b) := tc_sym (p59396 a b)
theorem p59398 : (c5497 a b) = (c9967 a b) := tc_sym (p59394 a b)
theorem p59399 : (c5496 a b) = (c9966 a b) := tc_col a b (p59398 a b) (p21526 a b) (p58150 a b)
theorem p59400 : (c9966 a b) = (c5496 a b) := tc_sym (p59399 a b)
theorem p59401 : (c9392 a b) = (c10043 a b) := tc_sym (p59397 a b)
theorem p59402 : (c9516 a b) = (c9952 a b) := tc_col a b (p59401 a b) (p52887 a b) (p58768 a b)
theorem p59403 : (c9952 a b) = (c9516 a b) := tc_sym (p59402 a b)
theorem p59404 : (c5496 a b) = (c9966 a b) := tc_sym (p59400 a b)
theorem p59405 : (c5496 a b) * TCGen.eval a b TCGen.B = (c9965 a b) := tc_cong a b (p59404 a b) (p58148 a b) rfl
theorem p59406 : (c9965 a b) * TCGen.eval a b TCGen.b = (c5496 a b) := tc_inv a b (p59405 a b)
theorem p59407 : (c9516 a b) = (c9952 a b) := tc_sym (p59403 a b)
theorem p59408 : (c9516 a b) * TCGen.eval a b TCGen.a = (c8513 a b) := tc_cong a b (p59407 a b) (p58003 a b) rfl
theorem p59409 : (c8513 a b) * TCGen.eval a b TCGen.A = (c9516 a b) := tc_inv a b (p59408 a b)
theorem p59410 : (c9954 a b) * TCGen.eval a b TCGen.a = (c9238 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c782 a b)) (p31295 a b)) (p3943 a b)) (p31275 a b)) (p31365 a b)) (p23233 a b)) (p50688 a b)) (p58405 a b)) (p58009 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c782 a b)) (p14316 a b)) (p2280 a b)) (p34059 a b)) (p13840 a b)) (p32099 a b)) (p57111 a b)) (p50177 a b)) rfl
theorem p59411 : (c9238 a b) * TCGen.eval a b TCGen.A = (c9954 a b) := tc_inv a b (p59410 a b)
theorem p59412 : (c3938 a b) * TCGen.eval a b TCGen.a = (c10088 a b) := rfl
theorem p59413 : (c10088 a b) * TCGen.eval a b TCGen.A = (c3938 a b) := tc_inv a b (p59412 a b)
theorem p59414 : (c10088 a b) * TCGen.eval a b TCGen.B = (c10089 a b) := rfl
theorem p59416 : (c10089 a b) * TCGen.eval a b TCGen.a = (c10090 a b) := rfl
theorem p59417 : (c10090 a b) * TCGen.eval a b TCGen.A = (c10089 a b) := tc_inv a b (p59416 a b)
theorem p59418 : (c10090 a b) * TCGen.eval a b TCGen.a = (c8627 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c783 a b)) (p2307 a b)) (p16234 a b)) (p16236 a b)) (p16238 a b)) (p16240 a b)) (p44609 a b)) (p59412 a b)) (p59414 a b)) (p59416 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c783 a b)) (p34405 a b)) (p34397 a b)) (p51432 a b)) (p5989 a b)) (p34391 a b)) (p58982 a b)) rfl
theorem p59419 : (c8627 a b) * TCGen.eval a b TCGen.A = (c10090 a b) := tc_inv a b (p59418 a b)
theorem p59420 : (c4994 a b) * TCGen.eval a b TCGen.b = (c10091 a b) := rfl
theorem p59421 : (c10091 a b) * TCGen.eval a b TCGen.B = (c4994 a b) := tc_inv a b (p59420 a b)
theorem p59422 : (c10091 a b) * TCGen.eval a b TCGen.A = (c10092 a b) := rfl
theorem p59423 : (c10092 a b) * TCGen.eval a b TCGen.a = (c10091 a b) := tc_inv a b (p59422 a b)
theorem p59424 : (c10091 a b) * TCGen.eval a b TCGen.a = (c8501 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c783 a b)) (p2307 a b)) (p16234 a b)) (p17044 a b)) (p52137 a b)) (p52136 a b)) (p17046 a b)) (p59420 a b)) (p59422 a b)) (p59423 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c783 a b)) (p2307 a b)) (p16919 a b)) (p44185 a b)) (p51704 a b)) (p51703 a b)) (p50561 a b)) rfl
theorem p59425 : (c8501 a b) * TCGen.eval a b TCGen.A = (c10091 a b) := tc_inv a b (p59424 a b)
theorem p59426 : (c8731 a b) * TCGen.eval a b TCGen.a = (c10093 a b) := rfl
theorem p59427 : (c10093 a b) * TCGen.eval a b TCGen.A = (c8731 a b) := tc_inv a b (p59426 a b)
theorem p59429 : (c10093 a b) * TCGen.eval a b TCGen.a = (c9877 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c784 a b)) (p16234 a b)) (p16236 a b)) (p16447 a b)) (p34405 a b)) (p22744 a b)) (p5988 a b)) (p51433 a b)) (p51435 a b)) (p59426 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c784 a b)) (p16919 a b)) (p44185 a b)) (p51704 a b)) (p16298 a b)) (p57432 a b)) (p57409 a b)) rfl
theorem p59430 : (c10093 a b) = (c9901 a b) := tc_col_i a b (p59429 a b) (p57406 a b) rfl
theorem p59431 : (c9901 a b) = (c10093 a b) := tc_sym (p59430 a b)
theorem p59432 : (c10093 a b) = (c9901 a b) := tc_sym (p59431 a b)
theorem p59433 : (c9901 a b) = (c10093 a b) := tc_sym (p59432 a b)
theorem p59434 : (c9901 a b) * TCGen.eval a b TCGen.A = (c8731 a b) := tc_cong a b (p59433 a b) (p59427 a b) rfl
theorem p59435 : (c8731 a b) * TCGen.eval a b TCGen.a = (c9901 a b) := tc_inv a b (p59434 a b)
theorem p59436 : (c9470 a b) * TCGen.eval a b TCGen.a = (c3033 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c784 a b)) (p16234 a b)) (p16236 a b)) (p49238 a b)) (p49355 a b)) (p52488 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c784 a b)) (p16919 a b)) (p16294 a b)) (p16092 a b)) (p30343 a b)) (p5157 a b)) (p54521 a b)) (p54595 a b)) (p54602 a b)) (p58096 a b)) (p52600 a b)) rfl
theorem p59437 : (c9470 a b) = (c8954 a b) := tc_col_i a b (p59436 a b) (p47711 a b) rfl
theorem p59438 : (c8954 a b) = (c9470 a b) := tc_sym (p59437 a b)
theorem p59439 : (c9470 a b) = (c8954 a b) := tc_sym (p59438 a b)
theorem p59440 : (c8954 a b) = (c9470 a b) := tc_sym (p59439 a b)
theorem p59441 : (c8954 a b) * TCGen.eval a b TCGen.A = (c9135 a b) := tc_cong a b (p59440 a b) (p52489 a b) rfl
theorem p59442 : (c9135 a b) * TCGen.eval a b TCGen.a = (c8954 a b) := tc_inv a b (p59441 a b)
theorem p59443 : (c8954 a b) = (c9470 a b) := tc_sym (p59439 a b)
theorem p59444 : (c8941 a b) = (c3667 a b) := tc_col a b (p59443 a b) (p47709 a b) (p52481 a b)
theorem p59445 : (c3667 a b) = (c8941 a b) := tc_sym (p59444 a b)
theorem p59446 : (c8941 a b) = (c3667 a b) := tc_sym (p59445 a b)
theorem p59447 : (c3667 a b) = (c8941 a b) := tc_sym (p59446 a b)
theorem p59448 : (c3666 a b) = (c8942 a b) := tc_col a b (p59447 a b) (p12187 a b) (p47670 a b)
theorem p59449 : (c8942 a b) = (c3666 a b) := tc_sym (p59448 a b)
theorem p59450 : (c3667 a b) = (c8941 a b) := tc_sym (p59446 a b)
theorem p59451 : (c3667 a b) * TCGen.eval a b TCGen.A = (c3684 a b) := tc_cong a b (p59450 a b) (p47742 a b) rfl
theorem p59452 : (c3684 a b) * TCGen.eval a b TCGen.a = (c3667 a b) := tc_inv a b (p59451 a b)
theorem p59453 : (c3667 a b) = (c8941 a b) := tc_sym (p59446 a b)
theorem p59454 : (c3667 a b) * TCGen.eval a b TCGen.B = (c8954 a b) := tc_cong a b (p59453 a b) (p47708 a b) rfl
theorem p59455 : (c8954 a b) * TCGen.eval a b TCGen.b = (c3667 a b) := tc_inv a b (p59454 a b)
theorem p59456 : (c3666 a b) = (c8942 a b) := tc_sym (p59449 a b)
theorem p59457 : (c9172 a b) = (c8943 a b) := tc_col a b (p59456 a b) (p49458 a b) (p47672 a b)
theorem p59458 : (c8943 a b) = (c9172 a b) := tc_sym (p59457 a b)
theorem p59459 : (c9172 a b) = (c8943 a b) := tc_sym (p59458 a b)
theorem p59460 : (c8943 a b) = (c9172 a b) := tc_sym (p59459 a b)
theorem p59461 : (c8943 a b) * TCGen.eval a b TCGen.A = (c8472 a b) := tc_cong a b (p59460 a b) (p49589 a b) rfl
theorem p59462 : (c8472 a b) * TCGen.eval a b TCGen.a = (c8943 a b) := tc_inv a b (p59461 a b)
theorem p59463 : (c8943 a b) = (c9172 a b) := tc_sym (p59459 a b)
theorem p59464 : (c8943 a b) * TCGen.eval a b TCGen.b = (c3666 a b) := tc_cong a b (p59463 a b) (p49457 a b) rfl
theorem p59465 : (c3666 a b) * TCGen.eval a b TCGen.B = (c8943 a b) := tc_inv a b (p59464 a b)
theorem p59466 : (c8943 a b) = (c9172 a b) := tc_sym (p59459 a b)
theorem p59467 : (c8943 a b) * TCGen.eval a b TCGen.B = (c8540 a b) := tc_cong a b (p59466 a b) (p49456 a b) rfl
theorem p59468 : (c8540 a b) * TCGen.eval a b TCGen.b = (c8943 a b) := tc_inv a b (p59467 a b)
theorem p59469 : (c6559 a b) * TCGen.eval a b TCGen.a = (c7982 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c784 a b)) (p16234 a b)) (p17044 a b)) (p52137 a b)) (p46653 a b)) (p22932 a b)) (p22934 a b)) (p46664 a b)) (p26292 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c784 a b)) (p16919 a b)) (p16295 a b)) (p57432 a b)) (p57409 a b)) (p57135 a b)) (p57131 a b)) (p39732 a b)) rfl
theorem p59470 : (c6559 a b) = (c9818 a b) := tc_col_i a b (p59469 a b) (p56368 a b) rfl
theorem p59471 : (c9818 a b) = (c6559 a b) := tc_sym (p59470 a b)
theorem p59472 : (c6559 a b) = (c9818 a b) := tc_sym (p59471 a b)
theorem p59473 : (c6559 a b) * TCGen.eval a b TCGen.a = (c7982 a b) := tc_cong a b (p59472 a b) (p56367 a b) rfl
theorem p59474 : (c7982 a b) * TCGen.eval a b TCGen.A = (c6559 a b) := tc_inv a b (p59473 a b)
theorem p59475 : (c6559 a b) = (c9818 a b) := tc_sym (p59471 a b)
theorem p59476 : (c6559 a b) * TCGen.eval a b TCGen.b = (c9817 a b) := tc_cong a b (p59475 a b) (p56366 a b) rfl
theorem p59477 : (c9817 a b) * TCGen.eval a b TCGen.B = (c6559 a b) := tc_inv a b (p59476 a b)
theorem p59478 : (c10072 a b) * TCGen.eval a b TCGen.a = (c8501 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c784 a b)) (p16234 a b)) (p16309 a b)) (p55198 a b)) (p55189 a b)) (p17046 a b)) (p59124 a b)) (p49440 a b)) (p59073 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c784 a b)) (p2309 a b)) (p12954 a b)) (p16293 a b)) (p44185 a b)) (p44187 a b)) (p50443 a b)) (p44072 a b)) rfl
theorem p59479 : (c10072 a b) = (c10091 a b) := tc_col_i a b (p59478 a b) (p59425 a b) rfl
theorem p59480 : (c10091 a b) = (c10072 a b) := tc_sym (p59479 a b)
theorem p59481 : (c10072 a b) = (c10091 a b) := tc_sym (p59480 a b)
theorem p59482 : (c10072 a b) * TCGen.eval a b TCGen.a = (c8501 a b) := tc_cong a b (p59481 a b) (p59424 a b) rfl
theorem p59483 : (c8501 a b) * TCGen.eval a b TCGen.A = (c10072 a b) := tc_inv a b (p59482 a b)
theorem p59487 : (c10072 a b) = (c10091 a b) := tc_sym (p59480 a b)
theorem p59488 : (c10072 a b) * TCGen.eval a b TCGen.B = (c4994 a b) := tc_cong a b (p59487 a b) (p59421 a b) rfl
theorem p59489 : (c4994 a b) * TCGen.eval a b TCGen.b = (c10072 a b) := tc_inv a b (p59488 a b)
theorem p59490 : (c10088 a b) * TCGen.eval a b TCGen.a = (c4719 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c785 a b)) (p13686 a b)) (p274 a b)) (p13002 a b)) (p13004 a b)) (p13006 a b)) (p13008 a b)) (p59412 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c785 a b)) (p2310 a b)) (p2308 a b)) (p16448 a b)) (p16238 a b)) rfl
theorem p59491 : (c10088 a b) = (c9434 a b) := tc_col_i a b (p59490 a b) (p52149 a b) rfl
theorem p59492 : (c9434 a b) = (c10088 a b) := tc_sym (p59491 a b)
theorem p59493 : (c10088 a b) = (c9434 a b) := tc_sym (p59492 a b)
theorem p59494 : (c9434 a b) = (c10088 a b) := tc_sym (p59493 a b)
theorem p59495 : (c9434 a b) * TCGen.eval a b TCGen.A = (c3938 a b) := tc_cong a b (p59494 a b) (p59413 a b) rfl
theorem p59496 : (c3938 a b) * TCGen.eval a b TCGen.a = (c9434 a b) := tc_inv a b (p59495 a b)
theorem p59497 : (c9434 a b) = (c10088 a b) := tc_sym (p59493 a b)
theorem p59498 : (c9434 a b) * TCGen.eval a b TCGen.B = (c10089 a b) := tc_cong a b (p59497 a b) (p59414 a b) rfl
theorem p59499 : (c10089 a b) * TCGen.eval a b TCGen.b = (c9434 a b) := tc_inv a b (p59498 a b)
theorem p59500 : (c9468 a b) * TCGen.eval a b TCGen.a = (c9987 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c787 a b)) (p2316 a b)) (p4621 a b)) (p4616 a b)) (p4638 a b)) (p22273 a b)) (p52260 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c787 a b)) (p3877 a b)) (p565 a b)) (p833 a b)) (p3995 a b)) (p4955 a b)) (p30257 a b)) (p30232 a b)) (p30429 a b)) (p58348 a b)) rfl
theorem p59501 : (c9987 a b) * TCGen.eval a b TCGen.A = (c9468 a b) := tc_inv a b (p59500 a b)
theorem p59502 : (c8974 a b) * TCGen.eval a b TCGen.a = (c10094 a b) := rfl
theorem p59503 : (c10094 a b) * TCGen.eval a b TCGen.A = (c8974 a b) := tc_inv a b (p59502 a b)
theorem p59504 : (c10094 a b) * TCGen.eval a b TCGen.b = (c9765 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c793 a b)) (p14567 a b)) (p43746 a b)) (p43748 a b)) (p56827 a b)) (p59502 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c793 a b)) (p2330 a b)) (p20773 a b)) (p20999 a b)) (p50937 a b)) (p30760 a b)) (p55820 a b)) rfl
theorem p59505 : (c9765 a b) * TCGen.eval a b TCGen.B = (c10094 a b) := tc_inv a b (p59504 a b)
theorem p59506 : (c8646 a b) * TCGen.eval a b TCGen.a = (c9944 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c793 a b)) (p14567 a b)) (p14577 a b)) (p4738 a b)) (p45641 a b)) (p45673 a b)) (p45691 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c793 a b)) (p14563 a b)) (p20753 a b)) (p20755 a b)) (p36148 a b)) (p34200 a b)) (p17373 a b)) (p17371 a b)) (p53538 a b)) (p58258 a b)) rfl
theorem p59507 : (c8646 a b) = (c9945 a b) := tc_col_i a b (p59506 a b) (p57943 a b) rfl
theorem p59508 : (c9945 a b) = (c8646 a b) := tc_sym (p59507 a b)
theorem p59509 : (c8646 a b) = (c9945 a b) := tc_sym (p59508 a b)
theorem p59510 : (c8646 a b) * TCGen.eval a b TCGen.a = (c9944 a b) := tc_cong a b (p59509 a b) (p57944 a b) rfl
theorem p59511 : (c9944 a b) * TCGen.eval a b TCGen.A = (c8646 a b) := tc_inv a b (p59510 a b)
theorem p59512 : (c9932 a b) * TCGen.eval a b TCGen.b = (c5340 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c793 a b)) (p14567 a b)) (p14577 a b)) (p4472 a b)) (p14584 a b)) (p35988 a b)) (p44784 a b)) (p57659 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c793 a b)) (p2330 a b)) (p1908 a b)) (p1910 a b)) (p56000 a b)) (p56005 a b)) (p56268 a b)) (p53178 a b)) (p20472 a b)) rfl
theorem p59513 : (c5340 a b) * TCGen.eval a b TCGen.B = (c9932 a b) := tc_inv a b (p59512 a b)
theorem p59514 : (c7962 a b) * TCGen.eval a b TCGen.b = (c9901 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c797 a b)) (p19340 a b)) (p36096 a b)) (p9919 a b)) (p9950 a b)) (p38103 a b)) (p39578 a b)) (p39580 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c797 a b)) (p35978 a b)) (p3849 a b)) (p4014 a b)) (p28362 a b)) (p54390 a b)) (p57125 a b)) (p57133 a b)) (p57406 a b)) rfl
theorem p59515 : (c9901 a b) * TCGen.eval a b TCGen.B = (c7962 a b) := tc_inv a b (p59514 a b)
theorem p59516 : (c5700 a b) * TCGen.eval a b TCGen.b = (c10095 a b) := rfl
theorem p59517 : (c10095 a b) * TCGen.eval a b TCGen.B = (c5700 a b) := tc_inv a b (p59516 a b)
theorem p59518 : (c10095 a b) * TCGen.eval a b TCGen.b = (c10096 a b) := rfl
theorem p59519 : (c10096 a b) * TCGen.eval a b TCGen.B = (c10095 a b) := tc_inv a b (p59518 a b)
theorem p59520 : (c10096 a b) * TCGen.eval a b TCGen.a = (c10097 a b) := rfl
theorem p59521 : (c10097 a b) * TCGen.eval a b TCGen.A = (c10096 a b) := tc_inv a b (p59520 a b)
theorem p59522 : (c10097 a b) * TCGen.eval a b TCGen.b = (c10027 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c797 a b)) (p19340 a b)) (p36096 a b)) (p9885 a b)) (p36106 a b)) (p2487 a b)) (p36144 a b)) (p59516 a b)) (p59518 a b)) (p59520 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c797 a b)) (p35978 a b)) (p4033 a b)) (p34160 a b)) (p36109 a b)) (p39554 a b)) (p58683 a b)) rfl
theorem p59523 : (c10027 a b) * TCGen.eval a b TCGen.B = (c10097 a b) := tc_inv a b (p59522 a b)
theorem p59524 : (c5828 a b) * TCGen.eval a b TCGen.b = (c10098 a b) := rfl
theorem p59525 : (c10098 a b) * TCGen.eval a b TCGen.B = (c5828 a b) := tc_inv a b (p59524 a b)
theorem p59527 : (c9224 a b) * TCGen.eval a b TCGen.a = (c10099 a b) := rfl
theorem p59528 : (c10099 a b) * TCGen.eval a b TCGen.A = (c9224 a b) := tc_inv a b (p59527 a b)
theorem p59529 : (c10099 a b) * TCGen.eval a b TCGen.b = (c9724 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c799 a b)) (p2347 a b)) (p2349 a b)) (p2351 a b)) (p2582 a b)) (p36195 a b)) (p36191 a b)) (p38296 a b)) (p10089 a b)) (p50028 a b)) (p59527 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c799 a b)) (p13768 a b)) (p5221 a b)) (p53767 a b)) (p53792 a b)) (p54981 a b)) rfl
theorem p59531 : (c9743 a b) * TCGen.eval a b TCGen.A = (c10100 a b) := rfl
theorem p59532 : (c10100 a b) * TCGen.eval a b TCGen.a = (c9743 a b) := tc_inv a b (p59531 a b)
theorem p59533 : (c9743 a b) * TCGen.eval a b TCGen.a = (c9463 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c799 a b)) (p2347 a b)) (p2349 a b)) (p2570 a b)) (p2568 a b)) (p2567 a b)) (p44225 a b)) (p55431 a b)) (p59531 a b)) (p59532 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c799 a b)) (p2347 a b)) (p44140 a b)) (p44136 a b)) (p52952 a b)) (p52951 a b)) (p52245 a b)) rfl
theorem p59534 : (c9463 a b) * TCGen.eval a b TCGen.A = (c9743 a b) := tc_inv a b (p59533 a b)
theorem p59535 : (c10099 a b) * TCGen.eval a b TCGen.B = (c3665 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c799 a b)) (p2347 a b)) (p2349 a b)) (p2570 a b)) (p44214 a b)) (p36195 a b)) (p36191 a b)) (p37219 a b)) (p38218 a b)) (p50028 a b)) (p59527 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c799 a b)) (p44133 a b)) (p53841 a b)) (p53767 a b)) (p53792 a b)) (p16355 a b)) rfl
theorem p59536 : (c10099 a b) = (c9521 a b) := tc_col_i a b (p59535 a b) (p52901 a b) rfl
theorem p59537 : (c9521 a b) = (c10099 a b) := tc_sym (p59536 a b)
theorem p59538 : (c10099 a b) = (c9521 a b) := tc_sym (p59537 a b)
theorem p59539 : (c9521 a b) = (c10099 a b) := tc_sym (p59538 a b)
theorem p59540 : (c9520 a b) = (c9224 a b) := tc_col a b (p59539 a b) (p52899 a b) (p59528 a b)
theorem p59541 : (c9224 a b) = (c9520 a b) := tc_sym (p59540 a b)
theorem p59542 : (c9520 a b) = (c9224 a b) := tc_sym (p59541 a b)
theorem p59543 : (c9521 a b) = (c10099 a b) := tc_sym (p59538 a b)
theorem p59544 : (c9521 a b) * TCGen.eval a b TCGen.b = (c9724 a b) := tc_cong a b (p59543 a b) (p59529 a b) rfl
theorem p59545 : (c9724 a b) * TCGen.eval a b TCGen.B = (c9521 a b) := tc_inv a b (p59544 a b)
theorem p59546 : (c9224 a b) = (c9520 a b) := tc_sym (p59542 a b)
theorem p59547 : (c9224 a b) * TCGen.eval a b TCGen.a = (c9521 a b) := tc_cong a b (p59546 a b) (p52898 a b) rfl
theorem p59548 : (c9521 a b) * TCGen.eval a b TCGen.A = (c9224 a b) := tc_inv a b (p59547 a b)
theorem p59549 : (c9224 a b) = (c9520 a b) := tc_sym (p59542 a b)
theorem p59550 : (c9224 a b) * TCGen.eval a b TCGen.B = (c9519 a b) := tc_cong a b (p59549 a b) (p52897 a b) rfl
theorem p59551 : (c9519 a b) * TCGen.eval a b TCGen.b = (c9224 a b) := tc_inv a b (p59550 a b)
theorem p59552 : (c6834 a b) * TCGen.eval a b TCGen.B = (c10101 a b) := rfl
theorem p59553 : (c10101 a b) * TCGen.eval a b TCGen.b = (c6834 a b) := tc_inv a b (p59552 a b)
theorem p59554 : (c10101 a b) * TCGen.eval a b TCGen.a = (c9726 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c799 a b)) (p2347 a b)) (p44140 a b)) (p14899 a b)) (p28428 a b)) (p4370 a b)) (p51754 a b)) (p54349 a b)) (p36247 a b)) (p27286 a b)) (p27474 a b)) (p27476 a b)) (p59552 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c799 a b)) (p44133 a b)) (p54999 a b)) (p55004 a b)) rfl
theorem p59555 : (c9726 a b) * TCGen.eval a b TCGen.A = (c10101 a b) := tc_inv a b (p59554 a b)
theorem p59556 : (c9463 a b) * TCGen.eval a b TCGen.a = (c10102 a b) := rfl
theorem p59557 : (c10102 a b) * TCGen.eval a b TCGen.A = (c9463 a b) := tc_inv a b (p59556 a b)
theorem p59558 : (c10102 a b) * TCGen.eval a b TCGen.b = (c10103 a b) := rfl
theorem p59559 : (c10103 a b) * TCGen.eval a b TCGen.B = (c10102 a b) := tc_inv a b (p59558 a b)
theorem p59560 : (c10103 a b) * TCGen.eval a b TCGen.A = (c7807 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c799 a b)) (p2347 a b)) (p44140 a b)) (p44136 a b)) (p52245 a b)) (p59556 a b)) (p59558 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c799 a b)) (p13768 a b)) (p1881 a b)) (p21279 a b)) (p21313 a b)) (p7179 a b)) (p28870 a b)) (p24046 a b)) (p54168 a b)) (p37374 a b)) rfl
theorem p59561 : (c7807 a b) * TCGen.eval a b TCGen.a = (c10103 a b) := tc_inv a b (p59560 a b)
theorem p59562 : (c9692 a b) * TCGen.eval a b TCGen.a = (c10104 a b) := rfl
theorem p59563 : (c10104 a b) * TCGen.eval a b TCGen.A = (c9692 a b) := tc_inv a b (p59562 a b)
theorem p59565 : (c10104 a b) * TCGen.eval a b TCGen.a = (c4969 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c800 a b)) (p2349 a b)) (p20769 a b)) (p20771 a b)) (p44133 a b)) (p30448 a b)) (p54729 a b)) (p54672 a b)) (p54674 a b)) (p59562 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c800 a b)) (p44146 a b)) (p10622 a b)) (p19942 a b)) (p44149 a b)) (p51940 a b)) (p16989 a b)) rfl
theorem p59566 : (c4969 a b) * TCGen.eval a b TCGen.A = (c10104 a b) := tc_inv a b (p59565 a b)
theorem p59567 : (c2352 a b) * TCGen.eval a b TCGen.a = (c8463 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c800 a b)) (p2349 a b)) (p20769 a b)) (p50945 a b)) (p21883 a b)) (p21884 a b)) (p54888 a b)) (p21892 a b)) (p56448 a b)) (p56449 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c800 a b)) (p2349 a b)) (p2570 a b)) (p2568 a b)) (p2566 a b)) (p2565 a b)) (p43786 a b)) rfl
theorem p59568 : (c2352 a b) = (c9733 a b) := tc_col_i a b (p59567 a b) (p55146 a b) rfl
theorem p59569 : (c9733 a b) = (c2352 a b) := tc_sym (p59568 a b)
theorem p59570 : (c2352 a b) = (c9733 a b) := tc_sym (p59569 a b)
theorem p59571 : (c2352 a b) * TCGen.eval a b TCGen.a = (c8463 a b) := tc_cong a b (p59570 a b) (p55145 a b) rfl
theorem p59572 : (c8463 a b) * TCGen.eval a b TCGen.A = (c2352 a b) := tc_inv a b (p59571 a b)
theorem p59573 : (c2352 a b) = (c9733 a b) := tc_sym (p59569 a b)
theorem p59574 : (c2340 a b) = (c9734 a b) := tc_col a b (p59573 a b) (p21662 a b) (p55150 a b)
theorem p59575 : (c9734 a b) = (c2340 a b) := tc_sym (p59574 a b)
theorem p59579 : (c2340 a b) = (c9734 a b) := tc_sym (p59575 a b)
theorem p59580 : (c2341 a b) = (c9731 a b) := tc_col a b (p59579 a b) (p7538 a b) (p55148 a b)
theorem p59581 : (c9731 a b) = (c2341 a b) := tc_sym (p59580 a b)
theorem p59582 : (c2341 a b) = (c9731 a b) := tc_sym (p59581 a b)
theorem p59583 : (c2341 a b) * TCGen.eval a b TCGen.A = (c9673 a b) := tc_cong a b (p59582 a b) (p55140 a b) rfl
theorem p59584 : (c9673 a b) * TCGen.eval a b TCGen.a = (c2341 a b) := tc_inv a b (p59583 a b)
theorem p59585 : (c9248 a b) * TCGen.eval a b TCGen.b = (c10105 a b) := rfl
theorem p59586 : (c10105 a b) * TCGen.eval a b TCGen.B = (c9248 a b) := tc_inv a b (p59585 a b)
theorem p59587 : (c10105 a b) * TCGen.eval a b TCGen.b = (c10106 a b) := rfl
theorem p59588 : (c10106 a b) * TCGen.eval a b TCGen.B = (c10105 a b) := tc_inv a b (p59587 a b)
theorem p59589 : (c10106 a b) * TCGen.eval a b TCGen.a = (c9308 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c800 a b)) (p2349 a b)) (p20769 a b)) (p50945 a b)) (p48836 a b)) (p59125 a b)) (p50375 a b)) (p59585 a b)) (p59587 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c800 a b)) (p44146 a b)) (p10623 a b)) (p19964 a b)) (p10320 a b)) (p14859 a b)) (p14925 a b)) (p50752 a b)) rfl
theorem p59590 : (c9308 a b) * TCGen.eval a b TCGen.A = (c10106 a b) := tc_inv a b (p59589 a b)
theorem p59591 : (c9247 a b) * TCGen.eval a b TCGen.B = (c10106 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c800 a b)) (p2349 a b)) (p20769 a b)) (p20984 a b)) (p50854 a b)) (p59125 a b)) (p50375 a b)) (p50373 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c800 a b)) (p44140 a b)) (p19968 a b)) (p19964 a b)) (p10320 a b)) (p10318 a b)) (p35828 a b)) (p50752 a b)) (p59590 a b)) rfl
theorem p59592 : (c10106 a b) * TCGen.eval a b TCGen.b = (c9247 a b) := tc_inv a b (p59591 a b)
theorem p59593 : (c9190 a b) * TCGen.eval a b TCGen.a = (c8357 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c801 a b)) (p20769 a b)) (p50945 a b)) (p48836 a b)) (p59125 a b)) (p50376 a b)) (p49695 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c801 a b)) (p2570 a b)) (p44214 a b)) (p20976 a b)) (p44218 a b)) (p44079 a b)) rfl
theorem p59594 : (c8357 a b) * TCGen.eval a b TCGen.A = (c9190 a b) := tc_inv a b (p59593 a b)
theorem p59595 : (c9249 a b) * TCGen.eval a b TCGen.B = (c10107 a b) := rfl
theorem p59596 : (c10107 a b) * TCGen.eval a b TCGen.b = (c9249 a b) := tc_inv a b (p59595 a b)
theorem p59597 : (c10107 a b) * TCGen.eval a b TCGen.B = (c9190 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c801 a b)) (p20769 a b)) (p20984 a b)) (p50854 a b)) (p59125 a b)) (p59595 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c801 a b)) (p2351 a b)) (p2582 a b)) (p20976 a b)) (p43907 a b)) (p42920 a b)) (p59594 a b)) rfl
theorem p59598 : (c9190 a b) * TCGen.eval a b TCGen.b = (c10107 a b) := tc_inv a b (p59597 a b)
theorem p59599 : (c10102 a b) * TCGen.eval a b TCGen.a = (c10100 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c801 a b)) (p20769 a b)) (p20771 a b)) (p2347 a b)) (p44140 a b)) (p14899 a b)) (p36524 a b)) (p52951 a b)) (p52245 a b)) (p59556 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c801 a b)) (p2570 a b)) (p2568 a b)) (p2566 a b)) (p44230 a b)) (p55431 a b)) (p59531 a b)) rfl
theorem p59600 : (c10100 a b) * TCGen.eval a b TCGen.A = (c10102 a b) := tc_inv a b (p59599 a b)
theorem p59601 : (c9569 a b) * TCGen.eval a b TCGen.a = (c3083 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c801 a b)) (p20769 a b)) (p20771 a b)) (p44133 a b)) (p53841 a b)) (p5219 a b)) (p53795 a b)) (p16355 a b)) (p52901 a b)) (p53298 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c801 a b)) (p2570 a b)) (p44214 a b)) (p20976 a b)) (p49147 a b)) (p37219 a b)) (p38218 a b)) rfl
theorem p59602 : (c9569 a b) = (c3082 a b) := tc_col_i a b (p59601 a b) (p10087 a b) rfl
theorem p59603 : (c3082 a b) = (c9569 a b) := tc_sym (p59602 a b)
theorem p59604 : (c9569 a b) = (c3082 a b) := tc_sym (p59603 a b)
theorem p59605 : (c3082 a b) = (c9569 a b) := tc_sym (p59604 a b)
theorem p59606 : (c3082 a b) * TCGen.eval a b TCGen.A = (c9521 a b) := tc_cong a b (p59605 a b) (p53299 a b) rfl
theorem p59607 : (c9521 a b) * TCGen.eval a b TCGen.a = (c3082 a b) := tc_inv a b (p59606 a b)
theorem p59608 : (c3082 a b) = (c9569 a b) := tc_sym (p59604 a b)
theorem p59609 : (c3082 a b) * TCGen.eval a b TCGen.b = (c9570 a b) := tc_cong a b (p59608 a b) (p53300 a b) rfl
theorem p59610 : (c9570 a b) * TCGen.eval a b TCGen.B = (c3082 a b) := tc_inv a b (p59609 a b)
theorem p59611 : (c7790 a b) * TCGen.eval a b TCGen.b = (c10100 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c801 a b)) (p20769 a b)) (p50945 a b)) (p21883 a b)) (p7546 a b)) (p7986 a b)) (p48864 a b)) (p58526 a b)) (p54181 a b)) (p53327 a b)) (p37377 a b)) (p37321 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c801 a b)) (p2570 a b)) (p44225 a b)) (p55431 a b)) (p59531 a b)) rfl
theorem p59612 : (c10100 a b) * TCGen.eval a b TCGen.B = (c7790 a b) := tc_inv a b (p59611 a b)
theorem p59613 : (c8463 a b) * TCGen.eval a b TCGen.a = (c10108 a b) := rfl
theorem p59614 : (c10108 a b) * TCGen.eval a b TCGen.A = (c8463 a b) := tc_inv a b (p59613 a b)
theorem p59616 : (c9248 a b) * TCGen.eval a b TCGen.a = (c8910 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c802 a b)) (p2356 a b)) (p2269 a b)) (p2378 a b)) (p40874 a b)) (p50368 a b)) (p50377 a b)) (p50375 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c802 a b)) (p37899 a b)) (p57196 a b)) (p18155 a b)) (p57204 a b)) rfl
theorem p59617 : (c8910 a b) * TCGen.eval a b TCGen.A = (c9248 a b) := tc_inv a b (p59616 a b)
theorem p59618 : (c9396 a b) * TCGen.eval a b TCGen.a = (c10109 a b) := rfl
theorem p59619 : (c10109 a b) * TCGen.eval a b TCGen.A = (c9396 a b) := tc_inv a b (p59618 a b)
theorem p59620 : (c10109 a b) * TCGen.eval a b TCGen.b = (c10024 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c802 a b)) (p2356 a b)) (p2269 a b)) (p2372 a b)) (p2374 a b)) (p2376 a b)) (p3466 a b)) (p40846 a b)) (p40771 a b)) (p51593 a b)) (p59618 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c802 a b)) (p49570 a b)) (p7260 a b)) (p7247 a b)) (p7244 a b)) (p58557 a b)) rfl
theorem p59622 : (c10109 a b) * TCGen.eval a b TCGen.B = (c9653 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c802 a b)) (p2356 a b)) (p2269 a b)) (p2378 a b)) (p2380 a b)) (p2376 a b)) (p3466 a b)) (p3468 a b)) (p40957 a b)) (p51593 a b)) (p59618 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c802 a b)) (p37899 a b)) (p54964 a b)) (p7247 a b)) (p7244 a b)) (p54253 a b)) rfl
theorem p59623 : (c9653 a b) * TCGen.eval a b TCGen.b = (c10109 a b) := tc_inv a b (p59622 a b)
theorem p59624 : (c9923 a b) * TCGen.eval a b TCGen.a = (c10110 a b) := rfl
theorem p59625 : (c10110 a b) * TCGen.eval a b TCGen.A = (c9923 a b) := tc_inv a b (p59624 a b)
theorem p59626 : (c10110 a b) * TCGen.eval a b TCGen.b = (c7713 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c802 a b)) (p2356 a b)) (p2364 a b)) (p2283 a b)) (p50970 a b)) (p8688 a b)) (p55616 a b)) (p57758 a b)) (p57560 a b)) (p59624 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c802 a b)) (p49570 a b)) (p7104 a b)) (p7204 a b)) (p7210 a b)) (p12460 a b)) (p34123 a b)) rfl
theorem p59627 : (c7713 a b) * TCGen.eval a b TCGen.B = (c10110 a b) := tc_inv a b (p59626 a b)
theorem p59628 : (c8526 a b) * TCGen.eval a b TCGen.b = (c10111 a b) := rfl
theorem p59629 : (c10111 a b) * TCGen.eval a b TCGen.B = (c8526 a b) := tc_inv a b (p59628 a b)
theorem p59630 : (c10111 a b) * TCGen.eval a b TCGen.a = (c10112 a b) := rfl
theorem p59631 : (c10112 a b) * TCGen.eval a b TCGen.A = (c10111 a b) := tc_inv a b (p59630 a b)
theorem p59632 : (c10112 a b) * TCGen.eval a b TCGen.a = (c10107 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c803 a b)) (p34113 a b)) (p36257 a b)) (p9677 a b)) (p7137 a b)) (p39184 a b)) (p16946 a b)) (p47521 a b)) (p59628 a b)) (p59630 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c803 a b)) (p2373 a b)) (p2378 a b)) (p40869 a b)) (p40866 a b)) (p50377 a b)) (p59595 a b)) rfl
theorem p59633 : (c10107 a b) * TCGen.eval a b TCGen.A = (c10112 a b) := tc_inv a b (p59632 a b)
theorem p59634 : (c4954 a b) * TCGen.eval a b TCGen.B = (c10113 a b) := rfl
theorem p59635 : (c10113 a b) * TCGen.eval a b TCGen.b = (c4954 a b) := tc_inv a b (p59634 a b)
theorem p59636 : (c10113 a b) * TCGen.eval a b TCGen.B = (c10111 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c803 a b)) (p34113 a b)) (p36257 a b)) (p9678 a b)) (p9675 a b)) (p39184 a b)) (p16946 a b)) (p59634 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c803 a b)) (p2374 a b)) (p2381 a b)) (p40869 a b)) (p40866 a b)) (p49695 a b)) (p59598 a b)) (p59633 a b)) (p59631 a b)) rfl
theorem p59637 : (c10111 a b) * TCGen.eval a b TCGen.b = (c10113 a b) := tc_inv a b (p59636 a b)
theorem p59638 : (c2502 a b) * TCGen.eval a b TCGen.B = (c10114 a b) := rfl
theorem p59639 : (c10114 a b) * TCGen.eval a b TCGen.b = (c2502 a b) := tc_inv a b (p59638 a b)
theorem p59640 : (c10114 a b) * TCGen.eval a b TCGen.a = (c9189 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c804 a b)) (p2376 a b)) (p3466 a b)) (p3468 a b)) (p3470 a b)) (p55839 a b)) (p59638 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c804 a b)) (p2381 a b)) (p40869 a b)) (p40866 a b)) (p49695 a b)) (p49693 a b)) rfl
theorem p59642 : (c5732 a b) * TCGen.eval a b TCGen.a = (c8089 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c804 a b)) (p2376 a b)) (p3466 a b)) (p50054 a b)) (p48980 a b)) (p51656 a b)) (p54836 a b)) (p48983 a b)) (p48988 a b)) (p22940 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c804 a b)) (p2381 a b)) (p40869 a b)) (p40866 a b)) (p50369 a b)) (p40876 a b)) (p40878 a b)) rfl
theorem p59643 : (c8089 a b) * TCGen.eval a b TCGen.A = (c5732 a b) := tc_inv a b (p59642 a b)
theorem p59644 : (c4920 a b) * TCGen.eval a b TCGen.a = (c8726 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c804 a b)) (p2376 a b)) (p1473 a b)) (p4801 a b)) (p40854 a b)) (p51128 a b)) (p9468 a b)) (p24828 a b)) (p37312 a b)) (p16811 a b)) (p16813 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c804 a b)) (p2381 a b)) (p40869 a b)) (p21915 a b)) (p59099 a b)) (p59101 a b)) rfl
theorem p59645 : (c4920 a b) = (c10082 a b) := tc_col_i a b (p59644 a b) (p59191 a b) rfl
theorem p59646 : (c10082 a b) = (c4920 a b) := tc_sym (p59645 a b)
theorem p59647 : (c4920 a b) = (c10082 a b) := tc_sym (p59646 a b)
theorem p59648 : (c4920 a b) * TCGen.eval a b TCGen.a = (c8726 a b) := tc_cong a b (p59647 a b) (p59192 a b) rfl
theorem p59649 : (c8726 a b) * TCGen.eval a b TCGen.A = (c4920 a b) := tc_inv a b (p59648 a b)
theorem p59650 : (c8358 a b) * TCGen.eval a b TCGen.b = (c2502 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c805 a b)) (p40874 a b)) (p50368 a b)) (p49695 a b)) (p59593 a b)) (p42922 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c805 a b)) (p2380 a b)) (p36318 a b)) (p50055 a b)) (p3468 a b)) (p53196 a b)) (p8190 a b)) rfl
theorem p59651 : (c8358 a b) = (c10114 a b) := tc_col_i a b (p59650 a b) (p59638 a b) rfl
theorem p59652 : (c10114 a b) = (c8358 a b) := tc_sym (p59651 a b)
theorem p59653 : (c8358 a b) = (c10114 a b) := tc_sym (p59652 a b)
theorem p59654 : (c8358 a b) * TCGen.eval a b TCGen.a = (c9189 a b) := tc_cong a b (p59653 a b) (p59640 a b) rfl
theorem p59655 : (c9189 a b) * TCGen.eval a b TCGen.A = (c8358 a b) := tc_inv a b (p59654 a b)
theorem p59656 : (c8358 a b) = (c10114 a b) := tc_sym (p59652 a b)
theorem p59657 : (c8358 a b) * TCGen.eval a b TCGen.b = (c2502 a b) := tc_cong a b (p59656 a b) (p59639 a b) rfl
theorem p59658 : (c2502 a b) * TCGen.eval a b TCGen.B = (c8358 a b) := tc_inv a b (p59657 a b)
theorem p59659 : (c10045 a b) * TCGen.eval a b TCGen.b = (c10115 a b) := rfl
theorem p59660 : (c10115 a b) * TCGen.eval a b TCGen.B = (c10045 a b) := tc_inv a b (p59659 a b)
theorem p59661 : (c10115 a b) * TCGen.eval a b TCGen.a = (c8961 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c805 a b)) (p40874 a b)) (p40876 a b)) (p57248 a b)) (p58893 a b)) (p58895 a b)) (p59659 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c805 a b)) (p2380 a b)) (p2375 a b)) (p49521 a b)) (p47684 a b)) (p47793 a b)) rfl
theorem p59662 : (c8961 a b) * TCGen.eval a b TCGen.A = (c10115 a b) := tc_inv a b (p59661 a b)
theorem p59663 : (c9813 a b) * TCGen.eval a b TCGen.B = (c10115 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c805 a b)) (p40874 a b)) (p55869 a b)) (p24261 a b)) (p58893 a b)) (p58898 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c805 a b)) (p2379 a b)) (p2372 a b)) (p49521 a b)) (p47788 a b)) (p47790 a b)) (p59662 a b)) rfl
theorem p59664 : (c10115 a b) * TCGen.eval a b TCGen.b = (c9813 a b) := tc_inv a b (p59663 a b)
theorem p59665 : (c10107 a b) * TCGen.eval a b TCGen.a = (c10116 a b) := rfl
theorem p59666 : (c10116 a b) * TCGen.eval a b TCGen.A = (c10107 a b) := tc_inv a b (p59665 a b)
theorem p59667 : (c10116 a b) * TCGen.eval a b TCGen.a = (c10111 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c805 a b)) (p40874 a b)) (p50368 a b)) (p49695 a b)) (p59598 a b)) (p59665 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c805 a b)) (p2380 a b)) (p2375 a b)) (p49521 a b)) (p47631 a b)) (p9678 a b)) (p9675 a b)) (p7139 a b)) (p47524 a b)) (p59634 a b)) (p59636 a b)) rfl
theorem p59668 : (c10111 a b) * TCGen.eval a b TCGen.A = (c10116 a b) := tc_inv a b (p59667 a b)
theorem p59669 : (c9247 a b) * TCGen.eval a b TCGen.a = (c7511 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c805 a b)) (p40874 a b)) (p50368 a b)) (p50377 a b)) (p59126 a b)) (p59125 a b)) (p50375 a b)) (p50373 a b)) (p50371 a b)) (p50370 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c805 a b)) (p40874 a b)) (p40876 a b)) (p40878 a b)) (p59643 a b)) (p59642 a b)) (p40880 a b)) rfl
theorem p59670 : (c7511 a b) * TCGen.eval a b TCGen.A = (c9247 a b) := tc_inv a b (p59669 a b)
theorem p59671 : (c8089 a b) * TCGen.eval a b TCGen.B = (c7724 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c805 a b)) (p40874 a b)) (p40876 a b)) (p40878 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c805 a b)) (p2379 a b)) (p2271 a b)) (p2370 a b)) (p34092 a b)) (p38656 a b)) (p48387 a b)) (p8103 a b)) (p8101 a b)) (p12023 a b)) (p7640 a b)) (p28401 a b)) (p34453 a b)) rfl
theorem p59672 : (c7724 a b) * TCGen.eval a b TCGen.b = (c8089 a b) := tc_inv a b (p59671 a b)
theorem p59673 : (c9842 a b) * TCGen.eval a b TCGen.a = (c5369 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c813 a b)) (p2604 a b)) (p23293 a b)) (p55077 a b)) (p56500 a b)) (p56499 a b)) (p2797 a b)) (p57061 a b)) (p56530 a b)) (p56529 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c813 a b)) (p2604 a b)) (p54873 a b)) (p3483 a b)) (p8085 a b)) (p8084 a b)) (p53682 a b)) rfl
theorem p59674 : (c5369 a b) * TCGen.eval a b TCGen.A = (c9842 a b) := tc_inv a b (p59673 a b)
theorem p59675 : (c5368 a b) * TCGen.eval a b TCGen.b = (c8241 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c813 a b)) (p2604 a b)) (p54873 a b)) (p3483 a b)) (p53682 a b)) (p20627 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c813 a b)) (p55046 a b)) (p8691 a b)) (p56464 a b)) (p57313 a b)) (p14681 a b)) (p14683 a b)) (p24467 a b)) (p56978 a b)) (p57034 a b)) (p42232 a b)) rfl
theorem p59676 : (c8241 a b) * TCGen.eval a b TCGen.B = (c5368 a b) := tc_inv a b (p59675 a b)
theorem p59677 : (c1836 a b) * TCGen.eval a b TCGen.B = (c8360 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c813 a b)) (p2604 a b)) (p2602 a b)) (p37015 a b)) (p3485 a b)) (p49688 a b)) (p15918 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c813 a b)) (p2413 a b)) (p50970 a b)) (p8689 a b)) (p56461 a b)) (p10102 a b)) (p54403 a b)) (p27228 a b)) (p42926 a b)) (p42928 a b)) rfl
theorem p59678 : (c8360 a b) * TCGen.eval a b TCGen.b = (c1836 a b) := tc_inv a b (p59677 a b)
theorem p59679 : (c5325 a b) * TCGen.eval a b TCGen.a = (c10117 a b) := rfl
theorem p59680 : (c10117 a b) * TCGen.eval a b TCGen.A = (c5325 a b) := tc_inv a b (p59679 a b)
theorem p59681 : (c10117 a b) * TCGen.eval a b TCGen.b = (c10118 a b) := rfl
theorem p59683 : (c10118 a b) * TCGen.eval a b TCGen.b = (c10119 a b) := rfl
theorem p59685 : (c10119 a b) * TCGen.eval a b TCGen.a = (c2284 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c816 a b)) (p2416 a b)) (p49876 a b)) (p21259 a b)) (p14187 a b)) (p25290 a b)) (p14392 a b)) (p3183 a b)) (p15012 a b)) (p22902 a b)) (p59679 a b)) (p59681 a b)) (p59683 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c816 a b)) (p21290 a b)) (p54954 a b)) (p7244 a b)) rfl
theorem p59686 : (c2284 a b) * TCGen.eval a b TCGen.A = (c10119 a b) := tc_inv a b (p59685 a b)
theorem p59687 : (c9865 a b) * TCGen.eval a b TCGen.B = (c9729 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c816 a b)) (p2416 a b)) (p49876 a b)) (p14183 a b)) (p26891 a b)) (p26890 a b)) (p54943 a b)) (p27269 a b)) (p58220 a b)) (p58219 a b)) (p56752 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c816 a b)) (p2416 a b)) (p2418 a b)) (p55012 a b)) (p55010 a b)) (p55009 a b)) rfl
theorem p59688 : (c9729 a b) * TCGen.eval a b TCGen.b = (c9865 a b) := tc_inv a b (p59687 a b)
theorem p59689 : (c10117 a b) * TCGen.eval a b TCGen.B = (c10120 a b) := rfl
theorem p59690 : (c10120 a b) * TCGen.eval a b TCGen.b = (c10117 a b) := tc_inv a b (p59689 a b)
theorem p59691 : (c10120 a b) * TCGen.eval a b TCGen.B = (c10119 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c816 a b)) (p2416 a b)) (p49876 a b)) (p14183 a b)) (p14181 a b)) (p25290 a b)) (p14392 a b)) (p14341 a b)) (p14339 a b)) (p22902 a b)) (p59679 a b)) (p59689 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c816 a b)) (p49610 a b)) (p7242 a b)) (p7244 a b)) (p59686 a b)) rfl
theorem p59692 : (c10119 a b) * TCGen.eval a b TCGen.b = (c10120 a b) := tc_inv a b (p59691 a b)
theorem p59693 : (c6343 a b) * TCGen.eval a b TCGen.B = (c9324 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c816 a b)) (p2416 a b)) (p2418 a b)) (p49900 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c816 a b)) (p49610 a b)) (p6997 a b)) (p6651 a b)) (p7007 a b)) (p6482 a b)) (p7021 a b)) (p41190 a b)) (p44334 a b)) (p3123 a b)) (p32217 a b)) (p50979 a b)) (p50977 a b)) rfl
theorem p59694 : (c9324 a b) * TCGen.eval a b TCGen.b = (c6343 a b) := tc_inv a b (p59693 a b)
theorem p59695 : (c9865 a b) * TCGen.eval a b TCGen.a = (c10121 a b) := rfl
theorem p59696 : (c10121 a b) * TCGen.eval a b TCGen.A = (c9865 a b) := tc_inv a b (p59695 a b)
theorem p59697 : (c10121 a b) * TCGen.eval a b TCGen.b = (c10122 a b) := rfl
theorem p59699 : (c10122 a b) * TCGen.eval a b TCGen.A = (c10123 a b) := rfl
theorem p59701 : (c10123 a b) * TCGen.eval a b TCGen.b = (c8954 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c816 a b)) (p2416 a b)) (p2418 a b)) (p55012 a b)) (p59688 a b)) (p59695 a b)) (p59697 a b)) (p59699 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c816 a b)) (p21290 a b)) (p57968 a b)) (p56668 a b)) (p49954 a b)) (p42787 a b)) (p52598 a b)) (p52600 a b)) (p47711 a b)) rfl
theorem p59702 : (c8954 a b) * TCGen.eval a b TCGen.B = (c10123 a b) := tc_inv a b (p59701 a b)
theorem p59703 : (c9729 a b) * TCGen.eval a b TCGen.B = (c10066 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c816 a b)) (p2416 a b)) (p2418 a b)) (p55012 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c816 a b)) (p49610 a b)) (p7073 a b)) (p28857 a b)) (p53652 a b)) (p53654 a b)) (p25358 a b)) (p25360 a b)) (p13797 a b)) (p50994 a b)) (p53915 a b)) (p59005 a b)) (p59003 a b)) rfl
theorem p59704 : (c10066 a b) * TCGen.eval a b TCGen.b = (c9729 a b) := tc_inv a b (p59703 a b)
theorem p59705 : (c9324 a b) * TCGen.eval a b TCGen.B = (c10124 a b) := rfl
theorem p59707 : (c10124 a b) * TCGen.eval a b TCGen.B = (c6344 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c816 a b)) (p2416 a b)) (p21268 a b)) (p38281 a b)) (p2421 a b)) (p49900 a b)) (p59693 a b)) (p59705 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c816 a b)) (p49610 a b)) (p7242 a b)) (p54953 a b)) (p49930 a b)) (p50833 a b)) (p12346 a b)) (p31950 a b)) (p25126 a b)) rfl
theorem p59709 : (c8003 a b) * TCGen.eval a b TCGen.B = (c6343 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c817 a b)) (p49876 a b)) (p14184 a b)) (p21254 a b)) (p21290 a b)) (p57968 a b)) (p39771 a b)) (p49933 a b)) (p55116 a b)) (p55109 a b)) (p8881 a b)) (p39810 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c817 a b)) (p2418 a b)) (p55012 a b)) (p55010 a b)) (p54979 a b)) rfl
theorem p59710 : (c8003 a b) = (c6344 a b) := tc_col_i a b (p59709 a b) (p25123 a b) rfl
theorem p59711 : (c6344 a b) = (c8003 a b) := tc_sym (p59710 a b)
theorem p59712 : (c8003 a b) = (c6344 a b) := tc_sym (p59711 a b)
theorem p59713 : (c6344 a b) = (c8003 a b) := tc_sym (p59712 a b)
theorem p59714 : (c8007 a b) = (c2676 a b) := tc_col a b (p59713 a b) (p55118 a b) (p39811 a b)
theorem p59715 : (c2676 a b) = (c8007 a b) := tc_sym (p59714 a b)
theorem p59716 : (c8007 a b) = (c2676 a b) := tc_sym (p59715 a b)
theorem p59717 : (c2676 a b) = (c8007 a b) := tc_sym (p59716 a b)
theorem p59718 : (c2676 a b) * TCGen.eval a b TCGen.a = (c6344 a b) := tc_cong a b (p59717 a b) (p55119 a b) rfl
theorem p59719 : (c6344 a b) * TCGen.eval a b TCGen.A = (c2676 a b) := tc_inv a b (p59718 a b)
theorem p59720 : (c2676 a b) = (c8007 a b) := tc_sym (p59716 a b)
theorem p59721 : (c2638 a b) = (c8006 a b) := tc_col a b (p59720 a b) (p39735 a b) (p39822 a b)
theorem p59722 : (c8006 a b) = (c2638 a b) := tc_sym (p59721 a b)
theorem p59723 : (c2638 a b) = (c8006 a b) := tc_sym (p59722 a b)
theorem p59724 : (c9783 a b) = (c3081 a b) := tc_col a b (p59723 a b) (p55933 a b) (p39820 a b)
theorem p59725 : (c3081 a b) = (c9783 a b) := tc_sym (p59724 a b)
theorem p59726 : (c9783 a b) = (c3081 a b) := tc_sym (p59725 a b)
theorem p59727 : (c3081 a b) = (c9783 a b) := tc_sym (p59726 a b)
theorem p59728 : (c3081 a b) * TCGen.eval a b TCGen.a = (c2638 a b) := tc_cong a b (p59727 a b) (p55932 a b) rfl
theorem p59729 : (c2638 a b) * TCGen.eval a b TCGen.A = (c3081 a b) := tc_inv a b (p59728 a b)
theorem p59730 : (c3081 a b) = (c9783 a b) := tc_sym (p59726 a b)
theorem p59731 : (c1744 a b) = (c9782 a b) := tc_col a b (p59730 a b) (p31212 a b) (p55931 a b)
theorem p59732 : (c9782 a b) = (c1744 a b) := tc_sym (p59731 a b)
theorem p59733 : (c1744 a b) = (c9782 a b) := tc_sym (p59732 a b)
theorem p59734 : (c5776 a b) = (c9781 a b) := tc_col a b (p59733 a b) (p23162 a b) (p55929 a b)
theorem p59735 : (c9781 a b) = (c5776 a b) := tc_sym (p59734 a b)
theorem p59736 : (c5776 a b) = (c9781 a b) := tc_sym (p59735 a b)
theorem p59737 : (c5776 a b) * TCGen.eval a b TCGen.A = (c9780 a b) := tc_cong a b (p59736 a b) (p55927 a b) rfl
theorem p59738 : (c9780 a b) * TCGen.eval a b TCGen.a = (c5776 a b) := tc_inv a b (p59737 a b)
theorem p59739 : (c10069 a b) * TCGen.eval a b TCGen.b = (c9729 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c817 a b)) (p49876 a b)) (p21259 a b)) (p56428 a b)) (p4480 a b)) (p22207 a b)) (p22209 a b)) (p23233 a b)) (p50692 a b)) (p10985 a b)) (p54128 a b)) (p39596 a b)) (p59006 a b)) (p59008 a b)) (path_step a b (path_step a b (path_nil a b (c817 a b)) (p2418 a b)) (p55012 a b)) rfl
theorem p59740 : (c10069 a b) = (c10066 a b) := tc_col_i a b (p59739 a b) (p59703 a b) rfl
theorem p59741 : (c10066 a b) = (c10069 a b) := tc_sym (p59740 a b)
theorem p59742 : (c10069 a b) = (c10066 a b) := tc_sym (p59741 a b)
theorem p59743 : (c10066 a b) = (c10069 a b) := tc_sym (p59742 a b)
theorem p59744 : (c10067 a b) = (c10070 a b) := tc_col a b (p59743 a b) (p59002 a b) (p59010 a b)
theorem p59745 : (c10070 a b) = (c10067 a b) := tc_sym (p59744 a b)
theorem p59746 : (c10066 a b) = (c10069 a b) := tc_sym (p59742 a b)
theorem p59747 : (c10065 a b) = (c10068 a b) := tc_col a b (p59746 a b) (p59001 a b) (p59009 a b)
theorem p59748 : (c10068 a b) = (c10065 a b) := tc_sym (p59747 a b)
theorem p59749 : (c10067 a b) = (c10070 a b) := tc_sym (p59745 a b)
theorem p59750 : (c10067 a b) * TCGen.eval a b TCGen.B = (c6739 a b) := tc_cong a b (p59749 a b) (p59012 a b) rfl
theorem p59751 : (c6739 a b) * TCGen.eval a b TCGen.b = (c10067 a b) := tc_inv a b (p59750 a b)
theorem p59752 : (c10065 a b) = (c10068 a b) := tc_sym (p59748 a b)
theorem p59753 : (c10065 a b) * TCGen.eval a b TCGen.b = (c7967 a b) := tc_cong a b (p59752 a b) (p59007 a b) rfl
theorem p59754 : (c7967 a b) * TCGen.eval a b TCGen.B = (c10065 a b) := tc_inv a b (p59753 a b)
theorem p59755 : (c9866 a b) * TCGen.eval a b TCGen.b = (c10066 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c817 a b)) (p49876 a b)) (p21259 a b)) (p14187 a b)) (p14180 a b)) (p54943 a b)) (p26888 a b)) (p14439 a b)) (p27266 a b)) (p56752 a b)) (p56754 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c817 a b)) (p21268 a b)) (p38281 a b)) (p2421 a b)) (p55012 a b)) (p59703 a b)) rfl
theorem p59756 : (c10066 a b) * TCGen.eval a b TCGen.B = (c9866 a b) := tc_inv a b (p59755 a b)
theorem p59757 : (c8206 a b) * TCGen.eval a b TCGen.B = (c10125 a b) := rfl
theorem p59758 : (c10125 a b) * TCGen.eval a b TCGen.b = (c8206 a b) := tc_inv a b (p59757 a b)
theorem p59759 : (c10125 a b) * TCGen.eval a b TCGen.B = (c6085 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c817 a b)) (p49876 a b)) (p14183 a b)) (p14181 a b)) (p14186 a b)) (p56428 a b)) (p4480 a b)) (p4624 a b)) (p56772 a b)) (p4483 a b)) (p56777 a b)) (p59757 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c817 a b)) (p2418 a b)) (p2420 a b)) (p38280 a b)) (p38202 a b)) rfl
theorem p59760 : (c6085 a b) * TCGen.eval a b TCGen.b = (c10125 a b) := tc_inv a b (p59759 a b)
theorem p59761 : (c9326 a b) * TCGen.eval a b TCGen.a = (c5980 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c818 a b)) (p49900 a b)) (p59693 a b)) (p50976 a b)) (p50980 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c818 a b)) (p2420 a b)) (p49888 a b)) (p38163 a b)) rfl
theorem p59762 : (c9326 a b) = (c6322 a b) := tc_col_i a b (p59761 a b) (p25045 a b) rfl
theorem p59763 : (c6322 a b) = (c9326 a b) := tc_sym (p59762 a b)
theorem p59764 : (c9326 a b) = (c6322 a b) := tc_sym (p59763 a b)
theorem p59765 : (c6322 a b) = (c9326 a b) := tc_sym (p59764 a b)
theorem p59766 : (c7389 a b) = (c9325 a b) := tc_col a b (p59765 a b) (p32660 a b) (p50981 a b)
theorem p59767 : (c9325 a b) = (c7389 a b) := tc_sym (p59766 a b)
theorem p59768 : (c6322 a b) = (c9326 a b) := tc_sym (p59764 a b)
theorem p59769 : (c6322 a b) * TCGen.eval a b TCGen.B = (c7357 a b) := tc_cong a b (p59768 a b) (p50982 a b) rfl
theorem p59770 : (c7357 a b) * TCGen.eval a b TCGen.b = (c6322 a b) := tc_inv a b (p59769 a b)
theorem p59771 : (c7389 a b) = (c9325 a b) := tc_sym (p59767 a b)
theorem p59772 : (c7389 a b) * TCGen.eval a b TCGen.a = (c2250 a b) := tc_cong a b (p59771 a b) (p57422 a b) rfl
theorem p59773 : (c2250 a b) * TCGen.eval a b TCGen.A = (c7389 a b) := tc_inv a b (p59772 a b)
theorem p59774 : (c7389 a b) = (c9325 a b) := tc_sym (p59767 a b)
theorem p59775 : (c7388 a b) = (c9324 a b) := tc_col a b (p59774 a b) (p32658 a b) (p50977 a b)
theorem p59776 : (c9324 a b) = (c7388 a b) := tc_sym (p59775 a b)
theorem p59777 : (c7389 a b) = (c9325 a b) := tc_sym (p59767 a b)
theorem p59778 : (c7389 a b) * TCGen.eval a b TCGen.b = (c7358 a b) := tc_cong a b (p59777 a b) (p50978 a b) rfl
theorem p59779 : (c7358 a b) * TCGen.eval a b TCGen.B = (c7389 a b) := tc_inv a b (p59778 a b)
theorem p59780 : (c7388 a b) = (c9324 a b) := tc_sym (p59776 a b)
theorem p59781 : (c7388 a b) * TCGen.eval a b TCGen.A = (c2251 a b) := tc_cong a b (p59780 a b) (p50975 a b) rfl
theorem p59782 : (c2251 a b) * TCGen.eval a b TCGen.a = (c7388 a b) := tc_inv a b (p59781 a b)
theorem p59783 : (c7388 a b) = (c9324 a b) := tc_sym (p59776 a b)
theorem p59784 : (c7388 a b) * TCGen.eval a b TCGen.b = (c6343 a b) := tc_cong a b (p59783 a b) (p59694 a b) rfl
theorem p59785 : (c6343 a b) * TCGen.eval a b TCGen.B = (c7388 a b) := tc_inv a b (p59784 a b)
theorem p59786 : (c7388 a b) = (c9324 a b) := tc_sym (p59776 a b)
theorem p59787 : (c7387 a b) = (c10124 a b) := tc_col a b (p59786 a b) (p32656 a b) (p59705 a b)
theorem p59788 : (c10124 a b) = (c7387 a b) := tc_sym (p59787 a b)
theorem p59789 : (c7387 a b) = (c10124 a b) := tc_sym (p59788 a b)
theorem p59790 : (c7387 a b) * TCGen.eval a b TCGen.B = (c6344 a b) := tc_cong a b (p59789 a b) (p59707 a b) rfl
theorem p59791 : (c6344 a b) * TCGen.eval a b TCGen.b = (c7387 a b) := tc_inv a b (p59790 a b)
theorem p59792 : (c7387 a b) * TCGen.eval a b TCGen.a = (c10126 a b) := rfl
theorem p59793 : (c10126 a b) * TCGen.eval a b TCGen.A = (c7387 a b) := tc_inv a b (p59792 a b)
theorem p59794 : (c10126 a b) * TCGen.eval a b TCGen.b = (c9050 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c818 a b)) (p49900 a b)) (p25123 a b)) (p59791 a b)) (p59792 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c818 a b)) (p2419 a b)) (p21268 a b)) (p38202 a b)) (p58590 a b)) (p56777 a b)) (p57084 a b)) (p57086 a b)) rfl
theorem p59795 : (c9050 a b) * TCGen.eval a b TCGen.B = (c10126 a b) := tc_inv a b (p59794 a b)
theorem p59796 : (c10126 a b) * TCGen.eval a b TCGen.B = (c4351 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c818 a b)) (p49900 a b)) (p59785 a b)) (p32656 a b)) (p59792 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c818 a b)) (p2420 a b)) (p38280 a b)) (p38202 a b)) (p59760 a b)) (p59758 a b)) (p57084 a b)) (p14871 a b)) rfl
theorem p59798 : (c10121 a b) * TCGen.eval a b TCGen.a = (c9433 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c818 a b)) (p49900 a b)) (p54978 a b)) (p55009 a b)) (p59688 a b)) (p59695 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c818 a b)) (p2419 a b)) (p2417 a b)) (p21253 a b)) (p14185 a b)) (p14183 a b)) (p26891 a b)) (p6739 a b)) (p26878 a b)) (p27269 a b)) (p58220 a b)) rfl
theorem p59799 : (c10121 a b) = (c9432 a b) := tc_col_i a b (p59798 a b) (p52145 a b) rfl
theorem p59800 : (c9432 a b) = (c10121 a b) := tc_sym (p59799 a b)
theorem p59801 : (c10121 a b) = (c9432 a b) := tc_sym (p59800 a b)
theorem p59802 : (c9432 a b) = (c10121 a b) := tc_sym (p59801 a b)
theorem p59803 : (c9432 a b) * TCGen.eval a b TCGen.A = (c9865 a b) := tc_cong a b (p59802 a b) (p59696 a b) rfl
theorem p59804 : (c9865 a b) * TCGen.eval a b TCGen.a = (c9432 a b) := tc_inv a b (p59803 a b)
theorem p59805 : (c9432 a b) = (c10121 a b) := tc_sym (p59801 a b)
theorem p59806 : (c9518 a b) = (c10122 a b) := tc_col a b (p59805 a b) (p58083 a b) (p59697 a b)
theorem p59807 : (c10122 a b) = (c9518 a b) := tc_sym (p59806 a b)
theorem p59808 : (c9518 a b) = (c10122 a b) := tc_sym (p59807 a b)
theorem p59809 : (c9518 a b) * TCGen.eval a b TCGen.A = (c10123 a b) := tc_cong a b (p59808 a b) (p59699 a b) rfl
theorem p59810 : (c10123 a b) * TCGen.eval a b TCGen.a = (c9518 a b) := tc_inv a b (p59809 a b)
theorem p59811 : (c10067 a b) * TCGen.eval a b TCGen.a = (c10127 a b) := rfl
theorem p59812 : (c10127 a b) * TCGen.eval a b TCGen.A = (c10067 a b) := tc_inv a b (p59811 a b)
theorem p59813 : (c10127 a b) * TCGen.eval a b TCGen.a = (c10128 a b) := rfl
theorem p59814 : (c10128 a b) * TCGen.eval a b TCGen.A = (c10127 a b) := tc_inv a b (p59813 a b)
theorem p59815 : (c10128 a b) * TCGen.eval a b TCGen.B = (c10129 a b) := rfl
theorem p59816 : (c10129 a b) * TCGen.eval a b TCGen.b = (c10128 a b) := tc_inv a b (p59815 a b)
theorem p59817 : (c10129 a b) * TCGen.eval a b TCGen.a = (c10130 a b) := rfl
theorem p59818 : (c10130 a b) * TCGen.eval a b TCGen.A = (c10129 a b) := tc_inv a b (p59817 a b)
theorem p59819 : (c10130 a b) * TCGen.eval a b TCGen.a = (c10131 a b) := rfl
theorem p59820 : (c10131 a b) * TCGen.eval a b TCGen.A = (c10130 a b) := tc_inv a b (p59819 a b)
theorem p59821 : (c10131 a b) * TCGen.eval a b TCGen.a = (c9397 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c818 a b)) (p49900 a b)) (p54978 a b)) (p55009 a b)) (p59703 a b)) (p59002 a b)) (p59811 a b)) (p59813 a b)) (p59815 a b)) (p59817 a b)) (p59819 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c818 a b)) (p2420 a b)) (p49888 a b)) (p38250 a b)) (p2425 a b)) (p51600 a b)) rfl
theorem p59822 : (c9397 a b) * TCGen.eval a b TCGen.A = (c10131 a b) := tc_inv a b (p59821 a b)
theorem p59823 : (c4065 a b) * TCGen.eval a b TCGen.b = (c10132 a b) := rfl
theorem p59824 : (c10132 a b) * TCGen.eval a b TCGen.B = (c4065 a b) := tc_inv a b (p59823 a b)
theorem p59825 : (c10132 a b) * TCGen.eval a b TCGen.b = (c7754 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c818 a b)) (p49900 a b)) (p54978 a b)) (p54980 a b)) (p16355 a b)) (p13518 a b)) (p43295 a b)) (p59823 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c818 a b)) (p2419 a b)) (p21268 a b)) (p38202 a b)) (p49836 a b)) (p9558 a b)) (p40709 a b)) (p49847 a b)) (p49849 a b)) rfl
theorem p59826 : (c7754 a b) * TCGen.eval a b TCGen.B = (c10132 a b) := tc_inv a b (p59825 a b)
theorem p59827 : (c9397 a b) * TCGen.eval a b TCGen.a = (c9055 a b) := tc_ded a b [TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_nil a b (c819 a b)) (p2422 a b)) (p51600 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c819 a b)) (p2421 a b)) (p55012 a b)) (p59703 a b)) (p59001 a b)) (p58999 a b)) rfl
theorem p59828 : (c9055 a b) * TCGen.eval a b TCGen.A = (c9397 a b) := tc_inv a b (p59827 a b)
theorem p59829 : (c9178 a b) * TCGen.eval a b TCGen.B = (c6085 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c819 a b)) (p2422 a b)) (p49921 a b)) (p56408 a b)) (p56593 a b)) (p49644 a b)) (path_step a b (path_step a b (path_nil a b (c819 a b)) (p38280 a b)) (p38202 a b)) rfl
theorem p59830 : (c9178 a b) = (c10125 a b) := tc_col_i a b (p59829 a b) (p59760 a b) rfl
theorem p59831 : (c10125 a b) = (c9178 a b) := tc_sym (p59830 a b)
theorem p59832 : (c9178 a b) = (c10125 a b) := tc_sym (p59831 a b)
theorem p59833 : (c9178 a b) * TCGen.eval a b TCGen.b = (c8206 a b) := tc_cong a b (p59832 a b) (p59758 a b) rfl
theorem p59834 : (c8206 a b) * TCGen.eval a b TCGen.B = (c9178 a b) := tc_inv a b (p59833 a b)
theorem p59835 : (c9178 a b) = (c10125 a b) := tc_sym (p59831 a b)
theorem p59836 : (c9178 a b) * TCGen.eval a b TCGen.B = (c6085 a b) := tc_cong a b (p59835 a b) (p59759 a b) rfl
theorem p59837 : (c6085 a b) * TCGen.eval a b TCGen.b = (c9178 a b) := tc_inv a b (p59836 a b)
theorem p59838 : (c6323 a b) * TCGen.eval a b TCGen.a = (c10133 a b) := rfl
theorem p59840 : (c10133 a b) * TCGen.eval a b TCGen.a = (c6322 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c819 a b)) (p2422 a b)) (p2424 a b)) (p38249 a b)) (p38163 a b)) (p25067 a b)) (p59838 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c819 a b)) (p2421 a b)) (p55012 a b)) (p55010 a b)) (p54979 a b)) (p59785 a b)) (p59781 a b)) (p7130 a b)) (p59773 a b)) (p32659 a b)) rfl
theorem p59842 : (c6223 a b) * TCGen.eval a b TCGen.A = (c10134 a b) := rfl
theorem p59843 : (c10134 a b) * TCGen.eval a b TCGen.a = (c6223 a b) := tc_inv a b (p59842 a b)
theorem p59845 : (c8101 a b) * TCGen.eval a b TCGen.a = (c9397 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c819 a b)) (p2422 a b)) (p2424 a b)) (p38258 a b)) (p2535 a b)) (p2534 a b)) (p20839 a b)) (p9399 a b)) (p9397 a b)) (p9396 a b)) (p9653 a b)) (p45862 a b)) (p40997 a b)) (p40996 a b)) (path_step a b (path_step a b (path_nil a b (c819 a b)) (p2422 a b)) (p51600 a b)) rfl
theorem p59846 : (c8101 a b) = (c10131 a b) := tc_col_i a b (p59845 a b) (p59822 a b) rfl
theorem p59847 : (c10131 a b) = (c8101 a b) := tc_sym (p59846 a b)
theorem p59848 : (c8101 a b) = (c10131 a b) := tc_sym (p59847 a b)
theorem p59849 : (c8101 a b) * TCGen.eval a b TCGen.a = (c9397 a b) := tc_cong a b (p59848 a b) (p59821 a b) rfl
theorem p59850 : (c9397 a b) * TCGen.eval a b TCGen.A = (c8101 a b) := tc_inv a b (p59849 a b)
theorem p59851 : (c8101 a b) = (c10131 a b) := tc_sym (p59847 a b)
theorem p59852 : (c8100 a b) = (c10130 a b) := tc_col a b (p59851 a b) (p40997 a b) (p59820 a b)
theorem p59853 : (c10130 a b) = (c8100 a b) := tc_sym (p59852 a b)
theorem p59854 : (c8100 a b) = (c10130 a b) := tc_sym (p59853 a b)
theorem p59855 : (c9055 a b) = (c10129 a b) := tc_col a b (p59854 a b) (p48375 a b) (p59818 a b)
theorem p59856 : (c10129 a b) = (c9055 a b) := tc_sym (p59855 a b)
theorem p59857 : (c9055 a b) = (c10129 a b) := tc_sym (p59856 a b)
theorem p59858 : (c10065 a b) = (c10128 a b) := tc_col a b (p59857 a b) (p58998 a b) (p59816 a b)
theorem p59859 : (c10128 a b) = (c10065 a b) := tc_sym (p59858 a b)
theorem p59860 : (c10065 a b) = (c10128 a b) := tc_sym (p59859 a b)
theorem p59861 : (c10065 a b) * TCGen.eval a b TCGen.A = (c10127 a b) := tc_cong a b (p59860 a b) (p59814 a b) rfl
theorem p59862 : (c10127 a b) * TCGen.eval a b TCGen.a = (c10065 a b) := tc_inv a b (p59861 a b)
theorem p59863 : (c7883 a b) * TCGen.eval a b TCGen.a = (c10135 a b) := rfl
theorem p59864 : (c10135 a b) * TCGen.eval a b TCGen.A = (c7883 a b) := tc_inv a b (p59863 a b)
theorem p59866 : (c10133 a b) * TCGen.eval a b TCGen.b = (c10136 a b) := rfl
theorem p59868 : (c10136 a b) * TCGen.eval a b TCGen.a = (c10137 a b) := rfl
theorem p59869 : (c10137 a b) * TCGen.eval a b TCGen.A = (c10136 a b) := tc_inv a b (p59868 a b)
theorem p59870 : (c10137 a b) * TCGen.eval a b TCGen.a = (c10138 a b) := rfl
theorem p59871 : (c10138 a b) * TCGen.eval a b TCGen.A = (c10137 a b) := tc_inv a b (p59870 a b)
theorem p59872 : (c10138 a b) * TCGen.eval a b TCGen.b = (c10134 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c820 a b)) (p2424 a b)) (p38249 a b)) (p38163 a b)) (p25067 a b)) (p59838 a b)) (p59866 a b)) (p59868 a b)) (p59870 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c820 a b)) (p49921 a b)) (p24697 a b)) (p59842 a b)) rfl
theorem p59873 : (c10134 a b) * TCGen.eval a b TCGen.B = (c10138 a b) := tc_inv a b (p59872 a b)
theorem p59874 : (c10135 a b) * TCGen.eval a b TCGen.a = (c6223 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c820 a b)) (p2424 a b)) (p38249 a b)) (p49889 a b)) (p38280 a b)) (p49855 a b)) (p49824 a b)) (p49837 a b)) (p59837 a b)) (p49646 a b)) (p56601 a b)) (p56598 a b)) (p56592 a b)) (p59863 a b)) (path_step a b (path_step a b (path_nil a b (c820 a b)) (p49921 a b)) (p24697 a b)) rfl
theorem p59875 : (c10135 a b) = (c10134 a b) := tc_col_i a b (p59874 a b) (p59842 a b) rfl
theorem p59876 : (c10134 a b) = (c10135 a b) := tc_sym (p59875 a b)
theorem p59877 : (c10135 a b) = (c10134 a b) := tc_sym (p59876 a b)
theorem p59878 : (c10134 a b) = (c10135 a b) := tc_sym (p59877 a b)
theorem p59879 : (c10134 a b) * TCGen.eval a b TCGen.A = (c7883 a b) := tc_cong a b (p59878 a b) (p59864 a b) rfl
theorem p59880 : (c7883 a b) * TCGen.eval a b TCGen.a = (c10134 a b) := tc_inv a b (p59879 a b)
theorem p59881 : (c6324 a b) * TCGen.eval a b TCGen.A = (c2883 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c820 a b)) (p2424 a b)) (p38249 a b)) (p38163 a b)) (p25045 a b)) (p25046 a b)) (p25067 a b)) (p25069 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c820 a b)) (p2424 a b)) (p38258 a b)) (p2535 a b)) (p2533 a b)) (p2532 a b)) (p9328 a b)) (p20894 a b)) (p36341 a b)) rfl
theorem p59882 : (c6324 a b) = (c2898 a b) := tc_col_i a b (p59881 a b) (p36340 a b) rfl
theorem p59883 : (c2898 a b) = (c6324 a b) := tc_sym (p59882 a b)
theorem p59884 : (c6324 a b) = (c2898 a b) := tc_sym (p59883 a b)
theorem p59885 : (c2898 a b) = (c6324 a b) := tc_sym (p59884 a b)
theorem p59886 : (c6792 a b) = (c6325 a b) := tc_col a b (p59885 a b) (p36312 a b) (p25071 a b)
theorem p59887 : (c6325 a b) = (c6792 a b) := tc_sym (p59886 a b)
theorem p59888 : (c6792 a b) = (c6325 a b) := tc_sym (p59887 a b)
theorem p59889 : (c2898 a b) = (c6324 a b) := tc_sym (p59884 a b)
theorem p59890 : (c2925 a b) = (c6323 a b) := tc_col a b (p59889 a b) (p20896 a b) (p25070 a b)
theorem p59891 : (c6323 a b) = (c2925 a b) := tc_sym (p59890 a b)
theorem p59892 : (c6325 a b) = (c6792 a b) := tc_sym (p59888 a b)
theorem p59893 : (c6325 a b) * TCGen.eval a b TCGen.A = (c6793 a b) := tc_cong a b (p59892 a b) (p27354 a b) rfl
theorem p59894 : (c6793 a b) * TCGen.eval a b TCGen.a = (c6325 a b) := tc_inv a b (p59893 a b)
theorem p59895 : (c6325 a b) = (c6792 a b) := tc_sym (p59888 a b)
theorem p59896 : (c6326 a b) = (c9630 a b) := tc_col a b (p59895 a b) (p40417 a b) (p54084 a b)
theorem p59897 : (c9630 a b) = (c6326 a b) := tc_sym (p59896 a b)
theorem p59898 : (c6325 a b) = (c6792 a b) := tc_sym (p59888 a b)
theorem p59899 : (c6325 a b) * TCGen.eval a b TCGen.B = (c2898 a b) := tc_cong a b (p59898 a b) (p36313 a b) rfl
theorem p59900 : (c2898 a b) * TCGen.eval a b TCGen.b = (c6325 a b) := tc_inv a b (p59899 a b)
theorem p59901 : (c2925 a b) = (c6323 a b) := tc_sym (p59891 a b)
theorem p59902 : (c2924 a b) = (c10133 a b) := tc_col a b (p59901 a b) (p9608 a b) (p59838 a b)
theorem p59903 : (c10133 a b) = (c2924 a b) := tc_sym (p59902 a b)
theorem p59904 : (c2925 a b) = (c6323 a b) := tc_sym (p59891 a b)
theorem p59905 : (c2925 a b) * TCGen.eval a b TCGen.A = (c5980 a b) := tc_cong a b (p59904 a b) (p25068 a b) rfl
theorem p59906 : (c5980 a b) * TCGen.eval a b TCGen.a = (c2925 a b) := tc_inv a b (p59905 a b)
theorem p59907 : (c2925 a b) * TCGen.eval a b TCGen.B = (c6326 a b) := tc_cong a b rfl (p54079 a b) (p59897 a b)
theorem p59908 : (c6326 a b) * TCGen.eval a b TCGen.b = (c2925 a b) := tc_inv a b (p59907 a b)
theorem p59909 : (c6326 a b) = (c9630 a b) := tc_sym (p59897 a b)
theorem p59910 : (c6326 a b) * TCGen.eval a b TCGen.a = (c9637 a b) := tc_cong a b (p59909 a b) (p54157 a b) rfl
theorem p59911 : (c9637 a b) * TCGen.eval a b TCGen.A = (c6326 a b) := tc_inv a b (p59910 a b)
theorem p59912 : (c6326 a b) = (c9630 a b) := tc_sym (p59897 a b)
theorem p59913 : (c6326 a b) * TCGen.eval a b TCGen.A = (c9629 a b) := tc_cong a b (p59912 a b) (p54077 a b) rfl
theorem p59914 : (c9629 a b) * TCGen.eval a b TCGen.a = (c6326 a b) := tc_inv a b (p59913 a b)
theorem p59915 : (c2925 a b) * TCGen.eval a b TCGen.B = (c6326 a b) := tc_inv a b (p59908 a b)
theorem p59916 : (c2924 a b) = (c10133 a b) := tc_sym (p59903 a b)
theorem p59917 : (c2924 a b) * TCGen.eval a b TCGen.a = (c6322 a b) := tc_cong a b (p59916 a b) (p59840 a b) rfl
theorem p59918 : (c6322 a b) * TCGen.eval a b TCGen.A = (c2924 a b) := tc_inv a b (p59917 a b)
theorem p59919 : (c2924 a b) = (c10133 a b) := tc_sym (p59903 a b)
theorem p59920 : (c2924 a b) * TCGen.eval a b TCGen.b = (c10136 a b) := tc_cong a b (p59919 a b) (p59866 a b) rfl
theorem p59921 : (c10136 a b) * TCGen.eval a b TCGen.B = (c2924 a b) := tc_inv a b (p59920 a b)
theorem p59922 : (c9947 a b) * TCGen.eval a b TCGen.b = (c5364 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c820 a b)) (p2424 a b)) (p38249 a b)) (p38163 a b)) (p25059 a b)) (p29352 a b)) (p14384 a b)) (p29366 a b)) (p59299 a b)) (p59289 a b)) (p59305 a b)) (p59307 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c820 a b)) (p49921 a b)) (p51596 a b)) (p51594 a b)) (p20617 a b)) rfl
theorem p59923 : (c9947 a b) = (c5363 a b) := tc_col_i a b (p59922 a b) (p20615 a b) rfl
theorem p59924 : (c5363 a b) = (c9947 a b) := tc_sym (p59923 a b)
theorem p59925 : (c9947 a b) = (c5363 a b) := tc_sym (p59924 a b)
theorem p59926 : (c5363 a b) = (c9947 a b) := tc_sym (p59925 a b)
theorem p59927 : (c7989 a b) = (c9948 a b) := tc_col a b (p59926 a b) (p57448 a b) (p57953 a b)
theorem p59928 : (c9948 a b) = (c7989 a b) := tc_sym (p59927 a b)
theorem p59929 : (c5363 a b) = (c9947 a b) := tc_sym (p59925 a b)
theorem p59930 : (c5918 a b) = (c4550 a b) := tc_col a b (p59929 a b) (p35063 a b) (p59308 a b)
theorem p59931 : (c4550 a b) = (c5918 a b) := tc_sym (p59930 a b)
theorem p59932 : (c5918 a b) = (c4550 a b) := tc_sym (p59931 a b)
theorem p59933 : (c7989 a b) = (c9948 a b) := tc_sym (p59928 a b)
theorem p59934 : (c9358 a b) = (c9949 a b) := tc_col a b (p59933 a b) (p54485 a b) (p57955 a b)
theorem p59935 : (c9949 a b) = (c9358 a b) := tc_sym (p59934 a b)
theorem p59936 : (c4550 a b) = (c5918 a b) := tc_sym (p59932 a b)
theorem p59937 : (c4551 a b) = (c9811 a b) := tc_col a b (p59936 a b) (p15493 a b) (p56343 a b)
theorem p59938 : (c9811 a b) = (c4551 a b) := tc_sym (p59937 a b)
theorem p59939 : (c4550 a b) = (c5918 a b) := tc_sym (p59932 a b)
theorem p59940 : (c6928 a b) = (c5917 a b) := tc_col a b (p59939 a b) (p59304 a b) (p23719 a b)
theorem p59941 : (c5917 a b) = (c6928 a b) := tc_sym (p59940 a b)
theorem p59942 : (c6928 a b) = (c5917 a b) := tc_sym (p59941 a b)
theorem p59943 : (c4550 a b) = (c5918 a b) := tc_sym (p59932 a b)
theorem p59944 : (c4550 a b) * TCGen.eval a b TCGen.b = (c5363 a b) := tc_cong a b (p59943 a b) (p35064 a b) rfl
theorem p59945 : (c5363 a b) * TCGen.eval a b TCGen.B = (c4550 a b) := tc_inv a b (p59944 a b)
theorem p59946 : (c4550 a b) = (c5918 a b) := tc_sym (p59932 a b)
theorem p59947 : (c4549 a b) = (c9435 a b) := tc_col a b (p59946 a b) (p15492 a b) (p54727 a b)
theorem p59948 : (c9435 a b) = (c4549 a b) := tc_sym (p59947 a b)
theorem p59949 : (c9358 a b) = (c9949 a b) := tc_sym (p59935 a b)
theorem p59950 : (c10022 a b) = (c9942 a b) := tc_col a b (p59949 a b) (p58550 a b) (p57957 a b)
theorem p59951 : (c9942 a b) = (c10022 a b) := tc_sym (p59950 a b)
theorem p59952 : (c10022 a b) = (c9942 a b) := tc_sym (p59951 a b)
theorem p59953 : (c4551 a b) = (c9811 a b) := tc_sym (p59938 a b)
theorem p59954 : (c5879 a b) = (c7015 a b) := tc_col a b (p59953 a b) (p35060 a b) (p59309 a b)
theorem p59955 : (c7015 a b) = (c5879 a b) := tc_sym (p59954 a b)
theorem p59956 : (c4551 a b) = (c9811 a b) := tc_sym (p59938 a b)
theorem p59957 : (c8585 a b) = (c8591 a b) := tc_col a b (p59956 a b) (p57004 a b) (p56345 a b)
theorem p59958 : (c8591 a b) = (c8585 a b) := tc_sym (p59957 a b)
theorem p59959 : (c5917 a b) = (c6928 a b) := tc_sym (p59942 a b)
theorem p59960 : (c5917 a b) * TCGen.eval a b TCGen.a = (c4550 a b) := tc_cong a b (p59959 a b) (p59305 a b) rfl
theorem p59961 : (c4550 a b) * TCGen.eval a b TCGen.A = (c5917 a b) := tc_inv a b (p59960 a b)
theorem p59962 : (c5917 a b) * TCGen.eval a b TCGen.A = (c5879 a b) := tc_cong a b rfl (p38879 a b) (p59955 a b)
theorem p59963 : (c5879 a b) * TCGen.eval a b TCGen.a = (c5917 a b) := tc_inv a b (p59962 a b)
theorem p59964 : (c5917 a b) = (c6928 a b) := tc_sym (p59942 a b)
theorem p59965 : (c5917 a b) * TCGen.eval a b TCGen.b = (c5666 a b) := tc_cong a b (p59964 a b) (p38791 a b) rfl
theorem p59966 : (c5666 a b) * TCGen.eval a b TCGen.B = (c5917 a b) := tc_inv a b (p59965 a b)
theorem p59967 : (c5917 a b) = (c6928 a b) := tc_sym (p59942 a b)
theorem p59968 : (c5916 a b) = (c7019 a b) := tc_col a b (p59967 a b) (p23717 a b) (p28006 a b)
theorem p59969 : (c7019 a b) = (c5916 a b) := tc_sym (p59968 a b)
theorem p59970 : (c4549 a b) = (c9435 a b) := tc_sym (p59948 a b)
theorem p59971 : (c4549 a b) * TCGen.eval a b TCGen.a = (c9436 a b) := tc_cong a b (p59970 a b) (p52152 a b) rfl
theorem p59972 : (c9436 a b) * TCGen.eval a b TCGen.A = (c4549 a b) := tc_inv a b (p59971 a b)
theorem p59973 : (c4549 a b) = (c9435 a b) := tc_sym (p59948 a b)
theorem p59974 : (c4549 a b) * TCGen.eval a b TCGen.B = (c5364 a b) := tc_cong a b (p59973 a b) (p52151 a b) rfl
theorem p59975 : (c5364 a b) * TCGen.eval a b TCGen.b = (c4549 a b) := tc_inv a b (p59974 a b)
theorem p59976 : (c9942 a b) = (c10022 a b) := tc_sym (p59952 a b)
theorem p59977 : (c9942 a b) * TCGen.eval a b TCGen.A = (c9358 a b) := tc_cong a b (p59976 a b) (p58551 a b) rfl
theorem p59978 : (c9358 a b) * TCGen.eval a b TCGen.a = (c9942 a b) := tc_inv a b (p59977 a b)
theorem p59979 : (c9942 a b) = (c10022 a b) := tc_sym (p59952 a b)
theorem p59980 : (c9941 a b) = (c10023 a b) := tc_col a b (p59979 a b) (p57851 a b) (p58552 a b)
theorem p59981 : (c10023 a b) = (c9941 a b) := tc_sym (p59980 a b)
theorem p59982 : (c5917 a b) * TCGen.eval a b TCGen.A = (c5879 a b) := tc_inv a b (p59963 a b)
theorem p59983 : (c5879 a b) = (c7015 a b) := tc_sym (p59955 a b)
theorem p59984 : (c5880 a b) = (c7014 a b) := tc_col a b (p59983 a b) (p23486 a b) (p27996 a b)
theorem p59985 : (c7014 a b) = (c5880 a b) := tc_sym (p59984 a b)
theorem p59986 : (c8585 a b) = (c8591 a b) := tc_sym (p59958 a b)
theorem p59987 : (c8586 a b) = (c4811 a b) := tc_col a b (p59986 a b) (p44960 a b) (p55585 a b)
theorem p59988 : (c4811 a b) = (c8586 a b) := tc_sym (p59987 a b)
theorem p59989 : (c8586 a b) = (c4811 a b) := tc_sym (p59988 a b)
theorem p59990 : (c8585 a b) = (c8591 a b) := tc_sym (p59958 a b)
theorem p59991 : (c9456 a b) = (c9454 a b) := tc_col a b (p59990 a b) (p57000 a b) (p57009 a b)
theorem p59992 : (c9454 a b) = (c9456 a b) := tc_sym (p59991 a b)
theorem p59993 : (c9456 a b) = (c9454 a b) := tc_sym (p59992 a b)
theorem p59994 : (c8585 a b) = (c8591 a b) := tc_sym (p59958 a b)
theorem p59995 : (c8585 a b) * TCGen.eval a b TCGen.b = (c5325 a b) := tc_cong a b (p59994 a b) (p57012 a b) rfl
theorem p59996 : (c5325 a b) * TCGen.eval a b TCGen.B = (c8585 a b) := tc_inv a b (p59995 a b)
theorem p59997 : (c5916 a b) = (c7019 a b) := tc_sym (p59969 a b)
theorem p59998 : (c7027 a b) = (c7025 a b) := tc_col a b (p59997 a b) (p38853 a b) (p28103 a b)
theorem p59999 : (c7025 a b) = (c7027 a b) := tc_sym (p59998 a b)
theorem p60000 : (c7027 a b) = (c7025 a b) := tc_sym (p59999 a b)
theorem p60001 : (c9941 a b) = (c10023 a b) := tc_sym (p59981 a b)
theorem p60002 : (c9941 a b) * TCGen.eval a b TCGen.a = (c10024 a b) := tc_cong a b (p60001 a b) (p58554 a b) rfl
theorem p60003 : (c10024 a b) * TCGen.eval a b TCGen.A = (c9941 a b) := tc_inv a b (p60002 a b)
theorem p60004 : (c5880 a b) = (c7014 a b) := tc_sym (p59985 a b)
theorem p60005 : (c5880 a b) * TCGen.eval a b TCGen.b = (c4200 a b) := tc_cong a b (p60004 a b) (p38414 a b) rfl
theorem p60006 : (c4200 a b) * TCGen.eval a b TCGen.B = (c5880 a b) := tc_inv a b (p60005 a b)
theorem p60007 : (c4811 a b) = (c8586 a b) := tc_sym (p59989 a b)
theorem p60008 : (c4812 a b) = (c8587 a b) := tc_col a b (p60007 a b) (p16502 a b) (p44962 a b)
theorem p60009 : (c8587 a b) = (c4812 a b) := tc_sym (p60008 a b)
theorem p60010 : (c4811 a b) = (c8586 a b) := tc_sym (p59989 a b)
theorem p60011 : (c4811 a b) * TCGen.eval a b TCGen.A = (c8585 a b) := tc_cong a b (p60010 a b) (p44961 a b) rfl
theorem p60012 : (c8585 a b) * TCGen.eval a b TCGen.a = (c4811 a b) := tc_inv a b (p60011 a b)
theorem p60013 : (c9454 a b) = (c9456 a b) := tc_sym (p59993 a b)
theorem p60014 : (c9454 a b) * TCGen.eval a b TCGen.a = (c8585 a b) := tc_cong a b (p60013 a b) (p57001 a b) rfl
theorem p60015 : (c8585 a b) * TCGen.eval a b TCGen.A = (c9454 a b) := tc_inv a b (p60014 a b)
theorem p60016 : (c9454 a b) = (c9456 a b) := tc_sym (p59993 a b)
theorem p60017 : (c9908 a b) = (c10008 a b) := tc_col a b (p60016 a b) (p57443 a b) (p58452 a b)
theorem p60018 : (c10008 a b) = (c9908 a b) := tc_sym (p60017 a b)
theorem p60019 : (c7025 a b) = (c7027 a b) := tc_sym (p60000 a b)
theorem p60020 : (c7025 a b) * TCGen.eval a b TCGen.a = (c5916 a b) := tc_cong a b (p60019 a b) (p38854 a b) rfl
theorem p60021 : (c5916 a b) * TCGen.eval a b TCGen.A = (c7025 a b) := tc_inv a b (p60020 a b)
theorem p60022 : (c7025 a b) = (c7027 a b) := tc_sym (p60000 a b)
theorem p60023 : (c7025 a b) * TCGen.eval a b TCGen.b = (c5638 a b) := tc_cong a b (p60022 a b) (p29539 a b) rfl
theorem p60024 : (c5638 a b) * TCGen.eval a b TCGen.B = (c7025 a b) := tc_inv a b (p60023 a b)
theorem p60025 : (c4812 a b) = (c8587 a b) := tc_sym (p60009 a b)
theorem p60026 : (c4813 a b) = (c8588 a b) := tc_col a b (p60025 a b) (p16504 a b) (p44964 a b)
theorem p60027 : (c8588 a b) = (c4813 a b) := tc_sym (p60026 a b)
theorem p60028 : (c9908 a b) = (c10008 a b) := tc_sym (p60018 a b)
theorem p60029 : (c10009 a b) = (c10010 a b) := tc_col a b (p60028 a b) (p58461 a b) (p58465 a b)
theorem p60030 : (c10010 a b) = (c10009 a b) := tc_sym (p60029 a b)
theorem p60031 : (c9908 a b) = (c10008 a b) := tc_sym (p60018 a b)
theorem p60032 : (c9908 a b) * TCGen.eval a b TCGen.B = (c2492 a b) := tc_cong a b (p60031 a b) (p58454 a b) rfl
theorem p60033 : (c2492 a b) * TCGen.eval a b TCGen.b = (c9908 a b) := tc_inv a b (p60032 a b)
theorem p60034 : (c4813 a b) = (c8588 a b) := tc_sym (p60027 a b)
theorem p60035 : (c4813 a b) * TCGen.eval a b TCGen.a = (c7303 a b) := tc_cong a b (p60034 a b) (p55560 a b) rfl
theorem p60036 : (c7303 a b) * TCGen.eval a b TCGen.A = (c4813 a b) := tc_inv a b (p60035 a b)
theorem p60037 : (c4813 a b) = (c8588 a b) := tc_sym (p60027 a b)
theorem p60038 : (c4814 a b) = (c9244 a b) := tc_col a b (p60037 a b) (p16506 a b) (p55563 a b)
theorem p60039 : (c9244 a b) = (c4814 a b) := tc_sym (p60038 a b)
theorem p60040 : (c4813 a b) = (c8588 a b) := tc_sym (p60027 a b)
theorem p60041 : (c4813 a b) * TCGen.eval a b TCGen.b = (c7180 a b) := tc_cong a b (p60040 a b) (p55566 a b) rfl
theorem p60042 : (c7180 a b) * TCGen.eval a b TCGen.B = (c4813 a b) := tc_inv a b (p60041 a b)
theorem p60043 : (c10009 a b) = (c10010 a b) := tc_sym (p60030 a b)
theorem p60044 : (c10009 a b) * TCGen.eval a b TCGen.b = (c8470 a b) := tc_cong a b (p60043 a b) (p58463 a b) rfl
theorem p60045 : (c8470 a b) * TCGen.eval a b TCGen.B = (c10009 a b) := tc_inv a b (p60044 a b)
theorem p60046 : (c4814 a b) = (c9244 a b) := tc_sym (p60039 a b)
theorem p60047 : (c9384 a b) = (c9243 a b) := tc_col a b (p60046 a b) (p51517 a b) (p50296 a b)
theorem p60048 : (c9243 a b) = (c9384 a b) := tc_sym (p60047 a b)
theorem p60049 : (c9384 a b) = (c9243 a b) := tc_sym (p60048 a b)
theorem p60050 : (c9243 a b) = (c9384 a b) := tc_sym (p60049 a b)
theorem p60051 : (c9243 a b) * TCGen.eval a b TCGen.A = (c9387 a b) := tc_cong a b (p60050 a b) (p51528 a b) rfl
theorem p60052 : (c9387 a b) * TCGen.eval a b TCGen.a = (c9243 a b) := tc_inv a b (p60051 a b)
theorem p60053 : (c9243 a b) = (c9384 a b) := tc_sym (p60049 a b)
theorem p60054 : (c9243 a b) * TCGen.eval a b TCGen.b = (c4814 a b) := tc_cong a b (p60053 a b) (p51518 a b) rfl
theorem p60055 : (c4814 a b) * TCGen.eval a b TCGen.B = (c9243 a b) := tc_inv a b (p60054 a b)
theorem p60056 : (c10060 a b) * TCGen.eval a b TCGen.a = (c10139 a b) := rfl
theorem p60057 : (c10139 a b) * TCGen.eval a b TCGen.A = (c10060 a b) := tc_inv a b (p60056 a b)
theorem p60058 : (c10139 a b) * TCGen.eval a b TCGen.B = (c9092 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c821 a b)) (p38249 a b)) (p38163 a b)) (p59906 a b)) (p59915 a b)) (p59910 a b)) (p58917 a b)) (p60056 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c821 a b)) (p2426 a b)) (p38287 a b)) (p10135 a b)) (p21790 a b)) (p21794 a b)) (p40093 a b)) (p50367 a b)) (p59201 a b)) rfl
theorem p60059 : (c9092 a b) * TCGen.eval a b TCGen.b = (c10139 a b) := tc_inv a b (p60058 a b)
theorem p60060 : (c3794 a b) * TCGen.eval a b TCGen.a = (c7932 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c822 a b)) (p8337 a b)) (p50346 a b)) (p12513 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c822 a b)) (p2427 a b)) (p38258 a b)) (p2535 a b)) (p9328 a b)) (p9471 a b)) (p39583 a b)) (p39579 a b)) (p38105 a b)) rfl
theorem p60061 : (c7932 a b) * TCGen.eval a b TCGen.A = (c3794 a b) := tc_inv a b (p60060 a b)
theorem p60062 : (c7932 a b) * TCGen.eval a b TCGen.B = (c9267 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c822 a b)) (p8337 a b)) (p8335 a b)) (p44414 a b)) (p60060 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c822 a b)) (p20801 a b)) (p20818 a b)) (p2535 a b)) (p9169 a b)) (p9468 a b)) (p39583 a b)) (p51136 a b)) rfl
theorem p60063 : (c9267 a b) * TCGen.eval a b TCGen.b = (c7932 a b) := tc_inv a b (p60062 a b)
theorem p60064 : (c7765 a b) * TCGen.eval a b TCGen.a = (c9796 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c822 a b)) (p8337 a b)) (p49114 a b)) (p10089 a b)) (p38217 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c822 a b)) (p2427 a b)) (p38258 a b)) (p2535 a b)) (p2533 a b)) (p9197 a b)) (p9356 a b)) (p790 a b)) (p13279 a b)) (p16758 a b)) (p37681 a b)) (p56272 a b)) rfl
theorem p60065 : (c9796 a b) * TCGen.eval a b TCGen.A = (c7765 a b) := tc_inv a b (p60064 a b)
theorem p60066 : (c9861 a b) * TCGen.eval a b TCGen.a = (c9773 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c824 a b)) (p2436 a b)) (p2474 a b)) (p2476 a b)) (p57156 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c824 a b)) (p7783 a b)) (p18752 a b)) (p1940 a b)) (p19116 a b)) (p6186 a b)) (p22800 a b)) (p22181 a b)) (p11015 a b)) (p20165 a b)) (p55920 a b)) (p55859 a b)) rfl
theorem p60067 : (c9773 a b) * TCGen.eval a b TCGen.A = (c9861 a b) := tc_inv a b (p60066 a b)
theorem p60068 : (c9842 a b) * TCGen.eval a b TCGen.B = (c9331 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c825 a b)) (p2435 a b)) (p2436 a b)) (p2474 a b)) (p49620 a b)) (p49213 a b)) (p47705 a b)) (p50382 a b)) (p49627 a b)) (p20627 a b)) (p34784 a b)) (p56529 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c825 a b)) (p48417 a b)) (p57180 a b)) (p27253 a b)) (p53916 a b)) rfl
theorem p60069 : (c9331 a b) * TCGen.eval a b TCGen.b = (c9842 a b) := tc_inv a b (p60068 a b)
theorem p60070 : (c9773 a b) * TCGen.eval a b TCGen.b = (c3690 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c826 a b)) (p2474 a b)) (p2476 a b)) (p57156 a b)) (p60066 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c826 a b)) (p2438 a b)) (p2492 a b)) (p18177 a b)) (p36264 a b)) (p12530 a b)) (p36251 a b)) (p12243 a b)) rfl
theorem p60071 : (c3690 a b) * TCGen.eval a b TCGen.B = (c9773 a b) := tc_inv a b (p60070 a b)
theorem p60072 : (c3205 a b) * TCGen.eval a b TCGen.a = (c9866 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c829 a b)) (p49855 a b)) (p6644 a b)) (p6633 a b)) (p41077 a b)) (p19875 a b)) (p10457 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c829 a b)) (p38281 a b)) (p2421 a b)) (p55012 a b)) (p59703 a b)) (p59756 a b)) rfl
theorem p60073 : (c9866 a b) * TCGen.eval a b TCGen.A = (c3205 a b) := tc_inv a b (p60072 a b)
theorem p60074 : (c10063 a b) * TCGen.eval a b TCGen.a = (c7754 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c829 a b)) (p49855 a b)) (p49824 a b)) (p9559 a b)) (p9576 a b)) (p58927 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c829 a b)) (p38281 a b)) (p2421 a b)) (p55012 a b)) (p55010 a b)) (p59545 a b)) (p52900 a b)) (p12181 a b)) (p57539 a b)) (p43297 a b)) (p37332 a b)) rfl
theorem p60075 : (c7754 a b) * TCGen.eval a b TCGen.A = (c10063 a b) := tc_inv a b (p60074 a b)
theorem p60076 : (c6738 a b) * TCGen.eval a b TCGen.b = (c10140 a b) := rfl
theorem p60077 : (c10140 a b) * TCGen.eval a b TCGen.B = (c6738 a b) := tc_inv a b (p60076 a b)
theorem p60078 : (c10140 a b) * TCGen.eval a b TCGen.a = (c10141 a b) := rfl
theorem p60079 : (c10141 a b) * TCGen.eval a b TCGen.A = (c10140 a b) := tc_inv a b (p60078 a b)
theorem p60080 : (c10141 a b) * TCGen.eval a b TCGen.a = (c8772 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c834 a b)) (p2458 a b)) (p26805 a b)) (p27217 a b)) (p27240 a b)) (p56638 a b)) (p60076 a b)) (p60078 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c834 a b)) (p2516 a b)) (p21084 a b)) (p42913 a b)) (p46484 a b)) rfl
theorem p60081 : (c8772 a b) * TCGen.eval a b TCGen.A = (c10141 a b) := tc_inv a b (p60080 a b)
theorem p60082 : (c2300 a b) * TCGen.eval a b TCGen.A = (c10142 a b) := rfl
theorem p60083 : (c10142 a b) * TCGen.eval a b TCGen.a = (c2300 a b) := tc_inv a b (p60082 a b)
theorem p60084 : (c10142 a b) * TCGen.eval a b TCGen.b = (c9891 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c834 a b)) (p2458 a b)) (p2460 a b)) (p36442 a b)) (p7343 a b)) (p7290 a b)) (p7292 a b)) (p60082 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c834 a b)) (p2516 a b)) (p27226 a b)) (p54404 a b)) (p10104 a b)) (p21817 a b)) (p16339 a b)) (p57279 a b)) (p57319 a b)) rfl
theorem p60085 : (c9891 a b) * TCGen.eval a b TCGen.B = (c10142 a b) := tc_inv a b (p60084 a b)
theorem p60086 : (c10127 a b) * TCGen.eval a b TCGen.b = (c10143 a b) := rfl
theorem p60087 : (c10143 a b) * TCGen.eval a b TCGen.B = (c10127 a b) := tc_inv a b (p60086 a b)
theorem p60088 : (c10143 a b) * TCGen.eval a b TCGen.b = (c10144 a b) := rfl
theorem p60090 : (c10144 a b) * TCGen.eval a b TCGen.a = (c10145 a b) := rfl
theorem p60091 : (c10145 a b) * TCGen.eval a b TCGen.A = (c10144 a b) := tc_inv a b (p60090 a b)
theorem p60092 : (c10145 a b) * TCGen.eval a b TCGen.b = (c10146 a b) := rfl
theorem p60093 : (c10146 a b) * TCGen.eval a b TCGen.B = (c10145 a b) := tc_inv a b (p60092 a b)
theorem p60094 : (c10146 a b) * TCGen.eval a b TCGen.b = (c9183 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c835 a b)) (p26805 a b)) (p27217 a b)) (p59751 a b)) (p59811 a b)) (p60086 a b)) (p60088 a b)) (p60090 a b)) (p60092 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c835 a b)) (p18157 a b)) (p50863 a b)) (p57210 a b)) rfl
theorem p60095 : (c9183 a b) * TCGen.eval a b TCGen.B = (c10146 a b) := tc_inv a b (p60094 a b)
theorem p60096 : (c10127 a b) * TCGen.eval a b TCGen.B = (c10147 a b) := rfl
theorem p60097 : (c10147 a b) * TCGen.eval a b TCGen.b = (c10127 a b) := tc_inv a b (p60096 a b)
theorem p60098 : (c10147 a b) * TCGen.eval a b TCGen.B = (c10148 a b) := rfl
theorem p60099 : (c10148 a b) * TCGen.eval a b TCGen.b = (c10147 a b) := tc_inv a b (p60098 a b)
theorem p60100 : (c10148 a b) * TCGen.eval a b TCGen.a = (c10149 a b) := rfl
theorem p60101 : (c10149 a b) * TCGen.eval a b TCGen.A = (c10148 a b) := tc_inv a b (p60100 a b)
theorem p60102 : (c10149 a b) * TCGen.eval a b TCGen.B = (c8327 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c835 a b)) (p26805 a b)) (p27250 a b)) (p59005 a b)) (p59811 a b)) (p60096 a b)) (p60098 a b)) (p60100 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c835 a b)) (p2460 a b)) (p41846 a b)) (p57210 a b)) (p49659 a b)) rfl
theorem p60103 : (c8327 a b) * TCGen.eval a b TCGen.b = (c10149 a b) := tc_inv a b (p60102 a b)
theorem p60104 : (c8987 a b) * TCGen.eval a b TCGen.a = (c5442 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c835 a b)) (p26805 a b)) (p17317 a b)) (p17318 a b)) (p2516 a b)) (p27226 a b)) (p43916 a b)) (p42914 a b)) (p21082 a b)) (p59074 a b)) (p47879 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c835 a b)) (p2460 a b)) (p36442 a b)) (p7671 a b)) (p36488 a b)) (p41822 a b)) rfl
theorem p60105 : (c5442 a b) * TCGen.eval a b TCGen.A = (c8987 a b) := tc_inv a b (p60104 a b)
theorem p60106 : (c7545 a b) * TCGen.eval a b TCGen.a = (c9183 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c835 a b)) (p26805 a b)) (p17317 a b)) (p6854 a b)) (p8024 a b)) (p26885 a b)) (p14440 a b)) (p14265 a b)) (p22732 a b)) (p5984 a b)) (p22734 a b)) (p5576 a b)) (p34969 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c835 a b)) (p18157 a b)) (p50863 a b)) (p57210 a b)) rfl
theorem p60107 : (c9183 a b) * TCGen.eval a b TCGen.A = (c7545 a b) := tc_inv a b (p60106 a b)
theorem p60108 : (c2299 a b) * TCGen.eval a b TCGen.a = (c9203 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c836 a b)) (p2462 a b)) (p36489 a b)) (p7670 a b)) (p7343 a b)) (p7290 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c836 a b)) (p2461 a b)) (p2459 a b)) (p17319 a b)) (p17316 a b)) (p27250 a b)) (p53916 a b)) (p58690 a b)) (p57180 a b)) (p41238 a b)) (p57185 a b)) rfl
theorem p60109 : (c9203 a b) * TCGen.eval a b TCGen.A = (c2299 a b) := tc_inv a b (p60108 a b)
theorem p60110 : (c8053 a b) * TCGen.eval a b TCGen.a = (c6793 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c836 a b)) (p2462 a b)) (p36489 a b)) (p7669 a b)) (p7667 a b)) (p7666 a b)) (p39242 a b)) (p41858 a b)) (p40396 a b)) (p40395 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c836 a b)) (p2462 a b)) (p41822 a b)) (p60105 a b)) (p47878 a b)) (p47879 a b)) (p52130 a b)) rfl
theorem p60111 : (c6793 a b) * TCGen.eval a b TCGen.A = (c8053 a b) := tc_inv a b (p60110 a b)
theorem p60112 : (c10120 a b) * TCGen.eval a b TCGen.a = (c10146 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c836 a b)) (p2462 a b)) (p41822 a b)) (p21079 a b)) (p58546 a b)) (p42220 a b)) (p42222 a b)) (p58421 a b)) (p58385 a b)) (p60014 a b)) (p59995 a b)) (p59679 a b)) (p59689 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c836 a b)) (p41846 a b)) (p57210 a b)) (p60095 a b)) rfl
theorem p60114 : (c8986 a b) * TCGen.eval a b TCGen.a = (c10150 a b) := rfl
theorem p60116 : (c10150 a b) * TCGen.eval a b TCGen.b = (c10151 a b) := rfl
theorem p60118 : (c10151 a b) * TCGen.eval a b TCGen.A = (c10152 a b) := rfl
theorem p60120 : (c10152 a b) * TCGen.eval a b TCGen.B = (c10153 a b) := rfl
theorem p60122 : (c10153 a b) * TCGen.eval a b TCGen.a = (c10154 a b) := rfl
theorem p60124 : (c10154 a b) * TCGen.eval a b TCGen.b = (c10155 a b) := rfl
theorem p60126 : (c10155 a b) * TCGen.eval a b TCGen.A = (c10156 a b) := rfl
theorem p60128 : (c10156 a b) * TCGen.eval a b TCGen.B = (c10157 a b) := rfl
theorem p60130 : (c10157 a b) * TCGen.eval a b TCGen.a = (c10071 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c836 a b)) (p2462 a b)) (p41822 a b)) (p60105 a b)) (p47877 a b)) (p60114 a b)) (p60116 a b)) (p60118 a b)) (p60120 a b)) (p60122 a b)) (p60124 a b)) (p60126 a b)) (p60128 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c836 a b)) (p41846 a b)) (p59064 a b)) (p59066 a b)) rfl
theorem p60131 : (c10071 a b) * TCGen.eval a b TCGen.A = (c10157 a b) := tc_inv a b (p60130 a b)
theorem p60132 : (c10149 a b) * TCGen.eval a b TCGen.b = (c10146 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c836 a b)) (p2462 a b)) (p41822 a b)) (p21078 a b)) (p41806 a b)) (p2466 a b)) (p2468 a b)) (p4287 a b)) (p39304 a b)) (p42634 a b)) (p60103 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c836 a b)) (p2461 a b)) (p18157 a b)) (p50863 a b)) (p57210 a b)) (p60095 a b)) rfl
theorem p60133 : (c10149 a b) = (c10145 a b) := tc_col_i a b (p60132 a b) (p60093 a b) rfl
theorem p60134 : (c10145 a b) = (c10149 a b) := tc_sym (p60133 a b)
theorem p60135 : (c10149 a b) = (c10145 a b) := tc_sym (p60134 a b)
theorem p60136 : (c10145 a b) = (c10149 a b) := tc_sym (p60135 a b)
theorem p60137 : (c10144 a b) = (c10148 a b) := tc_col a b (p60136 a b) (p60091 a b) (p60101 a b)
theorem p60138 : (c10148 a b) = (c10144 a b) := tc_sym (p60137 a b)
theorem p60139 : (c10145 a b) = (c10149 a b) := tc_sym (p60135 a b)
theorem p60140 : (c10145 a b) * TCGen.eval a b TCGen.B = (c8327 a b) := tc_cong a b (p60139 a b) (p60102 a b) rfl
theorem p60141 : (c8327 a b) * TCGen.eval a b TCGen.b = (c10145 a b) := tc_inv a b (p60140 a b)
theorem p60142 : (c10144 a b) = (c10148 a b) := tc_sym (p60138 a b)
theorem p60143 : (c10144 a b) * TCGen.eval a b TCGen.b = (c10147 a b) := tc_cong a b (p60142 a b) (p60099 a b) rfl
theorem p60144 : (c10147 a b) * TCGen.eval a b TCGen.B = (c10144 a b) := tc_inv a b (p60143 a b)
theorem p60145 : (c8078 a b) * TCGen.eval a b TCGen.a = (c9633 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c837 a b)) (p36489 a b)) (p7670 a b)) (p7343 a b)) (p7290 a b)) (p60108 a b)) (p49956 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c837 a b)) (p2464 a b)) (p28744 a b)) (p28746 a b)) (p26313 a b)) (p54131 a b)) rfl
theorem p60146 : (c9633 a b) * TCGen.eval a b TCGen.A = (c8078 a b) := tc_inv a b (p60145 a b)
theorem p60147 : (c8636 a b) * TCGen.eval a b TCGen.B = (c9390 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c837 a b)) (p36489 a b)) (p7670 a b)) (p7344 a b)) (p7098 a b)) (p41273 a b)) (p6846 a b)) (p41190 a b)) (p21173 a b)) (p42240 a b)) (p48555 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c837 a b)) (p41822 a b)) (p21078 a b)) (p21076 a b)) (p27472 a b)) (p51555 a b)) rfl
theorem p60148 : (c9390 a b) * TCGen.eval a b TCGen.b = (c8636 a b) := tc_inv a b (p60147 a b)
theorem p60149 : (c6468 a b) * TCGen.eval a b TCGen.a = (c10158 a b) := rfl
theorem p60150 : (c10158 a b) * TCGen.eval a b TCGen.A = (c6468 a b) := tc_inv a b (p60149 a b)
theorem p60151 : (c10158 a b) * TCGen.eval a b TCGen.B = (c10159 a b) := rfl
theorem p60153 : (c10159 a b) * TCGen.eval a b TCGen.a = (c10160 a b) := rfl
theorem p60154 : (c10160 a b) * TCGen.eval a b TCGen.A = (c10159 a b) := tc_inv a b (p60153 a b)
theorem p60155 : (c10160 a b) * TCGen.eval a b TCGen.b = (c10161 a b) := rfl
theorem p60156 : (c10161 a b) * TCGen.eval a b TCGen.B = (c10160 a b) := tc_inv a b (p60155 a b)
theorem p60157 : (c10161 a b) * TCGen.eval a b TCGen.a = (c10162 a b) := rfl
theorem p60158 : (c10162 a b) * TCGen.eval a b TCGen.A = (c10161 a b) := tc_inv a b (p60157 a b)
theorem p60159 : (c10162 a b) * TCGen.eval a b TCGen.B = (c8985 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c837 a b)) (p36489 a b)) (p36592 a b)) (p36585 a b)) (p25971 a b)) (p37998 a b)) (p38000 a b)) (p60149 a b)) (p60151 a b)) (p60153 a b)) (p60155 a b)) (p60157 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c837 a b)) (p41822 a b)) (p60105 a b)) (p47877 a b)) (p47875 a b)) rfl
theorem p60160 : (c8985 a b) * TCGen.eval a b TCGen.b = (c10162 a b) := tc_inv a b (p60159 a b)
theorem p60161 : (c4920 a b) * TCGen.eval a b TCGen.b = (c8987 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c837 a b)) (p36489 a b)) (p36592 a b)) (p966 a b)) (p39262 a b)) (p39242 a b)) (p8315 a b)) (p44031 a b)) (p40191 a b)) (p60110 a b)) (p58133 a b)) (p16813 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c837 a b)) (p2464 a b)) (p41807 a b)) (p21077 a b)) (p60105 a b)) rfl
theorem p60162 : (c4920 a b) = (c8986 a b) := tc_col_i a b (p60161 a b) (p47877 a b) rfl
theorem p60163 : (c8986 a b) = (c4920 a b) := tc_sym (p60162 a b)
theorem p60164 : (c4920 a b) = (c8986 a b) := tc_sym (p60163 a b)
theorem p60165 : (c8726 a b) = (c10150 a b) := tc_col a b (p60164 a b) (p59648 a b) (p60114 a b)
theorem p60166 : (c10150 a b) = (c8726 a b) := tc_sym (p60165 a b)
theorem p60167 : (c4920 a b) = (c8986 a b) := tc_sym (p60163 a b)
theorem p60168 : (c4921 a b) = (c8985 a b) := tc_col a b (p60167 a b) (p16815 a b) (p47875 a b)
theorem p60169 : (c8985 a b) = (c4921 a b) := tc_sym (p60168 a b)
theorem p60170 : (c4920 a b) = (c8986 a b) := tc_sym (p60163 a b)
theorem p60171 : (c4920 a b) * TCGen.eval a b TCGen.b = (c8987 a b) := tc_cong a b (p60170 a b) (p47876 a b) rfl
theorem p60172 : (c8987 a b) * TCGen.eval a b TCGen.B = (c4920 a b) := tc_inv a b (p60171 a b)
theorem p60173 : (c8726 a b) = (c10150 a b) := tc_sym (p60166 a b)
theorem p60174 : (c9134 a b) = (c10151 a b) := tc_col a b (p60173 a b) (p59169 a b) (p60116 a b)
theorem p60175 : (c10151 a b) = (c9134 a b) := tc_sym (p60174 a b)
theorem p60176 : (c4921 a b) = (c8985 a b) := tc_sym (p60169 a b)
theorem p60177 : (c4921 a b) * TCGen.eval a b TCGen.A = (c9767 a b) := tc_cong a b (p60176 a b) (p58851 a b) rfl
theorem p60178 : (c9767 a b) * TCGen.eval a b TCGen.a = (c4921 a b) := tc_inv a b (p60177 a b)
theorem p60179 : (c4921 a b) = (c8985 a b) := tc_sym (p60169 a b)
theorem p60180 : (c4922 a b) = (c10162 a b) := tc_col a b (p60179 a b) (p16817 a b) (p60160 a b)
theorem p60181 : (c10162 a b) = (c4922 a b) := tc_sym (p60180 a b)
theorem p60182 : (c4921 a b) = (c8985 a b) := tc_sym (p60169 a b)
theorem p60183 : (c4921 a b) * TCGen.eval a b TCGen.B = (c8984 a b) := tc_cong a b (p60182 a b) (p47873 a b) rfl
theorem p60184 : (c8984 a b) * TCGen.eval a b TCGen.b = (c4921 a b) := tc_inv a b (p60183 a b)
theorem p60185 : (c9134 a b) = (c10151 a b) := tc_sym (p60175 a b)
theorem p60186 : (c9095 a b) = (c10152 a b) := tc_col a b (p60185 a b) (p59154 a b) (p60118 a b)
theorem p60187 : (c10152 a b) = (c9095 a b) := tc_sym (p60186 a b)
theorem p60188 : (c4922 a b) = (c10162 a b) := tc_sym (p60181 a b)
theorem p60189 : (c4922 a b) * TCGen.eval a b TCGen.A = (c10161 a b) := tc_cong a b (p60188 a b) (p60158 a b) rfl
theorem p60190 : (c10161 a b) * TCGen.eval a b TCGen.a = (c4922 a b) := tc_inv a b (p60189 a b)
theorem p60191 : (c9095 a b) = (c10152 a b) := tc_sym (p60187 a b)
theorem p60192 : (c9094 a b) = (c10153 a b) := tc_col a b (p60191 a b) (p48867 a b) (p60120 a b)
theorem p60193 : (c10153 a b) = (c9094 a b) := tc_sym (p60192 a b)
theorem p60194 : (c9094 a b) = (c10153 a b) := tc_sym (p60193 a b)
theorem p60195 : (c8606 a b) = (c10154 a b) := tc_col a b (p60194 a b) (p58515 a b) (p60122 a b)
theorem p60196 : (c10154 a b) = (c8606 a b) := tc_sym (p60195 a b)
theorem p60197 : (c8606 a b) = (c10154 a b) := tc_sym (p60196 a b)
theorem p60198 : (c10025 a b) = (c10155 a b) := tc_col a b (p60197 a b) (p58674 a b) (p60124 a b)
theorem p60199 : (c10155 a b) = (c10025 a b) := tc_sym (p60198 a b)
theorem p60200 : (c10025 a b) = (c10155 a b) := tc_sym (p60199 a b)
theorem p60201 : (c10026 a b) = (c10156 a b) := tc_col a b (p60200 a b) (p58676 a b) (p60126 a b)
theorem p60202 : (c10156 a b) = (c10026 a b) := tc_sym (p60201 a b)
theorem p60203 : (c10026 a b) = (c10156 a b) := tc_sym (p60202 a b)
theorem p60204 : (c10026 a b) * TCGen.eval a b TCGen.B = (c10157 a b) := tc_cong a b (p60203 a b) (p60128 a b) rfl
theorem p60205 : (c10157 a b) * TCGen.eval a b TCGen.b = (c10026 a b) := tc_inv a b (p60204 a b)
theorem p60206 : (c6525 a b) * TCGen.eval a b TCGen.b = (c9730 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c838 a b)) (p2466 a b)) (p4336 a b)) (p28747 a b)) (p23301 a b)) (p23303 a b)) (p28816 a b)) (p58595 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c838 a b)) (p41807 a b)) (p21076 a b)) (p27472 a b)) (p57235 a b)) (p41818 a b)) (p58237 a b)) (p59583 a b)) (p55136 a b)) rfl
theorem p60207 : (c9730 a b) * TCGen.eval a b TCGen.B = (c6525 a b) := tc_inv a b (p60206 a b)
theorem p60208 : (c10139 a b) * TCGen.eval a b TCGen.b = (c8988 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c838 a b)) (p2466 a b)) (p4336 a b)) (p4338 a b)) (p54140 a b)) (p30922 a b)) (p10983 a b)) (p50693 a b)) (p50688 a b)) (p58405 a b)) (p48861 a b)) (p60059 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c838 a b)) (p41807 a b)) (p21077 a b)) (p60105 a b)) (p47878 a b)) rfl
theorem p60209 : (c8988 a b) * TCGen.eval a b TCGen.B = (c10139 a b) := tc_inv a b (p60208 a b)
theorem p60210 : (c4218 a b) * TCGen.eval a b TCGen.b = (c9272 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c839 a b)) (p4336 a b)) (p28747 a b)) (p23301 a b)) (p28789 a b)) (p55341 a b)) (p14432 a b)) (p14434 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c839 a b)) (p4546 a b)) (p39303 a b)) (p4285 a b)) (p4282 a b)) (p4723 a b)) (p45766 a b)) (p45764 a b)) (p50493 a b)) rfl
theorem p60211 : (c9272 a b) * TCGen.eval a b TCGen.B = (c4218 a b) := tc_inv a b (p60210 a b)
theorem p60212 : (c7126 a b) * TCGen.eval a b TCGen.a = (c10163 a b) := rfl
theorem p60214 : (c10163 a b) * TCGen.eval a b TCGen.b = (c7868 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c839 a b)) (p4336 a b)) (p4338 a b)) (p26295 a b)) (p29656 a b)) (p60212 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c839 a b)) (p2468 a b)) (p25476 a b)) (p36689 a b)) (p9451 a b)) (p9449 a b)) (p13279 a b)) (p16758 a b)) (p16756 a b)) (p38588 a b)) (p38580 a b)) rfl
theorem p60215 : (c7868 a b) * TCGen.eval a b TCGen.B = (c10163 a b) := tc_inv a b (p60214 a b)
theorem p60216 : (c8615 a b) * TCGen.eval a b TCGen.B = (c10164 a b) := rfl
theorem p60217 : (c10164 a b) * TCGen.eval a b TCGen.b = (c8615 a b) := tc_inv a b (p60216 a b)
theorem p60218 : (c10164 a b) * TCGen.eval a b TCGen.B = (c7628 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c839 a b)) (p4336 a b)) (p26313 a b)) (p54134 a b)) (p54141 a b)) (p26295 a b)) (p29656 a b)) (p29658 a b)) (p29547 a b)) (p54149 a b)) (p46052 a b)) (p60216 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c839 a b)) (p2468 a b)) (p4287 a b)) (p39304 a b)) (p39283 a b)) rfl
theorem p60219 : (c7628 a b) * TCGen.eval a b TCGen.b = (c10164 a b) := tc_inv a b (p60218 a b)
theorem p60220 : (c5880 a b) * TCGen.eval a b TCGen.a = (c10165 a b) := rfl
theorem p60221 : (c10165 a b) * TCGen.eval a b TCGen.A = (c5880 a b) := tc_inv a b (p60220 a b)
theorem p60222 : (c10165 a b) * TCGen.eval a b TCGen.b = (c10090 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c840 a b)) (p2470 a b)) (p4210 a b)) (p4219 a b)) (p4227 a b)) (p30002 a b)) (p29355 a b)) (p14384 a b)) (p60006 a b)) (p60220 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c840 a b)) (p4287 a b)) (p4285 a b)) (p39310 a b)) (p37129 a b)) (p45067 a b)) (p59419 a b)) rfl
theorem p60223 : (c10090 a b) * TCGen.eval a b TCGen.B = (c10165 a b) := tc_inv a b (p60222 a b)
theorem p60224 : (c8044 a b) * TCGen.eval a b TCGen.b = (c10166 a b) := rfl
theorem p60225 : (c10166 a b) * TCGen.eval a b TCGen.B = (c8044 a b) := tc_inv a b (p60224 a b)
theorem p60226 : (c10166 a b) * TCGen.eval a b TCGen.A = (c9632 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c840 a b)) (p2470 a b)) (p4210 a b)) (p4200 a b)) (p4456 a b)) (p30036 a b)) (p8704 a b)) (p8890 a b)) (p40186 a b)) (p40122 a b)) (p60224 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c840 a b)) (p2469 a b)) (p4336 a b)) (p26313 a b)) (p54131 a b)) (p54088 a b)) rfl
theorem p60228 : (c4883 a b) * TCGen.eval a b TCGen.a = (c10167 a b) := rfl
theorem p60229 : (c10167 a b) * TCGen.eval a b TCGen.A = (c4883 a b) := tc_inv a b (p60228 a b)
theorem p60230 : (c10167 a b) * TCGen.eval a b TCGen.a = (c10168 a b) := rfl
theorem p60232 : (c10168 a b) * TCGen.eval a b TCGen.b = (c10169 a b) := rfl
theorem p60234 : (c10169 a b) * TCGen.eval a b TCGen.b = (c8320 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c841 a b)) (p3644 a b)) (p3963 a b)) (p25453 a b)) (p52996 a b)) (p60228 a b)) (p60230 a b)) (p60232 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c841 a b)) (p2472 a b)) (p3545 a b)) (p4262 a b)) (p20863 a b)) (p20871 a b)) (p36377 a b)) (p51760 a b)) (p42567 a b)) rfl
theorem p60236 : (c10168 a b) * TCGen.eval a b TCGen.B = (c10170 a b) := rfl
theorem p60238 : (c10170 a b) * TCGen.eval a b TCGen.B = (c8320 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c841 a b)) (p3644 a b)) (p3963 a b)) (p36689 a b)) (p16725 a b)) (p60228 a b)) (p60230 a b)) (p60236 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c841 a b)) (p4210 a b)) (p3954 a b)) (p4262 a b)) (p20863 a b)) (p20868 a b)) (p51748 a b)) (p51760 a b)) (p42567 a b)) rfl
theorem p60239 : (c8320 a b) * TCGen.eval a b TCGen.b = (c10170 a b) := tc_inv a b (p60238 a b)
theorem p60240 : (c9335 a b) * TCGen.eval a b TCGen.b = (c10171 a b) := rfl
theorem p60241 : (c10171 a b) * TCGen.eval a b TCGen.B = (c9335 a b) := tc_inv a b (p60240 a b)
theorem p60242 : (c10171 a b) * TCGen.eval a b TCGen.a = (c10172 a b) := rfl
theorem p60243 : (c10172 a b) * TCGen.eval a b TCGen.A = (c10171 a b) := tc_inv a b (p60242 a b)
theorem p60244 : (c10172 a b) * TCGen.eval a b TCGen.b = (c10173 a b) := rfl
theorem p60245 : (c10173 a b) * TCGen.eval a b TCGen.B = (c10172 a b) := tc_inv a b (p60244 a b)
theorem p60246 : (c10173 a b) * TCGen.eval a b TCGen.b = (c9860 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c842 a b)) (p23291 a b)) (p48417 a b)) (p56695 a b)) (p56701 a b)) (p58706 a b)) (p60240 a b)) (p60242 a b)) (p60244 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c842 a b)) (p49620 a b)) (p56722 a b)) (p56720 a b)) rfl
theorem p60247 : (c9860 a b) * TCGen.eval a b TCGen.B = (c10173 a b) := tc_inv a b (p60246 a b)
theorem p60248 : (c9071 a b) * TCGen.eval a b TCGen.B = (c10174 a b) := rfl
theorem p60249 : (c10174 a b) * TCGen.eval a b TCGen.b = (c9071 a b) := tc_inv a b (p60248 a b)
theorem p60250 : (c10174 a b) * TCGen.eval a b TCGen.B = (c10175 a b) := rfl
theorem p60251 : (c10175 a b) * TCGen.eval a b TCGen.b = (c10174 a b) := tc_inv a b (p60250 a b)
theorem p60252 : (c10175 a b) * TCGen.eval a b TCGen.a = (c10176 a b) := rfl
theorem p60253 : (c10176 a b) * TCGen.eval a b TCGen.A = (c10175 a b) := tc_inv a b (p60252 a b)
theorem p60254 : (c10176 a b) * TCGen.eval a b TCGen.B = (c10177 a b) := rfl
theorem p60255 : (c10177 a b) * TCGen.eval a b TCGen.b = (c10176 a b) := tc_inv a b (p60254 a b)
theorem p60256 : (c10177 a b) * TCGen.eval a b TCGen.B = (c9860 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c842 a b)) (p23291 a b)) (p23320 a b)) (p51385 a b)) (p56701 a b)) (p60248 a b)) (p60250 a b)) (p60252 a b)) (p60254 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c842 a b)) (p2476 a b)) (p57156 a b)) (p56720 a b)) rfl
theorem p60257 : (c9860 a b) * TCGen.eval a b TCGen.b = (c10177 a b) := tc_inv a b (p60256 a b)
theorem p60258 : (c5787 a b) * TCGen.eval a b TCGen.a = (c8057 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c842 a b)) (p23291 a b)) (p48417 a b)) (p58689 a b)) (p50995 a b)) (p13798 a b)) (p25361 a b)) (p25384 a b)) (p56566 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c842 a b)) (p2476 a b)) (p2478 a b)) (p41216 a b)) (p7527 a b)) (p13626 a b)) (p8328 a b)) (p52109 a b)) rfl
theorem p60259 : (c8057 a b) * TCGen.eval a b TCGen.A = (c5787 a b) := tc_inv a b (p60258 a b)
theorem p60260 : (c5729 a b) * TCGen.eval a b TCGen.a = (c8098 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c842 a b)) (p23291 a b)) (p48417 a b)) (p57180 a b)) (p28927 a b)) (p10455 a b)) (p10457 a b)) (p41135 a b)) (p29633 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c842 a b)) (p49620 a b)) (p49213 a b)) (p47706 a b)) (p44426 a b)) (p22417 a b)) (p22362 a b)) (p46778 a b)) rfl
theorem p60261 : (c5729 a b) = (c8815 a b) := tc_col_i a b (p60260 a b) (p46774 a b) rfl
theorem p60262 : (c8815 a b) = (c5729 a b) := tc_sym (p60261 a b)
theorem p60263 : (c5729 a b) = (c8815 a b) := tc_sym (p60262 a b)
theorem p60264 : (c5729 a b) * TCGen.eval a b TCGen.a = (c8098 a b) := tc_cong a b (p60263 a b) (p46775 a b) rfl
theorem p60265 : (c8098 a b) * TCGen.eval a b TCGen.A = (c5729 a b) := tc_inv a b (p60264 a b)
theorem p60266 : (c7809 a b) * TCGen.eval a b TCGen.B = (c10178 a b) := rfl
theorem p60267 : (c10178 a b) * TCGen.eval a b TCGen.b = (c7809 a b) := tc_inv a b (p60266 a b)
theorem p60268 : (c10178 a b) * TCGen.eval a b TCGen.a = (c10177 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c843 a b)) (p49169 a b)) (p50013 a b)) (p53327 a b)) (p60266 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c843 a b)) (p57156 a b)) (p56720 a b)) (p60257 a b)) rfl
theorem p60269 : (c10177 a b) * TCGen.eval a b TCGen.A = (c10178 a b) := tc_inv a b (p60268 a b)
theorem p60270 : (c8285 a b) * TCGen.eval a b TCGen.a = (c10179 a b) := rfl
theorem p60271 : (c10179 a b) * TCGen.eval a b TCGen.A = (c8285 a b) := tc_inv a b (p60270 a b)
theorem p60272 : (c10179 a b) * TCGen.eval a b TCGen.a = (c9799 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c843 a b)) (p49169 a b)) (p52439 a b)) (p42424 a b)) (p60270 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c843 a b)) (p57156 a b)) (p56720 a b)) (p57152 a b)) (p55921 a b)) (p54361 a b)) (p55975 a b)) (p56328 a b)) rfl
theorem p60273 : (c9799 a b) * TCGen.eval a b TCGen.A = (c10179 a b) := tc_inv a b (p60272 a b)
theorem p60274 : (c5505 a b) * TCGen.eval a b TCGen.a = (c10180 a b) := rfl
theorem p60275 : (c10180 a b) * TCGen.eval a b TCGen.A = (c5505 a b) := tc_inv a b (p60274 a b)
theorem p60276 : (c10180 a b) * TCGen.eval a b TCGen.b = (c9978 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c843 a b)) (p49169 a b)) (p52439 a b)) (p52441 a b)) (p20054 a b)) (p21547 a b)) (p60274 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c843 a b)) (p2477 a b)) (p49620 a b)) (p8113 a b)) (p50383 a b)) (p47703 a b)) (p42787 a b)) (p42785 a b)) (p59346 a b)) (p58209 a b)) rfl
theorem p60278 : (c10179 a b) * TCGen.eval a b TCGen.B = (c7909 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c843 a b)) (p49169 a b)) (p52439 a b)) (p42424 a b)) (p59015 a b)) (p59014 a b)) (p60270 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c843 a b)) (p49169 a b)) (p43557 a b)) (p12351 a b)) (p8309 a b)) (p8308 a b)) (p8310 a b)) (p37795 a b)) (p37793 a b)) (p37792 a b)) rfl
theorem p60279 : (c7909 a b) * TCGen.eval a b TCGen.b = (c10179 a b) := tc_inv a b (p60278 a b)
theorem p60280 : (c10180 a b) * TCGen.eval a b TCGen.B = (c9481 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c843 a b)) (p49169 a b)) (p52439 a b)) (p42424 a b)) (p42524 a b)) (p21547 a b)) (p60274 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c843 a b)) (p57156 a b)) (p56721 a b)) (p8113 a b)) (p50383 a b)) (p50385 a b)) (p58176 a b)) (p42785 a b)) (p59346 a b)) (p52616 a b)) rfl
theorem p60281 : (c9481 a b) * TCGen.eval a b TCGen.b = (c10180 a b) := tc_inv a b (p60280 a b)
theorem p60282 : (c5772 a b) * TCGen.eval a b TCGen.a = (c10181 a b) := rfl
theorem p60283 : (c10181 a b) * TCGen.eval a b TCGen.A = (c5772 a b) := tc_inv a b (p60282 a b)
theorem p60284 : (c10181 a b) * TCGen.eval a b TCGen.B = (c10182 a b) := rfl
theorem p60285 : (c10182 a b) * TCGen.eval a b TCGen.b = (c10181 a b) := tc_inv a b (p60284 a b)
theorem p60286 : (c10182 a b) * TCGen.eval a b TCGen.a = (c10173 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c843 a b)) (p49169 a b)) (p43557 a b)) (p37865 a b)) (p17590 a b)) (p6968 a b)) (p6970 a b)) (p17178 a b)) (p41729 a b)) (p37048 a b)) (p23144 a b)) (p60282 a b)) (p60284 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c843 a b)) (p57156 a b)) (p56720 a b)) (p60247 a b)) rfl
theorem p60287 : (c10173 a b) * TCGen.eval a b TCGen.A = (c10182 a b) := tc_inv a b (p60286 a b)
theorem p60288 : (c8054 a b) * TCGen.eval a b TCGen.A = (c10183 a b) := rfl
theorem p60289 : (c10183 a b) * TCGen.eval a b TCGen.a = (c8054 a b) := tc_inv a b (p60288 a b)
theorem p60290 : (c10183 a b) * TCGen.eval a b TCGen.b = (c5766 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c843 a b)) (p49169 a b)) (p43557 a b)) (p12351 a b)) (p8310 a b)) (p8312 a b)) (p44031 a b)) (p60288 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c843 a b)) (p2477 a b)) (p23291 a b)) (p23320 a b)) (p44902 a b)) (p51359 a b)) (p9555 a b)) (p40709 a b)) (p49847 a b)) rfl
theorem p60291 : (c5766 a b) * TCGen.eval a b TCGen.B = (c10183 a b) := tc_inv a b (p60290 a b)
theorem p60292 : (c7791 a b) * TCGen.eval a b TCGen.b = (c10184 a b) := rfl
theorem p60293 : (c10184 a b) * TCGen.eval a b TCGen.B = (c7791 a b) := tc_inv a b (p60292 a b)
theorem p60294 : (c10184 a b) * TCGen.eval a b TCGen.b = (c10185 a b) := rfl
theorem p60295 : (c10185 a b) * TCGen.eval a b TCGen.B = (c10184 a b) := tc_inv a b (p60294 a b)
theorem p60296 : (c10185 a b) * TCGen.eval a b TCGen.a = (c10186 a b) := rfl
theorem p60298 : (c10186 a b) * TCGen.eval a b TCGen.b = (c10172 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c843 a b)) (p49169 a b)) (p43557 a b)) (p12352 a b)) (p54181 a b)) (p53327 a b)) (p37377 a b)) (p60292 a b)) (p60294 a b)) (p60296 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c843 a b)) (p2477 a b)) (p49620 a b)) (p56722 a b)) (p56720 a b)) (p60247 a b)) (p60245 a b)) rfl
theorem p60300 : (c10177 a b) * TCGen.eval a b TCGen.a = (c10187 a b) := rfl
theorem p60301 : (c10187 a b) * TCGen.eval a b TCGen.A = (c10177 a b) := tc_inv a b (p60300 a b)
theorem p60303 : (c10178 a b) * TCGen.eval a b TCGen.B = (c10188 a b) := rfl
theorem p60304 : (c10188 a b) * TCGen.eval a b TCGen.b = (c10178 a b) := tc_inv a b (p60303 a b)
theorem p60306 : (c10103 a b) * TCGen.eval a b TCGen.a = (c10098 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c844 a b)) (p2479 a b)) (p49169 a b)) (p50013 a b)) (p53327 a b)) (p37376 a b)) (p37374 a b)) (p59561 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c844 a b)) (p2480 a b)) (p54273 a b)) (p23314 a b)) (p59524 a b)) rfl
theorem p60307 : (c10098 a b) * TCGen.eval a b TCGen.A = (c10103 a b) := tc_inv a b (p60306 a b)
theorem p60308 : (c9799 a b) * TCGen.eval a b TCGen.a = (c9663 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c844 a b)) (p2479 a b)) (p49169 a b)) (p52439 a b)) (p42424 a b)) (p60270 a b)) (p60272 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c844 a b)) (p2480 a b)) (p54273 a b)) (p23314 a b)) (p54286 a b)) (p2484 a b)) (p2486 a b)) (p36148 a b)) (p36150 a b)) (p54335 a b)) rfl
theorem p60309 : (c9799 a b) = (c9662 a b) := tc_col_i a b (p60308 a b) (p54333 a b) rfl
theorem p60310 : (c9662 a b) = (c9799 a b) := tc_sym (p60309 a b)
theorem p60311 : (c9799 a b) = (c9662 a b) := tc_sym (p60310 a b)
theorem p60312 : (c9662 a b) = (c9799 a b) := tc_sym (p60311 a b)
theorem p60313 : (c9662 a b) * TCGen.eval a b TCGen.A = (c10179 a b) := tc_cong a b (p60312 a b) (p60273 a b) rfl
theorem p60314 : (c10179 a b) * TCGen.eval a b TCGen.a = (c9662 a b) := tc_inv a b (p60313 a b)
theorem p60315 : (c9662 a b) = (c9799 a b) := tc_sym (p60311 a b)
theorem p60316 : (c9662 a b) * TCGen.eval a b TCGen.b = (c9796 a b) := tc_cong a b (p60315 a b) (p56282 a b) rfl
theorem p60317 : (c9796 a b) * TCGen.eval a b TCGen.B = (c9662 a b) := tc_inv a b (p60316 a b)
theorem p60318 : (c9662 a b) = (c9799 a b) := tc_sym (p60311 a b)
theorem p60319 : (c9661 a b) = (c9787 a b) := tc_col a b (p60318 a b) (p54331 a b) (p56327 a b)
theorem p60320 : (c9787 a b) = (c9661 a b) := tc_sym (p60319 a b)
theorem p60321 : (c9661 a b) = (c9787 a b) := tc_sym (p60320 a b)
theorem p60322 : (c9661 a b) * TCGen.eval a b TCGen.a = (c9666 a b) := tc_cong a b (p60321 a b) (p55974 a b) rfl
theorem p60323 : (c9666 a b) * TCGen.eval a b TCGen.A = (c9661 a b) := tc_inv a b (p60322 a b)
theorem p60327 : (c9661 a b) = (c9787 a b) := tc_sym (p60320 a b)
theorem p60328 : (c9661 a b) * TCGen.eval a b TCGen.B = (c9780 a b) := tc_cong a b (p60327 a b) (p55971 a b) rfl
theorem p60329 : (c9780 a b) * TCGen.eval a b TCGen.b = (c9661 a b) := tc_inv a b (p60328 a b)
theorem p60330 : (c10025 a b) * TCGen.eval a b TCGen.b = (c10189 a b) := rfl
theorem p60331 : (c10189 a b) * TCGen.eval a b TCGen.B = (c10025 a b) := tc_inv a b (p60330 a b)
theorem p60332 : (c10189 a b) * TCGen.eval a b TCGen.a = (c10190 a b) := rfl
theorem p60333 : (c10190 a b) * TCGen.eval a b TCGen.A = (c10189 a b) := tc_inv a b (p60332 a b)
theorem p60334 : (c10190 a b) * TCGen.eval a b TCGen.a = (c2991 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c844 a b)) (p2479 a b)) (p49169 a b)) (p43557 a b)) (p12352 a b)) (p58527 a b)) (p58515 a b)) (p58674 a b)) (p60330 a b)) (p60332 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c844 a b)) (p41216 a b)) (p7530 a b)) (p7517 a b)) (p4515 a b)) (p48757 a b)) (p9812 a b)) rfl
theorem p60335 : (c2991 a b) * TCGen.eval a b TCGen.A = (c10190 a b) := tc_inv a b (p60334 a b)
theorem p60336 : (c10178 a b) * TCGen.eval a b TCGen.A = (c10191 a b) := rfl
theorem p60337 : (c10191 a b) * TCGen.eval a b TCGen.a = (c10178 a b) := tc_inv a b (p60336 a b)
theorem p60339 : (c7921 a b) * TCGen.eval a b TCGen.B = (c10189 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c844 a b)) (p2479 a b)) (p49169 a b)) (p50013 a b)) (p54180 a b)) (p58527 a b)) (p58515 a b)) (p46436 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c844 a b)) (p2480 a b)) (p52412 a b)) (p7517 a b)) (p4515 a b)) (p20910 a b)) (p48750 a b)) (p60335 a b)) (p60333 a b)) rfl
theorem p60340 : (c10189 a b) * TCGen.eval a b TCGen.b = (c7921 a b) := tc_inv a b (p60339 a b)
theorem p60341 : (c10187 a b) * TCGen.eval a b TCGen.b = (c10117 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c844 a b)) (p2479 a b)) (p57156 a b)) (p56720 a b)) (p60257 a b)) (p60300 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c844 a b)) (p41216 a b)) (p7336 a b)) (p38675 a b)) (p3386 a b)) (p3388 a b)) (p3390 a b)) (p3220 a b)) (p15498 a b)) (p20323 a b)) (p59679 a b)) rfl
theorem p60342 : (c10187 a b) = (c10120 a b) := tc_col_i a b (p60341 a b) (p59689 a b) rfl
theorem p60343 : (c10120 a b) = (c10187 a b) := tc_sym (p60342 a b)
theorem p60344 : (c10187 a b) = (c10120 a b) := tc_sym (p60343 a b)
theorem p60345 : (c10120 a b) = (c10187 a b) := tc_sym (p60344 a b)
theorem p60346 : (c10120 a b) * TCGen.eval a b TCGen.A = (c10177 a b) := tc_cong a b (p60345 a b) (p60301 a b) rfl
theorem p60348 : (c10173 a b) * TCGen.eval a b TCGen.a = (c9810 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c844 a b)) (p2479 a b)) (p57156 a b)) (p56720 a b)) (p60247 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c844 a b)) (p2480 a b)) (p2482 a b)) (p54288 a b)) (p34124 a b)) (p12459 a b)) (p7209 a b)) (p6485 a b)) (p7021 a b)) (p7279 a b)) (p7302 a b)) (p56339 a b)) rfl
theorem p60349 : (c9810 a b) * TCGen.eval a b TCGen.A = (c10173 a b) := tc_inv a b (p60348 a b)
theorem p60350 : (c7713 a b) * TCGen.eval a b TCGen.a = (c8757 a b) := tc_ded a b [TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_nil a b (c845 a b)) (p2482 a b)) (p54288 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c845 a b)) (p52412 a b)) (p7517 a b)) (p42466 a b)) (p52389 a b)) (p46439 a b)) rfl
theorem p60351 : (c8757 a b) * TCGen.eval a b TCGen.A = (c7713 a b) := tc_inv a b (p60350 a b)
theorem p60352 : (c10098 a b) * TCGen.eval a b TCGen.a = (c6138 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c845 a b)) (p2482 a b)) (p54285 a b)) (p59524 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c845 a b)) (p2481 a b)) (p52436 a b)) (p52438 a b)) (p50013 a b)) (p54166 a b)) (p54168 a b)) (p37374 a b)) (p39999 a b)) rfl
theorem p60353 : (c10098 a b) = (c10027 a b) := tc_col_i a b (p60352 a b) (p58680 a b) rfl
theorem p60354 : (c10027 a b) = (c10098 a b) := tc_sym (p60353 a b)
theorem p60355 : (c10098 a b) = (c10027 a b) := tc_sym (p60354 a b)
theorem p60356 : (c10027 a b) = (c10098 a b) := tc_sym (p60355 a b)
theorem p60357 : (c10027 a b) * TCGen.eval a b TCGen.A = (c10103 a b) := tc_cong a b (p60356 a b) (p60307 a b) rfl
theorem p60358 : (c10103 a b) * TCGen.eval a b TCGen.a = (c10027 a b) := tc_inv a b (p60357 a b)
theorem p60359 : (c10027 a b) = (c10098 a b) := tc_sym (p60355 a b)
theorem p60360 : (c10097 a b) = (c5828 a b) := tc_col a b (p60359 a b) (p59523 a b) (p59525 a b)
theorem p60361 : (c5828 a b) = (c10097 a b) := tc_sym (p60360 a b)
theorem p60362 : (c10097 a b) = (c5828 a b) := tc_sym (p60361 a b)
theorem p60363 : (c5828 a b) = (c10097 a b) := tc_sym (p60362 a b)
theorem p60364 : (c846 a b) = (c10096 a b) := tc_col a b (p60363 a b) (p54286 a b) (p59521 a b)
theorem p60365 : (c10096 a b) = (c846 a b) := tc_sym (p60364 a b)
theorem p60366 : (c5828 a b) = (c10097 a b) := tc_sym (p60362 a b)
theorem p60367 : (c5828 a b) * TCGen.eval a b TCGen.b = (c10027 a b) := tc_cong a b (p60366 a b) (p59522 a b) rfl
theorem p60368 : (c10027 a b) * TCGen.eval a b TCGen.B = (c5828 a b) := tc_inv a b (p60367 a b)
theorem p60369 : (c846 a b) = (c10096 a b) := tc_sym (p60365 a b)
theorem p60370 : (c7713 a b) = (c10095 a b) := tc_col a b (p60369 a b) (p54288 a b) (p59519 a b)
theorem p60371 : (c10095 a b) = (c7713 a b) := tc_sym (p60370 a b)
theorem p60372 : (c7713 a b) = (c10095 a b) := tc_sym (p60371 a b)
theorem p60373 : (c10110 a b) = (c5700 a b) := tc_col a b (p60372 a b) (p59627 a b) (p59517 a b)
theorem p60374 : (c5700 a b) = (c10110 a b) := tc_sym (p60373 a b)
theorem p60375 : (c10110 a b) = (c5700 a b) := tc_sym (p60374 a b)
theorem p60376 : (c5700 a b) = (c10110 a b) := tc_sym (p60375 a b)
theorem p60377 : (c5700 a b) * TCGen.eval a b TCGen.A = (c9923 a b) := tc_cong a b (p60376 a b) (p59625 a b) rfl
theorem p60378 : (c9923 a b) * TCGen.eval a b TCGen.a = (c5700 a b) := tc_inv a b (p60377 a b)
theorem p60379 : (c5700 a b) = (c10110 a b) := tc_sym (p60375 a b)
theorem p60380 : (c5700 a b) * TCGen.eval a b TCGen.b = (c7713 a b) := tc_cong a b (p60379 a b) (p59626 a b) rfl
theorem p60381 : (c7713 a b) * TCGen.eval a b TCGen.B = (c5700 a b) := tc_inv a b (p60380 a b)
theorem p60382 : (c9905 a b) * TCGen.eval a b TCGen.a = (c7439 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c845 a b)) (p2482 a b)) (p54285 a b)) (p60367 a b)) (p58682 a b)) (p57428 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c845 a b)) (p2481 a b)) (p41216 a b)) (p7527 a b)) (p13623 a b)) (p7448 a b)) (p8285 a b)) (p12446 a b)) (p12443 a b)) (p39132 a b)) (p33488 a b)) rfl
theorem p60383 : (c7439 a b) * TCGen.eval a b TCGen.A = (c9905 a b) := tc_inv a b (p60382 a b)
theorem p60384 : (c10142 a b) * TCGen.eval a b TCGen.B = (c9663 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c845 a b)) (p2482 a b)) (p54288 a b)) (p60381 a b)) (p36145 a b)) (p57420 a b)) (p57337 a b)) (p60085 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c845 a b)) (p52412 a b)) (p7531 a b)) (p41217 a b)) (p52436 a b)) (p52441 a b)) (p20054 a b)) (p42523 a b)) (p59015 a b)) rfl
theorem p60385 : (c9663 a b) * TCGen.eval a b TCGen.b = (c10142 a b) := tc_inv a b (p60384 a b)
theorem p60386 : (c8301 a b) * TCGen.eval a b TCGen.a = (c10192 a b) := rfl
theorem p60387 : (c10192 a b) * TCGen.eval a b TCGen.A = (c8301 a b) := tc_inv a b (p60386 a b)
theorem p60389 : (c7362 a b) * TCGen.eval a b TCGen.a = (c7330 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c846 a b)) (p54285 a b)) (p60367 a b)) (p58682 a b)) (p57428 a b)) (p57430 a b)) (p32224 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c846 a b)) (p54288 a b)) (p60381 a b)) (p60377 a b)) (p57561 a b)) (p58799 a b)) rfl
theorem p60390 : (c7330 a b) * TCGen.eval a b TCGen.A = (c7362 a b) := tc_inv a b (p60389 a b)
theorem p60391 : (c9905 a b) * TCGen.eval a b TCGen.B = (c10193 a b) := rfl
theorem p60392 : (c10193 a b) * TCGen.eval a b TCGen.b = (c9905 a b) := tc_inv a b (p60391 a b)
theorem p60393 : (c10193 a b) * TCGen.eval a b TCGen.B = (c10194 a b) := rfl
theorem p60394 : (c10194 a b) * TCGen.eval a b TCGen.b = (c10193 a b) := tc_inv a b (p60393 a b)
theorem p60395 : (c10194 a b) * TCGen.eval a b TCGen.a = (c10195 a b) := rfl
theorem p60396 : (c10195 a b) * TCGen.eval a b TCGen.A = (c10194 a b) := tc_inv a b (p60395 a b)
theorem p60397 : (c10195 a b) * TCGen.eval a b TCGen.B = (c10196 a b) := rfl
theorem p60398 : (c10196 a b) * TCGen.eval a b TCGen.b = (c10195 a b) := tc_inv a b (p60397 a b)
theorem p60399 : (c10196 a b) * TCGen.eval a b TCGen.B = (c9923 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c846 a b)) (p54285 a b)) (p23312 a b)) (p39554 a b)) (p57428 a b)) (p60391 a b)) (p60393 a b)) (p60395 a b)) (p60397 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c846 a b)) (p2484 a b)) (p36144 a b)) (p60377 a b)) rfl
theorem p60400 : (c9923 a b) * TCGen.eval a b TCGen.b = (c10196 a b) := tc_inv a b (p60399 a b)
theorem p60401 : (c10192 a b) * TCGen.eval a b TCGen.a = (c10197 a b) := rfl
theorem p60402 : (c10197 a b) * TCGen.eval a b TCGen.A = (c10192 a b) := tc_inv a b (p60401 a b)
theorem p60403 : (c10197 a b) * TCGen.eval a b TCGen.a = (c8756 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c846 a b)) (p54285 a b)) (p23313 a b)) (p54272 a b)) (p52412 a b)) (p7679 a b)) (p48722 a b)) (p4516 a b)) (p42466 a b)) (p60386 a b)) (p60401 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c846 a b)) (p54288 a b)) (p34124 a b)) (p37928 a b)) (p51362 a b)) (p46440 a b)) rfl
theorem p60404 : (c8756 a b) * TCGen.eval a b TCGen.A = (c10197 a b) := tc_inv a b (p60403 a b)
theorem p60405 : (c8562 a b) * TCGen.eval a b TCGen.A = (c10198 a b) := rfl
theorem p60406 : (c10198 a b) * TCGen.eval a b TCGen.a = (c8562 a b) := tc_inv a b (p60405 a b)
theorem p60408 : (c8398 a b) * TCGen.eval a b TCGen.B = (c10103 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c846 a b)) (p54285 a b)) (p23313 a b)) (p54278 a b)) (p6362 a b)) (p6363 a b)) (p42261 a b)) (p41303 a b)) (p45786 a b)) (p45785 a b)) (p43325 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c846 a b)) (p54285 a b)) (p60367 a b)) (p60357 a b)) (p59560 a b)) (p59561 a b)) rfl
theorem p60409 : (c10103 a b) * TCGen.eval a b TCGen.b = (c8398 a b) := tc_inv a b (p60408 a b)
theorem p60410 : (c10004 a b) * TCGen.eval a b TCGen.a = (c8756 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c846 a b)) (p54285 a b)) (p60367 a b)) (p60357 a b)) (p60409 a b)) (p43327 a b)) (p43329 a b)) (p9062 a b)) (p47911 a b)) (p47915 a b)) (p47917 a b)) (p5399 a b)) (p58442 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c846 a b)) (p54288 a b)) (p60350 a b)) (p46440 a b)) rfl
theorem p60411 : (c10004 a b) = (c10197 a b) := tc_col_i a b (p60410 a b) (p60404 a b) rfl
theorem p60412 : (c10197 a b) = (c10004 a b) := tc_sym (p60411 a b)
theorem p60413 : (c10004 a b) = (c10197 a b) := tc_sym (p60412 a b)
theorem p60414 : (c10004 a b) * TCGen.eval a b TCGen.a = (c8756 a b) := tc_cong a b (p60413 a b) (p60403 a b) rfl
theorem p60415 : (c8756 a b) * TCGen.eval a b TCGen.A = (c10004 a b) := tc_inv a b (p60414 a b)
theorem p60416 : (c10004 a b) = (c10197 a b) := tc_sym (p60412 a b)
theorem p60417 : (c10005 a b) = (c10192 a b) := tc_col a b (p60416 a b) (p58444 a b) (p60402 a b)
theorem p60418 : (c10192 a b) = (c10005 a b) := tc_sym (p60417 a b)
theorem p60419 : (c10005 a b) = (c10192 a b) := tc_sym (p60418 a b)
theorem p60420 : (c10005 a b) * TCGen.eval a b TCGen.A = (c8301 a b) := tc_cong a b (p60419 a b) (p60387 a b) rfl
theorem p60422 : (c10100 a b) * TCGen.eval a b TCGen.b = (c10199 a b) := rfl
theorem p60423 : (c10199 a b) * TCGen.eval a b TCGen.B = (c10100 a b) := tc_inv a b (p60422 a b)
theorem p60424 : (c10199 a b) * TCGen.eval a b TCGen.A = (c2305 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c846 a b)) (p54285 a b)) (p60367 a b)) (p60357 a b)) (p59559 a b)) (p59599 a b)) (p60422 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c846 a b)) (p2484 a b)) (p57420 a b)) (p57337 a b)) (p57317 a b)) (p57338 a b)) (p57342 a b)) (p56742 a b)) (p56738 a b)) (p7304 a b)) rfl
theorem p60425 : (c2305 a b) * TCGen.eval a b TCGen.a = (c10199 a b) := tc_inv a b (p60424 a b)
theorem p60426 : (c9889 a b) * TCGen.eval a b TCGen.a = (c10196 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c847 a b)) (p57420 a b)) (p57337 a b)) (p57318 a b)) (p57304 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c847 a b)) (p36144 a b)) (p60377 a b)) (p60400 a b)) rfl
theorem p60427 : (c10196 a b) * TCGen.eval a b TCGen.A = (c9889 a b) := tc_inv a b (p60426 a b)
theorem p60428 : (c10142 a b) * TCGen.eval a b TCGen.A = (c10200 a b) := rfl
theorem p60429 : (c10200 a b) * TCGen.eval a b TCGen.a = (c10142 a b) := tc_inv a b (p60428 a b)
theorem p60431 : (c2299 a b) * TCGen.eval a b TCGen.B = (c8951 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c847 a b)) (p57420 a b)) (p57337 a b)) (p60085 a b)) (p60083 a b)) (p7293 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c847 a b)) (p36144 a b)) (p60380 a b)) (p34124 a b)) (p12459 a b)) (p12488 a b)) (p47699 a b)) rfl
theorem p60432 : (c8951 a b) * TCGen.eval a b TCGen.b = (c2299 a b) := tc_inv a b (p60431 a b)
theorem p60433 : (c3344 a b) * TCGen.eval a b TCGen.a = (c10201 a b) := rfl
theorem p60434 : (c10201 a b) * TCGen.eval a b TCGen.A = (c3344 a b) := tc_inv a b (p60433 a b)
theorem p60435 : (c10201 a b) * TCGen.eval a b TCGen.a = (c10202 a b) := rfl
theorem p60437 : (c10202 a b) * TCGen.eval a b TCGen.a = (c3343 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c847 a b)) (p57420 a b)) (p36151 a b)) (p36147 a b)) (p36105 a b)) (p42588 a b)) (p32212 a b)) (p48451 a b)) (p10810 a b)) (p60433 a b)) (p60435 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c847 a b)) (p36144 a b)) (p60377 a b)) (p57562 a b)) (p59163 a b)) (p23215 a b)) rfl
theorem p60439 : (c8147 a b) * TCGen.eval a b TCGen.a = (c8565 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c847 a b)) (p57420 a b)) (p54335 a b)) (p59014 a b)) (p42524 a b)) (p21547 a b)) (p41662 a b)) (p41475 a b)) (p41416 a b)) (p23472 a b)) (p41596 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c847 a b)) (p36144 a b)) (p60377 a b)) (p57561 a b)) (p57559 a b)) (p53974 a b)) rfl
theorem p60440 : (c8147 a b) = (c9809 a b) := tc_col_i a b (p60439 a b) (p56338 a b) rfl
theorem p60441 : (c9809 a b) = (c8147 a b) := tc_sym (p60440 a b)
theorem p60442 : (c8147 a b) = (c9809 a b) := tc_sym (p60441 a b)
theorem p60443 : (c8147 a b) * TCGen.eval a b TCGen.a = (c8565 a b) := tc_cong a b (p60442 a b) (p56337 a b) rfl
theorem p60444 : (c8565 a b) * TCGen.eval a b TCGen.A = (c8147 a b) := tc_inv a b (p60443 a b)
theorem p60445 : (c8147 a b) = (c9809 a b) := tc_sym (p60441 a b)
theorem p60446 : (c8147 a b) * TCGen.eval a b TCGen.A = (c9808 a b) := tc_cong a b (p60445 a b) (p56336 a b) rfl
theorem p60447 : (c9808 a b) * TCGen.eval a b TCGen.a = (c8147 a b) := tc_inv a b (p60446 a b)
theorem p60448 : (c7870 a b) * TCGen.eval a b TCGen.A = (c8563 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c847 a b)) (p57420 a b)) (p54335 a b)) (p54333 a b)) (p60316 a b)) (p56271 a b)) (p37680 a b)) (p16756 a b)) (p38588 a b)) (p32900 a b)) (p38549 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c847 a b)) (p2485 a b)) (p54285 a b)) (p23312 a b)) (p51019 a b)) (p58880 a b)) rfl
theorem p60449 : (c8563 a b) * TCGen.eval a b TCGen.a = (c7870 a b) := tc_inv a b (p60448 a b)
theorem p60450 : (c10199 a b) * TCGen.eval a b TCGen.b = (c10203 a b) := rfl
theorem p60452 : (c10203 a b) * TCGen.eval a b TCGen.A = (c10204 a b) := rfl
theorem p60454 : (c10204 a b) * TCGen.eval a b TCGen.B = (c5718 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c847 a b)) (p57420 a b)) (p54335 a b)) (p54333 a b)) (p54331 a b)) (p60322 a b)) (p54359 a b)) (p54357 a b)) (p51757 a b)) (p60425 a b)) (p60450 a b)) (p60452 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c847 a b)) (p36144 a b)) (p22766 a b)) (p22768 a b)) (p51106 a b)) rfl
theorem p60455 : (c5718 a b) * TCGen.eval a b TCGen.b = (c10204 a b) := tc_inv a b (p60454 a b)
theorem p60456 : (c10195 a b) * TCGen.eval a b TCGen.b = (c9922 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c847 a b)) (p57420 a b)) (p54335 a b)) (p60385 a b)) (p60084 a b)) (p57318 a b)) (p57280 a b)) (p16341 a b)) (p57301 a b)) (p60426 a b)) (p60398 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c847 a b)) (p2485 a b)) (p54288 a b)) (p60381 a b)) (p60377 a b)) (p57561 a b)) rfl
theorem p60457 : (c10195 a b) = (c7330 a b) := tc_col_i a b (p60456 a b) (p58799 a b) rfl
theorem p60458 : (c7330 a b) = (c10195 a b) := tc_sym (p60457 a b)
theorem p60459 : (c10195 a b) = (c7330 a b) := tc_sym (p60458 a b)
theorem p60460 : (c7330 a b) = (c10195 a b) := tc_sym (p60459 a b)
theorem p60461 : (c7362 a b) = (c10194 a b) := tc_col a b (p60460 a b) (p60390 a b) (p60396 a b)
theorem p60462 : (c10194 a b) = (c7362 a b) := tc_sym (p60461 a b)
theorem p60463 : (c7330 a b) = (c10195 a b) := tc_sym (p60459 a b)
theorem p60464 : (c7330 a b) * TCGen.eval a b TCGen.B = (c10196 a b) := tc_cong a b (p60463 a b) (p60397 a b) rfl
theorem p60465 : (c10196 a b) * TCGen.eval a b TCGen.b = (c7330 a b) := tc_inv a b (p60464 a b)
theorem p60466 : (c7362 a b) = (c10194 a b) := tc_sym (p60462 a b)
theorem p60467 : (c7362 a b) * TCGen.eval a b TCGen.b = (c10193 a b) := tc_cong a b (p60466 a b) (p60394 a b) rfl
theorem p60468 : (c10193 a b) * TCGen.eval a b TCGen.B = (c7362 a b) := tc_inv a b (p60467 a b)
theorem p60469 : (c10196 a b) * TCGen.eval a b TCGen.a = (c10205 a b) := rfl
theorem p60470 : (c10205 a b) * TCGen.eval a b TCGen.A = (c10196 a b) := tc_inv a b (p60469 a b)
theorem p60472 : (c10179 a b) * TCGen.eval a b TCGen.b = (c10206 a b) := rfl
theorem p60473 : (c10206 a b) * TCGen.eval a b TCGen.B = (c10179 a b) := tc_inv a b (p60472 a b)
theorem p60474 : (c10206 a b) * TCGen.eval a b TCGen.a = (c8211 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c848 a b)) (p2487 a b)) (p57420 a b)) (p54335 a b)) (p59014 a b)) (p60270 a b)) (p60472 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c848 a b)) (p36105 a b)) (p10812 a b)) (p48450 a b)) (p32214 a b)) (p44352 a b)) rfl
theorem p60475 : (c8211 a b) * TCGen.eval a b TCGen.A = (c10206 a b) := tc_inv a b (p60474 a b)
theorem p60476 : (c9889 a b) * TCGen.eval a b TCGen.A = (c10207 a b) := rfl
theorem p60477 : (c10207 a b) * TCGen.eval a b TCGen.a = (c9889 a b) := tc_inv a b (p60476 a b)
theorem p60479 : (c10205 a b) * TCGen.eval a b TCGen.b = (c10208 a b) := rfl
theorem p60480 : (c10208 a b) * TCGen.eval a b TCGen.B = (c10205 a b) := tc_inv a b (p60479 a b)
theorem p60481 : (c10208 a b) * TCGen.eval a b TCGen.A = (c10209 a b) := rfl
theorem p60482 : (c10209 a b) * TCGen.eval a b TCGen.a = (c10208 a b) := tc_inv a b (p60481 a b)
theorem p60483 : (c10209 a b) * TCGen.eval a b TCGen.b = (c5881 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c848 a b)) (p2487 a b)) (p36144 a b)) (p60377 a b)) (p60400 a b)) (p60469 a b)) (p60479 a b)) (p60481 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c848 a b)) (p36105 a b)) (p42588 a b)) (p32211 a b)) (p32209 a b)) (p29361 a b)) (p14384 a b)) (p60006 a b)) (p23488 a b)) rfl
theorem p60484 : (c5881 a b) * TCGen.eval a b TCGen.B = (c10209 a b) := tc_inv a b (p60483 a b)
theorem p60485 : (c10080 a b) * TCGen.eval a b TCGen.a = (c10210 a b) := rfl
theorem p60486 : (c10210 a b) * TCGen.eval a b TCGen.A = (c10080 a b) := tc_inv a b (p60485 a b)
theorem p60487 : (c10210 a b) * TCGen.eval a b TCGen.B = (c10211 a b) := rfl
theorem p60489 : (c10211 a b) * TCGen.eval a b TCGen.a = (c8626 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c856 a b)) (p47461 a b)) (p7068 a b)) (p47448 a b)) (p7260 a b)) (p7605 a b)) (p59170 a b)) (p60485 a b)) (p60487 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c856 a b)) (p2508 a b)) (p4788 a b)) (p30945 a b)) (p37139 a b)) (p4537 a b)) (p37129 a b)) (p45063 a b)) rfl
theorem p60491 : (c9820 a b) * TCGen.eval a b TCGen.a = (c10212 a b) := rfl
theorem p60492 : (c10212 a b) * TCGen.eval a b TCGen.A = (c9820 a b) := tc_inv a b (p60491 a b)
theorem p60493 : (c10212 a b) * TCGen.eval a b TCGen.b = (c8744 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c857 a b)) (p22282 a b)) (p7745 a b)) (p2731 a b)) (p7735 a b)) (p42742 a b)) (p5379 a b)) (p53306 a b)) (p56374 a b)) (p60491 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c857 a b)) (p4437 a b)) (p1352 a b)) (p12052 a b)) (p14002 a b)) (p46231 a b)) (p46233 a b)) rfl
theorem p60494 : (c8744 a b) * TCGen.eval a b TCGen.B = (c10212 a b) := tc_inv a b (p60493 a b)
theorem p60495 : (c8771 a b) * TCGen.eval a b TCGen.a = (c10140 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c860 a b)) (p27226 a b)) (p43916 a b)) (p46484 a b)) (p46482 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c860 a b)) (p2517 a b)) (p17319 a b)) (p17316 a b)) (p27217 a b)) (p27215 a b)) (p27212 a b)) (p60076 a b)) rfl
theorem p60496 : (c10140 a b) * TCGen.eval a b TCGen.A = (c8771 a b) := tc_inv a b (p60495 a b)
theorem p60497 : (c8770 a b) * TCGen.eval a b TCGen.a = (c8360 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c860 a b)) (p27226 a b)) (p43916 a b)) (p46484 a b)) (p60081 a b)) (p60080 a b)) (p46482 a b)) (p46480 a b)) (p46478 a b)) (p46477 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c860 a b)) (p27226 a b)) (p27228 a b)) (p42926 a b)) (p58988 a b)) (p58987 a b)) (p42928 a b)) rfl
theorem p60498 : (c8360 a b) * TCGen.eval a b TCGen.A = (c8770 a b) := tc_inv a b (p60497 a b)
theorem p60499 : (c8719 a b) * TCGen.eval a b TCGen.B = (c2504 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c861 a b)) (p20920 a b)) (p43969 a b)) (p13972 a b)) (p44003 a b)) (p50177 a b)) (p50179 a b)) (p52473 a b)) (p45895 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c861 a b)) (p10447 a b)) (p8196 a b)) (p8194 a b)) rfl
theorem p60500 : (c8719 a b) = (c7211 a b) := tc_col_i a b (p60499 a b) (p58346 a b) rfl
theorem p60501 : (c7211 a b) = (c8719 a b) := tc_sym (p60500 a b)
theorem p60502 : (c8719 a b) = (c7211 a b) := tc_sym (p60501 a b)
theorem p60503 : (c7211 a b) = (c8719 a b) := tc_sym (p60502 a b)
theorem p60504 : (c7211 a b) * TCGen.eval a b TCGen.A = (c3191 a b) := tc_cong a b (p60503 a b) (p45893 a b) rfl
theorem p60505 : (c3191 a b) * TCGen.eval a b TCGen.a = (c7211 a b) := tc_inv a b (p60504 a b)
theorem p60506 : (c7211 a b) = (c8719 a b) := tc_sym (p60502 a b)
theorem p60507 : (c7211 a b) * TCGen.eval a b TCGen.b = (c8720 a b) := tc_cong a b (p60506 a b) (p45894 a b) rfl
theorem p60508 : (c8720 a b) * TCGen.eval a b TCGen.B = (c7211 a b) := tc_inv a b (p60507 a b)
theorem p60509 : (c8453 a b) * TCGen.eval a b TCGen.a = (c10213 a b) := rfl
theorem p60510 : (c10213 a b) * TCGen.eval a b TCGen.A = (c8453 a b) := tc_inv a b (p60509 a b)
theorem p60511 : (c10213 a b) * TCGen.eval a b TCGen.b = (c7287 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c861 a b)) (p20920 a b)) (p43986 a b)) (p43989 a b)) (p43994 a b)) (p60509 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c861 a b)) (p10447 a b)) (p20931 a b)) (p39508 a b)) (p39504 a b)) (p8571 a b)) (p30037 a b)) (p4455 a b)) (p4492 a b)) (p4508 a b)) (p31738 a b)) rfl
theorem p60513 : (c4489 a b) * TCGen.eval a b TCGen.a = (c7470 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c864 a b)) (p2532 a b)) (p2534 a b)) (p20839 a b)) (p9313 a b)) (p28602 a b)) (p8894 a b)) (p38327 a b)) (p10490 a b)) (p35567 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c864 a b)) (p9197 a b)) (p9345 a b)) (p9562 a b)) (p49868 a b)) (p9372 a b)) (p40537 a b)) rfl
theorem p60514 : (c4489 a b) = (c8190 a b) := tc_col_i a b (p60513 a b) (p41836 a b) rfl
theorem p60515 : (c8190 a b) = (c4489 a b) := tc_sym (p60514 a b)
theorem p60516 : (c4489 a b) = (c8190 a b) := tc_sym (p60515 a b)
theorem p60517 : (c4489 a b) * TCGen.eval a b TCGen.a = (c7470 a b) := tc_cong a b (p60516 a b) (p41837 a b) rfl
theorem p60518 : (c7470 a b) * TCGen.eval a b TCGen.A = (c4489 a b) := tc_inv a b (p60517 a b)
theorem p60519 : (c10035 a b) * TCGen.eval a b TCGen.A = (c8209 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c864 a b)) (p2532 a b)) (p9169 a b)) (p51127 a b)) (p40855 a b)) (p39546 a b)) (p11254 a b)) (p48779 a b)) (p55734 a b)) (p55724 a b)) (p58748 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c864 a b)) (p9197 a b)) (p9364 a b)) (p9372 a b)) (p40537 a b)) (p41981 a b)) rfl
theorem p60520 : (c8209 a b) * TCGen.eval a b TCGen.a = (c10035 a b) := tc_inv a b (p60519 a b)
theorem p60521 : (c7978 a b) * TCGen.eval a b TCGen.b = (c10214 a b) := rfl
theorem p60522 : (c10214 a b) * TCGen.eval a b TCGen.B = (c7978 a b) := tc_inv a b (p60521 a b)
theorem p60523 : (c10214 a b) * TCGen.eval a b TCGen.b = (c7962 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c865 a b)) (p2534 a b)) (p20839 a b)) (p9313 a b)) (p18438 a b)) (p8547 a b)) (p3411 a b)) (p10209 a b)) (p10358 a b)) (p15704 a b)) (p52208 a b)) (p60521 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c865 a b)) (p9328 a b)) (p9471 a b)) (p39583 a b)) (p39580 a b)) rfl
theorem p60524 : (c7962 a b) * TCGen.eval a b TCGen.B = (c10214 a b) := tc_inv a b (p60523 a b)
theorem p60525 : (c7978 a b) * TCGen.eval a b TCGen.B = (c9901 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c865 a b)) (p2534 a b)) (p20839 a b)) (p9399 a b)) (p37187 a b)) (p8547 a b)) (p3411 a b)) (p10309 a b)) (p10355 a b)) (p15704 a b)) (p52208 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c865 a b)) (p9169 a b)) (p9468 a b)) (p39583 a b)) (p39580 a b)) (p59514 a b)) rfl
theorem p60526 : (c9901 a b) * TCGen.eval a b TCGen.b = (c7978 a b) := tc_inv a b (p60525 a b)
theorem p60527 : (c10143 a b) * TCGen.eval a b TCGen.a = (c1269 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c865 a b)) (p2534 a b)) (p38259 a b)) (p2425 a b)) (p51600 a b)) (p59827 a b)) (p58998 a b)) (p59861 a b)) (p60086 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c865 a b)) (p9328 a b)) (p9330 a b)) (p28762 a b)) (p4348 a b)) (p4350 a b)) (p4352 a b)) (p25990 a b)) rfl
theorem p60528 : (c10143 a b) = (c8349 a b) := tc_col_i a b (p60527 a b) (p42877 a b) rfl
theorem p60529 : (c8349 a b) = (c10143 a b) := tc_sym (p60528 a b)
theorem p60530 : (c10143 a b) = (c8349 a b) := tc_sym (p60529 a b)
theorem p60531 : (c8349 a b) = (c10143 a b) := tc_sym (p60530 a b)
theorem p60532 : (c8349 a b) * TCGen.eval a b TCGen.b = (c10144 a b) := tc_cong a b (p60531 a b) (p60088 a b) rfl
theorem p60533 : (c10144 a b) * TCGen.eval a b TCGen.B = (c8349 a b) := tc_inv a b (p60532 a b)
theorem p60534 : (c8349 a b) = (c10143 a b) := tc_sym (p60530 a b)
theorem p60535 : (c8349 a b) * TCGen.eval a b TCGen.B = (c10127 a b) := tc_cong a b (p60534 a b) (p60087 a b) rfl
theorem p60536 : (c10127 a b) * TCGen.eval a b TCGen.b = (c8349 a b) := tc_inv a b (p60535 a b)
theorem p60537 : (c2678 a b) * TCGen.eval a b TCGen.a = (c2774 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c865 a b)) (p2534 a b)) (p38259 a b)) (p2425 a b)) (p49921 a b)) (p56408 a b)) (p50093 a b)) (p50086 a b)) (p9515 a b)) (p30036 a b)) (p8704 a b)) (p8890 a b)) (p8888 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c865 a b)) (p9169 a b)) (p9171 a b)) (p9173 a b)) rfl
theorem p60538 : (c2774 a b) * TCGen.eval a b TCGen.A = (c2678 a b) := tc_inv a b (p60537 a b)
theorem p60539 : (c8289 a b) * TCGen.eval a b TCGen.b = (c1487 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c869 a b)) (p2546 a b)) (p2548 a b)) (p20868 a b)) (p7674 a b)) (p52087 a b)) (p52100 a b)) (p40197 a b)) (p42433 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c869 a b)) (p3953 a b)) (p4200 a b)) (p4492 a b)) rfl
theorem p60540 : (c8289 a b) = (c1486 a b) := tc_col_i a b (p60539 a b) (p4490 a b) rfl
theorem p60541 : (c1486 a b) = (c8289 a b) := tc_sym (p60540 a b)
theorem p60542 : (c8289 a b) = (c1486 a b) := tc_sym (p60541 a b)
theorem p60543 : (c1486 a b) = (c8289 a b) := tc_sym (p60542 a b)
theorem p60544 : (c1486 a b) * TCGen.eval a b TCGen.a = (c8290 a b) := tc_cong a b (p60543 a b) (p42435 a b) rfl
theorem p60545 : (c8290 a b) * TCGen.eval a b TCGen.A = (c1486 a b) := tc_inv a b (p60544 a b)
theorem p60546 : (c1486 a b) = (c8289 a b) := tc_sym (p60542 a b)
theorem p60547 : (c1486 a b) * TCGen.eval a b TCGen.A = (c6275 a b) := tc_cong a b (p60546 a b) (p42434 a b) rfl
theorem p60548 : (c6275 a b) * TCGen.eval a b TCGen.a = (c1486 a b) := tc_inv a b (p60547 a b)
theorem p60549 : (c10203 a b) * TCGen.eval a b TCGen.b = (c7790 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c869 a b)) (p2546 a b)) (p2548 a b)) (p20868 a b)) (p51748 a b)) (p7307 a b)) (p60425 a b)) (p60450 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c869 a b)) (p3953 a b)) (p4211 a b)) (p2471 a b)) (p25476 a b)) (p36689 a b)) (p16725 a b)) (p37323 a b)) (p37321 a b)) rfl
theorem p60550 : (c7790 a b) * TCGen.eval a b TCGen.B = (c10203 a b) := tc_inv a b (p60549 a b)
theorem p60551 : (c10052 a b) * TCGen.eval a b TCGen.B = (c4957 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c869 a b)) (p2546 a b)) (p4185 a b)) (p34198 a b)) (p4355 a b)) (p3897 a b)) (p3899 a b)) (p58813 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c869 a b)) (p3546 a b)) (p2473 a b)) (p4210 a b)) (p4200 a b)) (p4456 a b)) (p9516 a b)) (p4443 a b)) (p16954 a b)) rfl
theorem p60552 : (c10052 a b) = (c7198 a b) := tc_col_i a b (p60551 a b) (p30538 a b) rfl
theorem p60553 : (c7198 a b) = (c10052 a b) := tc_sym (p60552 a b)
theorem p60554 : (c10052 a b) = (c7198 a b) := tc_sym (p60553 a b)
theorem p60555 : (c7198 a b) = (c10052 a b) := tc_sym (p60554 a b)
theorem p60556 : (c10048 a b) = (c10053 a b) := tc_col a b (p60555 a b) (p58842 a b) (p58815 a b)
theorem p60557 : (c10053 a b) = (c10048 a b) := tc_sym (p60556 a b)
theorem p60558 : (c7198 a b) = (c10052 a b) := tc_sym (p60554 a b)
theorem p60559 : (c7198 a b) * TCGen.eval a b TCGen.b = (c1304 a b) := tc_cong a b (p60558 a b) (p58814 a b) rfl
theorem p60560 : (c1304 a b) * TCGen.eval a b TCGen.B = (c7198 a b) := tc_inv a b (p60559 a b)
theorem p60561 : (c10048 a b) = (c10053 a b) := tc_sym (p60557 a b)
theorem p60562 : (c10049 a b) = (c10054 a b) := tc_col a b (p60561 a b) (p58805 a b) (p58817 a b)
theorem p60563 : (c10054 a b) = (c10049 a b) := tc_sym (p60562 a b)
theorem p60564 : (c10049 a b) = (c10054 a b) := tc_sym (p60563 a b)
theorem p60565 : (c10049 a b) * TCGen.eval a b TCGen.B = (c5781 a b) := tc_cong a b (p60564 a b) (p58961 a b) rfl
theorem p60566 : (c5781 a b) * TCGen.eval a b TCGen.b = (c10049 a b) := tc_inv a b (p60565 a b)
theorem p60567 : (c9810 a b) * TCGen.eval a b TCGen.a = (c10215 a b) := rfl
theorem p60568 : (c10215 a b) * TCGen.eval a b TCGen.A = (c9810 a b) := tc_inv a b (p60567 a b)
theorem p60569 : (c10215 a b) * TCGen.eval a b TCGen.b = (c10216 a b) := rfl
theorem p60570 : (c10216 a b) * TCGen.eval a b TCGen.B = (c10215 a b) := tc_inv a b (p60569 a b)
theorem p60571 : (c10216 a b) * TCGen.eval a b TCGen.b = (c8224 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c870 a b)) (p2548 a b)) (p20868 a b)) (p51748 a b)) (p7307 a b)) (p51756 a b)) (p56342 a b)) (p60567 a b)) (p60569 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c870 a b)) (p4185 a b)) (p34198 a b)) (p47700 a b)) rfl
theorem p60572 : (c8224 a b) * TCGen.eval a b TCGen.B = (c10216 a b) := tc_inv a b (p60571 a b)
theorem p60573 : (c10215 a b) * TCGen.eval a b TCGen.B = (c8225 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c870 a b)) (p2548 a b)) (p20871 a b)) (p36377 a b)) (p7307 a b)) (p7305 a b)) (p56339 a b)) (p60567 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c870 a b)) (p3895 a b)) (p4354 a b)) (p47700 a b)) (p42044 a b)) rfl
theorem p60574 : (c8225 a b) * TCGen.eval a b TCGen.b = (c10215 a b) := tc_inv a b (p60573 a b)
theorem p60575 : (c9570 a b) * TCGen.eval a b TCGen.a = (c8767 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c870 a b)) (p2548 a b)) (p20868 a b)) (p21064 a b)) (p8334 a b)) (p49114 a b)) (p10089 a b)) (p10087 a b)) (p59609 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c870 a b)) (p4185 a b)) (p4187 a b)) (p4041 a b)) (p43168 a b)) (p3795 a b)) (p45225 a b)) (p46469 a b)) rfl
theorem p60576 : (c8767 a b) * TCGen.eval a b TCGen.A = (c9570 a b) := tc_inv a b (p60575 a b)
theorem p60577 : (c10201 a b) * TCGen.eval a b TCGen.b = (c1303 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c870 a b)) (p2548 a b)) (p20868 a b)) (p21064 a b)) (p44414 a b)) (p60060 a b)) (p38106 a b)) (p38104 a b)) (p9949 a b)) (p9918 a b)) (p9885 a b)) (p10812 a b)) (p10810 a b)) (p60433 a b)) (path_step a b (path_step a b (path_nil a b (c870 a b)) (p3895 a b)) (p3897 a b)) rfl
theorem p60578 : (c10201 a b) = (c1304 a b) := tc_col_i a b (p60577 a b) (p3899 a b) rfl
theorem p60579 : (c1304 a b) = (c10201 a b) := tc_sym (p60578 a b)
theorem p60580 : (c10201 a b) = (c1304 a b) := tc_sym (p60579 a b)
theorem p60581 : (c1304 a b) = (c10201 a b) := tc_sym (p60580 a b)
theorem p60582 : (c1305 a b) = (c10202 a b) := tc_col a b (p60581 a b) (p3901 a b) (p60435 a b)
theorem p60583 : (c10202 a b) = (c1305 a b) := tc_sym (p60582 a b)
theorem p60584 : (c1304 a b) = (c10201 a b) := tc_sym (p60580 a b)
theorem p60585 : (c1304 a b) * TCGen.eval a b TCGen.A = (c3344 a b) := tc_cong a b (p60584 a b) (p60434 a b) rfl
theorem p60586 : (c3344 a b) * TCGen.eval a b TCGen.a = (c1304 a b) := tc_inv a b (p60585 a b)
theorem p60587 : (c1305 a b) = (c10202 a b) := tc_sym (p60583 a b)
theorem p60588 : (c1305 a b) * TCGen.eval a b TCGen.a = (c3343 a b) := tc_cong a b (p60587 a b) (p60437 a b) rfl
theorem p60589 : (c3343 a b) * TCGen.eval a b TCGen.A = (c1305 a b) := tc_inv a b (p60588 a b)
theorem p60590 : (c10033 a b) * TCGen.eval a b TCGen.a = (c9742 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c876 a b)) (p42638 a b)) (p42640 a b)) (p42642 a b)) (p58746 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c876 a b)) (p2563 a b)) (p44230 a b)) (p55427 a b)) rfl
theorem p60591 : (c9742 a b) * TCGen.eval a b TCGen.A = (c10033 a b) := tc_inv a b (p60590 a b)
theorem p60592 : (c10113 a b) * TCGen.eval a b TCGen.a = (c8536 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c876 a b)) (p42638 a b)) (p42766 a b)) (p47335 a b)) (p47006 a b)) (p59628 a b)) (p59637 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c876 a b)) (p2562 a b)) (p2571 a b)) (p29177 a b)) (p44306 a b)) (p49992 a b)) rfl
theorem p60593 : (c8536 a b) * TCGen.eval a b TCGen.A = (c10113 a b) := tc_inv a b (p60592 a b)
theorem p60594 : (c995 a b) * TCGen.eval a b TCGen.a = (c10132 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c876 a b)) (p42638 a b)) (p48630 a b)) (p42709 a b)) (p2975 a b)) (p2977 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c876 a b)) (p2562 a b)) (p2571 a b)) (p29177 a b)) (p13292 a b)) (p13294 a b)) (p16758 a b)) (p16756 a b)) (p16753 a b)) (p37332 a b)) (p59826 a b)) rfl
theorem p60595 : (c10132 a b) * TCGen.eval a b TCGen.A = (c995 a b) := tc_inv a b (p60594 a b)
theorem p60596 : (c9726 a b) * TCGen.eval a b TCGen.a = (c8772 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c876 a b)) (p42638 a b)) (p48630 a b)) (p54670 a b)) (p54730 a b)) (p54729 a b)) (p54672 a b)) (p55004 a b)) (p59555 a b)) (p59554 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c876 a b)) (p42638 a b)) (p42766 a b)) (p42768 a b)) (p52040 a b)) (p52039 a b)) (p57237 a b)) rfl
theorem p60597 : (c9726 a b) = (c10141 a b) := tc_col_i a b (p60596 a b) (p60081 a b) rfl
theorem p60598 : (c10141 a b) = (c9726 a b) := tc_sym (p60597 a b)
theorem p60599 : (c9726 a b) = (c10141 a b) := tc_sym (p60598 a b)
theorem p60600 : (c9726 a b) * TCGen.eval a b TCGen.a = (c8772 a b) := tc_cong a b (p60599 a b) (p60080 a b) rfl
theorem p60601 : (c8772 a b) * TCGen.eval a b TCGen.A = (c9726 a b) := tc_inv a b (p60600 a b)
theorem p60602 : (c9726 a b) = (c10141 a b) := tc_sym (p60598 a b)
theorem p60603 : (c10101 a b) = (c10140 a b) := tc_col a b (p60602 a b) (p59555 a b) (p60079 a b)
theorem p60604 : (c10140 a b) = (c10101 a b) := tc_sym (p60603 a b)
theorem p60605 : (c10101 a b) = (c10140 a b) := tc_sym (p60604 a b)
theorem p60606 : (c10101 a b) * TCGen.eval a b TCGen.A = (c8771 a b) := tc_cong a b (p60605 a b) (p60496 a b) rfl
theorem p60607 : (c8771 a b) * TCGen.eval a b TCGen.a = (c10101 a b) := tc_inv a b (p60606 a b)
theorem p60608 : (c10101 a b) = (c10140 a b) := tc_sym (p60604 a b)
theorem p60609 : (c10101 a b) * TCGen.eval a b TCGen.B = (c6738 a b) := tc_cong a b (p60608 a b) (p60077 a b) rfl
theorem p60610 : (c6738 a b) * TCGen.eval a b TCGen.b = (c10101 a b) := tc_inv a b (p60609 a b)
theorem p60611 : (c8771 a b) * TCGen.eval a b TCGen.b = (c10190 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c876 a b)) (p42638 a b)) (p42766 a b)) (p42768 a b)) (p57237 a b)) (p46482 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c876 a b)) (p2562 a b)) (p29169 a b)) (p7301 a b)) (p7299 a b)) (p9721 a b)) (p36527 a b)) (p4350 a b)) (p37946 a b)) (p60339 a b)) (p60332 a b)) rfl
theorem p60612 : (c10190 a b) * TCGen.eval a b TCGen.B = (c8771 a b) := tc_inv a b (p60611 a b)
theorem p60613 : (c9742 a b) * TCGen.eval a b TCGen.a = (c10217 a b) := rfl
theorem p60614 : (c10217 a b) * TCGen.eval a b TCGen.A = (c9742 a b) := tc_inv a b (p60613 a b)
theorem p60616 : (c10108 a b) * TCGen.eval a b TCGen.B = (c7547 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c877 a b)) (p2565 a b)) (p43786 a b)) (p59613 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c877 a b)) (p44233 a b)) (p29177 a b)) (p37206 a b)) (p56233 a b)) rfl
theorem p60617 : (c10108 a b) = (c7548 a b) := tc_col_i a b (p60616 a b) (p33336 a b) rfl
theorem p60618 : (c7548 a b) = (c10108 a b) := tc_sym (p60617 a b)
theorem p60619 : (c10108 a b) = (c7548 a b) := tc_sym (p60618 a b)
theorem p60620 : (c7548 a b) = (c10108 a b) := tc_sym (p60619 a b)
theorem p60621 : (c7548 a b) * TCGen.eval a b TCGen.A = (c8463 a b) := tc_cong a b (p60620 a b) (p59614 a b) rfl
theorem p60622 : (c8463 a b) * TCGen.eval a b TCGen.a = (c7548 a b) := tc_inv a b (p60621 a b)
theorem p60623 : (c10217 a b) * TCGen.eval a b TCGen.a = (c10218 a b) := rfl
theorem p60625 : (c10218 a b) * TCGen.eval a b TCGen.a = (c10033 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c877 a b)) (p2565 a b)) (p2567 a b)) (p44225 a b)) (p55427 a b)) (p60613 a b)) (p60623 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c877 a b)) (p2564 a b)) (p51898 a b)) (p51900 a b)) (p48629 a b)) (p42640 a b)) (p59316 a b)) (p44684 a b)) (p58744 a b)) (p58746 a b)) rfl
theorem p60626 : (c10033 a b) * TCGen.eval a b TCGen.A = (c10218 a b) := tc_inv a b (p60625 a b)
theorem p60627 : (c10167 a b) * TCGen.eval a b TCGen.B = (c2884 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c877 a b)) (p2565 a b)) (p2567 a b)) (p44225 a b)) (p55431 a b)) (p59533 a b)) (p59556 a b)) (p59599 a b)) (p59612 a b)) (p37320 a b)) (p37322 a b)) (p60228 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c877 a b)) (p44233 a b)) (p29177 a b)) (p13292 a b)) (p9478 a b)) rfl
theorem p60628 : (c10167 a b) = (c7789 a b) := tc_col_i a b (p60627 a b) (p37316 a b) rfl
theorem p60629 : (c7789 a b) = (c10167 a b) := tc_sym (p60628 a b)
theorem p60630 : (c10167 a b) = (c7789 a b) := tc_sym (p60629 a b)
theorem p60631 : (c7789 a b) = (c10167 a b) := tc_sym (p60630 a b)
theorem p60632 : (c7790 a b) = (c10168 a b) := tc_col a b (p60631 a b) (p37318 a b) (p60230 a b)
theorem p60633 : (c10168 a b) = (c7790 a b) := tc_sym (p60632 a b)
theorem p60634 : (c7789 a b) = (c10167 a b) := tc_sym (p60630 a b)
theorem p60635 : (c7789 a b) * TCGen.eval a b TCGen.A = (c4883 a b) := tc_cong a b (p60634 a b) (p60229 a b) rfl
theorem p60636 : (c4883 a b) * TCGen.eval a b TCGen.a = (c7789 a b) := tc_inv a b (p60635 a b)
theorem p60637 : (c7790 a b) = (c10168 a b) := tc_sym (p60633 a b)
theorem p60638 : (c10100 a b) = (c10169 a b) := tc_col a b (p60637 a b) (p59611 a b) (p60232 a b)
theorem p60639 : (c10169 a b) = (c10100 a b) := tc_sym (p60638 a b)
theorem p60640 : (c7790 a b) = (c10168 a b) := tc_sym (p60633 a b)
theorem p60641 : (c10203 a b) = (c10170 a b) := tc_col a b (p60640 a b) (p60550 a b) (p60236 a b)
theorem p60642 : (c10170 a b) = (c10203 a b) := tc_sym (p60641 a b)
theorem p60643 : (c10203 a b) = (c10170 a b) := tc_sym (p60642 a b)
theorem p60644 : (c10100 a b) = (c10169 a b) := tc_sym (p60639 a b)
theorem p60645 : (c10199 a b) = (c8320 a b) := tc_col a b (p60644 a b) (p60422 a b) (p60234 a b)
theorem p60646 : (c8320 a b) = (c10199 a b) := tc_sym (p60645 a b)
theorem p60647 : (c10199 a b) = (c8320 a b) := tc_sym (p60646 a b)
theorem p60648 : (c10170 a b) = (c10203 a b) := tc_sym (p60643 a b)
theorem p60649 : (c10170 a b) * TCGen.eval a b TCGen.A = (c10204 a b) := tc_cong a b (p60648 a b) (p60452 a b) rfl
theorem p60650 : (c10204 a b) * TCGen.eval a b TCGen.a = (c10170 a b) := tc_inv a b (p60649 a b)
theorem p60651 : (c10170 a b) = (c10203 a b) := tc_sym (p60643 a b)
theorem p60652 : (c10170 a b) * TCGen.eval a b TCGen.b = (c7790 a b) := tc_cong a b (p60651 a b) (p60549 a b) rfl
theorem p60653 : (c7790 a b) * TCGen.eval a b TCGen.B = (c10170 a b) := tc_inv a b (p60652 a b)
theorem p60654 : (c8320 a b) = (c10199 a b) := tc_sym (p60647 a b)
theorem p60655 : (c8320 a b) * TCGen.eval a b TCGen.A = (c2305 a b) := tc_cong a b (p60654 a b) (p60424 a b) rfl
theorem p60656 : (c2305 a b) * TCGen.eval a b TCGen.a = (c8320 a b) := tc_inv a b (p60655 a b)
theorem p60657 : (c8320 a b) = (c10199 a b) := tc_sym (p60647 a b)
theorem p60658 : (c8320 a b) * TCGen.eval a b TCGen.B = (c10100 a b) := tc_cong a b (p60657 a b) (p60423 a b) rfl
theorem p60659 : (c10100 a b) * TCGen.eval a b TCGen.b = (c8320 a b) := tc_inv a b (p60658 a b)
theorem p60660 : (c10218 a b) * TCGen.eval a b TCGen.b = (c10219 a b) := rfl
theorem p60661 : (c10219 a b) * TCGen.eval a b TCGen.B = (c10218 a b) := tc_inv a b (p60660 a b)
theorem p60662 : (c10219 a b) * TCGen.eval a b TCGen.a = (c10220 a b) := rfl
theorem p60664 : (c10220 a b) * TCGen.eval a b TCGen.a = (c10221 a b) := rfl
theorem p60665 : (c10221 a b) * TCGen.eval a b TCGen.A = (c10220 a b) := tc_inv a b (p60664 a b)
theorem p60666 : (c10221 a b) * TCGen.eval a b TCGen.b = (c9827 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c878 a b)) (p2567 a b)) (p44225 a b)) (p55427 a b)) (p60613 a b)) (p60623 a b)) (p60660 a b)) (p60662 a b)) (p60664 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c878 a b)) (p43786 a b)) (p59572 a b)) (p56448 a b)) rfl
theorem p60667 : (c9827 a b) * TCGen.eval a b TCGen.B = (c10221 a b) := tc_inv a b (p60666 a b)
theorem p60668 : (c10102 a b) * TCGen.eval a b TCGen.B = (c1289 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c878 a b)) (p2567 a b)) (p44225 a b)) (p55431 a b)) (p59533 a b)) (p59556 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c878 a b)) (p54463 a b)) (p53428 a b)) (p21449 a b)) (p54375 a b)) (p54571 a b)) (p3858 a b)) rfl
theorem p60669 : (c1289 a b) * TCGen.eval a b TCGen.b = (c10102 a b) := tc_inv a b (p60668 a b)
theorem p60670 : (c7549 a b) * TCGen.eval a b TCGen.a = (c2352 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c878 a b)) (p2567 a b)) (p44225 a b)) (p44231 a b)) (p44233 a b)) (p9475 a b)) (p9477 a b)) (p13291 a b)) (p37206 a b)) (p37210 a b)) (p21480 a b)) (p35355 a b)) (p33336 a b)) (p33338 a b)) (path_step a b (path_step a b (path_nil a b (c878 a b)) (p43786 a b)) (p59572 a b)) rfl
theorem p60671 : (c7549 a b) = (c9827 a b) := tc_col_i a b (p60670 a b) (p56448 a b) rfl
theorem p60672 : (c9827 a b) = (c7549 a b) := tc_sym (p60671 a b)
theorem p60673 : (c7549 a b) = (c9827 a b) := tc_sym (p60672 a b)
theorem p60674 : (c7549 a b) * TCGen.eval a b TCGen.a = (c2352 a b) := tc_cong a b (p60673 a b) (p56449 a b) rfl
theorem p60675 : (c2352 a b) * TCGen.eval a b TCGen.A = (c7549 a b) := tc_inv a b (p60674 a b)
theorem p60676 : (c7549 a b) = (c9827 a b) := tc_sym (p60672 a b)
theorem p60677 : (c7549 a b) * TCGen.eval a b TCGen.b = (c9828 a b) := tc_cong a b (p60676 a b) (p56450 a b) rfl
theorem p60678 : (c9828 a b) * TCGen.eval a b TCGen.B = (c7549 a b) := tc_inv a b (p60677 a b)
theorem p60679 : (c7549 a b) = (c9827 a b) := tc_sym (p60672 a b)
theorem p60680 : (c7550 a b) = (c10221 a b) := tc_col a b (p60679 a b) (p33340 a b) (p60667 a b)
theorem p60681 : (c10221 a b) = (c7550 a b) := tc_sym (p60680 a b)
theorem p60682 : (c7550 a b) = (c10221 a b) := tc_sym (p60681 a b)
theorem p60683 : (c7550 a b) * TCGen.eval a b TCGen.A = (c10220 a b) := tc_cong a b (p60682 a b) (p60665 a b) rfl
theorem p60684 : (c10220 a b) * TCGen.eval a b TCGen.a = (c7550 a b) := tc_inv a b (p60683 a b)
theorem p60685 : (c10217 a b) * TCGen.eval a b TCGen.b = (c4963 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c878 a b)) (p2567 a b)) (p44225 a b)) (p55427 a b)) (p60591 a b)) (p60590 a b)) (p60613 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c878 a b)) (p2567 a b)) (p44214 a b)) (p20976 a b)) (p49147 a b)) (p49148 a b)) (p44218 a b)) (p56039 a b)) (p16969 a b)) (p16968 a b)) rfl
theorem p60686 : (c10217 a b) = (c4968 a b) := tc_col_i a b (p60685 a b) (p51853 a b) rfl
theorem p60687 : (c4968 a b) = (c10217 a b) := tc_sym (p60686 a b)
theorem p60688 : (c10217 a b) = (c4968 a b) := tc_sym (p60687 a b)
theorem p60689 : (c4968 a b) = (c10217 a b) := tc_sym (p60688 a b)
theorem p60690 : (c4968 a b) * TCGen.eval a b TCGen.a = (c10218 a b) := tc_cong a b (p60689 a b) (p60623 a b) rfl
theorem p60691 : (c10218 a b) * TCGen.eval a b TCGen.A = (c4968 a b) := tc_inv a b (p60690 a b)
theorem p60692 : (c4968 a b) = (c10217 a b) := tc_sym (p60688 a b)
theorem p60693 : (c4968 a b) * TCGen.eval a b TCGen.A = (c9742 a b) := tc_cong a b (p60692 a b) (p60614 a b) rfl
theorem p60694 : (c9742 a b) * TCGen.eval a b TCGen.a = (c4968 a b) := tc_inv a b (p60693 a b)
theorem p60695 : (c3610 a b) * TCGen.eval a b TCGen.a = (c7938 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c878 a b)) (p2567 a b)) (p2569 a b)) (p20769 a b)) (p20984 a b)) (p20988 a b)) (p50847 a b)) (p50836 a b)) (p50841 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c878 a b)) (p54463 a b)) (p53428 a b)) (p8952 a b)) (p53484 a b)) (p8953 a b)) (p53536 a b)) (p57917 a b)) rfl
theorem p60696 : (c7938 a b) * TCGen.eval a b TCGen.A = (c3610 a b) := tc_inv a b (p60695 a b)
theorem p60697 : (c7889 a b) * TCGen.eval a b TCGen.A = (c10222 a b) := rfl
theorem p60698 : (c10222 a b) * TCGen.eval a b TCGen.a = (c7889 a b) := tc_inv a b (p60697 a b)
theorem p60700 : (c10132 a b) * TCGen.eval a b TCGen.a = (c8438 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c880 a b)) (p9475 a b)) (p9477 a b)) (p37212 a b)) (p37680 a b)) (p17013 a b)) (p37330 a b)) (p43298 a b)) (p59823 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c880 a b)) (p44234 a b)) (p2564 a b)) (p51898 a b)) (p51900 a b)) (p54670 a b)) (p54797 a b)) (p43534 a b)) rfl
theorem p60701 : (c10132 a b) = (c9539 a b) := tc_col_i a b (p60700 a b) (p53023 a b) rfl
theorem p60702 : (c9539 a b) = (c10132 a b) := tc_sym (p60701 a b)
theorem p60703 : (c10132 a b) = (c9539 a b) := tc_sym (p60702 a b)
theorem p60704 : (c9539 a b) = (c10132 a b) := tc_sym (p60703 a b)
theorem p60705 : (c9539 a b) * TCGen.eval a b TCGen.A = (c995 a b) := tc_cong a b (p60704 a b) (p60595 a b) rfl
theorem p60706 : (c995 a b) * TCGen.eval a b TCGen.a = (c9539 a b) := tc_inv a b (p60705 a b)
theorem p60707 : (c9539 a b) = (c10132 a b) := tc_sym (p60703 a b)
theorem p60708 : (c9539 a b) * TCGen.eval a b TCGen.b = (c7754 a b) := tc_cong a b (p60707 a b) (p59825 a b) rfl
theorem p60709 : (c7754 a b) * TCGen.eval a b TCGen.B = (c9539 a b) := tc_inv a b (p60708 a b)
theorem p60710 : (c9539 a b) = (c10132 a b) := tc_sym (p60703 a b)
theorem p60711 : (c9539 a b) * TCGen.eval a b TCGen.B = (c4065 a b) := tc_cong a b (p60710 a b) (p59824 a b) rfl
theorem p60712 : (c4065 a b) * TCGen.eval a b TCGen.b = (c9539 a b) := tc_inv a b (p60711 a b)
theorem p60713 : (c10170 a b) * TCGen.eval a b TCGen.a = (c8230 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c880 a b)) (p9475 a b)) (p37316 a b)) (p37318 a b)) (p60653 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c880 a b)) (p2572 a b)) (p2560 a b)) (p1599 a b)) (p3156 a b)) (p3136 a b)) (p3072 a b)) (p3256 a b)) (p3246 a b)) (p41189 a b)) (p6847 a b)) (p47200 a b)) rfl
theorem p60714 : (c8230 a b) * TCGen.eval a b TCGen.A = (c10170 a b) := tc_inv a b (p60713 a b)
theorem p60715 : (c9429 a b) * TCGen.eval a b TCGen.a = (c10223 a b) := rfl
theorem p60717 : (c10223 a b) * TCGen.eval a b TCGen.B = (c9373 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c885 a b)) (p20097 a b)) (p2849 a b)) (p20118 a b)) (p20144 a b)) (p10884 a b)) (p51945 a b)) (p60715 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c885 a b)) (p2661 a b)) (p20129 a b)) (p17739 a b)) (p20162 a b)) (p5729 a b)) (p17735 a b)) (p51452 a b)) (p51454 a b)) rfl
theorem p60719 : (c2578 a b) * TCGen.eval a b TCGen.a = (c10224 a b) := rfl
theorem p60720 : (c10224 a b) * TCGen.eval a b TCGen.A = (c2578 a b) := tc_inv a b (p60719 a b)
theorem p60721 : (c10224 a b) * TCGen.eval a b TCGen.a = (c9813 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c886 a b)) (p2587 a b)) (p56191 a b)) (p8437 a b)) (p60719 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c886 a b)) (p6411 a b)) (p1917 a b)) (p22921 a b)) (p56093 a b)) (p24221 a b)) (p24218 a b)) (p58898 a b)) rfl
theorem p60722 : (c9813 a b) * TCGen.eval a b TCGen.A = (c10224 a b) := tc_inv a b (p60721 a b)
theorem p60723 : (c8342 a b) * TCGen.eval a b TCGen.a = (c2776 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c886 a b)) (p2587 a b)) (p56191 a b)) (p56411 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c886 a b)) (p2586 a b)) (p2584 a b)) (p2673 a b)) (p2779 a b)) (p2766 a b)) (p2763 a b)) (p9182 a b)) (p9180 a b)) rfl
theorem p60724 : (c2776 a b) * TCGen.eval a b TCGen.A = (c8342 a b) := tc_inv a b (p60723 a b)
theorem p60725 : (c2501 a b) * TCGen.eval a b TCGen.b = (c5803 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c886 a b)) (p2587 a b)) (p2589 a b)) (p20445 a b)) (p55839 a b)) (p8188 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c886 a b)) (p6411 a b)) (p1918 a b)) (p20129 a b)) (p17739 a b)) (p31492 a b)) (p31498 a b)) rfl
theorem p60726 : (c5803 a b) * TCGen.eval a b TCGen.B = (c2501 a b) := tc_inv a b (p60725 a b)
theorem p60727 : (c5351 a b) * TCGen.eval a b TCGen.a = (c1306 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c886 a b)) (p2587 a b)) (p56191 a b)) (p30815 a b)) (p20284 a b)) (p20503 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c886 a b)) (p2586 a b)) (p2584 a b)) (p2673 a b)) (p2776 a b)) (p2849 a b)) (p2847 a b)) (p2845 a b)) (p3910 a b)) (p3908 a b)) (p3906 a b)) rfl
theorem p60728 : (c1306 a b) * TCGen.eval a b TCGen.A = (c5351 a b) := tc_inv a b (p60727 a b)
theorem p60729 : (c10224 a b) * TCGen.eval a b TCGen.b = (c6818 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c886 a b)) (p2587 a b)) (p56191 a b)) (p8437 a b)) (p8435 a b)) (p8434 a b)) (p60719 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c886 a b)) (p2587 a b)) (p20182 a b)) (p56202 a b)) (p7581 a b)) (p7580 a b)) (p7582 a b)) (p43621 a b)) (p51685 a b)) (p51684 a b)) rfl
theorem p60730 : (c6818 a b) * TCGen.eval a b TCGen.B = (c10224 a b) := tc_inv a b (p60729 a b)
theorem p60731 : (c2775 a b) * TCGen.eval a b TCGen.a = (c2677 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c886 a b)) (p2587 a b)) (p56191 a b)) (p56411 a b)) (p42775 a b)) (p42774 a b)) (p60723 a b)) (p9178 a b)) (p9176 a b)) (p9175 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c886 a b)) (p2587 a b)) (p2589 a b)) (p55828 a b)) (p8678 a b)) (p8677 a b)) (p39809 a b)) rfl
theorem p60732 : (c2677 a b) * TCGen.eval a b TCGen.A = (c2775 a b) := tc_inv a b (p60731 a b)
theorem p60733 : (c10224 a b) * TCGen.eval a b TCGen.B = (c6208 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c887 a b)) (p56191 a b)) (p8437 a b)) (p60719 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c887 a b)) (p2589 a b)) (p55828 a b)) (p8679 a b)) (p59729 a b)) (p10084 a b)) (p59606 a b)) (p52900 a b)) (p12181 a b)) (p43312 a b)) (p57524 a b)) (p24661 a b)) (p24659 a b)) rfl
theorem p60734 : (c6208 a b) * TCGen.eval a b TCGen.b = (c10224 a b) := tc_inv a b (p60733 a b)
theorem p60735 : (c2776 a b) * TCGen.eval a b TCGen.b = (c10225 a b) := rfl
theorem p60736 : (c10225 a b) * TCGen.eval a b TCGen.B = (c2776 a b) := tc_inv a b (p60735 a b)
theorem p60737 : (c10225 a b) * TCGen.eval a b TCGen.b = (c9348 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c887 a b)) (p56191 a b)) (p8437 a b)) (p56413 a b)) (p42777 a b)) (p60723 a b)) (p60735 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c887 a b)) (p20182 a b)) (p3473 a b)) (p20446 a b)) (p55828 a b)) (p8679 a b)) (p39736 a b)) (p8883 a b)) (p60732 a b)) (p51155 a b)) rfl
theorem p60739 : (c3081 a b) * TCGen.eval a b TCGen.B = (c10226 a b) := rfl
theorem p60740 : (c10226 a b) * TCGen.eval a b TCGen.b = (c3081 a b) := tc_inv a b (p60739 a b)
theorem p60741 : (c10226 a b) * TCGen.eval a b TCGen.a = (c7048 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c888 a b)) (p2591 a b)) (p55470 a b)) (p8677 a b)) (p8679 a b)) (p8681 a b)) (p5408 a b)) (p31211 a b)) (p60739 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c888 a b)) (p20445 a b)) (p3471 a b)) (p53196 a b)) (p8190 a b)) (p8188 a b)) (p8186 a b)) (p38717 a b)) rfl
theorem p60742 : (c7048 a b) * TCGen.eval a b TCGen.A = (c10226 a b) := tc_inv a b (p60741 a b)
theorem p60743 : (c6903 a b) * TCGen.eval a b TCGen.B = (c2358 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c888 a b)) (p2591 a b)) (p55470 a b)) (p8676 a b)) (p39454 a b)) (p10811 a b)) (p42588 a b)) (p32211 a b)) (p38763 a b)) (p35922 a b)) (p15236 a b)) (p38948 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c888 a b)) (p20445 a b)) (p3472 a b)) (p56202 a b)) (p7581 a b)) rfl
theorem p60744 : (c6903 a b) = (c9642 a b) := tc_col_i a b (p60743 a b) (p54221 a b) rfl
theorem p60745 : (c9642 a b) = (c6903 a b) := tc_sym (p60744 a b)
theorem p60746 : (c6903 a b) = (c9642 a b) := tc_sym (p60745 a b)
theorem p60747 : (c9643 a b) = (c9127 a b) := tc_col a b (p60746 a b) (p54225 a b) (p54223 a b)
theorem p60748 : (c9127 a b) = (c9643 a b) := tc_sym (p60747 a b)
theorem p60749 : (c9643 a b) = (c9127 a b) := tc_sym (p60748 a b)
theorem p60750 : (c6903 a b) = (c9642 a b) := tc_sym (p60745 a b)
theorem p60751 : (c6903 a b) * TCGen.eval a b TCGen.B = (c2358 a b) := tc_cong a b (p60750 a b) (p54222 a b) rfl
theorem p60752 : (c2358 a b) * TCGen.eval a b TCGen.b = (c6903 a b) := tc_inv a b (p60751 a b)
theorem p60753 : (c9127 a b) = (c9643 a b) := tc_sym (p60749 a b)
theorem p60754 : (c9127 a b) * TCGen.eval a b TCGen.A = (c6903 a b) := tc_cong a b (p60753 a b) (p54226 a b) rfl
theorem p60755 : (c6903 a b) * TCGen.eval a b TCGen.a = (c9127 a b) := tc_inv a b (p60754 a b)
theorem p60756 : (c9127 a b) = (c9643 a b) := tc_sym (p60749 a b)
theorem p60757 : (c9127 a b) * TCGen.eval a b TCGen.B = (c9644 a b) := tc_cong a b (p60756 a b) (p54227 a b) rfl
theorem p60758 : (c9644 a b) * TCGen.eval a b TCGen.b = (c9127 a b) := tc_inv a b (p60757 a b)
theorem p60759 : (c5776 a b) * TCGen.eval a b TCGen.a = (c4038 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c889 a b)) (p55470 a b)) (p8677 a b)) (p8679 a b)) (p8681 a b)) (p5408 a b)) (p23162 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c889 a b)) (p21035 a b)) (p56000 a b)) (p13400 a b)) (p13398 a b)) (p13396 a b)) rfl
theorem p60760 : (c5776 a b) = (c9795 a b) := tc_col_i a b (p60759 a b) (p56249 a b) rfl
theorem p60761 : (c9795 a b) = (c5776 a b) := tc_sym (p60760 a b)
theorem p60762 : (c5776 a b) = (c9795 a b) := tc_sym (p60761 a b)
theorem p60763 : (c5776 a b) * TCGen.eval a b TCGen.a = (c4038 a b) := tc_cong a b (p60762 a b) (p56250 a b) rfl
theorem p60764 : (c4038 a b) * TCGen.eval a b TCGen.A = (c5776 a b) := tc_inv a b (p60763 a b)
theorem p60765 : (c10048 a b) * TCGen.eval a b TCGen.b = (c10227 a b) := rfl
theorem p60766 : (c10227 a b) * TCGen.eval a b TCGen.B = (c10048 a b) := tc_inv a b (p60765 a b)
theorem p60767 : (c10227 a b) * TCGen.eval a b TCGen.a = (c10228 a b) := rfl
theorem p60769 : (c10228 a b) * TCGen.eval a b TCGen.B = (c4922 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c889 a b)) (p55470 a b)) (p39557 a b)) (p60586 a b)) (p60560 a b)) (p58842 a b)) (p60765 a b)) (p60767 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c889 a b)) (p21035 a b)) (p56000 a b)) (p56005 a b)) (p55603 a b)) (p59047 a b)) (p59043 a b)) (p16822 a b)) (p16820 a b)) rfl
theorem p60771 : (c1679 a b) * TCGen.eval a b TCGen.b = (c7167 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c889 a b)) (p55470 a b)) (p39557 a b)) (p10809 a b)) (p39455 a b)) (p48448 a b)) (p5203 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c889 a b)) (p2593 a b)) (p20758 a b)) (p1910 a b)) (p56000 a b)) (p56005 a b)) (p48885 a b)) (p56012 a b)) (p58514 a b)) (p30436 a b)) rfl
theorem p60772 : (c7167 a b) * TCGen.eval a b TCGen.B = (c1679 a b) := tc_inv a b (p60771 a b)
theorem p60773 : (c9750 a b) * TCGen.eval a b TCGen.a = (c5871 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c890 a b)) (p2595 a b)) (p4801 a b)) (p39546 a b)) (p11254 a b)) (p11256 a b)) (p54843 a b)) (p46234 a b)) (p55734 a b)) (p55724 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c890 a b)) (p20758 a b)) (p1909 a b)) (p20773 a b)) (p20999 a b)) (p50937 a b)) (p30760 a b)) rfl
theorem p60774 : (c9750 a b) = (c9765 a b) := tc_col_i a b (p60773 a b) (p55820 a b) rfl
theorem p60775 : (c9765 a b) = (c9750 a b) := tc_sym (p60774 a b)
theorem p60776 : (c9750 a b) = (c9765 a b) := tc_sym (p60775 a b)
theorem p60777 : (c9750 a b) * TCGen.eval a b TCGen.a = (c5871 a b) := tc_cong a b (p60776 a b) (p55821 a b) rfl
theorem p60778 : (c5871 a b) * TCGen.eval a b TCGen.A = (c9750 a b) := tc_inv a b (p60777 a b)
theorem p60779 : (c9750 a b) = (c9765 a b) := tc_sym (p60775 a b)
theorem p60780 : (c9751 a b) = (c10094 a b) := tc_col a b (p60779 a b) (p55455 a b) (p59505 a b)
theorem p60781 : (c10094 a b) = (c9751 a b) := tc_sym (p60780 a b)
theorem p60782 : (c9751 a b) = (c10094 a b) := tc_sym (p60781 a b)
theorem p60783 : (c9751 a b) * TCGen.eval a b TCGen.A = (c8974 a b) := tc_cong a b (p60782 a b) (p59503 a b) rfl
theorem p60784 : (c8974 a b) * TCGen.eval a b TCGen.a = (c9751 a b) := tc_inv a b (p60783 a b)
theorem p60785 : (c5855 a b) * TCGen.eval a b TCGen.a = (c10229 a b) := rfl
theorem p60786 : (c10229 a b) * TCGen.eval a b TCGen.A = (c5855 a b) := tc_inv a b (p60785 a b)
theorem p60788 : (c10229 a b) * TCGen.eval a b TCGen.a = (c9247 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c892 a b)) (p13320 a b)) (p8454 a b)) (p8867 a b)) (p23399 a b)) (p28646 a b)) (p44690 a b)) (p23453 a b)) (p23427 a b)) (p60785 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c892 a b)) (p37015 a b)) (p3486 a b)) (p16024 a b)) (p16021 a b)) (p55804 a b)) (p59670 a b)) rfl
theorem p60789 : (c10229 a b) = (c1856 a b) := tc_col_i a b (p60788 a b) (p50371 a b) rfl
theorem p60790 : (c1856 a b) = (c10229 a b) := tc_sym (p60789 a b)
theorem p60791 : (c10229 a b) = (c1856 a b) := tc_sym (p60790 a b)
theorem p60792 : (c1856 a b) = (c10229 a b) := tc_sym (p60791 a b)
theorem p60793 : (c1856 a b) * TCGen.eval a b TCGen.A = (c5855 a b) := tc_cong a b (p60792 a b) (p60786 a b) rfl
theorem p60794 : (c5855 a b) * TCGen.eval a b TCGen.a = (c1856 a b) := tc_inv a b (p60793 a b)
theorem p60795 : (c8834 a b) * TCGen.eval a b TCGen.a = (c9307 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c892 a b)) (p13320 a b)) (p23415 a b)) (p23413 a b)) (p58027 a b)) (p57882 a b)) (p39452 a b)) (p57875 a b)) (p46890 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c892 a b)) (p37015 a b)) (p40103 a b)) (p55804 a b)) (p59670 a b)) (p59591 a b)) (p59589 a b)) (p50750 a b)) rfl
theorem p60796 : (c8834 a b) = (c9306 a b) := tc_col_i a b (p60795 a b) (p50748 a b) rfl
theorem p60797 : (c9306 a b) = (c8834 a b) := tc_sym (p60796 a b)
theorem p60798 : (c8834 a b) = (c9306 a b) := tc_sym (p60797 a b)
theorem p60799 : (c8834 a b) * TCGen.eval a b TCGen.a = (c9307 a b) := tc_cong a b (p60798 a b) (p50747 a b) rfl
theorem p60801 : (c8834 a b) = (c9306 a b) := tc_sym (p60797 a b)
theorem p60802 : (c8834 a b) * TCGen.eval a b TCGen.b = (c7854 a b) := tc_cong a b (p60801 a b) (p56181 a b) rfl
theorem p60803 : (c7854 a b) * TCGen.eval a b TCGen.B = (c8834 a b) := tc_inv a b (p60802 a b)
theorem p60804 : (c9852 a b) * TCGen.eval a b TCGen.b = (c1824 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c893 a b)) (p23293 a b)) (p1928 a b)) (p55086 a b)) (p2794 a b)) (p56627 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c893 a b)) (p2602 a b)) (p37015 a b)) (p3486 a b)) (p42617 a b)) (p35744 a b)) (p5638 a b)) rfl
theorem p60805 : (c9852 a b) = (c9654 a b) := tc_col_i a b (p60804 a b) (p54258 a b) rfl
theorem p60806 : (c9654 a b) = (c9852 a b) := tc_sym (p60805 a b)
theorem p60807 : (c9852 a b) = (c9654 a b) := tc_sym (p60806 a b)
theorem p60808 : (c9654 a b) = (c9852 a b) := tc_sym (p60807 a b)
theorem p60809 : (c9653 a b) = (c9851 a b) := tc_col a b (p60808 a b) (p54256 a b) (p56625 a b)
theorem p60810 : (c9851 a b) = (c9653 a b) := tc_sym (p60809 a b)
theorem p60811 : (c9654 a b) = (c9852 a b) := tc_sym (p60807 a b)
theorem p60812 : (c9654 a b) * TCGen.eval a b TCGen.B = (c933 a b) := tc_cong a b (p60811 a b) (p56626 a b) rfl
theorem p60813 : (c933 a b) * TCGen.eval a b TCGen.b = (c9654 a b) := tc_inv a b (p60812 a b)
theorem p60814 : (c9653 a b) = (c9851 a b) := tc_sym (p60810 a b)
theorem p60815 : (c9976 a b) = (c9850 a b) := tc_col a b (p60814 a b) (p58204 a b) (p56623 a b)
theorem p60816 : (c9850 a b) = (c9976 a b) := tc_sym (p60815 a b)
theorem p60817 : (c9976 a b) = (c9850 a b) := tc_sym (p60816 a b)
theorem p60818 : (c9850 a b) = (c9976 a b) := tc_sym (p60817 a b)
theorem p60819 : (c9850 a b) * TCGen.eval a b TCGen.a = (c9653 a b) := tc_cong a b (p60818 a b) (p58203 a b) rfl
theorem p60821 : (c9850 a b) = (c9976 a b) := tc_sym (p60817 a b)
theorem p60822 : (c9850 a b) * TCGen.eval a b TCGen.B = (c9975 a b) := tc_cong a b (p60821 a b) (p58202 a b) rfl
theorem p60824 : (c2990 a b) * TCGen.eval a b TCGen.a = (c10189 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c894 a b)) (p2606 a b)) (p824 a b)) (p4133 a b)) (p8597 a b)) (p9472 a b)) (p9807 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c894 a b)) (p8653 a b)) (p2134 a b)) (p18294 a b)) (p7981 a b)) (p21878 a b)) (p7545 a b)) (p41435 a b)) (p58679 a b)) (p60330 a b)) rfl
theorem p60825 : (c10189 a b) * TCGen.eval a b TCGen.A = (c2990 a b) := tc_inv a b (p60824 a b)
theorem p60826 : (c6205 a b) * TCGen.eval a b TCGen.b = (c10230 a b) := rfl
theorem p60827 : (c10230 a b) * TCGen.eval a b TCGen.B = (c6205 a b) := tc_inv a b (p60826 a b)
theorem p60828 : (c10230 a b) * TCGen.eval a b TCGen.a = (c10231 a b) := rfl
theorem p60829 : (c10231 a b) * TCGen.eval a b TCGen.A = (c10230 a b) := tc_inv a b (p60828 a b)
theorem p60830 : (c10231 a b) * TCGen.eval a b TCGen.b = (c5346 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c900 a b)) (p2665 a b)) (p2667 a b)) (p21521 a b)) (p21523 a b)) (p24648 a b)) (p60826 a b)) (p60828 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c900 a b)) (p2971 a b)) (p3031 a b)) (p21647 a b)) (p21649 a b)) rfl
theorem p60831 : (c5346 a b) * TCGen.eval a b TCGen.B = (c10231 a b) := tc_inv a b (p60830 a b)
theorem p60832 : (c9965 a b) * TCGen.eval a b TCGen.B = (c10232 a b) := rfl
theorem p60833 : (c10232 a b) * TCGen.eval a b TCGen.b = (c9965 a b) := tc_inv a b (p60832 a b)
theorem p60834 : (c10232 a b) * TCGen.eval a b TCGen.a = (c9912 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c900 a b)) (p2665 a b)) (p21535 a b)) (p55338 a b)) (p21523 a b)) (p59405 a b)) (p60832 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c900 a b)) (p2745 a b)) (p21136 a b)) (p21647 a b)) (p7187 a b)) (p57460 a b)) rfl
theorem p60835 : (c9912 a b) * TCGen.eval a b TCGen.A = (c10232 a b) := tc_inv a b (p60834 a b)
theorem p60836 : (c9422 a b) * TCGen.eval a b TCGen.a = (c8756 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c900 a b)) (p2665 a b)) (p11931 a b)) (p2999 a b)) (p11218 a b)) (p48111 a b)) (p22857 a b)) (p38110 a b)) (p51876 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c900 a b)) (p2745 a b)) (p21136 a b)) (p21647 a b)) (p48665 a b)) (p4513 a b)) (p42466 a b)) (p52389 a b)) rfl
theorem p60837 : (c9422 a b) = (c10004 a b) := tc_col_i a b (p60836 a b) (p60415 a b) rfl
theorem p60838 : (c10004 a b) = (c9422 a b) := tc_sym (p60837 a b)
theorem p60839 : (c9422 a b) = (c10004 a b) := tc_sym (p60838 a b)
theorem p60840 : (c9422 a b) * TCGen.eval a b TCGen.a = (c8756 a b) := tc_cong a b (p60839 a b) (p60414 a b) rfl
theorem p60841 : (c8756 a b) * TCGen.eval a b TCGen.A = (c9422 a b) := tc_inv a b (p60840 a b)
theorem p60842 : (c9422 a b) = (c10004 a b) := tc_sym (p60838 a b)
theorem p60843 : (c9421 a b) = (c10005 a b) := tc_col a b (p60842 a b) (p51874 a b) (p58444 a b)
theorem p60844 : (c10005 a b) = (c9421 a b) := tc_sym (p60843 a b)
theorem p60845 : (c9422 a b) = (c10004 a b) := tc_sym (p60838 a b)
theorem p60846 : (c9422 a b) * TCGen.eval a b TCGen.B = (c1739 a b) := tc_cong a b (p60845 a b) (p58443 a b) rfl
theorem p60847 : (c1739 a b) * TCGen.eval a b TCGen.b = (c9422 a b) := tc_inv a b (p60846 a b)
theorem p60848 : (c9421 a b) = (c10005 a b) := tc_sym (p60844 a b)
theorem p60849 : (c9421 a b) * TCGen.eval a b TCGen.A = (c8301 a b) := tc_cong a b (p60848 a b) (p60420 a b) rfl
theorem p60850 : (c8301 a b) * TCGen.eval a b TCGen.a = (c9421 a b) := tc_inv a b (p60849 a b)
theorem p60851 : (c9421 a b) = (c10005 a b) := tc_sym (p60844 a b)
theorem p60852 : (c9421 a b) * TCGen.eval a b TCGen.b = (c10006 a b) := tc_cong a b (p60851 a b) (p58446 a b) rfl
theorem p60853 : (c10006 a b) * TCGen.eval a b TCGen.B = (c9421 a b) := tc_inv a b (p60852 a b)
theorem p60854 : (c9575 a b) * TCGen.eval a b TCGen.B = (c10233 a b) := rfl
theorem p60855 : (c10233 a b) * TCGen.eval a b TCGen.b = (c9575 a b) := tc_inv a b (p60854 a b)
theorem p60856 : (c10233 a b) * TCGen.eval a b TCGen.a = (c10234 a b) := rfl
theorem p60857 : (c10234 a b) * TCGen.eval a b TCGen.A = (c10233 a b) := tc_inv a b (p60856 a b)
theorem p60858 : (c10234 a b) * TCGen.eval a b TCGen.b = (c5360 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c900 a b)) (p2665 a b)) (p2667 a b)) (p2669 a b)) (p11976 a b)) (p6470 a b)) (p24518 a b)) (p53337 a b)) (p60854 a b)) (p60856 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c900 a b)) (p2745 a b)) (p2747 a b)) (p11966 a b)) (p20581 a b)) (p20600 a b)) (p20602 a b)) rfl
theorem p60859 : (c5360 a b) * TCGen.eval a b TCGen.B = (c10234 a b) := tc_inv a b (p60858 a b)
theorem p60860 : (c6093 a b) * TCGen.eval a b TCGen.b = (c10218 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c900 a b)) (p2665 a b)) (p2667 a b)) (p11958 a b)) (p6745 a b)) (p30824 a b)) (p23449 a b)) (p30792 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c900 a b)) (p2971 a b)) (p2973 a b)) (p42708 a b)) (p48629 a b)) (p42640 a b)) (p42642 a b)) (p58746 a b)) (p60626 a b)) rfl
theorem p60861 : (c10218 a b) * TCGen.eval a b TCGen.B = (c6093 a b) := tc_inv a b (p60860 a b)
theorem p60862 : (c8564 a b) * TCGen.eval a b TCGen.a = (c9808 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c901 a b)) (p11931 a b)) (p2953 a b)) (p11215 a b)) (p48111 a b)) (p22856 a b)) (p44797 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c901 a b)) (p21535 a b)) (p55338 a b)) (p55360 a b)) (p55367 a b)) (p58889 a b)) rfl
theorem p60863 : (c9808 a b) * TCGen.eval a b TCGen.A = (c8564 a b) := tc_inv a b (p60862 a b)
theorem p60864 : (c9808 a b) * TCGen.eval a b TCGen.B = (c9645 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c901 a b)) (p11931 a b)) (p2999 a b)) (p11218 a b)) (p48111 a b)) (p48116 a b)) (p55941 a b)) (p60862 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c901 a b)) (p2667 a b)) (p21521 a b)) (p55360 a b)) (p55364 a b)) rfl
theorem p60865 : (c9645 a b) * TCGen.eval a b TCGen.b = (c9808 a b) := tc_inv a b (p60864 a b)
theorem p60866 : (c7712 a b) * TCGen.eval a b TCGen.a = (c10235 a b) := rfl
theorem p60867 : (c10235 a b) * TCGen.eval a b TCGen.A = (c7712 a b) := tc_inv a b (p60866 a b)
theorem p60868 : (c10235 a b) * TCGen.eval a b TCGen.b = (c9652 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c901 a b)) (p11931 a b)) (p2953 a b)) (p2991 a b)) (p10849 a b)) (p10851 a b)) (p42646 a b)) (p33914 a b)) (p43862 a b)) (p60866 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c901 a b)) (p2667 a b)) (p11958 a b)) (p6340 a b)) (p6342 a b)) (p24619 a b)) (p54252 a b)) rfl
theorem p60869 : (c9652 a b) * TCGen.eval a b TCGen.B = (c10235 a b) := tc_inv a b (p60868 a b)
theorem p60870 : (c8729 a b) * TCGen.eval a b TCGen.B = (c9478 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c901 a b)) (p11931 a b)) (p2999 a b)) (p11218 a b)) (p11216 a b)) (p2991 a b)) (p10849 a b)) (p30523 a b)) (p47885 a b)) (p45420 a b)) (p45984 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c901 a b)) (p2667 a b)) (p21521 a b)) (p55337 a b)) (p25353 a b)) (p53834 a b)) rfl
theorem p60871 : (c9478 a b) * TCGen.eval a b TCGen.b = (c8729 a b) := tc_inv a b (p60870 a b)
theorem p60872 : (c4222 a b) * TCGen.eval a b TCGen.a = (c6206 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c902 a b)) (p2669 a b)) (p2671 a b)) (p6275 a b)) (p6340 a b)) (p6344 a b)) (p6358 a b)) (p11985 a b)) (p14449 a b)) (p14447 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c902 a b)) (p21521 a b)) (p55360 a b)) (p55379 a b)) (p21526 a b)) (p24648 a b)) (p24650 a b)) rfl
theorem p60873 : (c6206 a b) * TCGen.eval a b TCGen.A = (c4222 a b) := tc_inv a b (p60872 a b)
theorem p60874 : (c10134 a b) * TCGen.eval a b TCGen.b = (c7987 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c902 a b)) (p2669 a b)) (p7964 a b)) (p49811 a b)) (p9557 a b)) (p49837 a b)) (p59837 a b)) (p49645 a b)) (p56592 a b)) (p59880 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c902 a b)) (p2668 a b)) (p11931 a b)) (p2999 a b)) (p11261 a b)) (p30659 a b)) (p48794 a b)) rfl
theorem p60875 : (c7987 a b) * TCGen.eval a b TCGen.B = (c10134 a b) := tc_inv a b (p60874 a b)
theorem p60876 : (c10063 a b) * TCGen.eval a b TCGen.b = (c10236 a b) := rfl
theorem p60877 : (c10236 a b) * TCGen.eval a b TCGen.B = (c10063 a b) := tc_inv a b (p60876 a b)
theorem p60878 : (c10236 a b) * TCGen.eval a b TCGen.A = (c9819 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c902 a b)) (p2669 a b)) (p7964 a b)) (p49811 a b)) (p40709 a b)) (p58927 a b)) (p60876 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c902 a b)) (p21521 a b)) (p21523 a b)) (p59405 a b)) (p58146 a b)) (p48735 a b)) (p7091 a b)) (p7947 a b)) (p53317 a b)) (p56369 a b)) rfl
theorem p60879 : (c9819 a b) * TCGen.eval a b TCGen.a = (c10236 a b) := tc_inv a b (p60878 a b)
theorem p60880 : (c4693 a b) * TCGen.eval a b TCGen.B = (c10044 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c903 a b)) (p2671 a b)) (p6275 a b)) (p6340 a b)) (p7495 a b)) (p56151 a b)) (p16176 a b)) (p16174 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c903 a b)) (p7964 a b)) (p23288 a b)) (p25168 a b)) (p54080 a b)) (p58970 a b)) (p58354 a b)) (p49144 a b)) (p58788 a b)) rfl
theorem p60881 : (c10044 a b) * TCGen.eval a b TCGen.b = (c4693 a b) := tc_inv a b (p60880 a b)
theorem p60882 : (c4694 a b) * TCGen.eval a b TCGen.a = (c2470 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c905 a b)) (p2676 a b)) (p2715 a b)) (p2723 a b)) (p20355 a b)) (p3097 a b)) (p20268 a b)) (p16176 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c905 a b)) (p2898 a b)) (p3475 a b)) (p56202 a b)) (p56204 a b)) rfl
theorem p60883 : (c2470 a b) * TCGen.eval a b TCGen.A = (c4694 a b) := tc_inv a b (p60882 a b)
theorem p60884 : (c1713 a b) * TCGen.eval a b TCGen.a = (c10237 a b) := rfl
theorem p60885 : (c10237 a b) * TCGen.eval a b TCGen.A = (c1713 a b) := tc_inv a b (p60884 a b)
theorem p60886 : (c10237 a b) * TCGen.eval a b TCGen.a = (c7986 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c905 a b)) (p2676 a b)) (p2715 a b)) (p20228 a b)) (p2970 a b)) (p20234 a b)) (p56403 a b)) (p45347 a b)) (p33075 a b)) (p60884 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c905 a b)) (p2888 a b)) (p3060 a b)) (p20558 a b)) (p20244 a b)) (p34825 a b)) (p39743 a b)) rfl
theorem p60888 : (c9128 a b) * TCGen.eval a b TCGen.a = (c6768 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c905 a b)) (p2676 a b)) (p2715 a b)) (p20228 a b)) (p2936 a b)) (p20458 a b)) (p20460 a b)) (p3067 a b)) (p49193 a b)) (p49195 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c905 a b)) (p2898 a b)) (p3475 a b)) (p56202 a b)) (p7581 a b)) (p60752 a b)) (p27676 a b)) rfl
theorem p60889 : (c9128 a b) = (c6850 a b) := tc_col_i a b (p60888 a b) (p27517 a b) rfl
theorem p60890 : (c6850 a b) = (c9128 a b) := tc_sym (p60889 a b)
theorem p60891 : (c9128 a b) = (c6850 a b) := tc_sym (p60890 a b)
theorem p60892 : (c6850 a b) = (c9128 a b) := tc_sym (p60891 a b)
theorem p60893 : (c6850 a b) * TCGen.eval a b TCGen.A = (c9127 a b) := tc_cong a b (p60892 a b) (p49196 a b) rfl
theorem p60894 : (c9127 a b) * TCGen.eval a b TCGen.a = (c6850 a b) := tc_inv a b (p60893 a b)
theorem p60895 : (c6850 a b) = (c9128 a b) := tc_sym (p60891 a b)
theorem p60896 : (c6849 a b) = (c9129 a b) := tc_col a b (p60895 a b) (p27515 a b) (p49197 a b)
theorem p60897 : (c9129 a b) = (c6849 a b) := tc_sym (p60896 a b)
theorem p60898 : (c6849 a b) = (c9129 a b) := tc_sym (p60897 a b)
theorem p60899 : (c6849 a b) * TCGen.eval a b TCGen.a = (c9130 a b) := tc_cong a b (p60898 a b) (p49199 a b) rfl
theorem p60900 : (c9130 a b) * TCGen.eval a b TCGen.A = (c6849 a b) := tc_inv a b (p60899 a b)
theorem p60901 : (c7494 a b) * TCGen.eval a b TCGen.b = (c7986 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c905 a b)) (p2676 a b)) (p2689 a b)) (p2657 a b)) (p3042 a b)) (p3089 a b)) (p7782 a b)) (p2434 a b)) (p48417 a b)) (p58689 a b)) (p60069 a b)) (p56530 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c905 a b)) (p2888 a b)) (p3230 a b)) (p34825 a b)) (p39743 a b)) rfl
theorem p60902 : (c7986 a b) * TCGen.eval a b TCGen.B = (c7494 a b) := tc_inv a b (p60901 a b)
theorem p60903 : (c10237 a b) * TCGen.eval a b TCGen.b = (c10127 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c906 a b)) (p20228 a b)) (p2970 a b)) (p45338 a b)) (p33075 a b)) (p60884 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c906 a b)) (p2723 a b)) (p20355 a b)) (p3096 a b)) (p3094 a b)) (p26970 a b)) (p26991 a b)) (p28926 a b)) (p27253 a b)) (p59005 a b)) (p59811 a b)) rfl
theorem p60904 : (c10237 a b) = (c10147 a b) := tc_col_i a b (p60903 a b) (p60096 a b) rfl
theorem p60905 : (c10147 a b) = (c10237 a b) := tc_sym (p60904 a b)
theorem p60906 : (c10237 a b) = (c10147 a b) := tc_sym (p60905 a b)
theorem p60907 : (c10147 a b) = (c10237 a b) := tc_sym (p60906 a b)
theorem p60908 : (c10147 a b) * TCGen.eval a b TCGen.a = (c7986 a b) := tc_cong a b (p60907 a b) (p60886 a b) rfl
theorem p60909 : (c7986 a b) * TCGen.eval a b TCGen.A = (c10147 a b) := tc_inv a b (p60908 a b)
theorem p60910 : (c10147 a b) = (c10237 a b) := tc_sym (p60906 a b)
theorem p60911 : (c10147 a b) * TCGen.eval a b TCGen.A = (c1713 a b) := tc_cong a b (p60910 a b) (p60885 a b) rfl
theorem p60912 : (c1713 a b) * TCGen.eval a b TCGen.a = (c10147 a b) := tc_inv a b (p60911 a b)
theorem p60913 : (c7047 a b) * TCGen.eval a b TCGen.a = (c5341 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c906 a b)) (p20228 a b)) (p2970 a b)) (p45338 a b)) (p5338 a b)) (p3672 a b)) (p4881 a b)) (p4859 a b)) (p5143 a b)) (p5448 a b)) (p6026 a b)) (p38717 a b)) (p28161 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c906 a b)) (p2717 a b)) (p18661 a b)) (p20478 a b)) rfl
theorem p60914 : (c7047 a b) = (c6752 a b) := tc_col_i a b (p60913 a b) (p27249 a b) rfl
theorem p60915 : (c6752 a b) = (c7047 a b) := tc_sym (p60914 a b)
theorem p60916 : (c7047 a b) = (c6752 a b) := tc_sym (p60915 a b)
theorem p60917 : (c6752 a b) = (c7047 a b) := tc_sym (p60916 a b)
theorem p60918 : (c7124 a b) = (c7046 a b) := tc_col a b (p60917 a b) (p29549 a b) (p28159 a b)
theorem p60919 : (c7046 a b) = (c7124 a b) := tc_sym (p60918 a b)
theorem p60920 : (c7124 a b) = (c7046 a b) := tc_sym (p60919 a b)
theorem p60921 : (c6752 a b) = (c7047 a b) := tc_sym (p60916 a b)
theorem p60922 : (c6752 a b) * TCGen.eval a b TCGen.b = (c7048 a b) := tc_cong a b (p60921 a b) (p28160 a b) rfl
theorem p60923 : (c7048 a b) * TCGen.eval a b TCGen.B = (c6752 a b) := tc_inv a b (p60922 a b)
theorem p60924 : (c7046 a b) = (c7124 a b) := tc_sym (p60920 a b)
theorem p60925 : (c7046 a b) * TCGen.eval a b TCGen.a = (c6752 a b) := tc_cong a b (p60924 a b) (p29548 a b) rfl
theorem p60926 : (c6752 a b) * TCGen.eval a b TCGen.A = (c7046 a b) := tc_inv a b (p60925 a b)
theorem p60927 : (c7046 a b) = (c7124 a b) := tc_sym (p60920 a b)
theorem p60928 : (c7046 a b) * TCGen.eval a b TCGen.A = (c5342 a b) := tc_cong a b (p60927 a b) (p54155 a b) rfl
theorem p60929 : (c5342 a b) * TCGen.eval a b TCGen.a = (c7046 a b) := tc_inv a b (p60928 a b)
theorem p60930 : (c7046 a b) = (c7124 a b) := tc_sym (p60920 a b)
theorem p60931 : (c7045 a b) = (c7126 a b) := tc_col a b (p60930 a b) (p28157 a b) (p29659 a b)
theorem p60932 : (c7126 a b) = (c7045 a b) := tc_sym (p60931 a b)
theorem p60933 : (c7046 a b) = (c7124 a b) := tc_sym (p60920 a b)
theorem p60934 : (c7046 a b) * TCGen.eval a b TCGen.B = (c6562 a b) := tc_cong a b (p60933 a b) (p29547 a b) rfl
theorem p60935 : (c6562 a b) * TCGen.eval a b TCGen.b = (c7046 a b) := tc_inv a b (p60934 a b)
theorem p60936 : (c7045 a b) = (c7126 a b) := tc_sym (p60932 a b)
theorem p60937 : (c7045 a b) * TCGen.eval a b TCGen.a = (c10163 a b) := tc_cong a b (p60936 a b) (p60212 a b) rfl
theorem p60938 : (c10163 a b) * TCGen.eval a b TCGen.A = (c7045 a b) := tc_inv a b (p60937 a b)
theorem p60939 : (c7045 a b) = (c7126 a b) := tc_sym (p60932 a b)
theorem p60940 : (c7044 a b) = (c9910 a b) := tc_col a b (p60939 a b) (p28155 a b) (p57452 a b)
theorem p60941 : (c9910 a b) = (c7044 a b) := tc_sym (p60940 a b)
theorem p60942 : (c7045 a b) = (c7126 a b) := tc_sym (p60932 a b)
theorem p60943 : (c7045 a b) * TCGen.eval a b TCGen.b = (c6561 a b) := tc_cong a b (p60942 a b) (p29657 a b) rfl
theorem p60944 : (c6561 a b) * TCGen.eval a b TCGen.B = (c7045 a b) := tc_inv a b (p60943 a b)
theorem p60945 : (c7044 a b) = (c9910 a b) := tc_sym (p60941 a b)
theorem p60946 : (c7044 a b) * TCGen.eval a b TCGen.b = (c6738 a b) := tc_cong a b (p60945 a b) (p57454 a b) rfl
theorem p60947 : (c6738 a b) * TCGen.eval a b TCGen.B = (c7044 a b) := tc_inv a b (p60946 a b)
theorem p60948 : (c8234 a b) * TCGen.eval a b TCGen.b = (c1881 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c906 a b)) (p20228 a b)) (p2970 a b)) (p45331 a b)) (p2933 a b)) (p20458 a b)) (p42204 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c906 a b)) (p2723 a b)) (p4942 a b)) (p2720 a b)) (p17888 a b)) (p17894 a b)) (p17853 a b)) (p15674 a b)) (p5817 a b)) (p5819 a b)) rfl
theorem p60949 : (c1881 a b) * TCGen.eval a b TCGen.B = (c8234 a b) := tc_inv a b (p60948 a b)
theorem p60950 : (c6026 a b) * TCGen.eval a b TCGen.a = (c10238 a b) := rfl
theorem p60951 : (c10238 a b) * TCGen.eval a b TCGen.A = (c6026 a b) := tc_inv a b (p60950 a b)
theorem p60952 : (c10238 a b) * TCGen.eval a b TCGen.a = (c6201 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c907 a b)) (p18661 a b)) (p5605 a b)) (p5607 a b)) (p8810 a b)) (p10359 a b)) (p32825 a b)) (p46796 a b)) (p24160 a b)) (p60950 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c907 a b)) (p2718 a b)) (p2723 a b)) (p20257 a b)) (p3100 a b)) (p20268 a b)) (p56153 a b)) rfl
theorem p60953 : (c6201 a b) * TCGen.eval a b TCGen.A = (c10238 a b) := tc_inv a b (p60952 a b)
theorem p60954 : (c1370 a b) * TCGen.eval a b TCGen.b = (c6850 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c907 a b)) (p18661 a b)) (p5853 a b)) (p18645 a b)) (p5040 a b)) (p32259 a b)) (p32253 a b)) (p30193 a b)) (p4105 a b)) (p4107 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c907 a b)) (p2718 a b)) (p20228 a b)) (p2936 a b)) (p3070 a b)) (p49193 a b)) (p60894 a b)) rfl
theorem p60955 : (c6850 a b) * TCGen.eval a b TCGen.B = (c1370 a b) := tc_inv a b (p60954 a b)
theorem p60956 : (c5727 a b) * TCGen.eval a b TCGen.a = (c5463 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c908 a b)) (p2721 a b)) (p4939 a b)) (p13048 a b)) (p13050 a b)) (p26781 a b)) (p29533 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c908 a b)) (p4941 a b)) (p20257 a b)) (p3100 a b)) (p21190 a b)) (p21192 a b)) rfl
theorem p60957 : (c5463 a b) * TCGen.eval a b TCGen.A = (c5727 a b) := tc_inv a b (p60956 a b)
theorem p60958 : (c6201 a b) * TCGen.eval a b TCGen.a = (c10239 a b) := rfl
theorem p60959 : (c10239 a b) * TCGen.eval a b TCGen.A = (c6201 a b) := tc_inv a b (p60958 a b)
theorem p60960 : (c10239 a b) * TCGen.eval a b TCGen.a = (c6026 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c909 a b)) (p20355 a b)) (p3097 a b)) (p21190 a b)) (p56147 a b)) (p60958 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c909 a b)) (p4942 a b)) (p2720 a b)) (p17888 a b)) (p17917 a b)) (p8821 a b)) (p8813 a b)) (p10212 a b)) (p15899 a b)) (p46799 a b)) (p24163 a b)) rfl
theorem p60961 : (c6026 a b) * TCGen.eval a b TCGen.A = (c10239 a b) := tc_inv a b (p60960 a b)
theorem p60962 : (c4693 a b) * TCGen.eval a b TCGen.a = (c3959 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c909 a b)) (p20355 a b)) (p3097 a b)) (p20268 a b)) (p56150 a b)) (p56151 a b)) (p16176 a b)) (p16174 a b)) (p16172 a b)) (p16171 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c909 a b)) (p20355 a b)) (p20357 a b)) (p13064 a b)) (p52572 a b)) (p52573 a b)) (p13066 a b)) rfl
theorem p60963 : (c4693 a b) = (c6976 a b) := tc_col_i a b (p60962 a b) (p52579 a b) rfl
theorem p60964 : (c6976 a b) = (c4693 a b) := tc_sym (p60963 a b)
theorem p60965 : (c4693 a b) = (c6976 a b) := tc_sym (p60964 a b)
theorem p60966 : (c4693 a b) * TCGen.eval a b TCGen.a = (c3959 a b) := tc_cong a b (p60965 a b) (p52578 a b) rfl
theorem p60967 : (c3959 a b) * TCGen.eval a b TCGen.A = (c4693 a b) := tc_inv a b (p60966 a b)
theorem p60968 : (c4693 a b) = (c6976 a b) := tc_sym (p60964 a b)
theorem p60969 : (c4692 a b) = (c6960 a b) := tc_col a b (p60968 a b) (p16172 a b) (p42271 a b)
theorem p60970 : (c6960 a b) = (c4692 a b) := tc_sym (p60969 a b)
theorem p60971 : (c4693 a b) = (c6976 a b) := tc_sym (p60964 a b)
theorem p60972 : (c10044 a b) = (c7008 a b) := tc_col a b (p60971 a b) (p60880 a b) (p52581 a b)
theorem p60973 : (c7008 a b) = (c10044 a b) := tc_sym (p60972 a b)
theorem p60974 : (c10044 a b) = (c7008 a b) := tc_sym (p60973 a b)
theorem p60975 : (c4692 a b) = (c6960 a b) := tc_sym (p60970 a b)
theorem p60976 : (c4692 a b) * TCGen.eval a b TCGen.A = (c3960 a b) := tc_cong a b (p60975 a b) (p27861 a b) rfl
theorem p60977 : (c3960 a b) * TCGen.eval a b TCGen.a = (c4692 a b) := tc_inv a b (p60976 a b)
theorem p60978 : (c4692 a b) = (c6960 a b) := tc_sym (p60970 a b)
theorem p60979 : (c4692 a b) * TCGen.eval a b TCGen.b = (c8270 a b) := tc_cong a b (p60978 a b) (p42347 a b) rfl
theorem p60980 : (c8270 a b) * TCGen.eval a b TCGen.B = (c4692 a b) := tc_inv a b (p60979 a b)
theorem p60981 : (c7008 a b) = (c10044 a b) := tc_sym (p60974 a b)
theorem p60982 : (c7007 a b) = (c8162 a b) := tc_col a b (p60981 a b) (p27978 a b) (p58787 a b)
theorem p60983 : (c8162 a b) = (c7007 a b) := tc_sym (p60982 a b)
theorem p60984 : (c7008 a b) = (c10044 a b) := tc_sym (p60974 a b)
theorem p60985 : (c7008 a b) * TCGen.eval a b TCGen.b = (c4693 a b) := tc_cong a b (p60984 a b) (p60881 a b) rfl
theorem p60986 : (c4693 a b) * TCGen.eval a b TCGen.B = (c7008 a b) := tc_inv a b (p60985 a b)
theorem p60987 : (c7008 a b) = (c10044 a b) := tc_sym (p60974 a b)
theorem p60988 : (c7008 a b) * TCGen.eval a b TCGen.B = (c9189 a b) := tc_cong a b (p60987 a b) (p58786 a b) rfl
theorem p60989 : (c9189 a b) * TCGen.eval a b TCGen.b = (c7008 a b) := tc_inv a b (p60988 a b)
theorem p60990 : (c7007 a b) = (c8162 a b) := tc_sym (p60983 a b)
theorem p60991 : (c7007 a b) * TCGen.eval a b TCGen.a = (c7737 a b) := tc_cong a b (p60990 a b) (p49145 a b) rfl
theorem p60992 : (c7737 a b) * TCGen.eval a b TCGen.A = (c7007 a b) := tc_inv a b (p60991 a b)
theorem p60993 : (c7007 a b) = (c8162 a b) := tc_sym (p60983 a b)
theorem p60994 : (c7007 a b) * TCGen.eval a b TCGen.b = (c8161 a b) := tc_cong a b (p60993 a b) (p41692 a b) rfl
theorem p60995 : (c8161 a b) * TCGen.eval a b TCGen.B = (c7007 a b) := tc_inv a b (p60994 a b)
theorem p60996 : (c9830 a b) * TCGen.eval a b TCGen.b = (c2921 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c911 a b)) (p2731 a b)) (p2733 a b)) (p2735 a b)) (p22222 a b)) (p4477 a b)) (p4479 a b)) (p53341 a b)) (p56459 a b)) (p56457 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c911 a b)) (p2834 a b)) (p7753 a b)) (p3135 a b)) (p3137 a b)) (p20598 a b)) (p9599 a b)) rfl
theorem p60997 : (c9830 a b) = (c8451 a b) := tc_col_i a b (p60996 a b) (p47625 a b) rfl
theorem p60998 : (c8451 a b) = (c9830 a b) := tc_sym (p60997 a b)
theorem p60999 : (c9830 a b) = (c8451 a b) := tc_sym (p60998 a b)
theorem p61000 : (c8451 a b) = (c9830 a b) := tc_sym (p60999 a b)
theorem p61001 : (c8451 a b) * TCGen.eval a b TCGen.A = (c9831 a b) := tc_cong a b (p61000 a b) (p56456 a b) rfl
theorem p61002 : (c9831 a b) * TCGen.eval a b TCGen.a = (c8451 a b) := tc_inv a b (p61001 a b)
theorem p61003 : (c8451 a b) = (c9830 a b) := tc_sym (p60999 a b)
theorem p61004 : (c8450 a b) = (c9829 a b) := tc_col a b (p61003 a b) (p43573 a b) (p56455 a b)
theorem p61005 : (c9829 a b) = (c8450 a b) := tc_sym (p61004 a b)
theorem p61006 : (c8450 a b) = (c9829 a b) := tc_sym (p61005 a b)
theorem p61007 : (c8449 a b) = (c9828 a b) := tc_col a b (p61006 a b) (p43571 a b) (p56453 a b)
theorem p61008 : (c9828 a b) = (c8449 a b) := tc_sym (p61007 a b)
theorem p61009 : (c8449 a b) = (c9828 a b) := tc_sym (p61008 a b)
theorem p61010 : (c8449 a b) * TCGen.eval a b TCGen.B = (c7549 a b) := tc_cong a b (p61009 a b) (p60678 a b) rfl
theorem p61012 : (c2724 a b) * TCGen.eval a b TCGen.a = (c9485 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c912 a b)) (p7729 a b)) (p1696 a b)) (p2913 a b)) (p2917 a b)) (p8787 a b)) (p9037 a b)) (p9039 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c912 a b)) (p7735 a b)) (p5009 a b)) (p52722 a b)) (p52632 a b)) rfl
theorem p61013 : (c9485 a b) * TCGen.eval a b TCGen.A = (c2724 a b) := tc_inv a b (p61012 a b)
theorem p61014 : (c9912 a b) * TCGen.eval a b TCGen.b = (c5346 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c918 a b)) (p2749 a b)) (p2660 a b)) (p3042 a b)) (p3040 a b)) (p3299 a b)) (p21164 a b)) (p47203 a b)) (p7273 a b)) (p7083 a b)) (p57460 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c918 a b)) (p2746 a b)) (p2971 a b)) (p3031 a b)) (p21647 a b)) (p21649 a b)) rfl
theorem p61015 : (c9912 a b) = (c10231 a b) := tc_col_i a b (p61014 a b) (p60831 a b) rfl
theorem p61016 : (c10231 a b) = (c9912 a b) := tc_sym (p61015 a b)
theorem p61017 : (c9912 a b) = (c10231 a b) := tc_sym (p61016 a b)
theorem p61018 : (c10232 a b) = (c10230 a b) := tc_col a b (p61017 a b) (p60835 a b) (p60829 a b)
theorem p61019 : (c10230 a b) = (c10232 a b) := tc_sym (p61018 a b)
theorem p61020 : (c10232 a b) = (c10230 a b) := tc_sym (p61019 a b)
theorem p61021 : (c9912 a b) = (c10231 a b) := tc_sym (p61016 a b)
theorem p61022 : (c9912 a b) * TCGen.eval a b TCGen.b = (c5346 a b) := tc_cong a b (p61021 a b) (p60830 a b) rfl
theorem p61023 : (c5346 a b) * TCGen.eval a b TCGen.B = (c9912 a b) := tc_inv a b (p61022 a b)
theorem p61024 : (c10230 a b) = (c10232 a b) := tc_sym (p61020 a b)
theorem p61025 : (c10230 a b) * TCGen.eval a b TCGen.a = (c9912 a b) := tc_cong a b (p61024 a b) (p60834 a b) rfl
theorem p61026 : (c9912 a b) * TCGen.eval a b TCGen.A = (c10230 a b) := tc_inv a b (p61025 a b)
theorem p61027 : (c10230 a b) = (c10232 a b) := tc_sym (p61020 a b)
theorem p61028 : (c10230 a b) * TCGen.eval a b TCGen.b = (c9965 a b) := tc_cong a b (p61027 a b) (p60833 a b) rfl
theorem p61029 : (c9965 a b) * TCGen.eval a b TCGen.B = (c10230 a b) := tc_inv a b (p61028 a b)
theorem p61030 : (c5960 a b) * TCGen.eval a b TCGen.a = (c7068 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c919 a b)) (p2748 a b)) (p2749 a b)) (p21127 a b)) (p3299 a b)) (p3301 a b)) (p21153 a b)) (p41091 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c919 a b)) (p10934 a b)) (p27613 a b)) (p27418 a b)) (p28210 a b)) rfl
theorem p61031 : (c7068 a b) * TCGen.eval a b TCGen.A = (c5960 a b) := tc_inv a b (p61030 a b)
theorem p61032 : (c9725 a b) * TCGen.eval a b TCGen.a = (c6411 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c919 a b)) (p2748 a b)) (p21136 a b)) (p3032 a b)) (p2973 a b)) (p2975 a b)) (p54796 a b)) (p54672 a b)) (p54674 a b)) (p55007 a b)) (path_step a b (path_step a b (path_nil a b (c919 a b)) (p11966 a b)) (p29952 a b)) rfl
theorem p61033 : (c9725 a b) = (c7022 a b) := tc_col_i a b (p61032 a b) (p29930 a b) rfl
theorem p61034 : (c7022 a b) = (c9725 a b) := tc_sym (p61033 a b)
theorem p61035 : (c9725 a b) = (c7022 a b) := tc_sym (p61034 a b)
theorem p61036 : (c7022 a b) = (c9725 a b) := tc_sym (p61035 a b)
theorem p61037 : (c7022 a b) * TCGen.eval a b TCGen.A = (c5640 a b) := tc_cong a b (p61036 a b) (p54983 a b) rfl
theorem p61038 : (c5640 a b) * TCGen.eval a b TCGen.a = (c7022 a b) := tc_inv a b (p61037 a b)
theorem p61039 : (c7022 a b) = (c9725 a b) := tc_sym (p61035 a b)
theorem p61040 : (c7022 a b) * TCGen.eval a b TCGen.b = (c9726 a b) := tc_cong a b (p61039 a b) (p54984 a b) rfl
theorem p61041 : (c9726 a b) * TCGen.eval a b TCGen.B = (c7022 a b) := tc_inv a b (p61040 a b)
theorem p61042 : (c7022 a b) = (c9725 a b) := tc_sym (p61035 a b)
theorem p61043 : (c7022 a b) * TCGen.eval a b TCGen.B = (c9692 a b) := tc_cong a b (p61042 a b) (p55008 a b) rfl
theorem p61044 : (c9692 a b) * TCGen.eval a b TCGen.b = (c7022 a b) := tc_inv a b (p61043 a b)
theorem p61045 : (c6719 a b) * TCGen.eval a b TCGen.a = (c10240 a b) := rfl
theorem p61046 : (c10240 a b) * TCGen.eval a b TCGen.A = (c6719 a b) := tc_inv a b (p61045 a b)
theorem p61047 : (c10240 a b) * TCGen.eval a b TCGen.b = (c10241 a b) := rfl
theorem p61048 : (c10241 a b) * TCGen.eval a b TCGen.B = (c10240 a b) := tc_inv a b (p61047 a b)
theorem p61049 : (c10241 a b) * TCGen.eval a b TCGen.A = (c8553 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c919 a b)) (p2748 a b)) (p21136 a b)) (p21647 a b)) (p7187 a b)) (p48694 a b)) (p6965 a b)) (p6963 a b)) (p57992 a b)) (p61045 a b)) (p61047 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c919 a b)) (p11966 a b)) (p3240 a b)) (p28012 a b)) (p28228 a b)) (p51977 a b)) rfl
theorem p61050 : (c8553 a b) * TCGen.eval a b TCGen.a = (c10241 a b) := tc_inv a b (p61049 a b)
theorem p61051 : (c7269 a b) * TCGen.eval a b TCGen.b = (c9740 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c919 a b)) (p2748 a b)) (p21136 a b)) (p21647 a b)) (p21649 a b)) (p42705 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c919 a b)) (p10934 a b)) (p10936 a b)) (p28089 a b)) (p49353 a b)) (p47352 a b)) (p52737 a b)) (p7887 a b)) (p27209 a b)) (p27225 a b)) (p55398 a b)) rfl
theorem p61052 : (c9740 a b) * TCGen.eval a b TCGen.B = (c7269 a b) := tc_inv a b (p61051 a b)
theorem p61057 : (c10225 a b) * TCGen.eval a b TCGen.a = (c5690 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c924 a b)) (p2765 a b)) (p2789 a b)) (p20110 a b)) (p9182 a b)) (p54856 a b)) (p42774 a b)) (p60723 a b)) (p60735 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c924 a b)) (p5860 a b)) (p30562 a b)) (p30580 a b)) (p30582 a b)) (p30598 a b)) (p30594 a b)) (p22595 a b)) rfl
theorem p61058 : (c10225 a b) = (c5777 a b) := tc_col_i a b (p61057 a b) (p54306 a b) rfl
theorem p61059 : (c5777 a b) = (c10225 a b) := tc_sym (p61058 a b)
theorem p61060 : (c10225 a b) = (c5777 a b) := tc_sym (p61059 a b)
theorem p61061 : (c5777 a b) = (c10225 a b) := tc_sym (p61060 a b)
theorem p61062 : (c9049 a b) = (c9348 a b) := tc_col a b (p61061 a b) (p48346 a b) (p60737 a b)
theorem p61063 : (c9348 a b) = (c9049 a b) := tc_sym (p61062 a b)
theorem p61064 : (c5777 a b) = (c10225 a b) := tc_sym (p61060 a b)
theorem p61065 : (c5777 a b) * TCGen.eval a b TCGen.B = (c2776 a b) := tc_cong a b (p61064 a b) (p60736 a b) rfl
theorem p61066 : (c2776 a b) * TCGen.eval a b TCGen.b = (c5777 a b) := tc_inv a b (p61065 a b)
theorem p61067 : (c9049 a b) = (c9348 a b) := tc_sym (p61063 a b)
theorem p61068 : (c9050 a b) = (c9347 a b) := tc_col a b (p61067 a b) (p48348 a b) (p51153 a b)
theorem p61069 : (c9347 a b) = (c9050 a b) := tc_sym (p61068 a b)
theorem p61070 : (c9049 a b) = (c9348 a b) := tc_sym (p61063 a b)
theorem p61071 : (c9049 a b) * TCGen.eval a b TCGen.b = (c2775 a b) := tc_cong a b (p61070 a b) (p51154 a b) rfl
theorem p61072 : (c2775 a b) * TCGen.eval a b TCGen.B = (c9049 a b) := tc_inv a b (p61071 a b)
theorem p61073 : (c9050 a b) = (c9347 a b) := tc_sym (p61069 a b)
theorem p61074 : (c10126 a b) = (c9346 a b) := tc_col a b (p61073 a b) (p59795 a b) (p51151 a b)
theorem p61075 : (c9346 a b) = (c10126 a b) := tc_sym (p61074 a b)
theorem p61076 : (c10126 a b) = (c9346 a b) := tc_sym (p61075 a b)
theorem p61077 : (c9346 a b) = (c10126 a b) := tc_sym (p61076 a b)
theorem p61078 : (c9346 a b) * TCGen.eval a b TCGen.A = (c7387 a b) := tc_cong a b (p61077 a b) (p59793 a b) rfl
theorem p61079 : (c7387 a b) * TCGen.eval a b TCGen.a = (c9346 a b) := tc_inv a b (p61078 a b)
theorem p61080 : (c9346 a b) = (c10126 a b) := tc_sym (p61076 a b)
theorem p61081 : (c9346 a b) * TCGen.eval a b TCGen.b = (c9050 a b) := tc_cong a b (p61080 a b) (p59794 a b) rfl
theorem p61082 : (c9050 a b) * TCGen.eval a b TCGen.B = (c9346 a b) := tc_inv a b (p61081 a b)
theorem p61083 : (c9346 a b) = (c10126 a b) := tc_sym (p61076 a b)
theorem p61084 : (c9346 a b) * TCGen.eval a b TCGen.B = (c4351 a b) := tc_cong a b (p61083 a b) (p59796 a b) rfl
theorem p61085 : (c4351 a b) * TCGen.eval a b TCGen.b = (c9346 a b) := tc_inv a b (p61084 a b)
theorem p61086 : (c9654 a b) * TCGen.eval a b TCGen.a = (c9640 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c924 a b)) (p2765 a b)) (p2789 a b)) (p2791 a b)) (p60813 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c924 a b)) (p5860 a b)) (p3022 a b)) (p9024 a b)) (p9021 a b)) (p9299 a b)) (p42846 a b)) (p26316 a b)) (p54131 a b)) (p54088 a b)) (p54201 a b)) (p54199 a b)) rfl
theorem p61087 : (c9640 a b) * TCGen.eval a b TCGen.A = (c9654 a b) := tc_inv a b (p61086 a b)
theorem p61088 : (c9641 a b) * TCGen.eval a b TCGen.B = (c10243 a b) := rfl
theorem p61089 : (c10243 a b) * TCGen.eval a b TCGen.b = (c9641 a b) := tc_inv a b (p61088 a b)
theorem p61090 : (c10243 a b) * TCGen.eval a b TCGen.B = (c9633 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c924 a b)) (p2765 a b)) (p2789 a b)) (p35867 a b)) (p54258 a b)) (p61086 a b)) (p54198 a b)) (p61088 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c924 a b)) (p2762 a b)) (p3019 a b)) (p9024 a b)) (p9021 a b)) (p36860 a b)) (p38092 a b)) (p26316 a b)) (p54131 a b)) rfl
theorem p61092 : (c8735 a b) * TCGen.eval a b TCGen.A = (c10244 a b) := rfl
theorem p61093 : (c10244 a b) * TCGen.eval a b TCGen.a = (c8735 a b) := tc_inv a b (p61092 a b)
theorem p61094 : (c10244 a b) * TCGen.eval a b TCGen.b = (c5691 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c924 a b)) (p2765 a b)) (p5849 a b)) (p3082 a b)) (p5833 a b)) (p5557 a b)) (p5242 a b)) (p5473 a b)) (p5710 a b)) (p40970 a b)) (p46084 a b)) (p61092 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c924 a b)) (p5860 a b)) (p30570 a b)) (p30598 a b)) (p30594 a b)) rfl
theorem p61095 : (c5691 a b) * TCGen.eval a b TCGen.B = (c10244 a b) := tc_inv a b (p61094 a b)
theorem p61096 : (c9640 a b) * TCGen.eval a b TCGen.b = (c6751 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c926 a b)) (p2789 a b)) (p2791 a b)) (p60813 a b)) (p61086 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c926 a b)) (p2780 a b)) (p2805 a b)) (p2990 a b)) (p5852 a b)) (p20478 a b)) (p27249 a b)) (p27247 a b)) rfl
theorem p61097 : (c9640 a b) = (c9849 a b) := tc_col_i a b (p61096 a b) (p56618 a b) rfl
theorem p61098 : (c9849 a b) = (c9640 a b) := tc_sym (p61097 a b)
theorem p61099 : (c9640 a b) = (c9849 a b) := tc_sym (p61098 a b)
theorem p61100 : (c9641 a b) = (c9850 a b) := tc_col a b (p61099 a b) (p54198 a b) (p56620 a b)
theorem p61101 : (c9850 a b) = (c9641 a b) := tc_sym (p61100 a b)
theorem p61102 : (c9640 a b) = (c9849 a b) := tc_sym (p61098 a b)
theorem p61103 : (c9640 a b) * TCGen.eval a b TCGen.b = (c6751 a b) := tc_cong a b (p61102 a b) (p56619 a b) rfl
theorem p61104 : (c6751 a b) * TCGen.eval a b TCGen.B = (c9640 a b) := tc_inv a b (p61103 a b)
theorem p61105 : (c9641 a b) = (c9850 a b) := tc_sym (p61101 a b)
theorem p61106 : (c9641 a b) * TCGen.eval a b TCGen.a = (c9653 a b) := tc_cong a b (p61105 a b) (p60819 a b) rfl
theorem p61107 : (c9653 a b) * TCGen.eval a b TCGen.A = (c9641 a b) := tc_inv a b (p61106 a b)
theorem p61108 : (c9641 a b) = (c9850 a b) := tc_sym (p61101 a b)
theorem p61109 : (c10243 a b) = (c9975 a b) := tc_col a b (p61108 a b) (p61088 a b) (p60822 a b)
theorem p61110 : (c9975 a b) = (c10243 a b) := tc_sym (p61109 a b)
theorem p61111 : (c10243 a b) = (c9975 a b) := tc_sym (p61110 a b)
theorem p61112 : (c9975 a b) = (c10243 a b) := tc_sym (p61111 a b)
theorem p61113 : (c9975 a b) * TCGen.eval a b TCGen.b = (c9641 a b) := tc_cong a b (p61112 a b) (p61089 a b) rfl
theorem p61114 : (c9641 a b) * TCGen.eval a b TCGen.B = (c9975 a b) := tc_inv a b (p61113 a b)
theorem p61115 : (c9975 a b) = (c10243 a b) := tc_sym (p61111 a b)
theorem p61116 : (c9975 a b) * TCGen.eval a b TCGen.B = (c9633 a b) := tc_cong a b (p61115 a b) (p61090 a b) rfl
theorem p61117 : (c9633 a b) * TCGen.eval a b TCGen.b = (c9975 a b) := tc_inv a b (p61116 a b)
theorem p61118 : (c5693 a b) * TCGen.eval a b TCGen.A = (c8073 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c932 a b)) (p20110 a b)) (p9182 a b)) (p9180 a b)) (p61066 a b)) (p54307 a b)) (p30665 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c932 a b)) (p35867 a b)) (p5637 a b)) (p15874 a b)) (p3426 a b)) (p5567 a b)) (p5569 a b)) (p35235 a b)) (p40829 a b)) (p40827 a b)) rfl
theorem p61119 : (c8073 a b) * TCGen.eval a b TCGen.a = (c5693 a b) := tc_inv a b (p61118 a b)
theorem p61120 : (c10049 a b) * TCGen.eval a b TCGen.a = (c10138 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c933 a b)) (p56557 a b)) (p25389 a b)) (p56550 a b)) (p23193 a b)) (p23192 a b)) (p56637 a b)) (p60566 a b)) (p58806 a b)) (p58805 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c933 a b)) (p56557 a b)) (p56573 a b)) (p59842 a b)) (p59879 a b)) (p59880 a b)) (p59873 a b)) rfl
theorem p61121 : (c10049 a b) = (c10137 a b) := tc_col_i a b (p61120 a b) (p59871 a b) rfl
theorem p61122 : (c10137 a b) = (c10049 a b) := tc_sym (p61121 a b)
theorem p61123 : (c10049 a b) = (c10137 a b) := tc_sym (p61122 a b)
theorem p61124 : (c10049 a b) * TCGen.eval a b TCGen.a = (c10138 a b) := tc_cong a b (p61123 a b) (p59870 a b) rfl
theorem p61125 : (c10138 a b) * TCGen.eval a b TCGen.A = (c10049 a b) := tc_inv a b (p61124 a b)
theorem p61126 : (c10049 a b) = (c10137 a b) := tc_sym (p61122 a b)
theorem p61127 : (c10048 a b) = (c10136 a b) := tc_col a b (p61126 a b) (p58806 a b) (p59869 a b)
theorem p61128 : (c10136 a b) = (c10048 a b) := tc_sym (p61127 a b)
theorem p61129 : (c10048 a b) = (c10136 a b) := tc_sym (p61128 a b)
theorem p61130 : (c10048 a b) * TCGen.eval a b TCGen.B = (c2924 a b) := tc_cong a b (p61129 a b) (p59921 a b) rfl
theorem p61131 : (c2924 a b) * TCGen.eval a b TCGen.b = (c10048 a b) := tc_inv a b (p61130 a b)
theorem p61132 : (c9613 a b) * TCGen.eval a b TCGen.A = (c10245 a b) := rfl
theorem p61133 : (c10245 a b) * TCGen.eval a b TCGen.a = (c9613 a b) := tc_inv a b (p61132 a b)
theorem p61135 : (c7167 a b) * TCGen.eval a b TCGen.A = (c10246 a b) := rfl
theorem p61136 : (c10246 a b) * TCGen.eval a b TCGen.a = (c7167 a b) := tc_inv a b (p61135 a b)
theorem p61137 : (c10246 a b) * TCGen.eval a b TCGen.b = (c9739 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c933 a b)) (p56557 a b)) (p25390 a b)) (p56391 a b)) (p5198 a b)) (p5200 a b)) (p60771 a b)) (p61135 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c933 a b)) (p2792 a b)) (p20110 a b)) (p11271 a b)) (p21738 a b)) (p8954 a b)) (p53483 a b)) (p8632 a b)) (p55170 a b)) rfl
theorem p61138 : (c9739 a b) * TCGen.eval a b TCGen.B = (c10246 a b) := tc_inv a b (p61137 a b)
theorem p61139 : (c10109 a b) * TCGen.eval a b TCGen.a = (c10247 a b) := rfl
theorem p61140 : (c10247 a b) * TCGen.eval a b TCGen.A = (c10109 a b) := tc_inv a b (p61139 a b)
theorem p61142 : (c10247 a b) * TCGen.eval a b TCGen.b = (c4549 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c934 a b)) (p2794 a b)) (p60813 a b)) (p54256 a b)) (p59623 a b)) (p61139 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c934 a b)) (p55085 a b)) (p1930 a b)) (p23546 a b)) (p39088 a b)) (p50625 a b)) (p31897 a b)) (p12590 a b)) (p40039 a b)) (p12595 a b)) (p39979 a b)) rfl
theorem p61143 : (c10247 a b) = (c5364 a b) := tc_col_i a b (p61142 a b) (p59974 a b) rfl
theorem p61144 : (c5364 a b) = (c10247 a b) := tc_sym (p61143 a b)
theorem p61145 : (c10247 a b) = (c5364 a b) := tc_sym (p61144 a b)
theorem p61146 : (c5364 a b) = (c10247 a b) := tc_sym (p61145 a b)
theorem p61147 : (c10077 a b) = (c10109 a b) := tc_col a b (p61146 a b) (p59134 a b) (p61140 a b)
theorem p61148 : (c10109 a b) = (c10077 a b) := tc_sym (p61147 a b)
theorem p61149 : (c10077 a b) = (c10109 a b) := tc_sym (p61148 a b)
theorem p61150 : (c10077 a b) * TCGen.eval a b TCGen.A = (c9396 a b) := tc_cong a b (p61149 a b) (p59619 a b) rfl
theorem p61151 : (c9396 a b) * TCGen.eval a b TCGen.a = (c10077 a b) := tc_inv a b (p61150 a b)
theorem p61152 : (c10077 a b) = (c10109 a b) := tc_sym (p61148 a b)
theorem p61153 : (c10078 a b) = (c10024 a b) := tc_col a b (p61152 a b) (p59138 a b) (p59620 a b)
theorem p61154 : (c10024 a b) = (c10078 a b) := tc_sym (p61153 a b)
theorem p61155 : (c10078 a b) = (c10024 a b) := tc_sym (p61154 a b)
theorem p61156 : (c10077 a b) = (c10109 a b) := tc_sym (p61148 a b)
theorem p61157 : (c10076 a b) = (c9653 a b) := tc_col a b (p61156 a b) (p59132 a b) (p59622 a b)
theorem p61158 : (c9653 a b) = (c10076 a b) := tc_sym (p61157 a b)
theorem p61159 : (c10076 a b) = (c9653 a b) := tc_sym (p61158 a b)
theorem p61160 : (c10024 a b) = (c10078 a b) := tc_sym (p61155 a b)
theorem p61161 : (c2284 a b) = (c10075 a b) := tc_col a b (p61160 a b) (p58556 a b) (p59136 a b)
theorem p61162 : (c10075 a b) = (c2284 a b) := tc_sym (p61161 a b)
theorem p61163 : (c10024 a b) = (c10078 a b) := tc_sym (p61155 a b)
theorem p61164 : (c10024 a b) * TCGen.eval a b TCGen.B = (c10077 a b) := tc_cong a b (p61163 a b) (p59137 a b) rfl
theorem p61165 : (c10077 a b) * TCGen.eval a b TCGen.b = (c10024 a b) := tc_inv a b (p61164 a b)
theorem p61166 : (c9653 a b) = (c10076 a b) := tc_sym (p61159 a b)
theorem p61167 : (c9653 a b) * TCGen.eval a b TCGen.b = (c10077 a b) := tc_cong a b (p61166 a b) (p59131 a b) rfl
theorem p61168 : (c10077 a b) * TCGen.eval a b TCGen.B = (c9653 a b) := tc_inv a b (p61167 a b)
theorem p61169 : (c2284 a b) = (c10075 a b) := tc_sym (p61162 a b)
theorem p61170 : (c10119 a b) = (c2369 a b) := tc_col a b (p61169 a b) (p59686 a b) (p59128 a b)
theorem p61171 : (c2369 a b) = (c10119 a b) := tc_sym (p61170 a b)
theorem p61172 : (c10119 a b) = (c2369 a b) := tc_sym (p61171 a b)
theorem p61173 : (c2369 a b) = (c10119 a b) := tc_sym (p61172 a b)
theorem p61174 : (c2369 a b) * TCGen.eval a b TCGen.a = (c2284 a b) := tc_cong a b (p61173 a b) (p59685 a b) rfl
theorem p61175 : (c2284 a b) * TCGen.eval a b TCGen.A = (c2369 a b) := tc_inv a b (p61174 a b)
theorem p61176 : (c2369 a b) = (c10119 a b) := tc_sym (p61172 a b)
theorem p61177 : (c10080 a b) = (c10120 a b) := tc_col a b (p61176 a b) (p59170 a b) (p59692 a b)
theorem p61178 : (c10120 a b) = (c10080 a b) := tc_sym (p61177 a b)
theorem p61182 : (c10080 a b) = (c10120 a b) := tc_sym (p61178 a b)
theorem p61183 : (c10210 a b) = (c10146 a b) := tc_col a b (p61182 a b) (p60485 a b) (p60112 a b)
theorem p61184 : (c10146 a b) = (c10210 a b) := tc_sym (p61183 a b)
theorem p61185 : (c10210 a b) = (c10146 a b) := tc_sym (p61184 a b)
theorem p61186 : (c10080 a b) = (c10120 a b) := tc_sym (p61178 a b)
theorem p61187 : (c10080 a b) * TCGen.eval a b TCGen.A = (c10177 a b) := tc_cong a b (p61186 a b) (p60346 a b) rfl
theorem p61188 : (c10177 a b) * TCGen.eval a b TCGen.a = (c10080 a b) := tc_inv a b (p61187 a b)
theorem p61189 : (c10080 a b) = (c10120 a b) := tc_sym (p61178 a b)
theorem p61190 : (c10081 a b) = (c10117 a b) := tc_col a b (p61189 a b) (p59172 a b) (p59690 a b)
theorem p61191 : (c10117 a b) = (c10081 a b) := tc_sym (p61190 a b)
theorem p61192 : (c10146 a b) = (c10210 a b) := tc_sym (p61185 a b)
theorem p61193 : (c10146 a b) * TCGen.eval a b TCGen.A = (c10080 a b) := tc_cong a b (p61192 a b) (p60486 a b) rfl
theorem p61194 : (c10080 a b) * TCGen.eval a b TCGen.a = (c10146 a b) := tc_inv a b (p61193 a b)
theorem p61195 : (c10146 a b) = (c10210 a b) := tc_sym (p61185 a b)
theorem p61196 : (c10145 a b) = (c10211 a b) := tc_col a b (p61195 a b) (p60093 a b) (p60487 a b)
theorem p61197 : (c10211 a b) = (c10145 a b) := tc_sym (p61196 a b)
theorem p61198 : (c10081 a b) = (c10117 a b) := tc_sym (p61191 a b)
theorem p61199 : (c10081 a b) * TCGen.eval a b TCGen.A = (c5325 a b) := tc_cong a b (p61198 a b) (p59680 a b) rfl
theorem p61200 : (c5325 a b) * TCGen.eval a b TCGen.a = (c10081 a b) := tc_inv a b (p61199 a b)
theorem p61201 : (c10145 a b) = (c10211 a b) := tc_sym (p61197 a b)
theorem p61202 : (c10145 a b) * TCGen.eval a b TCGen.a = (c8626 a b) := tc_cong a b (p61201 a b) (p60489 a b) rfl
theorem p61203 : (c8626 a b) * TCGen.eval a b TCGen.A = (c10145 a b) := tc_inv a b (p61202 a b)
theorem p61204 : (c9417 a b) * TCGen.eval a b TCGen.b = (c10248 a b) := rfl
theorem p61205 : (c10248 a b) * TCGen.eval a b TCGen.B = (c9417 a b) := tc_inv a b (p61204 a b)
theorem p61206 : (c10248 a b) * TCGen.eval a b TCGen.A = (c10249 a b) := rfl
theorem p61207 : (c10249 a b) * TCGen.eval a b TCGen.a = (c10248 a b) := tc_inv a b (p61206 a b)
theorem p61208 : (c10248 a b) * TCGen.eval a b TCGen.a = (c7082 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c935 a b)) (p2797 a b)) (p57068 a b)) (p56605 a b)) (p49647 a b)) (p49646 a b)) (p56601 a b)) (p61204 a b)) (p61206 a b)) (p61207 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c935 a b)) (p2797 a b)) (p57061 a b)) (p56530 a b)) (p34785 a b)) (p34784 a b)) (p41196 a b)) rfl
theorem p61209 : (c7082 a b) * TCGen.eval a b TCGen.A = (c10248 a b) := tc_inv a b (p61208 a b)
theorem p61210 : (c7199 a b) * TCGen.eval a b TCGen.a = (c10250 a b) := rfl
theorem p61211 : (c10250 a b) * TCGen.eval a b TCGen.A = (c7199 a b) := tc_inv a b (p61210 a b)
theorem p61212 : (c10250 a b) * TCGen.eval a b TCGen.a = (c10251 a b) := rfl
theorem p61213 : (c10251 a b) * TCGen.eval a b TCGen.A = (c10250 a b) := tc_inv a b (p61212 a b)
theorem p61214 : (c10251 a b) * TCGen.eval a b TCGen.b = (c10252 a b) := rfl
theorem p61215 : (c10252 a b) * TCGen.eval a b TCGen.B = (c10251 a b) := tc_inv a b (p61214 a b)
theorem p61216 : (c10252 a b) * TCGen.eval a b TCGen.b = (c10253 a b) := rfl
theorem p61217 : (c10253 a b) * TCGen.eval a b TCGen.B = (c10252 a b) := tc_inv a b (p61216 a b)
theorem p61218 : (c10253 a b) * TCGen.eval a b TCGen.a = (c9582 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c936 a b)) (p57068 a b)) (p11264 a b)) (p11266 a b)) (p56617 a b)) (p61210 a b)) (p61212 a b)) (p61214 a b)) (p61216 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c936 a b)) (p57061 a b)) (p60068 a b)) (p58690 a b)) (p57180 a b)) (p41238 a b)) (p41235 a b)) (p53552 a b)) rfl
theorem p61219 : (c9582 a b) * TCGen.eval a b TCGen.A = (c10253 a b) := tc_inv a b (p61218 a b)
theorem p61220 : (c10251 a b) * TCGen.eval a b TCGen.B = (c10254 a b) := rfl
theorem p61222 : (c10254 a b) * TCGen.eval a b TCGen.B = (c10253 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c936 a b)) (p57068 a b)) (p11264 a b)) (p56505 a b)) (p30542 a b)) (p61210 a b)) (p61212 a b)) (p61220 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c936 a b)) (p2799 a b)) (p50994 a b)) (p58690 a b)) (p57180 a b)) (p28927 a b)) (p41232 a b)) (p53552 a b)) (p61219 a b)) rfl
theorem p61223 : (c10253 a b) * TCGen.eval a b TCGen.b = (c10254 a b) := tc_inv a b (p61222 a b)
theorem p61224 : (c8206 a b) * TCGen.eval a b TCGen.a = (c7856 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c936 a b)) (p57068 a b)) (p56605 a b)) (p49647 a b)) (p59833 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c936 a b)) (p57061 a b)) (p59673 a b)) (p53681 a b)) (p8085 a b)) (p53674 a b)) (p59155 a b)) (p59168 a b)) (p59649 a b)) (p16814 a b)) (p50140 a b)) (p37598 a b)) rfl
theorem p61225 : (c7856 a b) * TCGen.eval a b TCGen.A = (c8206 a b) := tc_inv a b (p61224 a b)
theorem p61226 : (c1662 a b) * TCGen.eval a b TCGen.B = (c10255 a b) := rfl
theorem p61227 : (c10255 a b) * TCGen.eval a b TCGen.b = (c1662 a b) := tc_inv a b (p61226 a b)
theorem p61228 : (c10255 a b) * TCGen.eval a b TCGen.B = (c10256 a b) := rfl
theorem p61229 : (c10256 a b) * TCGen.eval a b TCGen.b = (c10255 a b) := tc_inv a b (p61228 a b)
theorem p61230 : (c10256 a b) * TCGen.eval a b TCGen.a = (c10257 a b) := rfl
theorem p61231 : (c10257 a b) * TCGen.eval a b TCGen.A = (c10256 a b) := tc_inv a b (p61230 a b)
theorem p61232 : (c10257 a b) * TCGen.eval a b TCGen.B = (c10258 a b) := rfl
theorem p61233 : (c10258 a b) * TCGen.eval a b TCGen.b = (c10257 a b) := tc_inv a b (p61232 a b)
theorem p61234 : (c10258 a b) * TCGen.eval a b TCGen.B = (c7986 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c936 a b)) (p57068 a b)) (p11263 a b)) (p28447 a b)) (p49649 a b)) (p56601 a b)) (p58174 a b)) (p61226 a b)) (p61228 a b)) (p61230 a b)) (p61232 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c936 a b)) (p2799 a b)) (p50994 a b)) (p60069 a b)) (p56530 a b)) (p60901 a b)) rfl
theorem p61235 : (c7986 a b) * TCGen.eval a b TCGen.b = (c10258 a b) := tc_inv a b (p61234 a b)
theorem p61236 : (c10248 a b) * TCGen.eval a b TCGen.b = (c10259 a b) := rfl
theorem p61237 : (c10259 a b) * TCGen.eval a b TCGen.B = (c10248 a b) := tc_inv a b (p61236 a b)
theorem p61239 : (c8068 a b) * TCGen.eval a b TCGen.a = (c7081 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c937 a b)) (p13798 a b)) (p25361 a b)) (p56575 a b)) (p40184 a b)) (p40186 a b)) (p40810 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c937 a b)) (p2800 a b)) (p57061 a b)) (p56530 a b)) (p41196 a b)) (p28250 a b)) rfl
theorem p61240 : (c7081 a b) * TCGen.eval a b TCGen.A = (c8068 a b) := tc_inv a b (p61239 a b)
theorem p61241 : (c7081 a b) * TCGen.eval a b TCGen.B = (c7986 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c937 a b)) (p13798 a b)) (p25392 a b)) (p56732 a b)) (p40184 a b)) (p8888 a b)) (p40813 a b)) (p61239 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c937 a b)) (p50994 a b)) (p60069 a b)) (p56530 a b)) (p60901 a b)) rfl
theorem p61242 : (c7081 a b) = (c10258 a b) := tc_col_i a b (p61241 a b) (p61235 a b) rfl
theorem p61243 : (c10258 a b) = (c7081 a b) := tc_sym (p61242 a b)
theorem p61244 : (c7081 a b) = (c10258 a b) := tc_sym (p61243 a b)
theorem p61245 : (c7082 a b) = (c10257 a b) := tc_col a b (p61244 a b) (p28249 a b) (p61233 a b)
theorem p61246 : (c10257 a b) = (c7082 a b) := tc_sym (p61245 a b)
theorem p61247 : (c7081 a b) = (c10258 a b) := tc_sym (p61243 a b)
theorem p61248 : (c7081 a b) * TCGen.eval a b TCGen.B = (c7986 a b) := tc_cong a b (p61247 a b) (p61234 a b) rfl
theorem p61249 : (c7986 a b) * TCGen.eval a b TCGen.b = (c7081 a b) := tc_inv a b (p61248 a b)
theorem p61250 : (c7082 a b) = (c10257 a b) := tc_sym (p61246 a b)
theorem p61251 : (c10248 a b) = (c10256 a b) := tc_col a b (p61250 a b) (p61209 a b) (p61231 a b)
theorem p61252 : (c10256 a b) = (c10248 a b) := tc_sym (p61251 a b)
theorem p61253 : (c10248 a b) = (c10256 a b) := tc_sym (p61252 a b)
theorem p61254 : (c10259 a b) = (c10255 a b) := tc_col a b (p61253 a b) (p61236 a b) (p61229 a b)
theorem p61255 : (c10255 a b) = (c10259 a b) := tc_sym (p61254 a b)
theorem p61256 : (c10259 a b) = (c10255 a b) := tc_sym (p61255 a b)
theorem p61257 : (c10255 a b) = (c10259 a b) := tc_sym (p61256 a b)
theorem p61258 : (c10255 a b) * TCGen.eval a b TCGen.B = (c10248 a b) := tc_cong a b (p61257 a b) (p61237 a b) rfl
theorem p61260 : (c10015 a b) * TCGen.eval a b TCGen.a = (c10260 a b) := rfl
theorem p61261 : (c10260 a b) * TCGen.eval a b TCGen.A = (c10015 a b) := tc_inv a b (p61260 a b)
theorem p61262 : (c10260 a b) * TCGen.eval a b TCGen.b = (c5367 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c937 a b)) (p13798 a b)) (p6337 a b)) (p8041 a b)) (p6758 a b)) (p6691 a b)) (p24367 a b)) (p24369 a b)) (p58434 a b)) (p58491 a b)) (p61260 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c937 a b)) (p2800 a b)) (p57061 a b)) (p56530 a b)) (p34785 a b)) (p20625 a b)) rfl
theorem p61264 : (c10260 a b) * TCGen.eval a b TCGen.B = (c8241 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c937 a b)) (p13798 a b)) (p6337 a b)) (p6335 a b)) (p6689 a b)) (p6691 a b)) (p24367 a b)) (p53917 a b)) (p58486 a b)) (p58491 a b)) (p61260 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c937 a b)) (p50994 a b)) (p60069 a b)) (p56530 a b)) (p34785 a b)) (p59675 a b)) rfl
theorem p61265 : (c10260 a b) = (c8242 a b) := tc_col_i a b (p61264 a b) (p42234 a b) rfl
theorem p61266 : (c8242 a b) = (c10260 a b) := tc_sym (p61265 a b)
theorem p61267 : (c10260 a b) = (c8242 a b) := tc_sym (p61266 a b)
theorem p61268 : (c8242 a b) = (c10260 a b) := tc_sym (p61267 a b)
theorem p61269 : (c8243 a b) = (c10015 a b) := tc_col a b (p61268 a b) (p42236 a b) (p61261 a b)
theorem p61270 : (c10015 a b) = (c8243 a b) := tc_sym (p61269 a b)
theorem p61271 : (c8242 a b) = (c10260 a b) := tc_sym (p61267 a b)
theorem p61272 : (c8242 a b) * TCGen.eval a b TCGen.b = (c5367 a b) := tc_cong a b (p61271 a b) (p61262 a b) rfl
theorem p61273 : (c5367 a b) * TCGen.eval a b TCGen.B = (c8242 a b) := tc_inv a b (p61272 a b)
theorem p61274 : (c8243 a b) = (c10015 a b) := tc_sym (p61270 a b)
theorem p61275 : (c8243 a b) * TCGen.eval a b TCGen.A = (c10003 a b) := tc_cong a b (p61274 a b) (p58492 a b) rfl
theorem p61276 : (c10003 a b) * TCGen.eval a b TCGen.a = (c8243 a b) := tc_inv a b (p61275 a b)
theorem p61277 : (c8243 a b) = (c10015 a b) := tc_sym (p61270 a b)
theorem p61278 : (c8236 a b) = (c10019 a b) := tc_col a b (p61277 a b) (p42238 a b) (p58503 a b)
theorem p61279 : (c10019 a b) = (c8236 a b) := tc_sym (p61278 a b)
theorem p61280 : (c8236 a b) = (c10019 a b) := tc_sym (p61279 a b)
theorem p61281 : (c8235 a b) = (c10020 a b) := tc_col a b (p61280 a b) (p42209 a b) (p58505 a b)
theorem p61282 : (c10020 a b) = (c8235 a b) := tc_sym (p61281 a b)
theorem p61283 : (c8235 a b) = (c10020 a b) := tc_sym (p61282 a b)
theorem p61284 : (c8235 a b) * TCGen.eval a b TCGen.b = (c9438 a b) := tc_cong a b (p61283 a b) (p58507 a b) rfl
theorem p61285 : (c9438 a b) * TCGen.eval a b TCGen.B = (c8235 a b) := tc_inv a b (p61284 a b)
theorem p61286 : (c6371 a b) * TCGen.eval a b TCGen.b = (c10261 a b) := rfl
theorem p61287 : (c10261 a b) * TCGen.eval a b TCGen.B = (c6371 a b) := tc_inv a b (p61286 a b)
theorem p61288 : (c10261 a b) * TCGen.eval a b TCGen.a = (c9897 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c938 a b)) (p2802 a b)) (p13798 a b)) (p25361 a b)) (p25384 a b)) (p53860 a b)) (p61286 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c938 a b)) (p8030 a b)) (p8022 a b)) (p19675 a b)) (p50984 a b)) (p57395 a b)) rfl
theorem p61289 : (c9897 a b) * TCGen.eval a b TCGen.A = (c10261 a b) := tc_inv a b (p61288 a b)
theorem p61290 : (c1745 a b) * TCGen.eval a b TCGen.a = (c10262 a b) := rfl
theorem p61291 : (c10262 a b) * TCGen.eval a b TCGen.A = (c1745 a b) := tc_inv a b (p61290 a b)
theorem p61292 : (c10262 a b) * TCGen.eval a b TCGen.a = (c998 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c939 a b)) (p2807 a b)) (p18636 a b)) (p18646 a b)) (p2988 a b)) (p31206 a b)) (p61290 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c939 a b)) (p3030 a b)) (p3082 a b)) (p5830 a b)) (p31813 a b)) (p11787 a b)) (p31944 a b)) (p31963 a b)) (p58612 a b)) (p32585 a b)) rfl
theorem p61293 : (c998 a b) * TCGen.eval a b TCGen.A = (c10262 a b) := tc_inv a b (p61292 a b)
theorem p61294 : (c10262 a b) * TCGen.eval a b TCGen.b = (c9873 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c940 a b)) (p18636 a b)) (p18646 a b)) (p2988 a b)) (p31206 a b)) (p61290 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c940 a b)) (p19267 a b)) (p28467 a b)) (p33967 a b)) (p33973 a b)) (p32466 a b)) (p57092 a b)) rfl
theorem p61295 : (c9873 a b) * TCGen.eval a b TCGen.B = (c10262 a b) := tc_inv a b (p61294 a b)
theorem p61296 : (c8736 a b) * TCGen.eval a b TCGen.b = (c9080 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c953 a b)) (p3071 a b)) (p3392 a b)) (p49717 a b)) (p42745 a b)) (p5380 a b)) (p5382 a b)) (p52733 a b)) (p60871 a b)) (p46088 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c953 a b)) (p3256 a b)) (p3119 a b)) (p3269 a b)) (p15462 a b)) (p15755 a b)) (p48804 a b)) rfl
theorem p61297 : (c9080 a b) * TCGen.eval a b TCGen.B = (c8736 a b) := tc_inv a b (p61296 a b)
theorem p61298 : (c1306 a b) * TCGen.eval a b TCGen.b = (c8368 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c954 a b)) (p2844 a b)) (p2846 a b)) (p20118 a b)) (p3908 a b)) (p20270 a b)) (p20503 a b)) (p60727 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c954 a b)) (p3952 a b)) (p10996 a b)) (p11045 a b)) (p44420 a b)) (p44443 a b)) (p14032 a b)) (p44457 a b)) (p42967 a b)) rfl
theorem p61299 : (c8368 a b) * TCGen.eval a b TCGen.B = (c1306 a b) := tc_inv a b (p61298 a b)
theorem p61300 : (c1678 a b) * TCGen.eval a b TCGen.b = (c10263 a b) := rfl
theorem p61301 : (c10263 a b) * TCGen.eval a b TCGen.B = (c1678 a b) := tc_inv a b (p61300 a b)
theorem p61302 : (c10263 a b) * TCGen.eval a b TCGen.a = (c10264 a b) := rfl
theorem p61303 : (c10264 a b) * TCGen.eval a b TCGen.A = (c10263 a b) := tc_inv a b (p61302 a b)
theorem p61304 : (c10264 a b) * TCGen.eval a b TCGen.a = (c10265 a b) := rfl
theorem p61305 : (c10265 a b) * TCGen.eval a b TCGen.A = (c10264 a b) := tc_inv a b (p61304 a b)
theorem p61306 : (c10265 a b) * TCGen.eval a b TCGen.b = (c1380 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c954 a b)) (p2844 a b)) (p2846 a b)) (p32034 a b)) (p3131 a b)) (p31180 a b)) (p5196 a b)) (p5198 a b)) (p61300 a b)) (p61302 a b)) (p61304 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c954 a b)) (p3952 a b)) (p10971 a b)) (p3683 a b)) (p3680 a b)) (p4132 a b)) rfl
theorem p61307 : (c1380 a b) * TCGen.eval a b TCGen.B = (c10265 a b) := tc_inv a b (p61306 a b)
theorem p61308 : (c5303 a b) * TCGen.eval a b TCGen.B = (c10266 a b) := rfl
theorem p61309 : (c10266 a b) * TCGen.eval a b TCGen.b = (c5303 a b) := tc_inv a b (p61308 a b)
theorem p61310 : (c10266 a b) * TCGen.eval a b TCGen.a = (c10267 a b) := rfl
theorem p61312 : (c10267 a b) * TCGen.eval a b TCGen.a = (c7966 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c954 a b)) (p2844 a b)) (p2846 a b)) (p2848 a b)) (p3134 a b)) (p31180 a b)) (p5196 a b)) (p31177 a b)) (p61308 a b)) (p61310 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c954 a b)) (p3552 a b)) (p3685 a b)) (p3683 a b)) (p3680 a b)) (p10988 a b)) (p54128 a b)) rfl
theorem p61313 : (c7966 a b) * TCGen.eval a b TCGen.A = (c10267 a b) := tc_inv a b (p61312 a b)
theorem p61314 : (c3397 a b) * TCGen.eval a b TCGen.a = (c10268 a b) := rfl
theorem p61315 : (c10268 a b) * TCGen.eval a b TCGen.A = (c3397 a b) := tc_inv a b (p61314 a b)
theorem p61317 : (c10268 a b) * TCGen.eval a b TCGen.a = (c3575 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c955 a b)) (p2846 a b)) (p20118 a b)) (p3909 a b)) (p3952 a b)) (p11003 a b)) (p44419 a b)) (p11044 a b)) (p10994 a b)) (p61314 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c955 a b)) (p3732 a b)) (p3734 a b)) (p28467 a b)) (p33967 a b)) (p11537 a b)) (p11539 a b)) rfl
theorem p61318 : (c10268 a b) = (c6474 a b) := tc_col_i a b (p61317 a b) (p33935 a b) rfl
theorem p61319 : (c6474 a b) = (c10268 a b) := tc_sym (p61318 a b)
theorem p61320 : (c10268 a b) = (c6474 a b) := tc_sym (p61319 a b)
theorem p61321 : (c6474 a b) = (c10268 a b) := tc_sym (p61320 a b)
theorem p61322 : (c7709 a b) = (c3397 a b) := tc_col a b (p61321 a b) (p33918 a b) (p61315 a b)
theorem p61323 : (c3397 a b) = (c7709 a b) := tc_sym (p61322 a b)
theorem p61324 : (c7709 a b) = (c3397 a b) := tc_sym (p61323 a b)
theorem p61325 : (c3397 a b) = (c7709 a b) := tc_sym (p61324 a b)
theorem p61326 : (c3397 a b) * TCGen.eval a b TCGen.a = (c6474 a b) := tc_cong a b (p61325 a b) (p33919 a b) rfl
theorem p61327 : (c6474 a b) * TCGen.eval a b TCGen.A = (c3397 a b) := tc_inv a b (p61326 a b)
theorem p61328 : (c7196 a b) * TCGen.eval a b TCGen.a = (c9876 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c955 a b)) (p2846 a b)) (p20118 a b)) (p3908 a b)) (p11116 a b)) (p30531 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c955 a b)) (p20156 a b)) (p22793 a b)) (p1973 a b)) (p5582 a b)) (p5580 a b)) (p13198 a b)) (p24819 a b)) (p57268 a b)) (p57133 a b)) (p57135 a b)) rfl
theorem p61329 : (c9876 a b) * TCGen.eval a b TCGen.A = (c7196 a b) := tc_inv a b (p61328 a b)
theorem p61330 : (c9345 a b) * TCGen.eval a b TCGen.a = (c3635 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c955 a b)) (p2846 a b)) (p20118 a b)) (p20144 a b)) (p20140 a b)) (p20141 a b)) (p10884 a b)) (p51949 a b)) (p51148 a b)) (p51149 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c955 a b)) (p2846 a b)) (p32034 a b)) (p3130 a b)) (p3128 a b)) (p3127 a b)) (p32020 a b)) rfl
theorem p61331 : (c9345 a b) = (c3646 a b) := tc_col_i a b (p61330 a b) (p32009 a b) rfl
theorem p61332 : (c3646 a b) = (c9345 a b) := tc_sym (p61331 a b)
theorem p61333 : (c9345 a b) = (c3646 a b) := tc_sym (p61332 a b)
theorem p61334 : (c3646 a b) = (c9345 a b) := tc_sym (p61333 a b)
theorem p61335 : (c3646 a b) * TCGen.eval a b TCGen.A = (c9346 a b) := tc_cong a b (p61334 a b) (p51148 a b) rfl
theorem p61336 : (c9346 a b) * TCGen.eval a b TCGen.a = (c3646 a b) := tc_inv a b (p61335 a b)
theorem p61337 : (c3646 a b) = (c9345 a b) := tc_sym (p61333 a b)
theorem p61338 : (c3647 a b) = (c3364 a b) := tc_col a b (p61337 a b) (p32011 a b) (p51950 a b)
theorem p61339 : (c3364 a b) = (c3647 a b) := tc_sym (p61338 a b)
theorem p61340 : (c3647 a b) = (c3364 a b) := tc_sym (p61339 a b)
theorem p61341 : (c3646 a b) = (c9345 a b) := tc_sym (p61333 a b)
theorem p61342 : (c3645 a b) = (c9256 a b) := tc_col a b (p61341 a b) (p12125 a b) (p51147 a b)
theorem p61343 : (c9256 a b) = (c3645 a b) := tc_sym (p61342 a b)
theorem p61344 : (c3364 a b) = (c3647 a b) := tc_sym (p61340 a b)
theorem p61345 : (c9429 a b) = (c3644 a b) := tc_col a b (p61344 a b) (p51945 a b) (p12129 a b)
theorem p61346 : (c3644 a b) = (c9429 a b) := tc_sym (p61345 a b)
theorem p61347 : (c9429 a b) = (c3644 a b) := tc_sym (p61346 a b)
theorem p61348 : (c3364 a b) = (c3647 a b) := tc_sym (p61340 a b)
theorem p61349 : (c3364 a b) * TCGen.eval a b TCGen.B = (c3646 a b) := tc_cong a b (p61348 a b) (p32012 a b) rfl
theorem p61350 : (c3646 a b) * TCGen.eval a b TCGen.b = (c3364 a b) := tc_inv a b (p61349 a b)
theorem p61351 : (c3645 a b) = (c9256 a b) := tc_sym (p61343 a b)
theorem p61352 : (c3645 a b) * TCGen.eval a b TCGen.a = (c9257 a b) := tc_cong a b (p61351 a b) (p50430 a b) rfl
theorem p61353 : (c9257 a b) * TCGen.eval a b TCGen.A = (c3645 a b) := tc_inv a b (p61352 a b)
theorem p61354 : (c3645 a b) = (c9256 a b) := tc_sym (p61343 a b)
theorem p61355 : (c3645 a b) * TCGen.eval a b TCGen.A = (c9255 a b) := tc_cong a b (p61354 a b) (p50429 a b) rfl
theorem p61356 : (c9255 a b) * TCGen.eval a b TCGen.a = (c3645 a b) := tc_inv a b (p61355 a b)
theorem p61357 : (c3644 a b) = (c9429 a b) := tc_sym (p61347 a b)
theorem p61358 : (c3644 a b) * TCGen.eval a b TCGen.a = (c10223 a b) := tc_cong a b (p61357 a b) (p60715 a b) rfl
theorem p61359 : (c10223 a b) * TCGen.eval a b TCGen.A = (c3644 a b) := tc_inv a b (p61358 a b)
theorem p61360 : (c3644 a b) = (c9429 a b) := tc_sym (p61347 a b)
theorem p61361 : (c3644 a b) * TCGen.eval a b TCGen.B = (c3364 a b) := tc_cong a b (p61360 a b) (p51946 a b) rfl
theorem p61362 : (c3364 a b) * TCGen.eval a b TCGen.b = (c3644 a b) := tc_inv a b (p61361 a b)
theorem p61363 : (c7197 a b) * TCGen.eval a b TCGen.b = (c10134 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c956 a b)) (p20118 a b)) (p3908 a b)) (p11116 a b)) (p30531 a b)) (p30533 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c956 a b)) (p2848 a b)) (p3134 a b)) (p20296 a b)) (p25391 a b)) (p56573 a b)) (p59842 a b)) rfl
theorem p61364 : (c7197 a b) = (c10138 a b) := tc_col_i a b (p61363 a b) (p59873 a b) rfl
theorem p61365 : (c10138 a b) = (c7197 a b) := tc_sym (p61364 a b)
theorem p61366 : (c7197 a b) = (c10138 a b) := tc_sym (p61365 a b)
theorem p61367 : (c7197 a b) * TCGen.eval a b TCGen.A = (c10049 a b) := tc_cong a b (p61366 a b) (p61125 a b) rfl
theorem p61368 : (c10049 a b) * TCGen.eval a b TCGen.a = (c7197 a b) := tc_inv a b (p61367 a b)
theorem p61369 : (c7197 a b) = (c10138 a b) := tc_sym (p61365 a b)
theorem p61370 : (c7197 a b) * TCGen.eval a b TCGen.b = (c10134 a b) := tc_cong a b (p61369 a b) (p59872 a b) rfl
theorem p61371 : (c10134 a b) * TCGen.eval a b TCGen.B = (c7197 a b) := tc_inv a b (p61370 a b)
theorem p61372 : (c7196 a b) * TCGen.eval a b TCGen.B = (c7987 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c956 a b)) (p20118 a b)) (p20144 a b)) (p20146 a b)) (p30531 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c956 a b)) (p32034 a b)) (p3131 a b)) (p20296 a b)) (p50343 a b)) (p24694 a b)) (p59842 a b)) (p60874 a b)) rfl
theorem p61373 : (c7196 a b) = (c9701 a b) := tc_col_i a b (p61372 a b) (p54697 a b) rfl
theorem p61374 : (c9701 a b) = (c7196 a b) := tc_sym (p61373 a b)
theorem p61375 : (c7196 a b) = (c9701 a b) := tc_sym (p61374 a b)
theorem p61376 : (c9876 a b) = (c9702 a b) := tc_col a b (p61375 a b) (p61328 a b) (p54699 a b)
theorem p61377 : (c9702 a b) = (c9876 a b) := tc_sym (p61376 a b)
theorem p61378 : (c9876 a b) = (c9702 a b) := tc_sym (p61377 a b)
theorem p61382 : (c7196 a b) = (c9701 a b) := tc_sym (p61374 a b)
theorem p61383 : (c7196 a b) * TCGen.eval a b TCGen.B = (c7987 a b) := tc_cong a b (p61382 a b) (p54698 a b) rfl
theorem p61384 : (c7987 a b) * TCGen.eval a b TCGen.b = (c7196 a b) := tc_inv a b (p61383 a b)
theorem p61385 : (c9702 a b) = (c9876 a b) := tc_sym (p61378 a b)
theorem p61386 : (c9703 a b) = (c7983 a b) := tc_col a b (p61385 a b) (p54701 a b) (p57131 a b)
theorem p61387 : (c7983 a b) = (c9703 a b) := tc_sym (p61386 a b)
theorem p61388 : (c9703 a b) = (c7983 a b) := tc_sym (p61387 a b)
theorem p61389 : (c9702 a b) = (c9876 a b) := tc_sym (p61378 a b)
theorem p61390 : (c9702 a b) * TCGen.eval a b TCGen.A = (c7196 a b) := tc_cong a b (p61389 a b) (p61329 a b) rfl
theorem p61391 : (c7196 a b) * TCGen.eval a b TCGen.a = (c9702 a b) := tc_inv a b (p61390 a b)
theorem p61392 : (c9702 a b) = (c9876 a b) := tc_sym (p61378 a b)
theorem p61393 : (c9702 a b) * TCGen.eval a b TCGen.b = (c9877 a b) := tc_cong a b (p61392 a b) (p57136 a b) rfl
theorem p61394 : (c9877 a b) * TCGen.eval a b TCGen.B = (c9702 a b) := tc_inv a b (p61393 a b)
theorem p61395 : (c9702 a b) = (c9876 a b) := tc_sym (p61378 a b)
theorem p61396 : (c9702 a b) * TCGen.eval a b TCGen.B = (c9875 a b) := tc_cong a b (p61395 a b) (p57130 a b) rfl
theorem p61397 : (c9875 a b) * TCGen.eval a b TCGen.b = (c9702 a b) := tc_inv a b (p61396 a b)
theorem p61398 : (c7983 a b) = (c9703 a b) := tc_sym (p61388 a b)
theorem p61399 : (c7983 a b) * TCGen.eval a b TCGen.A = (c9702 a b) := tc_cong a b (p61398 a b) (p54702 a b) rfl
theorem p61400 : (c9702 a b) * TCGen.eval a b TCGen.a = (c7983 a b) := tc_inv a b (p61399 a b)
theorem p61401 : (c7983 a b) = (c9703 a b) := tc_sym (p61388 a b)
theorem p61402 : (c7983 a b) * TCGen.eval a b TCGen.b = (c2732 a b) := tc_cong a b (p61401 a b) (p54703 a b) rfl
theorem p61403 : (c2732 a b) * TCGen.eval a b TCGen.B = (c7983 a b) := tc_inv a b (p61402 a b)
theorem p61404 : (c7967 a b) * TCGen.eval a b TCGen.a = (c10266 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c956 a b)) (p20118 a b)) (p3909 a b)) (p3552 a b)) (p3685 a b)) (p3720 a b)) (p11893 a b)) (p10988 a b)) (p54128 a b)) (p39596 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c956 a b)) (p2848 a b)) (p3134 a b)) (p20296 a b)) (p56391 a b)) (p31177 a b)) (p61308 a b)) rfl
theorem p61405 : (c10266 a b) * TCGen.eval a b TCGen.A = (c7967 a b) := tc_inv a b (p61404 a b)
theorem p61406 : (c10265 a b) * TCGen.eval a b TCGen.a = (c10269 a b) := rfl
theorem p61408 : (c10269 a b) * TCGen.eval a b TCGen.a = (c10263 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c956 a b)) (p20118 a b)) (p3909 a b)) (p3952 a b)) (p10971 a b)) (p3720 a b)) (p11893 a b)) (p4132 a b)) (p61307 a b)) (p61406 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c956 a b)) (p32034 a b)) (p3131 a b)) (p20296 a b)) (p56391 a b)) (p5198 a b)) (p61300 a b)) rfl
theorem p61410 : (c7933 a b) * TCGen.eval a b TCGen.a = (c3795 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c956 a b)) (p20118 a b)) (p3908 a b)) (p3906 a b)) (p3904 a b)) (p60588 a b)) (p10806 a b)) (p10804 a b)) (p20420 a b)) (p4962 a b)) (p20428 a b)) (p5394 a b)) (p38110 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c956 a b)) (p32034 a b)) (p32052 a b)) (p44397 a b)) rfl
theorem p61411 : (c3795 a b) * TCGen.eval a b TCGen.A = (c7933 a b) := tc_inv a b (p61410 a b)
theorem p61412 : (c10212 a b) * TCGen.eval a b TCGen.B = (c7061 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c957 a b)) (p39763 a b)) (p16300 a b)) (p30883 a b)) (p54843 a b)) (p60494 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c957 a b)) (p2881 a b)) (p15587 a b)) (p21529 a b)) (p54817 a b)) (p27225 a b)) (p54830 a b)) rfl
theorem p61413 : (c7061 a b) * TCGen.eval a b TCGen.b = (c10212 a b) := tc_inv a b (p61412 a b)
theorem p61414 : (c10227 a b) * TCGen.eval a b TCGen.b = (c6989 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c957 a b)) (p39763 a b)) (p48794 a b)) (p61384 a b)) (p30533 a b)) (p30535 a b)) (p58842 a b)) (p60765 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c957 a b)) (p2880 a b)) (p2889 a b)) (p21529 a b)) (p53492 a b)) (p42185 a b)) (p9816 a b)) (p9814 a b)) (p42199 a b)) rfl
theorem p61415 : (c10227 a b) = (c8275 a b) := tc_col_i a b (p61414 a b) (p42360 a b) rfl
theorem p61416 : (c8275 a b) = (c10227 a b) := tc_sym (p61415 a b)
theorem p61417 : (c10227 a b) = (c8275 a b) := tc_sym (p61416 a b)
theorem p61418 : (c8275 a b) = (c10227 a b) := tc_sym (p61417 a b)
theorem p61419 : (c8274 a b) = (c10228 a b) := tc_col a b (p61418 a b) (p42358 a b) (p60767 a b)
theorem p61420 : (c10228 a b) = (c8274 a b) := tc_sym (p61419 a b)
theorem p61421 : (c8275 a b) = (c10227 a b) := tc_sym (p61417 a b)
theorem p61422 : (c8275 a b) * TCGen.eval a b TCGen.B = (c10048 a b) := tc_cong a b (p61421 a b) (p60766 a b) rfl
theorem p61423 : (c10048 a b) * TCGen.eval a b TCGen.b = (c8275 a b) := tc_inv a b (p61422 a b)
theorem p61424 : (c8274 a b) = (c10228 a b) := tc_sym (p61420 a b)
theorem p61425 : (c8273 a b) = (c4922 a b) := tc_col a b (p61424 a b) (p42356 a b) (p60769 a b)
theorem p61426 : (c4922 a b) = (c8273 a b) := tc_sym (p61425 a b)
theorem p61427 : (c8273 a b) = (c4922 a b) := tc_sym (p61426 a b)
theorem p61428 : (c4922 a b) = (c8273 a b) := tc_sym (p61427 a b)
theorem p61429 : (c10161 a b) = (c8272 a b) := tc_col a b (p61428 a b) (p60189 a b) (p42354 a b)
theorem p61430 : (c8272 a b) = (c10161 a b) := tc_sym (p61429 a b)
theorem p61431 : (c10161 a b) = (c8272 a b) := tc_sym (p61430 a b)
theorem p61432 : (c4922 a b) = (c8273 a b) := tc_sym (p61427 a b)
theorem p61433 : (c4922 a b) * TCGen.eval a b TCGen.b = (c8274 a b) := tc_cong a b (p61432 a b) (p42355 a b) rfl
theorem p61434 : (c8274 a b) * TCGen.eval a b TCGen.B = (c4922 a b) := tc_inv a b (p61433 a b)
theorem p61435 : (c8272 a b) = (c10161 a b) := tc_sym (p61431 a b)
theorem p61436 : (c8272 a b) * TCGen.eval a b TCGen.a = (c4922 a b) := tc_cong a b (p61435 a b) (p60190 a b) rfl
theorem p61437 : (c4922 a b) * TCGen.eval a b TCGen.A = (c8272 a b) := tc_inv a b (p61436 a b)
theorem p61438 : (c8272 a b) = (c10161 a b) := tc_sym (p61431 a b)
theorem p61439 : (c8271 a b) = (c10160 a b) := tc_col a b (p61438 a b) (p42352 a b) (p60156 a b)
theorem p61440 : (c10160 a b) = (c8271 a b) := tc_sym (p61439 a b)
theorem p61441 : (c8271 a b) = (c10160 a b) := tc_sym (p61440 a b)
theorem p61442 : (c8271 a b) * TCGen.eval a b TCGen.A = (c10159 a b) := tc_cong a b (p61441 a b) (p60154 a b) rfl
theorem p61443 : (c10159 a b) * TCGen.eval a b TCGen.a = (c8271 a b) := tc_inv a b (p61442 a b)
theorem p61444 : (c2923 a b) * TCGen.eval a b TCGen.a = (c2992 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c957 a b)) (p39763 a b)) (p48794 a b)) (p60875 a b)) (p61371 a b)) (p30535 a b)) (p58842 a b)) (p61130 a b)) (p9606 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c957 a b)) (p2881 a b)) (p15587 a b)) (p21529 a b)) (p53492 a b)) (p21555 a b)) (p42197 a b)) (p9814 a b)) rfl
theorem p61445 : (c2923 a b) = (c6989 a b) := tc_col_i a b (p61444 a b) (p42199 a b) rfl
theorem p61446 : (c6989 a b) = (c2923 a b) := tc_sym (p61445 a b)
theorem p61447 : (c2923 a b) = (c6989 a b) := tc_sym (p61446 a b)
theorem p61448 : (c2923 a b) * TCGen.eval a b TCGen.a = (c2992 a b) := tc_cong a b (p61447 a b) (p42200 a b) rfl
theorem p61449 : (c2992 a b) * TCGen.eval a b TCGen.A = (c2923 a b) := tc_inv a b (p61448 a b)
theorem p61450 : (c2923 a b) = (c6989 a b) := tc_sym (p61446 a b)
theorem p61451 : (c2922 a b) = (c7002 a b) := tc_col a b (p61450 a b) (p9604 a b) (p48762 a b)
theorem p61452 : (c7002 a b) = (c2922 a b) := tc_sym (p61451 a b)
theorem p61453 : (c2923 a b) = (c6989 a b) := tc_sym (p61446 a b)
theorem p61454 : (c10007 a b) = (c8275 a b) := tc_col a b (p61453 a b) (p58451 a b) (p42360 a b)
theorem p61455 : (c8275 a b) = (c10007 a b) := tc_sym (p61454 a b)
theorem p61456 : (c10007 a b) = (c8275 a b) := tc_sym (p61455 a b)
theorem p61457 : (c2922 a b) = (c7002 a b) := tc_sym (p61452 a b)
theorem p61458 : (c2922 a b) * TCGen.eval a b TCGen.A = (c2993 a b) := tc_cong a b (p61457 a b) (p42191 a b) rfl
theorem p61459 : (c2993 a b) * TCGen.eval a b TCGen.a = (c2922 a b) := tc_inv a b (p61458 a b)
theorem p61460 : (c2922 a b) = (c7002 a b) := tc_sym (p61452 a b)
theorem p61461 : (c8450 a b) = (c7003 a b) := tc_col a b (p61460 a b) (p58337 a b) (p27967 a b)
theorem p61462 : (c7003 a b) = (c8450 a b) := tc_sym (p61461 a b)
theorem p61463 : (c8450 a b) = (c7003 a b) := tc_sym (p61462 a b)
theorem p61464 : (c8275 a b) = (c10007 a b) := tc_sym (p61456 a b)
theorem p61465 : (c8275 a b) * TCGen.eval a b TCGen.A = (c10006 a b) := tc_cong a b (p61464 a b) (p58449 a b) rfl
theorem p61466 : (c10006 a b) * TCGen.eval a b TCGen.a = (c8275 a b) := tc_inv a b (p61465 a b)
theorem p61467 : (c8275 a b) = (c10007 a b) := tc_sym (p61456 a b)
theorem p61468 : (c8275 a b) * TCGen.eval a b TCGen.b = (c2923 a b) := tc_cong a b (p61467 a b) (p58450 a b) rfl
theorem p61469 : (c2923 a b) * TCGen.eval a b TCGen.B = (c8275 a b) := tc_inv a b (p61468 a b)
theorem p61470 : (c7003 a b) = (c8450 a b) := tc_sym (p61463 a b)
theorem p61471 : (c7003 a b) * TCGen.eval a b TCGen.a = (c9123 a b) := tc_cong a b (p61470 a b) (p58333 a b) rfl
theorem p61472 : (c9123 a b) * TCGen.eval a b TCGen.A = (c7003 a b) := tc_inv a b (p61471 a b)
theorem p61473 : (c7003 a b) = (c8450 a b) := tc_sym (p61463 a b)
theorem p61474 : (c7004 a b) = (c8449 a b) := tc_col a b (p61473 a b) (p27969 a b) (p43571 a b)
theorem p61475 : (c8449 a b) = (c7004 a b) := tc_sym (p61474 a b)
theorem p61476 : (c7003 a b) = (c8450 a b) := tc_sym (p61463 a b)
theorem p61477 : (c7003 a b) * TCGen.eval a b TCGen.b = (c8451 a b) := tc_cong a b (p61476 a b) (p43572 a b) rfl
theorem p61478 : (c8451 a b) * TCGen.eval a b TCGen.B = (c7003 a b) := tc_inv a b (p61477 a b)
theorem p61479 : (c7003 a b) = (c8450 a b) := tc_sym (p61463 a b)
theorem p61480 : (c7003 a b) * TCGen.eval a b TCGen.B = (c2922 a b) := tc_cong a b (p61479 a b) (p58336 a b) rfl
theorem p61481 : (c2922 a b) * TCGen.eval a b TCGen.b = (c7003 a b) := tc_inv a b (p61480 a b)
theorem p61482 : (c7004 a b) = (c8449 a b) := tc_sym (p61475 a b)
theorem p61483 : (c7004 a b) * TCGen.eval a b TCGen.A = (c8448 a b) := tc_cong a b (p61482 a b) (p43569 a b) rfl
theorem p61484 : (c8448 a b) * TCGen.eval a b TCGen.a = (c7004 a b) := tc_inv a b (p61483 a b)
theorem p61485 : (c7004 a b) = (c8449 a b) := tc_sym (p61475 a b)
theorem p61486 : (c7004 a b) * TCGen.eval a b TCGen.B = (c7549 a b) := tc_cong a b (p61485 a b) (p61010 a b) rfl
theorem p61487 : (c7549 a b) * TCGen.eval a b TCGen.b = (c7004 a b) := tc_inv a b (p61486 a b)
theorem p61488 : (c8502 a b) * TCGen.eval a b TCGen.a = (c10270 a b) := rfl
theorem p61489 : (c10270 a b) * TCGen.eval a b TCGen.A = (c8502 a b) := tc_inv a b (p61488 a b)
theorem p61491 : (c10270 a b) * TCGen.eval a b TCGen.a = (c10072 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c958 a b)) (p2883 a b)) (p20612 a b)) (p57448 a b)) (p50402 a b)) (p61488 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c958 a b)) (p2882 a b)) (p39766 a b)) (p39746 a b)) (p48795 a b)) (p16300 a b)) (p16298 a b)) (p16296 a b)) (p44185 a b)) (p50561 a b)) (p59483 a b)) rfl
theorem p61492 : (c10270 a b) = (c7024 a b) := tc_col_i a b (p61491 a b) (p59071 a b) rfl
theorem p61493 : (c7024 a b) = (c10270 a b) := tc_sym (p61492 a b)
theorem p61494 : (c10270 a b) = (c7024 a b) := tc_sym (p61493 a b)
theorem p61495 : (c7024 a b) = (c10270 a b) := tc_sym (p61494 a b)
theorem p61496 : (c7024 a b) * TCGen.eval a b TCGen.A = (c8502 a b) := tc_cong a b (p61495 a b) (p61489 a b) rfl
theorem p61497 : (c8502 a b) * TCGen.eval a b TCGen.a = (c7024 a b) := tc_inv a b (p61496 a b)
theorem p61498 : (c9942 a b) * TCGen.eval a b TCGen.a = (c8764 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c958 a b)) (p2883 a b)) (p20612 a b)) (p57448 a b)) (p54485 a b)) (p59978 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c958 a b)) (p15587 a b)) (p21529 a b)) (p53492 a b)) (p29130 a b)) (p35565 a b)) (p14888 a b)) (p42653 a b)) (p17970 a b)) (p47371 a b)) (p47373 a b)) rfl
theorem p61499 : (c9942 a b) = (c9990 a b) := tc_col_i a b (p61498 a b) (p58356 a b) rfl
theorem p61500 : (c9990 a b) = (c9942 a b) := tc_sym (p61499 a b)
theorem p61501 : (c9942 a b) = (c9990 a b) := tc_sym (p61500 a b)
theorem p61502 : (c9942 a b) * TCGen.eval a b TCGen.a = (c8764 a b) := tc_cong a b (p61501 a b) (p58357 a b) rfl
theorem p61503 : (c8764 a b) * TCGen.eval a b TCGen.A = (c9942 a b) := tc_inv a b (p61502 a b)
theorem p61504 : (c8763 a b) * TCGen.eval a b TCGen.a = (c2693 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c959 a b)) (p20612 a b)) (p57448 a b)) (p54485 a b)) (p59978 a b)) (p61502 a b)) (p46458 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c959 a b)) (p2885 a b)) (p3060 a b)) (p20558 a b)) (p34755 a b)) (p8958 a b)) rfl
theorem p61505 : (c8763 a b) = (c5362 a b) := tc_col_i a b (p61504 a b) (p34665 a b) rfl
theorem p61506 : (c5362 a b) = (c8763 a b) := tc_sym (p61505 a b)
theorem p61507 : (c8763 a b) = (c5362 a b) := tc_sym (p61506 a b)
theorem p61508 : (c5362 a b) = (c8763 a b) := tc_sym (p61507 a b)
theorem p61509 : (c5362 a b) * TCGen.eval a b TCGen.A = (c5367 a b) := tc_cong a b (p61508 a b) (p46456 a b) rfl
theorem p61510 : (c5367 a b) * TCGen.eval a b TCGen.a = (c5362 a b) := tc_inv a b (p61509 a b)
theorem p61511 : (c5362 a b) = (c8763 a b) := tc_sym (p61507 a b)
theorem p61512 : (c5362 a b) * TCGen.eval a b TCGen.b = (c8764 a b) := tc_cong a b (p61511 a b) (p46457 a b) rfl
theorem p61513 : (c8764 a b) * TCGen.eval a b TCGen.B = (c5362 a b) := tc_inv a b (p61512 a b)
theorem p61514 : (c5362 a b) = (c8763 a b) := tc_sym (p61507 a b)
theorem p61515 : (c5362 a b) * TCGen.eval a b TCGen.B = (c8766 a b) := tc_cong a b (p61514 a b) (p46465 a b) rfl
theorem p61516 : (c8766 a b) * TCGen.eval a b TCGen.b = (c5362 a b) := tc_inv a b (p61515 a b)
theorem p61517 : (c7025 a b) * TCGen.eval a b TCGen.A = (c10271 a b) := rfl
theorem p61518 : (c10271 a b) * TCGen.eval a b TCGen.a = (c7025 a b) := tc_inv a b (p61517 a b)
theorem p61520 : (c10024 a b) * TCGen.eval a b TCGen.a = (c10174 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c959 a b)) (p20612 a b)) (p20614 a b)) (p59134 a b)) (p61165 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c959 a b)) (p15581 a b)) (p38839 a b)) (p7579 a b)) (p7577 a b)) (p7488 a b)) (p6358 a b)) (p54267 a b)) (p23317 a b)) (p51385 a b)) (p56701 a b)) (p60248 a b)) rfl
theorem p61521 : (c10174 a b) * TCGen.eval a b TCGen.A = (c10024 a b) := tc_inv a b (p61520 a b)
theorem p61522 : (c6767 a b) * TCGen.eval a b TCGen.a = (c7336 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c964 a b)) (p38839 a b)) (p60752 a b)) (p27676 a b)) (p27293 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c964 a b)) (p15582 a b)) (p20612 a b)) (p59945 a b)) (p59961 a b)) (p59965 a b)) (p38780 a b)) (p21207 a b)) (p38720 a b)) (p38690 a b)) (p28204 a b)) (p51986 a b)) rfl
theorem p61523 : (c6767 a b) = (c6771 a b) := tc_col_i a b (p61522 a b) (p32155 a b) rfl
theorem p61524 : (c6771 a b) = (c6767 a b) := tc_sym (p61523 a b)
theorem p61525 : (c6767 a b) = (c6771 a b) := tc_sym (p61524 a b)
theorem p61526 : (c6767 a b) * TCGen.eval a b TCGen.a = (c7336 a b) := tc_cong a b (p61525 a b) (p32154 a b) rfl
theorem p61527 : (c7336 a b) * TCGen.eval a b TCGen.A = (c6767 a b) := tc_inv a b (p61526 a b)
theorem p61528 : (c6767 a b) = (c6771 a b) := tc_sym (p61524 a b)
theorem p61529 : (c6766 a b) = (c6770 a b) := tc_col a b (p61528 a b) (p27291 a b) (p27301 a b)
theorem p61530 : (c6770 a b) = (c6766 a b) := tc_sym (p61529 a b)
theorem p61531 : (c6767 a b) = (c6771 a b) := tc_sym (p61524 a b)
theorem p61532 : (c6859 a b) = (c6772 a b) := tc_col a b (p61531 a b) (p27541 a b) (p27302 a b)
theorem p61533 : (c6772 a b) = (c6859 a b) := tc_sym (p61532 a b)
theorem p61534 : (c6859 a b) = (c6772 a b) := tc_sym (p61533 a b)
theorem p61535 : (c6766 a b) = (c6770 a b) := tc_sym (p61530 a b)
theorem p61536 : (c6766 a b) * TCGen.eval a b TCGen.A = (c7335 a b) := tc_cong a b (p61535 a b) (p32143 a b) rfl
theorem p61537 : (c7335 a b) * TCGen.eval a b TCGen.a = (c6766 a b) := tc_inv a b (p61536 a b)
theorem p61538 : (c6766 a b) = (c6770 a b) := tc_sym (p61530 a b)
theorem p61539 : (c6766 a b) * TCGen.eval a b TCGen.b = (c6769 a b) := tc_cong a b (p61538 a b) (p27299 a b) rfl
theorem p61540 : (c6769 a b) * TCGen.eval a b TCGen.B = (c6766 a b) := tc_inv a b (p61539 a b)
theorem p61541 : (c6772 a b) = (c6859 a b) := tc_sym (p61534 a b)
theorem p61542 : (c6815 a b) = (c6858 a b) := tc_col a b (p61541 a b) (p27414 a b) (p27539 a b)
theorem p61543 : (c6858 a b) = (c6815 a b) := tc_sym (p61542 a b)
theorem p61544 : (c6772 a b) = (c6859 a b) := tc_sym (p61534 a b)
theorem p61545 : (c6772 a b) * TCGen.eval a b TCGen.b = (c6767 a b) := tc_cong a b (p61544 a b) (p27540 a b) rfl
theorem p61546 : (c6767 a b) * TCGen.eval a b TCGen.B = (c6772 a b) := tc_inv a b (p61545 a b)
theorem p61547 : (c6815 a b) = (c6858 a b) := tc_sym (p61543 a b)
theorem p61548 : (c6862 a b) = (c6857 a b) := tc_col a b (p61547 a b) (p27547 a b) (p27537 a b)
theorem p61549 : (c6857 a b) = (c6862 a b) := tc_sym (p61548 a b)
theorem p61550 : (c6862 a b) = (c6857 a b) := tc_sym (p61549 a b)
theorem p61551 : (c6857 a b) = (c6862 a b) := tc_sym (p61550 a b)
theorem p61552 : (c6857 a b) * TCGen.eval a b TCGen.b = (c6815 a b) := tc_cong a b (p61551 a b) (p27548 a b) rfl
theorem p61553 : (c6815 a b) * TCGen.eval a b TCGen.B = (c6857 a b) := tc_inv a b (p61552 a b)
theorem p61554 : (c6968 a b) * TCGen.eval a b TCGen.a = (c8234 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c972 a b)) (p2916 a b)) (p2917 a b)) (p2919 a b)) (p3219 a b)) (p3217 a b)) (p38562 a b)) (p38572 a b)) (p51998 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c972 a b)) (p31058 a b)) (p52990 a b)) (p16869 a b)) (p17078 a b)) (p52159 a b)) (p61285 a b)) (p42207 a b)) rfl
theorem p61555 : (c8234 a b) * TCGen.eval a b TCGen.A = (c6968 a b) := tc_inv a b (p61554 a b)
theorem p61556 : (c8235 a b) * TCGen.eval a b TCGen.B = (c10272 a b) := rfl
theorem p61557 : (c10272 a b) * TCGen.eval a b TCGen.b = (c8235 a b) := tc_inv a b (p61556 a b)
theorem p61558 : (c10272 a b) * TCGen.eval a b TCGen.B = (c5007 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c972 a b)) (p2916 a b)) (p2917 a b)) (p18118 a b)) (p18120 a b)) (p3217 a b)) (p38562 a b)) (p3377 a b)) (p27884 a b)) (p61554 a b)) (p42206 a b)) (p61556 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c972 a b)) (p6508 a b)) (p31051 a b)) (p16869 a b)) (p17078 a b)) rfl
theorem p61559 : (c5007 a b) * TCGen.eval a b TCGen.b = (c10272 a b) := tc_inv a b (p61558 a b)
theorem p61560 : (c9979 a b) * TCGen.eval a b TCGen.b = (c7195 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c974 a b)) (p2923 a b)) (p2925 a b)) (p30951 a b)) (p54005 a b)) (p53998 a b)) (p56669 a b)) (p58214 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c974 a b)) (p37099 a b)) (p37118 a b)) (p3815 a b)) (p3864 a b)) (p3862 a b)) (p30502 a b)) (p30525 a b)) (p30527 a b)) rfl
theorem p61561 : (c7195 a b) * TCGen.eval a b TCGen.B = (c9979 a b) := tc_inv a b (p61560 a b)
theorem p61562 : (c6577 a b) * TCGen.eval a b TCGen.a = (c1380 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c976 a b)) (p37142 a b)) (p37138 a b)) (p30944 a b)) (p4786 a b)) (p59244 a b)) (p46577 a b)) (p46575 a b)) (p59234 a b)) (p55388 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c976 a b)) (p2926 a b)) (p3612 a b)) (p30921 a b)) (p11900 a b)) (p10987 a b)) (p4132 a b)) rfl
theorem p61563 : (c6577 a b) = (c9001 a b) := tc_col_i a b (p61562 a b) (p47919 a b) rfl
theorem p61564 : (c9001 a b) = (c6577 a b) := tc_sym (p61563 a b)
theorem p61565 : (c6577 a b) = (c9001 a b) := tc_sym (p61564 a b)
theorem p61566 : (c6577 a b) * TCGen.eval a b TCGen.a = (c1380 a b) := tc_cong a b (p61565 a b) (p47920 a b) rfl
theorem p61567 : (c1380 a b) * TCGen.eval a b TCGen.A = (c6577 a b) := tc_inv a b (p61566 a b)
theorem p61568 : (c6577 a b) = (c9001 a b) := tc_sym (p61564 a b)
theorem p61569 : (c6488 a b) = (c9867 a b) := tc_col a b (p61568 a b) (p46683 a b) (p56759 a b)
theorem p61570 : (c9867 a b) = (c6488 a b) := tc_sym (p61569 a b)
theorem p61571 : (c6488 a b) = (c9867 a b) := tc_sym (p61570 a b)
theorem p61572 : (c6489 a b) = (c9866 a b) := tc_col a b (p61571 a b) (p26087 a b) (p56757 a b)
theorem p61573 : (c9866 a b) = (c6489 a b) := tc_sym (p61572 a b)
theorem p61574 : (c6489 a b) = (c9866 a b) := tc_sym (p61573 a b)
theorem p61575 : (c6489 a b) * TCGen.eval a b TCGen.A = (c3205 a b) := tc_cong a b (p61574 a b) (p60073 a b) rfl
theorem p61576 : (c3205 a b) * TCGen.eval a b TCGen.a = (c6489 a b) := tc_inv a b (p61575 a b)
theorem p61577 : (c6489 a b) = (c9866 a b) := tc_sym (p61573 a b)
theorem p61578 : (c6489 a b) * TCGen.eval a b TCGen.b = (c10066 a b) := tc_cong a b (p61577 a b) (p59755 a b) rfl
theorem p61579 : (c10066 a b) * TCGen.eval a b TCGen.B = (c6489 a b) := tc_inv a b (p61578 a b)
theorem p61580 : (c6489 a b) = (c9866 a b) := tc_sym (p61573 a b)
theorem p61581 : (c6489 a b) * TCGen.eval a b TCGen.B = (c9865 a b) := tc_cong a b (p61580 a b) (p56755 a b) rfl
theorem p61582 : (c9865 a b) * TCGen.eval a b TCGen.b = (c6489 a b) := tc_inv a b (p61581 a b)
theorem p61583 : (c10057 a b) * TCGen.eval a b TCGen.a = (c8627 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c976 a b)) (p37142 a b)) (p37138 a b)) (p42011 a b)) (p42009 a b)) (p42008 a b)) (p45767 a b)) (p58907 a b)) (p58905 a b)) (p58904 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c976 a b)) (p37142 a b)) (p4537 a b)) (p37129 a b)) (p56937 a b)) (p56938 a b)) (p45067 a b)) rfl
theorem p61584 : (c10057 a b) = (c10090 a b) := tc_col_i a b (p61583 a b) (p59419 a b) rfl
theorem p61585 : (c10090 a b) = (c10057 a b) := tc_sym (p61584 a b)
theorem p61586 : (c10057 a b) = (c10090 a b) := tc_sym (p61585 a b)
theorem p61587 : (c10057 a b) * TCGen.eval a b TCGen.a = (c8627 a b) := tc_cong a b (p61586 a b) (p59418 a b) rfl
theorem p61588 : (c8627 a b) * TCGen.eval a b TCGen.A = (c10057 a b) := tc_inv a b (p61587 a b)
theorem p61589 : (c10057 a b) = (c10090 a b) := tc_sym (p61585 a b)
theorem p61590 : (c10056 a b) = (c10089 a b) := tc_col a b (p61589 a b) (p58905 a b) (p59417 a b)
theorem p61591 : (c10089 a b) = (c10056 a b) := tc_sym (p61590 a b)
theorem p61592 : (c10057 a b) = (c10090 a b) := tc_sym (p61585 a b)
theorem p61593 : (c10057 a b) * TCGen.eval a b TCGen.B = (c10165 a b) := tc_cong a b (p61592 a b) (p60223 a b) rfl
theorem p61594 : (c10165 a b) * TCGen.eval a b TCGen.b = (c10057 a b) := tc_inv a b (p61593 a b)
theorem p61595 : (c10056 a b) = (c10089 a b) := tc_sym (p61591 a b)
theorem p61596 : (c10056 a b) * TCGen.eval a b TCGen.b = (c9434 a b) := tc_cong a b (p61595 a b) (p59499 a b) rfl
theorem p61597 : (c9434 a b) * TCGen.eval a b TCGen.B = (c10056 a b) := tc_inv a b (p61596 a b)
theorem p61598 : (c10265 a b) * TCGen.eval a b TCGen.B = (c3395 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c976 a b)) (p37142 a b)) (p37138 a b)) (p42011 a b)) (p42417 a b)) (p59244 a b)) (p46577 a b)) (p59255 a b)) (p27523 a b)) (p55388 a b)) (p61566 a b)) (p61307 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c976 a b)) (p2927 a b)) (p45296 a b)) (p30921 a b)) (p11900 a b)) rfl
theorem p61599 : (c10265 a b) = (c7966 a b) := tc_col_i a b (p61598 a b) (p54128 a b) rfl
theorem p61600 : (c7966 a b) = (c10265 a b) := tc_sym (p61599 a b)
theorem p61601 : (c10265 a b) = (c7966 a b) := tc_sym (p61600 a b)
theorem p61602 : (c7966 a b) = (c10265 a b) := tc_sym (p61601 a b)
theorem p61603 : (c7967 a b) = (c10269 a b) := tc_col a b (p61602 a b) (p39596 a b) (p61406 a b)
theorem p61604 : (c10269 a b) = (c7967 a b) := tc_sym (p61603 a b)
theorem p61605 : (c7966 a b) = (c10265 a b) := tc_sym (p61601 a b)
theorem p61606 : (c10267 a b) = (c10264 a b) := tc_col a b (p61605 a b) (p61313 a b) (p61305 a b)
theorem p61607 : (c10264 a b) = (c10267 a b) := tc_sym (p61606 a b)
theorem p61608 : (c10267 a b) = (c10264 a b) := tc_sym (p61607 a b)
theorem p61609 : (c7966 a b) = (c10265 a b) := tc_sym (p61601 a b)
theorem p61610 : (c7966 a b) * TCGen.eval a b TCGen.b = (c1380 a b) := tc_cong a b (p61609 a b) (p61306 a b) rfl
theorem p61611 : (c1380 a b) * TCGen.eval a b TCGen.B = (c7966 a b) := tc_inv a b (p61610 a b)
theorem p61612 : (c7967 a b) = (c10269 a b) := tc_sym (p61604 a b)
theorem p61613 : (c10266 a b) = (c10263 a b) := tc_col a b (p61612 a b) (p61404 a b) (p61408 a b)
theorem p61614 : (c10263 a b) = (c10266 a b) := tc_sym (p61613 a b)
theorem p61615 : (c10266 a b) = (c10263 a b) := tc_sym (p61614 a b)
theorem p61616 : (c10264 a b) = (c10267 a b) := tc_sym (p61608 a b)
theorem p61617 : (c10264 a b) * TCGen.eval a b TCGen.a = (c7966 a b) := tc_cong a b (p61616 a b) (p61312 a b) rfl
theorem p61618 : (c7966 a b) * TCGen.eval a b TCGen.A = (c10264 a b) := tc_inv a b (p61617 a b)
theorem p61619 : (c10263 a b) = (c10266 a b) := tc_sym (p61615 a b)
theorem p61620 : (c10263 a b) * TCGen.eval a b TCGen.A = (c7967 a b) := tc_cong a b (p61619 a b) (p61405 a b) rfl
theorem p61621 : (c7967 a b) * TCGen.eval a b TCGen.a = (c10263 a b) := tc_inv a b (p61620 a b)
theorem p61622 : (c10263 a b) = (c10266 a b) := tc_sym (p61615 a b)
theorem p61623 : (c10263 a b) * TCGen.eval a b TCGen.b = (c5303 a b) := tc_cong a b (p61622 a b) (p61309 a b) rfl
theorem p61624 : (c5303 a b) * TCGen.eval a b TCGen.B = (c10263 a b) := tc_inv a b (p61623 a b)
theorem p61625 : (c8536 a b) * TCGen.eval a b TCGen.a = (c9911 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c976 a b)) (p37142 a b)) (p4537 a b)) (p8394 a b)) (p39318 a b)) (p44651 a b)) (p49987 a b)) (p49990 a b)) (p49992 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c976 a b)) (p2927 a b)) (p45306 a b)) (p45313 a b)) (p57471 a b)) (p31504 a b)) (p23105 a b)) (p57456 a b)) rfl
theorem p61626 : (c8536 a b) = (c9913 a b) := tc_col_i a b (p61625 a b) (p57472 a b) rfl
theorem p61627 : (c9913 a b) = (c8536 a b) := tc_sym (p61626 a b)
theorem p61628 : (c8536 a b) = (c9913 a b) := tc_sym (p61627 a b)
theorem p61629 : (c8536 a b) * TCGen.eval a b TCGen.a = (c9911 a b) := tc_cong a b (p61628 a b) (p57473 a b) rfl
theorem p61630 : (c9911 a b) * TCGen.eval a b TCGen.A = (c8536 a b) := tc_inv a b (p61629 a b)
theorem p61631 : (c8626 a b) * TCGen.eval a b TCGen.a = (c9529 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c976 a b)) (p37142 a b)) (p4537 a b)) (p37129 a b)) (p45063 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c976 a b)) (p2927 a b)) (p2929 a b)) (p54726 a b)) (p52156 a b)) (p52158 a b)) (p17079 a b)) (p53012 a b)) (p45781 a b)) (p31593 a b)) (p27508 a b)) (p52941 a b)) rfl
theorem p61632 : (c9529 a b) * TCGen.eval a b TCGen.A = (c8626 a b) := tc_inv a b (p61631 a b)
theorem p61633 : (c9438 a b) * TCGen.eval a b TCGen.A = (c10273 a b) := rfl
theorem p61634 : (c10273 a b) * TCGen.eval a b TCGen.a = (c9438 a b) := tc_inv a b (p61633 a b)
theorem p61636 : (c9975 a b) * TCGen.eval a b TCGen.a = (c10274 a b) := rfl
theorem p61637 : (c10274 a b) * TCGen.eval a b TCGen.A = (c9975 a b) := tc_inv a b (p61636 a b)
theorem p61639 : (c2712 a b) * TCGen.eval a b TCGen.b = (c10273 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c978 a b)) (p2931 a b)) (p45308 a b)) (p45310 a b)) (p43119 a b)) (p4590 a b)) (p46404 a b)) (p46413 a b)) (p9009 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c978 a b)) (p54726 a b)) (p52156 a b)) (p61633 a b)) rfl
theorem p61640 : (c10273 a b) * TCGen.eval a b TCGen.B = (c2712 a b) := tc_inv a b (p61639 a b)
theorem p61641 : (c10274 a b) * TCGen.eval a b TCGen.a = (c9438 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c978 a b)) (p2931 a b)) (p45308 a b)) (p45305 a b)) (p45296 a b)) (p10983 a b)) (p10985 a b)) (p11899 a b)) (p54135 a b)) (p26315 a b)) (p40840 a b)) (p60145 a b)) (p61117 a b)) (p61636 a b)) (path_step a b (path_step a b (path_nil a b (c978 a b)) (p54726 a b)) (p52156 a b)) rfl
theorem p61642 : (c10274 a b) = (c10273 a b) := tc_col_i a b (p61641 a b) (p61633 a b) rfl
theorem p61643 : (c10273 a b) = (c10274 a b) := tc_sym (p61642 a b)
theorem p61644 : (c10274 a b) = (c10273 a b) := tc_sym (p61643 a b)
theorem p61645 : (c10273 a b) = (c10274 a b) := tc_sym (p61644 a b)
theorem p61646 : (c10273 a b) * TCGen.eval a b TCGen.A = (c9975 a b) := tc_cong a b (p61645 a b) (p61637 a b) rfl
theorem p61647 : (c9975 a b) * TCGen.eval a b TCGen.a = (c10273 a b) := tc_inv a b (p61646 a b)
theorem p61648 : (c6880 a b) * TCGen.eval a b TCGen.a = (c8119 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c978 a b)) (p2931 a b)) (p2933 a b)) (p3070 a b)) (p42002 a b)) (p17650 a b)) (p5916 a b)) (p17599 a b)) (p42855 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c978 a b)) (p54726 a b)) (p58199 a b)) (p61116 a b)) (p60146 a b)) (p49955 a b)) (p57186 a b)) (p41235 a b)) rfl
theorem p61649 : (c6880 a b) = (c9582 a b) := tc_col_i a b (p61648 a b) (p53552 a b) rfl
theorem p61650 : (c9582 a b) = (c6880 a b) := tc_sym (p61649 a b)
theorem p61651 : (c6880 a b) = (c9582 a b) := tc_sym (p61650 a b)
theorem p61652 : (c6880 a b) * TCGen.eval a b TCGen.a = (c8119 a b) := tc_cong a b (p61651 a b) (p53553 a b) rfl
theorem p61653 : (c8119 a b) * TCGen.eval a b TCGen.A = (c6880 a b) := tc_inv a b (p61652 a b)
theorem p61654 : (c6880 a b) = (c9582 a b) := tc_sym (p61650 a b)
theorem p61655 : (c6879 a b) = (c10253 a b) := tc_col a b (p61654 a b) (p27621 a b) (p61219 a b)
theorem p61656 : (c10253 a b) = (c6879 a b) := tc_sym (p61655 a b)
theorem p61657 : (c6880 a b) = (c9582 a b) := tc_sym (p61650 a b)
theorem p61658 : (c6881 a b) = (c9583 a b) := tc_col a b (p61657 a b) (p27622 a b) (p53554 a b)
theorem p61659 : (c9583 a b) = (c6881 a b) := tc_sym (p61658 a b)
theorem p61660 : (c6879 a b) = (c10253 a b) := tc_sym (p61656 a b)
theorem p61661 : (c6879 a b) * TCGen.eval a b TCGen.b = (c10254 a b) := tc_cong a b (p61660 a b) (p61223 a b) rfl
theorem p61662 : (c10254 a b) * TCGen.eval a b TCGen.B = (c6879 a b) := tc_inv a b (p61661 a b)
theorem p61663 : (c6879 a b) = (c10253 a b) := tc_sym (p61656 a b)
theorem p61664 : (c7192 a b) = (c10252 a b) := tc_col a b (p61663 a b) (p54654 a b) (p61217 a b)
theorem p61665 : (c10252 a b) = (c7192 a b) := tc_sym (p61664 a b)
theorem p61666 : (c6881 a b) = (c9583 a b) := tc_sym (p61659 a b)
theorem p61667 : (c8398 a b) = (c9584 a b) := tc_col a b (p61666 a b) (p43325 a b) (p53556 a b)
theorem p61668 : (c9584 a b) = (c8398 a b) := tc_sym (p61667 a b)
theorem p61669 : (c7192 a b) = (c10252 a b) := tc_sym (p61665 a b)
theorem p61670 : (c7194 a b) = (c10251 a b) := tc_col a b (p61669 a b) (p30525 a b) (p61215 a b)
theorem p61671 : (c10251 a b) = (c7194 a b) := tc_sym (p61670 a b)
theorem p61672 : (c8398 a b) = (c9584 a b) := tc_sym (p61668 a b)
theorem p61673 : (c8398 a b) * TCGen.eval a b TCGen.b = (c1289 a b) := tc_cong a b (p61672 a b) (p54577 a b) rfl
theorem p61674 : (c1289 a b) * TCGen.eval a b TCGen.B = (c8398 a b) := tc_inv a b (p61673 a b)
theorem p61675 : (c7194 a b) = (c10251 a b) := tc_sym (p61671 a b)
theorem p61676 : (c7195 a b) = (c10250 a b) := tc_col a b (p61675 a b) (p30527 a b) (p61213 a b)
theorem p61677 : (c10250 a b) = (c7195 a b) := tc_sym (p61676 a b)
theorem p61678 : (c7194 a b) = (c10251 a b) := tc_sym (p61671 a b)
theorem p61679 : (c8008 a b) = (c10254 a b) := tc_col a b (p61678 a b) (p39828 a b) (p61220 a b)
theorem p61680 : (c10254 a b) = (c8008 a b) := tc_sym (p61679 a b)
theorem p61681 : (c7195 a b) = (c10250 a b) := tc_sym (p61677 a b)
theorem p61682 : (c7195 a b) * TCGen.eval a b TCGen.A = (c7199 a b) := tc_cong a b (p61681 a b) (p61211 a b) rfl
theorem p61683 : (c7199 a b) * TCGen.eval a b TCGen.a = (c7195 a b) := tc_inv a b (p61682 a b)
theorem p61684 : (c8008 a b) = (c10254 a b) := tc_sym (p61680 a b)
theorem p61685 : (c8008 a b) * TCGen.eval a b TCGen.B = (c6879 a b) := tc_cong a b (p61684 a b) (p61662 a b) rfl
theorem p61686 : (c6879 a b) * TCGen.eval a b TCGen.b = (c8008 a b) := tc_inv a b (p61685 a b)
theorem p61687 : (c3223 a b) * TCGen.eval a b TCGen.b = (c10245 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c980 a b)) (p20458 a b)) (p20460 a b)) (p42004 a b)) (p42411 a b)) (p42030 a b)) (p10497 a b)) (p10499 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c980 a b)) (p2934 a b)) (p45332 a b)) (p45338 a b)) (p45348 a b)) (p61624 a b)) (p61301 a b)) (p53870 a b)) (p61132 a b)) rfl
theorem p61688 : (c10245 a b) * TCGen.eval a b TCGen.B = (c3223 a b) := tc_inv a b (p61687 a b)
theorem p61689 : (c8211 a b) * TCGen.eval a b TCGen.B = (c10245 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c980 a b)) (p20458 a b)) (p20460 a b)) (p3066 a b)) (p10734 a b)) (p42030 a b)) (p10497 a b)) (p42032 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c980 a b)) (p2935 a b)) (p2970 a b)) (p45338 a b)) (p45348 a b)) (p31178 a b)) (p5198 a b)) (p53870 a b)) (p61132 a b)) rfl
theorem p61690 : (c10245 a b) * TCGen.eval a b TCGen.b = (c8211 a b) := tc_inv a b (p61689 a b)
theorem p61691 : (c10272 a b) * TCGen.eval a b TCGen.a = (c4769 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c980 a b)) (p20458 a b)) (p42204 a b)) (p42206 a b)) (p61556 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c980 a b)) (p2935 a b)) (p20229 a b)) (p2723 a b)) (p20257 a b)) (p20262 a b)) (p12900 a b)) (p13218 a b)) (p13208 a b)) (p16112 a b)) (p16233 a b)) (p53891 a b)) rfl
theorem p61692 : (c4769 a b) * TCGen.eval a b TCGen.A = (c10272 a b) := tc_inv a b (p61691 a b)
theorem p61693 : (c9904 a b) * TCGen.eval a b TCGen.b = (c8749 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c981 a b)) (p2937 a b)) (p2898 a b)) (p38839 a b)) (p7579 a b)) (p54811 a b)) (p27225 a b)) (p55398 a b)) (p61052 a b)) (p57424 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c981 a b)) (p2970 a b)) (p45338 a b)) (p5338 a b)) (p3671 a b)) (p5100 a b)) (p46248 a b)) rfl
theorem p61694 : (c9904 a b) = (c9543 a b) := tc_col_i a b (p61693 a b) (p53037 a b) rfl
theorem p61695 : (c9543 a b) = (c9904 a b) := tc_sym (p61694 a b)
theorem p61696 : (c9904 a b) = (c9543 a b) := tc_sym (p61695 a b)
theorem p61697 : (c9543 a b) = (c9904 a b) := tc_sym (p61696 a b)
theorem p61698 : (c9543 a b) * TCGen.eval a b TCGen.A = (c7269 a b) := tc_cong a b (p61697 a b) (p57425 a b) rfl
theorem p61699 : (c7269 a b) * TCGen.eval a b TCGen.a = (c9543 a b) := tc_inv a b (p61698 a b)
theorem p61700 : (c9543 a b) = (c9904 a b) := tc_sym (p61696 a b)
theorem p61701 : (c9543 a b) * TCGen.eval a b TCGen.B = (c9730 a b) := tc_cong a b (p61700 a b) (p57426 a b) rfl
theorem p61702 : (c9730 a b) * TCGen.eval a b TCGen.b = (c9543 a b) := tc_inv a b (p61701 a b)
theorem p61703 : (c9080 a b) * TCGen.eval a b TCGen.a = (c10275 a b) := rfl
theorem p61704 : (c10275 a b) * TCGen.eval a b TCGen.A = (c9080 a b) := tc_inv a b (p61703 a b)
theorem p61705 : (c10275 a b) * TCGen.eval a b TCGen.B = (c9873 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c982 a b)) (p2991 a b)) (p2993 a b)) (p45420 a b)) (p45984 a b)) (p46088 a b)) (p61296 a b)) (p61703 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c982 a b)) (p11215 a b)) (p30617 a b)) (p20429 a b)) (p4963 a b)) (p20419 a b)) (p22880 a b)) (p23590 a b)) (p57092 a b)) rfl
theorem p61706 : (c9873 a b) * TCGen.eval a b TCGen.b = (c10275 a b) := tc_inv a b (p61705 a b)
theorem p61707 : (c7707 a b) * TCGen.eval a b TCGen.b = (c10244 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c982 a b)) (p2991 a b)) (p2993 a b)) (p47884 a b)) (p30524 a b)) (p10851 a b)) (p42646 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c982 a b)) (p2954 a b)) (p2999 a b)) (p11218 a b)) (p30617 a b)) (p20429 a b)) (p11434 a b)) (p30598 a b)) (p30594 a b)) (p61095 a b)) rfl
theorem p61708 : (c10244 a b) * TCGen.eval a b TCGen.B = (c7707 a b) := tc_inv a b (p61707 a b)
theorem p61709 : (c9639 a b) * TCGen.eval a b TCGen.b = (c10276 a b) := rfl
theorem p61710 : (c10276 a b) * TCGen.eval a b TCGen.B = (c9639 a b) := tc_inv a b (p61709 a b)
theorem p61711 : (c10276 a b) * TCGen.eval a b TCGen.b = (c10277 a b) := rfl
theorem p61712 : (c10277 a b) * TCGen.eval a b TCGen.B = (c10276 a b) := tc_inv a b (p61711 a b)
theorem p61713 : (c10277 a b) * TCGen.eval a b TCGen.a = (c9644 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c991 a b)) (p20234 a b)) (p20470 a b)) (p53177 a b)) (p56264 a b)) (p61709 a b)) (p61711 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c991 a b)) (p2969 a b)) (p2936 a b)) (p3070 a b)) (p49193 a b)) (p60757 a b)) rfl
theorem p61714 : (c9644 a b) * TCGen.eval a b TCGen.A = (c10277 a b) := tc_inv a b (p61713 a b)
theorem p61715 : (c7031 a b) * TCGen.eval a b TCGen.B = (c10277 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c991 a b)) (p20234 a b)) (p18140 a b)) (p53144 a b)) (p56264 a b)) (p56105 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c991 a b)) (p45331 a b)) (p2933 a b)) (p3070 a b)) (p42002 a b)) (p54230 a b)) (p61714 a b)) rfl
theorem p61716 : (c10277 a b) * TCGen.eval a b TCGen.b = (c7031 a b) := tc_inv a b (p61715 a b)
theorem p61717 : (c1679 a b) * TCGen.eval a b TCGen.a = (c10245 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c991 a b)) (p20234 a b)) (p56403 a b)) (p31178 a b)) (p5198 a b)) (p5200 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c991 a b)) (p2969 a b)) (p2936 a b)) (p3070 a b)) (p3068 a b)) (p3066 a b)) (p10734 a b)) (p10732 a b)) (p42217 a b)) (p42032 a b)) (p61689 a b)) rfl
theorem p61718 : (c10245 a b) * TCGen.eval a b TCGen.A = (c1679 a b) := tc_inv a b (p61717 a b)
theorem p61719 : (c10264 a b) * TCGen.eval a b TCGen.B = (c9937 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c991 a b)) (p20234 a b)) (p56403 a b)) (p61624 a b)) (p61620 a b)) (p61621 a b)) (p61302 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c991 a b)) (p20234 a b)) (p20470 a b)) (p20472 a b)) (p53183 a b)) (p53184 a b)) (p53186 a b)) (p57680 a b)) (p57677 a b)) (p57678 a b)) rfl
theorem p61720 : (c9937 a b) * TCGen.eval a b TCGen.b = (c10264 a b) := tc_inv a b (p61719 a b)
theorem p61721 : (c8438 a b) * TCGen.eval a b TCGen.B = (c10278 a b) := rfl
theorem p61722 : (c10278 a b) * TCGen.eval a b TCGen.b = (c8438 a b) := tc_inv a b (p61721 a b)
theorem p61723 : (c10278 a b) * TCGen.eval a b TCGen.a = (c9820 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c992 a b)) (p2973 a b)) (p2975 a b)) (p43534 a b)) (p61721 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c992 a b)) (p2972 a b)) (p2665 a b)) (p21535 a b)) (p25353 a b)) (p53834 a b)) (p52734 a b)) (p5383 a b)) (p5381 a b)) (p5379 a b)) (p53306 a b)) (p56374 a b)) rfl
theorem p61724 : (c9820 a b) * TCGen.eval a b TCGen.A = (c10278 a b) := tc_inv a b (p61723 a b)
theorem p61725 : (c9544 a b) * TCGen.eval a b TCGen.a = (c9821 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c993 a b)) (p48610 a b)) (p52329 a b)) (p12825 a b)) (p12827 a b)) (p43717 a b)) (p53081 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c993 a b)) (p42708 a b)) (p54670 a b)) (p54730 a b)) (p56418 a b)) (p56420 a b)) rfl
theorem p61726 : (c9544 a b) = (c9896 a b) := tc_col_i a b (p61725 a b) (p57353 a b) rfl
theorem p61727 : (c9896 a b) = (c9544 a b) := tc_sym (p61726 a b)
theorem p61728 : (c9544 a b) = (c9896 a b) := tc_sym (p61727 a b)
theorem p61729 : (c9544 a b) * TCGen.eval a b TCGen.a = (c9821 a b) := tc_cong a b (p61728 a b) (p57354 a b) rfl
theorem p61730 : (c9821 a b) * TCGen.eval a b TCGen.A = (c9544 a b) := tc_inv a b (p61729 a b)
theorem p61731 : (c9548 a b) * TCGen.eval a b TCGen.a = (c9821 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c993 a b)) (p48610 a b)) (p14044 a b)) (p49774 a b)) (p12827 a b)) (p52963 a b)) (p53092 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c993 a b)) (p2975 a b)) (p54796 a b)) (p54730 a b)) (p30450 a b)) (p56414 a b)) rfl
theorem p61732 : (c9548 a b) = (c9544 a b) := tc_col_i a b (p61731 a b) (p61730 a b) rfl
theorem p61733 : (c9544 a b) = (c9548 a b) := tc_sym (p61732 a b)
theorem p61734 : (c9548 a b) = (c9544 a b) := tc_sym (p61733 a b)
theorem p61735 : (c9544 a b) = (c9548 a b) := tc_sym (p61734 a b)
theorem p61736 : (c9545 a b) = (c9535 a b) := tc_col a b (p61735 a b) (p53083 a b) (p53093 a b)
theorem p61737 : (c9535 a b) = (c9545 a b) := tc_sym (p61736 a b)
theorem p61738 : (c9545 a b) = (c9535 a b) := tc_sym (p61737 a b)
theorem p61739 : (c9535 a b) = (c9545 a b) := tc_sym (p61738 a b)
theorem p61740 : (c9532 a b) = (c9546 a b) := tc_col a b (p61739 a b) (p52965 a b) (p53085 a b)
theorem p61741 : (c9546 a b) = (c9532 a b) := tc_sym (p61740 a b)
theorem p61742 : (c9535 a b) = (c9545 a b) := tc_sym (p61738 a b)
theorem p61743 : (c9535 a b) * TCGen.eval a b TCGen.B = (c9544 a b) := tc_cong a b (p61742 a b) (p53084 a b) rfl
theorem p61744 : (c9544 a b) * TCGen.eval a b TCGen.b = (c9535 a b) := tc_inv a b (p61743 a b)
theorem p61745 : (c9532 a b) = (c9546 a b) := tc_sym (p61741 a b)
theorem p61746 : (c9531 a b) = (c9528 a b) := tc_col a b (p61745 a b) (p52948 a b) (p53087 a b)
theorem p61747 : (c9528 a b) = (c9531 a b) := tc_sym (p61746 a b)
theorem p61748 : (c9531 a b) = (c9528 a b) := tc_sym (p61747 a b)
theorem p61749 : (c9528 a b) = (c9531 a b) := tc_sym (p61748 a b)
theorem p61750 : (c9527 a b) = (c9530 a b) := tc_col a b (p61749 a b) (p52938 a b) (p52946 a b)
theorem p61751 : (c9530 a b) = (c9527 a b) := tc_sym (p61750 a b)
theorem p61752 : (c9528 a b) = (c9531 a b) := tc_sym (p61748 a b)
theorem p61753 : (c9528 a b) * TCGen.eval a b TCGen.B = (c9532 a b) := tc_cong a b (p61752 a b) (p52947 a b) rfl
theorem p61754 : (c9532 a b) * TCGen.eval a b TCGen.b = (c9528 a b) := tc_inv a b (p61753 a b)
theorem p61755 : (c9527 a b) = (c9530 a b) := tc_sym (p61751 a b)
theorem p61756 : (c9527 a b) * TCGen.eval a b TCGen.b = (c9529 a b) := tc_cong a b (p61755 a b) (p52944 a b) rfl
theorem p61757 : (c9529 a b) * TCGen.eval a b TCGen.B = (c9527 a b) := tc_inv a b (p61756 a b)
theorem p61758 : (c9411 a b) * TCGen.eval a b TCGen.a = (c10279 a b) := rfl
theorem p61759 : (c10279 a b) * TCGen.eval a b TCGen.A = (c9411 a b) := tc_inv a b (p61758 a b)
theorem p61760 : (c10279 a b) * TCGen.eval a b TCGen.b = (c10280 a b) := rfl
theorem p61761 : (c10280 a b) * TCGen.eval a b TCGen.B = (c10279 a b) := tc_inv a b (p61760 a b)
theorem p61762 : (c10280 a b) * TCGen.eval a b TCGen.a = (c10281 a b) := rfl
theorem p61763 : (c10281 a b) * TCGen.eval a b TCGen.A = (c10280 a b) := tc_inv a b (p61762 a b)
theorem p61764 : (c10281 a b) * TCGen.eval a b TCGen.B = (c10282 a b) := rfl
theorem p61765 : (c10282 a b) * TCGen.eval a b TCGen.b = (c10281 a b) := tc_inv a b (p61764 a b)
theorem p61766 : (c10282 a b) * TCGen.eval a b TCGen.a = (c10278 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c993 a b)) (p48610 a b)) (p52329 a b)) (p12824 a b)) (p22297 a b)) (p45432 a b)) (p4786 a b)) (p59244 a b)) (p59263 a b)) (p61758 a b)) (p61760 a b)) (p61762 a b)) (p61764 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c993 a b)) (p2975 a b)) (p43534 a b)) (p61721 a b)) rfl
theorem p61767 : (c10278 a b) * TCGen.eval a b TCGen.A = (c10282 a b) := tc_inv a b (p61766 a b)
theorem p61768 : (c9226 a b) * TCGen.eval a b TCGen.b = (c10278 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c993 a b)) (p48610 a b)) (p52329 a b)) (p12825 a b)) (p49773 a b)) (p14042 a b)) (p48591 a b)) (p7937 a b)) (p48583 a b)) (p43524 a b)) (p50146 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c993 a b)) (p42708 a b)) (p54670 a b)) (p54797 a b)) (p43534 a b)) (p61721 a b)) rfl
theorem p61769 : (c10278 a b) * TCGen.eval a b TCGen.B = (c9226 a b) := tc_inv a b (p61768 a b)
theorem p61770 : (c10212 a b) * TCGen.eval a b TCGen.a = (c10283 a b) := rfl
theorem p61771 : (c10283 a b) * TCGen.eval a b TCGen.A = (c10212 a b) := tc_inv a b (p61770 a b)
theorem p61772 : (c10283 a b) * TCGen.eval a b TCGen.B = (c10104 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c994 a b)) (p2977 a b)) (p60706 a b)) (p53024 a b)) (p61721 a b)) (p61723 a b)) (p60491 a b)) (p61770 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c994 a b)) (p54796 a b)) (p54730 a b)) (p30449 a b)) (p54999 a b)) (p54674 a b)) (p55407 a b)) (p16989 a b)) (p59566 a b)) rfl
theorem p61773 : (c10104 a b) * TCGen.eval a b TCGen.b = (c10283 a b) := tc_inv a b (p61772 a b)
theorem p61774 : (c7295 a b) * TCGen.eval a b TCGen.a = (c9730 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c995 a b)) (p60706 a b)) (p60708 a b)) (p49850 a b)) (p60291 a b)) (p60289 a b)) (p40191 a b)) (p60110 a b)) (p52131 a b)) (p60104 a b)) (p21078 a b)) (p41813 a b)) (p41818 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c995 a b)) (p58670 a b)) (p58666 a b)) (p61701 a b)) rfl
theorem p61775 : (c9730 a b) * TCGen.eval a b TCGen.A = (c7295 a b) := tc_inv a b (p61774 a b)
theorem p61776 : (c10236 a b) * TCGen.eval a b TCGen.a = (c8209 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c995 a b)) (p60706 a b)) (p60708 a b)) (p60075 a b)) (p60876 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c995 a b)) (p2979 a b)) (p2981 a b)) (p32344 a b)) (p30368 a b)) (p9049 a b)) (p9051 a b)) (p9088 a b)) (p23423 a b)) (p35372 a b)) (p60517 a b)) (p41981 a b)) rfl
theorem p61777 : (c8209 a b) * TCGen.eval a b TCGen.A = (c10236 a b) := tc_inv a b (p61776 a b)
theorem p61778 : (c10062 a b) * TCGen.eval a b TCGen.a = (c10284 a b) := rfl
theorem p61779 : (c10284 a b) * TCGen.eval a b TCGen.A = (c10062 a b) := tc_inv a b (p61778 a b)
theorem p61780 : (c10284 a b) * TCGen.eval a b TCGen.b = (c10285 a b) := rfl
theorem p61781 : (c10285 a b) * TCGen.eval a b TCGen.B = (c10284 a b) := tc_inv a b (p61780 a b)
theorem p61782 : (c10285 a b) * TCGen.eval a b TCGen.A = (c10286 a b) := rfl
theorem p61784 : (c10286 a b) * TCGen.eval a b TCGen.B = (c10287 a b) := rfl
theorem p61786 : (c10287 a b) * TCGen.eval a b TCGen.a = (c10288 a b) := rfl
theorem p61788 : (c10288 a b) * TCGen.eval a b TCGen.b = (c10289 a b) := rfl
theorem p61790 : (c10289 a b) * TCGen.eval a b TCGen.A = (c9965 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c995 a b)) (p60706 a b)) (p60708 a b)) (p60075 a b)) (p58925 a b)) (p61778 a b)) (p61780 a b)) (p61782 a b)) (p61784 a b)) (p61786 a b)) (p61788 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c995 a b)) (p58670 a b)) (p20488 a b)) (p61023 a b)) (p61026 a b)) (p61028 a b)) rfl
theorem p61792 : (c10183 a b) * TCGen.eval a b TCGen.B = (c4054 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c995 a b)) (p60706 a b)) (p60711 a b)) (p43297 a b)) (p37332 a b)) (p49850 a b)) (p60291 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c995 a b)) (p58670 a b)) (p20487 a b)) (p51368 a b)) (p58643 a b)) (p5002 a b)) (p30403 a b)) (p6156 a b)) (p58673 a b)) (p58031 a b)) rfl
theorem p61793 : (c10183 a b) = (c5812 a b) := tc_col_i a b (p61792 a b) (p23268 a b) rfl
theorem p61794 : (c5812 a b) = (c10183 a b) := tc_sym (p61793 a b)
theorem p61795 : (c10183 a b) = (c5812 a b) := tc_sym (p61794 a b)
theorem p61796 : (c5812 a b) = (c10183 a b) := tc_sym (p61795 a b)
theorem p61797 : (c5812 a b) * TCGen.eval a b TCGen.a = (c8054 a b) := tc_cong a b (p61796 a b) (p60289 a b) rfl
theorem p61798 : (c8054 a b) * TCGen.eval a b TCGen.A = (c5812 a b) := tc_inv a b (p61797 a b)
theorem p61799 : (c5812 a b) = (c10183 a b) := tc_sym (p61795 a b)
theorem p61800 : (c5812 a b) * TCGen.eval a b TCGen.b = (c5766 a b) := tc_cong a b (p61799 a b) (p60290 a b) rfl
theorem p61801 : (c5766 a b) * TCGen.eval a b TCGen.B = (c5812 a b) := tc_inv a b (p61800 a b)
theorem p61802 : (c10262 a b) * TCGen.eval a b TCGen.B = (c10290 a b) := rfl
theorem p61803 : (c10290 a b) * TCGen.eval a b TCGen.b = (c10262 a b) := tc_inv a b (p61802 a b)
theorem p61804 : (c10290 a b) * TCGen.eval a b TCGen.a = (c10291 a b) := rfl
theorem p61805 : (c10291 a b) * TCGen.eval a b TCGen.A = (c10290 a b) := tc_inv a b (p61804 a b)
theorem p61806 : (c10291 a b) * TCGen.eval a b TCGen.b = (c10292 a b) := rfl
theorem p61807 : (c10292 a b) * TCGen.eval a b TCGen.B = (c10291 a b) := tc_inv a b (p61806 a b)
theorem p61808 : (c10292 a b) * TCGen.eval a b TCGen.A = (c1734 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c996 a b)) (p2981 a b)) (p2983 a b)) (p61293 a b)) (p61802 a b)) (p61804 a b)) (p61806 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c996 a b)) (p2980 a b)) (p60706 a b)) (p60711 a b)) (p43294 a b)) (p13520 a b)) (p13509 a b)) (p5222 a b)) (p5389 a b)) (p5387 a b)) rfl
theorem p61810 : (c9613 a b) * TCGen.eval a b TCGen.B = (c10293 a b) := rfl
theorem p61811 : (c10293 a b) * TCGen.eval a b TCGen.b = (c9613 a b) := tc_inv a b (p61810 a b)
theorem p61812 : (c10293 a b) * TCGen.eval a b TCGen.a = (c10290 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c997 a b)) (p32338 a b)) (p4999 a b)) (p30065 a b)) (p5802 a b)) (p5800 a b)) (p38919 a b)) (p8577 a b)) (p13791 a b)) (p10502 a b)) (p61687 a b)) (p61133 a b)) (p61810 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c997 a b)) (p2983 a b)) (p61293 a b)) (p61802 a b)) rfl
theorem p61813 : (c10290 a b) * TCGen.eval a b TCGen.A = (c10293 a b) := tc_inv a b (p61812 a b)
theorem p61814 : (c10275 a b) * TCGen.eval a b TCGen.b = (c10290 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c997 a b)) (p32338 a b)) (p4999 a b)) (p4891 a b)) (p3717 a b)) (p13127 a b)) (p13129 a b)) (p17757 a b)) (p12368 a b)) (p57088 a b)) (p61706 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c997 a b)) (p32344 a b)) (p32584 a b)) (p32585 a b)) (p61293 a b)) (p61802 a b)) rfl
theorem p61815 : (c10290 a b) * TCGen.eval a b TCGen.B = (c10275 a b) := tc_inv a b (p61814 a b)
theorem p61816 : (c10291 a b) * TCGen.eval a b TCGen.a = (c10294 a b) := rfl
theorem p61817 : (c10294 a b) * TCGen.eval a b TCGen.A = (c10291 a b) := tc_inv a b (p61816 a b)
theorem p61818 : (c10294 a b) * TCGen.eval a b TCGen.a = (c10295 a b) := rfl
theorem p61819 : (c10295 a b) * TCGen.eval a b TCGen.A = (c10294 a b) := tc_inv a b (p61818 a b)
theorem p61820 : (c10295 a b) * TCGen.eval a b TCGen.B = (c10261 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c998 a b)) (p2985 a b)) (p31206 a b)) (p61290 a b)) (p61802 a b)) (p61804 a b)) (p61816 a b)) (p61818 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c998 a b)) (p32586 a b)) (p32582 a b)) (p31944 a b)) (p31963 a b)) (p31965 a b)) (p58601 a b)) (p57395 a b)) (p61289 a b)) rfl
theorem p61821 : (c10261 a b) * TCGen.eval a b TCGen.b = (c10295 a b) := tc_inv a b (p61820 a b)
theorem p61822 : (c10226 a b) * TCGen.eval a b TCGen.A = (c10296 a b) := rfl
theorem p61823 : (c10296 a b) * TCGen.eval a b TCGen.a = (c10226 a b) := tc_inv a b (p61822 a b)
theorem p61825 : (c6849 a b) * TCGen.eval a b TCGen.b = (c1371 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c998 a b)) (p2985 a b)) (p20513 a b)) (p27249 a b)) (p60922 a b)) (p38718 a b)) (p6028 a b)) (p52460 a b)) (p27510 a b)) (p27512 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c998 a b)) (p2984 a b)) (p32338 a b)) (p11605 a b)) (p3715 a b)) (p3713 a b)) (p52630 a b)) rfl
theorem p61826 : (c1371 a b) * TCGen.eval a b TCGen.B = (c6849 a b) := tc_inv a b (p61825 a b)
theorem p61827 : (c10294 a b) * TCGen.eval a b TCGen.B = (c10297 a b) := rfl
theorem p61828 : (c10297 a b) * TCGen.eval a b TCGen.b = (c10294 a b) := tc_inv a b (p61827 a b)
theorem p61829 : (c10297 a b) * TCGen.eval a b TCGen.a = (c7044 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c999 a b)) (p31206 a b)) (p61290 a b)) (p61802 a b)) (p61804 a b)) (p61816 a b)) (p61827 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c999 a b)) (p20513 a b)) (p27249 a b)) (p60926 a b)) (p28157 a b)) (p28155 a b)) rfl
theorem p61830 : (c7044 a b) * TCGen.eval a b TCGen.A = (c10297 a b) := tc_inv a b (p61829 a b)
theorem p61831 : (c10275 a b) * TCGen.eval a b TCGen.a = (c10298 a b) := rfl
theorem p61832 : (c10298 a b) * TCGen.eval a b TCGen.A = (c10275 a b) := tc_inv a b (p61831 a b)
theorem p61833 : (c10298 a b) * TCGen.eval a b TCGen.a = (c4611 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c999 a b)) (p31206 a b)) (p61290 a b)) (p61294 a b)) (p61706 a b)) (p61831 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c999 a b)) (p2987 a b)) (p5852 a b)) (p18662 a b)) (p17888 a b)) (p17894 a b)) (p17853 a b)) (p17848 a b)) (p42070 a b)) (p15457 a b)) (p15755 a b)) rfl
theorem p61834 : (c4611 a b) * TCGen.eval a b TCGen.A = (c10298 a b) := tc_inv a b (p61833 a b)
theorem p61835 : (c10291 a b) * TCGen.eval a b TCGen.B = (c10299 a b) := rfl
theorem p61836 : (c10299 a b) * TCGen.eval a b TCGen.b = (c10291 a b) := tc_inv a b (p61835 a b)
theorem p61837 : (c10299 a b) * TCGen.eval a b TCGen.A = (c10300 a b) := rfl
theorem p61838 : (c10300 a b) * TCGen.eval a b TCGen.a = (c10299 a b) := tc_inv a b (p61837 a b)
theorem p61839 : (c10300 a b) * TCGen.eval a b TCGen.a = (c7901 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c999 a b)) (p31206 a b)) (p61290 a b)) (p61802 a b)) (p61813 a b)) (p61812 a b)) (p61804 a b)) (p61835 a b)) (p61837 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c999 a b)) (p31206 a b)) (p23158 a b)) (p34275 a b)) (p44808 a b)) (p44809 a b)) (p34291 a b)) (p49941 a b)) rfl
theorem p61840 : (c10299 a b) = (c7901 a b) := tc_col a b rfl (p61838 a b) (p61839 a b)
theorem p61841 : (c7901 a b) = (c10299 a b) := tc_sym (p61840 a b)
theorem p61842 : (c10299 a b) = (c7901 a b) := tc_sym (p61841 a b)
theorem p61843 : (c7901 a b) = (c10299 a b) := tc_sym (p61842 a b)
theorem p61844 : (c7901 a b) * TCGen.eval a b TCGen.A = (c10300 a b) := tc_cong a b (p61843 a b) (p61837 a b) rfl
theorem p61845 : (c10300 a b) * TCGen.eval a b TCGen.a = (c7901 a b) := tc_inv a b (p61844 a b)
theorem p61846 : (c7901 a b) = (c10299 a b) := tc_sym (p61842 a b)
theorem p61847 : (c7901 a b) * TCGen.eval a b TCGen.b = (c10291 a b) := tc_cong a b (p61846 a b) (p61836 a b) rfl
theorem p61848 : (c10291 a b) * TCGen.eval a b TCGen.B = (c7901 a b) := tc_inv a b (p61847 a b)
theorem p61849 : (c7735 a b) * TCGen.eval a b TCGen.a = (c10301 a b) := rfl
theorem p61850 : (c10301 a b) * TCGen.eval a b TCGen.A = (c7735 a b) := tc_inv a b (p61849 a b)

end BurnsideFiniteness.B24
