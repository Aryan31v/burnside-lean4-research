import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf12

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p42735 : (c1731 a b) = (c2399 a b) := tc_col a b (p42734 a b) (p5378 a b) (p7880 a b)
theorem p42736 : (c2399 a b) = (c1731 a b) := tc_sym (p42735 a b)
theorem p42737 : (c1731 a b) = (c2399 a b) := tc_sym (p42736 a b)
theorem p42738 : (c1732 a b) = (c7226 a b) := tc_col a b (p42737 a b) (p5380 a b) (p31010 a b)
theorem p42739 : (c7226 a b) = (c1732 a b) := tc_sym (p42738 a b)
theorem p42740 : (c1731 a b) = (c2399 a b) := tc_sym (p42736 a b)
theorem p42741 : (c1731 a b) * TCGen.eval a b TCGen.A = (c1615 a b) := tc_cong a b (p42740 a b) (p7878 a b) rfl
theorem p42742 : (c1615 a b) * TCGen.eval a b TCGen.a = (c1731 a b) := tc_inv a b (p42741 a b)
theorem p42743 : (c1731 a b) = (c2399 a b) := tc_sym (p42736 a b)
theorem p42744 : (c1731 a b) * TCGen.eval a b TCGen.B = (c2402 a b) := tc_cong a b (p42743 a b) (p7885 a b) rfl
theorem p42745 : (c2402 a b) * TCGen.eval a b TCGen.b = (c1731 a b) := tc_inv a b (p42744 a b)
theorem p42746 : (c1732 a b) = (c7226 a b) := tc_sym (p42739 a b)
theorem p42747 : (c1732 a b) * TCGen.eval a b TCGen.a = (c7227 a b) := tc_cong a b (p42746 a b) (p31012 a b) rfl
theorem p42748 : (c7227 a b) * TCGen.eval a b TCGen.A = (c1732 a b) := tc_inv a b (p42747 a b)
theorem p42749 : (c568 a b) * TCGen.eval a b TCGen.b = (c2816 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c390 a b)) (p7375 a b)) (p7377 a b)) (p1241 a b)) (p6329 a b)) (p1653 a b)) (p1655 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c390 a b)) (p1007 a b)) (p1547 a b)) (p1582 a b)) (p1569 a b)) (p7301 a b)) (p8397 a b)) (p39318 a b)) (p9285 a b)) (p9283 a b)) rfl
theorem p42750 : (c2816 a b) * TCGen.eval a b TCGen.B = (c568 a b) := tc_inv a b (p42749 a b)
theorem p42751 : (c567 a b) * TCGen.eval a b TCGen.a = (c8335 a b) := rfl
theorem p42752 : (c8335 a b) * TCGen.eval a b TCGen.A = (c567 a b) := tc_inv a b (p42751 a b)
theorem p42754 : (c8328 a b) * TCGen.eval a b TCGen.a = (c8336 a b) := rfl
theorem p42755 : (c8336 a b) * TCGen.eval a b TCGen.A = (c8328 a b) := tc_inv a b (p42754 a b)
theorem p42756 : (c8336 a b) * TCGen.eval a b TCGen.b = (c8337 a b) := rfl
theorem p42757 : (c8337 a b) * TCGen.eval a b TCGen.B = (c8336 a b) := tc_inv a b (p42756 a b)
theorem p42758 : (c8337 a b) * TCGen.eval a b TCGen.a = (c4123 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c391 a b)) (p1591 a b)) (p2559 a b)) (p2561 a b)) (p42638 a b)) (p42754 a b)) (p42756 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c391 a b)) (p1009 a b)) (p1537 a b)) (p1388 a b)) (p9565 a b)) (p14046 a b)) rfl
theorem p42759 : (c4123 a b) * TCGen.eval a b TCGen.A = (c8337 a b) := tc_inv a b (p42758 a b)
theorem p42760 : (c8076 a b) * TCGen.eval a b TCGen.a = (c8338 a b) := rfl
theorem p42762 : (c8338 a b) * TCGen.eval a b TCGen.b = (c8339 a b) := rfl
theorem p42763 : (c8339 a b) * TCGen.eval a b TCGen.B = (c8338 a b) := tc_inv a b (p42762 a b)
theorem p42764 : (c8339 a b) * TCGen.eval a b TCGen.a = (c3035 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c391 a b)) (p1591 a b)) (p2559 a b)) (p29169 a b)) (p8403 a b)) (p17134 a b)) (p40834 a b)) (p42760 a b)) (p42762 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c391 a b)) (p1009 a b)) (p1537 a b)) (p1388 a b)) (p1386 a b)) (p7380 a b)) (p8049 a b)) (p22404 a b)) rfl
theorem p42765 : (c3035 a b) * TCGen.eval a b TCGen.A = (c8339 a b) := tc_inv a b (p42764 a b)
theorem p42766 : (c8328 a b) * TCGen.eval a b TCGen.b = (c8340 a b) := rfl
theorem p42767 : (c8340 a b) * TCGen.eval a b TCGen.B = (c8328 a b) := tc_inv a b (p42766 a b)
theorem p42768 : (c8340 a b) * TCGen.eval a b TCGen.A = (c8341 a b) := rfl
theorem p42769 : (c8341 a b) * TCGen.eval a b TCGen.a = (c8340 a b) := tc_inv a b (p42768 a b)
theorem p42770 : (c8340 a b) * TCGen.eval a b TCGen.a = (c1151 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c391 a b)) (p1591 a b)) (p2559 a b)) (p2561 a b)) (p42681 a b)) (p42680 a b)) (p42638 a b)) (p42766 a b)) (p42768 a b)) (p42769 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c391 a b)) (p1591 a b)) (p1599 a b)) (p3156 a b)) (p3137 a b)) (p3138 a b)) (p3397 a b)) rfl
theorem p42771 : (c1151 a b) * TCGen.eval a b TCGen.A = (c8340 a b) := tc_inv a b (p42770 a b)
theorem p42772 : (c2884 a b) * TCGen.eval a b TCGen.B = (c1138 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c391 a b)) (p1591 a b)) (p2559 a b)) (p2571 a b)) (p29177 a b)) (p29178 a b)) (p9475 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c391 a b)) (p1591 a b)) (p1593 a b)) (p3371 a b)) (p15940 a b)) (p15941 a b)) (p3369 a b)) (p3367 a b)) (p41883 a b)) (p41884 a b)) rfl
theorem p42773 : (c1138 a b) * TCGen.eval a b TCGen.b = (c2884 a b) := tc_inv a b (p42772 a b)
theorem p42774 : (c7063 a b) * TCGen.eval a b TCGen.a = (c8342 a b) := rfl
theorem p42775 : (c8342 a b) * TCGen.eval a b TCGen.A = (c7063 a b) := tc_inv a b (p42774 a b)
theorem p42776 : (c8342 a b) * TCGen.eval a b TCGen.B = (c8343 a b) := rfl
theorem p42777 : (c8343 a b) * TCGen.eval a b TCGen.b = (c8342 a b) := tc_inv a b (p42776 a b)
theorem p42778 : (c8343 a b) * TCGen.eval a b TCGen.a = (c5618 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c391 a b)) (p1591 a b)) (p1593 a b)) (p3204 a b)) (p15733 a b)) (p25662 a b)) (p29983 a b)) (p42774 a b)) (p42776 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c391 a b)) (p1583 a b)) (p142 a b)) (p1555 a b)) (p1618 a b)) (p4439 a b)) (p16716 a b)) (p39479 a b)) rfl
theorem p42779 : (c5618 a b) * TCGen.eval a b TCGen.A = (c8343 a b) := tc_inv a b (p42778 a b)
theorem p42780 : (c8326 a b) * TCGen.eval a b TCGen.A = (c8344 a b) := rfl
theorem p42781 : (c8344 a b) * TCGen.eval a b TCGen.a = (c8326 a b) := tc_inv a b (p42780 a b)
theorem p42782 : (c8344 a b) * TCGen.eval a b TCGen.b = (c8345 a b) := rfl
theorem p42783 : (c8345 a b) * TCGen.eval a b TCGen.B = (c8344 a b) := tc_inv a b (p42782 a b)
theorem p42784 : (c8345 a b) * TCGen.eval a b TCGen.a = (c8346 a b) := rfl
theorem p42785 : (c8346 a b) * TCGen.eval a b TCGen.A = (c8345 a b) := tc_inv a b (p42784 a b)
theorem p42786 : (c8346 a b) * TCGen.eval a b TCGen.b = (c8347 a b) := rfl
theorem p42787 : (c8347 a b) * TCGen.eval a b TCGen.B = (c8346 a b) := tc_inv a b (p42786 a b)
theorem p42788 : (c8347 a b) * TCGen.eval a b TCGen.A = (c2446 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c391 a b)) (p1591 a b)) (p1593 a b)) (p3371 a b)) (p3369 a b)) (p15950 a b)) (p42598 a b)) (p42780 a b)) (p42782 a b)) (p42784 a b)) (p42786 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c391 a b)) (p1009 a b)) (p7375 a b)) (p7380 a b)) (p8049 a b)) (p8047 a b)) rfl
theorem p42789 : (c2446 a b) * TCGen.eval a b TCGen.a = (c8347 a b) := tc_inv a b (p42788 a b)
theorem p42790 : (c6574 a b) * TCGen.eval a b TCGen.a = (c1397 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c394 a b)) (p7662 a b)) (p36527 a b)) (p4350 a b)) (p4352 a b)) (p26328 a b)) (p26326 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c394 a b)) (p1016 a b)) (p973 a b)) (p29788 a b)) (p29813 a b)) (p29806 a b)) rfl
theorem p42791 : (c6574 a b) = (c3657 a b) := tc_col_i a b (p42790 a b) (p12154 a b) rfl
theorem p42792 : (c3657 a b) = (c6574 a b) := tc_sym (p42791 a b)
theorem p42793 : (c6574 a b) = (c3657 a b) := tc_sym (p42792 a b)
theorem p42794 : (c3657 a b) = (c6574 a b) := tc_sym (p42793 a b)
theorem p42795 : (c3735 a b) = (c6573 a b) := tc_col a b (p42794 a b) (p29965 a b) (p26324 a b)
theorem p42796 : (c6573 a b) = (c3735 a b) := tc_sym (p42795 a b)
theorem p42797 : (c3657 a b) = (c6574 a b) := tc_sym (p42793 a b)
theorem p42798 : (c7920 a b) = (c6575 a b) := tc_col a b (p42797 a b) (p37941 a b) (p26325 a b)
theorem p42799 : (c6575 a b) = (c7920 a b) := tc_sym (p42798 a b)
theorem p42800 : (c7920 a b) = (c6575 a b) := tc_sym (p42799 a b)
theorem p42801 : (c3735 a b) = (c6573 a b) := tc_sym (p42796 a b)
theorem p42802 : (c6877 a b) = (c6572 a b) := tc_col a b (p42801 a b) (p27614 a b) (p26322 a b)
theorem p42803 : (c6572 a b) = (c6877 a b) := tc_sym (p42802 a b)
theorem p42804 : (c6877 a b) = (c6572 a b) := tc_sym (p42803 a b)
theorem p42805 : (c6575 a b) = (c7920 a b) := tc_sym (p42800 a b)
theorem p42806 : (c6575 a b) * TCGen.eval a b TCGen.a = (c7921 a b) := tc_cong a b (p42805 a b) (p37943 a b) rfl
theorem p42807 : (c7921 a b) * TCGen.eval a b TCGen.A = (c6575 a b) := tc_inv a b (p42806 a b)
theorem p42808 : (c6575 a b) = (c7920 a b) := tc_sym (p42800 a b)
theorem p42809 : (c6575 a b) * TCGen.eval a b TCGen.B = (c3657 a b) := tc_cong a b (p42808 a b) (p37942 a b) rfl
theorem p42810 : (c3657 a b) * TCGen.eval a b TCGen.b = (c6575 a b) := tc_inv a b (p42809 a b)
theorem p42811 : (c6572 a b) = (c6877 a b) := tc_sym (p42804 a b)
theorem p42812 : (c6571 a b) = (c2823 a b) := tc_col a b (p42811 a b) (p26320 a b) (p37953 a b)
theorem p42813 : (c2823 a b) = (c6571 a b) := tc_sym (p42812 a b)
theorem p42814 : (c6571 a b) = (c2823 a b) := tc_sym (p42813 a b)
theorem p42815 : (c6572 a b) = (c6877 a b) := tc_sym (p42804 a b)
theorem p42816 : (c6572 a b) * TCGen.eval a b TCGen.A = (c7244 a b) := tc_cong a b (p42815 a b) (p40333 a b) rfl
theorem p42818 : (c6572 a b) = (c6877 a b) := tc_sym (p42804 a b)
theorem p42819 : (c6884 a b) = (c6878 a b) := tc_col a b (p42818 a b) (p38097 a b) (p27616 a b)
theorem p42820 : (c6878 a b) = (c6884 a b) := tc_sym (p42819 a b)
theorem p42821 : (c6884 a b) = (c6878 a b) := tc_sym (p42820 a b)
theorem p42822 : (c6572 a b) = (c6877 a b) := tc_sym (p42804 a b)
theorem p42823 : (c6572 a b) * TCGen.eval a b TCGen.B = (c3735 a b) := tc_cong a b (p42822 a b) (p27615 a b) rfl
theorem p42824 : (c3735 a b) * TCGen.eval a b TCGen.b = (c6572 a b) := tc_inv a b (p42823 a b)
theorem p42825 : (c2823 a b) = (c6571 a b) := tc_sym (p42814 a b)
theorem p42826 : (c2823 a b) * TCGen.eval a b TCGen.A = (c6572 a b) := tc_cong a b (p42825 a b) (p26319 a b) rfl
theorem p42827 : (c6572 a b) * TCGen.eval a b TCGen.a = (c2823 a b) := tc_inv a b (p42826 a b)
theorem p42828 : (c2823 a b) = (c6571 a b) := tc_sym (p42814 a b)
theorem p42829 : (c7927 a b) = (c6570 a b) := tc_col a b (p42828 a b) (p38075 a b) (p26318 a b)
theorem p42830 : (c6570 a b) = (c7927 a b) := tc_sym (p42829 a b)
theorem p42831 : (c7927 a b) = (c6570 a b) := tc_sym (p42830 a b)
theorem p42832 : (c6878 a b) = (c6884 a b) := tc_sym (p42821 a b)
theorem p42833 : (c6879 a b) = (c6885 a b) := tc_col a b (p42832 a b) (p27618 a b) (p27633 a b)
theorem p42834 : (c6885 a b) = (c6879 a b) := tc_sym (p42833 a b)
theorem p42835 : (c6878 a b) = (c6884 a b) := tc_sym (p42821 a b)
theorem p42836 : (c6878 a b) * TCGen.eval a b TCGen.b = (c3734 a b) := tc_cong a b (p42835 a b) (p27632 a b) rfl
theorem p42837 : (c3734 a b) * TCGen.eval a b TCGen.B = (c6878 a b) := tc_inv a b (p42836 a b)
theorem p42838 : (c6878 a b) = (c6884 a b) := tc_sym (p42821 a b)
theorem p42839 : (c6878 a b) * TCGen.eval a b TCGen.B = (c6572 a b) := tc_cong a b (p42838 a b) (p38098 a b) rfl
theorem p42840 : (c6572 a b) * TCGen.eval a b TCGen.b = (c6878 a b) := tc_inv a b (p42839 a b)
theorem p42841 : (c6570 a b) = (c7927 a b) := tc_sym (p42831 a b)
theorem p42842 : (c6569 a b) = (c7929 a b) := tc_col a b (p42841 a b) (p26316 a b) (p38083 a b)
theorem p42843 : (c7929 a b) = (c6569 a b) := tc_sym (p42842 a b)
theorem p42844 : (c6570 a b) = (c7927 a b) := tc_sym (p42831 a b)
theorem p42845 : (c6570 a b) * TCGen.eval a b TCGen.b = (c2823 a b) := tc_cong a b (p42844 a b) (p38076 a b) rfl
theorem p42846 : (c2823 a b) * TCGen.eval a b TCGen.B = (c6570 a b) := tc_inv a b (p42845 a b)
theorem p42847 : (c6879 a b) = (c6885 a b) := tc_sym (p42834 a b)
theorem p42848 : (c6880 a b) = (c6886 a b) := tc_col a b (p42847 a b) (p27620 a b) (p27635 a b)
theorem p42849 : (c6886 a b) = (c6880 a b) := tc_sym (p42848 a b)
theorem p42850 : (c6569 a b) = (c7929 a b) := tc_sym (p42843 a b)
theorem p42851 : (c6569 a b) * TCGen.eval a b TCGen.B = (c7928 a b) := tc_cong a b (p42850 a b) (p38081 a b) rfl
theorem p42852 : (c7928 a b) * TCGen.eval a b TCGen.b = (c6569 a b) := tc_inv a b (p42851 a b)
theorem p42853 : (c6880 a b) = (c6886 a b) := tc_sym (p42849 a b)
theorem p42854 : (c6880 a b) * TCGen.eval a b TCGen.B = (c2192 a b) := tc_cong a b (p42853 a b) (p41289 a b) rfl
theorem p42855 : (c2192 a b) * TCGen.eval a b TCGen.b = (c6880 a b) := tc_inv a b (p42854 a b)
theorem p42856 : (c4934 a b) * TCGen.eval a b TCGen.A = (c8348 a b) := rfl
theorem p42857 : (c8348 a b) * TCGen.eval a b TCGen.a = (c4934 a b) := tc_inv a b (p42856 a b)
theorem p42858 : (c4934 a b) * TCGen.eval a b TCGen.a = (c3786 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c394 a b)) (p7662 a b)) (p36527 a b)) (p36540 a b)) (p36533 a b)) (p36534 a b)) (p9668 a b)) (p16846 a b)) (p42856 a b)) (p42857 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c394 a b)) (p7662 a b)) (p7664 a b)) (p37009 a b)) (p8317 a b)) (p8316 a b)) (p37969 a b)) rfl
theorem p42859 : (c4933 a b) = (c3786 a b) := tc_col a b rfl (p16844 a b) (p42858 a b)
theorem p42860 : (c3786 a b) = (c4933 a b) := tc_sym (p42859 a b)
theorem p42861 : (c4933 a b) = (c3786 a b) := tc_sym (p42860 a b)
theorem p42862 : (c3786 a b) = (c4933 a b) := tc_sym (p42861 a b)
theorem p42863 : (c3786 a b) * TCGen.eval a b TCGen.A = (c4934 a b) := tc_cong a b (p42862 a b) (p16843 a b) rfl
theorem p42864 : (c4934 a b) * TCGen.eval a b TCGen.a = (c3786 a b) := tc_inv a b (p42863 a b)
theorem p42865 : (c3786 a b) = (c4933 a b) := tc_sym (p42861 a b)
theorem p42866 : (c3785 a b) = (c4932 a b) := tc_col a b (p42865 a b) (p12496 a b) (p16842 a b)
theorem p42867 : (c4932 a b) = (c3785 a b) := tc_sym (p42866 a b)
theorem p42868 : (c3785 a b) = (c4932 a b) := tc_sym (p42867 a b)
theorem p42869 : (c3784 a b) = (c4931 a b) := tc_col a b (p42868 a b) (p12494 a b) (p16840 a b)
theorem p42870 : (c4931 a b) = (c3784 a b) := tc_sym (p42869 a b)
theorem p42871 : (c3784 a b) = (c4931 a b) := tc_sym (p42870 a b)
theorem p42872 : (c3783 a b) = (c4930 a b) := tc_col a b (p42871 a b) (p12492 a b) (p16838 a b)
theorem p42873 : (c4930 a b) = (c3783 a b) := tc_sym (p42872 a b)
theorem p42874 : (c3783 a b) = (c4930 a b) := tc_sym (p42873 a b)
theorem p42875 : (c3783 a b) * TCGen.eval a b TCGen.a = (c4929 a b) := tc_cong a b (p42874 a b) (p16836 a b) rfl
theorem p42876 : (c4929 a b) * TCGen.eval a b TCGen.A = (c3783 a b) := tc_inv a b (p42875 a b)
theorem p42877 : (c1269 a b) * TCGen.eval a b TCGen.A = (c8349 a b) := rfl
theorem p42878 : (c8349 a b) * TCGen.eval a b TCGen.a = (c1269 a b) := tc_inv a b (p42877 a b)
theorem p42880 : (c6497 a b) * TCGen.eval a b TCGen.A = (c8350 a b) := rfl
theorem p42881 : (c8350 a b) * TCGen.eval a b TCGen.a = (c6497 a b) := tc_inv a b (p42880 a b)
theorem p42882 : (c8350 a b) * TCGen.eval a b TCGen.b = (c8351 a b) := rfl
theorem p42883 : (c8351 a b) * TCGen.eval a b TCGen.B = (c8350 a b) := tc_inv a b (p42882 a b)
theorem p42884 : (c8351 a b) * TCGen.eval a b TCGen.a = (c8352 a b) := rfl
theorem p42885 : (c8352 a b) * TCGen.eval a b TCGen.A = (c8351 a b) := tc_inv a b (p42884 a b)
theorem p42886 : (c8352 a b) * TCGen.eval a b TCGen.b = (c2944 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c394 a b)) (p7662 a b)) (p9722 a b)) (p37115 a b)) (p25995 a b)) (p26105 a b)) (p26107 a b)) (p42880 a b)) (p42882 a b)) (p42884 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c394 a b)) (p8742 a b)) (p137 a b)) (p8779 a b)) (p8775 a b)) (p9399 a b)) (p9653 a b)) rfl
theorem p42887 : (c2944 a b) * TCGen.eval a b TCGen.B = (c8352 a b) := tc_inv a b (p42886 a b)
theorem p42888 : (c1174 a b) * TCGen.eval a b TCGen.a = (c8353 a b) := rfl
theorem p42889 : (c8353 a b) * TCGen.eval a b TCGen.A = (c1174 a b) := tc_inv a b (p42888 a b)
theorem p42890 : (c8353 a b) * TCGen.eval a b TCGen.a = (c5284 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c395 a b)) (p1132 a b)) (p3439 a b)) (p3456 a b)) (p42888 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c395 a b)) (p1019 a b)) (p308 a b)) (p1177 a b)) (p10449 a b)) (p12873 a b)) (p29478 a b)) (p21328 a b)) rfl
theorem p42891 : (c5284 a b) * TCGen.eval a b TCGen.A = (c8353 a b) := tc_inv a b (p42890 a b)
theorem p42892 : (c3184 a b) * TCGen.eval a b TCGen.b = (c7743 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c395 a b)) (p1132 a b)) (p3439 a b)) (p3441 a b)) (p19786 a b)) (p19787 a b)) (p10362 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c395 a b)) (p1132 a b)) (p1140 a b)) (p10746 a b)) (p19412 a b)) (p19411 a b)) (p20067 a b)) (p34311 a b)) (p39042 a b)) (p39041 a b)) rfl
theorem p42893 : (c3184 a b) = (c7742 a b) := tc_col_i a b (p42892 a b) (p34309 a b) rfl
theorem p42894 : (c7742 a b) = (c3184 a b) := tc_sym (p42893 a b)
theorem p42895 : (c3184 a b) = (c7742 a b) := tc_sym (p42894 a b)
theorem p42896 : (c3185 a b) = (c7741 a b) := tc_col a b (p42895 a b) (p10364 a b) (p34307 a b)
theorem p42897 : (c7741 a b) = (c3185 a b) := tc_sym (p42896 a b)
theorem p42898 : (c3184 a b) = (c7742 a b) := tc_sym (p42894 a b)
theorem p42899 : (c3184 a b) * TCGen.eval a b TCGen.b = (c7743 a b) := tc_cong a b (p42898 a b) (p34308 a b) rfl
theorem p42900 : (c7743 a b) * TCGen.eval a b TCGen.B = (c3184 a b) := tc_inv a b (p42899 a b)
theorem p42901 : (c3185 a b) = (c7741 a b) := tc_sym (p42897 a b)
theorem p42902 : (c3185 a b) * TCGen.eval a b TCGen.B = (c7740 a b) := tc_cong a b (p42901 a b) (p34305 a b) rfl
theorem p42903 : (c7740 a b) * TCGen.eval a b TCGen.b = (c3185 a b) := tc_inv a b (p42902 a b)
theorem p42904 : (c8353 a b) * TCGen.eval a b TCGen.B = (c8354 a b) := rfl
theorem p42905 : (c8354 a b) * TCGen.eval a b TCGen.b = (c8353 a b) := tc_inv a b (p42904 a b)
theorem p42906 : (c8354 a b) * TCGen.eval a b TCGen.A = (c8355 a b) := rfl
theorem p42907 : (c8355 a b) * TCGen.eval a b TCGen.a = (c8354 a b) := tc_inv a b (p42906 a b)
theorem p42908 : (c8355 a b) * TCGen.eval a b TCGen.a = (c5444 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c395 a b)) (p1132 a b)) (p3439 a b)) (p3456 a b)) (p27189 a b)) (p27188 a b)) (p42888 a b)) (p42904 a b)) (p42906 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c395 a b)) (p1132 a b)) (p1134 a b)) (p2265 a b)) (p2246 a b)) (p2247 a b)) (p2519 a b)) (p21084 a b)) rfl
theorem p42909 : (c8354 a b) = (c5444 a b) := tc_col a b rfl (p42907 a b) (p42908 a b)
theorem p42910 : (c5444 a b) = (c8354 a b) := tc_sym (p42909 a b)
theorem p42911 : (c8354 a b) = (c5444 a b) := tc_sym (p42910 a b)
theorem p42912 : (c5444 a b) = (c8354 a b) := tc_sym (p42911 a b)
theorem p42913 : (c5444 a b) * TCGen.eval a b TCGen.A = (c8355 a b) := tc_cong a b (p42912 a b) (p42906 a b) rfl
theorem p42914 : (c8355 a b) * TCGen.eval a b TCGen.a = (c5444 a b) := tc_inv a b (p42913 a b)
theorem p42915 : (c5444 a b) = (c8354 a b) := tc_sym (p42911 a b)
theorem p42916 : (c5444 a b) * TCGen.eval a b TCGen.b = (c8353 a b) := tc_cong a b (p42915 a b) (p42905 a b) rfl
theorem p42917 : (c8353 a b) * TCGen.eval a b TCGen.B = (c5444 a b) := tc_inv a b (p42916 a b)
theorem p42918 : (c3291 a b) * TCGen.eval a b TCGen.a = (c8356 a b) := rfl
theorem p42919 : (c8356 a b) * TCGen.eval a b TCGen.A = (c3291 a b) := tc_inv a b (p42918 a b)
theorem p42920 : (c8356 a b) * TCGen.eval a b TCGen.b = (c8357 a b) := rfl
theorem p42921 : (c8357 a b) * TCGen.eval a b TCGen.B = (c8356 a b) := tc_inv a b (p42920 a b)
theorem p42922 : (c8357 a b) * TCGen.eval a b TCGen.a = (c8358 a b) := rfl
theorem p42923 : (c8358 a b) * TCGen.eval a b TCGen.A = (c8357 a b) := tc_inv a b (p42922 a b)
theorem p42924 : (c8358 a b) * TCGen.eval a b TCGen.B = (c5803 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c395 a b)) (p1132 a b)) (p1134 a b)) (p2520 a b)) (p10669 a b)) (p42918 a b)) (p42920 a b)) (p42922 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c395 a b)) (p1019 a b)) (p308 a b)) (p1180 a b)) (p1167 a b)) (p5447 a b)) (p5883 a b)) (p31492 a b)) (p31498 a b)) rfl
theorem p42925 : (c5803 a b) * TCGen.eval a b TCGen.b = (c8358 a b) := tc_inv a b (p42924 a b)
theorem p42926 : (c6744 a b) * TCGen.eval a b TCGen.A = (c8359 a b) := rfl
theorem p42927 : (c8359 a b) * TCGen.eval a b TCGen.a = (c6744 a b) := tc_inv a b (p42926 a b)
theorem p42928 : (c8359 a b) * TCGen.eval a b TCGen.b = (c8360 a b) := rfl
theorem p42929 : (c8360 a b) * TCGen.eval a b TCGen.B = (c8359 a b) := tc_inv a b (p42928 a b)
theorem p42930 : (c8360 a b) * TCGen.eval a b TCGen.a = (c5893 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c395 a b)) (p1132 a b)) (p1134 a b)) (p2265 a b)) (p2519 a b)) (p27226 a b)) (p27228 a b)) (p42926 a b)) (p42928 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c395 a b)) (p1124 a b)) (p8513 a b)) (p8515 a b)) (p8216 a b)) (p8813 a b)) (p10359 a b)) (p23516 a b)) rfl
theorem p42931 : (c5893 a b) * TCGen.eval a b TCGen.A = (c8360 a b) := tc_inv a b (p42930 a b)
theorem p42932 : (c450 a b) * TCGen.eval a b TCGen.b = (c570 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c398 a b)) (p1226 a b)) (p1228 a b)) (p1230 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c398 a b)) (p1026 a b)) (p1666 a b)) (p1664 a b)) (p1662 a b)) rfl
theorem p42933 : (c570 a b) * TCGen.eval a b TCGen.B = (c450 a b) := tc_inv a b (p42932 a b)
theorem p42934 : (c3017 a b) * TCGen.eval a b TCGen.a = (c8361 a b) := rfl
theorem p42935 : (c8361 a b) * TCGen.eval a b TCGen.A = (c3017 a b) := tc_inv a b (p42934 a b)
theorem p42936 : (c8361 a b) * TCGen.eval a b TCGen.a = (c6836 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c398 a b)) (p1226 a b)) (p9904 a b)) (p9906 a b)) (p42934 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c398 a b)) (p1026 a b)) (p1666 a b)) (p32247 a b)) (p5227 a b)) (p5225 a b)) (p5389 a b)) (p32299 a b)) rfl
theorem p42938 : (c449 a b) * TCGen.eval a b TCGen.A = (c8362 a b) := rfl
theorem p42939 : (c8362 a b) * TCGen.eval a b TCGen.a = (c449 a b) := tc_inv a b (p42938 a b)
theorem p42940 : (c3062 a b) * TCGen.eval a b TCGen.A = (c8363 a b) := rfl
theorem p42941 : (c8363 a b) * TCGen.eval a b TCGen.a = (c3062 a b) := tc_inv a b (p42940 a b)
theorem p42943 : (c3017 a b) * TCGen.eval a b TCGen.A = (c8364 a b) := rfl
theorem p42944 : (c8364 a b) * TCGen.eval a b TCGen.a = (c3017 a b) := tc_inv a b (p42943 a b)
theorem p42945 : (c8361 a b) * TCGen.eval a b TCGen.b = (c8365 a b) := rfl
theorem p42946 : (c8365 a b) * TCGen.eval a b TCGen.B = (c8361 a b) := tc_inv a b (p42945 a b)
theorem p42947 : (c8365 a b) * TCGen.eval a b TCGen.A = (c8366 a b) := rfl
theorem p42948 : (c8366 a b) * TCGen.eval a b TCGen.a = (c8365 a b) := tc_inv a b (p42947 a b)
theorem p42949 : (c8366 a b) * TCGen.eval a b TCGen.a = (c1642 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c398 a b)) (p1226 a b)) (p9904 a b)) (p9906 a b)) (p42943 a b)) (p42944 a b)) (p42934 a b)) (p42945 a b)) (p42947 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c398 a b)) (p1226 a b)) (p10034 a b)) (p36879 a b)) (p12946 a b)) (p12947 a b)) (p5109 a b)) (p5107 a b)) rfl
theorem p42950 : (c8365 a b) = (c1642 a b) := tc_col a b rfl (p42948 a b) (p42949 a b)
theorem p42951 : (c1642 a b) = (c8365 a b) := tc_sym (p42950 a b)
theorem p42952 : (c8365 a b) = (c1642 a b) := tc_sym (p42951 a b)
theorem p42953 : (c1642 a b) = (c8365 a b) := tc_sym (p42952 a b)
theorem p42954 : (c1642 a b) * TCGen.eval a b TCGen.A = (c8366 a b) := tc_cong a b (p42953 a b) (p42947 a b) rfl
theorem p42955 : (c8366 a b) * TCGen.eval a b TCGen.a = (c1642 a b) := tc_inv a b (p42954 a b)
theorem p42956 : (c1642 a b) = (c8365 a b) := tc_sym (p42952 a b)
theorem p42957 : (c1641 a b) = (c8361 a b) := tc_col a b (p42956 a b) (p5105 a b) (p42946 a b)
theorem p42958 : (c8361 a b) = (c1641 a b) := tc_sym (p42957 a b)
theorem p42959 : (c1641 a b) = (c8361 a b) := tc_sym (p42958 a b)
theorem p42960 : (c1641 a b) * TCGen.eval a b TCGen.a = (c6836 a b) := tc_cong a b (p42959 a b) (p42936 a b) rfl
theorem p42961 : (c6836 a b) * TCGen.eval a b TCGen.A = (c1641 a b) := tc_inv a b (p42960 a b)
theorem p42962 : (c1641 a b) = (c8361 a b) := tc_sym (p42958 a b)
theorem p42963 : (c1641 a b) * TCGen.eval a b TCGen.A = (c3017 a b) := tc_cong a b (p42962 a b) (p42935 a b) rfl
theorem p42964 : (c3017 a b) * TCGen.eval a b TCGen.a = (c1641 a b) := tc_inv a b (p42963 a b)
theorem p42965 : (c3244 a b) * TCGen.eval a b TCGen.B = (c8367 a b) := rfl
theorem p42966 : (c8367 a b) * TCGen.eval a b TCGen.b = (c3244 a b) := tc_inv a b (p42965 a b)
theorem p42967 : (c8367 a b) * TCGen.eval a b TCGen.A = (c8368 a b) := rfl
theorem p42968 : (c8368 a b) * TCGen.eval a b TCGen.a = (c8367 a b) := tc_inv a b (p42967 a b)
theorem p42969 : (c8367 a b) * TCGen.eval a b TCGen.a = (c8369 a b) := rfl
theorem p42970 : (c8369 a b) * TCGen.eval a b TCGen.A = (c8367 a b) := tc_inv a b (p42969 a b)
theorem p42971 : (c8369 a b) * TCGen.eval a b TCGen.B = (c8370 a b) := rfl
theorem p42972 : (c8370 a b) * TCGen.eval a b TCGen.b = (c8369 a b) := tc_inv a b (p42971 a b)
theorem p42973 : (c8370 a b) * TCGen.eval a b TCGen.A = (c8371 a b) := rfl
theorem p42974 : (c8371 a b) * TCGen.eval a b TCGen.a = (c8370 a b) := tc_inv a b (p42973 a b)
theorem p42975 : (c8371 a b) * TCGen.eval a b TCGen.a = (c8362 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c398 a b)) (p1226 a b)) (p9904 a b)) (p9939 a b)) (p32856 a b)) (p32857 a b)) (p10553 a b)) (p42965 a b)) (p42967 a b)) (p42968 a b)) (p42969 a b)) (p42971 a b)) (p42973 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c398 a b)) (p1226 a b)) (p1228 a b)) (p42938 a b)) rfl
theorem p42976 : (c8370 a b) = (c8362 a b) := tc_col a b rfl (p42974 a b) (p42975 a b)
theorem p42977 : (c8362 a b) = (c8370 a b) := tc_sym (p42976 a b)
theorem p42978 : (c8370 a b) = (c8362 a b) := tc_sym (p42977 a b)
theorem p42979 : (c8362 a b) = (c8370 a b) := tc_sym (p42978 a b)
theorem p42980 : (c8362 a b) * TCGen.eval a b TCGen.A = (c8371 a b) := tc_cong a b (p42979 a b) (p42973 a b) rfl
theorem p42982 : (c8362 a b) = (c8370 a b) := tc_sym (p42978 a b)
theorem p42983 : (c8362 a b) * TCGen.eval a b TCGen.b = (c8369 a b) := tc_cong a b (p42982 a b) (p42972 a b) rfl
theorem p42984 : (c8369 a b) * TCGen.eval a b TCGen.B = (c8362 a b) := tc_inv a b (p42983 a b)
theorem p42985 : (c8369 a b) * TCGen.eval a b TCGen.a = (c7241 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c398 a b)) (p1226 a b)) (p1228 a b)) (p42938 a b)) (p42983 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c398 a b)) (p1026 a b)) (p5043 a b)) (p5041 a b)) (p18637 a b)) (p19267 a b)) (p3735 a b)) (p3733 a b)) (p2845 a b)) (p3952 a b)) (p11003 a b)) (p31259 a b)) rfl
theorem p42986 : (c7241 a b) * TCGen.eval a b TCGen.A = (c8369 a b) := tc_inv a b (p42985 a b)
theorem p42987 : (c8362 a b) * TCGen.eval a b TCGen.B = (c8372 a b) := rfl
theorem p42988 : (c8372 a b) * TCGen.eval a b TCGen.b = (c8362 a b) := tc_inv a b (p42987 a b)
theorem p42989 : (c8372 a b) * TCGen.eval a b TCGen.a = (c8373 a b) := rfl
theorem p42990 : (c8373 a b) * TCGen.eval a b TCGen.A = (c8372 a b) := tc_inv a b (p42989 a b)
theorem p42991 : (c8373 a b) * TCGen.eval a b TCGen.b = (c8374 a b) := rfl
theorem p42992 : (c8374 a b) * TCGen.eval a b TCGen.B = (c8373 a b) := tc_inv a b (p42991 a b)
theorem p42993 : (c8374 a b) * TCGen.eval a b TCGen.A = (c8375 a b) := rfl
theorem p42994 : (c8375 a b) * TCGen.eval a b TCGen.a = (c8374 a b) := tc_inv a b (p42993 a b)
theorem p42995 : (c8375 a b) * TCGen.eval a b TCGen.B = (c8376 a b) := rfl
theorem p42996 : (c8376 a b) * TCGen.eval a b TCGen.b = (c8375 a b) := tc_inv a b (p42995 a b)
theorem p42997 : (c8376 a b) * TCGen.eval a b TCGen.a = (c8377 a b) := rfl
theorem p42998 : (c8377 a b) * TCGen.eval a b TCGen.A = (c8376 a b) := tc_inv a b (p42997 a b)
theorem p42999 : (c8377 a b) * TCGen.eval a b TCGen.b = (c8378 a b) := rfl
theorem p43000 : (c8378 a b) * TCGen.eval a b TCGen.B = (c8377 a b) := tc_inv a b (p42999 a b)
theorem p43001 : (c8378 a b) * TCGen.eval a b TCGen.A = (c3239 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c398 a b)) (p1226 a b)) (p1228 a b)) (p42938 a b)) (p42987 a b)) (p42989 a b)) (p42991 a b)) (p42993 a b)) (p42995 a b)) (p42997 a b)) (p42999 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c398 a b)) (p8516 a b)) (p155 a b)) (p8534 a b)) (p3729 a b)) (p10540 a b)) rfl
theorem p43002 : (c3239 a b) * TCGen.eval a b TCGen.a = (c8378 a b) := tc_inv a b (p43001 a b)
theorem p43003 : (c451 a b) * TCGen.eval a b TCGen.B = (c569 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c398 a b)) (p1226 a b)) (p10034 a b)) (p29212 a b)) (p10027 a b)) (p1230 a b)) (p1232 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c398 a b)) (p8516 a b)) (p154 a b)) (p8497 a b)) (p1666 a b)) (p30276 a b)) (p30272 a b)) (p11659 a b)) (p1662 a b)) (p1660 a b)) rfl
theorem p43004 : (c569 a b) * TCGen.eval a b TCGen.b = (c451 a b) := tc_inv a b (p43003 a b)
theorem p43005 : (c450 a b) * TCGen.eval a b TCGen.a = (c8379 a b) := rfl
theorem p43006 : (c8379 a b) * TCGen.eval a b TCGen.A = (c450 a b) := tc_inv a b (p43005 a b)
theorem p43008 : (c4082 a b) * TCGen.eval a b TCGen.a = (c8380 a b) := rfl
theorem p43009 : (c8380 a b) * TCGen.eval a b TCGen.A = (c4082 a b) := tc_inv a b (p43008 a b)
theorem p43010 : (c8380 a b) * TCGen.eval a b TCGen.B = (c8381 a b) := rfl
theorem p43012 : (c8381 a b) * TCGen.eval a b TCGen.a = (c8364 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c399 a b)) (p5043 a b)) (p32259 a b)) (p5227 a b)) (p13903 a b)) (p43008 a b)) (p43010 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c399 a b)) (p1027 a b)) (p8216 a b)) (p32839 a b)) (p9906 a b)) (p42943 a b)) rfl
theorem p43013 : (c8364 a b) * TCGen.eval a b TCGen.A = (c8381 a b) := tc_inv a b (p43012 a b)
theorem p43014 : (c1569 a b) * TCGen.eval a b TCGen.a = (c8382 a b) := rfl
theorem p43015 : (c8382 a b) * TCGen.eval a b TCGen.A = (c1569 a b) := tc_inv a b (p43014 a b)
theorem p43016 : (c8382 a b) * TCGen.eval a b TCGen.B = (c8383 a b) := rfl
theorem p43017 : (c8383 a b) * TCGen.eval a b TCGen.b = (c8382 a b) := tc_inv a b (p43016 a b)
theorem p43018 : (c8383 a b) * TCGen.eval a b TCGen.a = (c8371 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c399 a b)) (p5043 a b)) (p32259 a b)) (p32246 a b)) (p1664 a b)) (p39035 a b)) (p4779 a b)) (p43014 a b)) (p43016 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c399 a b)) (p1027 a b)) (p8216 a b)) (p32839 a b)) (p9905 a b)) (p1228 a b)) (p42938 a b)) (p42980 a b)) rfl
theorem p43019 : (c8371 a b) * TCGen.eval a b TCGen.A = (c8383 a b) := tc_inv a b (p43018 a b)
theorem p43020 : (c4374 a b) * TCGen.eval a b TCGen.a = (c8384 a b) := rfl
theorem p43021 : (c8384 a b) * TCGen.eval a b TCGen.A = (c4374 a b) := tc_inv a b (p43020 a b)
theorem p43022 : (c8384 a b) * TCGen.eval a b TCGen.b = (c7977 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c399 a b)) (p5043 a b)) (p9898 a b)) (p9902 a b)) (p2159 a b)) (p22679 a b)) (p22690 a b)) (p35700 a b)) (p14925 a b)) (p43020 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c399 a b)) (p1027 a b)) (p8216 a b)) (p8813 a b)) (p10212 a b)) (p10358 a b)) (p39720 a b)) rfl
theorem p43023 : (c7977 a b) * TCGen.eval a b TCGen.B = (c8384 a b) := tc_inv a b (p43022 a b)
theorem p43024 : (c3797 a b) * TCGen.eval a b TCGen.a = (c8385 a b) := rfl
theorem p43025 : (c8385 a b) * TCGen.eval a b TCGen.A = (c3797 a b) := tc_inv a b (p43024 a b)
theorem p43026 : (c8385 a b) * TCGen.eval a b TCGen.a = (c3743 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c405 a b)) (p1092 a b)) (p1286 a b)) (p3476 a b)) (p12017 a b)) (p7640 a b)) (p12521 a b)) (p43024 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c405 a b)) (p6333 a b)) (p7102 a b)) (p7099 a b)) (p41265 a b)) rfl
theorem p43027 : (c3743 a b) * TCGen.eval a b TCGen.A = (c8385 a b) := tc_inv a b (p43026 a b)
theorem p43028 : (c5615 a b) * TCGen.eval a b TCGen.a = (c8386 a b) := rfl
theorem p43029 : (c8386 a b) * TCGen.eval a b TCGen.A = (c5615 a b) := tc_inv a b (p43028 a b)
theorem p43030 : (c8386 a b) * TCGen.eval a b TCGen.a = (c2424 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c405 a b)) (p1092 a b)) (p1286 a b)) (p1369 a b)) (p7827 a b)) (p7980 a b)) (p20857 a b)) (p7626 a b)) (p21935 a b)) (p43028 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c405 a b)) (p6333 a b)) (p7102 a b)) (p7099 a b)) (p41259 a b)) (p7946 a b)) (p7944 a b)) rfl
theorem p43031 : (c2424 a b) * TCGen.eval a b TCGen.A = (c8386 a b) := tc_inv a b (p43030 a b)
theorem p43032 : (c2445 a b) * TCGen.eval a b TCGen.a = (c8387 a b) := rfl
theorem p43033 : (c8387 a b) * TCGen.eval a b TCGen.A = (c2445 a b) := tc_inv a b (p43032 a b)
theorem p43034 : (c8387 a b) * TCGen.eval a b TCGen.b = (c8388 a b) := rfl
theorem p43036 : (c8388 a b) * TCGen.eval a b TCGen.b = (c8389 a b) := rfl
theorem p43038 : (c8389 a b) * TCGen.eval a b TCGen.a = (c8146 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c405 a b)) (p1092 a b)) (p1286 a b)) (p3476 a b)) (p7159 a b)) (p8042 a b)) (p43032 a b)) (p43034 a b)) (p43036 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c405 a b)) (p6333 a b)) (p1277 a b)) (p7503 a b)) (p41384 a b)) (p36503 a b)) (p41416 a b)) (p41593 a b)) rfl
theorem p43039 : (c8146 a b) * TCGen.eval a b TCGen.A = (c8389 a b) := tc_inv a b (p43038 a b)
theorem p43040 : (c8387 a b) * TCGen.eval a b TCGen.B = (c8390 a b) := rfl
theorem p43041 : (c8390 a b) * TCGen.eval a b TCGen.b = (c8387 a b) := tc_inv a b (p43040 a b)
theorem p43042 : (c8390 a b) * TCGen.eval a b TCGen.B = (c8389 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c405 a b)) (p1092 a b)) (p1286 a b)) (p2505 a b)) (p8007 a b)) (p8042 a b)) (p43032 a b)) (p43040 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c405 a b)) (p1091 a b)) (p958 a b)) (p7503 a b)) (p41384 a b)) (p19881 a b)) (p41419 a b)) (p41593 a b)) (p43039 a b)) rfl
theorem p43043 : (c8389 a b) * TCGen.eval a b TCGen.b = (c8390 a b) := tc_inv a b (p43042 a b)
theorem p43044 : (c2320 a b) * TCGen.eval a b TCGen.a = (c8391 a b) := rfl
theorem p43045 : (c8391 a b) * TCGen.eval a b TCGen.A = (c2320 a b) := tc_inv a b (p43044 a b)
theorem p43046 : (c8391 a b) * TCGen.eval a b TCGen.B = (c8363 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c405 a b)) (p1092 a b)) (p6312 a b)) (p6480 a b)) (p6496 a b)) (p7063 a b)) (p7338 a b)) (p43044 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c405 a b)) (p1091 a b)) (p957 a b)) (p1018 a b)) (p1113 a b)) (p8158 a b)) (p10606 a b)) (p29212 a b)) (p42940 a b)) rfl
theorem p43047 : (c8363 a b) * TCGen.eval a b TCGen.b = (c8391 a b) := tc_inv a b (p43046 a b)
theorem p43048 : (c4103 a b) * TCGen.eval a b TCGen.a = (c8392 a b) := rfl
theorem p43049 : (c8392 a b) * TCGen.eval a b TCGen.A = (c4103 a b) := tc_inv a b (p43048 a b)
theorem p43050 : (c8392 a b) * TCGen.eval a b TCGen.a = (c555 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c406 a b)) (p1096 a b)) (p1098 a b)) (p5673 a b)) (p13991 a b)) (p13993 a b)) (p13995 a b)) (p43048 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c406 a b)) (p5671 a b)) (p5683 a b)) (p1628 a b)) (p1626 a b)) rfl
theorem p43051 : (c555 a b) * TCGen.eval a b TCGen.A = (c8392 a b) := tc_inv a b (p43050 a b)
theorem p43052 : (c7250 a b) * TCGen.eval a b TCGen.a = (c429 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c406 a b)) (p1096 a b)) (p1098 a b)) (p13609 a b)) (p5677 a b)) (p17558 a b)) (p6968 a b)) (p41319 a b)) (p36897 a b)) (p41330 a b)) (p18702 a b)) (p36899 a b)) (p5768 a b)) (p1186 a b)) (p31508 a b)) (path_step a b (path_nil a b (c406 a b)) (p5671 a b)) rfl
theorem p43053 : (c7250 a b) = (c557 a b) := tc_col_i a b (p43052 a b) (p5683 a b) rfl
theorem p43054 : (c557 a b) = (c7250 a b) := tc_sym (p43053 a b)
theorem p43055 : (c7250 a b) = (c557 a b) := tc_sym (p43054 a b)
theorem p43056 : (c557 a b) = (c7250 a b) := tc_sym (p43055 a b)
theorem p43057 : (c556 a b) = (c431 a b) := tc_col a b (p43056 a b) (p1628 a b) (p31509 a b)
theorem p43058 : (c431 a b) = (c556 a b) := tc_sym (p43057 a b)
theorem p43059 : (c556 a b) = (c431 a b) := tc_sym (p43058 a b)
theorem p43060 : (c557 a b) = (c7250 a b) := tc_sym (p43055 a b)
theorem p43061 : (c1849 a b) = (c7251 a b) := tc_col a b (p43060 a b) (p5750 a b) (p31510 a b)
theorem p43062 : (c7251 a b) = (c1849 a b) := tc_sym (p43061 a b)
theorem p43063 : (c431 a b) = (c556 a b) := tc_sym (p43059 a b)
theorem p43064 : (c431 a b) * TCGen.eval a b TCGen.a = (c557 a b) := tc_cong a b (p43063 a b) (p1627 a b) rfl
theorem p43065 : (c557 a b) * TCGen.eval a b TCGen.A = (c431 a b) := tc_inv a b (p43064 a b)
theorem p43066 : (c431 a b) = (c556 a b) := tc_sym (p43059 a b)
theorem p43067 : (c430 a b) = (c1899 a b) := tc_col a b (p43066 a b) (p1187 a b) (p5937 a b)
theorem p43068 : (c1899 a b) = (c430 a b) := tc_sym (p43067 a b)
theorem p43069 : (c431 a b) = (c556 a b) := tc_sym (p43059 a b)
theorem p43070 : (c432 a b) = (c563 a b) := tc_col a b (p43069 a b) (p1188 a b) (p5691 a b)
theorem p43071 : (c563 a b) = (c432 a b) := tc_sym (p43070 a b)
theorem p43072 : (c431 a b) = (c556 a b) := tc_sym (p43059 a b)
theorem p43073 : (c443 a b) = (c555 a b) := tc_col a b (p43072 a b) (p5688 a b) (p1626 a b)
theorem p43074 : (c555 a b) = (c443 a b) := tc_sym (p43073 a b)
theorem p43075 : (c1849 a b) = (c7251 a b) := tc_sym (p43062 a b)
theorem p43076 : (c1866 a b) = (c7252 a b) := tc_col a b (p43075 a b) (p5787 a b) (p31512 a b)
theorem p43077 : (c7252 a b) = (c1866 a b) := tc_sym (p43076 a b)
theorem p43078 : (c430 a b) = (c1899 a b) := tc_sym (p43068 a b)
theorem p43079 : (c1784 a b) = (c1898 a b) := tc_col a b (p43078 a b) (p5531 a b) (p5935 a b)
theorem p43080 : (c1898 a b) = (c1784 a b) := tc_sym (p43079 a b)
theorem p43081 : (c432 a b) = (c563 a b) := tc_sym (p43071 a b)
theorem p43082 : (c1767 a b) = (c1403 a b) := tc_col a b (p43081 a b) (p5467 a b) (p4189 a b)
theorem p43083 : (c1403 a b) = (c1767 a b) := tc_sym (p43082 a b)
theorem p43084 : (c1767 a b) = (c1403 a b) := tc_sym (p43083 a b)
theorem p43088 : (c432 a b) = (c563 a b) := tc_sym (p43071 a b)
theorem p43089 : (c433 a b) = (c554 a b) := tc_col a b (p43088 a b) (p1190 a b) (p4422 a b)
theorem p43090 : (c554 a b) = (c433 a b) := tc_sym (p43089 a b)
theorem p43091 : (c443 a b) = (c555 a b) := tc_sym (p43074 a b)
theorem p43092 : (c443 a b) * TCGen.eval a b TCGen.A = (c8392 a b) := tc_cong a b (p43091 a b) (p43051 a b) rfl
theorem p43093 : (c8392 a b) * TCGen.eval a b TCGen.a = (c443 a b) := tc_inv a b (p43092 a b)
theorem p43094 : (c1866 a b) = (c7252 a b) := tc_sym (p43077 a b)
theorem p43095 : (c1866 a b) * TCGen.eval a b TCGen.a = (c1848 a b) := tc_cong a b (p43094 a b) (p31514 a b) rfl
theorem p43096 : (c1848 a b) * TCGen.eval a b TCGen.A = (c1866 a b) := tc_inv a b (p43095 a b)
theorem p43097 : (c1784 a b) = (c1898 a b) := tc_sym (p43080 a b)
theorem p43098 : (c1785 a b) = (c1897 a b) := tc_col a b (p43097 a b) (p5533 a b) (p5933 a b)
theorem p43099 : (c1897 a b) = (c1785 a b) := tc_sym (p43098 a b)
theorem p43100 : (c1403 a b) = (c1767 a b) := tc_sym (p43084 a b)
theorem p43101 : (c1366 a b) = (c1220 a b) := tc_col a b (p43100 a b) (p4191 a b) (p5469 a b)
theorem p43102 : (c1220 a b) = (c1366 a b) := tc_sym (p43101 a b)
theorem p43103 : (c1366 a b) = (c1220 a b) := tc_sym (p43102 a b)
theorem p43104 : (c1403 a b) = (c1767 a b) := tc_sym (p43084 a b)
theorem p43105 : (c1403 a b) * TCGen.eval a b TCGen.A = (c432 a b) := tc_cong a b (p43104 a b) (p5468 a b) rfl
theorem p43106 : (c432 a b) * TCGen.eval a b TCGen.a = (c1403 a b) := tc_inv a b (p43105 a b)
theorem p43107 : (c433 a b) = (c554 a b) := tc_sym (p43090 a b)
theorem p43108 : (c434 a b) = (c7259 a b) := tc_col a b (p43107 a b) (p1192 a b) (p31536 a b)
theorem p43109 : (c7259 a b) = (c434 a b) := tc_sym (p43108 a b)
theorem p43110 : (c433 a b) = (c554 a b) := tc_sym (p43090 a b)
theorem p43111 : (c1523 a b) = (c553 a b) := tc_col a b (p43110 a b) (p4655 a b) (p1622 a b)
theorem p43112 : (c553 a b) = (c1523 a b) := tc_sym (p43111 a b)
theorem p43113 : (c1523 a b) = (c553 a b) := tc_sym (p43112 a b)
theorem p43114 : (c1785 a b) = (c1897 a b) := tc_sym (p43099 a b)
theorem p43115 : (c1785 a b) * TCGen.eval a b TCGen.A = (c1741 a b) := tc_cong a b (p43114 a b) (p30164 a b) rfl
theorem p43116 : (c1741 a b) * TCGen.eval a b TCGen.a = (c1785 a b) := tc_inv a b (p43115 a b)
theorem p43117 : (c1220 a b) = (c1366 a b) := tc_sym (p43103 a b)
theorem p43118 : (c1220 a b) * TCGen.eval a b TCGen.A = (c1403 a b) := tc_cong a b (p43117 a b) (p4192 a b) rfl
theorem p43119 : (c1403 a b) * TCGen.eval a b TCGen.a = (c1220 a b) := tc_inv a b (p43118 a b)
theorem p43120 : (c1220 a b) = (c1366 a b) := tc_sym (p43103 a b)
theorem p43121 : (c1221 a b) = (c1360 a b) := tc_col a b (p43120 a b) (p3668 a b) (p5098 a b)
theorem p43122 : (c1360 a b) = (c1221 a b) := tc_sym (p43121 a b)
theorem p43123 : (c1220 a b) = (c1366 a b) := tc_sym (p43103 a b)
theorem p43124 : (c1219 a b) = (c1362 a b) := tc_col a b (p43123 a b) (p3667 a b) (p4099 a b)
theorem p43125 : (c1362 a b) = (c1219 a b) := tc_sym (p43124 a b)
theorem p43126 : (c434 a b) = (c7259 a b) := tc_sym (p43109 a b)
theorem p43127 : (c1479 a b) = (c7260 a b) := tc_col a b (p43126 a b) (p4474 a b) (p31538 a b)
theorem p43128 : (c7260 a b) = (c1479 a b) := tc_sym (p43127 a b)
theorem p43129 : (c553 a b) = (c1523 a b) := tc_sym (p43113 a b)
theorem p43130 : (c553 a b) * TCGen.eval a b TCGen.a = (c433 a b) := tc_cong a b (p43129 a b) (p4654 a b) rfl
theorem p43131 : (c433 a b) * TCGen.eval a b TCGen.A = (c553 a b) := tc_inv a b (p43130 a b)
theorem p43132 : (c553 a b) = (c1523 a b) := tc_sym (p43113 a b)
theorem p43133 : (c1423 a b) = (c1522 a b) := tc_col a b (p43132 a b) (p4406 a b) (p4653 a b)
theorem p43134 : (c1522 a b) = (c1423 a b) := tc_sym (p43133 a b)
theorem p43135 : (c1221 a b) = (c1360 a b) := tc_sym (p43122 a b)
theorem p43136 : (c1222 a b) = (c1833 a b) := tc_col a b (p43135 a b) (p3670 a b) (p5711 a b)
theorem p43137 : (c1833 a b) = (c1222 a b) := tc_sym (p43136 a b)
theorem p43138 : (c1221 a b) = (c1360 a b) := tc_sym (p43122 a b)
theorem p43139 : (c1780 a b) = (c1359 a b) := tc_col a b (p43138 a b) (p5522 a b) (p4084 a b)
theorem p43140 : (c1359 a b) = (c1780 a b) := tc_sym (p43139 a b)
theorem p43141 : (c1780 a b) = (c1359 a b) := tc_sym (p43140 a b)
theorem p43145 : (c1219 a b) = (c1362 a b) := tc_sym (p43125 a b)
theorem p43146 : (c1473 a b) = (c1267 a b) := tc_col a b (p43145 a b) (p4457 a b) (p4089 a b)
theorem p43147 : (c1267 a b) = (c1473 a b) := tc_sym (p43146 a b)
theorem p43148 : (c1473 a b) = (c1267 a b) := tc_sym (p43147 a b)
theorem p43149 : (c1219 a b) = (c1362 a b) := tc_sym (p43125 a b)
theorem p43150 : (c1218 a b) = (c1418 a b) := tc_col a b (p43149 a b) (p3665 a b) (p4254 a b)
theorem p43151 : (c1418 a b) = (c1218 a b) := tc_sym (p43150 a b)
theorem p43152 : (c1479 a b) = (c7260 a b) := tc_sym (p43128 a b)
theorem p43153 : (c1554 a b) = (c7261 a b) := tc_col a b (p43152 a b) (p4738 a b) (p31540 a b)
theorem p43154 : (c7261 a b) = (c1554 a b) := tc_sym (p43153 a b)
theorem p43155 : (c1423 a b) = (c1522 a b) := tc_sym (p43134 a b)
theorem p43156 : (c1424 a b) = (c1521 a b) := tc_col a b (p43155 a b) (p4282 a b) (p4651 a b)
theorem p43157 : (c1521 a b) = (c1424 a b) := tc_sym (p43156 a b)
theorem p43158 : (c1222 a b) = (c1833 a b) := tc_sym (p43137 a b)
theorem p43159 : (c1714 a b) = (c1834 a b) := tc_col a b (p43158 a b) (p5329 a b) (p5713 a b)
theorem p43160 : (c1834 a b) = (c1714 a b) := tc_sym (p43159 a b)
theorem p43161 : (c1359 a b) = (c1780 a b) := tc_sym (p43141 a b)
theorem p43162 : (c1359 a b) * TCGen.eval a b TCGen.a = (c1221 a b) := tc_cong a b (p43161 a b) (p5521 a b) rfl
theorem p43163 : (c1221 a b) * TCGen.eval a b TCGen.A = (c1359 a b) := tc_inv a b (p43162 a b)
theorem p43164 : (c1359 a b) = (c1780 a b) := tc_sym (p43141 a b)
theorem p43165 : (c1645 a b) = (c1779 a b) := tc_col a b (p43164 a b) (p5112 a b) (p5520 a b)
theorem p43166 : (c1779 a b) = (c1645 a b) := tc_sym (p43165 a b)
theorem p43167 : (c1267 a b) = (c1473 a b) := tc_sym (p43148 a b)
theorem p43168 : (c1267 a b) * TCGen.eval a b TCGen.A = (c1219 a b) := tc_cong a b (p43167 a b) (p4458 a b) rfl
theorem p43169 : (c1219 a b) * TCGen.eval a b TCGen.a = (c1267 a b) := tc_inv a b (p43168 a b)
theorem p43170 : (c1267 a b) = (c1473 a b) := tc_sym (p43148 a b)
theorem p43171 : (c1346 a b) = (c1474 a b) := tc_col a b (p43170 a b) (p4042 a b) (p4459 a b)
theorem p43172 : (c1474 a b) = (c1346 a b) := tc_sym (p43171 a b)
theorem p43173 : (c1218 a b) = (c1418 a b) := tc_sym (p43151 a b)
theorem p43174 : (c1268 a b) = (c1417 a b) := tc_col a b (p43173 a b) (p3797 a b) (p4252 a b)
theorem p43175 : (c1417 a b) = (c1268 a b) := tc_sym (p43174 a b)
theorem p43176 : (c1554 a b) = (c7261 a b) := tc_sym (p43154 a b)
theorem p43177 : (c1554 a b) * TCGen.eval a b TCGen.a = (c1311 a b) := tc_cong a b (p43176 a b) (p31542 a b) rfl
theorem p43178 : (c1311 a b) * TCGen.eval a b TCGen.A = (c1554 a b) := tc_inv a b (p43177 a b)
theorem p43179 : (c1424 a b) = (c1521 a b) := tc_sym (p43157 a b)
theorem p43180 : (c1424 a b) * TCGen.eval a b TCGen.A = (c1441 a b) := tc_cong a b (p43179 a b) (p25526 a b) rfl
theorem p43181 : (c1441 a b) * TCGen.eval a b TCGen.a = (c1424 a b) := tc_inv a b (p43180 a b)
theorem p43182 : (c1424 a b) = (c1521 a b) := tc_sym (p43157 a b)
theorem p43183 : (c1424 a b) * TCGen.eval a b TCGen.b = (c4929 a b) := tc_cong a b (p43182 a b) (p25529 a b) rfl
theorem p43184 : (c4929 a b) * TCGen.eval a b TCGen.B = (c1424 a b) := tc_inv a b (p43183 a b)
theorem p43185 : (c1714 a b) = (c1834 a b) := tc_sym (p43160 a b)
theorem p43186 : (c1818 a b) = (c1835 a b) := tc_col a b (p43185 a b) (p5619 a b) (p5715 a b)
theorem p43187 : (c1835 a b) = (c1818 a b) := tc_sym (p43186 a b)
theorem p43188 : (c1645 a b) = (c1779 a b) := tc_sym (p43166 a b)
theorem p43189 : (c1809 a b) = (c1778 a b) := tc_col a b (p43188 a b) (p5598 a b) (p5518 a b)
theorem p43190 : (c1778 a b) = (c1809 a b) := tc_sym (p43189 a b)
theorem p43191 : (c1809 a b) = (c1778 a b) := tc_sym (p43190 a b)
theorem p43192 : (c1346 a b) = (c1474 a b) := tc_sym (p43172 a b)
theorem p43193 : (c1458 a b) = (c1475 a b) := tc_col a b (p43192 a b) (p4362 a b) (p4461 a b)
theorem p43194 : (c1475 a b) = (c1458 a b) := tc_sym (p43193 a b)
theorem p43195 : (c1268 a b) = (c1417 a b) := tc_sym (p43175 a b)
theorem p43196 : (c1524 a b) = (c1416 a b) := tc_col a b (p43195 a b) (p4656 a b) (p4250 a b)
theorem p43197 : (c1416 a b) = (c1524 a b) := tc_sym (p43196 a b)
theorem p43198 : (c1524 a b) = (c1416 a b) := tc_sym (p43197 a b)
theorem p43199 : (c1818 a b) = (c1835 a b) := tc_sym (p43187 a b)
theorem p43200 : (c1818 a b) * TCGen.eval a b TCGen.a = (c1836 a b) := tc_cong a b (p43199 a b) (p5717 a b) rfl
theorem p43201 : (c1836 a b) * TCGen.eval a b TCGen.A = (c1818 a b) := tc_inv a b (p43200 a b)
theorem p43202 : (c1778 a b) = (c1809 a b) := tc_sym (p43191 a b)
theorem p43203 : (c1778 a b) * TCGen.eval a b TCGen.a = (c1645 a b) := tc_cong a b (p43202 a b) (p5597 a b) rfl
theorem p43204 : (c1645 a b) * TCGen.eval a b TCGen.A = (c1778 a b) := tc_inv a b (p43203 a b)
theorem p43205 : (c1778 a b) = (c1809 a b) := tc_sym (p43191 a b)
theorem p43206 : (c1778 a b) * TCGen.eval a b TCGen.B = (c1808 a b) := tc_cong a b (p43205 a b) (p5596 a b) rfl
theorem p43207 : (c1808 a b) * TCGen.eval a b TCGen.b = (c1778 a b) := tc_inv a b (p43206 a b)
theorem p43208 : (c1458 a b) = (c1475 a b) := tc_sym (p43194 a b)
theorem p43209 : (c1458 a b) * TCGen.eval a b TCGen.a = (c1476 a b) := tc_cong a b (p43208 a b) (p4463 a b) rfl
theorem p43210 : (c1476 a b) * TCGen.eval a b TCGen.A = (c1458 a b) := tc_inv a b (p43209 a b)
theorem p43211 : (c1416 a b) = (c1524 a b) := tc_sym (p43198 a b)
theorem p43212 : (c1416 a b) * TCGen.eval a b TCGen.a = (c1268 a b) := tc_cong a b (p43211 a b) (p4657 a b) rfl
theorem p43213 : (c1268 a b) * TCGen.eval a b TCGen.A = (c1416 a b) := tc_inv a b (p43212 a b)
theorem p43214 : (c8228 a b) * TCGen.eval a b TCGen.a = (c1003 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c406 a b)) (p1096 a b)) (p1098 a b)) (p5673 a b)) (p10493 a b)) (p10494 a b)) (p13991 a b)) (p42052 a b)) (p42054 a b)) (p42055 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c406 a b)) (p1096 a b)) (p1200 a b)) (p1202 a b)) (p13662 a b)) (p13661 a b)) (p2998 a b)) rfl
theorem p43215 : (c1003 a b) * TCGen.eval a b TCGen.A = (c8228 a b) := tc_inv a b (p43214 a b)
theorem p43216 : (c7438 a b) * TCGen.eval a b TCGen.A = (c8393 a b) := rfl
theorem p43217 : (c8393 a b) * TCGen.eval a b TCGen.a = (c7438 a b) := tc_inv a b (p43216 a b)
theorem p43218 : (c8393 a b) * TCGen.eval a b TCGen.b = (c8394 a b) := rfl
theorem p43219 : (c8394 a b) * TCGen.eval a b TCGen.B = (c8393 a b) := tc_inv a b (p43218 a b)
theorem p43220 : (c8394 a b) * TCGen.eval a b TCGen.a = (c8395 a b) := rfl
theorem p43221 : (c8395 a b) * TCGen.eval a b TCGen.A = (c8394 a b) := tc_inv a b (p43220 a b)
theorem p43222 : (c8395 a b) * TCGen.eval a b TCGen.b = (c698 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c406 a b)) (p1096 a b)) (p5693 a b)) (p35384 a b)) (p35390 a b)) (p39127 a b)) (p39129 a b)) (p43216 a b)) (p43218 a b)) (p43220 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c406 a b)) (p5671 a b)) (p1184 a b)) (p5767 a b)) (p36900 a b)) (p2083 a b)) (p2085 a b)) rfl
theorem p43223 : (c698 a b) * TCGen.eval a b TCGen.B = (c8395 a b) := tc_inv a b (p43222 a b)
theorem p43224 : (c1789 a b) * TCGen.eval a b TCGen.b = (c409 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c407 a b)) (p1098 a b)) (p5673 a b)) (p10493 a b)) (p10494 a b)) (p5543 a b)) (p13641 a b)) (p13642 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c407 a b)) (p1098 a b)) (p1100 a b)) (p13571 a b)) (p13570 a b)) rfl
theorem p43225 : (c1789 a b) = (c1793 a b) := tc_col_i a b (p43224 a b) (p5559 a b) rfl
theorem p43226 : (c1793 a b) = (c1789 a b) := tc_sym (p43225 a b)
theorem p43227 : (c1789 a b) = (c1793 a b) := tc_sym (p43226 a b)
theorem p43228 : (c1790 a b) = (c1794 a b) := tc_col a b (p43227 a b) (p5545 a b) (p5561 a b)
theorem p43229 : (c1794 a b) = (c1790 a b) := tc_sym (p43228 a b)
theorem p43230 : (c1789 a b) = (c1793 a b) := tc_sym (p43226 a b)
theorem p43231 : (c1908 a b) = (c1901 a b) := tc_col a b (p43230 a b) (p13641 a b) (p13532 a b)
theorem p43232 : (c1901 a b) = (c1908 a b) := tc_sym (p43231 a b)
theorem p43233 : (c1908 a b) = (c1901 a b) := tc_sym (p43232 a b)
theorem p43234 : (c1789 a b) = (c1793 a b) := tc_sym (p43226 a b)
theorem p43235 : (c1789 a b) * TCGen.eval a b TCGen.b = (c409 a b) := tc_cong a b (p43234 a b) (p5560 a b) rfl
theorem p43236 : (c409 a b) * TCGen.eval a b TCGen.B = (c1789 a b) := tc_inv a b (p43235 a b)
theorem p43237 : (c1789 a b) = (c1793 a b) := tc_sym (p43226 a b)
theorem p43238 : (c1788 a b) = (c3867 a b) := tc_col a b (p43237 a b) (p5544 a b) (p12792 a b)
theorem p43239 : (c3867 a b) = (c1788 a b) := tc_sym (p43238 a b)
theorem p43240 : (c1790 a b) = (c1794 a b) := tc_sym (p43229 a b)
theorem p43241 : (c1791 a b) = (c1795 a b) := tc_col a b (p43240 a b) (p5547 a b) (p5563 a b)
theorem p43242 : (c1795 a b) = (c1791 a b) := tc_sym (p43241 a b)
theorem p43243 : (c1790 a b) = (c1794 a b) := tc_sym (p43229 a b)
theorem p43244 : (c1790 a b) * TCGen.eval a b TCGen.B = (c4106 a b) := tc_cong a b (p43243 a b) (p14003 a b) rfl
theorem p43245 : (c4106 a b) * TCGen.eval a b TCGen.b = (c1790 a b) := tc_inv a b (p43244 a b)
theorem p43246 : (c1901 a b) = (c1908 a b) := tc_sym (p43233 a b)
theorem p43247 : (c1901 a b) * TCGen.eval a b TCGen.a = (c1789 a b) := tc_cong a b (p43246 a b) (p13642 a b) rfl
theorem p43248 : (c1789 a b) * TCGen.eval a b TCGen.A = (c1901 a b) := tc_inv a b (p43247 a b)
theorem p43249 : (c1901 a b) * TCGen.eval a b TCGen.A = (c1791 a b) := tc_cong a b rfl (p13505 a b) (p43242 a b)
theorem p43250 : (c1791 a b) * TCGen.eval a b TCGen.a = (c1901 a b) := tc_inv a b (p43249 a b)
theorem p43251 : (c1788 a b) = (c3867 a b) := tc_sym (p43239 a b)
theorem p43252 : (c4101 a b) = (c4109 a b) := tc_col a b (p43251 a b) (p13991 a b) (p14011 a b)
theorem p43253 : (c4109 a b) = (c4101 a b) := tc_sym (p43252 a b)
theorem p43254 : (c1788 a b) = (c3867 a b) := tc_sym (p43239 a b)
theorem p43255 : (c3220 a b) = (c3866 a b) := tc_col a b (p43254 a b) (p10493 a b) (p12790 a b)
theorem p43256 : (c3866 a b) = (c3220 a b) := tc_sym (p43255 a b)
theorem p43257 : (c1901 a b) * TCGen.eval a b TCGen.A = (c1791 a b) := tc_inv a b (p43250 a b)
theorem p43258 : (c1791 a b) = (c1795 a b) := tc_sym (p43242 a b)
theorem p43259 : (c1792 a b) = (c3675 a b) := tc_col a b (p43258 a b) (p5549 a b) (p13474 a b)
theorem p43260 : (c3675 a b) = (c1792 a b) := tc_sym (p43259 a b)
theorem p43261 : (c1791 a b) = (c1795 a b) := tc_sym (p43242 a b)
theorem p43262 : (c1791 a b) * TCGen.eval a b TCGen.B = (c1589 a b) := tc_cong a b (p43261 a b) (p13477 a b) rfl
theorem p43263 : (c1589 a b) * TCGen.eval a b TCGen.b = (c1791 a b) := tc_inv a b (p43262 a b)
theorem p43264 : (c4101 a b) = (c4109 a b) := tc_sym (p43253 a b)
theorem p43265 : (c4102 a b) = (c4110 a b) := tc_col a b (p43264 a b) (p13993 a b) (p14013 a b)
theorem p43266 : (c4110 a b) = (c4102 a b) := tc_sym (p43265 a b)
theorem p43267 : (c3220 a b) = (c3866 a b) := tc_sym (p43256 a b)
theorem p43268 : (c3871 a b) = (c3865 a b) := tc_col a b (p43267 a b) (p12804 a b) (p12788 a b)
theorem p43269 : (c3865 a b) = (c3871 a b) := tc_sym (p43268 a b)
theorem p43270 : (c3871 a b) = (c3865 a b) := tc_sym (p43269 a b)
theorem p43271 : (c1792 a b) = (c3675 a b) := tc_sym (p43260 a b)
theorem p43272 : (c4070 a b) = (c4065 a b) := tc_col a b (p43271 a b) (p13875 a b) (p13861 a b)
theorem p43273 : (c4065 a b) = (c4070 a b) := tc_sym (p43272 a b)
theorem p43274 : (c4070 a b) = (c4065 a b) := tc_sym (p43273 a b)
theorem p43275 : (c1792 a b) = (c3675 a b) := tc_sym (p43260 a b)
theorem p43276 : (c3665 a b) = (c3674 a b) := tc_col a b (p43275 a b) (p13517 a b) (p12205 a b)
theorem p43277 : (c3674 a b) = (c3665 a b) := tc_sym (p43276 a b)
theorem p43278 : (c4102 a b) = (c4110 a b) := tc_sym (p43266 a b)
theorem p43279 : (c4102 a b) * TCGen.eval a b TCGen.B = (c4111 a b) := tc_cong a b (p43278 a b) (p14015 a b) rfl
theorem p43281 : (c3865 a b) = (c3871 a b) := tc_sym (p43270 a b)
theorem p43282 : (c3865 a b) * TCGen.eval a b TCGen.a = (c3220 a b) := tc_cong a b (p43281 a b) (p12803 a b) rfl
theorem p43283 : (c3220 a b) * TCGen.eval a b TCGen.A = (c3865 a b) := tc_inv a b (p43282 a b)
theorem p43284 : (c3865 a b) = (c3871 a b) := tc_sym (p43270 a b)
theorem p43285 : (c3865 a b) * TCGen.eval a b TCGen.b = (c3870 a b) := tc_cong a b (p43284 a b) (p12802 a b) rfl
theorem p43286 : (c3870 a b) * TCGen.eval a b TCGen.B = (c3865 a b) := tc_inv a b (p43285 a b)
theorem p43287 : (c3865 a b) = (c3871 a b) := tc_sym (p43270 a b)
theorem p43288 : (c3864 a b) = (c7052 a b) := tc_col a b (p43287 a b) (p12786 a b) (p42023 a b)
theorem p43289 : (c7052 a b) = (c3864 a b) := tc_sym (p43288 a b)
theorem p43290 : (c4065 a b) = (c4070 a b) := tc_sym (p43274 a b)
theorem p43291 : (c4066 a b) = (c4071 a b) := tc_col a b (p43290 a b) (p13863 a b) (p13877 a b)
theorem p43292 : (c4071 a b) = (c4066 a b) := tc_sym (p43291 a b)
theorem p43293 : (c4065 a b) = (c4070 a b) := tc_sym (p43274 a b)
theorem p43294 : (c4065 a b) * TCGen.eval a b TCGen.A = (c1792 a b) := tc_cong a b (p43293 a b) (p13876 a b) rfl
theorem p43295 : (c1792 a b) * TCGen.eval a b TCGen.a = (c4065 a b) := tc_inv a b (p43294 a b)
theorem p43296 : (c4065 a b) = (c4070 a b) := tc_sym (p43274 a b)
theorem p43297 : (c4065 a b) * TCGen.eval a b TCGen.B = (c4895 a b) := tc_cong a b (p43296 a b) (p37728 a b) rfl
theorem p43298 : (c4895 a b) * TCGen.eval a b TCGen.b = (c4065 a b) := tc_inv a b (p43297 a b)
theorem p43299 : (c3665 a b) = (c3674 a b) := tc_sym (p43277 a b)
theorem p43300 : (c3664 a b) = (c3673 a b) := tc_col a b (p43299 a b) (p12181 a b) (p12203 a b)
theorem p43301 : (c3673 a b) = (c3664 a b) := tc_sym (p43300 a b)
theorem p43302 : (c3864 a b) = (c7052 a b) := tc_sym (p43289 a b)
theorem p43303 : (c3864 a b) * TCGen.eval a b TCGen.a = (c7051 a b) := tc_cong a b (p43302 a b) (p28171 a b) rfl
theorem p43304 : (c7051 a b) * TCGen.eval a b TCGen.A = (c3864 a b) := tc_inv a b (p43303 a b)
theorem p43305 : (c4066 a b) = (c4071 a b) := tc_sym (p43292 a b)
theorem p43306 : (c4067 a b) = (c7894 a b) := tc_col a b (p43305 a b) (p13865 a b) (p37754 a b)
theorem p43307 : (c7894 a b) = (c4067 a b) := tc_sym (p43306 a b)
theorem p43311 : (c3664 a b) = (c3673 a b) := tc_sym (p43301 a b)
theorem p43312 : (c3664 a b) * TCGen.eval a b TCGen.b = (c3672 a b) := tc_cong a b (p43311 a b) (p12201 a b) rfl
theorem p43313 : (c3672 a b) * TCGen.eval a b TCGen.B = (c3664 a b) := tc_inv a b (p43312 a b)
theorem p43314 : (c4067 a b) = (c7894 a b) := tc_sym (p43307 a b)
theorem p43315 : (c4067 a b) * TCGen.eval a b TCGen.A = (c7895 a b) := tc_cong a b (p43314 a b) (p37756 a b) rfl
theorem p43316 : (c7895 a b) * TCGen.eval a b TCGen.a = (c4067 a b) := tc_inv a b (p43315 a b)
theorem p43317 : (c1790 a b) * TCGen.eval a b TCGen.b = (c8396 a b) := rfl
theorem p43318 : (c8396 a b) * TCGen.eval a b TCGen.B = (c1790 a b) := tc_inv a b (p43317 a b)
theorem p43319 : (c8396 a b) * TCGen.eval a b TCGen.b = (c8397 a b) := rfl
theorem p43320 : (c8397 a b) * TCGen.eval a b TCGen.B = (c8396 a b) := tc_inv a b (p43319 a b)
theorem p43321 : (c8397 a b) * TCGen.eval a b TCGen.a = (c4312 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c407 a b)) (p1098 a b)) (p5673 a b)) (p5543 a b)) (p5545 a b)) (p43317 a b)) (p43319 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c407 a b)) (p1200 a b)) (p10409 a b)) (p10634 a b)) (p20003 a b)) (p14774 a b)) rfl
theorem p43322 : (c4312 a b) * TCGen.eval a b TCGen.A = (c8397 a b) := tc_inv a b (p43321 a b)
theorem p43323 : (c4106 a b) * TCGen.eval a b TCGen.B = (c8397 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c407 a b)) (p1098 a b)) (p1100 a b)) (p43236 a b)) (p5545 a b)) (p43244 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c407 a b)) (p5693 a b)) (p5695 a b)) (p10634 a b)) (p10632 a b)) (p19994 a b)) (p43322 a b)) rfl
theorem p43324 : (c8397 a b) * TCGen.eval a b TCGen.b = (c4106 a b) := tc_inv a b (p43323 a b)
theorem p43325 : (c6881 a b) * TCGen.eval a b TCGen.a = (c8398 a b) := rfl
theorem p43326 : (c8398 a b) * TCGen.eval a b TCGen.A = (c6881 a b) := tc_inv a b (p43325 a b)
theorem p43327 : (c8398 a b) * TCGen.eval a b TCGen.a = (c8399 a b) := rfl
theorem p43328 : (c8399 a b) * TCGen.eval a b TCGen.A = (c8398 a b) := tc_inv a b (p43327 a b)
theorem p43329 : (c8399 a b) * TCGen.eval a b TCGen.b = (c2734 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c407 a b)) (p1098 a b)) (p13609 a b)) (p5677 a b)) (p3399 a b)) (p3354 a b)) (p41286 a b)) (p42855 a b)) (p27622 a b)) (p43325 a b)) (p43327 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c407 a b)) (p1200 a b)) (p10409 a b)) (p10634 a b)) (p40963 a b)) (p9064 a b)) rfl
theorem p43330 : (c2734 a b) * TCGen.eval a b TCGen.B = (c8399 a b) := tc_inv a b (p43329 a b)
theorem p43331 : (c8399 a b) * TCGen.eval a b TCGen.B = (c8400 a b) := rfl
theorem p43332 : (c8400 a b) * TCGen.eval a b TCGen.b = (c8399 a b) := tc_inv a b (p43331 a b)
theorem p43333 : (c8400 a b) * TCGen.eval a b TCGen.B = (c2735 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c407 a b)) (p1098 a b)) (p13609 a b)) (p3116 a b)) (p3352 a b)) (p3354 a b)) (p41286 a b)) (p22017 a b)) (p41303 a b)) (p43325 a b)) (p43327 a b)) (p43331 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c407 a b)) (p5693 a b)) (p5695 a b)) (p10634 a b)) (p40963 a b)) rfl
theorem p43334 : (c2735 a b) * TCGen.eval a b TCGen.b = (c8400 a b) := tc_inv a b (p43333 a b)
theorem p43335 : (c3220 a b) * TCGen.eval a b TCGen.B = (c8401 a b) := rfl
theorem p43336 : (c8401 a b) * TCGen.eval a b TCGen.b = (c3220 a b) := tc_inv a b (p43335 a b)
theorem p43337 : (c8401 a b) * TCGen.eval a b TCGen.a = (c8402 a b) := rfl
theorem p43339 : (c8402 a b) * TCGen.eval a b TCGen.b = (c8403 a b) := rfl
theorem p43341 : (c8403 a b) * TCGen.eval a b TCGen.A = (c8404 a b) := rfl
theorem p43343 : (c8404 a b) * TCGen.eval a b TCGen.B = (c8405 a b) := rfl
theorem p43345 : (c8405 a b) * TCGen.eval a b TCGen.a = (c8406 a b) := rfl
theorem p43347 : (c8406 a b) * TCGen.eval a b TCGen.b = (c8407 a b) := rfl
theorem p43349 : (c8407 a b) * TCGen.eval a b TCGen.A = (c8408 a b) := rfl
theorem p43351 : (c8408 a b) * TCGen.eval a b TCGen.B = (c4328 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c407 a b)) (p1098 a b)) (p5673 a b)) (p10493 a b)) (p43335 a b)) (p43337 a b)) (p43339 a b)) (p43341 a b)) (p43343 a b)) (p43345 a b)) (p43347 a b)) (p43349 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c407 a b)) (p5693 a b)) (p19933 a b)) (p15140 a b)) (p14816 a b)) rfl
theorem p43353 : (c7448 a b) * TCGen.eval a b TCGen.B = (c8409 a b) := rfl
theorem p43354 : (c8409 a b) * TCGen.eval a b TCGen.b = (c7448 a b) := tc_inv a b (p43353 a b)
theorem p43355 : (c8409 a b) * TCGen.eval a b TCGen.B = (c8410 a b) := rfl
theorem p43356 : (c8410 a b) * TCGen.eval a b TCGen.b = (c8409 a b) := tc_inv a b (p43355 a b)
theorem p43357 : (c8410 a b) * TCGen.eval a b TCGen.a = (c8411 a b) := rfl
theorem p43358 : (c8411 a b) * TCGen.eval a b TCGen.A = (c8410 a b) := tc_inv a b (p43357 a b)
theorem p43359 : (c8411 a b) * TCGen.eval a b TCGen.B = (c8412 a b) := rfl
theorem p43360 : (c8412 a b) * TCGen.eval a b TCGen.b = (c8411 a b) := tc_inv a b (p43359 a b)
theorem p43361 : (c8412 a b) * TCGen.eval a b TCGen.B = (c3132 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c407 a b)) (p1098 a b)) (p1100 a b)) (p43236 a b)) (p5544 a b)) (p13991 a b)) (p32968 a b)) (p43353 a b)) (p43355 a b)) (p43357 a b)) (p43359 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c407 a b)) (p5693 a b)) (p5695 a b)) (p10408 a b)) (p1202 a b)) (p13671 a b)) rfl
theorem p43362 : (c3132 a b) * TCGen.eval a b TCGen.b = (c8412 a b) := tc_inv a b (p43361 a b)
theorem p43363 : (c1003 a b) * TCGen.eval a b TCGen.B = (c8413 a b) := rfl
theorem p43364 : (c8413 a b) * TCGen.eval a b TCGen.b = (c1003 a b) := tc_inv a b (p43363 a b)
theorem p43366 : (c8228 a b) * TCGen.eval a b TCGen.b = (c8414 a b) := rfl
theorem p43367 : (c8414 a b) * TCGen.eval a b TCGen.B = (c8228 a b) := tc_inv a b (p43366 a b)
theorem p43369 : (c443 a b) * TCGen.eval a b TCGen.a = (c8415 a b) := rfl
theorem p43370 : (c8415 a b) * TCGen.eval a b TCGen.A = (c443 a b) := tc_inv a b (p43369 a b)
theorem p43371 : (c8415 a b) * TCGen.eval a b TCGen.a = (c3870 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c408 a b)) (p13609 a b)) (p1199 a b)) (p5671 a b)) (p1184 a b)) (p1186 a b)) (p5688 a b)) (p43369 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c408 a b)) (p5673 a b)) (p10493 a b)) (p43283 a b)) (p43285 a b)) rfl
theorem p43372 : (c3870 a b) * TCGen.eval a b TCGen.A = (c8415 a b) := tc_inv a b (p43371 a b)
theorem p43373 : (c8230 a b) * TCGen.eval a b TCGen.a = (c8416 a b) := rfl
theorem p43374 : (c8416 a b) * TCGen.eval a b TCGen.A = (c8230 a b) := tc_inv a b (p43373 a b)
theorem p43375 : (c8416 a b) * TCGen.eval a b TCGen.b = (c8417 a b) := rfl
theorem p43376 : (c8417 a b) * TCGen.eval a b TCGen.B = (c8416 a b) := tc_inv a b (p43375 a b)
theorem p43377 : (c8417 a b) * TCGen.eval a b TCGen.b = (c1901 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c408 a b)) (p13609 a b)) (p5677 a b)) (p3399 a b)) (p3354 a b)) (p3356 a b)) (p42115 a b)) (p43373 a b)) (p43375 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c408 a b)) (p1100 a b)) (p43236 a b)) (p43248 a b)) rfl
theorem p43378 : (c1901 a b) * TCGen.eval a b TCGen.B = (c8417 a b) := tc_inv a b (p43377 a b)
theorem p43379 : (c8233 a b) * TCGen.eval a b TCGen.a = (c8418 a b) := rfl
theorem p43381 : (c8418 a b) * TCGen.eval a b TCGen.B = (c4063 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c408 a b)) (p13609 a b)) (p3116 a b)) (p3352 a b)) (p3354 a b)) (p17596 a b)) (p42123 a b)) (p43379 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c408 a b)) (p5673 a b)) (p5543 a b)) (p43248 a b)) (p13855 a b)) rfl
theorem p43382 : (c4063 a b) * TCGen.eval a b TCGen.b = (c8418 a b) := tc_inv a b (p43381 a b)
theorem p43383 : (c1002 a b) * TCGen.eval a b TCGen.a = (c8419 a b) := rfl
theorem p43384 : (c8419 a b) * TCGen.eval a b TCGen.A = (c1002 a b) := tc_inv a b (p43383 a b)
theorem p43385 : (c8419 a b) * TCGen.eval a b TCGen.a = (c8420 a b) := rfl
theorem p43386 : (c8420 a b) * TCGen.eval a b TCGen.A = (c8419 a b) := tc_inv a b (p43385 a b)
theorem p43387 : (c8420 a b) * TCGen.eval a b TCGen.B = (c8421 a b) := rfl
theorem p43388 : (c8421 a b) * TCGen.eval a b TCGen.b = (c8420 a b) := tc_inv a b (p43387 a b)
theorem p43389 : (c8421 a b) * TCGen.eval a b TCGen.a = (c3865 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c408 a b)) (p13609 a b)) (p1199 a b)) (p1096 a b)) (p1200 a b)) (p1204 a b)) (p1244 a b)) (p13661 a b)) (p2998 a b)) (p2996 a b)) (p43383 a b)) (p43385 a b)) (p43387 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c408 a b)) (p5673 a b)) (p10493 a b)) (p43283 a b)) rfl
theorem p43390 : (c3865 a b) * TCGen.eval a b TCGen.A = (c8421 a b) := tc_inv a b (p43389 a b)
theorem p43391 : (c4219 a b) * TCGen.eval a b TCGen.a = (c8422 a b) := rfl
theorem p43392 : (c8422 a b) * TCGen.eval a b TCGen.A = (c4219 a b) := tc_inv a b (p43391 a b)
theorem p43393 : (c8422 a b) * TCGen.eval a b TCGen.B = (c8423 a b) := rfl
theorem p43394 : (c8423 a b) * TCGen.eval a b TCGen.b = (c8422 a b) := tc_inv a b (p43393 a b)
theorem p43395 : (c8423 a b) * TCGen.eval a b TCGen.a = (c8401 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c408 a b)) (p13609 a b)) (p5677 a b)) (p17558 a b)) (p6932 a b)) (p6814 a b)) (p541 a b)) (p6850 a b)) (p6858 a b)) (p26885 a b)) (p14439 a b)) (p43391 a b)) (p43393 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c408 a b)) (p5673 a b)) (p10493 a b)) (p43335 a b)) rfl
theorem p43396 : (c8401 a b) * TCGen.eval a b TCGen.A = (c8423 a b) := tc_inv a b (p43395 a b)
theorem p43397 : (c5035 a b) * TCGen.eval a b TCGen.b = (c8424 a b) := rfl
theorem p43398 : (c8424 a b) * TCGen.eval a b TCGen.B = (c5035 a b) := tc_inv a b (p43397 a b)
theorem p43399 : (c8424 a b) * TCGen.eval a b TCGen.A = (c8425 a b) := rfl
theorem p43400 : (c8425 a b) * TCGen.eval a b TCGen.a = (c8424 a b) := tc_inv a b (p43399 a b)
theorem p43401 : (c8425 a b) * TCGen.eval a b TCGen.b = (c8426 a b) := rfl
theorem p43402 : (c8426 a b) * TCGen.eval a b TCGen.B = (c8425 a b) := tc_inv a b (p43401 a b)
theorem p43403 : (c8426 a b) * TCGen.eval a b TCGen.a = (c8427 a b) := rfl
theorem p43404 : (c8427 a b) * TCGen.eval a b TCGen.A = (c8426 a b) := tc_inv a b (p43403 a b)
theorem p43405 : (c8427 a b) * TCGen.eval a b TCGen.b = (c3708 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c408 a b)) (p13609 a b)) (p5677 a b)) (p17565 a b)) (p36897 a b)) (p41330 a b)) (p43397 a b)) (p43399 a b)) (p43401 a b)) (p43403 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c408 a b)) (p1100 a b)) (p1102 a b)) (p8285 a b)) (p12446 a b)) (p12442 a b)) (p12288 a b)) rfl
theorem p43406 : (c3708 a b) * TCGen.eval a b TCGen.B = (c8427 a b) := tc_inv a b (p43405 a b)
theorem p43407 : (c8187 a b) * TCGen.eval a b TCGen.b = (c8428 a b) := rfl
theorem p43408 : (c8428 a b) * TCGen.eval a b TCGen.B = (c8187 a b) := tc_inv a b (p43407 a b)
theorem p43409 : (c8428 a b) * TCGen.eval a b TCGen.A = (c8429 a b) := rfl
theorem p43410 : (c8429 a b) * TCGen.eval a b TCGen.a = (c8428 a b) := tc_inv a b (p43409 a b)
theorem p43411 : (c8429 a b) * TCGen.eval a b TCGen.B = (c8430 a b) := rfl
theorem p43412 : (c8430 a b) * TCGen.eval a b TCGen.b = (c8429 a b) := tc_inv a b (p43411 a b)
theorem p43413 : (c8430 a b) * TCGen.eval a b TCGen.a = (c8431 a b) := rfl
theorem p43414 : (c8431 a b) * TCGen.eval a b TCGen.A = (c8430 a b) := tc_inv a b (p43413 a b)
theorem p43415 : (c8431 a b) * TCGen.eval a b TCGen.b = (c8432 a b) := rfl
theorem p43416 : (c8432 a b) * TCGen.eval a b TCGen.B = (c8431 a b) := tc_inv a b (p43415 a b)
theorem p43417 : (c8432 a b) * TCGen.eval a b TCGen.A = (c8433 a b) := rfl
theorem p43418 : (c8433 a b) * TCGen.eval a b TCGen.a = (c8432 a b) := tc_inv a b (p43417 a b)
theorem p43419 : (c8433 a b) * TCGen.eval a b TCGen.B = (c8434 a b) := rfl
theorem p43420 : (c8434 a b) * TCGen.eval a b TCGen.b = (c8433 a b) := tc_inv a b (p43419 a b)
theorem p43421 : (c8434 a b) * TCGen.eval a b TCGen.a = (c7448 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c408 a b)) (p13609 a b)) (p5677 a b)) (p17565 a b)) (p17567 a b)) (p41826 a b)) (p43407 a b)) (p43409 a b)) (p43411 a b)) (p43413 a b)) (p43415 a b)) (p43417 a b)) (p43419 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c408 a b)) (p5673 a b)) (p13991 a b)) (p32968 a b)) rfl
theorem p43422 : (c7448 a b) * TCGen.eval a b TCGen.A = (c8434 a b) := tc_inv a b (p43421 a b)
theorem p43423 : (c4523 a b) * TCGen.eval a b TCGen.b = (c3220 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c408 a b)) (p13609 a b)) (p5677 a b)) (p3399 a b)) (p3353 a b)) (p3063 a b)) (p3065 a b)) (p42004 a b)) (p42411 a b)) (p42030 a b)) (p42513 a b)) (p15432 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c408 a b)) (p1100 a b)) (p43236 a b)) (p5544 a b)) (p10493 a b)) rfl
theorem p43424 : (c4523 a b) = (c8401 a b) := tc_col_i a b (p43423 a b) (p43335 a b) rfl
theorem p43425 : (c8401 a b) = (c4523 a b) := tc_sym (p43424 a b)
theorem p43426 : (c4523 a b) = (c8401 a b) := tc_sym (p43425 a b)
theorem p43427 : (c4523 a b) * TCGen.eval a b TCGen.a = (c8402 a b) := tc_cong a b (p43426 a b) (p43337 a b) rfl
theorem p43428 : (c8402 a b) * TCGen.eval a b TCGen.A = (c4523 a b) := tc_inv a b (p43427 a b)
theorem p43429 : (c4523 a b) = (c8401 a b) := tc_sym (p43425 a b)
theorem p43430 : (c4522 a b) = (c8423 a b) := tc_col a b (p43429 a b) (p15430 a b) (p43396 a b)
theorem p43431 : (c8423 a b) = (c4522 a b) := tc_sym (p43430 a b)
theorem p43432 : (c4523 a b) = (c8401 a b) := tc_sym (p43425 a b)
theorem p43433 : (c4523 a b) * TCGen.eval a b TCGen.b = (c3220 a b) := tc_cong a b (p43432 a b) (p43336 a b) rfl
theorem p43434 : (c3220 a b) * TCGen.eval a b TCGen.B = (c4523 a b) := tc_inv a b (p43433 a b)
theorem p43435 : (c4522 a b) = (c8423 a b) := tc_sym (p43431 a b)
theorem p43436 : (c4522 a b) * TCGen.eval a b TCGen.b = (c8422 a b) := tc_cong a b (p43435 a b) (p43394 a b) rfl
theorem p43437 : (c8422 a b) * TCGen.eval a b TCGen.B = (c4522 a b) := tc_inv a b (p43436 a b)
theorem p43438 : (c2535 a b) * TCGen.eval a b TCGen.a = (c8417 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c409 a b)) (p1102 a b)) (p7449 a b)) (p13624 a b)) (p13626 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c409 a b)) (p43236 a b)) (p43248 a b)) (p43378 a b)) rfl
theorem p43439 : (c8417 a b) * TCGen.eval a b TCGen.A = (c2535 a b) := tc_inv a b (p43438 a b)
theorem p43440 : (c2124 a b) * TCGen.eval a b TCGen.a = (c4524 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c409 a b)) (p1102 a b)) (p7449 a b)) (p7123 a b)) (p7125 a b)) (p42173 a b)) (p6698 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c409 a b)) (p43236 a b)) (p5544 a b)) (p10493 a b)) (p43434 a b)) (p15431 a b)) rfl
theorem p43441 : (c4524 a b) * TCGen.eval a b TCGen.A = (c2124 a b) := tc_inv a b (p43440 a b)
theorem p43442 : (c2250 a b) * TCGen.eval a b TCGen.B = (c2124 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c409 a b)) (p1102 a b)) (p8285 a b)) (p7607 a b)) (p7125 a b)) (p7127 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c409 a b)) (p1101 a b)) (p5673 a b)) (p10493 a b)) (p10495 a b)) (p42513 a b)) (p43441 a b)) rfl
theorem p43443 : (c2250 a b) = (c4391 a b) := tc_col_i a b (p43442 a b) (p38808 a b) rfl
theorem p43444 : (c4391 a b) = (c2250 a b) := tc_sym (p43443 a b)
theorem p43445 : (c2250 a b) = (c4391 a b) := tc_sym (p43444 a b)
theorem p43446 : (c2251 a b) = (c4373 a b) := tc_col a b (p43445 a b) (p7129 a b) (p15022 a b)
theorem p43447 : (c4373 a b) = (c2251 a b) := tc_sym (p43446 a b)
theorem p43448 : (c2250 a b) = (c4391 a b) := tc_sym (p43444 a b)
theorem p43449 : (c2250 a b) * TCGen.eval a b TCGen.B = (c2124 a b) := tc_cong a b (p43448 a b) (p38809 a b) rfl
theorem p43450 : (c2124 a b) * TCGen.eval a b TCGen.b = (c2250 a b) := tc_inv a b (p43449 a b)
theorem p43451 : (c2251 a b) = (c4373 a b) := tc_sym (p43447 a b)
theorem p43452 : (c2252 a b) = (c4292 a b) := tc_col a b (p43451 a b) (p7131 a b) (p14923 a b)
theorem p43453 : (c4292 a b) = (c2252 a b) := tc_sym (p43452 a b)
theorem p43454 : (c2251 a b) = (c4373 a b) := tc_sym (p43447 a b)
theorem p43455 : (c3899 a b) = (c4372 a b) := tc_col a b (p43454 a b) (p42182 a b) (p14922 a b)
theorem p43456 : (c4372 a b) = (c3899 a b) := tc_sym (p43455 a b)
theorem p43457 : (c2252 a b) = (c4292 a b) := tc_sym (p43453 a b)
theorem p43458 : (c2151 a b) = (c4293 a b) := tc_col a b (p43457 a b) (p8038 a b) (p14709 a b)
theorem p43459 : (c4293 a b) = (c2151 a b) := tc_sym (p43458 a b)
theorem p43460 : (c2252 a b) = (c4292 a b) := tc_sym (p43453 a b)
theorem p43461 : (c2252 a b) * TCGen.eval a b TCGen.A = (c4353 a b) := tc_cong a b (p43460 a b) (p14878 a b) rfl
theorem p43462 : (c4353 a b) * TCGen.eval a b TCGen.a = (c2252 a b) := tc_inv a b (p43461 a b)
theorem p43463 : (c2252 a b) = (c4292 a b) := tc_sym (p43453 a b)
theorem p43464 : (c2252 a b) * TCGen.eval a b TCGen.b = (c3898 a b) := tc_cong a b (p43463 a b) (p19712 a b) rfl
theorem p43465 : (c3898 a b) * TCGen.eval a b TCGen.B = (c2252 a b) := tc_inv a b (p43464 a b)
theorem p43466 : (c3899 a b) = (c4372 a b) := tc_sym (p43456 a b)
theorem p43467 : (c4268 a b) = (c4371 a b) := tc_col a b (p43466 a b) (p19717 a b) (p14920 a b)
theorem p43468 : (c4371 a b) = (c4268 a b) := tc_sym (p43467 a b)
theorem p43469 : (c2151 a b) = (c4293 a b) := tc_sym (p43459 a b)
theorem p43470 : (c2121 a b) = (c4294 a b) := tc_col a b (p43469 a b) (p6758 a b) (p14711 a b)
theorem p43471 : (c4294 a b) = (c2121 a b) := tc_sym (p43470 a b)
theorem p43472 : (c4268 a b) = (c4371 a b) := tc_sym (p43468 a b)
theorem p43473 : (c4379 a b) = (c4370 a b) := tc_col a b (p43472 a b) (p14938 a b) (p14918 a b)
theorem p43474 : (c4370 a b) = (c4379 a b) := tc_sym (p43473 a b)
theorem p43475 : (c4379 a b) = (c4370 a b) := tc_sym (p43474 a b)
theorem p43476 : (c2121 a b) = (c4294 a b) := tc_sym (p43471 a b)
theorem p43477 : (c4722 a b) = (c4295 a b) := tc_col a b (p43476 a b) (p25200 a b) (p14713 a b)
theorem p43478 : (c4295 a b) = (c4722 a b) := tc_sym (p43477 a b)
theorem p43479 : (c4722 a b) = (c4295 a b) := tc_sym (p43478 a b)
theorem p43480 : (c4370 a b) = (c4379 a b) := tc_sym (p43475 a b)
theorem p43481 : (c4370 a b) * TCGen.eval a b TCGen.b = (c4268 a b) := tc_cong a b (p43480 a b) (p14939 a b) rfl
theorem p43482 : (c4268 a b) * TCGen.eval a b TCGen.B = (c4370 a b) := tc_inv a b (p43481 a b)
theorem p43483 : (c4295 a b) = (c4722 a b) := tc_sym (p43479 a b)
theorem p43484 : (c4295 a b) * TCGen.eval a b TCGen.a = (c2121 a b) := tc_cong a b (p43483 a b) (p25199 a b) rfl
theorem p43485 : (c2121 a b) * TCGen.eval a b TCGen.A = (c4295 a b) := tc_inv a b (p43484 a b)
theorem p43486 : (c4295 a b) = (c4722 a b) := tc_sym (p43479 a b)
theorem p43487 : (c4295 a b) * TCGen.eval a b TCGen.A = (c6102 a b) := tc_cong a b (p43486 a b) (p36369 a b) rfl
theorem p43488 : (c6102 a b) * TCGen.eval a b TCGen.a = (c4295 a b) := tc_inv a b (p43487 a b)
theorem p43489 : (c4295 a b) = (c4722 a b) := tc_sym (p43479 a b)
theorem p43490 : (c4295 a b) * TCGen.eval a b TCGen.b = (c1264 a b) := tc_cong a b (p43489 a b) (p22812 a b) rfl
theorem p43491 : (c1264 a b) * TCGen.eval a b TCGen.B = (c4295 a b) := tc_inv a b (p43490 a b)
theorem p43492 : (c4295 a b) = (c4722 a b) := tc_sym (p43479 a b)
theorem p43493 : (c4296 a b) = (c1543 a b) := tc_col a b (p43492 a b) (p14715 a b) (p19190 a b)
theorem p43494 : (c1543 a b) = (c4296 a b) := tc_sym (p43493 a b)
theorem p43495 : (c4296 a b) = (c1543 a b) := tc_sym (p43494 a b)
theorem p43496 : (c1543 a b) = (c4296 a b) := tc_sym (p43495 a b)
theorem p43497 : (c4226 a b) = (c4297 a b) := tc_col a b (p43496 a b) (p35876 a b) (p14717 a b)
theorem p43498 : (c4297 a b) = (c4226 a b) := tc_sym (p43497 a b)
theorem p43499 : (c1543 a b) = (c4296 a b) := tc_sym (p43495 a b)
theorem p43500 : (c1543 a b) * TCGen.eval a b TCGen.b = (c4295 a b) := tc_cong a b (p43499 a b) (p14716 a b) rfl
theorem p43501 : (c4295 a b) * TCGen.eval a b TCGen.B = (c1543 a b) := tc_inv a b (p43500 a b)
theorem p43502 : (c4226 a b) = (c4297 a b) := tc_sym (p43498 a b)
theorem p43503 : (c4365 a b) = (c4298 a b) := tc_col a b (p43502 a b) (p39641 a b) (p14719 a b)
theorem p43504 : (c4298 a b) = (c4365 a b) := tc_sym (p43503 a b)
theorem p43505 : (c4365 a b) = (c4298 a b) := tc_sym (p43504 a b)
theorem p43506 : (c4298 a b) = (c4365 a b) := tc_sym (p43505 a b)
theorem p43507 : (c4298 a b) * TCGen.eval a b TCGen.a = (c3351 a b) := tc_cong a b (p43506 a b) (p39644 a b) rfl
theorem p43508 : (c3351 a b) * TCGen.eval a b TCGen.A = (c4298 a b) := tc_inv a b (p43507 a b)
theorem p43509 : (c4298 a b) = (c4365 a b) := tc_sym (p43505 a b)
theorem p43510 : (c4299 a b) = (c5484 a b) := tc_col a b (p43509 a b) (p14721 a b) (p39633 a b)
theorem p43511 : (c5484 a b) = (c4299 a b) := tc_sym (p43510 a b)
theorem p43512 : (c4298 a b) = (c4365 a b) := tc_sym (p43505 a b)
theorem p43513 : (c4298 a b) * TCGen.eval a b TCGen.b = (c4791 a b) := tc_cong a b (p43512 a b) (p39657 a b) rfl
theorem p43514 : (c4791 a b) * TCGen.eval a b TCGen.B = (c4298 a b) := tc_inv a b (p43513 a b)
theorem p43515 : (c4298 a b) = (c4365 a b) := tc_sym (p43505 a b)
theorem p43516 : (c4298 a b) * TCGen.eval a b TCGen.B = (c4226 a b) := tc_cong a b (p43515 a b) (p39640 a b) rfl
theorem p43517 : (c4226 a b) * TCGen.eval a b TCGen.b = (c4298 a b) := tc_inv a b (p43516 a b)
theorem p43518 : (c4299 a b) = (c5484 a b) := tc_sym (p43511 a b)
theorem p43519 : (c4299 a b) * TCGen.eval a b TCGen.A = (c3350 a b) := tc_cong a b (p43518 a b) (p23326 a b) rfl
theorem p43520 : (c3350 a b) * TCGen.eval a b TCGen.a = (c4299 a b) := tc_inv a b (p43519 a b)
theorem p43521 : (c4299 a b) = (c5484 a b) := tc_sym (p43511 a b)
theorem p43522 : (c4299 a b) * TCGen.eval a b TCGen.b = (c4567 a b) := tc_cong a b (p43521 a b) (p21304 a b) rfl
theorem p43523 : (c4567 a b) * TCGen.eval a b TCGen.B = (c4299 a b) := tc_inv a b (p43522 a b)
theorem p43524 : (c4120 a b) * TCGen.eval a b TCGen.a = (c4107 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c409 a b)) (p1102 a b)) (p1104 a b)) (p1337 a b)) (p1393 a b)) (p1397 a b)) (p1680 a b)) (p20899 a b)) (p14010 a b)) (p14037 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c409 a b)) (p43236 a b)) (p43248 a b)) (p43257 a b)) (p5548 a b)) (p43244 a b)) (p14005 a b)) rfl
theorem p43525 : (c4107 a b) * TCGen.eval a b TCGen.A = (c4120 a b) := tc_inv a b (p43524 a b)
theorem p43526 : (c6891 a b) * TCGen.eval a b TCGen.a = (c8435 a b) := rfl
theorem p43527 : (c8435 a b) * TCGen.eval a b TCGen.A = (c6891 a b) := tc_inv a b (p43526 a b)
theorem p43528 : (c8435 a b) * TCGen.eval a b TCGen.b = (c8436 a b) := rfl
theorem p43529 : (c8436 a b) * TCGen.eval a b TCGen.B = (c8435 a b) := tc_inv a b (p43528 a b)
theorem p43530 : (c8436 a b) * TCGen.eval a b TCGen.a = (c8437 a b) := rfl
theorem p43531 : (c8437 a b) * TCGen.eval a b TCGen.A = (c8436 a b) := tc_inv a b (p43530 a b)
theorem p43532 : (c8437 a b) * TCGen.eval a b TCGen.B = (c8368 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c409 a b)) (p1102 a b)) (p7449 a b)) (p13624 a b)) (p28044 a b)) (p43526 a b)) (p43528 a b)) (p43530 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c409 a b)) (p1101 a b)) (p1099 a b)) (p1200 a b)) (p1202 a b)) (p13671 a b)) (p13667 a b)) (p42965 a b)) (p42967 a b)) rfl
theorem p43533 : (c8368 a b) * TCGen.eval a b TCGen.b = (c8437 a b) := tc_inv a b (p43532 a b)
theorem p43534 : (c994 a b) * TCGen.eval a b TCGen.A = (c8438 a b) := rfl
theorem p43535 : (c8438 a b) * TCGen.eval a b TCGen.a = (c994 a b) := tc_inv a b (p43534 a b)
theorem p43536 : (c8438 a b) * TCGen.eval a b TCGen.b = (c4107 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c409 a b)) (p1102 a b)) (p7449 a b)) (p7122 a b)) (p7120 a b)) (p1379 a b)) (p7368 a b)) (p21630 a b)) (p3032 a b)) (p2973 a b)) (p2975 a b)) (p43534 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c409 a b)) (p43236 a b)) (p5545 a b)) (p43244 a b)) (p14005 a b)) rfl
theorem p43537 : (c4107 a b) * TCGen.eval a b TCGen.B = (c8438 a b) := tc_inv a b (p43536 a b)
theorem p43538 : (c6891 a b) * TCGen.eval a b TCGen.B = (c8439 a b) := rfl
theorem p43539 : (c8439 a b) * TCGen.eval a b TCGen.b = (c6891 a b) := tc_inv a b (p43538 a b)
theorem p43540 : (c8439 a b) * TCGen.eval a b TCGen.B = (c8440 a b) := rfl
theorem p43541 : (c8440 a b) * TCGen.eval a b TCGen.b = (c8439 a b) := tc_inv a b (p43540 a b)
theorem p43542 : (c8440 a b) * TCGen.eval a b TCGen.a = (c8441 a b) := rfl
theorem p43543 : (c8441 a b) * TCGen.eval a b TCGen.A = (c8440 a b) := tc_inv a b (p43542 a b)
theorem p43544 : (c8441 a b) * TCGen.eval a b TCGen.B = (c8418 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c409 a b)) (p1102 a b)) (p8285 a b)) (p7607 a b)) (p7124 a b)) (p13624 a b)) (p28044 a b)) (p43538 a b)) (p43540 a b)) (p43542 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c409 a b)) (p1101 a b)) (p5673 a b)) (p5543 a b)) (p43248 a b)) (p13855 a b)) (p43382 a b)) rfl
theorem p43545 : (c8418 a b) * TCGen.eval a b TCGen.b = (c8441 a b) := tc_inv a b (p43544 a b)
theorem p43546 : (c8417 a b) * TCGen.eval a b TCGen.a = (c8442 a b) := rfl
theorem p43547 : (c8442 a b) * TCGen.eval a b TCGen.A = (c8417 a b) := tc_inv a b (p43546 a b)
theorem p43549 : (c2535 a b) * TCGen.eval a b TCGen.b = (c8443 a b) := rfl
theorem p43550 : (c8443 a b) * TCGen.eval a b TCGen.B = (c2535 a b) := tc_inv a b (p43549 a b)
theorem p43552 : (c578 a b) * TCGen.eval a b TCGen.b = (c8444 a b) := rfl
theorem p43553 : (c8444 a b) * TCGen.eval a b TCGen.B = (c578 a b) := tc_inv a b (p43552 a b)
theorem p43554 : (c8444 a b) * TCGen.eval a b TCGen.a = (c4603 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c410 a b)) (p1104 a b)) (p1337 a b)) (p1393 a b)) (p1397 a b)) (p1680 a b)) (p43552 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c410 a b)) (p8285 a b)) (p12446 a b)) (p12443 a b)) (p39132 a b)) (p15737 a b)) rfl
theorem p43555 : (c4603 a b) * TCGen.eval a b TCGen.A = (c8444 a b) := tc_inv a b (p43554 a b)
theorem p43556 : (c3730 a b) * TCGen.eval a b TCGen.B = (c8445 a b) := rfl
theorem p43557 : (c8445 a b) * TCGen.eval a b TCGen.b = (c3730 a b) := tc_inv a b (p43556 a b)
theorem p43558 : (c8445 a b) * TCGen.eval a b TCGen.a = (c8288 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c410 a b)) (p1104 a b)) (p1337 a b)) (p8306 a b)) (p8308 a b)) (p12350 a b)) (p43556 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c410 a b)) (p7449 a b)) (p7122 a b)) (p7337 a b)) (p41217 a b)) (p42432 a b)) rfl
theorem p43559 : (c8288 a b) * TCGen.eval a b TCGen.A = (c8445 a b) := tc_inv a b (p43558 a b)
theorem p43560 : (c8442 a b) * TCGen.eval a b TCGen.a = (c2536 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c410 a b)) (p1104 a b)) (p1337 a b)) (p13570 a b)) (p43236 a b)) (p5545 a b)) (p5547 a b)) (p43250 a b)) (p43378 a b)) (p43546 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c410 a b)) (p7449 a b)) (p7122 a b)) (p7337 a b)) (p7527 a b)) (p13626 a b)) (p8328 a b)) rfl
theorem p43561 : (c2536 a b) * TCGen.eval a b TCGen.A = (c8442 a b) := tc_inv a b (p43560 a b)
theorem p43562 : (c4093 a b) * TCGen.eval a b TCGen.a = (c8446 a b) := rfl
theorem p43563 : (c8446 a b) * TCGen.eval a b TCGen.A = (c4093 a b) := tc_inv a b (p43562 a b)
theorem p43564 : (c8446 a b) * TCGen.eval a b TCGen.b = (c8447 a b) := rfl
theorem p43566 : (c8447 a b) * TCGen.eval a b TCGen.b = (c8448 a b) := rfl
theorem p43568 : (c8448 a b) * TCGen.eval a b TCGen.a = (c8449 a b) := rfl
theorem p43569 : (c8449 a b) * TCGen.eval a b TCGen.A = (c8448 a b) := tc_inv a b (p43568 a b)
theorem p43570 : (c8449 a b) * TCGen.eval a b TCGen.a = (c8450 a b) := rfl
theorem p43571 : (c8450 a b) * TCGen.eval a b TCGen.A = (c8449 a b) := tc_inv a b (p43570 a b)
theorem p43572 : (c8450 a b) * TCGen.eval a b TCGen.b = (c8451 a b) := rfl
theorem p43573 : (c8451 a b) * TCGen.eval a b TCGen.B = (c8450 a b) := tc_inv a b (p43572 a b)
theorem p43574 : (c8451 a b) * TCGen.eval a b TCGen.b = (c8452 a b) := rfl
theorem p43575 : (c8452 a b) * TCGen.eval a b TCGen.B = (c8451 a b) := tc_inv a b (p43574 a b)
theorem p43576 : (c8452 a b) * TCGen.eval a b TCGen.a = (c3851 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c410 a b)) (p1104 a b)) (p1337 a b)) (p1393 a b)) (p13952 a b)) (p13967 a b)) (p43562 a b)) (p43564 a b)) (p43566 a b)) (p43568 a b)) (p43570 a b)) (p43572 a b)) (p43574 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c410 a b)) (p8285 a b)) (p7607 a b)) (p12744 a b)) rfl
theorem p43577 : (c3851 a b) * TCGen.eval a b TCGen.A = (c8452 a b) := tc_inv a b (p43576 a b)
theorem p43578 : (c8446 a b) * TCGen.eval a b TCGen.B = (c8453 a b) := rfl
theorem p43580 : (c8453 a b) * TCGen.eval a b TCGen.B = (c8454 a b) := rfl
theorem p43581 : (c8454 a b) * TCGen.eval a b TCGen.b = (c8453 a b) := tc_inv a b (p43580 a b)
theorem p43582 : (c8454 a b) * TCGen.eval a b TCGen.a = (c8455 a b) := rfl
theorem p43584 : (c8455 a b) * TCGen.eval a b TCGen.a = (c8456 a b) := rfl
theorem p43586 : (c8456 a b) * TCGen.eval a b TCGen.B = (c8457 a b) := rfl
theorem p43587 : (c8457 a b) * TCGen.eval a b TCGen.b = (c8456 a b) := tc_inv a b (p43586 a b)
theorem p43588 : (c8457 a b) * TCGen.eval a b TCGen.B = (c8452 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c410 a b)) (p1104 a b)) (p1337 a b)) (p8306 a b)) (p8364 a b)) (p13967 a b)) (p43562 a b)) (p43578 a b)) (p43580 a b)) (p43582 a b)) (p43584 a b)) (p43586 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c410 a b)) (p7449 a b)) (p7123 a b)) (p12744 a b)) (p43577 a b)) rfl
theorem p43589 : (c8452 a b) * TCGen.eval a b TCGen.b = (c8457 a b) := tc_inv a b (p43588 a b)
theorem p43590 : (c3846 a b) * TCGen.eval a b TCGen.a = (c6293 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c410 a b)) (p1104 a b)) (p8271 a b)) (p8260 a b)) (p8296 a b)) (p12296 a b)) (p12691 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c410 a b)) (p7449 a b)) (p7122 a b)) (p38675 a b)) (p3386 a b)) (p35948 a b)) (p15239 a b)) (p38948 a b)) (p27676 a b)) (p27294 a b)) rfl
theorem p43591 : (c3846 a b) = (c6782 a b) := tc_col_i a b (p43590 a b) (p27329 a b) rfl
theorem p43592 : (c6782 a b) = (c3846 a b) := tc_sym (p43591 a b)
theorem p43593 : (c3846 a b) = (c6782 a b) := tc_sym (p43592 a b)
theorem p43594 : (c3846 a b) * TCGen.eval a b TCGen.a = (c6293 a b) := tc_cong a b (p43593 a b) (p27328 a b) rfl
theorem p43595 : (c6293 a b) * TCGen.eval a b TCGen.A = (c3846 a b) := tc_inv a b (p43594 a b)
theorem p43596 : (c3846 a b) = (c6782 a b) := tc_sym (p43592 a b)
theorem p43597 : (c6247 a b) = (c6827 a b) := tc_col a b (p43596 a b) (p40911 a b) (p27450 a b)
theorem p43598 : (c6827 a b) = (c6247 a b) := tc_sym (p43597 a b)
theorem p43599 : (c3846 a b) = (c6782 a b) := tc_sym (p43592 a b)
theorem p43600 : (c2361 a b) = (c6785 a b) := tc_col a b (p43599 a b) (p12693 a b) (p27337 a b)
theorem p43601 : (c6785 a b) = (c2361 a b) := tc_sym (p43600 a b)
theorem p43602 : (c3846 a b) = (c6782 a b) := tc_sym (p43592 a b)
theorem p43603 : (c3711 a b) = (c3855 a b) := tc_col a b (p43602 a b) (p12692 a b) (p40918 a b)
theorem p43604 : (c3855 a b) = (c3711 a b) := tc_sym (p43603 a b)
theorem p43605 : (c6247 a b) = (c6827 a b) := tc_sym (p43598 a b)
theorem p43606 : (c5683 a b) = (c6826 a b) := tc_col a b (p43605 a b) (p24971 a b) (p27448 a b)
theorem p43607 : (c6826 a b) = (c5683 a b) := tc_sym (p43606 a b)
theorem p43608 : (c2361 a b) = (c6785 a b) := tc_sym (p43601 a b)
theorem p43609 : (c2360 a b) = (c6819 a b) := tc_col a b (p43608 a b) (p7585 a b) (p27424 a b)
theorem p43610 : (c6819 a b) = (c2360 a b) := tc_sym (p43609 a b)
theorem p43611 : (c2361 a b) = (c6785 a b) := tc_sym (p43601 a b)
theorem p43612 : (c2362 a b) = (c3854 a b) := tc_col a b (p43611 a b) (p7586 a b) (p40947 a b)
theorem p43613 : (c3854 a b) = (c2362 a b) := tc_sym (p43612 a b)
theorem p43614 : (c3711 a b) = (c3855 a b) := tc_sym (p43604 a b)
theorem p43615 : (c3712 a b) = (c3825 a b) := tc_col a b (p43614 a b) (p12298 a b) (p12755 a b)
theorem p43616 : (c3825 a b) = (c3712 a b) := tc_sym (p43615 a b)
theorem p43617 : (c5683 a b) = (c6826 a b) := tc_sym (p43607 a b)
theorem p43618 : (c5604 a b) = (c6825 a b) := tc_col a b (p43617 a b) (p22699 a b) (p27446 a b)
theorem p43619 : (c6825 a b) = (c5604 a b) := tc_sym (p43618 a b)
theorem p43620 : (c2360 a b) = (c6819 a b) := tc_sym (p43610 a b)
theorem p43621 : (c2360 a b) * TCGen.eval a b TCGen.A = (c6818 a b) := tc_cong a b (p43620 a b) (p27422 a b) rfl
theorem p43622 : (c6818 a b) * TCGen.eval a b TCGen.a = (c2360 a b) := tc_inv a b (p43621 a b)
theorem p43623 : (c2360 a b) = (c6819 a b) := tc_sym (p43610 a b)
theorem p43624 : (c2359 a b) = (c7056 a b) := tc_col a b (p43623 a b) (p7583 a b) (p28180 a b)
theorem p43625 : (c7056 a b) = (c2359 a b) := tc_sym (p43624 a b)
theorem p43626 : (c2362 a b) = (c3854 a b) := tc_sym (p43613 a b)
theorem p43627 : (c3776 a b) = (c3853 a b) := tc_col a b (p43626 a b) (p12470 a b) (p12752 a b)
theorem p43628 : (c3853 a b) = (c3776 a b) := tc_sym (p43627 a b)
theorem p43629 : (c3712 a b) = (c3825 a b) := tc_sym (p43616 a b)
theorem p43630 : (c3158 a b) = (c3262 a b) := tc_col a b (p43629 a b) (p32448 a b) (p32366 a b)
theorem p43631 : (c3262 a b) = (c3158 a b) := tc_sym (p43630 a b)
theorem p43632 : (c3712 a b) = (c3825 a b) := tc_sym (p43616 a b)
theorem p43633 : (c3758 a b) = (c7400 a b) := tc_col a b (p43632 a b) (p12419 a b) (p32686 a b)
theorem p43634 : (c7400 a b) = (c3758 a b) := tc_sym (p43633 a b)
theorem p43635 : (c5604 a b) = (c6825 a b) := tc_sym (p43619 a b)
theorem p43636 : (c5682 a b) = (c6824 a b) := tc_col a b (p43635 a b) (p22701 a b) (p27444 a b)
theorem p43637 : (c6824 a b) = (c5682 a b) := tc_sym (p43636 a b)
theorem p43638 : (c2359 a b) = (c7056 a b) := tc_sym (p43625 a b)
theorem p43639 : (c2358 a b) = (c7057 a b) := tc_col a b (p43638 a b) (p7581 a b) (p28182 a b)
theorem p43640 : (c7057 a b) = (c2358 a b) := tc_sym (p43639 a b)
theorem p43641 : (c3776 a b) = (c3853 a b) := tc_sym (p43628 a b)
theorem p43642 : (c3776 a b) * TCGen.eval a b TCGen.A = (c3789 a b) := tc_cong a b (p43641 a b) (p12750 a b) rfl
theorem p43643 : (c3789 a b) * TCGen.eval a b TCGen.a = (c3776 a b) := tc_inv a b (p43642 a b)
theorem p43644 : (c3776 a b) = (c3853 a b) := tc_sym (p43628 a b)
theorem p43645 : (c7415 a b) = (c8331 a b) := tc_col a b (p43644 a b) (p32727 a b) (p42668 a b)
theorem p43646 : (c8331 a b) = (c7415 a b) := tc_sym (p43645 a b)
theorem p43647 : (c3158 a b) = (c3262 a b) := tc_sym (p43631 a b)
theorem p43648 : (c3158 a b) * TCGen.eval a b TCGen.a = (c2522 a b) := tc_cong a b (p43647 a b) (p32362 a b) rfl
theorem p43649 : (c2522 a b) * TCGen.eval a b TCGen.A = (c3158 a b) := tc_inv a b (p43648 a b)
theorem p43650 : (c3158 a b) = (c3262 a b) := tc_sym (p43631 a b)
theorem p43651 : (c3147 a b) = (c3263 a b) := tc_col a b (p43650 a b) (p10399 a b) (p10601 a b)
theorem p43652 : (c3263 a b) = (c3147 a b) := tc_sym (p43651 a b)
theorem p43653 : (c3158 a b) = (c3262 a b) := tc_sym (p43631 a b)
theorem p43654 : (c3149 a b) = (c3261 a b) := tc_col a b (p43653 a b) (p32450 a b) (p10600 a b)
theorem p43655 : (c3261 a b) = (c3149 a b) := tc_sym (p43654 a b)
theorem p43656 : (c3758 a b) = (c7400 a b) := tc_sym (p43634 a b)
theorem p43657 : (c3758 a b) * TCGen.eval a b TCGen.A = (c7399 a b) := tc_cong a b (p43656 a b) (p32684 a b) rfl
theorem p43658 : (c7399 a b) * TCGen.eval a b TCGen.a = (c3758 a b) := tc_inv a b (p43657 a b)
theorem p43659 : (c5682 a b) = (c6824 a b) := tc_sym (p43637 a b)
theorem p43660 : (c5682 a b) * TCGen.eval a b TCGen.A = (c5733 a b) := tc_cong a b (p43659 a b) (p38456 a b) rfl
theorem p43661 : (c5733 a b) * TCGen.eval a b TCGen.a = (c5682 a b) := tc_inv a b (p43660 a b)
theorem p43662 : (c2358 a b) = (c7057 a b) := tc_sym (p43640 a b)
theorem p43663 : (c2357 a b) = (c7058 a b) := tc_col a b (p43662 a b) (p7579 a b) (p28184 a b)
theorem p43664 : (c7058 a b) = (c2357 a b) := tc_sym (p43663 a b)
theorem p43665 : (c7415 a b) = (c8331 a b) := tc_sym (p43646 a b)
theorem p43666 : (c7414 a b) = (c6986 a b) := tc_col a b (p43665 a b) (p32725 a b) (p42670 a b)
theorem p43667 : (c6986 a b) = (c7414 a b) := tc_sym (p43666 a b)
theorem p43668 : (c7414 a b) = (c6986 a b) := tc_sym (p43667 a b)
theorem p43669 : (c3147 a b) = (c3263 a b) := tc_sym (p43652 a b)
theorem p43670 : (c3147 a b) * TCGen.eval a b TCGen.a = (c3186 a b) := tc_cong a b (p43669 a b) (p10603 a b) rfl
theorem p43671 : (c3186 a b) * TCGen.eval a b TCGen.A = (c3147 a b) := tc_inv a b (p43670 a b)
theorem p43672 : (c3147 a b) = (c3263 a b) := tc_sym (p43652 a b)
theorem p43673 : (c3146 a b) = (c3681 a b) := tc_col a b (p43672 a b) (p10274 a b) (p32350 a b)
theorem p43674 : (c3681 a b) = (c3146 a b) := tc_sym (p43673 a b)
theorem p43675 : (c3147 a b) = (c3263 a b) := tc_sym (p43652 a b)
theorem p43676 : (c3148 a b) = (c3268 a b) := tc_col a b (p43675 a b) (p10275 a b) (p10618 a b)
theorem p43677 : (c3268 a b) = (c3148 a b) := tc_sym (p43676 a b)
theorem p43678 : (c3149 a b) = (c3261 a b) := tc_sym (p43655 a b)
theorem p43679 : (c3150 a b) = (c3883 a b) := tc_col a b (p43678 a b) (p10279 a b) (p32374 a b)
theorem p43680 : (c3883 a b) = (c3150 a b) := tc_sym (p43679 a b)
theorem p43681 : (c3149 a b) = (c3261 a b) := tc_sym (p43655 a b)
theorem p43682 : (c3149 a b) * TCGen.eval a b TCGen.A = (c3260 a b) := tc_cong a b (p43681 a b) (p10598 a b) rfl
theorem p43683 : (c3260 a b) * TCGen.eval a b TCGen.a = (c3149 a b) := tc_inv a b (p43682 a b)
theorem p43684 : (c2357 a b) = (c7058 a b) := tc_sym (p43664 a b)
theorem p43685 : (c7012 a b) = (c7059 a b) := tc_col a b (p43684 a b) (p36070 a b) (p28186 a b)
theorem p43686 : (c7059 a b) = (c7012 a b) := tc_sym (p43685 a b)
theorem p43687 : (c6986 a b) = (c7414 a b) := tc_sym (p43668 a b)
theorem p43688 : (c6986 a b) * TCGen.eval a b TCGen.A = (c7415 a b) := tc_cong a b (p43687 a b) (p32724 a b) rfl
theorem p43689 : (c7415 a b) * TCGen.eval a b TCGen.a = (c6986 a b) := tc_inv a b (p43688 a b)
theorem p43690 : (c6986 a b) = (c7414 a b) := tc_sym (p43668 a b)
theorem p43691 : (c6985 a b) = (c7413 a b) := tc_col a b (p43690 a b) (p27926 a b) (p32723 a b)
theorem p43692 : (c7413 a b) = (c6985 a b) := tc_sym (p43691 a b)
theorem p43693 : (c3146 a b) = (c3681 a b) := tc_sym (p43674 a b)
theorem p43694 : (c3191 a b) = (c3680 a b) := tc_col a b (p43693 a b) (p10423 a b) (p12219 a b)
theorem p43695 : (c3680 a b) = (c3191 a b) := tc_sym (p43694 a b)
theorem p43696 : (c3148 a b) = (c3268 a b) := tc_sym (p43677 a b)
theorem p43697 : (c3148 a b) * TCGen.eval a b TCGen.a = (c4076 a b) := tc_cong a b (p43696 a b) (p32332 a b) rfl
theorem p43698 : (c4076 a b) * TCGen.eval a b TCGen.A = (c3148 a b) := tc_inv a b (p43697 a b)
theorem p43699 : (c3150 a b) = (c3883 a b) := tc_sym (p43680 a b)
theorem p43700 : (c7129 a b) = (c3882 a b) := tc_col a b (p43699 a b) (p32425 a b) (p12830 a b)
theorem p43701 : (c3882 a b) = (c7129 a b) := tc_sym (p43700 a b)
theorem p43702 : (c7129 a b) = (c3882 a b) := tc_sym (p43701 a b)
theorem p43703 : (c7012 a b) = (c7059 a b) := tc_sym (p43686 a b)
theorem p43704 : (c7012 a b) * TCGen.eval a b TCGen.b = (c7060 a b) := tc_cong a b (p43703 a b) (p28188 a b) rfl
theorem p43706 : (c6985 a b) = (c7413 a b) := tc_sym (p43692 a b)
theorem p43707 : (c6984 a b) = (c7412 a b) := tc_col a b (p43706 a b) (p27924 a b) (p32721 a b)
theorem p43708 : (c7412 a b) = (c6984 a b) := tc_sym (p43707 a b)
theorem p43709 : (c3191 a b) = (c3680 a b) := tc_sym (p43695 a b)
theorem p43710 : (c7212 a b) = (c3679 a b) := tc_col a b (p43709 a b) (p30980 a b) (p12217 a b)
theorem p43711 : (c3679 a b) = (c7212 a b) := tc_sym (p43710 a b)
theorem p43712 : (c7212 a b) = (c3679 a b) := tc_sym (p43711 a b)
theorem p43713 : (c3882 a b) = (c7129 a b) := tc_sym (p43702 a b)
theorem p43714 : (c3881 a b) = (c7128 a b) := tc_col a b (p43713 a b) (p12828 a b) (p29665 a b)
theorem p43715 : (c7128 a b) = (c3881 a b) := tc_sym (p43714 a b)
theorem p43716 : (c3882 a b) = (c7129 a b) := tc_sym (p43702 a b)
theorem p43717 : (c3882 a b) * TCGen.eval a b TCGen.b = (c3150 a b) := tc_cong a b (p43716 a b) (p32426 a b) rfl
theorem p43718 : (c3150 a b) * TCGen.eval a b TCGen.B = (c3882 a b) := tc_inv a b (p43717 a b)
theorem p43719 : (c6984 a b) = (c7412 a b) := tc_sym (p43708 a b)
theorem p43720 : (c6984 a b) * TCGen.eval a b TCGen.B = (c5315 a b) := tc_cong a b (p43719 a b) (p32719 a b) rfl
theorem p43722 : (c3679 a b) = (c7212 a b) := tc_sym (p43712 a b)
theorem p43723 : (c3679 a b) * TCGen.eval a b TCGen.a = (c3191 a b) := tc_cong a b (p43722 a b) (p30979 a b) rfl
theorem p43724 : (c3191 a b) * TCGen.eval a b TCGen.A = (c3679 a b) := tc_inv a b (p43723 a b)
theorem p43725 : (c3679 a b) = (c7212 a b) := tc_sym (p43712 a b)
theorem p43726 : (c3679 a b) * TCGen.eval a b TCGen.A = (c7210 a b) := tc_cong a b (p43725 a b) (p30964 a b) rfl
theorem p43727 : (c7210 a b) * TCGen.eval a b TCGen.a = (c3679 a b) := tc_inv a b (p43726 a b)
theorem p43728 : (c3679 a b) = (c7212 a b) := tc_sym (p43712 a b)
theorem p43729 : (c3679 a b) * TCGen.eval a b TCGen.B = (c7205 a b) := tc_cong a b (p43728 a b) (p30978 a b) rfl
theorem p43730 : (c7205 a b) * TCGen.eval a b TCGen.b = (c3679 a b) := tc_inv a b (p43729 a b)
theorem p43731 : (c3881 a b) = (c7128 a b) := tc_sym (p43715 a b)
theorem p43732 : (c3881 a b) * TCGen.eval a b TCGen.b = (c7127 a b) := tc_cong a b (p43731 a b) (p29663 a b) rfl
theorem p43733 : (c7127 a b) * TCGen.eval a b TCGen.B = (c3881 a b) := tc_inv a b (p43732 a b)
theorem p43734 : (c4182 a b) * TCGen.eval a b TCGen.a = (c7792 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c410 a b)) (p1104 a b)) (p8271 a b)) (p200 a b)) (p8265 a b)) (p34102 a b)) (p2275 a b)) (p37886 a b)) (p34047 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c410 a b)) (p8285 a b)) (p8338 a b)) (p35391 a b)) (p35575 a b)) (p15137 a b)) (p35861 a b)) (p42627 a b)) rfl
theorem p43735 : (c7792 a b) * TCGen.eval a b TCGen.A = (c4182 a b) := tc_inv a b (p43734 a b)
theorem p43736 : (c763 a b) * TCGen.eval a b TCGen.b = (c8458 a b) := rfl
theorem p43737 : (c8458 a b) * TCGen.eval a b TCGen.B = (c763 a b) := tc_inv a b (p43736 a b)
theorem p43738 : (c8458 a b) * TCGen.eval a b TCGen.a = (c8166 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c411 a b)) (p1114 a b)) (p1132 a b)) (p1134 a b)) (p2520 a b)) (p20920 a b)) (p43736 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c411 a b)) (p8152 a b)) (p10728 a b)) (p19908 a b)) (p41575 a b)) (p41702 a b)) rfl
theorem p43740 : (c4533 a b) * TCGen.eval a b TCGen.a = (c5272 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c411 a b)) (p1114 a b)) (p1132 a b)) (p3439 a b)) (p3441 a b)) (p10362 a b)) (p10364 a b)) (p13741 a b)) (p35945 a b)) (p15451 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c411 a b)) (p8152 a b)) (p10728 a b)) (p19908 a b)) (p41421 a b)) (p41529 a b)) (p41525 a b)) rfl
theorem p43741 : (c5272 a b) * TCGen.eval a b TCGen.A = (c4533 a b) := tc_inv a b (p43740 a b)
theorem p43742 : (c4040 a b) * TCGen.eval a b TCGen.a = (c8459 a b) := rfl
theorem p43743 : (c8459 a b) * TCGen.eval a b TCGen.A = (c4040 a b) := tc_inv a b (p43742 a b)
theorem p43744 : (c8459 a b) * TCGen.eval a b TCGen.a = (c3278 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c411 a b)) (p1114 a b)) (p1132 a b)) (p3439 a b)) (p3456 a b)) (p42888 a b)) (p42890 a b)) (p27195 a b)) (p13378 a b)) (p43742 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c411 a b)) (p8158 a b)) (p10606 a b)) (p36879 a b)) (p12946 a b)) (p36894 a b)) (p10639 a b)) rfl
theorem p43745 : (c3278 a b) * TCGen.eval a b TCGen.A = (c8459 a b) := tc_inv a b (p43744 a b)
theorem p43746 : (c1552 a b) * TCGen.eval a b TCGen.a = (c8460 a b) := rfl
theorem p43747 : (c8460 a b) * TCGen.eval a b TCGen.A = (c1552 a b) := tc_inv a b (p43746 a b)
theorem p43748 : (c8460 a b) * TCGen.eval a b TCGen.b = (c8461 a b) := rfl
theorem p43749 : (c8461 a b) * TCGen.eval a b TCGen.B = (c8460 a b) := tc_inv a b (p43748 a b)
theorem p43750 : (c8461 a b) * TCGen.eval a b TCGen.b = (c7179 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c411 a b)) (p1114 a b)) (p1132 a b)) (p1134 a b)) (p1136 a b)) (p1795 a b)) (p1904 a b)) (p1906 a b)) (p2329 a b)) (p14567 a b)) (p43746 a b)) (p43748 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c411 a b)) (p8152 a b)) (p8150 a b)) (p29230 a b)) (p36732 a b)) rfl
theorem p43751 : (c7179 a b) * TCGen.eval a b TCGen.B = (c8461 a b) := tc_inv a b (p43750 a b)
theorem p43752 : (c8460 a b) * TCGen.eval a b TCGen.B = (c8462 a b) := rfl
theorem p43753 : (c8462 a b) * TCGen.eval a b TCGen.b = (c8460 a b) := tc_inv a b (p43752 a b)
theorem p43754 : (c8462 a b) * TCGen.eval a b TCGen.B = (c7179 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c411 a b)) (p1114 a b)) (p1132 a b)) (p1140 a b)) (p1799 a b)) (p1795 a b)) (p1904 a b)) (p2184 a b)) (p14564 a b)) (p14567 a b)) (p43746 a b)) (p43752 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c411 a b)) (p8158 a b)) (p29227 a b)) (p29230 a b)) (p36732 a b)) rfl
theorem p43755 : (c7179 a b) * TCGen.eval a b TCGen.b = (c8462 a b) := tc_inv a b (p43754 a b)
theorem p43756 : (c8139 a b) * TCGen.eval a b TCGen.a = (c8458 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p3439 a b)) (p19767 a b)) (p8152 a b)) (p10651 a b)) (p41422 a b)) (p41575 a b)) (p41577 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p1134 a b)) (p2265 a b)) (p2246 a b)) (p43736 a b)) rfl
theorem p43757 : (c8458 a b) * TCGen.eval a b TCGen.A = (c8139 a b) := tc_inv a b (p43756 a b)
theorem p43758 : (c1169 a b) * TCGen.eval a b TCGen.b = (c1174 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p3439 a b)) (p3441 a b)) (p19786 a b)) (p19787 a b)) (p3443 a b)) (p19804 a b)) (p19805 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p3439 a b)) (p3456 a b)) (p27189 a b)) (p27188 a b)) rfl
theorem p43759 : (c1169 a b) = (c1175 a b) := tc_col_i a b (p43758 a b) (p3458 a b) rfl
theorem p43760 : (c1175 a b) = (c1169 a b) := tc_sym (p43759 a b)
theorem p43761 : (c1169 a b) = (c1175 a b) := tc_sym (p43760 a b)
theorem p43762 : (c1170 a b) = (c1176 a b) := tc_col a b (p43761 a b) (p3445 a b) (p3460 a b)
theorem p43763 : (c1176 a b) = (c1170 a b) := tc_sym (p43762 a b)
theorem p43764 : (c1169 a b) = (c1175 a b) := tc_sym (p43760 a b)
theorem p43765 : (c2498 a b) = (c2492 a b) := tc_col a b (p43764 a b) (p19804 a b) (p19807 a b)
theorem p43766 : (c2492 a b) = (c2498 a b) := tc_sym (p43765 a b)
theorem p43767 : (c2498 a b) = (c2492 a b) := tc_sym (p43766 a b)
theorem p43768 : (c1169 a b) = (c1175 a b) := tc_sym (p43760 a b)
theorem p43769 : (c1169 a b) * TCGen.eval a b TCGen.b = (c1174 a b) := tc_cong a b (p43768 a b) (p3459 a b) rfl
theorem p43770 : (c1174 a b) * TCGen.eval a b TCGen.B = (c1169 a b) := tc_inv a b (p43769 a b)
theorem p43771 : (c1170 a b) = (c1176 a b) := tc_sym (p43763 a b)
theorem p43772 : (c1171 a b) = (c1177 a b) := tc_col a b (p43771 a b) (p3447 a b) (p3462 a b)
theorem p43773 : (c1177 a b) = (c1171 a b) := tc_sym (p43772 a b)
theorem p43774 : (c2492 a b) = (c2498 a b) := tc_sym (p43767 a b)
theorem p43775 : (c2492 a b) * TCGen.eval a b TCGen.a = (c1169 a b) := tc_cong a b (p43774 a b) (p19805 a b) rfl
theorem p43776 : (c1169 a b) * TCGen.eval a b TCGen.A = (c2492 a b) := tc_inv a b (p43775 a b)
theorem p43777 : (c2492 a b) * TCGen.eval a b TCGen.A = (c1171 a b) := tc_cong a b rfl (p20552 a b) (p43773 a b)
theorem p43778 : (c1171 a b) * TCGen.eval a b TCGen.a = (c2492 a b) := tc_inv a b (p43777 a b)
theorem p43779 : (c2492 a b) * TCGen.eval a b TCGen.A = (c1171 a b) := tc_inv a b (p43778 a b)
theorem p43780 : (c1171 a b) = (c1177 a b) := tc_sym (p43773 a b)
theorem p43781 : (c1171 a b) * TCGen.eval a b TCGen.B = (c1098 a b) := tc_cong a b (p43780 a b) (p3464 a b) rfl
theorem p43782 : (c1098 a b) * TCGen.eval a b TCGen.b = (c1171 a b) := tc_inv a b (p43781 a b)
theorem p43783 : (c1170 a b) * TCGen.eval a b TCGen.b = (c8463 a b) := rfl
theorem p43784 : (c8463 a b) * TCGen.eval a b TCGen.B = (c1170 a b) := tc_inv a b (p43783 a b)
theorem p43785 : (c8463 a b) * TCGen.eval a b TCGen.b = (c878 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p3439 a b)) (p3441 a b)) (p3443 a b)) (p3445 a b)) (p43783 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p1140 a b)) (p1799 a b)) (p2259 a b)) (p2352 a b)) (p2570 a b)) (p2568 a b)) rfl
theorem p43786 : (c878 a b) * TCGen.eval a b TCGen.B = (c8463 a b) := tc_inv a b (p43785 a b)
theorem p43787 : (c1170 a b) * TCGen.eval a b TCGen.B = (c8464 a b) := rfl
theorem p43788 : (c8464 a b) * TCGen.eval a b TCGen.b = (c1170 a b) := tc_inv a b (p43787 a b)
theorem p43789 : (c8464 a b) * TCGen.eval a b TCGen.B = (c882 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p3439 a b)) (p3456 a b)) (p43770 a b)) (p3445 a b)) (p43787 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p1134 a b)) (p1136 a b)) (p2259 a b)) (p2582 a b)) (p2580 a b)) (p2578 a b)) rfl
theorem p43790 : (c882 a b) * TCGen.eval a b TCGen.b = (c8464 a b) := tc_inv a b (p43789 a b)
theorem p43791 : (c7180 a b) * TCGen.eval a b TCGen.a = (c8465 a b) := rfl
theorem p43792 : (c8465 a b) * TCGen.eval a b TCGen.A = (c7180 a b) := tc_inv a b (p43791 a b)
theorem p43793 : (c8465 a b) * TCGen.eval a b TCGen.b = (c8466 a b) := rfl
theorem p43795 : (c8466 a b) * TCGen.eval a b TCGen.b = (c8467 a b) := rfl
theorem p43797 : (c8467 a b) * TCGen.eval a b TCGen.a = (c5405 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p3439 a b)) (p19767 a b)) (p8158 a b)) (p29227 a b)) (p36646 a b)) (p43791 a b)) (p43793 a b)) (p43795 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p1140 a b)) (p1799 a b)) (p2259 a b)) (p20731 a b)) (p2184 a b)) (p14564 a b)) (p20775 a b)) rfl
theorem p43798 : (c5405 a b) * TCGen.eval a b TCGen.A = (c8467 a b) := tc_inv a b (p43797 a b)
theorem p43799 : (c4542 a b) * TCGen.eval a b TCGen.B = (c3294 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p3439 a b)) (p19767 a b)) (p8152 a b)) (p10728 a b)) (p10727 a b)) (p10651 a b)) (p41529 a b)) (p41525 a b)) (p41526 a b)) (p15473 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p3439 a b)) (p3441 a b)) (p19786 a b)) (p13742 a b)) (p13741 a b)) rfl
theorem p43800 : (c4542 a b) = (c4532 a b) := tc_col_i a b (p43799 a b) (p35945 a b) rfl
theorem p43801 : (c4532 a b) = (c4542 a b) := tc_sym (p43800 a b)
theorem p43802 : (c4542 a b) = (c4532 a b) := tc_sym (p43801 a b)
theorem p43803 : (c4532 a b) = (c4542 a b) := tc_sym (p43802 a b)
theorem p43804 : (c4533 a b) = (c4543 a b) := tc_col a b (p43803 a b) (p15451 a b) (p15475 a b)
theorem p43805 : (c4543 a b) = (c4533 a b) := tc_sym (p43804 a b)
theorem p43806 : (c4532 a b) = (c4542 a b) := tc_sym (p43802 a b)
theorem p43807 : (c4531 a b) = (c4541 a b) := tc_col a b (p43806 a b) (p15450 a b) (p15474 a b)
theorem p43808 : (c4541 a b) = (c4531 a b) := tc_sym (p43807 a b)
theorem p43809 : (c4533 a b) = (c4543 a b) := tc_sym (p43805 a b)
theorem p43810 : (c4533 a b) * TCGen.eval a b TCGen.B = (c4544 a b) := tc_cong a b (p43809 a b) (p15477 a b) rfl
theorem p43811 : (c4544 a b) * TCGen.eval a b TCGen.b = (c4533 a b) := tc_inv a b (p43810 a b)
theorem p43812 : (c4531 a b) = (c4541 a b) := tc_sym (p43808 a b)
theorem p43813 : (c4531 a b) * TCGen.eval a b TCGen.A = (c5272 a b) := tc_cong a b (p43812 a b) (p41525 a b) rfl
theorem p43814 : (c5272 a b) * TCGen.eval a b TCGen.a = (c4531 a b) := tc_inv a b (p43813 a b)
theorem p43815 : (c4531 a b) = (c4541 a b) := tc_sym (p43808 a b)
theorem p43816 : (c4531 a b) * TCGen.eval a b TCGen.b = (c3283 a b) := tc_cong a b (p43815 a b) (p41528 a b) rfl
theorem p43817 : (c3283 a b) * TCGen.eval a b TCGen.B = (c4531 a b) := tc_inv a b (p43816 a b)
theorem p43818 : (c4531 a b) = (c4541 a b) := tc_sym (p43808 a b)
theorem p43819 : (c4115 a b) = (c6099 a b) := tc_col a b (p43818 a b) (p15639 a b) (p41531 a b)
theorem p43820 : (c6099 a b) = (c4115 a b) := tc_sym (p43819 a b)
theorem p43821 : (c4115 a b) = (c6099 a b) := tc_sym (p43820 a b)
theorem p43822 : (c4116 a b) = (c6100 a b) := tc_col a b (p43821 a b) (p14027 a b) (p24361 a b)
theorem p43823 : (c6100 a b) = (c4116 a b) := tc_sym (p43822 a b)
theorem p43824 : (c4115 a b) = (c6099 a b) := tc_sym (p43820 a b)
theorem p43825 : (c5169 a b) = (c3678 a b) := tc_col a b (p43824 a b) (p18514 a b) (p41763 a b)
theorem p43826 : (c3678 a b) = (c5169 a b) := tc_sym (p43825 a b)
theorem p43827 : (c5169 a b) = (c3678 a b) := tc_sym (p43826 a b)
theorem p43828 : (c4116 a b) = (c6100 a b) := tc_sym (p43823 a b)
theorem p43829 : (c6182 a b) = (c3677 a b) := tc_col a b (p43828 a b) (p41549 a b) (p40235 a b)
theorem p43830 : (c3677 a b) = (c6182 a b) := tc_sym (p43829 a b)
theorem p43831 : (c6182 a b) = (c3677 a b) := tc_sym (p43830 a b)
theorem p43832 : (c4116 a b) = (c6100 a b) := tc_sym (p43823 a b)
theorem p43833 : (c4116 a b) * TCGen.eval a b TCGen.b = (c3875 a b) := tc_cong a b (p43832 a b) (p40241 a b) rfl
theorem p43834 : (c3875 a b) * TCGen.eval a b TCGen.B = (c4116 a b) := tc_inv a b (p43833 a b)
theorem p43835 : (c3678 a b) = (c5169 a b) := tc_sym (p43827 a b)
theorem p43836 : (c3678 a b) * TCGen.eval a b TCGen.a = (c4115 a b) := tc_cong a b (p43835 a b) (p18515 a b) rfl
theorem p43837 : (c4115 a b) * TCGen.eval a b TCGen.A = (c3678 a b) := tc_inv a b (p43836 a b)
theorem p43838 : (c3678 a b) = (c5169 a b) := tc_sym (p43827 a b)
theorem p43839 : (c3678 a b) * TCGen.eval a b TCGen.b = (c4079 a b) := tc_cong a b (p43838 a b) (p22844 a b) rfl
theorem p43840 : (c4079 a b) * TCGen.eval a b TCGen.B = (c3678 a b) := tc_inv a b (p43839 a b)
theorem p43841 : (c3677 a b) = (c6182 a b) := tc_sym (p43831 a b)
theorem p43842 : (c3677 a b) * TCGen.eval a b TCGen.A = (c4116 a b) := tc_cong a b (p43841 a b) (p41550 a b) rfl
theorem p43843 : (c4116 a b) * TCGen.eval a b TCGen.a = (c3677 a b) := tc_inv a b (p43842 a b)
theorem p43844 : (c3677 a b) = (c6182 a b) := tc_sym (p43831 a b)
theorem p43845 : (c7706 a b) = (c6181 a b) := tc_col a b (p43844 a b) (p33910 a b) (p24587 a b)
theorem p43846 : (c6181 a b) = (c7706 a b) := tc_sym (p43845 a b)
theorem p43847 : (c7706 a b) = (c6181 a b) := tc_sym (p43846 a b)
theorem p43848 : (c6181 a b) = (c7706 a b) := tc_sym (p43847 a b)
theorem p43849 : (c7710 a b) = (c7707 a b) := tc_col a b (p43848 a b) (p41160 a b) (p33912 a b)
theorem p43850 : (c7707 a b) = (c7710 a b) := tc_sym (p43849 a b)
theorem p43851 : (c7710 a b) = (c7707 a b) := tc_sym (p43850 a b)
theorem p43852 : (c6181 a b) = (c7706 a b) := tc_sym (p43847 a b)
theorem p43853 : (c6181 a b) * TCGen.eval a b TCGen.B = (c3677 a b) := tc_cong a b (p43852 a b) (p33911 a b) rfl
theorem p43854 : (c3677 a b) * TCGen.eval a b TCGen.b = (c6181 a b) := tc_inv a b (p43853 a b)
theorem p43855 : (c7707 a b) = (c7710 a b) := tc_sym (p43851 a b)
theorem p43856 : (c7708 a b) = (c7711 a b) := tc_col a b (p43855 a b) (p33914 a b) (p34117 a b)
theorem p43857 : (c7711 a b) = (c7708 a b) := tc_sym (p43856 a b)
theorem p43858 : (c7707 a b) = (c7710 a b) := tc_sym (p43851 a b)
theorem p43859 : (c7707 a b) * TCGen.eval a b TCGen.A = (c6181 a b) := tc_cong a b (p43858 a b) (p41161 a b) rfl
theorem p43860 : (c6181 a b) * TCGen.eval a b TCGen.a = (c7707 a b) := tc_inv a b (p43859 a b)
theorem p43861 : (c7708 a b) = (c7711 a b) := tc_sym (p43857 a b)
theorem p43862 : (c7708 a b) * TCGen.eval a b TCGen.B = (c7712 a b) := tc_cong a b (p43861 a b) (p34119 a b) rfl
theorem p43863 : (c7712 a b) * TCGen.eval a b TCGen.b = (c7708 a b) := tc_inv a b (p43862 a b)
theorem p43864 : (c8465 a b) * TCGen.eval a b TCGen.B = (c8468 a b) := rfl
theorem p43865 : (c8468 a b) * TCGen.eval a b TCGen.b = (c8465 a b) := tc_inv a b (p43864 a b)
theorem p43866 : (c8468 a b) * TCGen.eval a b TCGen.B = (c8467 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p3439 a b)) (p19767 a b)) (p8152 a b)) (p8150 a b)) (p36646 a b)) (p43791 a b)) (p43864 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p1134 a b)) (p1136 a b)) (p2259 a b)) (p20731 a b)) (p1906 a b)) (p2329 a b)) (p20775 a b)) (p43798 a b)) rfl
theorem p43867 : (c8467 a b) * TCGen.eval a b TCGen.b = (c8468 a b) := tc_inv a b (p43866 a b)
theorem p43868 : (c3184 a b) * TCGen.eval a b TCGen.B = (c8469 a b) := rfl
theorem p43869 : (c8469 a b) * TCGen.eval a b TCGen.b = (c3184 a b) := tc_inv a b (p43868 a b)
theorem p43870 : (c8469 a b) * TCGen.eval a b TCGen.a = (c8470 a b) := rfl
theorem p43871 : (c8470 a b) * TCGen.eval a b TCGen.A = (c8469 a b) := tc_inv a b (p43870 a b)
theorem p43872 : (c8470 a b) * TCGen.eval a b TCGen.b = (c8471 a b) := rfl
theorem p43873 : (c8471 a b) * TCGen.eval a b TCGen.B = (c8470 a b) := tc_inv a b (p43872 a b)
theorem p43874 : (c8471 a b) * TCGen.eval a b TCGen.a = (c8472 a b) := rfl
theorem p43875 : (c8472 a b) * TCGen.eval a b TCGen.A = (c8471 a b) := tc_inv a b (p43874 a b)
theorem p43876 : (c8472 a b) * TCGen.eval a b TCGen.B = (c8473 a b) := rfl
theorem p43877 : (c8473 a b) * TCGen.eval a b TCGen.b = (c8472 a b) := tc_inv a b (p43876 a b)
theorem p43878 : (c8473 a b) * TCGen.eval a b TCGen.a = (c5478 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p3439 a b)) (p3441 a b)) (p10362 a b)) (p43868 a b)) (p43870 a b)) (p43872 a b)) (p43874 a b)) (p43876 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p1134 a b)) (p2265 a b)) (p2245 a b)) (p2189 a b)) (p2267 a b)) (p2355 a b)) (p21289 a b)) rfl
theorem p43879 : (c5478 a b) * TCGen.eval a b TCGen.A = (c8473 a b) := tc_inv a b (p43878 a b)
theorem p43880 : (c3294 a b) * TCGen.eval a b TCGen.B = (c8474 a b) := rfl
theorem p43881 : (c8474 a b) * TCGen.eval a b TCGen.b = (c3294 a b) := tc_inv a b (p43880 a b)
theorem p43882 : (c8474 a b) * TCGen.eval a b TCGen.a = (c8475 a b) := rfl
theorem p43883 : (c8475 a b) * TCGen.eval a b TCGen.A = (c8474 a b) := tc_inv a b (p43882 a b)
theorem p43884 : (c8475 a b) * TCGen.eval a b TCGen.b = (c8476 a b) := rfl
theorem p43885 : (c8476 a b) * TCGen.eval a b TCGen.B = (c8475 a b) := tc_inv a b (p43884 a b)
theorem p43886 : (c8476 a b) * TCGen.eval a b TCGen.A = (c8477 a b) := rfl
theorem p43887 : (c8477 a b) * TCGen.eval a b TCGen.a = (c8476 a b) := tc_inv a b (p43886 a b)
theorem p43888 : (c8477 a b) * TCGen.eval a b TCGen.B = (c8478 a b) := rfl
theorem p43889 : (c8478 a b) * TCGen.eval a b TCGen.b = (c8477 a b) := tc_inv a b (p43888 a b)
theorem p43890 : (c8478 a b) * TCGen.eval a b TCGen.a = (c8479 a b) := rfl
theorem p43891 : (c8479 a b) * TCGen.eval a b TCGen.A = (c8478 a b) := tc_inv a b (p43890 a b)
theorem p43892 : (c8479 a b) * TCGen.eval a b TCGen.b = (c8480 a b) := rfl
theorem p43893 : (c8480 a b) * TCGen.eval a b TCGen.B = (c8479 a b) := tc_inv a b (p43892 a b)
theorem p43894 : (c8480 a b) * TCGen.eval a b TCGen.A = (c8481 a b) := rfl
theorem p43895 : (c8481 a b) * TCGen.eval a b TCGen.a = (c8480 a b) := tc_inv a b (p43894 a b)
theorem p43896 : (c8481 a b) * TCGen.eval a b TCGen.B = (c5393 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p3439 a b)) (p3441 a b)) (p19786 a b)) (p43880 a b)) (p43882 a b)) (p43884 a b)) (p43886 a b)) (p43888 a b)) (p43890 a b)) (p43892 a b)) (p43894 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p1134 a b)) (p2520 a b)) (p10669 a b)) (p20698 a b)) rfl
theorem p43897 : (c5393 a b) * TCGen.eval a b TCGen.b = (c8481 a b) := tc_inv a b (p43896 a b)
theorem p43898 : (c8353 a b) * TCGen.eval a b TCGen.b = (c8482 a b) := rfl
theorem p43899 : (c8482 a b) * TCGen.eval a b TCGen.B = (c8353 a b) := tc_inv a b (p43898 a b)
theorem p43900 : (c8482 a b) * TCGen.eval a b TCGen.b = (c5443 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p3439 a b)) (p3441 a b)) (p3443 a b)) (p43769 a b)) (p42888 a b)) (p43898 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p1140 a b)) (p1799 a b)) (p1137 a b)) (p2265 a b)) (p2245 a b)) (p2456 a b)) (p2516 a b)) (p21084 a b)) (p21082 a b)) rfl
theorem p43902 : (c8469 a b) * TCGen.eval a b TCGen.B = (c8483 a b) := rfl
theorem p43903 : (c8483 a b) * TCGen.eval a b TCGen.b = (c8469 a b) := tc_inv a b (p43902 a b)
theorem p43904 : (c8483 a b) * TCGen.eval a b TCGen.B = (c7743 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p3439 a b)) (p3456 a b)) (p43770 a b)) (p3444 a b)) (p10362 a b)) (p43868 a b)) (p43902 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c412 a b)) (p1134 a b)) (p1136 a b)) (p1798 a b)) (p10746 a b)) (p18592 a b)) (p4773 a b)) (p21101 a b)) (p34311 a b)) rfl
theorem p43905 : (c7743 a b) * TCGen.eval a b TCGen.b = (c8483 a b) := tc_inv a b (p43904 a b)
theorem p43906 : (c8356 a b) * TCGen.eval a b TCGen.B = (c5406 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p2520 a b)) (p10669 a b)) (p42918 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p1136 a b)) (p2259 a b)) (p2582 a b)) (p20976 a b)) rfl
theorem p43907 : (c5406 a b) * TCGen.eval a b TCGen.b = (c8356 a b) := tc_inv a b (p43906 a b)
theorem p43908 : (c763 a b) * TCGen.eval a b TCGen.B = (c8484 a b) := rfl
theorem p43909 : (c8484 a b) * TCGen.eval a b TCGen.b = (c763 a b) := tc_inv a b (p43908 a b)
theorem p43910 : (c8484 a b) * TCGen.eval a b TCGen.a = (c8485 a b) := rfl
theorem p43912 : (c8485 a b) * TCGen.eval a b TCGen.a = (c8486 a b) := rfl
theorem p43914 : (c8486 a b) * TCGen.eval a b TCGen.B = (c5413 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p2520 a b)) (p20920 a b)) (p43908 a b)) (p43910 a b)) (p43912 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p1136 a b)) (p2259 a b)) (p20731 a b)) (p1906 a b)) (p20773 a b)) (p20999 a b)) rfl
theorem p43916 : (c6743 a b) * TCGen.eval a b TCGen.a = (c8355 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p2520 a b)) (p20920 a b)) (p2247 a b)) (p2519 a b)) (p27226 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p1135 a b)) (p1133 a b)) (p1113 a b)) (p19768 a b)) (p3456 a b)) (p27189 a b)) (p27196 a b)) (p42891 a b)) (p42917 a b)) (p42913 a b)) rfl
theorem p43917 : (c8355 a b) * TCGen.eval a b TCGen.A = (c6743 a b) := tc_inv a b (p43916 a b)
theorem p43918 : (c8165 a b) * TCGen.eval a b TCGen.a = (c8487 a b) := rfl
theorem p43919 : (c8487 a b) * TCGen.eval a b TCGen.A = (c8165 a b) := tc_inv a b (p43918 a b)
theorem p43920 : (c8487 a b) * TCGen.eval a b TCGen.b = (c8488 a b) := rfl
theorem p43921 : (c8488 a b) * TCGen.eval a b TCGen.B = (c8487 a b) := tc_inv a b (p43920 a b)
theorem p43922 : (c8488 a b) * TCGen.eval a b TCGen.A = (c8489 a b) := rfl
theorem p43923 : (c8489 a b) * TCGen.eval a b TCGen.a = (c8488 a b) := tc_inv a b (p43922 a b)
theorem p43924 : (c8489 a b) * TCGen.eval a b TCGen.a = (c5393 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p2520 a b)) (p20920 a b)) (p43736 a b)) (p43757 a b)) (p43756 a b)) (p43738 a b)) (p41700 a b)) (p41698 a b)) (p41697 a b)) (p43918 a b)) (p43920 a b)) (p43922 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p2520 a b)) (p10669 a b)) (p20698 a b)) rfl
theorem p43925 : (c8488 a b) = (c5393 a b) := tc_col a b rfl (p43923 a b) (p43924 a b)
theorem p43926 : (c5393 a b) = (c8488 a b) := tc_sym (p43925 a b)
theorem p43927 : (c8488 a b) = (c5393 a b) := tc_sym (p43926 a b)
theorem p43928 : (c5393 a b) = (c8488 a b) := tc_sym (p43927 a b)
theorem p43929 : (c5393 a b) * TCGen.eval a b TCGen.A = (c8489 a b) := tc_cong a b (p43928 a b) (p43922 a b) rfl
theorem p43930 : (c8489 a b) * TCGen.eval a b TCGen.a = (c5393 a b) := tc_inv a b (p43929 a b)
theorem p43931 : (c5393 a b) = (c8488 a b) := tc_sym (p43927 a b)
theorem p43932 : (c5392 a b) = (c8487 a b) := tc_col a b (p43931 a b) (p20696 a b) (p43921 a b)
theorem p43933 : (c8487 a b) = (c5392 a b) := tc_sym (p43932 a b)
theorem p43934 : (c5392 a b) = (c8487 a b) := tc_sym (p43933 a b)
theorem p43935 : (c5392 a b) * TCGen.eval a b TCGen.A = (c8165 a b) := tc_cong a b (p43934 a b) (p43919 a b) rfl
theorem p43936 : (c8165 a b) * TCGen.eval a b TCGen.a = (c5392 a b) := tc_inv a b (p43935 a b)
theorem p43937 : (c8458 a b) * TCGen.eval a b TCGen.b = (c8490 a b) := rfl
theorem p43939 : (c8490 a b) * TCGen.eval a b TCGen.a = (c8491 a b) := rfl
theorem p43941 : (c8491 a b) * TCGen.eval a b TCGen.a = (c8492 a b) := rfl
theorem p43942 : (c8492 a b) * TCGen.eval a b TCGen.A = (c8491 a b) := tc_inv a b (p43941 a b)
theorem p43943 : (c8492 a b) * TCGen.eval a b TCGen.b = (c6797 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p2520 a b)) (p20920 a b)) (p43736 a b)) (p43937 a b)) (p43939 a b)) (p43941 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p1135 a b)) (p1140 a b)) (p10746 a b)) (p19412 a b)) (p4949 a b)) (p4952 a b)) (p30257 a b)) (p12995 a b)) (p30263 a b)) rfl
theorem p43945 : (c8484 a b) * TCGen.eval a b TCGen.A = (c8493 a b) := rfl
theorem p43946 : (c8493 a b) * TCGen.eval a b TCGen.a = (c8484 a b) := tc_inv a b (p43945 a b)
theorem p43947 : (c8493 a b) * TCGen.eval a b TCGen.a = (c4095 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p2520 a b)) (p20920 a b)) (p43908 a b)) (p43945 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p2520 a b)) (p10447 a b)) (p20931 a b)) (p9835 a b)) (p9834 a b)) (p40897 a b)) (p12504 a b)) (p7589 a b)) (p7588 a b)) (p8253 a b)) (p13974 a b)) rfl
theorem p43948 : (c8484 a b) = (c4095 a b) := tc_col a b rfl (p43946 a b) (p43947 a b)
theorem p43949 : (c4095 a b) = (c8484 a b) := tc_sym (p43948 a b)
theorem p43950 : (c8484 a b) = (c4095 a b) := tc_sym (p43949 a b)
theorem p43951 : (c4095 a b) = (c8484 a b) := tc_sym (p43950 a b)
theorem p43952 : (c2466 a b) = (c8485 a b) := tc_col a b (p43951 a b) (p13973 a b) (p43910 a b)
theorem p43953 : (c8485 a b) = (c2466 a b) := tc_sym (p43952 a b)
theorem p43954 : (c4095 a b) = (c8484 a b) := tc_sym (p43950 a b)
theorem p43955 : (c4095 a b) * TCGen.eval a b TCGen.A = (c8493 a b) := tc_cong a b (p43954 a b) (p43945 a b) rfl
theorem p43956 : (c8493 a b) * TCGen.eval a b TCGen.a = (c4095 a b) := tc_inv a b (p43955 a b)
theorem p43957 : (c4095 a b) = (c8484 a b) := tc_sym (p43950 a b)
theorem p43958 : (c4096 a b) = (c763 a b) := tc_col a b (p43957 a b) (p13978 a b) (p43909 a b)
theorem p43959 : (c763 a b) = (c4096 a b) := tc_sym (p43958 a b)
theorem p43960 : (c4096 a b) = (c763 a b) := tc_sym (p43959 a b)
theorem p43961 : (c2466 a b) = (c8485 a b) := tc_sym (p43953 a b)
theorem p43962 : (c2467 a b) = (c8486 a b) := tc_col a b (p43961 a b) (p8100 a b) (p43912 a b)
theorem p43963 : (c8486 a b) = (c2467 a b) := tc_sym (p43962 a b)
theorem p43964 : (c763 a b) = (c4096 a b) := tc_sym (p43960 a b)
theorem p43965 : (c8458 a b) = (c4093 a b) := tc_col a b (p43964 a b) (p43736 a b) (p13976 a b)
theorem p43966 : (c4093 a b) = (c8458 a b) := tc_sym (p43965 a b)
theorem p43967 : (c8458 a b) = (c4093 a b) := tc_sym (p43966 a b)
theorem p43968 : (c763 a b) = (c4096 a b) := tc_sym (p43960 a b)
theorem p43969 : (c763 a b) * TCGen.eval a b TCGen.B = (c4095 a b) := tc_cong a b (p43968 a b) (p13977 a b) rfl
theorem p43970 : (c4095 a b) * TCGen.eval a b TCGen.b = (c763 a b) := tc_inv a b (p43969 a b)
theorem p43971 : (c2467 a b) = (c8486 a b) := tc_sym (p43963 a b)
theorem p43972 : (c2467 a b) * TCGen.eval a b TCGen.B = (c5413 a b) := tc_cong a b (p43971 a b) (p43914 a b) rfl
theorem p43973 : (c5413 a b) * TCGen.eval a b TCGen.b = (c2467 a b) := tc_inv a b (p43972 a b)
theorem p43974 : (c4093 a b) = (c8458 a b) := tc_sym (p43967 a b)
theorem p43975 : (c8446 a b) = (c8166 a b) := tc_col a b (p43974 a b) (p43562 a b) (p43738 a b)
theorem p43976 : (c8166 a b) = (c8446 a b) := tc_sym (p43975 a b)
theorem p43977 : (c8446 a b) = (c8166 a b) := tc_sym (p43976 a b)
theorem p43978 : (c4093 a b) = (c8458 a b) := tc_sym (p43967 a b)
theorem p43979 : (c2551 a b) = (c8139 a b) := tc_col a b (p43978 a b) (p13968 a b) (p43757 a b)
theorem p43980 : (c8139 a b) = (c2551 a b) := tc_sym (p43979 a b)
theorem p43981 : (c4093 a b) = (c8458 a b) := tc_sym (p43967 a b)
theorem p43982 : (c4094 a b) = (c8490 a b) := tc_col a b (p43981 a b) (p13969 a b) (p43937 a b)
theorem p43983 : (c8490 a b) = (c4094 a b) := tc_sym (p43982 a b)
theorem p43984 : (c4093 a b) = (c8458 a b) := tc_sym (p43967 a b)
theorem p43985 : (c4093 a b) * TCGen.eval a b TCGen.B = (c763 a b) := tc_cong a b (p43984 a b) (p43737 a b) rfl
theorem p43986 : (c763 a b) * TCGen.eval a b TCGen.b = (c4093 a b) := tc_inv a b (p43985 a b)
theorem p43987 : (c8166 a b) = (c8446 a b) := tc_sym (p43977 a b)
theorem p43988 : (c8166 a b) * TCGen.eval a b TCGen.A = (c4093 a b) := tc_cong a b (p43987 a b) (p43563 a b) rfl
theorem p43989 : (c4093 a b) * TCGen.eval a b TCGen.a = (c8166 a b) := tc_inv a b (p43988 a b)
theorem p43990 : (c8166 a b) = (c8446 a b) := tc_sym (p43977 a b)
theorem p43991 : (c8165 a b) = (c8447 a b) := tc_col a b (p43990 a b) (p41700 a b) (p43564 a b)
theorem p43992 : (c8447 a b) = (c8165 a b) := tc_sym (p43991 a b)
theorem p43993 : (c8166 a b) = (c8446 a b) := tc_sym (p43977 a b)
theorem p43994 : (c8166 a b) * TCGen.eval a b TCGen.B = (c8453 a b) := tc_cong a b (p43993 a b) (p43578 a b) rfl
theorem p43995 : (c8453 a b) * TCGen.eval a b TCGen.b = (c8166 a b) := tc_inv a b (p43994 a b)
theorem p43996 : (c2551 a b) = (c8139 a b) := tc_sym (p43980 a b)
theorem p43997 : (c4092 a b) = (c8138 a b) := tc_col a b (p43996 a b) (p13936 a b) (p41578 a b)
theorem p43998 : (c8138 a b) = (c4092 a b) := tc_sym (p43997 a b)
theorem p43999 : (c2551 a b) = (c8139 a b) := tc_sym (p43980 a b)
theorem p44000 : (c2526 a b) = (c8140 a b) := tc_col a b (p43999 a b) (p8365 a b) (p41579 a b)
theorem p44001 : (c8140 a b) = (c2526 a b) := tc_sym (p44000 a b)
theorem p44002 : (c4094 a b) = (c8490 a b) := tc_sym (p43983 a b)
theorem p44003 : (c4094 a b) * TCGen.eval a b TCGen.a = (c8491 a b) := tc_cong a b (p44002 a b) (p43939 a b) rfl
theorem p44004 : (c8491 a b) * TCGen.eval a b TCGen.A = (c4094 a b) := tc_inv a b (p44003 a b)
theorem p44005 : (c8165 a b) = (c8447 a b) := tc_sym (p43992 a b)
theorem p44006 : (c8165 a b) * TCGen.eval a b TCGen.b = (c8448 a b) := tc_cong a b (p44005 a b) (p43566 a b) rfl
theorem p44007 : (c8448 a b) * TCGen.eval a b TCGen.B = (c8165 a b) := tc_inv a b (p44006 a b)
theorem p44008 : (c4092 a b) = (c8138 a b) := tc_sym (p43998 a b)
theorem p44009 : (c4092 a b) * TCGen.eval a b TCGen.A = (c8166 a b) := tc_cong a b (p44008 a b) (p41702 a b) rfl
theorem p44010 : (c8166 a b) * TCGen.eval a b TCGen.a = (c4092 a b) := tc_inv a b (p44009 a b)
theorem p44011 : (c4092 a b) = (c8138 a b) := tc_sym (p43998 a b)
theorem p44012 : (c4092 a b) * TCGen.eval a b TCGen.b = (c5283 a b) := tc_cong a b (p44011 a b) (p41576 a b) rfl
theorem p44013 : (c5283 a b) * TCGen.eval a b TCGen.B = (c4092 a b) := tc_inv a b (p44012 a b)
theorem p44014 : (c4092 a b) = (c8138 a b) := tc_sym (p43998 a b)
theorem p44015 : (c8055 a b) = (c8170 a b) := tc_col a b (p44014 a b) (p40195 a b) (p41745 a b)
theorem p44016 : (c8170 a b) = (c8055 a b) := tc_sym (p44015 a b)
theorem p44017 : (c2526 a b) = (c8140 a b) := tc_sym (p44001 a b)
theorem p44018 : (c3722 a b) = (c8141 a b) := tc_col a b (p44017 a b) (p12330 a b) (p41581 a b)
theorem p44019 : (c8141 a b) = (c3722 a b) := tc_sym (p44018 a b)
theorem p44020 : (c8055 a b) = (c8170 a b) := tc_sym (p44016 a b)
theorem p44021 : (c8054 a b) = (c8173 a b) := tc_col a b (p44020 a b) (p40193 a b) (p41755 a b)
theorem p44022 : (c8173 a b) = (c8054 a b) := tc_sym (p44021 a b)
theorem p44023 : (c8055 a b) = (c8170 a b) := tc_sym (p44016 a b)
theorem p44024 : (c5999 a b) = (c8169 a b) := tc_col a b (p44023 a b) (p41866 a b) (p41743 a b)
theorem p44025 : (c8169 a b) = (c5999 a b) := tc_sym (p44024 a b)
theorem p44026 : (c3722 a b) = (c8141 a b) := tc_sym (p44019 a b)
theorem p44027 : (c2195 a b) = (c8142 a b) := tc_col a b (p44026 a b) (p17590 a b) (p41583 a b)
theorem p44028 : (c8142 a b) = (c2195 a b) := tc_sym (p44027 a b)
theorem p44029 : (c8054 a b) = (c8173 a b) := tc_sym (p44022 a b)
theorem p44030 : (c8054 a b) * TCGen.eval a b TCGen.B = (c2529 a b) := tc_cong a b (p44029 a b) (p41753 a b) rfl
theorem p44031 : (c2529 a b) * TCGen.eval a b TCGen.b = (c8054 a b) := tc_inv a b (p44030 a b)
theorem p44032 : (c5999 a b) = (c8169 a b) := tc_sym (p44025 a b)
theorem p44033 : (c8133 a b) = (c8168 a b) := tc_col a b (p44032 a b) (p41497 a b) (p41741 a b)
theorem p44034 : (c8168 a b) = (c8133 a b) := tc_sym (p44033 a b)
theorem p44035 : (c2195 a b) = (c8142 a b) := tc_sym (p44028 a b)
theorem p44036 : (c2211 a b) = (c8143 a b) := tc_col a b (p44035 a b) (p6968 a b) (p41585 a b)
theorem p44037 : (c8143 a b) = (c2211 a b) := tc_sym (p44036 a b)
theorem p44038 : (c8133 a b) = (c8168 a b) := tc_sym (p44034 a b)
theorem p44039 : (c8171 a b) = (c8167 a b) := tc_col a b (p44038 a b) (p41746 a b) (p41739 a b)
theorem p44040 : (c8167 a b) = (c8171 a b) := tc_sym (p44039 a b)
theorem p44041 : (c8171 a b) = (c8167 a b) := tc_sym (p44040 a b)
theorem p44042 : (c2211 a b) = (c8143 a b) := tc_sym (p44037 a b)
theorem p44043 : (c2212 a b) = (c8144 a b) := tc_col a b (p44042 a b) (p6970 a b) (p41587 a b)
theorem p44044 : (c8144 a b) = (c2212 a b) := tc_sym (p44043 a b)
theorem p44045 : (c8167 a b) = (c8171 a b) := tc_sym (p44041 a b)
theorem p44046 : (c8167 a b) * TCGen.eval a b TCGen.b = (c8133 a b) := tc_cong a b (p44045 a b) (p41747 a b) rfl
theorem p44047 : (c8133 a b) * TCGen.eval a b TCGen.B = (c8167 a b) := tc_inv a b (p44046 a b)
theorem p44048 : (c2212 a b) = (c8144 a b) := tc_sym (p44044 a b)
theorem p44049 : (c2213 a b) = (c8145 a b) := tc_col a b (p44048 a b) (p6972 a b) (p41589 a b)
theorem p44050 : (c8145 a b) = (c2213 a b) := tc_sym (p44049 a b)
theorem p44051 : (c2213 a b) = (c8145 a b) := tc_sym (p44050 a b)
theorem p44052 : (c2213 a b) * TCGen.eval a b TCGen.B = (c2424 a b) := tc_cong a b (p44051 a b) (p41591 a b) rfl
theorem p44053 : (c2424 a b) * TCGen.eval a b TCGen.b = (c2213 a b) := tc_inv a b (p44052 a b)
theorem p44054 : (c8492 a b) * TCGen.eval a b TCGen.B = (c4690 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p2520 a b)) (p20920 a b)) (p43969 a b)) (p13972 a b)) (p44003 a b)) (p43941 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p1136 a b)) (p1798 a b)) (p10746 a b)) (p19412 a b)) (p4950 a b)) (p4955 a b)) (p30257 a b)) (p12995 a b)) (p16165 a b)) rfl
theorem p44055 : (c4690 a b) * TCGen.eval a b TCGen.b = (c8492 a b) := tc_inv a b (p44054 a b)
theorem p44056 : (c3187 a b) * TCGen.eval a b TCGen.a = (c8494 a b) := rfl
theorem p44057 : (c8494 a b) * TCGen.eval a b TCGen.A = (c3187 a b) := tc_inv a b (p44056 a b)
theorem p44058 : (c8494 a b) * TCGen.eval a b TCGen.B = (c8495 a b) := rfl
theorem p44060 : (c8495 a b) * TCGen.eval a b TCGen.a = (c8496 a b) := rfl
theorem p44062 : (c8496 a b) * TCGen.eval a b TCGen.b = (c8497 a b) := rfl
theorem p44063 : (c8497 a b) * TCGen.eval a b TCGen.B = (c8496 a b) := tc_inv a b (p44062 a b)
theorem p44064 : (c8497 a b) * TCGen.eval a b TCGen.a = (c8498 a b) := rfl
theorem p44065 : (c8498 a b) * TCGen.eval a b TCGen.A = (c8497 a b) := tc_inv a b (p44064 a b)
theorem p44066 : (c8498 a b) * TCGen.eval a b TCGen.B = (c800 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p2520 a b)) (p10447 a b)) (p8197 a b)) (p8224 a b)) (p10390 a b)) (p10413 a b)) (p44056 a b)) (p44058 a b)) (p44060 a b)) (p44062 a b)) (p44064 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p1136 a b)) (p2259 a b)) (p2352 a b)) (p2350 a b)) rfl
theorem p44067 : (c800 a b) * TCGen.eval a b TCGen.b = (c8498 a b) := tc_inv a b (p44066 a b)
theorem p44068 : (c3776 a b) * TCGen.eval a b TCGen.b = (c8499 a b) := rfl
theorem p44069 : (c8499 a b) * TCGen.eval a b TCGen.B = (c3776 a b) := tc_inv a b (p44068 a b)
theorem p44070 : (c8499 a b) * TCGen.eval a b TCGen.A = (c8500 a b) := rfl
theorem p44071 : (c8500 a b) * TCGen.eval a b TCGen.a = (c8499 a b) := tc_inv a b (p44070 a b)
theorem p44072 : (c8500 a b) * TCGen.eval a b TCGen.b = (c8501 a b) := rfl
theorem p44073 : (c8501 a b) * TCGen.eval a b TCGen.B = (c8500 a b) := tc_inv a b (p44072 a b)
theorem p44074 : (c8501 a b) * TCGen.eval a b TCGen.a = (c8502 a b) := rfl
theorem p44075 : (c8502 a b) * TCGen.eval a b TCGen.A = (c8501 a b) := tc_inv a b (p44074 a b)
theorem p44076 : (c8502 a b) * TCGen.eval a b TCGen.b = (c8459 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p2520 a b)) (p10447 a b)) (p20931 a b)) (p40897 a b)) (p43643 a b)) (p44068 a b)) (p44070 a b)) (p44072 a b)) (p44074 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p1135 a b)) (p3439 a b)) (p3456 a b)) (p27189 a b)) (p13378 a b)) (p43742 a b)) rfl
theorem p44077 : (c8459 a b) * TCGen.eval a b TCGen.B = (c8502 a b) := tc_inv a b (p44076 a b)
theorem p44078 : (c8357 a b) * TCGen.eval a b TCGen.b = (c8503 a b) := rfl
theorem p44079 : (c8503 a b) * TCGen.eval a b TCGen.B = (c8357 a b) := tc_inv a b (p44078 a b)
theorem p44080 : (c8503 a b) * TCGen.eval a b TCGen.b = (c8504 a b) := rfl
theorem p44081 : (c8504 a b) * TCGen.eval a b TCGen.B = (c8503 a b) := tc_inv a b (p44080 a b)
theorem p44082 : (c8504 a b) * TCGen.eval a b TCGen.a = (c8505 a b) := rfl
theorem p44083 : (c8505 a b) * TCGen.eval a b TCGen.A = (c8504 a b) := tc_inv a b (p44082 a b)
theorem p44084 : (c8505 a b) * TCGen.eval a b TCGen.b = (c879 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p2520 a b)) (p10447 a b)) (p8196 a b)) (p10672 a b)) (p42918 a b)) (p42920 a b)) (p44078 a b)) (p44080 a b)) (p44082 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c413 a b)) (p1135 a b)) (p1140 a b)) (p1799 a b)) (p2259 a b)) (p2352 a b)) (p2570 a b)) rfl
theorem p44085 : (c879 a b) * TCGen.eval a b TCGen.B = (c8505 a b) := tc_inv a b (p44084 a b)
theorem p44086 : (c8356 a b) * TCGen.eval a b TCGen.a = (c8506 a b) := rfl
theorem p44087 : (c8506 a b) * TCGen.eval a b TCGen.A = (c8356 a b) := tc_inv a b (p44086 a b)
theorem p44089 : (c5406 a b) * TCGen.eval a b TCGen.B = (c8507 a b) := rfl
theorem p44090 : (c8507 a b) * TCGen.eval a b TCGen.b = (c5406 a b) := tc_inv a b (p44089 a b)
theorem p44092 : (c5427 a b) * TCGen.eval a b TCGen.b = (c8508 a b) := rfl
theorem p44094 : (c8508 a b) * TCGen.eval a b TCGen.a = (c8493 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c414 a b)) (p1795 a b)) (p1904 a b)) (p1906 a b)) (p1908 a b)) (p21036 a b)) (p44092 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c414 a b)) (p1137 a b)) (p2265 a b)) (p2246 a b)) (p43969 a b)) (p43955 a b)) rfl
theorem p44096 : (c5400 a b) * TCGen.eval a b TCGen.a = (c8509 a b) := rfl
theorem p44097 : (c8509 a b) * TCGen.eval a b TCGen.A = (c5400 a b) := tc_inv a b (p44096 a b)
theorem p44098 : (c8509 a b) * TCGen.eval a b TCGen.b = (c8510 a b) := rfl
theorem p44100 : (c8510 a b) * TCGen.eval a b TCGen.a = (c8489 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c414 a b)) (p1795 a b)) (p1904 a b)) (p20730 a b)) (p2582 a b)) (p36195 a b)) (p36191 a b)) (p44096 a b)) (p44098 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c414 a b)) (p1137 a b)) (p2265 a b)) (p2246 a b)) (p20921 a b)) (p10669 a b)) (p20698 a b)) (p43929 a b)) rfl
theorem p44102 : (c800 a b) * TCGen.eval a b TCGen.B = (c8511 a b) := rfl
theorem p44103 : (c8511 a b) * TCGen.eval a b TCGen.b = (c800 a b) := tc_inv a b (p44102 a b)
theorem p44104 : (c8511 a b) * TCGen.eval a b TCGen.a = (c6631 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c414 a b)) (p1795 a b)) (p1904 a b)) (p20730 a b)) (p2352 a b)) (p20769 a b)) (p20771 a b)) (p2347 a b)) (p44102 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c414 a b)) (p1798 a b)) (p10746 a b)) (p19412 a b)) (p18833 a b)) (p10619 a b)) (p19942 a b)) (p27152 a b)) rfl
theorem p44106 : (c890 a b) * TCGen.eval a b TCGen.A = (c8512 a b) := rfl
theorem p44107 : (c8512 a b) * TCGen.eval a b TCGen.a = (c890 a b) := tc_inv a b (p44106 a b)
theorem p44109 : (c2398 a b) * TCGen.eval a b TCGen.B = (c8513 a b) := rfl
theorem p44111 : (c8513 a b) * TCGen.eval a b TCGen.a = (c8514 a b) := rfl
theorem p44112 : (c8514 a b) * TCGen.eval a b TCGen.A = (c8513 a b) := tc_inv a b (p44111 a b)
theorem p44113 : (c8514 a b) * TCGen.eval a b TCGen.b = (c8515 a b) := rfl
theorem p44114 : (c8515 a b) * TCGen.eval a b TCGen.B = (c8514 a b) := tc_inv a b (p44113 a b)
theorem p44115 : (c8515 a b) * TCGen.eval a b TCGen.a = (c8483 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c414 a b)) (p1795 a b)) (p1789 a b)) (p342 a b)) (p2196 a b)) (p2198 a b)) (p2506 a b)) (p22249 a b)) (p44109 a b)) (p44111 a b)) (p44113 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c414 a b)) (p1798 a b)) (p10746 a b)) (p20067 a b)) (p34311 a b)) (p43905 a b)) rfl
theorem p44116 : (c8483 a b) * TCGen.eval a b TCGen.A = (c8515 a b) := tc_inv a b (p44115 a b)
theorem p44117 : (c7111 a b) * TCGen.eval a b TCGen.a = (c801 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c415 a b)) (p2146 a b)) (p10619 a b)) (p10621 a b)) (p28415 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c415 a b)) (p1799 a b)) (p2259 a b)) (p2352 a b)) rfl
theorem p44118 : (c7111 a b) = (c800 a b) := tc_col_i a b (p44117 a b) (p2350 a b) rfl
theorem p44119 : (c800 a b) = (c7111 a b) := tc_sym (p44118 a b)
theorem p44120 : (c7111 a b) = (c800 a b) := tc_sym (p44119 a b)
theorem p44121 : (c800 a b) = (c7111 a b) := tc_sym (p44120 a b)
theorem p44122 : (c799 a b) = (c7170 a b) := tc_col a b (p44121 a b) (p2348 a b) (p30444 a b)
theorem p44123 : (c7170 a b) = (c799 a b) := tc_sym (p44122 a b)
theorem p44124 : (c800 a b) = (c7111 a b) := tc_sym (p44120 a b)
theorem p44125 : (c8498 a b) = (c4362 a b) := tc_col a b (p44124 a b) (p44067 a b) (p39669 a b)
theorem p44126 : (c4362 a b) = (c8498 a b) := tc_sym (p44125 a b)
theorem p44127 : (c8498 a b) = (c4362 a b) := tc_sym (p44126 a b)
theorem p44128 : (c800 a b) = (c7111 a b) := tc_sym (p44120 a b)
theorem p44129 : (c8511 a b) = (c3270 a b) := tc_col a b (p44128 a b) (p44102 a b) (p28416 a b)
theorem p44130 : (c3270 a b) = (c8511 a b) := tc_sym (p44129 a b)
theorem p44131 : (c8511 a b) = (c3270 a b) := tc_sym (p44130 a b)
theorem p44132 : (c799 a b) = (c7170 a b) := tc_sym (p44123 a b)
theorem p44133 : (c799 a b) * TCGen.eval a b TCGen.b = (c7171 a b) := tc_cong a b (p44132 a b) (p30446 a b) rfl
theorem p44134 : (c7171 a b) * TCGen.eval a b TCGen.B = (c799 a b) := tc_inv a b (p44133 a b)
theorem p44135 : (c4362 a b) = (c8498 a b) := tc_sym (p44127 a b)
theorem p44136 : (c4362 a b) * TCGen.eval a b TCGen.A = (c8497 a b) := tc_cong a b (p44135 a b) (p44065 a b) rfl
theorem p44137 : (c8497 a b) * TCGen.eval a b TCGen.a = (c4362 a b) := tc_inv a b (p44136 a b)
theorem p44138 : (c4362 a b) = (c8498 a b) := tc_sym (p44127 a b)
theorem p44139 : (c4362 a b) * TCGen.eval a b TCGen.B = (c800 a b) := tc_cong a b (p44138 a b) (p44066 a b) rfl
theorem p44140 : (c800 a b) * TCGen.eval a b TCGen.b = (c4362 a b) := tc_inv a b (p44139 a b)
theorem p44141 : (c3270 a b) = (c8511 a b) := tc_sym (p44131 a b)
theorem p44142 : (c4354 a b) = (c6631 a b) := tc_col a b (p44141 a b) (p19956 a b) (p44104 a b)
theorem p44143 : (c6631 a b) = (c4354 a b) := tc_sym (p44142 a b)
theorem p44144 : (c3270 a b) = (c8511 a b) := tc_sym (p44131 a b)
theorem p44145 : (c3270 a b) * TCGen.eval a b TCGen.b = (c800 a b) := tc_cong a b (p44144 a b) (p44103 a b) rfl
theorem p44146 : (c800 a b) * TCGen.eval a b TCGen.B = (c3270 a b) := tc_inv a b (p44145 a b)
theorem p44147 : (c4354 a b) = (c6631 a b) := tc_sym (p44143 a b)
theorem p44148 : (c4354 a b) * TCGen.eval a b TCGen.a = (c4338 a b) := tc_cong a b (p44147 a b) (p27153 a b) rfl
theorem p44149 : (c4338 a b) * TCGen.eval a b TCGen.A = (c4354 a b) := tc_inv a b (p44148 a b)
theorem p44150 : (c4354 a b) = (c6631 a b) := tc_sym (p44143 a b)
theorem p44151 : (c4355 a b) = (c6632 a b) := tc_col a b (p44150 a b) (p14881 a b) (p26528 a b)
theorem p44152 : (c6632 a b) = (c4355 a b) := tc_sym (p44151 a b)
theorem p44153 : (c4355 a b) = (c6632 a b) := tc_sym (p44152 a b)
theorem p44154 : (c4355 a b) * TCGen.eval a b TCGen.a = (c6633 a b) := tc_cong a b (p44153 a b) (p26530 a b) rfl
theorem p44155 : (c6633 a b) * TCGen.eval a b TCGen.A = (c4355 a b) := tc_inv a b (p44154 a b)
theorem p44156 : (c4355 a b) = (c6632 a b) := tc_sym (p44152 a b)
theorem p44157 : (c5250 a b) = (c6942 a b) := tc_col a b (p44156 a b) (p19970 a b) (p41359 a b)
theorem p44158 : (c6942 a b) = (c5250 a b) := tc_sym (p44157 a b)
theorem p44159 : (c5250 a b) = (c6942 a b) := tc_sym (p44158 a b)
theorem p44160 : (c5250 a b) * TCGen.eval a b TCGen.A = (c6414 a b) := tc_cong a b (p44159 a b) (p29981 a b) rfl
theorem p44162 : (c8251 a b) * TCGen.eval a b TCGen.a = (c7743 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c415 a b)) (p2146 a b)) (p18832 a b)) (p19411 a b)) (p20067 a b)) (p20065 a b)) (p42559 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c415 a b)) (p1141 a b)) (p1133 a b)) (p1113 a b)) (p19768 a b)) (p3441 a b)) (p19786 a b)) (p13742 a b)) (p10365 a b)) (p42899 a b)) rfl
theorem p44163 : (c8251 a b) = (c7937 a b) := tc_col_i a b (p44162 a b) (p39042 a b) rfl
theorem p44164 : (c7937 a b) = (c8251 a b) := tc_sym (p44163 a b)
theorem p44165 : (c8251 a b) = (c7937 a b) := tc_sym (p44164 a b)
theorem p44166 : (c7937 a b) = (c8251 a b) := tc_sym (p44165 a b)
theorem p44167 : (c7937 a b) * TCGen.eval a b TCGen.A = (c5296 a b) := tc_cong a b (p44166 a b) (p42560 a b) rfl
theorem p44169 : (c7937 a b) = (c8251 a b) := tc_sym (p44165 a b)
theorem p44170 : (c7556 a b) = (c8177 a b) := tc_col a b (p44169 a b) (p39040 a b) (p42667 a b)
theorem p44171 : (c8177 a b) = (c7556 a b) := tc_sym (p44170 a b)
theorem p44172 : (c7556 a b) = (c8177 a b) := tc_sym (p44171 a b)
theorem p44173 : (c7556 a b) * TCGen.eval a b TCGen.a = (c4356 a b) := tc_cong a b (p44172 a b) (p42663 a b) rfl
theorem p44174 : (c4356 a b) * TCGen.eval a b TCGen.A = (c7556 a b) := tc_inv a b (p44173 a b)
theorem p44175 : (c7556 a b) = (c8177 a b) := tc_sym (p44171 a b)
theorem p44176 : (c7555 a b) = (c8176 a b) := tc_col a b (p44175 a b) (p33355 a b) (p41769 a b)
theorem p44177 : (c8176 a b) = (c7555 a b) := tc_sym (p44176 a b)
theorem p44178 : (c7555 a b) = (c8176 a b) := tc_sym (p44177 a b)
theorem p44179 : (c7555 a b) * TCGen.eval a b TCGen.a = (c1138 a b) := tc_cong a b (p44178 a b) (p41884 a b) rfl
theorem p44180 : (c1138 a b) * TCGen.eval a b TCGen.A = (c7555 a b) := tc_inv a b (p44179 a b)
theorem p44181 : (c8492 a b) * TCGen.eval a b TCGen.a = (c8516 a b) := rfl
theorem p44182 : (c8516 a b) * TCGen.eval a b TCGen.A = (c8492 a b) := tc_inv a b (p44181 a b)
theorem p44183 : (c8516 a b) * TCGen.eval a b TCGen.a = (c4094 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c415 a b)) (p2146 a b)) (p18832 a b)) (p4950 a b)) (p4955 a b)) (p14132 a b)) (p12992 a b)) (p16165 a b)) (p44055 a b)) (p44181 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c415 a b)) (p1799 a b)) (p1137 a b)) (p2265 a b)) (p2246 a b)) (p43969 a b)) (p13972 a b)) rfl
theorem p44184 : (c4094 a b) * TCGen.eval a b TCGen.A = (c8516 a b) := tc_inv a b (p44183 a b)
theorem p44185 : (c4737 a b) * TCGen.eval a b TCGen.A = (c8517 a b) := rfl
theorem p44186 : (c8517 a b) * TCGen.eval a b TCGen.a = (c4737 a b) := tc_inv a b (p44185 a b)
theorem p44187 : (c8517 a b) * TCGen.eval a b TCGen.b = (c8518 a b) := rfl
theorem p44188 : (c8518 a b) * TCGen.eval a b TCGen.B = (c8517 a b) := tc_inv a b (p44187 a b)
theorem p44189 : (c8518 a b) * TCGen.eval a b TCGen.a = (c8081 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c415 a b)) (p2146 a b)) (p10619 a b)) (p19942 a b)) (p30431 a b)) (p16091 a b)) (p16293 a b)) (p44185 a b)) (p44187 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c415 a b)) (p1799 a b)) (p1795 a b)) (p331 a b)) (p1336 a b)) (p1809 a b)) (p4801 a b)) (p40854 a b)) rfl
theorem p44190 : (c8081 a b) * TCGen.eval a b TCGen.A = (c8518 a b) := tc_inv a b (p44189 a b)
theorem p44191 : (c8505 a b) * TCGen.eval a b TCGen.B = (c766 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c415 a b)) (p2146 a b)) (p2144 a b)) (p19248 a b)) (p19946 a b)) (p10621 a b)) (p10623 a b)) (p19967 a b)) (p44139 a b)) (p2349 a b)) (p2570 a b)) (p44085 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c415 a b)) (p1141 a b)) (p1134 a b)) (p1136 a b)) (p2259 a b)) rfl
theorem p44192 : (c8505 a b) = (c884 a b) := tc_col_i a b (p44191 a b) (p2582 a b) rfl
theorem p44193 : (c884 a b) = (c8505 a b) := tc_sym (p44192 a b)
theorem p44194 : (c8505 a b) = (c884 a b) := tc_sym (p44193 a b)
theorem p44195 : (c884 a b) = (c8505 a b) := tc_sym (p44194 a b)
theorem p44196 : (c5406 a b) = (c8504 a b) := tc_col a b (p44195 a b) (p20976 a b) (p44083 a b)
theorem p44197 : (c8504 a b) = (c5406 a b) := tc_sym (p44196 a b)
theorem p44198 : (c884 a b) = (c8505 a b) := tc_sym (p44194 a b)
theorem p44199 : (c883 a b) = (c879 a b) := tc_col a b (p44198 a b) (p2580 a b) (p44084 a b)
theorem p44200 : (c879 a b) = (c883 a b) := tc_sym (p44199 a b)
theorem p44201 : (c883 a b) = (c879 a b) := tc_sym (p44200 a b)
theorem p44202 : (c5406 a b) = (c8504 a b) := tc_sym (p44197 a b)
theorem p44203 : (c8507 a b) = (c8503 a b) := tc_col a b (p44202 a b) (p44089 a b) (p44081 a b)
theorem p44204 : (c8503 a b) = (c8507 a b) := tc_sym (p44203 a b)
theorem p44205 : (c8507 a b) = (c8503 a b) := tc_sym (p44204 a b)
theorem p44206 : (c879 a b) = (c883 a b) := tc_sym (p44201 a b)
theorem p44207 : (c2573 a b) = (c2567 a b) := tc_col a b (p44206 a b) (p20749 a b) (p20746 a b)
theorem p44208 : (c2567 a b) = (c2573 a b) := tc_sym (p44207 a b)
theorem p44209 : (c2573 a b) = (c2567 a b) := tc_sym (p44208 a b)
theorem p44210 : (c879 a b) = (c883 a b) := tc_sym (p44201 a b)
theorem p44211 : (c878 a b) = (c882 a b) := tc_col a b (p44210 a b) (p2568 a b) (p2578 a b)
theorem p44212 : (c882 a b) = (c878 a b) := tc_sym (p44211 a b)
theorem p44213 : (c879 a b) = (c883 a b) := tc_sym (p44201 a b)
theorem p44214 : (c879 a b) * TCGen.eval a b TCGen.B = (c884 a b) := tc_cong a b (p44213 a b) (p2579 a b) rfl
theorem p44215 : (c884 a b) * TCGen.eval a b TCGen.b = (c879 a b) := tc_inv a b (p44214 a b)
theorem p44216 : (c8503 a b) = (c8507 a b) := tc_sym (p44205 a b)
theorem p44217 : (c8503 a b) * TCGen.eval a b TCGen.b = (c5406 a b) := tc_cong a b (p44216 a b) (p44090 a b) rfl
theorem p44218 : (c5406 a b) * TCGen.eval a b TCGen.B = (c8503 a b) := tc_inv a b (p44217 a b)
theorem p44219 : (c2567 a b) = (c2573 a b) := tc_sym (p44209 a b)
theorem p44220 : (c881 a b) = (c877 a b) := tc_col a b (p44219 a b) (p29194 a b) (p29191 a b)
theorem p44221 : (c877 a b) = (c881 a b) := tc_sym (p44220 a b)
theorem p44222 : (c881 a b) = (c877 a b) := tc_sym (p44221 a b)
theorem p44223 : (c2567 a b) = (c2573 a b) := tc_sym (p44209 a b)
theorem p44224 : (c2567 a b) * TCGen.eval a b TCGen.A = (c879 a b) := tc_cong a b (p44223 a b) (p20750 a b) rfl
theorem p44225 : (c879 a b) * TCGen.eval a b TCGen.a = (c2567 a b) := tc_inv a b (p44224 a b)
theorem p44226 : (c878 a b) = (c882 a b) := tc_sym (p44212 a b)
theorem p44227 : (c878 a b) * TCGen.eval a b TCGen.b = (c8464 a b) := tc_cong a b (p44226 a b) (p43790 a b) rfl
theorem p44228 : (c8464 a b) * TCGen.eval a b TCGen.B = (c878 a b) := tc_inv a b (p44227 a b)
theorem p44229 : (c877 a b) = (c881 a b) := tc_sym (p44222 a b)
theorem p44230 : (c877 a b) * TCGen.eval a b TCGen.A = (c2567 a b) := tc_cong a b (p44229 a b) (p29193 a b) rfl
theorem p44231 : (c2567 a b) * TCGen.eval a b TCGen.a = (c877 a b) := tc_inv a b (p44230 a b)
theorem p44232 : (c877 a b) = (c881 a b) := tc_sym (p44222 a b)
theorem p44233 : (c877 a b) * TCGen.eval a b TCGen.b = (c880 a b) := tc_cong a b (p44232 a b) (p2574 a b) rfl
theorem p44234 : (c880 a b) * TCGen.eval a b TCGen.B = (c877 a b) := tc_inv a b (p44233 a b)
theorem p44235 : (c4318 a b) * TCGen.eval a b TCGen.a = (c8519 a b) := rfl
theorem p44236 : (c8519 a b) * TCGen.eval a b TCGen.A = (c4318 a b) := tc_inv a b (p44235 a b)
theorem p44237 : (c8519 a b) * TCGen.eval a b TCGen.b = (c8520 a b) := rfl
theorem p44238 : (c8520 a b) * TCGen.eval a b TCGen.B = (c8519 a b) := tc_inv a b (p44237 a b)
theorem p44239 : (c8520 a b) * TCGen.eval a b TCGen.b = (c1118 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c417 a b)) (p15782 a b)) (p264 a b)) (p2713 a b)) (p1425 a b)) (p1427 a b)) (p14788 a b)) (p44235 a b)) (p44237 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c417 a b)) (p15828 a b)) (p3312 a b)) (p3310 a b)) rfl
theorem p44240 : (c1118 a b) * TCGen.eval a b TCGen.B = (c8520 a b) := tc_inv a b (p44239 a b)
theorem p44241 : (c8519 a b) * TCGen.eval a b TCGen.B = (c6183 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c417 a b)) (p15782 a b)) (p15803 a b)) (p15805 a b)) (p1425 a b)) (p14778 a b)) (p15149 a b)) (p44235 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c417 a b)) (p15818 a b)) (p15764 a b)) (p3310 a b)) (p41088 a b)) rfl
theorem p44242 : (c6183 a b) * TCGen.eval a b TCGen.b = (c8519 a b) := tc_inv a b (p44241 a b)
theorem p44243 : (c4610 a b) * TCGen.eval a b TCGen.a = (c8521 a b) := rfl
theorem p44244 : (c8521 a b) * TCGen.eval a b TCGen.A = (c4610 a b) := tc_inv a b (p44243 a b)
theorem p44245 : (c8521 a b) * TCGen.eval a b TCGen.B = (c8522 a b) := rfl
theorem p44247 : (c8522 a b) * TCGen.eval a b TCGen.a = (c8523 a b) := rfl
theorem p44249 : (c8523 a b) * TCGen.eval a b TCGen.b = (c4979 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c417 a b)) (p15782 a b)) (p264 a b)) (p15373 a b)) (p15394 a b)) (p15396 a b)) (p15750 a b)) (p44243 a b)) (p44245 a b)) (p44247 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c417 a b)) (p15818 a b)) (p15814 a b)) (p34644 a b)) (p13302 a b)) (p21546 a b)) (p37225 a b)) rfl
theorem p44251 : (c4929 a b) * TCGen.eval a b TCGen.b = (c8524 a b) := rfl
theorem p44252 : (c8524 a b) * TCGen.eval a b TCGen.B = (c4929 a b) := tc_inv a b (p44251 a b)
theorem p44253 : (c8524 a b) * TCGen.eval a b TCGen.b = (c1548 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c419 a b)) (p1152 a b)) (p1154 a b)) (p1422 a b)) (p12733 a b)) (p12729 a b)) (p42875 a b)) (p44251 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c419 a b)) (p15805 a b)) (p2714 a b)) (p262 a b)) (p14988 a b)) (p15124 a b)) (p35597 a b)) (p19326 a b)) (p4720 a b)) rfl
theorem p44255 : (c5541 a b) * TCGen.eval a b TCGen.a = (c8525 a b) := rfl
theorem p44256 : (c8525 a b) * TCGen.eval a b TCGen.A = (c5541 a b) := tc_inv a b (p44255 a b)
theorem p44257 : (c8525 a b) * TCGen.eval a b TCGen.b = (c8526 a b) := rfl
theorem p44258 : (c8526 a b) * TCGen.eval a b TCGen.B = (c8525 a b) := tc_inv a b (p44257 a b)
theorem p44259 : (c8526 a b) * TCGen.eval a b TCGen.a = (c8527 a b) := rfl
theorem p44260 : (c8527 a b) * TCGen.eval a b TCGen.A = (c8526 a b) := tc_inv a b (p44259 a b)
theorem p44261 : (c8527 a b) * TCGen.eval a b TCGen.B = (c8528 a b) := rfl
theorem p44262 : (c8528 a b) * TCGen.eval a b TCGen.b = (c8527 a b) := tc_inv a b (p44261 a b)
theorem p44263 : (c8528 a b) * TCGen.eval a b TCGen.a = (c8529 a b) := rfl
theorem p44264 : (c8529 a b) * TCGen.eval a b TCGen.A = (c8528 a b) := tc_inv a b (p44263 a b)
theorem p44265 : (c8529 a b) * TCGen.eval a b TCGen.b = (c3198 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c419 a b)) (p1152 a b)) (p7463 a b)) (p15858 a b)) (p21691 a b)) (p44255 a b)) (p44257 a b)) (p44259 a b)) (p44261 a b)) (p44263 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c419 a b)) (p15802 a b)) (p15783 a b)) (p15828 a b)) (p3414 a b)) (p10209 a b)) (p15899 a b)) rfl
theorem p44266 : (c3198 a b) * TCGen.eval a b TCGen.B = (c8529 a b) := tc_inv a b (p44265 a b)
theorem p44267 : (c4973 a b) * TCGen.eval a b TCGen.b = (c8530 a b) := rfl
theorem p44268 : (c8530 a b) * TCGen.eval a b TCGen.B = (c4973 a b) := tc_inv a b (p44267 a b)
theorem p44269 : (c8530 a b) * TCGen.eval a b TCGen.a = (c8531 a b) := rfl
theorem p44270 : (c8531 a b) * TCGen.eval a b TCGen.A = (c8530 a b) := tc_inv a b (p44269 a b)
theorem p44271 : (c8531 a b) * TCGen.eval a b TCGen.b = (c8532 a b) := rfl
theorem p44272 : (c8532 a b) * TCGen.eval a b TCGen.B = (c8531 a b) := tc_inv a b (p44271 a b)
theorem p44273 : (c8532 a b) * TCGen.eval a b TCGen.A = (c4312 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c419 a b)) (p1152 a b)) (p7463 a b)) (p7461 a b)) (p18117 a b)) (p8787 a b)) (p9037 a b)) (p31063 a b)) (p44267 a b)) (p44269 a b)) (p44271 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c419 a b)) (p15805 a b)) (p1425 a b)) (p14778 a b)) (p14776 a b)) (p14774 a b)) rfl
theorem p44274 : (c4312 a b) * TCGen.eval a b TCGen.a = (c8532 a b) := tc_inv a b (p44273 a b)
theorem p44275 : (c5540 a b) * TCGen.eval a b TCGen.B = (c4597 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c419 a b)) (p1152 a b)) (p15836 a b)) (p21474 a b)) (p15862 a b)) (p15858 a b)) (p21691 a b)) (p21689 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c419 a b)) (p15802 a b)) (p264 a b)) (p2713 a b)) (p3268 a b)) (p3272 a b)) (p3270 a b)) (p3263 a b)) (p15721 a b)) rfl
theorem p44276 : (c5540 a b) = (c4596 a b) := tc_col_i a b (p44275 a b) (p15719 a b) rfl
theorem p44277 : (c4596 a b) = (c5540 a b) := tc_sym (p44276 a b)
theorem p44278 : (c5540 a b) = (c4596 a b) := tc_sym (p44277 a b)
theorem p44279 : (c4596 a b) = (c5540 a b) := tc_sym (p44278 a b)
theorem p44280 : (c8028 a b) = (c8029 a b) := tc_col a b (p44279 a b) (p40080 a b) (p39934 a b)
theorem p44281 : (c8029 a b) = (c8028 a b) := tc_sym (p44280 a b)
theorem p44285 : (c4596 a b) = (c5540 a b) := tc_sym (p44278 a b)
theorem p44286 : (c4596 a b) * TCGen.eval a b TCGen.b = (c5541 a b) := tc_cong a b (p44285 a b) (p21688 a b) rfl
theorem p44287 : (c5541 a b) * TCGen.eval a b TCGen.B = (c4596 a b) := tc_inv a b (p44286 a b)
theorem p44288 : (c8028 a b) = (c8029 a b) := tc_sym (p44281 a b)
theorem p44289 : (c5543 a b) = (c5538 a b) := tc_col a b (p44288 a b) (p39932 a b) (p39936 a b)
theorem p44290 : (c5538 a b) = (c5543 a b) := tc_sym (p44289 a b)
theorem p44291 : (c5543 a b) = (c5538 a b) := tc_sym (p44290 a b)
theorem p44292 : (c4595 a b) * TCGen.eval a b TCGen.A = (c5538 a b) := tc_cong a b rfl (p40086 a b) (p44291 a b)
theorem p44293 : (c5538 a b) * TCGen.eval a b TCGen.a = (c4595 a b) := tc_inv a b (p44292 a b)
theorem p44295 : (c5538 a b) = (c5543 a b) := tc_sym (p44291 a b)
theorem p44296 : (c5538 a b) * TCGen.eval a b TCGen.A = (c8028 a b) := tc_cong a b (p44295 a b) (p39933 a b) rfl
theorem p44297 : (c8028 a b) * TCGen.eval a b TCGen.a = (c5538 a b) := tc_inv a b (p44296 a b)
theorem p44298 : (c5538 a b) = (c5543 a b) := tc_sym (p44291 a b)
theorem p44299 : (c5538 a b) * TCGen.eval a b TCGen.b = (c5542 a b) := tc_cong a b (p44298 a b) (p21695 a b) rfl
theorem p44300 : (c5542 a b) * TCGen.eval a b TCGen.B = (c5538 a b) := tc_inv a b (p44299 a b)
theorem p44301 : (c5030 a b) * TCGen.eval a b TCGen.b = (c8533 a b) := rfl
theorem p44303 : (c8533 a b) * TCGen.eval a b TCGen.a = (c8534 a b) := rfl
theorem p44305 : (c8534 a b) * TCGen.eval a b TCGen.b = (c2976 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c420 a b)) (p1154 a b)) (p1422 a b)) (p12733 a b)) (p12729 a b)) (p31090 a b)) (p44301 a b)) (p44303 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c420 a b)) (p15836 a b)) (p21474 a b)) (p37211 a b)) (p37207 a b)) rfl
theorem p44306 : (c2976 a b) * TCGen.eval a b TCGen.B = (c8534 a b) := tc_inv a b (p44305 a b)
theorem p44307 : (c4817 a b) * TCGen.eval a b TCGen.a = (c8535 a b) := rfl
theorem p44308 : (c8535 a b) * TCGen.eval a b TCGen.A = (c4817 a b) := tc_inv a b (p44307 a b)
theorem p44309 : (c8535 a b) * TCGen.eval a b TCGen.B = (c8536 a b) := rfl
theorem p44311 : (c8536 a b) * TCGen.eval a b TCGen.B = (c7761 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c420 a b)) (p1154 a b)) (p1453 a b)) (p8363 a b)) (p12729 a b)) (p12491 a b)) (p31186 a b)) (p44307 a b)) (p44309 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c420 a b)) (p7463 a b)) (p15861 a b)) (p37211 a b)) rfl
theorem p44312 : (c7761 a b) * TCGen.eval a b TCGen.b = (c8536 a b) := tc_inv a b (p44311 a b)
theorem p44313 : (c8215 a b) * TCGen.eval a b TCGen.B = (c2345 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c420 a b)) (p1154 a b)) (p1320 a b)) (p15800 a b)) (p15805 a b)) (p1425 a b)) (p15156 a b)) (p35993 a b)) (p3266 a b)) (p15511 a b)) (p42152 a b)) (p41994 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c420 a b)) (p7463 a b)) (p7461 a b)) (p7459 a b)) (p7548 a b)) rfl
theorem p44314 : (c8215 a b) = (c4597 a b) := tc_col_i a b (p44313 a b) (p40078 a b) rfl
theorem p44315 : (c4597 a b) = (c8215 a b) := tc_sym (p44314 a b)
theorem p44316 : (c8215 a b) = (c4597 a b) := tc_sym (p44315 a b)
theorem p44317 : (c4597 a b) = (c8215 a b) := tc_sym (p44316 a b)
theorem p44318 : (c1100 a b) = (c8216 a b) := tc_col a b (p44317 a b) (p15720 a b) (p41996 a b)
theorem p44319 : (c8216 a b) = (c1100 a b) := tc_sym (p44318 a b)
theorem p44320 : (c4597 a b) = (c8215 a b) := tc_sym (p44316 a b)
theorem p44321 : (c8038 a b) = (c8214 a b) := tc_col a b (p44320 a b) (p40071 a b) (p41995 a b)
theorem p44322 : (c8214 a b) = (c8038 a b) := tc_sym (p44321 a b)
theorem p44323 : (c1100 a b) = (c8216 a b) := tc_sym (p44319 a b)
theorem p44324 : (c1051 a b) = (c8217 a b) := tc_col a b (p44323 a b) (p3264 a b) (p41998 a b)
theorem p44325 : (c8217 a b) = (c1051 a b) := tc_sym (p44324 a b)
theorem p44326 : (c8038 a b) = (c8214 a b) := tc_sym (p44322 a b)
theorem p44327 : (c8038 a b) * TCGen.eval a b TCGen.A = (c4558 a b) := tc_cong a b (p44326 a b) (p42153 a b) rfl
theorem p44328 : (c4558 a b) * TCGen.eval a b TCGen.a = (c8038 a b) := tc_inv a b (p44327 a b)
theorem p44329 : (c1051 a b) = (c8217 a b) := tc_sym (p44325 a b)
theorem p44330 : (c1052 a b) = (c5314 a b) := tc_col a b (p44329 a b) (p3121 a b) (p42000 a b)
theorem p44331 : (c5314 a b) = (c1052 a b) := tc_sym (p44330 a b)
theorem p44332 : (c1052 a b) = (c5314 a b) := tc_sym (p44331 a b)
theorem p44333 : (c1052 a b) * TCGen.eval a b TCGen.a = (c1099 a b) := tc_cong a b (p44332 a b) (p20294 a b) rfl
theorem p44334 : (c1099 a b) * TCGen.eval a b TCGen.A = (c1052 a b) := tc_inv a b (p44333 a b)
theorem p44335 : (c1052 a b) = (c5314 a b) := tc_sym (p44331 a b)
theorem p44336 : (c1053 a b) = (c5321 a b) := tc_col a b (p44335 a b) (p3123 a b) (p20313 a b)
theorem p44337 : (c5321 a b) = (c1053 a b) := tc_sym (p44336 a b)
theorem p44338 : (c1052 a b) = (c5314 a b) := tc_sym (p44331 a b)
theorem p44339 : (c1066 a b) = (c3766 a b) := tc_col a b (p44338 a b) (p3261 a b) (p23642 a b)
theorem p44340 : (c3766 a b) = (c1066 a b) := tc_sym (p44339 a b)
theorem p44341 : (c1053 a b) = (c5321 a b) := tc_sym (p44337 a b)
theorem p44342 : (c7358 a b) = (c8212 a b) := tc_col a b (p44341 a b) (p32217 a b) (p41989 a b)
theorem p44343 : (c8212 a b) = (c7358 a b) := tc_sym (p44342 a b)
theorem p44344 : (c1053 a b) = (c5321 a b) := tc_sym (p44337 a b)
theorem p44345 : (c1054 a b) = (c3765 a b) := tc_col a b (p44344 a b) (p3125 a b) (p32055 a b)
theorem p44346 : (c3765 a b) = (c1054 a b) := tc_sym (p44345 a b)
theorem p44347 : (c1066 a b) = (c3766 a b) := tc_sym (p44340 a b)
theorem p44348 : (c3751 a b) = (c3721 a b) := tc_col a b (p44347 a b) (p23644 a b) (p12439 a b)
theorem p44349 : (c3721 a b) = (c3751 a b) := tc_sym (p44348 a b)
theorem p44350 : (c3751 a b) = (c3721 a b) := tc_sym (p44349 a b)
theorem p44351 : (c7358 a b) = (c8212 a b) := tc_sym (p44343 a b)
theorem p44352 : (c7358 a b) * TCGen.eval a b TCGen.A = (c8211 a b) := tc_cong a b (p44351 a b) (p41987 a b) rfl
theorem p44353 : (c8211 a b) * TCGen.eval a b TCGen.a = (c7358 a b) := tc_inv a b (p44352 a b)
theorem p44354 : (c7358 a b) = (c8212 a b) := tc_sym (p44343 a b)
theorem p44355 : (c7357 a b) = (c8309 a b) := tc_col a b (p44354 a b) (p32215 a b) (p42485 a b)
theorem p44356 : (c8309 a b) = (c7357 a b) := tc_sym (p44355 a b)
theorem p44357 : (c1054 a b) = (c3765 a b) := tc_sym (p44346 a b)
theorem p44358 : (c3796 a b) = (c3764 a b) := tc_col a b (p44357 a b) (p32036 a b) (p12436 a b)
theorem p44359 : (c3764 a b) = (c3796 a b) := tc_sym (p44358 a b)
theorem p44360 : (c3796 a b) = (c3764 a b) := tc_sym (p44359 a b)
theorem p44361 : (c3721 a b) = (c3751 a b) := tc_sym (p44350 a b)
theorem p44362 : (c3417 a b) = (c3464 a b) := tc_col a b (p44361 a b) (p22399 a b) (p22463 a b)
theorem p44363 : (c3464 a b) = (c3417 a b) := tc_sym (p44362 a b)
theorem p44364 : (c3721 a b) = (c3751 a b) := tc_sym (p44350 a b)
theorem p44365 : (c3721 a b) * TCGen.eval a b TCGen.A = (c1066 a b) := tc_cong a b (p44364 a b) (p23645 a b) rfl
theorem p44366 : (c1066 a b) * TCGen.eval a b TCGen.a = (c3721 a b) := tc_inv a b (p44365 a b)
theorem p44367 : (c3721 a b) = (c3751 a b) := tc_sym (p44350 a b)
theorem p44368 : (c3757 a b) = (c7401 a b) := tc_col a b (p44367 a b) (p12418 a b) (p32687 a b)
theorem p44369 : (c7401 a b) = (c3757 a b) := tc_sym (p44368 a b)
theorem p44370 : (c7357 a b) = (c8309 a b) := tc_sym (p44356 a b)
theorem p44371 : (c7356 a b) = (c8310 a b) := tc_col a b (p44370 a b) (p32213 a b) (p42487 a b)
theorem p44372 : (c8310 a b) = (c7356 a b) := tc_sym (p44371 a b)
theorem p44373 : (c3764 a b) = (c3796 a b) := tc_sym (p44360 a b)
theorem p44374 : (c3764 a b) * TCGen.eval a b TCGen.a = (c1054 a b) := tc_cong a b (p44373 a b) (p32037 a b) rfl
theorem p44375 : (c1054 a b) * TCGen.eval a b TCGen.A = (c3764 a b) := tc_inv a b (p44374 a b)
theorem p44376 : (c3764 a b) = (c3796 a b) := tc_sym (p44360 a b)
theorem p44377 : (c7137 a b) = (c3795 a b) := tc_col a b (p44376 a b) (p29691 a b) (p12518 a b)
theorem p44378 : (c3795 a b) = (c7137 a b) := tc_sym (p44377 a b)
theorem p44379 : (c7137 a b) = (c3795 a b) := tc_sym (p44378 a b)
theorem p44380 : (c3417 a b) = (c3464 a b) := tc_sym (p44363 a b)
theorem p44381 : (c3418 a b) = (c3459 a b) := tc_col a b (p44380 a b) (p11042 a b) (p11178 a b)
theorem p44382 : (c3459 a b) = (c3418 a b) := tc_sym (p44381 a b)
theorem p44383 : (c3417 a b) = (c3464 a b) := tc_sym (p44363 a b)
theorem p44384 : (c3416 a b) = (c3461 a b) := tc_col a b (p44383 a b) (p11041 a b) (p22465 a b)
theorem p44385 : (c3461 a b) = (c3416 a b) := tc_sym (p44384 a b)
theorem p44386 : (c3757 a b) = (c7401 a b) := tc_sym (p44369 a b)
theorem p44387 : (c3757 a b) * TCGen.eval a b TCGen.a = (c7402 a b) := tc_cong a b (p44386 a b) (p32689 a b) rfl
theorem p44388 : (c7402 a b) * TCGen.eval a b TCGen.A = (c3757 a b) := tc_inv a b (p44387 a b)
theorem p44389 : (c7356 a b) = (c8310 a b) := tc_sym (p44372 a b)
theorem p44390 : (c7355 a b) = (c8311 a b) := tc_col a b (p44389 a b) (p32211 a b) (p42489 a b)
theorem p44391 : (c8311 a b) = (c7355 a b) := tc_sym (p44390 a b)
theorem p44392 : (c3795 a b) = (c7137 a b) := tc_sym (p44379 a b)
theorem p44393 : (c3794 a b) = (c7138 a b) := tc_col a b (p44392 a b) (p12516 a b) (p29693 a b)
theorem p44394 : (c7138 a b) = (c3794 a b) := tc_sym (p44393 a b)
theorem p44395 : (c3795 a b) = (c7137 a b) := tc_sym (p44379 a b)
theorem p44396 : (c3795 a b) * TCGen.eval a b TCGen.b = (c3764 a b) := tc_cong a b (p44395 a b) (p29692 a b) rfl
theorem p44397 : (c3764 a b) * TCGen.eval a b TCGen.B = (c3795 a b) := tc_inv a b (p44396 a b)
theorem p44398 : (c3418 a b) = (c3459 a b) := tc_sym (p44382 a b)
theorem p44399 : (c4119 a b) = (c3401 a b) := tc_col a b (p44398 a b) (p22383 a b) (p11164 a b)
theorem p44400 : (c3401 a b) = (c4119 a b) := tc_sym (p44399 a b)
theorem p44401 : (c4119 a b) = (c3401 a b) := tc_sym (p44400 a b)
theorem p44405 : (c3416 a b) = (c3461 a b) := tc_sym (p44385 a b)
theorem p44406 : (c3810 a b) = (c3462 a b) := tc_col a b (p44405 a b) (p22410 a b) (p11169 a b)
theorem p44407 : (c3462 a b) = (c3810 a b) := tc_sym (p44406 a b)
theorem p44408 : (c3810 a b) = (c3462 a b) := tc_sym (p44407 a b)
theorem p44409 : (c7355 a b) = (c8311 a b) := tc_sym (p44391 a b)
theorem p44410 : (c8276 a b) = (c8312 a b) := tc_col a b (p44409 a b) (p42364 a b) (p42491 a b)
theorem p44411 : (c8312 a b) = (c8276 a b) := tc_sym (p44410 a b)
theorem p44412 : (c3794 a b) = (c7138 a b) := tc_sym (p44394 a b)
theorem p44413 : (c3794 a b) * TCGen.eval a b TCGen.b = (c2538 a b) := tc_cong a b (p44412 a b) (p29695 a b) rfl
theorem p44414 : (c2538 a b) * TCGen.eval a b TCGen.B = (c3794 a b) := tc_inv a b (p44413 a b)
theorem p44415 : (c3794 a b) = (c7138 a b) := tc_sym (p44394 a b)
theorem p44416 : (c3793 a b) = (c8267 a b) := tc_col a b (p44415 a b) (p12514 a b) (p42340 a b)
theorem p44417 : (c8267 a b) = (c3793 a b) := tc_sym (p44416 a b)
theorem p44418 : (c3401 a b) = (c4119 a b) := tc_sym (p44401 a b)
theorem p44419 : (c3401 a b) * TCGen.eval a b TCGen.a = (c3418 a b) := tc_cong a b (p44418 a b) (p22384 a b) rfl
theorem p44420 : (c3418 a b) * TCGen.eval a b TCGen.A = (c3401 a b) := tc_inv a b (p44419 a b)
theorem p44421 : (c3401 a b) = (c4119 a b) := tc_sym (p44401 a b)
theorem p44422 : (c7241 a b) = (c4118 a b) := tc_col a b (p44421 a b) (p31259 a b) (p14034 a b)
theorem p44423 : (c4118 a b) = (c7241 a b) := tc_sym (p44422 a b)
theorem p44424 : (c7241 a b) = (c4118 a b) := tc_sym (p44423 a b)
theorem p44425 : (c3462 a b) = (c3810 a b) := tc_sym (p44408 a b)
theorem p44426 : (c3462 a b) * TCGen.eval a b TCGen.A = (c3416 a b) := tc_cong a b (p44425 a b) (p22411 a b) rfl
theorem p44427 : (c3416 a b) * TCGen.eval a b TCGen.a = (c3462 a b) := tc_inv a b (p44426 a b)
theorem p44428 : (c3462 a b) = (c3810 a b) := tc_sym (p44408 a b)
theorem p44429 : (c5168 a b) = (c4086 a b) := tc_col a b (p44428 a b) (p22449 a b) (p13914 a b)
theorem p44430 : (c4086 a b) = (c5168 a b) := tc_sym (p44429 a b)
theorem p44431 : (c5168 a b) = (c4086 a b) := tc_sym (p44430 a b)
theorem p44432 : (c8276 a b) = (c8312 a b) := tc_sym (p44411 a b)
theorem p44433 : (c8276 a b) * TCGen.eval a b TCGen.b = (c8313 a b) := tc_cong a b (p44432 a b) (p42493 a b) rfl
theorem p44435 : (c3793 a b) = (c8267 a b) := tc_sym (p44417 a b)
theorem p44436 : (c3792 a b) = (c8266 a b) := tc_col a b (p44435 a b) (p12512 a b) (p42338 a b)
theorem p44437 : (c8266 a b) = (c3792 a b) := tc_sym (p44436 a b)
theorem p44438 : (c4118 a b) = (c7241 a b) := tc_sym (p44424 a b)
theorem p44439 : (c4117 a b) = (c8369 a b) := tc_col a b (p44438 a b) (p14032 a b) (p42986 a b)
theorem p44440 : (c8369 a b) = (c4117 a b) := tc_sym (p44439 a b)
theorem p44441 : (c4118 a b) = (c7241 a b) := tc_sym (p44424 a b)
theorem p44442 : (c4118 a b) * TCGen.eval a b TCGen.b = (c3401 a b) := tc_cong a b (p44441 a b) (p31260 a b) rfl
theorem p44443 : (c3401 a b) * TCGen.eval a b TCGen.B = (c4118 a b) := tc_inv a b (p44442 a b)
theorem p44444 : (c4118 a b) = (c7241 a b) := tc_sym (p44424 a b)
theorem p44445 : (c4118 a b) * TCGen.eval a b TCGen.B = (c7242 a b) := tc_cong a b (p44444 a b) (p31261 a b) rfl
theorem p44446 : (c7242 a b) * TCGen.eval a b TCGen.b = (c4118 a b) := tc_inv a b (p44445 a b)
theorem p44447 : (c4086 a b) = (c5168 a b) := tc_sym (p44431 a b)
theorem p44448 : (c4085 a b) = (c5167 a b) := tc_col a b (p44447 a b) (p13912 a b) (p18511 a b)
theorem p44449 : (c5167 a b) = (c4085 a b) := tc_sym (p44448 a b)
theorem p44450 : (c4086 a b) = (c5168 a b) := tc_sym (p44431 a b)
theorem p44451 : (c4086 a b) * TCGen.eval a b TCGen.b = (c3462 a b) := tc_cong a b (p44450 a b) (p22450 a b) rfl
theorem p44452 : (c3462 a b) * TCGen.eval a b TCGen.B = (c4086 a b) := tc_inv a b (p44451 a b)
theorem p44453 : (c3792 a b) = (c8266 a b) := tc_sym (p44437 a b)
theorem p44454 : (c3792 a b) * TCGen.eval a b TCGen.A = (c8265 a b) := tc_cong a b (p44453 a b) (p42336 a b) rfl
theorem p44455 : (c8265 a b) * TCGen.eval a b TCGen.a = (c3792 a b) := tc_inv a b (p44454 a b)
theorem p44456 : (c4117 a b) = (c8369 a b) := tc_sym (p44440 a b)
theorem p44457 : (c4117 a b) * TCGen.eval a b TCGen.A = (c8367 a b) := tc_cong a b (p44456 a b) (p42970 a b) rfl
theorem p44458 : (c8367 a b) * TCGen.eval a b TCGen.a = (c4117 a b) := tc_inv a b (p44457 a b)
theorem p44459 : (c4117 a b) = (c8369 a b) := tc_sym (p44440 a b)
theorem p44460 : (c4117 a b) * TCGen.eval a b TCGen.B = (c8362 a b) := tc_cong a b (p44459 a b) (p42984 a b) rfl
theorem p44461 : (c8362 a b) * TCGen.eval a b TCGen.b = (c4117 a b) := tc_inv a b (p44460 a b)
theorem p44462 : (c4085 a b) = (c5167 a b) := tc_sym (p44449 a b)
theorem p44463 : (c4085 a b) * TCGen.eval a b TCGen.b = (c5166 a b) := tc_cong a b (p44462 a b) (p18509 a b) rfl
theorem p44464 : (c5166 a b) * TCGen.eval a b TCGen.B = (c4085 a b) := tc_inv a b (p44463 a b)
theorem p44465 : (c7860 a b) * TCGen.eval a b TCGen.a = (c8537 a b) := rfl
theorem p44467 : (c8537 a b) * TCGen.eval a b TCGen.b = (c8538 a b) := rfl
theorem p44469 : (c8538 a b) * TCGen.eval a b TCGen.a = (c8539 a b) := rfl
theorem p44471 : (c8539 a b) * TCGen.eval a b TCGen.B = (c7989 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c420 a b)) (p1154 a b)) (p1422 a b)) (p1439 a b)) (p37607 a b)) (p44465 a b)) (p44467 a b)) (p44469 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c420 a b)) (p7463 a b)) (p7461 a b)) (p18120 a b)) (p18109 a b)) (p29111 a b)) (p29104 a b)) (p15588 a b)) (p39757 a b)) rfl
theorem p44473 : (c1534 a b) * TCGen.eval a b TCGen.b = (c8540 a b) := rfl
theorem p44475 : (c8540 a b) * TCGen.eval a b TCGen.a = (c7723 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c420 a b)) (p1154 a b)) (p1422 a b)) (p1420 a b)) (p1416 a b)) (p1347 a b)) (p12029 a b)) (p12025 a b)) (p44473 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c420 a b)) (p15836 a b)) (p34675 a b)) (p5588 a b)) (p38793 a b)) (p38756 a b)) (p33900 a b)) (p34202 a b)) rfl
theorem p44476 : (c7723 a b) * TCGen.eval a b TCGen.A = (c8540 a b) := tc_inv a b (p44475 a b)
theorem p44477 : (c3850 a b) * TCGen.eval a b TCGen.A = (c8541 a b) := rfl
theorem p44478 : (c8541 a b) * TCGen.eval a b TCGen.a = (c3850 a b) := tc_inv a b (p44477 a b)
theorem p44479 : (c8541 a b) * TCGen.eval a b TCGen.B = (c8542 a b) := rfl
theorem p44480 : (c8542 a b) * TCGen.eval a b TCGen.b = (c8541 a b) := tc_inv a b (p44479 a b)
theorem p44481 : (c8542 a b) * TCGen.eval a b TCGen.a = (c8543 a b) := rfl
theorem p44482 : (c8543 a b) * TCGen.eval a b TCGen.A = (c8542 a b) := tc_inv a b (p44481 a b)
theorem p44483 : (c8543 a b) * TCGen.eval a b TCGen.b = (c8544 a b) := rfl
theorem p44484 : (c8544 a b) * TCGen.eval a b TCGen.B = (c8543 a b) := tc_inv a b (p44483 a b)
theorem p44485 : (c8544 a b) * TCGen.eval a b TCGen.A = (c8545 a b) := rfl
theorem p44486 : (c8545 a b) * TCGen.eval a b TCGen.a = (c8544 a b) := tc_inv a b (p44485 a b)
theorem p44487 : (c8545 a b) * TCGen.eval a b TCGen.B = (c8546 a b) := rfl
theorem p44488 : (c8546 a b) * TCGen.eval a b TCGen.b = (c8545 a b) := tc_inv a b (p44487 a b)
theorem p44489 : (c8546 a b) * TCGen.eval a b TCGen.a = (c5541 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c420 a b)) (p1154 a b)) (p1422 a b)) (p1420 a b)) (p12715 a b)) (p12737 a b)) (p12739 a b)) (p44477 a b)) (p44479 a b)) (p44481 a b)) (p44483 a b)) (p44485 a b)) (p44487 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c420 a b)) (p7463 a b)) (p15858 a b)) (p21691 a b)) rfl
theorem p44490 : (c5541 a b) * TCGen.eval a b TCGen.A = (c8546 a b) := tc_inv a b (p44489 a b)
theorem p44491 : (c7861 a b) * TCGen.eval a b TCGen.B = (c514 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c420 a b)) (p1154 a b)) (p1453 a b)) (p8363 a b)) (p12732 a b)) (p1439 a b)) (p37607 a b)) (p37609 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c420 a b)) (p7463 a b)) (p15861 a b)) (p21473 a b)) (p6003 a b)) (p39672 a b)) (p16459 a b)) (p38910 a b)) (p37403 a b)) rfl
theorem p44492 : (c7861 a b) = (c4838 a b) := tc_col_i a b (p44491 a b) (p38976 a b) rfl
theorem p44493 : (c4838 a b) = (c7861 a b) := tc_sym (p44492 a b)
theorem p44494 : (c7861 a b) = (c4838 a b) := tc_sym (p44493 a b)
theorem p44495 : (c4838 a b) = (c7861 a b) := tc_sym (p44494 a b)
theorem p44496 : (c7823 a b) = (c3171 a b) := tc_col a b (p44495 a b) (p38966 a b) (p40809 a b)
theorem p44497 : (c3171 a b) = (c7823 a b) := tc_sym (p44496 a b)
theorem p44498 : (c7823 a b) = (c3171 a b) := tc_sym (p44497 a b)
theorem p44499 : (c4838 a b) = (c7861 a b) := tc_sym (p44494 a b)
theorem p44500 : (c7866 a b) = (c7860 a b) := tc_col a b (p44499 a b) (p38972 a b) (p37610 a b)
theorem p44501 : (c7860 a b) = (c7866 a b) := tc_sym (p44500 a b)
theorem p44502 : (c7866 a b) = (c7860 a b) := tc_sym (p44501 a b)
theorem p44506 : (c3171 a b) = (c7823 a b) := tc_sym (p44498 a b)
theorem p44507 : (c3171 a b) * TCGen.eval a b TCGen.A = (c4838 a b) := tc_cong a b (p44506 a b) (p38967 a b) rfl
theorem p44508 : (c4838 a b) * TCGen.eval a b TCGen.a = (c3171 a b) := tc_inv a b (p44507 a b)
theorem p44509 : (c3171 a b) = (c7823 a b) := tc_sym (p44498 a b)
theorem p44510 : (c3171 a b) * TCGen.eval a b TCGen.b = (c4808 a b) := tc_cong a b (p44509 a b) (p37431 a b) rfl
theorem p44511 : (c4808 a b) * TCGen.eval a b TCGen.B = (c3171 a b) := tc_inv a b (p44510 a b)
theorem p44512 : (c3171 a b) = (c7823 a b) := tc_sym (p44498 a b)
theorem p44513 : (c3170 a b) = (c7865 a b) := tc_col a b (p44512 a b) (p10330 a b) (p37620 a b)
theorem p44514 : (c7865 a b) = (c3170 a b) := tc_sym (p44513 a b)
theorem p44515 : (c7860 a b) = (c7866 a b) := tc_sym (p44502 a b)
theorem p44516 : (c7860 a b) * TCGen.eval a b TCGen.B = (c4838 a b) := tc_cong a b (p44515 a b) (p38973 a b) rfl
theorem p44518 : (c3170 a b) = (c7865 a b) := tc_sym (p44514 a b)
theorem p44519 : (c7873 a b) = (c7871 a b) := tc_col a b (p44518 a b) (p40799 a b) (p37695 a b)
theorem p44520 : (c7871 a b) = (c7873 a b) := tc_sym (p44519 a b)
theorem p44521 : (c7873 a b) = (c7871 a b) := tc_sym (p44520 a b)
theorem p44522 : (c7871 a b) = (c7873 a b) := tc_sym (p44521 a b)
theorem p44523 : (c7871 a b) * TCGen.eval a b TCGen.a = (c3170 a b) := tc_cong a b (p44522 a b) (p40800 a b) rfl
theorem p44524 : (c3170 a b) * TCGen.eval a b TCGen.A = (c7871 a b) := tc_inv a b (p44523 a b)
theorem p44525 : (c7871 a b) = (c7873 a b) := tc_sym (p44521 a b)
theorem p44526 : (c7871 a b) * TCGen.eval a b TCGen.b = (c1437 a b) := tc_cong a b (p44525 a b) (p38591 a b) rfl
theorem p44527 : (c1437 a b) * TCGen.eval a b TCGen.B = (c7871 a b) := tc_inv a b (p44526 a b)
theorem p44528 : (c4623 a b) * TCGen.eval a b TCGen.a = (c8547 a b) := rfl
theorem p44529 : (c8547 a b) * TCGen.eval a b TCGen.A = (c4623 a b) := tc_inv a b (p44528 a b)
theorem p44530 : (c8547 a b) * TCGen.eval a b TCGen.a = (c3845 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c421 a b)) (p1320 a b)) (p15800 a b)) (p15805 a b)) (p1425 a b)) (p15156 a b)) (p36065 a b)) (p44528 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c421 a b)) (p1422 a b)) (p1420 a b)) (p1417 a b)) (p12690 a b)) rfl
theorem p44531 : (c3845 a b) * TCGen.eval a b TCGen.A = (c8547 a b) := tc_inv a b (p44530 a b)
theorem p44532 : (c8060 a b) * TCGen.eval a b TCGen.b = (c8548 a b) := rfl
theorem p44533 : (c8548 a b) * TCGen.eval a b TCGen.B = (c8060 a b) := tc_inv a b (p44532 a b)
theorem p44534 : (c8548 a b) * TCGen.eval a b TCGen.a = (c8549 a b) := rfl
theorem p44535 : (c8549 a b) * TCGen.eval a b TCGen.A = (c8548 a b) := tc_inv a b (p44534 a b)
theorem p44536 : (c8549 a b) * TCGen.eval a b TCGen.b = (c1463 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c421 a b)) (p1320 a b)) (p879 a b)) (p1355 a b)) (p8305 a b)) (p40107 a b)) (p40716 a b)) (p40718 a b)) (p44532 a b)) (p44534 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c421 a b)) (p1453 a b)) (p1455 a b)) (p19502 a b)) (p2915 a b)) (p31058 a b)) (p36927 a b)) rfl
theorem p44537 : (c1463 a b) * TCGen.eval a b TCGen.B = (c8549 a b) := tc_inv a b (p44536 a b)
theorem p44538 : (c3281 a b) * TCGen.eval a b TCGen.b = (c513 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c421 a b)) (p1320 a b)) (p879 a b)) (p1355 a b)) (p8295 a b)) (p40758 a b)) (p9528 a b)) (p9401 a b)) (p8482 a b)) (p1468 a b)) (p9392 a b)) (p9394 a b)) (p37189 a b)) (p10648 a b)) (path_step a b (path_step a b (path_nil a b (c421 a b)) (p1422 a b)) (p1439 a b)) rfl
theorem p44539 : (c3281 a b) = (c7860 a b) := tc_col_i a b (p44538 a b) (p37607 a b) rfl
theorem p44540 : (c7860 a b) = (c3281 a b) := tc_sym (p44539 a b)
theorem p44541 : (c3281 a b) = (c7860 a b) := tc_sym (p44540 a b)
theorem p44542 : (c3281 a b) * TCGen.eval a b TCGen.a = (c8537 a b) := tc_cong a b (p44541 a b) (p44465 a b) rfl
theorem p44543 : (c8537 a b) * TCGen.eval a b TCGen.A = (c3281 a b) := tc_inv a b (p44542 a b)
theorem p44544 : (c3281 a b) = (c7860 a b) := tc_sym (p44540 a b)
theorem p44545 : (c3281 a b) * TCGen.eval a b TCGen.b = (c513 a b) := tc_cong a b (p44544 a b) (p37608 a b) rfl
theorem p44546 : (c513 a b) * TCGen.eval a b TCGen.B = (c3281 a b) := tc_inv a b (p44545 a b)
theorem p44547 : (c3281 a b) = (c7860 a b) := tc_sym (p44540 a b)
theorem p44548 : (c3280 a b) = (c4838 a b) := tc_col a b (p44547 a b) (p10646 a b) (p44516 a b)
theorem p44549 : (c4838 a b) = (c3280 a b) := tc_sym (p44548 a b)
theorem p44550 : (c3280 a b) = (c4838 a b) := tc_sym (p44549 a b)
theorem p44551 : (c3280 a b) * TCGen.eval a b TCGen.a = (c3171 a b) := tc_cong a b (p44550 a b) (p44508 a b) rfl
theorem p44552 : (c3171 a b) * TCGen.eval a b TCGen.A = (c3280 a b) := tc_inv a b (p44551 a b)
theorem p44553 : (c3280 a b) = (c4838 a b) := tc_sym (p44549 a b)
theorem p44554 : (c3279 a b) = (c4837 a b) := tc_col a b (p44553 a b) (p10644 a b) (p16604 a b)
theorem p44555 : (c4837 a b) = (c3279 a b) := tc_sym (p44554 a b)
theorem p44556 : (c3280 a b) = (c4838 a b) := tc_sym (p44549 a b)
theorem p44557 : (c3280 a b) * TCGen.eval a b TCGen.B = (c514 a b) := tc_cong a b (p44556 a b) (p38975 a b) rfl
theorem p44558 : (c514 a b) * TCGen.eval a b TCGen.b = (c3280 a b) := tc_inv a b (p44557 a b)
theorem p44559 : (c3279 a b) = (c4837 a b) := tc_sym (p44555 a b)
theorem p44560 : (c6720 a b) = (c4836 a b) := tc_col a b (p44559 a b) (p36977 a b) (p16602 a b)
theorem p44561 : (c4836 a b) = (c6720 a b) := tc_sym (p44560 a b)
theorem p44562 : (c6720 a b) = (c4836 a b) := tc_sym (p44561 a b)
theorem p44563 : (c4836 a b) = (c6720 a b) := tc_sym (p44562 a b)
theorem p44564 : (c4836 a b) * TCGen.eval a b TCGen.a = (c3279 a b) := tc_cong a b (p44563 a b) (p36978 a b) rfl
theorem p44566 : (c4836 a b) = (c6720 a b) := tc_sym (p44562 a b)
theorem p44567 : (c4836 a b) * TCGen.eval a b TCGen.B = (c6719 a b) := tc_cong a b (p44566 a b) (p27052 a b) rfl
theorem p44569 : (c4729 a b) * TCGen.eval a b TCGen.B = (c1840 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c424 a b)) (p1166 a b)) (p1452 a b)) (p1450 a b)) (p37448 a b)) (p12877 a b)) (p29451 a b)) (p37466 a b)) (p16265 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c424 a b)) (p5447 a b)) (p5883 a b)) (p20162 a b)) rfl
theorem p44570 : (c4729 a b) = (c1841 a b) := tc_col_i a b (p44569 a b) (p5729 a b) rfl
theorem p44571 : (c1841 a b) = (c4729 a b) := tc_sym (p44570 a b)
theorem p44572 : (c4729 a b) = (c1841 a b) := tc_sym (p44571 a b)
theorem p44573 : (c1841 a b) = (c4729 a b) := tc_sym (p44572 a b)
theorem p44574 : (c2182 a b) = (c4730 a b) := tc_col a b (p44573 a b) (p17732 a b) (p16267 a b)
theorem p44575 : (c4730 a b) = (c2182 a b) := tc_sym (p44574 a b)
theorem p44576 : (c1841 a b) = (c4729 a b) := tc_sym (p44572 a b)
theorem p44577 : (c2181 a b) = (c4728 a b) := tc_col a b (p44576 a b) (p17735 a b) (p16266 a b)
theorem p44578 : (c4728 a b) = (c2181 a b) := tc_sym (p44577 a b)
theorem p44579 : (c2182 a b) = (c4730 a b) := tc_sym (p44575 a b)
theorem p44580 : (c3936 a b) = (c4731 a b) := tc_col a b (p44579 a b) (p13226 a b) (p16269 a b)
theorem p44581 : (c4731 a b) = (c3936 a b) := tc_sym (p44580 a b)
theorem p44582 : (c2181 a b) = (c4728 a b) := tc_sym (p44578 a b)
theorem p44583 : (c2181 a b) * TCGen.eval a b TCGen.A = (c2258 a b) := tc_cong a b (p44582 a b) (p37465 a b) rfl
theorem p44584 : (c2258 a b) * TCGen.eval a b TCGen.a = (c2181 a b) := tc_inv a b (p44583 a b)
theorem p44585 : (c3936 a b) = (c4731 a b) := tc_sym (p44581 a b)
theorem p44586 : (c3937 a b) = (c4678 a b) := tc_col a b (p44585 a b) (p13006 a b) (p16271 a b)
theorem p44587 : (c4678 a b) = (c3937 a b) := tc_sym (p44586 a b)
theorem p44588 : (c3937 a b) = (c4678 a b) := tc_sym (p44587 a b)
theorem p44589 : (c3937 a b) * TCGen.eval a b TCGen.a = (c4004 a b) := tc_cong a b (p44588 a b) (p16137 a b) rfl
theorem p44590 : (c4004 a b) * TCGen.eval a b TCGen.A = (c3937 a b) := tc_inv a b (p44589 a b)
theorem p44591 : (c3937 a b) = (c4678 a b) := tc_sym (p44587 a b)
theorem p44592 : (c3938 a b) = (c4682 a b) := tc_col a b (p44591 a b) (p13008 a b) (p16148 a b)
theorem p44593 : (c4682 a b) = (c3938 a b) := tc_sym (p44592 a b)
theorem p44594 : (c3937 a b) = (c4678 a b) := tc_sym (p44587 a b)
theorem p44595 : (c3947 a b) = (c4677 a b) := tc_col a b (p44594 a b) (p13223 a b) (p16136 a b)
theorem p44596 : (c4677 a b) = (c3947 a b) := tc_sym (p44595 a b)
theorem p44597 : (c3938 a b) = (c4682 a b) := tc_sym (p44593 a b)
theorem p44598 : (c8077 a b) = (c4720 a b) := tc_col a b (p44597 a b) (p40839 a b) (p16243 a b)
theorem p44599 : (c4720 a b) = (c8077 a b) := tc_sym (p44598 a b)
theorem p44600 : (c8077 a b) = (c4720 a b) := tc_sym (p44599 a b)
theorem p44601 : (c3938 a b) = (c4682 a b) := tc_sym (p44593 a b)
theorem p44602 : (c3939 a b) = (c4676 a b) := tc_col a b (p44601 a b) (p13010 a b) (p40351 a b)
theorem p44603 : (c4676 a b) = (c3939 a b) := tc_sym (p44602 a b)
theorem p44604 : (c3947 a b) = (c4677 a b) := tc_sym (p44596 a b)
theorem p44605 : (c6123 a b) = (c6093 a b) := tc_col a b (p44604 a b) (p32544 a b) (p32559 a b)
theorem p44606 : (c6093 a b) = (c6123 a b) := tc_sym (p44605 a b)
theorem p44607 : (c6123 a b) = (c6093 a b) := tc_sym (p44606 a b)
theorem p44608 : (c4720 a b) = (c8077 a b) := tc_sym (p44600 a b)
theorem p44609 : (c4720 a b) * TCGen.eval a b TCGen.a = (c3938 a b) := tc_cong a b (p44608 a b) (p40838 a b) rfl
theorem p44610 : (c3938 a b) * TCGen.eval a b TCGen.A = (c4720 a b) := tc_inv a b (p44609 a b)
theorem p44611 : (c4720 a b) = (c8077 a b) := tc_sym (p44600 a b)
theorem p44612 : (c4981 a b) = (c8076 a b) := tc_col a b (p44611 a b) (p17014 a b) (p40837 a b)
theorem p44613 : (c8076 a b) = (c4981 a b) := tc_sym (p44612 a b)
theorem p44614 : (c3939 a b) = (c4676 a b) := tc_sym (p44603 a b)
theorem p44615 : (c6158 a b) = (c4675 a b) := tc_col a b (p44614 a b) (p40319 a b) (p16132 a b)
theorem p44616 : (c4675 a b) = (c6158 a b) := tc_sym (p44615 a b)
theorem p44617 : (c6158 a b) = (c4675 a b) := tc_sym (p44616 a b)
theorem p44618 : (c6093 a b) = (c6123 a b) := tc_sym (p44607 a b)
theorem p44619 : (c5865 a b) = (c5908 a b) := tc_col a b (p44618 a b) (p30793 a b) (p30871 a b)
theorem p44620 : (c5908 a b) = (c5865 a b) := tc_sym (p44619 a b)
theorem p44621 : (c6093 a b) = (c6123 a b) := tc_sym (p44607 a b)
theorem p44622 : (c6093 a b) * TCGen.eval a b TCGen.A = (c3947 a b) := tc_cong a b (p44621 a b) (p32545 a b) rfl
theorem p44623 : (c3947 a b) * TCGen.eval a b TCGen.a = (c6093 a b) := tc_inv a b (p44622 a b)
theorem p44627 : (c4981 a b) = (c8076 a b) := tc_sym (p44613 a b)
theorem p44628 : (c4981 a b) * TCGen.eval a b TCGen.a = (c8338 a b) := tc_cong a b (p44627 a b) (p42760 a b) rfl
theorem p44629 : (c8338 a b) * TCGen.eval a b TCGen.A = (c4981 a b) := tc_inv a b (p44628 a b)
theorem p44630 : (c4981 a b) = (c8076 a b) := tc_sym (p44613 a b)
theorem p44631 : (c4982 a b) = (c5030 a b) := tc_col a b (p44630 a b) (p17016 a b) (p40835 a b)
theorem p44632 : (c5030 a b) = (c4982 a b) := tc_sym (p44631 a b)
theorem p44633 : (c4675 a b) = (c6158 a b) := tc_sym (p44617 a b)
theorem p44634 : (c4675 a b) * TCGen.eval a b TCGen.a = (c3939 a b) := tc_cong a b (p44633 a b) (p40320 a b) rfl
theorem p44635 : (c3939 a b) * TCGen.eval a b TCGen.A = (c4675 a b) := tc_inv a b (p44634 a b)
theorem p44636 : (c4675 a b) = (c6158 a b) := tc_sym (p44617 a b)
theorem p44637 : (c7946 a b) = (c6157 a b) := tc_col a b (p44636 a b) (p39355 a b) (p24515 a b)
theorem p44638 : (c6157 a b) = (c7946 a b) := tc_sym (p44637 a b)
theorem p44639 : (c7946 a b) = (c6157 a b) := tc_sym (p44638 a b)
theorem p44640 : (c5865 a b) = (c5908 a b) := tc_sym (p44620 a b)
theorem p44641 : (c5866 a b) = (c5903 a b) := tc_col a b (p44640 a b) (p23451 a b) (p23695 a b)
theorem p44642 : (c5903 a b) = (c5866 a b) := tc_sym (p44641 a b)
theorem p44643 : (c5865 a b) = (c5908 a b) := tc_sym (p44620 a b)
theorem p44644 : (c5864 a b) = (c5905 a b) := tc_col a b (p44643 a b) (p23450 a b) (p30873 a b)
theorem p44645 : (c5905 a b) = (c5864 a b) := tc_sym (p44644 a b)
theorem p44649 : (c4982 a b) = (c5030 a b) := tc_sym (p44632 a b)
theorem p44650 : (c4982 a b) * TCGen.eval a b TCGen.A = (c2564 a b) := tc_cong a b (p44649 a b) (p17133 a b) rfl
theorem p44651 : (c2564 a b) * TCGen.eval a b TCGen.a = (c4982 a b) := tc_inv a b (p44650 a b)
theorem p44652 : (c4982 a b) = (c5030 a b) := tc_sym (p44632 a b)
theorem p44653 : (c4982 a b) * TCGen.eval a b TCGen.b = (c8533 a b) := tc_cong a b (p44652 a b) (p44301 a b) rfl
theorem p44654 : (c8533 a b) * TCGen.eval a b TCGen.B = (c4982 a b) := tc_inv a b (p44653 a b)
theorem p44655 : (c4982 a b) = (c5030 a b) := tc_sym (p44632 a b)
theorem p44656 : (c4983 a b) = (c3783 a b) := tc_col a b (p44655 a b) (p17018 a b) (p31091 a b)
theorem p44657 : (c3783 a b) = (c4983 a b) := tc_sym (p44656 a b)
theorem p44658 : (c4983 a b) = (c3783 a b) := tc_sym (p44657 a b)
theorem p44659 : (c6157 a b) = (c7946 a b) := tc_sym (p44639 a b)
theorem p44660 : (c6156 a b) = (c4903 a b) := tc_col a b (p44659 a b) (p24513 a b) (p39357 a b)
theorem p44661 : (c4903 a b) = (c6156 a b) := tc_sym (p44660 a b)
theorem p44662 : (c6156 a b) = (c4903 a b) := tc_sym (p44661 a b)
theorem p44663 : (c6157 a b) = (c7946 a b) := tc_sym (p44639 a b)
theorem p44664 : (c6157 a b) * TCGen.eval a b TCGen.b = (c4675 a b) := tc_cong a b (p44663 a b) (p39356 a b) rfl
theorem p44665 : (c4675 a b) * TCGen.eval a b TCGen.B = (c6157 a b) := tc_inv a b (p44664 a b)
theorem p44666 : (c5866 a b) = (c5903 a b) := tc_sym (p44642 a b)
theorem p44667 : (c6381 a b) = (c5415 a b) := tc_col a b (p44666 a b) (p30777 a b) (p28643 a b)
theorem p44668 : (c5415 a b) = (c6381 a b) := tc_sym (p44667 a b)
theorem p44669 : (c6381 a b) = (c5415 a b) := tc_sym (p44668 a b)
theorem p44673 : (c5864 a b) = (c5905 a b) := tc_sym (p44645 a b)
theorem p44674 : (c6167 a b) = (c5259 a b) := tc_col a b (p44673 a b) (p30805 a b) (p30857 a b)
theorem p44675 : (c5259 a b) = (c6167 a b) := tc_sym (p44674 a b)
theorem p44676 : (c6167 a b) = (c5259 a b) := tc_sym (p44675 a b)
theorem p44677 : (c3783 a b) = (c4983 a b) := tc_sym (p44658 a b)
theorem p44678 : (c4929 a b) = (c4984 a b) := tc_col a b (p44677 a b) (p42875 a b) (p17020 a b)
theorem p44679 : (c4984 a b) = (c4929 a b) := tc_sym (p44678 a b)
theorem p44680 : (c3783 a b) = (c4983 a b) := tc_sym (p44658 a b)
theorem p44681 : (c3783 a b) * TCGen.eval a b TCGen.b = (c4982 a b) := tc_cong a b (p44680 a b) (p17019 a b) rfl
theorem p44682 : (c4982 a b) * TCGen.eval a b TCGen.B = (c3783 a b) := tc_inv a b (p44681 a b)
theorem p44683 : (c4903 a b) = (c6156 a b) := tc_sym (p44662 a b)
theorem p44684 : (c4903 a b) * TCGen.eval a b TCGen.A = (c6157 a b) := tc_cong a b (p44683 a b) (p24512 a b) rfl
theorem p44685 : (c6157 a b) * TCGen.eval a b TCGen.a = (c4903 a b) := tc_inv a b (p44684 a b)
theorem p44686 : (c4903 a b) = (c6156 a b) := tc_sym (p44662 a b)
theorem p44687 : (c4902 a b) = (c6155 a b) := tc_col a b (p44686 a b) (p16772 a b) (p24511 a b)
theorem p44688 : (c6155 a b) = (c4902 a b) := tc_sym (p44687 a b)
theorem p44689 : (c5415 a b) = (c6381 a b) := tc_sym (p44669 a b)
theorem p44690 : (c5415 a b) * TCGen.eval a b TCGen.a = (c5866 a b) := tc_cong a b (p44689 a b) (p30778 a b) rfl
theorem p44691 : (c5866 a b) * TCGen.eval a b TCGen.A = (c5415 a b) := tc_inv a b (p44690 a b)
theorem p44692 : (c5415 a b) = (c6381 a b) := tc_sym (p44669 a b)
theorem p44693 : (c5414 a b) = (c6380 a b) := tc_col a b (p44692 a b) (p21007 a b) (p25381 a b)
theorem p44694 : (c6380 a b) = (c5414 a b) := tc_sym (p44693 a b)
theorem p44695 : (c5259 a b) = (c6167 a b) := tc_sym (p44676 a b)
theorem p44696 : (c5259 a b) * TCGen.eval a b TCGen.A = (c5864 a b) := tc_cong a b (p44695 a b) (p30806 a b) rfl
theorem p44697 : (c5864 a b) * TCGen.eval a b TCGen.a = (c5259 a b) := tc_inv a b (p44696 a b)
theorem p44698 : (c5259 a b) = (c6167 a b) := tc_sym (p44676 a b)
theorem p44699 : (c5258 a b) = (c6353 a b) := tc_col a b (p44698 a b) (p19745 a b) (p25146 a b)
theorem p44700 : (c6353 a b) = (c5258 a b) := tc_sym (p44699 a b)
theorem p44701 : (c4929 a b) = (c4984 a b) := tc_sym (p44679 a b)
theorem p44702 : (c8524 a b) = (c4985 a b) := tc_col a b (p44701 a b) (p44251 a b) (p17022 a b)
theorem p44703 : (c4985 a b) = (c8524 a b) := tc_sym (p44702 a b)
theorem p44704 : (c8524 a b) = (c4985 a b) := tc_sym (p44703 a b)
theorem p44705 : (c4902 a b) = (c6155 a b) := tc_sym (p44688 a b)
theorem p44706 : (c4901 a b) = (c6154 a b) := tc_col a b (p44705 a b) (p16770 a b) (p24509 a b)
theorem p44707 : (c6154 a b) = (c4901 a b) := tc_sym (p44706 a b)
theorem p44708 : (c5414 a b) = (c6380 a b) := tc_sym (p44694 a b)
theorem p44709 : (c5411 a b) = (c6379 a b) := tc_col a b (p44708 a b) (p21005 a b) (p25379 a b)
theorem p44710 : (c6379 a b) = (c5411 a b) := tc_sym (p44709 a b)
theorem p44711 : (c5258 a b) = (c6353 a b) := tc_sym (p44700 a b)
theorem p44712 : (c5257 a b) = (c6352 a b) := tc_col a b (p44711 a b) (p19743 a b) (p25144 a b)
theorem p44713 : (c6352 a b) = (c5257 a b) := tc_sym (p44712 a b)
theorem p44714 : (c4985 a b) = (c8524 a b) := tc_sym (p44704 a b)
theorem p44715 : (c4985 a b) * TCGen.eval a b TCGen.b = (c1548 a b) := tc_cong a b (p44714 a b) (p44253 a b) rfl
theorem p44716 : (c1548 a b) * TCGen.eval a b TCGen.B = (c4985 a b) := tc_inv a b (p44715 a b)
theorem p44717 : (c4985 a b) = (c8524 a b) := tc_sym (p44704 a b)
theorem p44718 : (c4985 a b) * TCGen.eval a b TCGen.B = (c4929 a b) := tc_cong a b (p44717 a b) (p44252 a b) rfl
theorem p44719 : (c4929 a b) * TCGen.eval a b TCGen.b = (c4985 a b) := tc_inv a b (p44718 a b)
theorem p44720 : (c4901 a b) = (c6154 a b) := tc_sym (p44707 a b)
theorem p44721 : (c4901 a b) * TCGen.eval a b TCGen.B = (c4123 a b) := tc_cong a b (p44720 a b) (p40713 a b) rfl
theorem p44722 : (c4123 a b) * TCGen.eval a b TCGen.b = (c4901 a b) := tc_inv a b (p44721 a b)
theorem p44723 : (c5411 a b) = (c6379 a b) := tc_sym (p44710 a b)
theorem p44724 : (c5411 a b) * TCGen.eval a b TCGen.b = (c6378 a b) := tc_cong a b (p44723 a b) (p25377 a b) rfl
theorem p44725 : (c6378 a b) * TCGen.eval a b TCGen.B = (c5411 a b) := tc_inv a b (p44724 a b)
theorem p44726 : (c5257 a b) = (c6352 a b) := tc_sym (p44713 a b)
theorem p44727 : (c5257 a b) * TCGen.eval a b TCGen.B = (c6351 a b) := tc_cong a b (p44726 a b) (p25142 a b) rfl
theorem p44728 : (c6351 a b) * TCGen.eval a b TCGen.b = (c5257 a b) := tc_inv a b (p44727 a b)
theorem p44729 : (c2187 a b) * TCGen.eval a b TCGen.a = (c2412 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c424 a b)) (p1166 a b)) (p1452 a b)) (p7834 a b)) (p6006 a b)) (p6008 a b)) (p41412 a b)) (p19883 a b)) (p36631 a b)) (p6912 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c424 a b)) (p5447 a b)) (p5883 a b)) (p20162 a b)) (p5728 a b)) (p5914 a b)) (p17649 a b)) rfl
theorem p44730 : (c2187 a b) = (c2411 a b) := tc_col_i a b (p44729 a b) (p7912 a b) rfl
theorem p44731 : (c2411 a b) = (c2187 a b) := tc_sym (p44730 a b)
theorem p44732 : (c2187 a b) = (c2411 a b) := tc_sym (p44731 a b)
theorem p44733 : (c2187 a b) * TCGen.eval a b TCGen.a = (c2412 a b) := tc_cong a b (p44732 a b) (p7911 a b) rfl
theorem p44734 : (c2412 a b) * TCGen.eval a b TCGen.A = (c2187 a b) := tc_inv a b (p44733 a b)
theorem p44735 : (c2187 a b) = (c2411 a b) := tc_sym (p44731 a b)
theorem p44736 : (c2188 a b) = (c2418 a b) := tc_col a b (p44735 a b) (p6914 a b) (p17768 a b)
theorem p44737 : (c2418 a b) = (c2188 a b) := tc_sym (p44736 a b)
theorem p44741 : (c2188 a b) = (c2418 a b) := tc_sym (p44737 a b)
theorem p44742 : (c2189 a b) = (c2409 a b) := tc_col a b (p44741 a b) (p6916 a b) (p22291 a b)
theorem p44743 : (c2409 a b) = (c2189 a b) := tc_sym (p44742 a b)
theorem p44744 : (c2189 a b) = (c2409 a b) := tc_sym (p44743 a b)
theorem p44745 : (c2189 a b) * TCGen.eval a b TCGen.A = (c2408 a b) := tc_cong a b (p44744 a b) (p7906 a b) rfl
theorem p44746 : (c2408 a b) * TCGen.eval a b TCGen.a = (c2189 a b) := tc_inv a b (p44745 a b)
theorem p44747 : (c1820 a b) * TCGen.eval a b TCGen.b = (c8550 a b) := rfl
theorem p44748 : (c8550 a b) * TCGen.eval a b TCGen.B = (c1820 a b) := tc_inv a b (p44747 a b)
theorem p44749 : (c8550 a b) * TCGen.eval a b TCGen.a = (c8551 a b) := rfl
theorem p44751 : (c8551 a b) * TCGen.eval a b TCGen.a = (c8552 a b) := rfl
theorem p44753 : (c8552 a b) * TCGen.eval a b TCGen.b = (c8553 a b) := rfl
theorem p44755 : (c8553 a b) * TCGen.eval a b TCGen.b = (c8554 a b) := rfl
theorem p44756 : (c8554 a b) * TCGen.eval a b TCGen.B = (c8553 a b) := tc_inv a b (p44755 a b)
theorem p44757 : (c8554 a b) * TCGen.eval a b TCGen.a = (c7064 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c424 a b)) (p1166 a b)) (p1452 a b)) (p5625 a b)) (p44747 a b)) (p44749 a b)) (p44751 a b)) (p44753 a b)) (p44755 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c424 a b)) (p1163 a b)) (p5143 a b)) (p5141 a b)) (p5138 a b)) (p20434 a b)) (p38653 a b)) (p28201 a b)) rfl
theorem p44758 : (c7064 a b) * TCGen.eval a b TCGen.A = (c8554 a b) := tc_inv a b (p44757 a b)
theorem p44759 : (c4787 a b) * TCGen.eval a b TCGen.a = (c8555 a b) := rfl
theorem p44760 : (c8555 a b) * TCGen.eval a b TCGen.A = (c4787 a b) := tc_inv a b (p44759 a b)
theorem p44761 : (c8555 a b) * TCGen.eval a b TCGen.a = (c8556 a b) := rfl
theorem p44763 : (c8556 a b) * TCGen.eval a b TCGen.B = (c8557 a b) := rfl
theorem p44765 : (c8557 a b) * TCGen.eval a b TCGen.B = (c7074 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c424 a b)) (p1166 a b)) (p1452 a b)) (p1450 a b)) (p37463 a b)) (p44759 a b)) (p44761 a b)) (p44763 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c424 a b)) (p5447 a b)) (p5903 a b)) (p5141 a b)) (p5138 a b)) (p22069 a b)) (p38690 a b)) (p28015 a b)) (p28228 a b)) rfl
theorem p44766 : (c7074 a b) * TCGen.eval a b TCGen.b = (c8557 a b) := tc_inv a b (p44765 a b)
theorem p44767 : (c6485 a b) * TCGen.eval a b TCGen.A = (c1714 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c424 a b)) (p1166 a b)) (p1181 a b)) (p1177 a b)) (p10449 a b)) (p21323 a b)) (p2149 a b)) (p21313 a b)) (p23306 a b)) (p28816 a b)) (p26077 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c424 a b)) (p1163 a b)) (p4860 a b)) (p4882 a b)) (p3673 a b)) (p5329 a b)) rfl
theorem p44768 : (c6485 a b) = (c1818 a b) := tc_col_i a b (p44767 a b) (p5619 a b) rfl
theorem p44769 : (c1818 a b) = (c6485 a b) := tc_sym (p44768 a b)
theorem p44770 : (c6485 a b) = (c1818 a b) := tc_sym (p44769 a b)
theorem p44771 : (c1818 a b) = (c6485 a b) := tc_sym (p44770 a b)
theorem p44772 : (c1818 a b) * TCGen.eval a b TCGen.b = (c6486 a b) := tc_cong a b (p44771 a b) (p26079 a b) rfl
theorem p44773 : (c6486 a b) * TCGen.eval a b TCGen.B = (c1818 a b) := tc_inv a b (p44772 a b)
theorem p44774 : (c1818 a b) = (c6485 a b) := tc_sym (p44770 a b)
theorem p44775 : (c1818 a b) * TCGen.eval a b TCGen.B = (c6484 a b) := tc_cong a b (p44774 a b) (p26078 a b) rfl
theorem p44776 : (c6484 a b) * TCGen.eval a b TCGen.b = (c1818 a b) := tc_inv a b (p44775 a b)
theorem p44777 : (c1935 a b) * TCGen.eval a b TCGen.a = (c8558 a b) := rfl
theorem p44778 : (c8558 a b) * TCGen.eval a b TCGen.A = (c1935 a b) := tc_inv a b (p44777 a b)
theorem p44779 : (c8558 a b) * TCGen.eval a b TCGen.b = (c4426 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c425 a b)) (p1165 a b)) (p5447 a b)) (p5903 a b)) (p5448 a b)) (p6026 a b)) (p6028 a b)) (p44777 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c425 a b)) (p6006 a b)) (p39002 a b)) (p39011 a b)) (p15117 a b)) rfl
theorem p44780 : (c4426 a b) * TCGen.eval a b TCGen.B = (c8558 a b) := tc_inv a b (p44779 a b)
theorem p44781 : (c8558 a b) * TCGen.eval a b TCGen.B = (c8559 a b) := rfl
theorem p44782 : (c8559 a b) * TCGen.eval a b TCGen.b = (c8558 a b) := tc_inv a b (p44781 a b)
theorem p44783 : (c8559 a b) * TCGen.eval a b TCGen.B = (c4427 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c425 a b)) (p1165 a b)) (p1163 a b)) (p5143 a b)) (p5448 a b)) (p5743 a b)) (p15585 a b)) (p44777 a b)) (p44781 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c425 a b)) (p7853 a b)) (p39005 a b)) (p39011 a b)) rfl
theorem p44784 : (c4427 a b) * TCGen.eval a b TCGen.b = (c8559 a b) := tc_inv a b (p44783 a b)
theorem p44785 : (c5771 a b) * TCGen.eval a b TCGen.a = (c8560 a b) := rfl
theorem p44786 : (c8560 a b) * TCGen.eval a b TCGen.A = (c5771 a b) := tc_inv a b (p44785 a b)
theorem p44787 : (c8560 a b) * TCGen.eval a b TCGen.a = (c5123 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c425 a b)) (p1165 a b)) (p1166 a b)) (p1452 a b)) (p5625 a b)) (p5627 a b)) (p5629 a b)) (p37042 a b)) (p17405 a b)) (p37048 a b)) (p44785 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c425 a b)) (p6006 a b)) (p19886 a b)) (p19884 a b)) (p41413 a b)) (p41735 a b)) rfl
theorem p44788 : (c5123 a b) * TCGen.eval a b TCGen.A = (c8560 a b) := tc_inv a b (p44787 a b)
theorem p44789 : (c8277 a b) * TCGen.eval a b TCGen.a = (c8561 a b) := rfl
theorem p44791 : (c8561 a b) * TCGen.eval a b TCGen.b = (c8562 a b) := rfl
theorem p44792 : (c8562 a b) * TCGen.eval a b TCGen.B = (c8561 a b) := tc_inv a b (p44791 a b)
theorem p44793 : (c8562 a b) * TCGen.eval a b TCGen.a = (c8563 a b) := rfl
theorem p44794 : (c8563 a b) * TCGen.eval a b TCGen.A = (c8562 a b) := tc_inv a b (p44793 a b)
theorem p44795 : (c8563 a b) * TCGen.eval a b TCGen.B = (c8366 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c425 a b)) (p1165 a b)) (p5447 a b)) (p5725 a b)) (p17682 a b)) (p1832 a b)) (p6347 a b)) (p6358 a b)) (p42365 a b)) (p44789 a b)) (p44791 a b)) (p44793 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c425 a b)) (p7853 a b)) (p7849 a b)) (p27132 a b)) (p42954 a b)) rfl
theorem p44796 : (c8366 a b) * TCGen.eval a b TCGen.b = (c8563 a b) := tc_inv a b (p44795 a b)
theorem p44797 : (c5712 a b) * TCGen.eval a b TCGen.b = (c8564 a b) := rfl
theorem p44798 : (c8564 a b) * TCGen.eval a b TCGen.B = (c5712 a b) := tc_inv a b (p44797 a b)
theorem p44799 : (c8564 a b) * TCGen.eval a b TCGen.A = (c8565 a b) := rfl
theorem p44800 : (c8565 a b) * TCGen.eval a b TCGen.a = (c8564 a b) := tc_inv a b (p44799 a b)
theorem p44801 : (c8565 a b) * TCGen.eval a b TCGen.b = (c8560 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c425 a b)) (p1165 a b)) (p5447 a b)) (p5883 a b)) (p17738 a b)) (p20128 a b)) (p1919 a b)) (p1917 a b)) (p22924 a b)) (p22853 a b)) (p44797 a b)) (p44799 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c425 a b)) (p6006 a b)) (p6008 a b)) (p41735 a b)) (p44788 a b)) rfl
theorem p44802 : (c8560 a b) * TCGen.eval a b TCGen.B = (c8565 a b) := tc_inv a b (p44801 a b)
theorem p44803 : (c7858 a b) * TCGen.eval a b TCGen.a = (c5775 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c426 a b)) (p1452 a b)) (p7834 a b)) (p7853 a b)) (p5513 a b)) (p5515 a b)) (p38984 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c426 a b)) (p5974 a b)) (p10683 a b)) (p19053 a b)) (p11556 a b)) (p23161 a b)) rfl
theorem p44804 : (c7858 a b) = (c7729 a b) := tc_col_i a b (p44803 a b) (p34275 a b) rfl
theorem p44805 : (c7729 a b) = (c7858 a b) := tc_sym (p44804 a b)
theorem p44806 : (c7858 a b) = (c7729 a b) := tc_sym (p44805 a b)
theorem p44807 : (c7729 a b) = (c7858 a b) := tc_sym (p44806 a b)
theorem p44808 : (c7729 a b) * TCGen.eval a b TCGen.A = (c5763 a b) := tc_cong a b (p44807 a b) (p39216 a b) rfl
theorem p44809 : (c5763 a b) * TCGen.eval a b TCGen.a = (c7729 a b) := tc_inv a b (p44808 a b)
theorem p44810 : (c7729 a b) = (c7858 a b) := tc_sym (p44806 a b)
theorem p44811 : (c7728 a b) = (c1778 a b) := tc_col a b (p44810 a b) (p34273 a b) (p38985 a b)
theorem p44812 : (c1778 a b) = (c7728 a b) := tc_sym (p44811 a b)
theorem p44813 : (c7728 a b) = (c1778 a b) := tc_sym (p44812 a b)
theorem p44814 : (c1778 a b) = (c7728 a b) := tc_sym (p44813 a b)
theorem p44815 : (c1778 a b) * TCGen.eval a b TCGen.b = (c7729 a b) := tc_cong a b (p44814 a b) (p34272 a b) rfl
theorem p44816 : (c7729 a b) * TCGen.eval a b TCGen.B = (c1778 a b) := tc_inv a b (p44815 a b)
theorem p44817 : (c1778 a b) = (c7728 a b) := tc_sym (p44813 a b)
theorem p44818 : (c1808 a b) = (c7727 a b) := tc_col a b (p44817 a b) (p43206 a b) (p34271 a b)
theorem p44819 : (c7727 a b) = (c1808 a b) := tc_sym (p44818 a b)
theorem p44820 : (c1808 a b) = (c7727 a b) := tc_sym (p44819 a b)
theorem p44821 : (c1808 a b) * TCGen.eval a b TCGen.A = (c7726 a b) := tc_cong a b (p44820 a b) (p34269 a b) rfl
theorem p44822 : (c7726 a b) * TCGen.eval a b TCGen.a = (c1808 a b) := tc_inv a b (p44821 a b)
theorem p44823 : (c1808 a b) = (c7727 a b) := tc_sym (p44819 a b)
theorem p44824 : (c1808 a b) * TCGen.eval a b TCGen.B = (c7735 a b) := tc_cong a b (p44823 a b) (p36169 a b) rfl
theorem p44825 : (c7735 a b) * TCGen.eval a b TCGen.b = (c1808 a b) := tc_inv a b (p44824 a b)
theorem p44826 : (c8550 a b) * TCGen.eval a b TCGen.A = (c4786 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c426 a b)) (p1452 a b)) (p5625 a b)) (p37018 a b)) (p37017 a b)) (p44747 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c426 a b)) (p1452 a b)) (p1450 a b)) (p1448 a b)) (p1447 a b)) (p37463 a b)) (p16442 a b)) rfl
theorem p44827 : (c8550 a b) = (c4787 a b) := tc_col_i a b (p44826 a b) (p16441 a b) rfl
theorem p44828 : (c4787 a b) = (c8550 a b) := tc_sym (p44827 a b)
theorem p44829 : (c8550 a b) = (c4787 a b) := tc_sym (p44828 a b)
theorem p44830 : (c4787 a b) = (c8550 a b) := tc_sym (p44829 a b)
theorem p44831 : (c8555 a b) = (c8551 a b) := tc_col a b (p44830 a b) (p44759 a b) (p44749 a b)
theorem p44832 : (c8551 a b) = (c8555 a b) := tc_sym (p44831 a b)
theorem p44833 : (c8555 a b) = (c8551 a b) := tc_sym (p44832 a b)
theorem p44834 : (c4787 a b) = (c8550 a b) := tc_sym (p44829 a b)
theorem p44835 : (c7836 a b) = (c1820 a b) := tc_col a b (p44834 a b) (p37547 a b) (p44748 a b)
theorem p44836 : (c1820 a b) = (c7836 a b) := tc_sym (p44835 a b)
theorem p44837 : (c7836 a b) = (c1820 a b) := tc_sym (p44836 a b)
theorem p44838 : (c8551 a b) = (c8555 a b) := tc_sym (p44833 a b)
theorem p44839 : (c8552 a b) = (c8556 a b) := tc_col a b (p44838 a b) (p44751 a b) (p44761 a b)
theorem p44840 : (c8556 a b) = (c8552 a b) := tc_sym (p44839 a b)
theorem p44841 : (c8551 a b) = (c8555 a b) := tc_sym (p44833 a b)
theorem p44842 : (c8551 a b) * TCGen.eval a b TCGen.A = (c4787 a b) := tc_cong a b (p44841 a b) (p44760 a b) rfl
theorem p44843 : (c4787 a b) * TCGen.eval a b TCGen.a = (c8551 a b) := tc_inv a b (p44842 a b)
theorem p44844 : (c1820 a b) = (c7836 a b) := tc_sym (p44837 a b)
theorem p44845 : (c1821 a b) = (c7837 a b) := tc_col a b (p44844 a b) (p5627 a b) (p37549 a b)
theorem p44846 : (c7837 a b) = (c1821 a b) := tc_sym (p44845 a b)
theorem p44847 : (c1820 a b) = (c7836 a b) := tc_sym (p44837 a b)
theorem p44848 : (c1820 a b) * TCGen.eval a b TCGen.b = (c4787 a b) := tc_cong a b (p44847 a b) (p37548 a b) rfl
theorem p44849 : (c4787 a b) * TCGen.eval a b TCGen.B = (c1820 a b) := tc_inv a b (p44848 a b)
theorem p44850 : (c8552 a b) = (c8556 a b) := tc_sym (p44840 a b)
theorem p44851 : (c8552 a b) * TCGen.eval a b TCGen.B = (c8557 a b) := tc_cong a b (p44850 a b) (p44763 a b) rfl
theorem p44853 : (c1821 a b) = (c7837 a b) := tc_sym (p44846 a b)
theorem p44854 : (c7905 a b) = (c7838 a b) := tc_col a b (p44853 a b) (p37783 a b) (p37551 a b)
theorem p44855 : (c7838 a b) = (c7905 a b) := tc_sym (p44854 a b)
theorem p44856 : (c7905 a b) = (c7838 a b) := tc_sym (p44855 a b)
theorem p44857 : (c7838 a b) = (c7905 a b) := tc_sym (p44856 a b)
theorem p44858 : (c7906 a b) = (c8067 a b) := tc_col a b (p44857 a b) (p37784 a b) (p40794 a b)
theorem p44859 : (c8067 a b) = (c7906 a b) := tc_sym (p44858 a b)
theorem p44860 : (c7838 a b) = (c7905 a b) := tc_sym (p44856 a b)
theorem p44861 : (c7867 a b) = (c7904 a b) := tc_col a b (p44860 a b) (p37629 a b) (p37781 a b)
theorem p44862 : (c7904 a b) = (c7867 a b) := tc_sym (p44861 a b)
theorem p44863 : (c7838 a b) = (c7905 a b) := tc_sym (p44856 a b)
theorem p44864 : (c7838 a b) * TCGen.eval a b TCGen.b = (c1821 a b) := tc_cong a b (p44863 a b) (p37782 a b) rfl
theorem p44865 : (c1821 a b) * TCGen.eval a b TCGen.B = (c7838 a b) := tc_inv a b (p44864 a b)
theorem p44866 : (c7906 a b) = (c8067 a b) := tc_sym (p44859 a b)
theorem p44867 : (c7906 a b) * TCGen.eval a b TCGen.B = (c8066 a b) := tc_cong a b (p44866 a b) (p40792 a b) rfl
theorem p44868 : (c8066 a b) * TCGen.eval a b TCGen.b = (c7906 a b) := tc_inv a b (p44867 a b)
theorem p44869 : (c7867 a b) = (c7904 a b) := tc_sym (p44862 a b)
theorem p44870 : (c7907 a b) = (c5343 a b) := tc_col a b (p44869 a b) (p37787 a b) (p38727 a b)
theorem p44871 : (c5343 a b) = (c7907 a b) := tc_sym (p44870 a b)
theorem p44872 : (c7907 a b) = (c5343 a b) := tc_sym (p44871 a b)
theorem p44873 : (c5343 a b) = (c7907 a b) := tc_sym (p44872 a b)
theorem p44874 : (c5343 a b) * TCGen.eval a b TCGen.b = (c7867 a b) := tc_cong a b (p44873 a b) (p37788 a b) rfl
theorem p44875 : (c7867 a b) * TCGen.eval a b TCGen.B = (c5343 a b) := tc_inv a b (p44874 a b)
theorem p44876 : (c8551 a b) * TCGen.eval a b TCGen.b = (c5060 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c426 a b)) (p1452 a b)) (p5625 a b)) (p44848 a b)) (p44843 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c426 a b)) (p5974 a b)) (p6038 a b)) (p18827 a b)) (p19248 a b)) (p19946 a b)) (p19942 a b)) (p27166 a b)) rfl
theorem p44878 : (c8551 a b) * TCGen.eval a b TCGen.B = (c4659 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c426 a b)) (p1452 a b)) (p1450 a b)) (p37463 a b)) (p44843 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c426 a b)) (p1181 a b)) (p306 a b)) (p18827 a b)) (p2143 a b)) (p10619 a b)) (p19942 a b)) (p30431 a b)) rfl
theorem p44879 : (c8551 a b) = (c4784 a b) := tc_col_i a b (p44878 a b) (p30346 a b) rfl
theorem p44880 : (c4784 a b) = (c8551 a b) := tc_sym (p44879 a b)
theorem p44881 : (c8551 a b) = (c4784 a b) := tc_sym (p44880 a b)
theorem p44882 : (c4784 a b) = (c8551 a b) := tc_sym (p44881 a b)
theorem p44883 : (c4785 a b) = (c8552 a b) := tc_col a b (p44882 a b) (p16437 a b) (p44751 a b)
theorem p44884 : (c8552 a b) = (c4785 a b) := tc_sym (p44883 a b)
theorem p44885 : (c4784 a b) = (c8551 a b) := tc_sym (p44881 a b)
theorem p44886 : (c4784 a b) * TCGen.eval a b TCGen.A = (c4787 a b) := tc_cong a b (p44885 a b) (p44842 a b) rfl
theorem p44887 : (c4787 a b) * TCGen.eval a b TCGen.a = (c4784 a b) := tc_inv a b (p44886 a b)
theorem p44888 : (c4784 a b) = (c8551 a b) := tc_sym (p44881 a b)
theorem p44889 : (c4784 a b) * TCGen.eval a b TCGen.b = (c5060 a b) := tc_cong a b (p44888 a b) (p44876 a b) rfl
theorem p44890 : (c5060 a b) * TCGen.eval a b TCGen.B = (c4784 a b) := tc_inv a b (p44889 a b)
theorem p44891 : (c4785 a b) = (c8552 a b) := tc_sym (p44884 a b)
theorem p44892 : (c4785 a b) * TCGen.eval a b TCGen.b = (c8553 a b) := tc_cong a b (p44891 a b) (p44753 a b) rfl
theorem p44893 : (c8553 a b) * TCGen.eval a b TCGen.B = (c4785 a b) := tc_inv a b (p44892 a b)
theorem p44894 : (c4785 a b) = (c8552 a b) := tc_sym (p44884 a b)
theorem p44895 : (c4785 a b) * TCGen.eval a b TCGen.B = (c8557 a b) := tc_cong a b (p44894 a b) (p44851 a b) rfl
theorem p44896 : (c8557 a b) * TCGen.eval a b TCGen.b = (c4785 a b) := tc_inv a b (p44895 a b)
theorem p44897 : (c7917 a b) * TCGen.eval a b TCGen.a = (c8566 a b) := rfl
theorem p44898 : (c8566 a b) * TCGen.eval a b TCGen.A = (c7917 a b) := tc_inv a b (p44897 a b)
theorem p44899 : (c8566 a b) * TCGen.eval a b TCGen.B = (c8567 a b) := rfl
theorem p44900 : (c8567 a b) * TCGen.eval a b TCGen.b = (c8566 a b) := tc_inv a b (p44899 a b)
theorem p44901 : (c8567 a b) * TCGen.eval a b TCGen.a = (c5831 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c426 a b)) (p1452 a b)) (p5625 a b)) (p5627 a b)) (p44865 a b)) (p37784 a b)) (p37921 a b)) (p44897 a b)) (p44899 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c426 a b)) (p1181 a b)) (p1177 a b)) (p3237 a b)) (p3092 a b)) (p7782 a b)) (p2434 a b)) (p23320 a b)) rfl
theorem p44902 : (c5831 a b) * TCGen.eval a b TCGen.A = (c8567 a b) := tc_inv a b (p44901 a b)
theorem p44903 : (c7970 a b) * TCGen.eval a b TCGen.b = (c5287 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c428 a b)) (p1178 a b)) (p306 a b)) (p18827 a b)) (p2143 a b)) (p18832 a b)) (p4950 a b)) (p28333 a b)) (p3851 a b)) (p24861 a b)) (p39673 a b)) (p39675 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c428 a b)) (p3237 a b)) (p3093 a b)) (p20029 a b)) (p20031 a b)) rfl
theorem p44904 : (c7970 a b) = (c6542 a b) := tc_col_i a b (p44903 a b) (p38027 a b) rfl
theorem p44905 : (c6542 a b) = (c7970 a b) := tc_sym (p44904 a b)
theorem p44906 : (c7970 a b) = (c6542 a b) := tc_sym (p44905 a b)
theorem p44907 : (c6542 a b) = (c7970 a b) := tc_sym (p44906 a b)
theorem p44908 : (c6542 a b) * TCGen.eval a b TCGen.a = (c7969 a b) := tc_cong a b (p44907 a b) (p39676 a b) rfl
theorem p44909 : (c7969 a b) * TCGen.eval a b TCGen.A = (c6542 a b) := tc_inv a b (p44908 a b)
theorem p44910 : (c1403 a b) * TCGen.eval a b TCGen.b = (c1970 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c429 a b)) (p1184 a b)) (p1186 a b)) (p1188 a b)) (p4593 a b)) (p4592 a b)) (p43106 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c429 a b)) (p1184 a b)) (p5767 a b)) (p36900 a b)) (p18701 a b)) (p18702 a b)) (p2083 a b)) (p18719 a b)) (p19320 a b)) (p19319 a b)) rfl
theorem p44911 : (c1970 a b) * TCGen.eval a b TCGen.B = (c1403 a b) := tc_inv a b (p44910 a b)
theorem p44912 : (c8415 a b) * TCGen.eval a b TCGen.B = (c8568 a b) := rfl
theorem p44913 : (c8568 a b) * TCGen.eval a b TCGen.b = (c8415 a b) := tc_inv a b (p44912 a b)
theorem p44914 : (c8568 a b) * TCGen.eval a b TCGen.A = (c8569 a b) := rfl
theorem p44915 : (c8569 a b) * TCGen.eval a b TCGen.a = (c8568 a b) := tc_inv a b (p44914 a b)
theorem p44916 : (c8568 a b) * TCGen.eval a b TCGen.a = (c8570 a b) := rfl
theorem p44917 : (c8570 a b) * TCGen.eval a b TCGen.A = (c8568 a b) := tc_inv a b (p44916 a b)
theorem p44918 : (c8570 a b) * TCGen.eval a b TCGen.B = (c1785 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c429 a b)) (p1184 a b)) (p1186 a b)) (p5688 a b)) (p43092 a b)) (p43093 a b)) (p43369 a b)) (p44912 a b)) (p44914 a b)) (p44915 a b)) (p44916 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c429 a b)) (p1184 a b)) (p5531 a b)) (p5533 a b)) (p43115 a b)) (p43116 a b)) rfl
theorem p44919 : (c1785 a b) * TCGen.eval a b TCGen.b = (c8570 a b) := tc_inv a b (p44918 a b)
theorem p44920 : (c8570 a b) * TCGen.eval a b TCGen.a = (c8571 a b) := rfl
theorem p44921 : (c8571 a b) * TCGen.eval a b TCGen.A = (c8570 a b) := tc_inv a b (p44920 a b)
theorem p44922 : (c8571 a b) * TCGen.eval a b TCGen.b = (c5774 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c429 a b)) (p1184 a b)) (p5531 a b)) (p5533 a b)) (p44919 a b)) (p44920 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c429 a b)) (p1183 a b)) (p1073 a b)) (p5143 a b)) (p5141 a b)) (p5137 a b)) (p30709 a b)) (p3004 a b)) (p3002 a b)) (p11218 a b)) (p30614 a b)) rfl
theorem p44923 : (c5774 a b) * TCGen.eval a b TCGen.B = (c8571 a b) := tc_inv a b (p44922 a b)
theorem p44924 : (c1785 a b) * TCGen.eval a b TCGen.B = (c8572 a b) := rfl
theorem p44925 : (c8572 a b) * TCGen.eval a b TCGen.b = (c1785 a b) := tc_inv a b (p44924 a b)
theorem p44926 : (c8572 a b) * TCGen.eval a b TCGen.a = (c8573 a b) := rfl
theorem p44927 : (c8573 a b) * TCGen.eval a b TCGen.A = (c8572 a b) := tc_inv a b (p44926 a b)
theorem p44928 : (c8573 a b) * TCGen.eval a b TCGen.b = (c8574 a b) := rfl
theorem p44929 : (c8574 a b) * TCGen.eval a b TCGen.B = (c8573 a b) := tc_inv a b (p44928 a b)
theorem p44930 : (c8574 a b) * TCGen.eval a b TCGen.A = (c8575 a b) := rfl
theorem p44931 : (c8575 a b) * TCGen.eval a b TCGen.a = (c8574 a b) := tc_inv a b (p44930 a b)
theorem p44932 : (c8575 a b) * TCGen.eval a b TCGen.B = (c8576 a b) := rfl
theorem p44933 : (c8576 a b) * TCGen.eval a b TCGen.b = (c8575 a b) := tc_inv a b (p44932 a b)
theorem p44934 : (c8576 a b) * TCGen.eval a b TCGen.a = (c8577 a b) := rfl
theorem p44935 : (c8577 a b) * TCGen.eval a b TCGen.A = (c8576 a b) := tc_inv a b (p44934 a b)
theorem p44936 : (c8577 a b) * TCGen.eval a b TCGen.b = (c3133 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c429 a b)) (p1184 a b)) (p5531 a b)) (p5533 a b)) (p44924 a b)) (p44926 a b)) (p44928 a b)) (p44930 a b)) (p44932 a b)) (p44934 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c429 a b)) (p5670 a b)) (p1096 a b)) (p1200 a b)) (p1202 a b)) (p13671 a b)) (p10215 a b)) rfl
theorem p44937 : (c3133 a b) * TCGen.eval a b TCGen.B = (c8577 a b) := tc_inv a b (p44936 a b)
theorem p44938 : (c1848 a b) * TCGen.eval a b TCGen.b = (c8578 a b) := rfl
theorem p44939 : (c8578 a b) * TCGen.eval a b TCGen.B = (c1848 a b) := tc_inv a b (p44938 a b)
theorem p44940 : (c8578 a b) * TCGen.eval a b TCGen.a = (c8579 a b) := rfl
theorem p44942 : (c8579 a b) * TCGen.eval a b TCGen.a = (c8580 a b) := rfl
theorem p44944 : (c8580 a b) * TCGen.eval a b TCGen.b = (c5035 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p1186 a b)) (p43064 a b)) (p5750 a b)) (p5787 a b)) (p43095 a b)) (p44938 a b)) (p44940 a b)) (p44942 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p5767 a b)) (p36900 a b)) (p18701 a b)) rfl
theorem p44945 : (c5035 a b) * TCGen.eval a b TCGen.B = (c8580 a b) := tc_inv a b (p44944 a b)
theorem p44946 : (c4590 a b) * TCGen.eval a b TCGen.B = (c1741 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p1186 a b)) (p43064 a b)) (p5803 a b)) (p5805 a b)) (p39694 a b)) (p39715 a b)) (p39719 a b)) (p15704 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p5531 a b)) (p5533 a b)) (p43115 a b)) rfl
theorem p44947 : (c1741 a b) * TCGen.eval a b TCGen.b = (c4590 a b) := tc_inv a b (p44946 a b)
theorem p44948 : (c1867 a b) * TCGen.eval a b TCGen.a = (c8581 a b) := rfl
theorem p44949 : (c8581 a b) * TCGen.eval a b TCGen.A = (c1867 a b) := tc_inv a b (p44948 a b)
theorem p44950 : (c8581 a b) * TCGen.eval a b TCGen.b = (c8392 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p1186 a b)) (p43064 a b)) (p5750 a b)) (p5748 a b)) (p5747 a b)) (p5787 a b)) (p5789 a b)) (p5791 a b)) (p5792 a b)) (p44948 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p1186 a b)) (p5688 a b)) (p43092 a b)) (p43049 a b)) (p43048 a b)) rfl
theorem p44951 : (c8392 a b) * TCGen.eval a b TCGen.B = (c8581 a b) := tc_inv a b (p44950 a b)
theorem p44952 : (c1938 a b) * TCGen.eval a b TCGen.a = (c8582 a b) := rfl
theorem p44953 : (c8582 a b) * TCGen.eval a b TCGen.A = (c1938 a b) := tc_inv a b (p44952 a b)
theorem p44954 : (c8582 a b) * TCGen.eval a b TCGen.a = (c8583 a b) := rfl
theorem p44955 : (c8583 a b) * TCGen.eval a b TCGen.A = (c8582 a b) := tc_inv a b (p44954 a b)
theorem p44956 : (c8583 a b) * TCGen.eval a b TCGen.b = (c8584 a b) := rfl
theorem p44958 : (c8584 a b) * TCGen.eval a b TCGen.b = (c8585 a b) := rfl
theorem p44960 : (c8585 a b) * TCGen.eval a b TCGen.a = (c8586 a b) := rfl
theorem p44961 : (c8586 a b) * TCGen.eval a b TCGen.A = (c8585 a b) := tc_inv a b (p44960 a b)
theorem p44962 : (c8586 a b) * TCGen.eval a b TCGen.a = (c8587 a b) := rfl
theorem p44964 : (c8587 a b) * TCGen.eval a b TCGen.b = (c8588 a b) := rfl
theorem p44965 : (c8588 a b) * TCGen.eval a b TCGen.B = (c8587 a b) := tc_inv a b (p44964 a b)
theorem p44966 : (c8588 a b) * TCGen.eval a b TCGen.b = (c8589 a b) := rfl
theorem p44967 : (c8589 a b) * TCGen.eval a b TCGen.B = (c8588 a b) := tc_inv a b (p44966 a b)
theorem p44968 : (c8589 a b) * TCGen.eval a b TCGen.a = (c7179 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p1186 a b)) (p43064 a b)) (p5750 a b)) (p15562 a b)) (p44952 a b)) (p44954 a b)) (p44956 a b)) (p44958 a b)) (p44960 a b)) (p44962 a b)) (p44964 a b)) (p44966 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p5767 a b)) (p5861 a b)) (p36732 a b)) rfl
theorem p44969 : (c7179 a b) * TCGen.eval a b TCGen.A = (c8589 a b) := tc_inv a b (p44968 a b)
theorem p44970 : (c2809 a b) * TCGen.eval a b TCGen.B = (c1513 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p1186 a b)) (p43064 a b)) (p5803 a b)) (p5993 a b)) (p5992 a b)) (p5805 a b)) (p32813 a b)) (p9012 a b)) (p9011 a b)) (p32809 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p1186 a b)) (p1188 a b)) (p4593 a b)) (p4591 a b)) (p4590 a b)) rfl
theorem p44971 : (c1513 a b) * TCGen.eval a b TCGen.b = (c2809 a b) := tc_inv a b (p44970 a b)
theorem p44972 : (c8583 a b) * TCGen.eval a b TCGen.B = (c8590 a b) := rfl
theorem p44974 : (c8590 a b) * TCGen.eval a b TCGen.B = (c8591 a b) := rfl
theorem p44976 : (c8591 a b) * TCGen.eval a b TCGen.a = (c8592 a b) := rfl
theorem p44977 : (c8592 a b) * TCGen.eval a b TCGen.A = (c8591 a b) := tc_inv a b (p44976 a b)
theorem p44978 : (c8592 a b) * TCGen.eval a b TCGen.a = (c8593 a b) := rfl
theorem p44979 : (c8593 a b) * TCGen.eval a b TCGen.A = (c8592 a b) := tc_inv a b (p44978 a b)
theorem p44980 : (c8593 a b) * TCGen.eval a b TCGen.B = (c8594 a b) := rfl
theorem p44981 : (c8594 a b) * TCGen.eval a b TCGen.b = (c8593 a b) := tc_inv a b (p44980 a b)
theorem p44982 : (c8594 a b) * TCGen.eval a b TCGen.B = (c8589 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p1186 a b)) (p43064 a b)) (p5803 a b)) (p6037 a b)) (p44952 a b)) (p44954 a b)) (p44972 a b)) (p44974 a b)) (p44976 a b)) (p44978 a b)) (p44980 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p5531 a b)) (p29242 a b)) (p36732 a b)) (p44969 a b)) rfl
theorem p44983 : (c8589 a b) * TCGen.eval a b TCGen.b = (c8594 a b) := tc_inv a b (p44982 a b)
theorem p44984 : (c1403 a b) * TCGen.eval a b TCGen.B = (c8595 a b) := rfl
theorem p44985 : (c8595 a b) * TCGen.eval a b TCGen.b = (c1403 a b) := tc_inv a b (p44984 a b)
theorem p44986 : (c8595 a b) * TCGen.eval a b TCGen.a = (c8596 a b) := rfl
theorem p44988 : (c8596 a b) * TCGen.eval a b TCGen.b = (c8597 a b) := rfl
theorem p44990 : (c8597 a b) * TCGen.eval a b TCGen.a = (c8598 a b) := rfl
theorem p44992 : (c8598 a b) * TCGen.eval a b TCGen.B = (c8599 a b) := rfl
theorem p44994 : (c8599 a b) * TCGen.eval a b TCGen.a = (c8600 a b) := rfl
theorem p44996 : (c8600 a b) * TCGen.eval a b TCGen.b = (c8601 a b) := rfl
theorem p44998 : (c8601 a b) * TCGen.eval a b TCGen.a = (c8602 a b) := rfl
theorem p45000 : (c8602 a b) * TCGen.eval a b TCGen.B = (c8603 a b) := rfl
theorem p45002 : (c8603 a b) * TCGen.eval a b TCGen.a = (c8572 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p1186 a b)) (p1188 a b)) (p43106 a b)) (p44984 a b)) (p44986 a b)) (p44988 a b)) (p44990 a b)) (p44992 a b)) (p44994 a b)) (p44996 a b)) (p44998 a b)) (p45000 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p5531 a b)) (p5533 a b)) (p44924 a b)) rfl
theorem p45004 : (c2711 a b) * TCGen.eval a b TCGen.b = (c8604 a b) := rfl
theorem p45005 : (c8604 a b) * TCGen.eval a b TCGen.B = (c2711 a b) := tc_inv a b (p45004 a b)
theorem p45006 : (c8604 a b) * TCGen.eval a b TCGen.A = (c8605 a b) := rfl
theorem p45008 : (c8605 a b) * TCGen.eval a b TCGen.b = (c8606 a b) := rfl
theorem p45010 : (c8606 a b) * TCGen.eval a b TCGen.a = (c3732 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p1186 a b)) (p1188 a b)) (p4593 a b)) (p44971 a b)) (p36602 a b)) (p45004 a b)) (p45006 a b)) (p45008 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p5767 a b)) (p5769 a b)) (p36896 a b)) (p41318 a b)) (p17613 a b)) (p37034 a b)) (p12357 a b)) rfl
theorem p45011 : (c3732 a b) * TCGen.eval a b TCGen.A = (c8606 a b) := tc_inv a b (p45010 a b)
theorem p45012 : (c1513 a b) * TCGen.eval a b TCGen.B = (c8607 a b) := rfl
theorem p45013 : (c8607 a b) * TCGen.eval a b TCGen.b = (c1513 a b) := tc_inv a b (p45012 a b)
theorem p45014 : (c8607 a b) * TCGen.eval a b TCGen.a = (c8608 a b) := rfl
theorem p45016 : (c8608 a b) * TCGen.eval a b TCGen.b = (c8609 a b) := rfl
theorem p45018 : (c8609 a b) * TCGen.eval a b TCGen.A = (c8610 a b) := rfl
theorem p45020 : (c8610 a b) * TCGen.eval a b TCGen.B = (c8611 a b) := rfl
theorem p45022 : (c8611 a b) * TCGen.eval a b TCGen.a = (c8612 a b) := rfl
theorem p45024 : (c8612 a b) * TCGen.eval a b TCGen.b = (c8613 a b) := rfl
theorem p45026 : (c8613 a b) * TCGen.eval a b TCGen.A = (c8614 a b) := rfl
theorem p45028 : (c8614 a b) * TCGen.eval a b TCGen.B = (c8615 a b) := rfl
theorem p45030 : (c8615 a b) * TCGen.eval a b TCGen.a = (c1885 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p1186 a b)) (p1188 a b)) (p4593 a b)) (p45012 a b)) (p45014 a b)) (p45016 a b)) (p45018 a b)) (p45020 a b)) (p45022 a b)) (p45024 a b)) (p45026 a b)) (p45028 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p5531 a b)) (p5535 a b)) (p29256 a b)) rfl
theorem p45031 : (c1885 a b) * TCGen.eval a b TCGen.A = (c8615 a b) := tc_inv a b (p45030 a b)
theorem p45032 : (c8415 a b) * TCGen.eval a b TCGen.b = (c8616 a b) := rfl
theorem p45033 : (c8616 a b) * TCGen.eval a b TCGen.B = (c8415 a b) := tc_inv a b (p45032 a b)
theorem p45034 : (c8616 a b) * TCGen.eval a b TCGen.b = (c8617 a b) := rfl
theorem p45036 : (c8617 a b) * TCGen.eval a b TCGen.b = (c8618 a b) := rfl
theorem p45037 : (c8618 a b) * TCGen.eval a b TCGen.B = (c8617 a b) := tc_inv a b (p45036 a b)
theorem p45038 : (c8618 a b) * TCGen.eval a b TCGen.a = (c8619 a b) := rfl
theorem p45040 : (c8619 a b) * TCGen.eval a b TCGen.b = (c8620 a b) := rfl
theorem p45042 : (c8620 a b) * TCGen.eval a b TCGen.b = (c8572 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p1186 a b)) (p1188 a b)) (p1190 a b)) (p4424 a b)) (p43369 a b)) (p45032 a b)) (p45034 a b)) (p45036 a b)) (p45038 a b)) (p45040 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p5767 a b)) (p5861 a b)) (p29243 a b)) (p5533 a b)) (p44924 a b)) rfl
theorem p45043 : (c8572 a b) * TCGen.eval a b TCGen.B = (c8620 a b) := tc_inv a b (p45042 a b)
theorem p45044 : (c8595 a b) * TCGen.eval a b TCGen.B = (c8621 a b) := rfl
theorem p45046 : (c8621 a b) * TCGen.eval a b TCGen.B = (c1976 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p1186 a b)) (p5688 a b)) (p4425 a b)) (p1191 a b)) (p43106 a b)) (p44984 a b)) (p45044 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c430 a b)) (p5531 a b)) (p29242 a b)) (p5862 a b)) (p36900 a b)) (p4945 a b)) (p2055 a b)) (p2057 a b)) (p18716 a b)) rfl
theorem p45047 : (c1976 a b) * TCGen.eval a b TCGen.b = (c8621 a b) := tc_inv a b (p45046 a b)
theorem p45048 : (c8568 a b) * TCGen.eval a b TCGen.B = (c8622 a b) := rfl
theorem p45049 : (c8622 a b) * TCGen.eval a b TCGen.b = (c8568 a b) := tc_inv a b (p45048 a b)
theorem p45054 : (c1970 a b) * TCGen.eval a b TCGen.b = (c8624 a b) := rfl
theorem p45055 : (c8624 a b) * TCGen.eval a b TCGen.B = (c1970 a b) := tc_inv a b (p45054 a b)
theorem p45057 : (c8570 a b) * TCGen.eval a b TCGen.b = (c8625 a b) := rfl
theorem p45058 : (c8625 a b) * TCGen.eval a b TCGen.B = (c8570 a b) := tc_inv a b (p45057 a b)
theorem p45060 : (c8582 a b) * TCGen.eval a b TCGen.b = (c8626 a b) := rfl
theorem p45061 : (c8626 a b) * TCGen.eval a b TCGen.B = (c8582 a b) := tc_inv a b (p45060 a b)
theorem p45062 : (c8626 a b) * TCGen.eval a b TCGen.b = (c7209 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c431 a b)) (p43064 a b)) (p5750 a b)) (p15562 a b)) (p44952 a b)) (p45060 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c431 a b)) (p5688 a b)) (p4425 a b)) (p43131 a b)) (p4406 a b)) (p39310 a b)) (p37129 a b)) rfl
theorem p45063 : (c7209 a b) * TCGen.eval a b TCGen.B = (c8626 a b) := tc_inv a b (p45062 a b)
theorem p45064 : (c8582 a b) * TCGen.eval a b TCGen.B = (c8627 a b) := rfl
theorem p45065 : (c8627 a b) * TCGen.eval a b TCGen.b = (c8582 a b) := tc_inv a b (p45064 a b)
theorem p45066 : (c8627 a b) * TCGen.eval a b TCGen.B = (c7209 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c431 a b)) (p43064 a b)) (p5803 a b)) (p6037 a b)) (p44952 a b)) (p45064 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c431 a b)) (p1188 a b)) (p1190 a b)) (p43131 a b)) (p4535 a b)) (p4537 a b)) (p37129 a b)) rfl
theorem p45067 : (c7209 a b) * TCGen.eval a b TCGen.b = (c8627 a b) := tc_inv a b (p45066 a b)
theorem p45068 : (c8571 a b) * TCGen.eval a b TCGen.a = (c8628 a b) := rfl
theorem p45069 : (c8628 a b) * TCGen.eval a b TCGen.A = (c8571 a b) := tc_inv a b (p45068 a b)
theorem p45070 : (c8628 a b) * TCGen.eval a b TCGen.a = (c8629 a b) := rfl
theorem p45071 : (c8629 a b) * TCGen.eval a b TCGen.A = (c8628 a b) := tc_inv a b (p45070 a b)
theorem p45072 : (c8629 a b) * TCGen.eval a b TCGen.b = (c8630 a b) := rfl
theorem p45073 : (c8630 a b) * TCGen.eval a b TCGen.B = (c8629 a b) := tc_inv a b (p45072 a b)
theorem p45074 : (c8630 a b) * TCGen.eval a b TCGen.a = (c4103 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c431 a b)) (p43064 a b)) (p5682 a b)) (p1184 a b)) (p5531 a b)) (p5535 a b)) (p5403 a b)) (p43116 a b)) (p44919 a b)) (p44920 a b)) (p45068 a b)) (p45070 a b)) (p45072 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c431 a b)) (p5688 a b)) (p43092 a b)) (p43049 a b)) rfl
theorem p45075 : (c4103 a b) * TCGen.eval a b TCGen.A = (c8630 a b) := tc_inv a b (p45074 a b)
theorem p45076 : (c1866 a b) * TCGen.eval a b TCGen.B = (c8631 a b) := rfl
theorem p45077 : (c8631 a b) * TCGen.eval a b TCGen.b = (c1866 a b) := tc_inv a b (p45076 a b)
theorem p45078 : (c8631 a b) * TCGen.eval a b TCGen.a = (c8632 a b) := rfl
theorem p45080 : (c8632 a b) * TCGen.eval a b TCGen.b = (c8633 a b) := rfl
theorem p45082 : (c8633 a b) * TCGen.eval a b TCGen.a = (c8634 a b) := rfl
theorem p45084 : (c8634 a b) * TCGen.eval a b TCGen.B = (c8635 a b) := rfl
theorem p45086 : (c8635 a b) * TCGen.eval a b TCGen.a = (c8636 a b) := rfl
theorem p45088 : (c8636 a b) * TCGen.eval a b TCGen.b = (c8637 a b) := rfl
theorem p45089 : (c8637 a b) * TCGen.eval a b TCGen.B = (c8636 a b) := tc_inv a b (p45088 a b)
theorem p45090 : (c8637 a b) * TCGen.eval a b TCGen.a = (c8638 a b) := rfl
theorem p45091 : (c8638 a b) * TCGen.eval a b TCGen.A = (c8637 a b) := tc_inv a b (p45090 a b)
theorem p45092 : (c8638 a b) * TCGen.eval a b TCGen.B = (c8639 a b) := rfl
theorem p45093 : (c8639 a b) * TCGen.eval a b TCGen.b = (c8638 a b) := tc_inv a b (p45092 a b)
theorem p45094 : (c8639 a b) * TCGen.eval a b TCGen.a = (c8607 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c431 a b)) (p43064 a b)) (p5750 a b)) (p5787 a b)) (p45076 a b)) (p45078 a b)) (p45080 a b)) (p45082 a b)) (p45084 a b)) (p45086 a b)) (p45088 a b)) (p45090 a b)) (p45092 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c431 a b)) (p1188 a b)) (p4593 a b)) (p45012 a b)) rfl
theorem p45095 : (c8607 a b) * TCGen.eval a b TCGen.A = (c8639 a b) := tc_inv a b (p45094 a b)
theorem p45096 : (c8004 a b) * TCGen.eval a b TCGen.b = (c8640 a b) := rfl
theorem p45097 : (c8640 a b) * TCGen.eval a b TCGen.B = (c8004 a b) := tc_inv a b (p45096 a b)
theorem p45098 : (c8640 a b) * TCGen.eval a b TCGen.A = (c8641 a b) := rfl
theorem p45099 : (c8641 a b) * TCGen.eval a b TCGen.a = (c8640 a b) := tc_inv a b (p45098 a b)
theorem p45100 : (c8641 a b) * TCGen.eval a b TCGen.b = (c8569 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c431 a b)) (p43064 a b)) (p5750 a b)) (p5748 a b)) (p5744 a b)) (p20432 a b)) (p22069 a b)) (p38687 a b)) (p11519 a b)) (p39813 a b)) (p45096 a b)) (p45098 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c431 a b)) (p5688 a b)) (p43369 a b)) (p44912 a b)) (p44914 a b)) rfl
theorem p45101 : (c8569 a b) * TCGen.eval a b TCGen.B = (c8641 a b) := tc_inv a b (p45100 a b)
theorem p45102 : (c2090 a b) * TCGen.eval a b TCGen.b = (c1403 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c431 a b)) (p43064 a b)) (p5750 a b)) (p5748 a b)) (p15585 a b)) (p44777 a b)) (p44779 a b)) (p15115 a b)) (p15113 a b)) (p15426 a b)) (p20477 a b)) (p20459 a b)) (p2934 a b)) (p20253 a b)) (path_step a b (path_step a b (path_nil a b (c431 a b)) (p1188 a b)) (p43106 a b)) rfl
theorem p45103 : (c2090 a b) = (c8595 a b) := tc_col_i a b (p45102 a b) (p44984 a b) rfl
theorem p45104 : (c8595 a b) = (c2090 a b) := tc_sym (p45103 a b)
theorem p45105 : (c2090 a b) = (c8595 a b) := tc_sym (p45104 a b)
theorem p45106 : (c977 a b) = (c8596 a b) := tc_col a b (p45105 a b) (p30931 a b) (p44986 a b)
theorem p45107 : (c8596 a b) = (c977 a b) := tc_sym (p45106 a b)
theorem p45108 : (c2090 a b) = (c8595 a b) := tc_sym (p45104 a b)
theorem p45109 : (c2090 a b) * TCGen.eval a b TCGen.b = (c1403 a b) := tc_cong a b (p45108 a b) (p44985 a b) rfl
theorem p45110 : (c1403 a b) * TCGen.eval a b TCGen.B = (c2090 a b) := tc_inv a b (p45109 a b)
theorem p45111 : (c2090 a b) = (c8595 a b) := tc_sym (p45104 a b)
theorem p45112 : (c2090 a b) * TCGen.eval a b TCGen.B = (c8621 a b) := tc_cong a b (p45111 a b) (p45044 a b) rfl
theorem p45113 : (c8621 a b) * TCGen.eval a b TCGen.b = (c2090 a b) := tc_inv a b (p45112 a b)
theorem p45114 : (c977 a b) = (c8596 a b) := tc_sym (p45107 a b)
theorem p45115 : (c977 a b) * TCGen.eval a b TCGen.b = (c8597 a b) := tc_cong a b (p45114 a b) (p44988 a b) rfl
theorem p45116 : (c8597 a b) * TCGen.eval a b TCGen.B = (c977 a b) := tc_inv a b (p45115 a b)
theorem p45117 : (c2803 a b) * TCGen.eval a b TCGen.b = (c8642 a b) := rfl
theorem p45118 : (c8642 a b) * TCGen.eval a b TCGen.B = (c2803 a b) := tc_inv a b (p45117 a b)
theorem p45119 : (c8642 a b) * TCGen.eval a b TCGen.b = (c8607 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c431 a b)) (p43064 a b)) (p5750 a b)) (p15562 a b)) (p6036 a b)) (p5805 a b)) (p5807 a b)) (p32782 a b)) (p9034 a b)) (p32803 a b)) (p45117 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c431 a b)) (p5688 a b)) (p4425 a b)) (p1191 a b)) (p4593 a b)) (p45012 a b)) rfl
theorem p45120 : (c8607 a b) * TCGen.eval a b TCGen.B = (c8642 a b) := tc_inv a b (p45119 a b)
theorem p45121 : (c8631 a b) * TCGen.eval a b TCGen.B = (c8643 a b) := rfl
theorem p45122 : (c8643 a b) * TCGen.eval a b TCGen.b = (c8631 a b) := tc_inv a b (p45121 a b)
theorem p45123 : (c8643 a b) * TCGen.eval a b TCGen.B = (c8644 a b) := rfl
theorem p45124 : (c8644 a b) * TCGen.eval a b TCGen.b = (c8643 a b) := tc_inv a b (p45123 a b)
theorem p45125 : (c8644 a b) * TCGen.eval a b TCGen.a = (c8645 a b) := rfl
theorem p45126 : (c8645 a b) * TCGen.eval a b TCGen.A = (c8644 a b) := tc_inv a b (p45125 a b)
theorem p45127 : (c8645 a b) * TCGen.eval a b TCGen.B = (c8646 a b) := rfl
theorem p45128 : (c8646 a b) * TCGen.eval a b TCGen.b = (c8645 a b) := tc_inv a b (p45127 a b)
theorem p45129 : (c8646 a b) * TCGen.eval a b TCGen.B = (c8647 a b) := rfl
theorem p45130 : (c8647 a b) * TCGen.eval a b TCGen.b = (c8646 a b) := tc_inv a b (p45129 a b)
theorem p45131 : (c8647 a b) * TCGen.eval a b TCGen.B = (c8392 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c431 a b)) (p43064 a b)) (p5803 a b)) (p6037 a b)) (p15563 a b)) (p5787 a b)) (p45076 a b)) (p45121 a b)) (p45123 a b)) (p45125 a b)) (p45127 a b)) (p45129 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c431 a b)) (p1188 a b)) (p1190 a b)) (p4424 a b)) (p43092 a b)) rfl
theorem p45132 : (c8392 a b) * TCGen.eval a b TCGen.b = (c8647 a b) := tc_inv a b (p45131 a b)
theorem p45133 : (c8581 a b) * TCGen.eval a b TCGen.a = (c8648 a b) := rfl
theorem p45134 : (c8648 a b) * TCGen.eval a b TCGen.A = (c8581 a b) := tc_inv a b (p45133 a b)
theorem p45136 : (c2713 a b) * TCGen.eval a b TCGen.B = (c8649 a b) := rfl
theorem p45137 : (c8649 a b) * TCGen.eval a b TCGen.b = (c2713 a b) := tc_inv a b (p45136 a b)
theorem p45139 : (c8581 a b) * TCGen.eval a b TCGen.B = (c8650 a b) := rfl
theorem p45140 : (c8650 a b) * TCGen.eval a b TCGen.b = (c8581 a b) := tc_inv a b (p45139 a b)
theorem p45142 : (c1867 a b) * TCGen.eval a b TCGen.b = (c8651 a b) := rfl
theorem p45143 : (c8651 a b) * TCGen.eval a b TCGen.B = (c1867 a b) := tc_inv a b (p45142 a b)
theorem p45145 : (c2809 a b) * TCGen.eval a b TCGen.b = (c8652 a b) := rfl
theorem p45146 : (c8652 a b) * TCGen.eval a b TCGen.B = (c2809 a b) := tc_inv a b (p45145 a b)
theorem p45148 : (c8624 a b) * TCGen.eval a b TCGen.A = (c8653 a b) := rfl
theorem p45149 : (c8653 a b) * TCGen.eval a b TCGen.a = (c8624 a b) := tc_inv a b (p45148 a b)
theorem p45150 : (c8653 a b) * TCGen.eval a b TCGen.a = (c8621 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p43106 a b)) (p44910 a b)) (p19320 a b)) (p19319 a b)) (p45054 a b)) (p45148 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p43106 a b)) (p45110 a b)) (p20254 a b)) (p20253 a b)) (p45112 a b)) rfl
theorem p45151 : (c8624 a b) = (c8621 a b) := tc_col a b rfl (p45149 a b) (p45150 a b)
theorem p45152 : (c8621 a b) = (c8624 a b) := tc_sym (p45151 a b)
theorem p45153 : (c8624 a b) = (c8621 a b) := tc_sym (p45152 a b)
theorem p45154 : (c8621 a b) = (c8624 a b) := tc_sym (p45153 a b)
theorem p45155 : (c8621 a b) * TCGen.eval a b TCGen.A = (c8653 a b) := tc_cong a b (p45154 a b) (p45148 a b) rfl
theorem p45156 : (c8653 a b) * TCGen.eval a b TCGen.a = (c8621 a b) := tc_inv a b (p45155 a b)
theorem p45157 : (c8621 a b) = (c8624 a b) := tc_sym (p45153 a b)
theorem p45158 : (c1976 a b) = (c1970 a b) := tc_col a b (p45157 a b) (p45046 a b) (p45055 a b)
theorem p45159 : (c1970 a b) = (c1976 a b) := tc_sym (p45158 a b)
theorem p45160 : (c1976 a b) = (c1970 a b) := tc_sym (p45159 a b)
theorem p45161 : (c1970 a b) = (c1976 a b) := tc_sym (p45160 a b)
theorem p45162 : (c697 a b) = (c686 a b) := tc_col a b (p45161 a b) (p18720 a b) (p18717 a b)
theorem p45163 : (c686 a b) = (c697 a b) := tc_sym (p45162 a b)
theorem p45164 : (c697 a b) = (c686 a b) := tc_sym (p45163 a b)
theorem p45165 : (c1970 a b) = (c1976 a b) := tc_sym (p45160 a b)
theorem p45166 : (c699 a b) = (c688 a b) := tc_col a b (p45165 a b) (p19320 a b) (p19323 a b)
theorem p45167 : (c688 a b) = (c699 a b) := tc_sym (p45166 a b)
theorem p45168 : (c699 a b) = (c688 a b) := tc_sym (p45167 a b)
theorem p45169 : (c1970 a b) = (c1976 a b) := tc_sym (p45160 a b)
theorem p45170 : (c1970 a b) * TCGen.eval a b TCGen.b = (c8621 a b) := tc_cong a b (p45169 a b) (p45047 a b) rfl
theorem p45171 : (c8621 a b) * TCGen.eval a b TCGen.B = (c1970 a b) := tc_inv a b (p45170 a b)
theorem p45172 : (c686 a b) = (c697 a b) := tc_sym (p45164 a b)
theorem p45173 : (c687 a b) = (c698 a b) := tc_col a b (p45172 a b) (p2059 a b) (p2085 a b)
theorem p45174 : (c698 a b) = (c687 a b) := tc_sym (p45173 a b)
theorem p45175 : (c686 a b) = (c697 a b) := tc_sym (p45164 a b)
theorem p45176 : (c686 a b) * TCGen.eval a b TCGen.A = (c1970 a b) := tc_cong a b (p45175 a b) (p18719 a b) rfl
theorem p45177 : (c1970 a b) * TCGen.eval a b TCGen.a = (c686 a b) := tc_inv a b (p45176 a b)
theorem p45178 : (c686 a b) = (c697 a b) := tc_sym (p45164 a b)
theorem p45179 : (c686 a b) * TCGen.eval a b TCGen.b = (c696 a b) := tc_cong a b (p45178 a b) (p2084 a b) rfl
theorem p45180 : (c696 a b) * TCGen.eval a b TCGen.B = (c686 a b) := tc_inv a b (p45179 a b)
theorem p45184 : (c688 a b) = (c699 a b) := tc_sym (p45168 a b)
theorem p45185 : (c688 a b) * TCGen.eval a b TCGen.a = (c1970 a b) := tc_cong a b (p45184 a b) (p19319 a b) rfl
theorem p45186 : (c1970 a b) * TCGen.eval a b TCGen.A = (c688 a b) := tc_inv a b (p45185 a b)
theorem p45187 : (c688 a b) = (c699 a b) := tc_sym (p45168 a b)
theorem p45188 : (c688 a b) * TCGen.eval a b TCGen.B = (c700 a b) := tc_cong a b (p45187 a b) (p2089 a b) rfl
theorem p45189 : (c700 a b) * TCGen.eval a b TCGen.b = (c688 a b) := tc_inv a b (p45188 a b)
theorem p45190 : (c687 a b) = (c698 a b) := tc_sym (p45174 a b)
theorem p45191 : (c687 a b) * TCGen.eval a b TCGen.B = (c8395 a b) := tc_cong a b (p45190 a b) (p43223 a b) rfl
theorem p45192 : (c8395 a b) * TCGen.eval a b TCGen.b = (c687 a b) := tc_inv a b (p45191 a b)
theorem p45193 : (c8621 a b) * TCGen.eval a b TCGen.a = (c8654 a b) := rfl
theorem p45194 : (c8654 a b) * TCGen.eval a b TCGen.A = (c8621 a b) := tc_inv a b (p45193 a b)
theorem p45195 : (c8654 a b) * TCGen.eval a b TCGen.b = (c8655 a b) := rfl
theorem p45196 : (c8655 a b) * TCGen.eval a b TCGen.B = (c8654 a b) := tc_inv a b (p45195 a b)
theorem p45197 : (c8655 a b) * TCGen.eval a b TCGen.b = (c8656 a b) := rfl
theorem p45199 : (c8656 a b) * TCGen.eval a b TCGen.a = (c8650 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p43106 a b)) (p44910 a b)) (p45170 a b)) (p45193 a b)) (p45195 a b)) (p45197 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p1189 a b)) (p5688 a b)) (p43092 a b)) (p44951 a b)) (p45139 a b)) rfl
theorem p45200 : (c8650 a b) * TCGen.eval a b TCGen.A = (c8656 a b) := tc_inv a b (p45199 a b)
theorem p45201 : (c8654 a b) * TCGen.eval a b TCGen.B = (c8657 a b) := rfl
theorem p45203 : (c8657 a b) * TCGen.eval a b TCGen.B = (c8658 a b) := rfl
theorem p45205 : (c8658 a b) * TCGen.eval a b TCGen.a = (c8646 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p43106 a b)) (p45110 a b)) (p45112 a b)) (p45193 a b)) (p45201 a b)) (p45203 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p1190 a b)) (p4424 a b)) (p43092 a b)) (p45132 a b)) (p45130 a b)) rfl
theorem p45206 : (c8646 a b) * TCGen.eval a b TCGen.A = (c8658 a b) := tc_inv a b (p45205 a b)
theorem p45207 : (c8608 a b) * TCGen.eval a b TCGen.a = (c8659 a b) := rfl
theorem p45209 : (c8659 a b) * TCGen.eval a b TCGen.a = (c8660 a b) := rfl
theorem p45211 : (c8660 a b) * TCGen.eval a b TCGen.B = (c8661 a b) := rfl
theorem p45213 : (c8661 a b) * TCGen.eval a b TCGen.a = (c8662 a b) := rfl
theorem p45215 : (c8662 a b) * TCGen.eval a b TCGen.a = (c8663 a b) := rfl
theorem p45216 : (c8663 a b) * TCGen.eval a b TCGen.A = (c8662 a b) := tc_inv a b (p45215 a b)
theorem p45217 : (c8663 a b) * TCGen.eval a b TCGen.a = (c1553 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p43106 a b)) (p43119 a b)) (p4590 a b)) (p45012 a b)) (p45014 a b)) (p45207 a b)) (p45209 a b)) (p45211 a b)) (p45213 a b)) (p45215 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p1190 a b)) (p43131 a b)) (p4403 a b)) (p1195 a b)) (p4737 a b)) rfl
theorem p45218 : (c1553 a b) * TCGen.eval a b TCGen.A = (c8663 a b) := tc_inv a b (p45217 a b)
theorem p45219 : (c1718 a b) * TCGen.eval a b TCGen.A = (c8664 a b) := rfl
theorem p45220 : (c8664 a b) * TCGen.eval a b TCGen.a = (c1718 a b) := tc_inv a b (p45219 a b)
theorem p45221 : (c1718 a b) * TCGen.eval a b TCGen.a = (c8665 a b) := rfl
theorem p45222 : (c8665 a b) * TCGen.eval a b TCGen.A = (c1718 a b) := tc_inv a b (p45221 a b)
theorem p45223 : (c8665 a b) * TCGen.eval a b TCGen.b = (c979 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p43106 a b)) (p43119 a b)) (p3668 a b)) (p43163 a b)) (p43162 a b)) (p3670 a b)) (p5339 a b)) (p45219 a b)) (p45220 a b)) (p45221 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p43106 a b)) (p45110 a b)) (p20254 a b)) (p2932 a b)) (p2931 a b)) rfl
theorem p45224 : (c979 a b) * TCGen.eval a b TCGen.B = (c8665 a b) := tc_inv a b (p45223 a b)
theorem p45225 : (c1231 a b) * TCGen.eval a b TCGen.a = (c8666 a b) := rfl
theorem p45226 : (c8666 a b) * TCGen.eval a b TCGen.A = (c1231 a b) := tc_inv a b (p45225 a b)
theorem p45227 : (c8666 a b) * TCGen.eval a b TCGen.a = (c8667 a b) := rfl
theorem p45228 : (c8667 a b) * TCGen.eval a b TCGen.A = (c8666 a b) := tc_inv a b (p45227 a b)
theorem p45229 : (c8667 a b) * TCGen.eval a b TCGen.b = (c8668 a b) := rfl
theorem p45231 : (c8668 a b) * TCGen.eval a b TCGen.b = (c8669 a b) := rfl
theorem p45233 : (c8669 a b) * TCGen.eval a b TCGen.a = (c8670 a b) := rfl
theorem p45234 : (c8670 a b) * TCGen.eval a b TCGen.A = (c8669 a b) := tc_inv a b (p45233 a b)
theorem p45235 : (c8670 a b) * TCGen.eval a b TCGen.a = (c4111 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p43106 a b)) (p43119 a b)) (p3668 a b)) (p5100 a b)) (p45225 a b)) (p45227 a b)) (p45229 a b)) (p45231 a b)) (p45233 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p1189 a b)) (p5688 a b)) (p43092 a b)) (p43049 a b)) (p13996 a b)) (p43279 a b)) rfl
theorem p45236 : (c4111 a b) * TCGen.eval a b TCGen.A = (c8670 a b) := tc_inv a b (p45235 a b)
theorem p45237 : (c8667 a b) * TCGen.eval a b TCGen.B = (c8671 a b) := rfl
theorem p45238 : (c8671 a b) * TCGen.eval a b TCGen.b = (c8667 a b) := tc_inv a b (p45237 a b)
theorem p45239 : (c8671 a b) * TCGen.eval a b TCGen.B = (c8672 a b) := rfl
theorem p45240 : (c8672 a b) * TCGen.eval a b TCGen.b = (c8671 a b) := tc_inv a b (p45239 a b)
theorem p45241 : (c8672 a b) * TCGen.eval a b TCGen.a = (c8673 a b) := rfl
theorem p45242 : (c8673 a b) * TCGen.eval a b TCGen.A = (c8672 a b) := tc_inv a b (p45241 a b)
theorem p45243 : (c8673 a b) * TCGen.eval a b TCGen.a = (c8674 a b) := rfl
theorem p45244 : (c8674 a b) * TCGen.eval a b TCGen.A = (c8673 a b) := tc_inv a b (p45243 a b)
theorem p45245 : (c8674 a b) * TCGen.eval a b TCGen.B = (c4104 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p43106 a b)) (p43119 a b)) (p3667 a b)) (p3795 a b)) (p45225 a b)) (p45227 a b)) (p45237 a b)) (p45239 a b)) (p45241 a b)) (p45243 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p1190 a b)) (p4424 a b)) (p43092 a b)) (p43049 a b)) (p13997 a b)) rfl
theorem p45246 : (c4104 a b) * TCGen.eval a b TCGen.b = (c8674 a b) := tc_inv a b (p45245 a b)
theorem p45247 : (c5379 a b) * TCGen.eval a b TCGen.b = (c4792 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p43106 a b)) (p44910 a b)) (p45186 a b)) (p2063 a b)) (p20659 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p1189 a b)) (p43064 a b)) (p5803 a b)) (p5993 a b)) (p32818 a b)) (p15139 a b)) (p15137 a b)) (p35954 a b)) (p39654 a b)) (p16455 a b)) rfl
theorem p45248 : (c4792 a b) * TCGen.eval a b TCGen.B = (c5379 a b) := tc_inv a b (p45247 a b)
theorem p45249 : (c5157 a b) * TCGen.eval a b TCGen.a = (c4426 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p43106 a b)) (p44910 a b)) (p45186 a b)) (p45188 a b)) (p20655 a b)) (p20665 a b)) (p18489 a b)) (p18487 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p1190 a b)) (p1192 a b)) (p4474 a b)) (p4472 a b)) (p14584 a b)) (p35988 a b)) (p15117 a b)) rfl
theorem p45250 : (c5157 a b) = (c4425 a b) := tc_col_i a b (p45249 a b) (p15115 a b) rfl
theorem p45251 : (c4425 a b) = (c5157 a b) := tc_sym (p45250 a b)
theorem p45252 : (c5157 a b) = (c4425 a b) := tc_sym (p45251 a b)
theorem p45253 : (c4425 a b) = (c5157 a b) := tc_sym (p45252 a b)
theorem p45254 : (c4425 a b) * TCGen.eval a b TCGen.A = (c7627 a b) := tc_cong a b (p45253 a b) (p41703 a b) rfl
theorem p45255 : (c7627 a b) * TCGen.eval a b TCGen.a = (c4425 a b) := tc_inv a b (p45254 a b)
theorem p45256 : (c4425 a b) = (c5157 a b) := tc_sym (p45252 a b)
theorem p45257 : (c4856 a b) = (c5158 a b) := tc_col a b (p45256 a b) (p39025 a b) (p18486 a b)
theorem p45258 : (c5158 a b) = (c4856 a b) := tc_sym (p45257 a b)
theorem p45259 : (c4425 a b) = (c5157 a b) := tc_sym (p45252 a b)
theorem p45260 : (c4424 a b) = (c5156 a b) := tc_col a b (p45259 a b) (p15113 a b) (p18485 a b)
theorem p45261 : (c5156 a b) = (c4424 a b) := tc_sym (p45260 a b)
theorem p45262 : (c4856 a b) = (c5158 a b) := tc_sym (p45258 a b)
theorem p45263 : (c4856 a b) * TCGen.eval a b TCGen.a = (c5159 a b) := tc_cong a b (p45262 a b) (p18488 a b) rfl
theorem p45264 : (c5159 a b) * TCGen.eval a b TCGen.A = (c4856 a b) := tc_inv a b (p45263 a b)
theorem p45265 : (c4856 a b) = (c5158 a b) := tc_sym (p45258 a b)
theorem p45266 : (c4856 a b) * TCGen.eval a b TCGen.b = (c5162 a b) := tc_cong a b (p45265 a b) (p31247 a b) rfl
theorem p45267 : (c5162 a b) * TCGen.eval a b TCGen.B = (c4856 a b) := tc_inv a b (p45266 a b)
theorem p45268 : (c4424 a b) = (c5156 a b) := tc_sym (p45261 a b)
theorem p45269 : (c4424 a b) * TCGen.eval a b TCGen.A = (c1927 a b) := tc_cong a b (p45268 a b) (p37065 a b) rfl
theorem p45270 : (c1927 a b) * TCGen.eval a b TCGen.a = (c4424 a b) := tc_inv a b (p45269 a b)
theorem p45271 : (c4424 a b) = (c5156 a b) := tc_sym (p45261 a b)
theorem p45272 : (c4424 a b) * TCGen.eval a b TCGen.B = (c5162 a b) := tc_cong a b (p45271 a b) (p18496 a b) rfl
theorem p45273 : (c5162 a b) * TCGen.eval a b TCGen.b = (c4424 a b) := tc_inv a b (p45272 a b)
theorem p45274 : (c8597 a b) * TCGen.eval a b TCGen.b = (c975 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p43106 a b)) (p44910 a b)) (p45170 a b)) (p45113 a b)) (p30931 a b)) (p45115 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c432 a b)) (p1189 a b)) (p5688 a b)) (p4425 a b)) (p43131 a b)) (p4406 a b)) (p39310 a b)) (p4538 a b)) (p37141 a b)) (p2926 a b)) rfl
theorem p45275 : (c8597 a b) = (c987 a b) := tc_col_i a b (p45274 a b) (p3612 a b) rfl
theorem p45276 : (c987 a b) = (c8597 a b) := tc_sym (p45275 a b)
theorem p45277 : (c8597 a b) = (c987 a b) := tc_sym (p45276 a b)
theorem p45278 : (c987 a b) = (c8597 a b) := tc_sym (p45277 a b)
theorem p45279 : (c3394 a b) = (c8598 a b) := tc_col a b (p45278 a b) (p10983 a b) (p44990 a b)
theorem p45280 : (c8598 a b) = (c3394 a b) := tc_sym (p45279 a b)
theorem p45281 : (c987 a b) = (c8597 a b) := tc_sym (p45277 a b)
theorem p45282 : (c988 a b) = (c977 a b) := tc_col a b (p45281 a b) (p2961 a b) (p45116 a b)
theorem p45283 : (c977 a b) = (c988 a b) := tc_sym (p45282 a b)
theorem p45284 : (c988 a b) = (c977 a b) := tc_sym (p45283 a b)
theorem p45285 : (c3394 a b) = (c8598 a b) := tc_sym (p45280 a b)
theorem p45286 : (c7210 a b) = (c8599 a b) := tc_col a b (p45285 a b) (p30959 a b) (p44992 a b)
theorem p45287 : (c8599 a b) = (c7210 a b) := tc_sym (p45286 a b)
theorem p45288 : (c977 a b) = (c988 a b) := tc_sym (p45284 a b)
theorem p45289 : (c978 a b) = (c989 a b) := tc_col a b (p45288 a b) (p2929 a b) (p2963 a b)
theorem p45290 : (c989 a b) = (c978 a b) := tc_sym (p45289 a b)
theorem p45291 : (c977 a b) = (c988 a b) := tc_sym (p45284 a b)
theorem p45292 : (c2090 a b) = (c2084 a b) := tc_col a b (p45291 a b) (p30930 a b) (p30933 a b)
theorem p45293 : (c2084 a b) = (c2090 a b) := tc_sym (p45292 a b)
theorem p45294 : (c2090 a b) = (c2084 a b) := tc_sym (p45293 a b)
theorem p45295 : (c977 a b) = (c988 a b) := tc_sym (p45284 a b)
theorem p45296 : (c977 a b) * TCGen.eval a b TCGen.b = (c987 a b) := tc_cong a b (p45295 a b) (p2962 a b) rfl
theorem p45297 : (c987 a b) * TCGen.eval a b TCGen.B = (c977 a b) := tc_inv a b (p45296 a b)
theorem p45298 : (c7210 a b) = (c8599 a b) := tc_sym (p45287 a b)
theorem p45299 : (c3679 a b) = (c8600 a b) := tc_col a b (p45298 a b) (p43727 a b) (p44994 a b)
theorem p45300 : (c8600 a b) = (c3679 a b) := tc_sym (p45299 a b)
theorem p45301 : (c978 a b) = (c989 a b) := tc_sym (p45290 a b)
theorem p45302 : (c979 a b) = (c990 a b) := tc_col a b (p45301 a b) (p2931 a b) (p2965 a b)
theorem p45303 : (c990 a b) = (c979 a b) := tc_sym (p45302 a b)
theorem p45304 : (c2084 a b) = (c2090 a b) := tc_sym (p45294 a b)
theorem p45305 : (c2084 a b) * TCGen.eval a b TCGen.a = (c977 a b) := tc_cong a b (p45304 a b) (p30931 a b) rfl
theorem p45306 : (c977 a b) * TCGen.eval a b TCGen.A = (c2084 a b) := tc_inv a b (p45305 a b)
theorem p45307 : (c2084 a b) * TCGen.eval a b TCGen.A = (c979 a b) := tc_cong a b rfl (p20251 a b) (p45303 a b)
theorem p45308 : (c979 a b) * TCGen.eval a b TCGen.a = (c2084 a b) := tc_inv a b (p45307 a b)
theorem p45309 : (c2084 a b) = (c2090 a b) := tc_sym (p45294 a b)
theorem p45310 : (c2084 a b) * TCGen.eval a b TCGen.b = (c1403 a b) := tc_cong a b (p45309 a b) (p45109 a b) rfl
theorem p45311 : (c1403 a b) * TCGen.eval a b TCGen.B = (c2084 a b) := tc_inv a b (p45310 a b)
theorem p45312 : (c2084 a b) = (c2090 a b) := tc_sym (p45294 a b)
theorem p45313 : (c2084 a b) * TCGen.eval a b TCGen.B = (c8621 a b) := tc_cong a b (p45312 a b) (p45112 a b) rfl
theorem p45314 : (c8621 a b) * TCGen.eval a b TCGen.b = (c2084 a b) := tc_inv a b (p45313 a b)
theorem p45315 : (c3679 a b) = (c8600 a b) := tc_sym (p45300 a b)
theorem p45316 : (c3678 a b) = (c8601 a b) := tc_col a b (p45315 a b) (p12215 a b) (p44996 a b)
theorem p45317 : (c8601 a b) = (c3678 a b) := tc_sym (p45316 a b)
theorem p45318 : (c2084 a b) * TCGen.eval a b TCGen.A = (c979 a b) := tc_inv a b (p45308 a b)
theorem p45319 : (c979 a b) = (c990 a b) := tc_sym (p45303 a b)
theorem p45320 : (c8665 a b) = (c991 a b) := tc_col a b (p45319 a b) (p45224 a b) (p2967 a b)
theorem p45321 : (c991 a b) = (c8665 a b) := tc_sym (p45320 a b)
theorem p45322 : (c8665 a b) = (c991 a b) := tc_sym (p45321 a b)
theorem p45323 : (c3678 a b) = (c8601 a b) := tc_sym (p45317 a b)
theorem p45324 : (c4115 a b) = (c8602 a b) := tc_col a b (p45323 a b) (p43836 a b) (p44998 a b)
theorem p45325 : (c8602 a b) = (c4115 a b) := tc_sym (p45324 a b)
theorem p45326 : (c991 a b) = (c8665 a b) := tc_sym (p45322 a b)
theorem p45327 : (c5304 a b) = (c1718 a b) := tc_col a b (p45326 a b) (p20193 a b) (p45222 a b)
theorem p45328 : (c1718 a b) = (c5304 a b) := tc_sym (p45327 a b)
theorem p45329 : (c5304 a b) = (c1718 a b) := tc_sym (p45328 a b)
theorem p45330 : (c991 a b) = (c8665 a b) := tc_sym (p45322 a b)
theorem p45331 : (c991 a b) * TCGen.eval a b TCGen.b = (c979 a b) := tc_cong a b (p45330 a b) (p45223 a b) rfl
theorem p45332 : (c979 a b) * TCGen.eval a b TCGen.B = (c991 a b) := tc_inv a b (p45331 a b)
theorem p45333 : (c4115 a b) = (c8602 a b) := tc_sym (p45325 a b)
theorem p45334 : (c3284 a b) = (c8603 a b) := tc_col a b (p45333 a b) (p41543 a b) (p45000 a b)
theorem p45335 : (c8603 a b) = (c3284 a b) := tc_sym (p45334 a b)
theorem p45336 : (c1718 a b) = (c5304 a b) := tc_sym (p45329 a b)
theorem p45337 : (c1718 a b) * TCGen.eval a b TCGen.a = (c991 a b) := tc_cong a b (p45336 a b) (p20192 a b) rfl
theorem p45338 : (c991 a b) * TCGen.eval a b TCGen.A = (c1718 a b) := tc_inv a b (p45337 a b)
theorem p45339 : (c1718 a b) = (c5304 a b) := tc_sym (p45329 a b)
theorem p45340 : (c8664 a b) = (c5303 a b) := tc_col a b (p45339 a b) (p45219 a b) (p20191 a b)
theorem p45341 : (c5303 a b) = (c8664 a b) := tc_sym (p45340 a b)
theorem p45342 : (c8664 a b) = (c5303 a b) := tc_sym (p45341 a b)
theorem p45343 : (c3284 a b) = (c8603 a b) := tc_sym (p45335 a b)
theorem p45344 : (c3284 a b) * TCGen.eval a b TCGen.a = (c8572 a b) := tc_cong a b (p45343 a b) (p45002 a b) rfl
theorem p45345 : (c8572 a b) * TCGen.eval a b TCGen.A = (c3284 a b) := tc_inv a b (p45344 a b)
theorem p45346 : (c5303 a b) = (c8664 a b) := tc_sym (p45342 a b)
theorem p45347 : (c5303 a b) * TCGen.eval a b TCGen.a = (c1718 a b) := tc_cong a b (p45346 a b) (p45220 a b) rfl
theorem p45348 : (c1718 a b) * TCGen.eval a b TCGen.A = (c5303 a b) := tc_inv a b (p45347 a b)
theorem p45349 : (c1553 a b) * TCGen.eval a b TCGen.a = (c8675 a b) := rfl
theorem p45350 : (c8675 a b) * TCGen.eval a b TCGen.A = (c1553 a b) := tc_inv a b (p45349 a b)
theorem p45351 : (c8675 a b) * TCGen.eval a b TCGen.b = (c8639 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p1192 a b)) (p4737 a b)) (p45349 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p1191 a b)) (p4593 a b)) (p45012 a b)) (p45095 a b)) rfl
theorem p45353 : (c1554 a b) * TCGen.eval a b TCGen.B = (c8676 a b) := rfl
theorem p45354 : (c8676 a b) * TCGen.eval a b TCGen.b = (c1554 a b) := tc_inv a b (p45353 a b)
theorem p45355 : (c8676 a b) * TCGen.eval a b TCGen.a = (c8647 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p1192 a b)) (p4474 a b)) (p4738 a b)) (p45353 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p4424 a b)) (p43092 a b)) (p45132 a b)) rfl
theorem p45357 : (c3870 a b) * TCGen.eval a b TCGen.a = (c8392 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p1192 a b)) (p1194 a b)) (p4419 a b)) (p1561 a b)) (p12045 a b)) (p12052 a b)) (p12795 a b)) (p12797 a b)) (p12799 a b)) (path_step a b (path_step a b (path_nil a b (c433 a b)) (p4424 a b)) (p43092 a b)) rfl
theorem p45358 : (c3870 a b) = (c4103 a b) := tc_col_i a b (p45357 a b) (p43049 a b) rfl
theorem p45359 : (c4103 a b) = (c3870 a b) := tc_sym (p45358 a b)
theorem p45360 : (c3870 a b) = (c4103 a b) := tc_sym (p45359 a b)
theorem p45361 : (c3870 a b) * TCGen.eval a b TCGen.a = (c8392 a b) := tc_cong a b (p45360 a b) (p43048 a b) rfl
theorem p45362 : (c8392 a b) * TCGen.eval a b TCGen.A = (c3870 a b) := tc_inv a b (p45361 a b)
theorem p45363 : (c3870 a b) = (c4103 a b) := tc_sym (p45359 a b)
theorem p45364 : (c8415 a b) = (c8630 a b) := tc_col a b (p45363 a b) (p43372 a b) (p45075 a b)
theorem p45365 : (c8630 a b) = (c8415 a b) := tc_sym (p45364 a b)
theorem p45366 : (c3870 a b) = (c4103 a b) := tc_sym (p45359 a b)
theorem p45367 : (c3869 a b) = (c4104 a b) := tc_col a b (p45366 a b) (p12800 a b) (p13997 a b)
theorem p45368 : (c4104 a b) = (c3869 a b) := tc_sym (p45367 a b)
theorem p45369 : (c3870 a b) = (c4103 a b) := tc_sym (p45359 a b)
theorem p45370 : (c3865 a b) = (c4102 a b) := tc_col a b (p45369 a b) (p43286 a b) (p13996 a b)
theorem p45371 : (c4102 a b) = (c3865 a b) := tc_sym (p45370 a b)
theorem p45372 : (c8415 a b) = (c8630 a b) := tc_sym (p45365 a b)
theorem p45373 : (c8568 a b) = (c8629 a b) := tc_col a b (p45372 a b) (p44912 a b) (p45073 a b)
theorem p45374 : (c8629 a b) = (c8568 a b) := tc_sym (p45373 a b)
theorem p45375 : (c3869 a b) = (c4104 a b) := tc_sym (p45368 a b)
theorem p45376 : (c3869 a b) * TCGen.eval a b TCGen.a = (c4105 a b) := tc_cong a b (p45375 a b) (p13999 a b) rfl
theorem p45377 : (c4105 a b) * TCGen.eval a b TCGen.A = (c3869 a b) := tc_inv a b (p45376 a b)
theorem p45378 : (c3869 a b) = (c4104 a b) := tc_sym (p45368 a b)
theorem p45379 : (c4976 a b) = (c8674 a b) := tc_col a b (p45378 a b) (p17002 a b) (p45246 a b)
theorem p45380 : (c8674 a b) = (c4976 a b) := tc_sym (p45379 a b)
theorem p45381 : (c3865 a b) = (c4102 a b) := tc_sym (p45371 a b)
theorem p45382 : (c8421 a b) = (c4101 a b) := tc_col a b (p45381 a b) (p43390 a b) (p13994 a b)
theorem p45383 : (c4101 a b) = (c8421 a b) := tc_sym (p45382 a b)
theorem p45384 : (c8421 a b) = (c4101 a b) := tc_sym (p45383 a b)
theorem p45385 : (c3865 a b) = (c4102 a b) := tc_sym (p45371 a b)
theorem p45386 : (c3864 a b) = (c4111 a b) := tc_col a b (p45385 a b) (p12786 a b) (p43279 a b)
theorem p45387 : (c4111 a b) = (c3864 a b) := tc_sym (p45386 a b)
theorem p45388 : (c8568 a b) = (c8629 a b) := tc_sym (p45374 a b)
theorem p45389 : (c8569 a b) = (c8628 a b) := tc_col a b (p45388 a b) (p44914 a b) (p45071 a b)
theorem p45390 : (c8628 a b) = (c8569 a b) := tc_sym (p45389 a b)
theorem p45391 : (c4976 a b) = (c8674 a b) := tc_sym (p45380 a b)
theorem p45392 : (c4977 a b) = (c8673 a b) := tc_col a b (p45391 a b) (p17004 a b) (p45244 a b)
theorem p45393 : (c8673 a b) = (c4977 a b) := tc_sym (p45392 a b)
theorem p45394 : (c4101 a b) = (c8421 a b) := tc_sym (p45384 a b)
theorem p45395 : (c4101 a b) * TCGen.eval a b TCGen.a = (c3865 a b) := tc_cong a b (p45394 a b) (p43389 a b) rfl
theorem p45396 : (c3865 a b) * TCGen.eval a b TCGen.A = (c4101 a b) := tc_inv a b (p45395 a b)
theorem p45397 : (c4101 a b) = (c8421 a b) := tc_sym (p45384 a b)
theorem p45398 : (c8228 a b) = (c8420 a b) := tc_col a b (p45397 a b) (p42052 a b) (p43388 a b)
theorem p45399 : (c8420 a b) = (c8228 a b) := tc_sym (p45398 a b)
theorem p45400 : (c3864 a b) = (c4111 a b) := tc_sym (p45387 a b)
theorem p45401 : (c3864 a b) * TCGen.eval a b TCGen.A = (c8670 a b) := tc_cong a b (p45400 a b) (p45236 a b) rfl
theorem p45402 : (c8670 a b) * TCGen.eval a b TCGen.a = (c3864 a b) := tc_inv a b (p45401 a b)
theorem p45406 : (c8569 a b) = (c8628 a b) := tc_sym (p45390 a b)
theorem p45407 : (c8569 a b) * TCGen.eval a b TCGen.A = (c8571 a b) := tc_cong a b (p45406 a b) (p45069 a b) rfl
theorem p45408 : (c8571 a b) * TCGen.eval a b TCGen.a = (c8569 a b) := tc_inv a b (p45407 a b)
theorem p45409 : (c4977 a b) = (c8673 a b) := tc_sym (p45393 a b)
theorem p45410 : (c4977 a b) * TCGen.eval a b TCGen.A = (c8672 a b) := tc_cong a b (p45409 a b) (p45242 a b) rfl
theorem p45412 : (c8228 a b) = (c8420 a b) := tc_sym (p45399 a b)
theorem p45413 : (c8229 a b) = (c8419 a b) := tc_col a b (p45412 a b) (p42054 a b) (p43386 a b)
theorem p45414 : (c8419 a b) = (c8229 a b) := tc_sym (p45413 a b)
theorem p45418 : (c8229 a b) = (c8419 a b) := tc_sym (p45414 a b)
theorem p45419 : (c8229 a b) * TCGen.eval a b TCGen.A = (c1002 a b) := tc_cong a b (p45418 a b) (p43384 a b) rfl
theorem p45420 : (c1002 a b) * TCGen.eval a b TCGen.a = (c8229 a b) := tc_inv a b (p45419 a b)
theorem p45421 : (c7204 a b) * TCGen.eval a b TCGen.a = (c7207 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p1192 a b)) (p1194 a b)) (p4404 a b)) (p4535 a b)) (p37138 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p1191 a b)) (p4593 a b)) (p4591 a b)) (p43118 a b)) (p45311 a b)) (p45318 a b)) (p2932 a b)) (p2930 a b)) (p2928 a b)) (p30951 a b)) rfl
theorem p45422 : (c7204 a b) = (c7225 a b) := tc_col_i a b (p45421 a b) (p31009 a b) rfl
theorem p45423 : (c7225 a b) = (c7204 a b) := tc_sym (p45422 a b)
theorem p45424 : (c7204 a b) = (c7225 a b) := tc_sym (p45423 a b)
theorem p45425 : (c7204 a b) * TCGen.eval a b TCGen.a = (c7207 a b) := tc_cong a b (p45424 a b) (p31008 a b) rfl
theorem p45426 : (c7207 a b) * TCGen.eval a b TCGen.A = (c7204 a b) := tc_inv a b (p45425 a b)
theorem p45427 : (c7204 a b) = (c7225 a b) := tc_sym (p45423 a b)
theorem p45428 : (c1572 a b) = (c7224 a b) := tc_col a b (p45427 a b) (p30944 a b) (p31007 a b)
theorem p45429 : (c7224 a b) = (c1572 a b) := tc_sym (p45428 a b)
theorem p45430 : (c1572 a b) = (c7224 a b) := tc_sym (p45429 a b)
theorem p45431 : (c1572 a b) * TCGen.eval a b TCGen.A = (c2135 a b) := tc_cong a b (p45430 a b) (p31005 a b) rfl
theorem p45432 : (c2135 a b) * TCGen.eval a b TCGen.a = (c1572 a b) := tc_inv a b (p45431 a b)
theorem p45433 : (c4579 a b) * TCGen.eval a b TCGen.B = (c8415 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p1192 a b)) (p1194 a b)) (p4404 a b)) (p4406 a b)) (p4284 a b)) (p4322 a b)) (p43181 a b)) (p4723 a b)) (p4721 a b)) (p19325 a b)) (p17947 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p4424 a b)) (p43092 a b)) (p45362 a b)) (p43372 a b)) rfl
theorem p45434 : (c4579 a b) = (c8616 a b) := tc_col_i a b (p45433 a b) (p45032 a b) rfl
theorem p45435 : (c8616 a b) = (c4579 a b) := tc_sym (p45434 a b)
theorem p45436 : (c4579 a b) = (c8616 a b) := tc_sym (p45435 a b)
theorem p45437 : (c4579 a b) * TCGen.eval a b TCGen.b = (c8617 a b) := tc_cong a b (p45436 a b) (p45034 a b) rfl
theorem p45438 : (c8617 a b) * TCGen.eval a b TCGen.B = (c4579 a b) := tc_inv a b (p45437 a b)
theorem p45439 : (c4579 a b) = (c8616 a b) := tc_sym (p45435 a b)
theorem p45440 : (c4579 a b) * TCGen.eval a b TCGen.B = (c8415 a b) := tc_cong a b (p45439 a b) (p45033 a b) rfl
theorem p45441 : (c8415 a b) * TCGen.eval a b TCGen.b = (c4579 a b) := tc_inv a b (p45440 a b)
theorem p45442 : (c7948 a b) * TCGen.eval a b TCGen.A = (c8662 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p1192 a b)) (p1194 a b)) (p4419 a b)) (p1354 a b)) (p1353 a b)) (p1561 a b)) (p4447 a b)) (p4818 a b)) (p4817 a b)) (p8430 a b)) (p39488 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p1192 a b)) (p4737 a b)) (p45218 a b)) (p45216 a b)) rfl
theorem p45443 : (c7948 a b) = (c8663 a b) := tc_col_i a b (p45442 a b) (p45215 a b) rfl
theorem p45444 : (c8663 a b) = (c7948 a b) := tc_sym (p45443 a b)
theorem p45445 : (c7948 a b) = (c8663 a b) := tc_sym (p45444 a b)
theorem p45446 : (c7949 a b) = (c1553 a b) := tc_col a b (p45445 a b) (p39460 a b) (p45217 a b)
theorem p45447 : (c1553 a b) = (c7949 a b) := tc_sym (p45446 a b)
theorem p45448 : (c7949 a b) = (c1553 a b) := tc_sym (p45447 a b)
theorem p45449 : (c7948 a b) = (c8663 a b) := tc_sym (p45444 a b)
theorem p45450 : (c7948 a b) * TCGen.eval a b TCGen.A = (c8662 a b) := tc_cong a b (p45449 a b) (p45216 a b) rfl
theorem p45451 : (c8662 a b) * TCGen.eval a b TCGen.a = (c7948 a b) := tc_inv a b (p45450 a b)
theorem p45452 : (c1553 a b) = (c7949 a b) := tc_sym (p45448 a b)
theorem p45453 : (c8675 a b) = (c3030 a b) := tc_col a b (p45452 a b) (p45349 a b) (p39462 a b)
theorem p45454 : (c3030 a b) = (c8675 a b) := tc_sym (p45453 a b)
theorem p45455 : (c8675 a b) = (c3030 a b) := tc_sym (p45454 a b)
theorem p45456 : (c1553 a b) = (c7949 a b) := tc_sym (p45448 a b)
theorem p45457 : (c1553 a b) * TCGen.eval a b TCGen.A = (c7948 a b) := tc_cong a b (p45456 a b) (p39461 a b) rfl
theorem p45458 : (c7948 a b) * TCGen.eval a b TCGen.a = (c1553 a b) := tc_inv a b (p45457 a b)
theorem p45459 : (c3030 a b) = (c8675 a b) := tc_sym (p45455 a b)
theorem p45460 : (c3030 a b) * TCGen.eval a b TCGen.A = (c1553 a b) := tc_cong a b (p45459 a b) (p45350 a b) rfl
theorem p45461 : (c1553 a b) * TCGen.eval a b TCGen.a = (c3030 a b) := tc_inv a b (p45460 a b)
theorem p45462 : (c3030 a b) = (c8675 a b) := tc_sym (p45455 a b)
theorem p45463 : (c3029 a b) = (c8639 a b) := tc_col a b (p45462 a b) (p9948 a b) (p45351 a b)
theorem p45464 : (c8639 a b) = (c3029 a b) := tc_sym (p45463 a b)
theorem p45465 : (c3029 a b) = (c8639 a b) := tc_sym (p45464 a b)
theorem p45466 : (c3119 a b) = (c8607 a b) := tc_col a b (p45465 a b) (p36240 a b) (p45094 a b)
theorem p45467 : (c8607 a b) = (c3119 a b) := tc_sym (p45466 a b)
theorem p45468 : (c3029 a b) = (c8639 a b) := tc_sym (p45464 a b)
theorem p45469 : (c3029 a b) * TCGen.eval a b TCGen.b = (c8638 a b) := tc_cong a b (p45468 a b) (p45093 a b) rfl
theorem p45471 : (c3119 a b) = (c8607 a b) := tc_sym (p45467 a b)
theorem p45472 : (c3027 a b) = (c8608 a b) := tc_col a b (p45471 a b) (p32870 a b) (p45014 a b)
theorem p45473 : (c8608 a b) = (c3027 a b) := tc_sym (p45472 a b)
theorem p45474 : (c3119 a b) = (c8607 a b) := tc_sym (p45467 a b)
theorem p45475 : (c3119 a b) * TCGen.eval a b TCGen.b = (c1513 a b) := tc_cong a b (p45474 a b) (p45013 a b) rfl
theorem p45476 : (c1513 a b) * TCGen.eval a b TCGen.B = (c3119 a b) := tc_inv a b (p45475 a b)
theorem p45477 : (c3119 a b) = (c8607 a b) := tc_sym (p45467 a b)
theorem p45478 : (c3119 a b) * TCGen.eval a b TCGen.B = (c8642 a b) := tc_cong a b (p45477 a b) (p45120 a b) rfl
theorem p45479 : (c8642 a b) * TCGen.eval a b TCGen.b = (c3119 a b) := tc_inv a b (p45478 a b)
theorem p45480 : (c3027 a b) = (c8608 a b) := tc_sym (p45473 a b)
theorem p45481 : (c3028 a b) = (c8659 a b) := tc_col a b (p45480 a b) (p9943 a b) (p45207 a b)
theorem p45482 : (c8659 a b) = (c3028 a b) := tc_sym (p45481 a b)
theorem p45483 : (c3027 a b) = (c8608 a b) := tc_sym (p45473 a b)
theorem p45484 : (c3026 a b) = (c8609 a b) := tc_col a b (p45483 a b) (p9942 a b) (p45016 a b)
theorem p45485 : (c8609 a b) = (c3026 a b) := tc_sym (p45484 a b)
theorem p45486 : (c3028 a b) = (c8659 a b) := tc_sym (p45482 a b)
theorem p45487 : (c3029 a b) = (c8660 a b) := tc_col a b (p45486 a b) (p9945 a b) (p45209 a b)
theorem p45488 : (c8660 a b) = (c3029 a b) := tc_sym (p45487 a b)
theorem p45489 : (c3026 a b) = (c8609 a b) := tc_sym (p45485 a b)
theorem p45490 : (c3133 a b) = (c8610 a b) := tc_col a b (p45489 a b) (p32856 a b) (p45018 a b)
theorem p45491 : (c8610 a b) = (c3133 a b) := tc_sym (p45490 a b)
theorem p45492 : (c3029 a b) = (c8660 a b) := tc_sym (p45488 a b)
theorem p45493 : (c3030 a b) = (c8661 a b) := tc_col a b (p45492 a b) (p9947 a b) (p45211 a b)
theorem p45494 : (c8661 a b) = (c3030 a b) := tc_sym (p45493 a b)
theorem p45495 : (c3133 a b) = (c8610 a b) := tc_sym (p45491 a b)
theorem p45496 : (c8577 a b) = (c8611 a b) := tc_col a b (p45495 a b) (p44937 a b) (p45020 a b)
theorem p45497 : (c8611 a b) = (c8577 a b) := tc_sym (p45496 a b)
theorem p45498 : (c3030 a b) = (c8661 a b) := tc_sym (p45494 a b)
theorem p45499 : (c7931 a b) = (c8662 a b) := tc_col a b (p45498 a b) (p38103 a b) (p45213 a b)
theorem p45500 : (c8662 a b) = (c7931 a b) := tc_sym (p45499 a b)
theorem p45501 : (c8577 a b) = (c8611 a b) := tc_sym (p45497 a b)
theorem p45502 : (c8577 a b) * TCGen.eval a b TCGen.a = (c8612 a b) := tc_cong a b (p45501 a b) (p45022 a b) rfl
theorem p45504 : (c7931 a b) = (c8662 a b) := tc_sym (p45500 a b)
theorem p45505 : (c7956 a b) = (c7948 a b) := tc_col a b (p45504 a b) (p39564 a b) (p45451 a b)
theorem p45506 : (c7948 a b) = (c7956 a b) := tc_sym (p45505 a b)
theorem p45507 : (c7956 a b) = (c7948 a b) := tc_sym (p45506 a b)
theorem p45508 : (c7948 a b) = (c7956 a b) := tc_sym (p45507 a b)
theorem p45509 : (c7948 a b) * TCGen.eval a b TCGen.A = (c7931 a b) := tc_cong a b (p45508 a b) (p39565 a b) rfl
theorem p45510 : (c7931 a b) * TCGen.eval a b TCGen.a = (c7948 a b) := tc_inv a b (p45509 a b)
theorem p45511 : (c7948 a b) = (c7956 a b) := tc_sym (p45507 a b)
theorem p45512 : (c2576 a b) = (c7957 a b) := tc_col a b (p45511 a b) (p39489 a b) (p39566 a b)
theorem p45513 : (c7957 a b) = (c2576 a b) := tc_sym (p45512 a b)
theorem p45514 : (c2576 a b) = (c7957 a b) := tc_sym (p45513 a b)
theorem p45515 : (c4959 a b) = (c3791 a b) := tc_col a b (p45514 a b) (p16960 a b) (p40953 a b)
theorem p45516 : (c3791 a b) = (c4959 a b) := tc_sym (p45515 a b)
theorem p45517 : (c4959 a b) = (c3791 a b) := tc_sym (p45516 a b)
theorem p45518 : (c3791 a b) = (c4959 a b) := tc_sym (p45517 a b)
theorem p45519 : (c3791 a b) * TCGen.eval a b TCGen.A = (c2576 a b) := tc_cong a b (p45518 a b) (p16961 a b) rfl
theorem p45520 : (c2576 a b) * TCGen.eval a b TCGen.a = (c3791 a b) := tc_inv a b (p45519 a b)
theorem p45521 : (c3791 a b) = (c4959 a b) := tc_sym (p45517 a b)
theorem p45522 : (c3792 a b) = (c4960 a b) := tc_col a b (p45521 a b) (p12509 a b) (p16962 a b)
theorem p45523 : (c4960 a b) = (c3792 a b) := tc_sym (p45522 a b)
theorem p45524 : (c3791 a b) = (c4959 a b) := tc_sym (p45517 a b)
theorem p45525 : (c6064 a b) = (c4964 a b) := tc_col a b (p45524 a b) (p40955 a b) (p16974 a b)
theorem p45526 : (c4964 a b) = (c6064 a b) := tc_sym (p45525 a b)
theorem p45527 : (c6064 a b) = (c4964 a b) := tc_sym (p45526 a b)
theorem p45528 : (c3792 a b) = (c4960 a b) := tc_sym (p45523 a b)
theorem p45529 : (c3792 a b) * TCGen.eval a b TCGen.b = (c4961 a b) := tc_cong a b (p45528 a b) (p16964 a b) rfl
theorem p45530 : (c4961 a b) * TCGen.eval a b TCGen.B = (c3792 a b) := tc_inv a b (p45529 a b)
theorem p45531 : (c4964 a b) = (c6064 a b) := tc_sym (p45527 a b)
theorem p45532 : (c4964 a b) * TCGen.eval a b TCGen.a = (c6063 a b) := tc_cong a b (p45531 a b) (p24263 a b) rfl
theorem p45533 : (c6063 a b) * TCGen.eval a b TCGen.A = (c4964 a b) := tc_inv a b (p45532 a b)
theorem p45534 : (c4964 a b) = (c6064 a b) := tc_sym (p45527 a b)
theorem p45535 : (c4964 a b) * TCGen.eval a b TCGen.b = (c3791 a b) := tc_cong a b (p45534 a b) (p40956 a b) rfl
theorem p45536 : (c3791 a b) * TCGen.eval a b TCGen.B = (c4964 a b) := tc_inv a b (p45535 a b)
theorem p45537 : (c8313 a b) * TCGen.eval a b TCGen.a = (c8651 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p1192 a b)) (p4737 a b)) (p45461 a b)) (p9949 a b)) (p9918 a b)) (p9885 a b)) (p42588 a b)) (p32211 a b)) (p42364 a b)) (p44433 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p4424 a b)) (p43092 a b)) (p44951 a b)) (p44949 a b)) (p45142 a b)) rfl
theorem p45538 : (c8651 a b) * TCGen.eval a b TCGen.A = (c8313 a b) := tc_inv a b (p45537 a b)
theorem p45539 : (c8265 a b) * TCGen.eval a b TCGen.b = (c8677 a b) := rfl
theorem p45541 : (c8677 a b) * TCGen.eval a b TCGen.a = (c5144 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p1192 a b)) (p4737 a b)) (p45457 a b)) (p39489 a b)) (p45520 a b)) (p12509 a b)) (p44454 a b)) (p45539 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p1191 a b)) (p43106 a b)) (p45311 a b)) (p45318 a b)) (p45332 a b)) (p20234 a b)) (p18140 a b)) rfl
theorem p45542 : (c5144 a b) * TCGen.eval a b TCGen.A = (c8677 a b) := tc_inv a b (p45541 a b)
theorem p45543 : (c7948 a b) * TCGen.eval a b TCGen.B = (c8678 a b) := rfl
theorem p45544 : (c8678 a b) * TCGen.eval a b TCGen.b = (c7948 a b) := tc_inv a b (p45543 a b)
theorem p45545 : (c8678 a b) * TCGen.eval a b TCGen.a = (c8679 a b) := rfl
theorem p45546 : (c8679 a b) * TCGen.eval a b TCGen.A = (c8678 a b) := tc_inv a b (p45545 a b)
theorem p45547 : (c8679 a b) * TCGen.eval a b TCGen.b = (c8680 a b) := rfl
theorem p45548 : (c8680 a b) * TCGen.eval a b TCGen.B = (c8679 a b) := tc_inv a b (p45547 a b)
theorem p45549 : (c8680 a b) * TCGen.eval a b TCGen.A = (c8681 a b) := rfl
theorem p45550 : (c8681 a b) * TCGen.eval a b TCGen.a = (c8680 a b) := tc_inv a b (p45549 a b)
theorem p45551 : (c8681 a b) * TCGen.eval a b TCGen.B = (c8682 a b) := rfl
theorem p45553 : (c8682 a b) * TCGen.eval a b TCGen.a = (c8683 a b) := rfl
theorem p45555 : (c8683 a b) * TCGen.eval a b TCGen.b = (c8684 a b) := rfl
theorem p45557 : (c8684 a b) * TCGen.eval a b TCGen.A = (c8685 a b) := rfl
theorem p45559 : (c8685 a b) * TCGen.eval a b TCGen.B = (c8569 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p1192 a b)) (p4737 a b)) (p45457 a b)) (p45543 a b)) (p45545 a b)) (p45547 a b)) (p45549 a b)) (p45551 a b)) (p45553 a b)) (p45555 a b)) (p45557 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p4424 a b)) (p43369 a b)) (p44912 a b)) (p44914 a b)) rfl
theorem p45560 : (c8569 a b) * TCGen.eval a b TCGen.b = (c8685 a b) := tc_inv a b (p45559 a b)
theorem p45561 : (c1554 a b) * TCGen.eval a b TCGen.b = (c8686 a b) := rfl
theorem p45562 : (c8686 a b) * TCGen.eval a b TCGen.B = (c1554 a b) := tc_inv a b (p45561 a b)
theorem p45563 : (c8686 a b) * TCGen.eval a b TCGen.b = (c8687 a b) := rfl
theorem p45565 : (c8687 a b) * TCGen.eval a b TCGen.b = (c8688 a b) := rfl
theorem p45567 : (c8688 a b) * TCGen.eval a b TCGen.a = (c8689 a b) := rfl
theorem p45569 : (c8689 a b) * TCGen.eval a b TCGen.b = (c8650 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p1192 a b)) (p4737 a b)) (p4735 a b)) (p14577 a b)) (p4738 a b)) (p45561 a b)) (p45563 a b)) (p45565 a b)) (p45567 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p1191 a b)) (p1189 a b)) (p5688 a b)) (p43092 a b)) (p44951 a b)) (p45139 a b)) rfl
theorem p45571 : (c3125 a b) * TCGen.eval a b TCGen.B = (c8652 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p1192 a b)) (p4474 a b)) (p14576 a b)) (p4734 a b)) (p45461 a b)) (p9949 a b)) (p9917 a b)) (p9915 a b)) (p36249 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c433 a b)) (p4424 a b)) (p5689 a b)) (p1188 a b)) (p4593 a b)) (p44971 a b)) (p45145 a b)) rfl
theorem p45573 : (c8647 a b) * TCGen.eval a b TCGen.a = (c8690 a b) := rfl
theorem p45574 : (c8690 a b) * TCGen.eval a b TCGen.A = (c8647 a b) := tc_inv a b (p45573 a b)
theorem p45579 : (c7207 a b) * TCGen.eval a b TCGen.b = (c8692 a b) := rfl
theorem p45580 : (c8692 a b) * TCGen.eval a b TCGen.B = (c7207 a b) := tc_inv a b (p45579 a b)
theorem p45581 : (c8692 a b) * TCGen.eval a b TCGen.a = (c8693 a b) := rfl
theorem p45583 : (c8693 a b) * TCGen.eval a b TCGen.a = (c8694 a b) := rfl
theorem p45584 : (c8694 a b) * TCGen.eval a b TCGen.A = (c8693 a b) := tc_inv a b (p45583 a b)
theorem p45585 : (c8694 a b) * TCGen.eval a b TCGen.b = (c1311 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c434 a b)) (p1194 a b)) (p4404 a b)) (p4535 a b)) (p37138 a b)) (p45425 a b)) (p45579 a b)) (p45581 a b)) (p45583 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c434 a b)) (p4474 a b)) (p4472 a b)) (p3915 a b)) rfl
theorem p45586 : (c1311 a b) * TCGen.eval a b TCGen.B = (c8694 a b) := tc_inv a b (p45585 a b)
theorem p45587 : (c6268 a b) * TCGen.eval a b TCGen.a = (c7962 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c434 a b)) (p1194 a b)) (p4404 a b)) (p4406 a b)) (p4284 a b)) (p4322 a b)) (p37302 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c434 a b)) (p4737 a b)) (p45457 a b)) (p45509 a b)) (p39578 a b)) (p39580 a b)) rfl
theorem p45588 : (c7962 a b) * TCGen.eval a b TCGen.A = (c6268 a b) := tc_inv a b (p45587 a b)
theorem p45589 : (c8690 a b) * TCGen.eval a b TCGen.a = (c8695 a b) := rfl
theorem p45590 : (c8695 a b) * TCGen.eval a b TCGen.A = (c8690 a b) := tc_inv a b (p45589 a b)
theorem p45591 : (c8695 a b) * TCGen.eval a b TCGen.a = (c8676 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c434 a b)) (p1194 a b)) (p4404 a b)) (p43130 a b)) (p4424 a b)) (p43369 a b)) (p43371 a b)) (p45361 a b)) (p45132 a b)) (p45573 a b)) (p45589 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c434 a b)) (p4474 a b)) (p4472 a b)) (p3915 a b)) (p43178 a b)) (p45353 a b)) rfl
theorem p45592 : (c8676 a b) * TCGen.eval a b TCGen.A = (c8695 a b) := tc_inv a b (p45591 a b)
theorem p45593 : (c7297 a b) * TCGen.eval a b TCGen.b = (c8696 a b) := rfl
theorem p45595 : (c8696 a b) * TCGen.eval a b TCGen.a = (c8697 a b) := rfl
theorem p45596 : (c8697 a b) * TCGen.eval a b TCGen.A = (c8696 a b) := tc_inv a b (p45595 a b)
theorem p45597 : (c8697 a b) * TCGen.eval a b TCGen.a = (c8698 a b) := rfl
theorem p45598 : (c8698 a b) * TCGen.eval a b TCGen.A = (c8697 a b) := tc_inv a b (p45597 a b)
theorem p45599 : (c8698 a b) * TCGen.eval a b TCGen.b = (c8699 a b) := rfl
theorem p45600 : (c8699 a b) * TCGen.eval a b TCGen.B = (c8698 a b) := tc_inv a b (p45599 a b)
theorem p45601 : (c8699 a b) * TCGen.eval a b TCGen.b = (c5405 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c434 a b)) (p1194 a b)) (p4404 a b)) (p4535 a b)) (p4537 a b)) (p8394 a b)) (p37124 a b)) (p37126 a b)) (p45593 a b)) (p45595 a b)) (p45597 a b)) (p45599 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c434 a b)) (p4474 a b)) (p14576 a b)) (p14566 a b)) (p20775 a b)) rfl
theorem p45602 : (c5405 a b) * TCGen.eval a b TCGen.B = (c8699 a b) := tc_inv a b (p45601 a b)
theorem p45603 : (c3477 a b) * TCGen.eval a b TCGen.B = (c8700 a b) := rfl
theorem p45604 : (c8700 a b) * TCGen.eval a b TCGen.b = (c3477 a b) := tc_inv a b (p45603 a b)
theorem p45605 : (c8700 a b) * TCGen.eval a b TCGen.a = (c8701 a b) := rfl
theorem p45606 : (c8701 a b) * TCGen.eval a b TCGen.A = (c8700 a b) := tc_inv a b (p45605 a b)
theorem p45607 : (c8701 a b) * TCGen.eval a b TCGen.a = (c8702 a b) := rfl
theorem p45608 : (c8702 a b) * TCGen.eval a b TCGen.A = (c8701 a b) := tc_inv a b (p45607 a b)
theorem p45609 : (c8702 a b) * TCGen.eval a b TCGen.B = (c8703 a b) := rfl
theorem p45610 : (c8703 a b) * TCGen.eval a b TCGen.b = (c8702 a b) := tc_inv a b (p45609 a b)
theorem p45611 : (c8703 a b) * TCGen.eval a b TCGen.B = (c5405 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c434 a b)) (p1194 a b)) (p4404 a b)) (p4406 a b)) (p39310 a b)) (p8394 a b)) (p37124 a b)) (p11210 a b)) (p45603 a b)) (p45605 a b)) (p45607 a b)) (p45609 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c434 a b)) (p4737 a b)) (p4735 a b)) (p14566 a b)) (p20775 a b)) rfl
theorem p45612 : (c5405 a b) * TCGen.eval a b TCGen.b = (c8703 a b) := tc_inv a b (p45611 a b)
theorem p45613 : (c5350 a b) * TCGen.eval a b TCGen.a = (c8678 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c434 a b)) (p1194 a b)) (p1196 a b)) (p1531 a b)) (p1631 a b)) (p1635 a b)) (p3929 a b)) (p19483 a b)) (p22838 a b)) (p23225 a b)) (p23227 a b)) (p20503 a b)) (p20501 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c434 a b)) (p4737 a b)) (p45457 a b)) (p45543 a b)) rfl
theorem p45614 : (c8678 a b) * TCGen.eval a b TCGen.A = (c5350 a b) := tc_inv a b (p45613 a b)
theorem p45615 : (c8130 a b) * TCGen.eval a b TCGen.A = (c1479 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c434 a b)) (p1194 a b)) (p1196 a b)) (p51 a b)) (p2473 a b)) (p3644 a b)) (p3659 a b)) (p3655 a b)) (p10933 a b)) (p39379 a b)) (p9079 a b)) (p23477 a b)) (p23475 a b)) (p41466 a b)) (p41468 a b)) (path_step a b (path_nil a b (c434 a b)) (p4474 a b)) rfl
theorem p45616 : (c8130 a b) = (c1554 a b) := tc_col_i a b (p45615 a b) (p4738 a b) rfl
theorem p45617 : (c1554 a b) = (c8130 a b) := tc_sym (p45616 a b)
theorem p45618 : (c8130 a b) = (c1554 a b) := tc_sym (p45617 a b)
theorem p45619 : (c1554 a b) = (c8130 a b) := tc_sym (p45618 a b)
theorem p45620 : (c8686 a b) = (c8131 a b) := tc_col a b (p45619 a b) (p45561 a b) (p41470 a b)
theorem p45621 : (c8131 a b) = (c8686 a b) := tc_sym (p45620 a b)
theorem p45622 : (c8686 a b) = (c8131 a b) := tc_sym (p45621 a b)
theorem p45623 : (c1554 a b) = (c8130 a b) := tc_sym (p45618 a b)
theorem p45624 : (c8676 a b) = (c8129 a b) := tc_col a b (p45623 a b) (p45353 a b) (p41469 a b)
theorem p45625 : (c8129 a b) = (c8676 a b) := tc_sym (p45624 a b)
theorem p45626 : (c8676 a b) = (c8129 a b) := tc_sym (p45625 a b)
theorem p45627 : (c8131 a b) = (c8686 a b) := tc_sym (p45622 a b)
theorem p45628 : (c8136 a b) = (c8687 a b) := tc_col a b (p45627 a b) (p41487 a b) (p45563 a b)
theorem p45629 : (c8687 a b) = (c8136 a b) := tc_sym (p45628 a b)
theorem p45630 : (c8131 a b) = (c8686 a b) := tc_sym (p45622 a b)
theorem p45631 : (c8131 a b) * TCGen.eval a b TCGen.B = (c1554 a b) := tc_cong a b (p45630 a b) (p45562 a b) rfl
theorem p45632 : (c1554 a b) * TCGen.eval a b TCGen.b = (c8131 a b) := tc_inv a b (p45631 a b)
theorem p45633 : (c8129 a b) = (c8676 a b) := tc_sym (p45626 a b)
theorem p45634 : (c8129 a b) * TCGen.eval a b TCGen.a = (c8647 a b) := tc_cong a b (p45633 a b) (p45355 a b) rfl
theorem p45635 : (c8647 a b) * TCGen.eval a b TCGen.A = (c8129 a b) := tc_inv a b (p45634 a b)
theorem p45636 : (c8129 a b) = (c8676 a b) := tc_sym (p45626 a b)
theorem p45637 : (c5874 a b) = (c8695 a b) := tc_col a b (p45636 a b) (p41467 a b) (p45592 a b)
theorem p45638 : (c8695 a b) = (c5874 a b) := tc_sym (p45637 a b)
theorem p45639 : (c8129 a b) = (c8676 a b) := tc_sym (p45626 a b)
theorem p45640 : (c8129 a b) * TCGen.eval a b TCGen.b = (c1554 a b) := tc_cong a b (p45639 a b) (p45354 a b) rfl
theorem p45641 : (c1554 a b) * TCGen.eval a b TCGen.B = (c8129 a b) := tc_inv a b (p45640 a b)
theorem p45645 : (c8136 a b) = (c8687 a b) := tc_sym (p45629 a b)
theorem p45646 : (c8129 a b) = (c8688 a b) := tc_col a b (p45645 a b) (p41485 a b) (p45565 a b)
theorem p45647 : (c8688 a b) = (c8129 a b) := tc_sym (p45646 a b)
theorem p45648 : (c5874 a b) = (c8695 a b) := tc_sym (p45638 a b)
theorem p45649 : (c5873 a b) = (c8690 a b) := tc_col a b (p45648 a b) (p23473 a b) (p45590 a b)
theorem p45650 : (c8690 a b) = (c5873 a b) := tc_sym (p45649 a b)
theorem p45651 : (c8129 a b) = (c8688 a b) := tc_sym (p45647 a b)
theorem p45652 : (c8647 a b) = (c8689 a b) := tc_col a b (p45651 a b) (p45634 a b) (p45567 a b)
theorem p45653 : (c8689 a b) = (c8647 a b) := tc_sym (p45652 a b)
theorem p45654 : (c5873 a b) = (c8690 a b) := tc_sym (p45650 a b)
theorem p45655 : (c8146 a b) = (c8647 a b) := tc_col a b (p45654 a b) (p41593 a b) (p45574 a b)
theorem p45656 : (c8647 a b) = (c8146 a b) := tc_sym (p45655 a b)
theorem p45657 : (c8689 a b) = (c8146 a b) := tc_trans (p45653 a b) (p45656 a b)
theorem p45658 : (c8146 a b) = (c8689 a b) := tc_sym (p45657 a b)
theorem p45659 : (c8146 a b) * TCGen.eval a b TCGen.b = (c8650 a b) := tc_cong a b (p45658 a b) (p45569 a b) rfl
theorem p45660 : (c8650 a b) * TCGen.eval a b TCGen.B = (c8146 a b) := tc_inv a b (p45659 a b)
theorem p45661 : (c8146 a b) = (c8647 a b) := tc_sym (p45656 a b)
theorem p45662 : (c8389 a b) = (c8129 a b) := tc_col a b (p45661 a b) (p43039 a b) (p45635 a b)
theorem p45663 : (c8129 a b) = (c8389 a b) := tc_sym (p45662 a b)
theorem p45664 : (c8389 a b) = (c8129 a b) := tc_sym (p45663 a b)
theorem p45665 : (c8146 a b) = (c8647 a b) := tc_sym (p45656 a b)
theorem p45666 : (c8650 a b) = (c8646 a b) := tc_col a b (p45665 a b) (p45659 a b) (p45130 a b)
theorem p45667 : (c8646 a b) = (c8650 a b) := tc_sym (p45666 a b)
theorem p45668 : (c8650 a b) = (c8646 a b) := tc_sym (p45667 a b)
theorem p45669 : (c8146 a b) = (c8647 a b) := tc_sym (p45656 a b)
theorem p45670 : (c8146 a b) * TCGen.eval a b TCGen.B = (c8392 a b) := tc_cong a b (p45669 a b) (p45131 a b) rfl
theorem p45671 : (c8392 a b) * TCGen.eval a b TCGen.b = (c8146 a b) := tc_inv a b (p45670 a b)
theorem p45672 : (c8129 a b) = (c8389 a b) := tc_sym (p45664 a b)
theorem p45673 : (c8129 a b) * TCGen.eval a b TCGen.a = (c8146 a b) := tc_cong a b (p45672 a b) (p43038 a b) rfl
theorem p45674 : (c8146 a b) * TCGen.eval a b TCGen.A = (c8129 a b) := tc_inv a b (p45673 a b)
theorem p45675 : (c8129 a b) = (c8389 a b) := tc_sym (p45664 a b)
theorem p45676 : (c1554 a b) = (c8390 a b) := tc_col a b (p45675 a b) (p45640 a b) (p43043 a b)
theorem p45677 : (c8390 a b) = (c1554 a b) := tc_sym (p45676 a b)
theorem p45681 : (c8646 a b) = (c8650 a b) := tc_sym (p45668 a b)
theorem p45682 : (c8658 a b) = (c8656 a b) := tc_col a b (p45681 a b) (p45206 a b) (p45200 a b)
theorem p45683 : (c8656 a b) = (c8658 a b) := tc_sym (p45682 a b)
theorem p45684 : (c8658 a b) = (c8656 a b) := tc_sym (p45683 a b)
theorem p45685 : (c8646 a b) = (c8650 a b) := tc_sym (p45668 a b)
theorem p45686 : (c8645 a b) = (c8581 a b) := tc_col a b (p45685 a b) (p45128 a b) (p45140 a b)
theorem p45687 : (c8581 a b) = (c8645 a b) := tc_sym (p45686 a b)
theorem p45688 : (c8645 a b) = (c8581 a b) := tc_sym (p45687 a b)
theorem p45689 : (c8646 a b) = (c8650 a b) := tc_sym (p45668 a b)
theorem p45690 : (c8646 a b) * TCGen.eval a b TCGen.B = (c8146 a b) := tc_cong a b (p45689 a b) (p45660 a b) rfl
theorem p45691 : (c8146 a b) * TCGen.eval a b TCGen.b = (c8646 a b) := tc_inv a b (p45690 a b)
theorem p45692 : (c1554 a b) = (c8390 a b) := tc_sym (p45677 a b)
theorem p45693 : (c8131 a b) = (c8387 a b) := tc_col a b (p45692 a b) (p45632 a b) (p43041 a b)
theorem p45694 : (c8387 a b) = (c8131 a b) := tc_sym (p45693 a b)
theorem p45695 : (c8656 a b) = (c8658 a b) := tc_sym (p45684 a b)
theorem p45696 : (c8656 a b) * TCGen.eval a b TCGen.a = (c8646 a b) := tc_cong a b (p45695 a b) (p45205 a b) rfl
theorem p45701 : (c8581 a b) = (c8645 a b) := tc_sym (p45688 a b)
theorem p45702 : (c1867 a b) = (c8644 a b) := tc_col a b (p45701 a b) (p44949 a b) (p45126 a b)
theorem p45703 : (c8644 a b) = (c1867 a b) := tc_sym (p45702 a b)
theorem p45704 : (c8581 a b) = (c8645 a b) := tc_sym (p45688 a b)
theorem p45705 : (c8581 a b) * TCGen.eval a b TCGen.B = (c8646 a b) := tc_cong a b (p45704 a b) (p45127 a b) rfl
theorem p45706 : (c8646 a b) * TCGen.eval a b TCGen.b = (c8581 a b) := tc_inv a b (p45705 a b)
theorem p45707 : (c8131 a b) = (c8387 a b) := tc_sym (p45694 a b)
theorem p45708 : (c8131 a b) * TCGen.eval a b TCGen.A = (c2445 a b) := tc_cong a b (p45707 a b) (p43033 a b) rfl
theorem p45709 : (c2445 a b) * TCGen.eval a b TCGen.a = (c8131 a b) := tc_inv a b (p45708 a b)
theorem p45710 : (c1867 a b) = (c8644 a b) := tc_sym (p45703 a b)
theorem p45711 : (c8651 a b) = (c8643 a b) := tc_col a b (p45710 a b) (p45142 a b) (p45124 a b)
theorem p45712 : (c8643 a b) = (c8651 a b) := tc_sym (p45711 a b)
theorem p45713 : (c8651 a b) = (c8643 a b) := tc_sym (p45712 a b)
theorem p45714 : (c8643 a b) = (c8651 a b) := tc_sym (p45713 a b)
theorem p45715 : (c8643 a b) * TCGen.eval a b TCGen.A = (c8313 a b) := tc_cong a b (p45714 a b) (p45538 a b) rfl
theorem p45716 : (c8313 a b) * TCGen.eval a b TCGen.a = (c8643 a b) := tc_inv a b (p45715 a b)
theorem p45717 : (c8643 a b) = (c8651 a b) := tc_sym (p45713 a b)
theorem p45718 : (c8643 a b) * TCGen.eval a b TCGen.B = (c1867 a b) := tc_cong a b (p45717 a b) (p45143 a b) rfl
theorem p45719 : (c1867 a b) * TCGen.eval a b TCGen.b = (c8643 a b) := tc_inv a b (p45718 a b)
theorem p45720 : (c8305 a b) * TCGen.eval a b TCGen.a = (c4166 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c434 a b)) (p1194 a b)) (p1196 a b)) (p51 a b)) (p3545 a b)) (p2546 a b)) (p3895 a b)) (p42478 a b)) (p42476 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c434 a b)) (p4737 a b)) (p45461 a b)) (p9949 a b)) (p36198 a b)) (p4135 a b)) (p19551 a b)) (p14263 a b)) rfl
theorem p45721 : (c8305 a b) = (c5159 a b) := tc_col_i a b (p45720 a b) (p19173 a b) rfl
theorem p45722 : (c5159 a b) = (c8305 a b) := tc_sym (p45721 a b)
theorem p45723 : (c8305 a b) = (c5159 a b) := tc_sym (p45722 a b)
theorem p45724 : (c5159 a b) = (c8305 a b) := tc_sym (p45723 a b)
theorem p45725 : (c4856 a b) = (c8304 a b) := tc_col a b (p45724 a b) (p45264 a b) (p42474 a b)
theorem p45726 : (c8304 a b) = (c4856 a b) := tc_sym (p45725 a b)
theorem p45727 : (c5159 a b) = (c8305 a b) := tc_sym (p45723 a b)
theorem p45728 : (c5159 a b) * TCGen.eval a b TCGen.b = (c8306 a b) := tc_cong a b (p45727 a b) (p42475 a b) rfl
theorem p45729 : (c8306 a b) * TCGen.eval a b TCGen.B = (c5159 a b) := tc_inv a b (p45728 a b)
theorem p45730 : (c4856 a b) = (c8304 a b) := tc_sym (p45726 a b)
theorem p45731 : (c5162 a b) = (c8303 a b) := tc_col a b (p45730 a b) (p45266 a b) (p42472 a b)
theorem p45732 : (c8303 a b) = (c5162 a b) := tc_sym (p45731 a b)
theorem p45733 : (c5162 a b) = (c8303 a b) := tc_sym (p45732 a b)
theorem p45734 : (c5162 a b) * TCGen.eval a b TCGen.A = (c8302 a b) := tc_cong a b (p45733 a b) (p42470 a b) rfl
theorem p45735 : (c8302 a b) * TCGen.eval a b TCGen.a = (c5162 a b) := tc_inv a b (p45734 a b)
theorem p45736 : (c2577 a b) * TCGen.eval a b TCGen.b = (c8678 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c434 a b)) (p1194 a b)) (p1196 a b)) (p52 a b)) (p1225 a b)) (p1561 a b)) (p1613 a b)) (p4439 a b)) (p9512 a b)) (p8430 a b)) (p8432 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c434 a b)) (p4474 a b)) (p14576 a b)) (p4734 a b)) (p45457 a b)) (p45543 a b)) rfl
theorem p45737 : (c8678 a b) * TCGen.eval a b TCGen.B = (c2577 a b) := tc_inv a b (p45736 a b)
theorem p45738 : (c4581 a b) * TCGen.eval a b TCGen.A = (c1441 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b] [TCGen.a, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c435 a b)) (p4404 a b)) (p43130 a b)) (p4424 a b)) (p43092 a b)) (p43093 a b)) (p43369 a b)) (p45441 a b)) (p17948 a b)) (p17947 a b)) (p15678 a b)) (p15680 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c435 a b)) (p4404 a b)) (p4406 a b)) (p4282 a b)) (p43180 a b)) rfl
theorem p45739 : (c4581 a b) = (c1424 a b) := tc_col_i a b (p45738 a b) (p43181 a b) rfl
theorem p45740 : (c1424 a b) = (c4581 a b) := tc_sym (p45739 a b)
theorem p45741 : (c4581 a b) = (c1424 a b) := tc_sym (p45740 a b)
theorem p45742 : (c1424 a b) = (c4581 a b) := tc_sym (p45741 a b)
theorem p45743 : (c4929 a b) = (c4582 a b) := tc_col a b (p45742 a b) (p43183 a b) (p15682 a b)
theorem p45744 : (c4582 a b) = (c4929 a b) := tc_sym (p45743 a b)
theorem p45745 : (c4929 a b) = (c4582 a b) := tc_sym (p45744 a b)
theorem p45746 : (c1424 a b) = (c4581 a b) := tc_sym (p45741 a b)
theorem p45747 : (c1548 a b) = (c4580 a b) := tc_col a b (p45746 a b) (p4723 a b) (p15681 a b)
theorem p45748 : (c4580 a b) = (c1548 a b) := tc_sym (p45747 a b)
theorem p45749 : (c4582 a b) = (c4929 a b) := tc_sym (p45745 a b)
theorem p45750 : (c4582 a b) * TCGen.eval a b TCGen.A = (c3783 a b) := tc_cong a b (p45749 a b) (p42876 a b) rfl
theorem p45751 : (c3783 a b) * TCGen.eval a b TCGen.a = (c4582 a b) := tc_inv a b (p45750 a b)
theorem p45752 : (c4582 a b) = (c4929 a b) := tc_sym (p45745 a b)
theorem p45753 : (c4589 a b) = (c4985 a b) := tc_col a b (p45752 a b) (p15703 a b) (p44719 a b)
theorem p45754 : (c4985 a b) = (c4589 a b) := tc_sym (p45753 a b)
theorem p45755 : (c4582 a b) = (c4929 a b) := tc_sym (p45745 a b)
theorem p45756 : (c4582 a b) * TCGen.eval a b TCGen.B = (c1424 a b) := tc_cong a b (p45755 a b) (p43184 a b) rfl
theorem p45757 : (c1424 a b) * TCGen.eval a b TCGen.b = (c4582 a b) := tc_inv a b (p45756 a b)
theorem p45758 : (c1548 a b) = (c4580 a b) := tc_sym (p45748 a b)
theorem p45759 : (c1548 a b) * TCGen.eval a b TCGen.A = (c4579 a b) := tc_cong a b (p45758 a b) (p15679 a b) rfl
theorem p45760 : (c4579 a b) * TCGen.eval a b TCGen.a = (c1548 a b) := tc_inv a b (p45759 a b)
theorem p45761 : (c1548 a b) * TCGen.eval a b TCGen.B = (c4589 a b) := tc_cong a b rfl (p44716 a b) (p45754 a b)
theorem p45762 : (c4589 a b) * TCGen.eval a b TCGen.b = (c1548 a b) := tc_inv a b (p45761 a b)
theorem p45763 : (c4589 a b) = (c4985 a b) := tc_sym (p45754 a b)
theorem p45764 : (c4589 a b) * TCGen.eval a b TCGen.A = (c4986 a b) := tc_cong a b (p45763 a b) (p17024 a b) rfl
theorem p45765 : (c4986 a b) * TCGen.eval a b TCGen.a = (c4589 a b) := tc_inv a b (p45764 a b)
theorem p45766 : (c1548 a b) * TCGen.eval a b TCGen.B = (c4589 a b) := tc_inv a b (p45762 a b)
theorem p45767 : (c8220 a b) * TCGen.eval a b TCGen.a = (c8704 a b) := rfl
theorem p45768 : (c8704 a b) * TCGen.eval a b TCGen.A = (c8220 a b) := tc_inv a b (p45767 a b)
theorem p45769 : (c8704 a b) * TCGen.eval a b TCGen.b = (c8705 a b) := rfl
theorem p45770 : (c8705 a b) * TCGen.eval a b TCGen.B = (c8704 a b) := tc_inv a b (p45769 a b)
theorem p45771 : (c8705 a b) * TCGen.eval a b TCGen.a = (c7365 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c435 a b)) (p4404 a b)) (p4535 a b)) (p37138 a b)) (p42011 a b)) (p45767 a b)) (p45769 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c435 a b)) (p1196 a b)) (p51 a b)) (p3545 a b)) (p4262 a b)) (p2210 a b)) (p29318 a b)) (p14410 a b)) (p32237 a b)) (p32241 a b)) rfl
theorem p45772 : (c7365 a b) * TCGen.eval a b TCGen.A = (c8705 a b) := tc_inv a b (p45771 a b)
theorem p45773 : (c978 a b) * TCGen.eval a b TCGen.b = (c8706 a b) := rfl
theorem p45774 : (c8706 a b) * TCGen.eval a b TCGen.B = (c978 a b) := tc_inv a b (p45773 a b)
theorem p45775 : (c8706 a b) * TCGen.eval a b TCGen.A = (c8707 a b) := rfl
theorem p45776 : (c8707 a b) * TCGen.eval a b TCGen.a = (c8706 a b) := tc_inv a b (p45775 a b)
theorem p45777 : (c8707 a b) * TCGen.eval a b TCGen.b = (c8708 a b) := rfl
theorem p45778 : (c8708 a b) * TCGen.eval a b TCGen.B = (c8707 a b) := tc_inv a b (p45777 a b)
theorem p45779 : (c8708 a b) * TCGen.eval a b TCGen.a = (c7415 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c435 a b)) (p4404 a b)) (p4535 a b)) (p37141 a b)) (p2927 a b)) (p2929 a b)) (p45773 a b)) (p45775 a b)) (p45777 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c435 a b)) (p4419 a b)) (p1561 a b)) (p4447 a b)) (p4818 a b)) (p40943 a b)) (p43643 a b)) (p32727 a b)) rfl
theorem p45780 : (c7415 a b) * TCGen.eval a b TCGen.A = (c8708 a b) := tc_inv a b (p45779 a b)
theorem p45781 : (c4988 a b) * TCGen.eval a b TCGen.A = (c1374 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c435 a b)) (p4404 a b)) (p4535 a b)) (p37141 a b)) (p2926 a b)) (p30903 a b)) (p3609 a b)) (p2328 a b)) (p14263 a b)) (p14261 a b)) (p34423 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c435 a b)) (p1196 a b)) (p1531 a b)) (p1631 a b)) (p1633 a b)) (p4118 a b)) rfl
theorem p45782 : (c1374 a b) * TCGen.eval a b TCGen.a = (c4988 a b) := tc_inv a b (p45781 a b)
theorem p45783 : (c8399 a b) * TCGen.eval a b TCGen.a = (c8709 a b) := rfl
theorem p45784 : (c8709 a b) * TCGen.eval a b TCGen.A = (c8399 a b) := tc_inv a b (p45783 a b)
theorem p45785 : (c8709 a b) * TCGen.eval a b TCGen.a = (c6881 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c436 a b)) (p1199 a b)) (p1096 a b)) (p5693 a b)) (p5695 a b)) (p5697 a b)) (p28995 a b)) (p43334 a b)) (p43332 a b)) (p45783 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c436 a b)) (p3116 a b)) (p3352 a b)) (p5919 a b)) (p17599 a b)) (p22017 a b)) (p41303 a b)) rfl
theorem p45786 : (c6881 a b) * TCGen.eval a b TCGen.A = (c8709 a b) := tc_inv a b (p45785 a b)
theorem p45787 : (c8494 a b) * TCGen.eval a b TCGen.b = (c3275 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c437 a b)) (p1204 a b)) (p10395 a b)) (p10390 a b)) (p10413 a b)) (p44056 a b)) (path_step a b (path_step a b (path_nil a b (c437 a b)) (p10409 a b)) (p10634 a b)) rfl
theorem p45788 : (c8494 a b) = (c4313 a b) := tc_col_i a b (p45787 a b) (p20003 a b) rfl
theorem p45789 : (c4313 a b) = (c8494 a b) := tc_sym (p45788 a b)
theorem p45790 : (c8494 a b) = (c4313 a b) := tc_sym (p45789 a b)
theorem p45791 : (c4313 a b) = (c8494 a b) := tc_sym (p45790 a b)
theorem p45792 : (c8042 a b) = (c3187 a b) := tc_col a b (p45791 a b) (p40129 a b) (p44057 a b)
theorem p45793 : (c3187 a b) = (c8042 a b) := tc_sym (p45792 a b)
theorem p45794 : (c8042 a b) = (c3187 a b) := tc_sym (p45793 a b)
theorem p45795 : (c4313 a b) = (c8494 a b) := tc_sym (p45790 a b)
theorem p45796 : (c4312 a b) = (c8495 a b) := tc_col a b (p45795 a b) (p14774 a b) (p44058 a b)
theorem p45797 : (c8495 a b) = (c4312 a b) := tc_sym (p45796 a b)
theorem p45798 : (c3187 a b) = (c8042 a b) := tc_sym (p45794 a b)
theorem p45799 : (c3187 a b) * TCGen.eval a b TCGen.a = (c4313 a b) := tc_cong a b (p45798 a b) (p40128 a b) rfl
theorem p45800 : (c4313 a b) * TCGen.eval a b TCGen.A = (c3187 a b) := tc_inv a b (p45799 a b)
theorem p45801 : (c3187 a b) = (c8042 a b) := tc_sym (p45794 a b)
theorem p45802 : (c3187 a b) * TCGen.eval a b TCGen.A = (c2525 a b) := tc_cong a b (p45801 a b) (p40108 a b) rfl
theorem p45803 : (c2525 a b) * TCGen.eval a b TCGen.a = (c3187 a b) := tc_inv a b (p45802 a b)
theorem p45804 : (c3187 a b) = (c8042 a b) := tc_sym (p45794 a b)
theorem p45805 : (c3188 a b) = (c8059 a b) := tc_col a b (p45804 a b) (p10415 a b) (p40716 a b)
theorem p45806 : (c8059 a b) = (c3188 a b) := tc_sym (p45805 a b)
theorem p45807 : (c4312 a b) = (c8495 a b) := tc_sym (p45797 a b)
theorem p45808 : (c8532 a b) = (c8496 a b) := tc_col a b (p45807 a b) (p44274 a b) (p44060 a b)
theorem p45809 : (c8496 a b) = (c8532 a b) := tc_sym (p45808 a b)
theorem p45810 : (c8532 a b) = (c8496 a b) := tc_sym (p45809 a b)
theorem p45811 : (c3188 a b) = (c8059 a b) := tc_sym (p45806 a b)
theorem p45812 : (c3189 a b) = (c8061 a b) := tc_col a b (p45811 a b) (p10417 a b) (p40720 a b)
theorem p45813 : (c8061 a b) = (c3189 a b) := tc_sym (p45812 a b)
theorem p45814 : (c3188 a b) = (c8059 a b) := tc_sym (p45806 a b)
theorem p45815 : (c3188 a b) * TCGen.eval a b TCGen.A = (c8060 a b) := tc_cong a b (p45814 a b) (p40718 a b) rfl
theorem p45816 : (c8060 a b) * TCGen.eval a b TCGen.a = (c3188 a b) := tc_inv a b (p45815 a b)
theorem p45817 : (c8496 a b) = (c8532 a b) := tc_sym (p45810 a b)
theorem p45818 : (c8496 a b) * TCGen.eval a b TCGen.A = (c4312 a b) := tc_cong a b (p45817 a b) (p44273 a b) rfl
theorem p45819 : (c4312 a b) * TCGen.eval a b TCGen.a = (c8496 a b) := tc_inv a b (p45818 a b)
theorem p45820 : (c8496 a b) = (c8532 a b) := tc_sym (p45810 a b)
theorem p45821 : (c8496 a b) * TCGen.eval a b TCGen.B = (c8531 a b) := tc_cong a b (p45820 a b) (p44272 a b) rfl
theorem p45822 : (c8531 a b) * TCGen.eval a b TCGen.b = (c8496 a b) := tc_inv a b (p45821 a b)
theorem p45823 : (c3189 a b) = (c8061 a b) := tc_sym (p45813 a b)
theorem p45824 : (c3189 a b) * TCGen.eval a b TCGen.a = (c8079 a b) := tc_cong a b (p45823 a b) (p40845 a b) rfl
theorem p45825 : (c8079 a b) * TCGen.eval a b TCGen.A = (c3189 a b) := tc_inv a b (p45824 a b)
theorem p45826 : (c3189 a b) = (c8061 a b) := tc_sym (p45813 a b)
theorem p45827 : (c3190 a b) = (c8050 a b) := tc_col a b (p45826 a b) (p10419 a b) (p40735 a b)
theorem p45828 : (c8050 a b) = (c3190 a b) := tc_sym (p45827 a b)
theorem p45829 : (c3190 a b) = (c8050 a b) := tc_sym (p45828 a b)
theorem p45830 : (c3190 a b) * TCGen.eval a b TCGen.a = (c2290 a b) := tc_cong a b (p45829 a b) (p40173 a b) rfl
theorem p45831 : (c2290 a b) * TCGen.eval a b TCGen.A = (c3190 a b) := tc_inv a b (p45830 a b)
theorem p45832 : (c3190 a b) = (c8050 a b) := tc_sym (p45828 a b)
theorem p45833 : (c3190 a b) * TCGen.eval a b TCGen.A = (c8063 a b) := tc_cong a b (p45832 a b) (p40731 a b) rfl
theorem p45834 : (c8063 a b) * TCGen.eval a b TCGen.a = (c3190 a b) := tc_inv a b (p45833 a b)
theorem p45835 : (c3190 a b) = (c8050 a b) := tc_sym (p45828 a b)
theorem p45836 : (c3134 a b) = (c8107 a b) := tc_col a b (p45835 a b) (p10421 a b) (p41011 a b)
theorem p45837 : (c8107 a b) = (c3134 a b) := tc_sym (p45836 a b)
theorem p45838 : (c3134 a b) = (c8107 a b) := tc_sym (p45837 a b)
theorem p45839 : (c3100 a b) = (c8106 a b) := tc_col a b (p45838 a b) (p10220 a b) (p41009 a b)
theorem p45840 : (c8106 a b) = (c3100 a b) := tc_sym (p45839 a b)
theorem p45841 : (c3100 a b) = (c8106 a b) := tc_sym (p45840 a b)
theorem p45842 : (c1156 a b) = (c8105 a b) := tc_col a b (p45841 a b) (p10127 a b) (p41007 a b)
theorem p45843 : (c8105 a b) = (c1156 a b) := tc_sym (p45842 a b)
theorem p45844 : (c1156 a b) = (c8105 a b) := tc_sym (p45843 a b)
theorem p45845 : (c2484 a b) = (c8104 a b) := tc_col a b (p45844 a b) (p8546 a b) (p41005 a b)
theorem p45846 : (c8104 a b) = (c2484 a b) := tc_sym (p45845 a b)
theorem p45847 : (c2484 a b) = (c8104 a b) := tc_sym (p45846 a b)
theorem p45848 : (c2852 a b) = (c8103 a b) := tc_col a b (p45847 a b) (p37186 a b) (p41003 a b)
theorem p45849 : (c8103 a b) = (c2852 a b) := tc_sym (p45848 a b)
theorem p45850 : (c2852 a b) = (c8103 a b) := tc_sym (p45849 a b)
theorem p45851 : (c2944 a b) = (c8102 a b) := tc_col a b (p45850 a b) (p9653 a b) (p41001 a b)
theorem p45852 : (c8102 a b) = (c2944 a b) := tc_sym (p45851 a b)
theorem p45853 : (c2944 a b) = (c8102 a b) := tc_sym (p45852 a b)
theorem p45854 : (c8352 a b) = (c8101 a b) := tc_col a b (p45853 a b) (p42887 a b) (p40999 a b)
theorem p45855 : (c8101 a b) = (c8352 a b) := tc_sym (p45854 a b)
theorem p45856 : (c8352 a b) = (c8101 a b) := tc_sym (p45855 a b)
theorem p45857 : (c8101 a b) = (c8352 a b) := tc_sym (p45856 a b)
theorem p45858 : (c8100 a b) = (c8351 a b) := tc_col a b (p45857 a b) (p40997 a b) (p42885 a b)
theorem p45859 : (c8351 a b) = (c8100 a b) := tc_sym (p45858 a b)
theorem p45860 : (c8101 a b) = (c8352 a b) := tc_sym (p45856 a b)
theorem p45861 : (c8101 a b) * TCGen.eval a b TCGen.b = (c2944 a b) := tc_cong a b (p45860 a b) (p42886 a b) rfl
theorem p45862 : (c2944 a b) * TCGen.eval a b TCGen.B = (c8101 a b) := tc_inv a b (p45861 a b)
theorem p45863 : (c8100 a b) = (c8351 a b) := tc_sym (p45859 a b)
theorem p45864 : (c8100 a b) * TCGen.eval a b TCGen.B = (c8350 a b) := tc_cong a b (p45863 a b) (p42883 a b) rfl
theorem p45865 : (c8350 a b) * TCGen.eval a b TCGen.b = (c8100 a b) := tc_inv a b (p45864 a b)
theorem p45866 : (c7249 a b) * TCGen.eval a b TCGen.a = (c2733 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c437 a b)) (p1204 a b)) (p1244 a b)) (p1246 a b)) (p10269 a b)) (p3725 a b)) (p31473 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c437 a b)) (p10409 a b)) (p10634 a b)) (p40963 a b)) (p9064 a b)) (p9062 a b)) rfl
theorem p45868 : (c3244 a b) * TCGen.eval a b TCGen.b = (c8710 a b) := rfl
theorem p45869 : (c8710 a b) * TCGen.eval a b TCGen.B = (c3244 a b) := tc_inv a b (p45868 a b)
theorem p45870 : (c8710 a b) * TCGen.eval a b TCGen.a = (c8074 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c437 a b)) (p1204 a b)) (p1244 a b)) (p13661 a b)) (p13671 a b)) (p10215 a b)) (p32857 a b)) (p10553 a b)) (p45868 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c437 a b)) (p10409 a b)) (p10634 a b)) (p40963 a b)) (p28996 a b)) (p10411 a b)) (p35076 a b)) (p40829 a b)) rfl
theorem p45872 : (c3242 a b) * TCGen.eval a b TCGen.a = (c8711 a b) := rfl
theorem p45874 : (c8711 a b) * TCGen.eval a b TCGen.a = (c8712 a b) := rfl
theorem p45876 : (c8712 a b) * TCGen.eval a b TCGen.b = (c8713 a b) := rfl
theorem p45878 : (c8713 a b) * TCGen.eval a b TCGen.b = (c8714 a b) := rfl
theorem p45880 : (c8714 a b) * TCGen.eval a b TCGen.a = (c8715 a b) := rfl
theorem p45881 : (c8715 a b) * TCGen.eval a b TCGen.A = (c8714 a b) := tc_inv a b (p45880 a b)
theorem p45882 : (c8715 a b) * TCGen.eval a b TCGen.a = (c6104 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c437 a b)) (p1204 a b)) (p1244 a b)) (p1246 a b)) (p10547 a b)) (p45872 a b)) (p45874 a b)) (p45876 a b)) (p45878 a b)) (p45880 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c437 a b)) (p10409 a b)) (p5696 a b)) (p35384 a b)) (p35575 a b)) (p15137 a b)) (p35734 a b)) rfl
theorem p45883 : (c6104 a b) * TCGen.eval a b TCGen.A = (c8715 a b) := tc_inv a b (p45882 a b)
theorem p45884 : (c1988 a b) * TCGen.eval a b TCGen.a = (c8716 a b) := rfl
theorem p45885 : (c8716 a b) * TCGen.eval a b TCGen.A = (c1988 a b) := tc_inv a b (p45884 a b)
theorem p45886 : (c8716 a b) * TCGen.eval a b TCGen.a = (c8717 a b) := rfl
theorem p45888 : (c8717 a b) * TCGen.eval a b TCGen.B = (c8718 a b) := rfl
theorem p45890 : (c8718 a b) * TCGen.eval a b TCGen.B = (c8714 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c437 a b)) (p1204 a b)) (p1244 a b)) (p41568 a b)) (p6169 a b)) (p45884 a b)) (p45886 a b)) (p45888 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c437 a b)) (p1201 a b)) (p5693 a b)) (p35384 a b)) (p35575 a b)) (p42158 a b)) (p42145 a b)) (p45883 a b)) (p45881 a b)) rfl
theorem p45891 : (c8714 a b) * TCGen.eval a b TCGen.b = (c8718 a b) := tc_inv a b (p45890 a b)
theorem p45892 : (c3191 a b) * TCGen.eval a b TCGen.a = (c8719 a b) := rfl
theorem p45893 : (c8719 a b) * TCGen.eval a b TCGen.A = (c3191 a b) := tc_inv a b (p45892 a b)
theorem p45894 : (c8719 a b) * TCGen.eval a b TCGen.b = (c8720 a b) := rfl
theorem p45895 : (c8720 a b) * TCGen.eval a b TCGen.B = (c8719 a b) := tc_inv a b (p45894 a b)
theorem p45896 : (c8720 a b) * TCGen.eval a b TCGen.a = (c8721 a b) := rfl
theorem p45897 : (c8721 a b) * TCGen.eval a b TCGen.A = (c8720 a b) := tc_inv a b (p45896 a b)
theorem p45898 : (c8721 a b) * TCGen.eval a b TCGen.B = (c8722 a b) := rfl
theorem p45899 : (c8722 a b) * TCGen.eval a b TCGen.b = (c8721 a b) := tc_inv a b (p45898 a b)
theorem p45900 : (c8722 a b) * TCGen.eval a b TCGen.a = (c1935 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c437 a b)) (p1204 a b)) (p10395 a b)) (p10390 a b)) (p10423 a b)) (p45892 a b)) (p45894 a b)) (p45896 a b)) (p45898 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c437 a b)) (p1201 a b)) (p1097 a b)) (p5671 a b)) (p5683 a b)) (p5750 a b)) (p5748 a b)) (p15585 a b)) rfl
theorem p45901 : (c1935 a b) * TCGen.eval a b TCGen.A = (c8722 a b) := tc_inv a b (p45900 a b)
theorem p45902 : (c2425 a b) * TCGen.eval a b TCGen.a = (c8723 a b) := rfl
theorem p45903 : (c8723 a b) * TCGen.eval a b TCGen.A = (c2425 a b) := tc_inv a b (p45902 a b)
theorem p45904 : (c8723 a b) * TCGen.eval a b TCGen.b = (c8724 a b) := rfl
theorem p45906 : (c8724 a b) * TCGen.eval a b TCGen.A = (c8725 a b) := rfl
theorem p45908 : (c8725 a b) * TCGen.eval a b TCGen.b = (c8726 a b) := rfl
theorem p45910 : (c8726 a b) * TCGen.eval a b TCGen.a = (c8727 a b) := rfl
theorem p45911 : (c8727 a b) * TCGen.eval a b TCGen.A = (c8726 a b) := tc_inv a b (p45910 a b)
theorem p45912 : (c8727 a b) * TCGen.eval a b TCGen.b = (c8728 a b) := rfl
theorem p45913 : (c8728 a b) * TCGen.eval a b TCGen.B = (c8727 a b) := tc_inv a b (p45912 a b)
theorem p45914 : (c8728 a b) * TCGen.eval a b TCGen.A = (c4501 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c437 a b)) (p1204 a b)) (p10395 a b)) (p10379 a b)) (p10564 a b)) (p45902 a b)) (p45904 a b)) (p45906 a b)) (p45908 a b)) (p45910 a b)) (p45912 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c437 a b)) (p10409 a b)) (p5697 a b)) (p10411 a b)) (p35076 a b)) (p15331 a b)) rfl
theorem p45915 : (c4501 a b) * TCGen.eval a b TCGen.a = (c8728 a b) := tc_inv a b (p45914 a b)
theorem p45916 : (c2913 a b) * TCGen.eval a b TCGen.a = (c4535 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c437 a b)) (p1204 a b)) (p10395 a b)) (p10379 a b)) (p18359 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c437 a b)) (p1201 a b)) (p1098 a b)) (p1100 a b)) (p13571 a b)) (p1393 a b)) (p1397 a b)) (p13966 a b)) (p15622 a b)) (p15606 a b)) (p15396 a b)) (p15457 a b)) rfl
theorem p45917 : (c2913 a b) = (c4536 a b) := tc_col_i a b (p45916 a b) (p15459 a b) rfl
theorem p45918 : (c4536 a b) = (c2913 a b) := tc_sym (p45917 a b)
theorem p45919 : (c2913 a b) = (c4536 a b) := tc_sym (p45918 a b)
theorem p45920 : (c2913 a b) * TCGen.eval a b TCGen.a = (c4535 a b) := tc_cong a b (p45919 a b) (p15460 a b) rfl
theorem p45921 : (c4535 a b) * TCGen.eval a b TCGen.A = (c2913 a b) := tc_inv a b (p45920 a b)
theorem p45922 : (c3192 a b) * TCGen.eval a b TCGen.B = (c3187 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c437 a b)) (p1204 a b)) (p1206 a b)) (p1256 a b)) (p8224 a b)) (p10390 a b)) (p10423 a b)) (p10425 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c437 a b)) (p1201 a b)) (p5693 a b)) (p5695 a b)) (p10634 a b)) (p10632 a b)) (p19994 a b)) (p14773 a b)) (p45800 a b)) rfl
theorem p45923 : (c3192 a b) = (c3188 a b) := tc_col_i a b (p45922 a b) (p10415 a b) rfl
theorem p45924 : (c3188 a b) = (c3192 a b) := tc_sym (p45923 a b)
theorem p45925 : (c3192 a b) = (c3188 a b) := tc_sym (p45924 a b)
theorem p45926 : (c3188 a b) = (c3192 a b) := tc_sym (p45925 a b)
theorem p45927 : (c3189 a b) = (c3193 a b) := tc_col a b (p45926 a b) (p10417 a b) (p10427 a b)
theorem p45928 : (c3193 a b) = (c3189 a b) := tc_sym (p45927 a b)
theorem p45929 : (c3188 a b) = (c3192 a b) := tc_sym (p45925 a b)
theorem p45930 : (c3188 a b) * TCGen.eval a b TCGen.b = (c3191 a b) := tc_cong a b (p45929 a b) (p10426 a b) rfl
theorem p45931 : (c3191 a b) * TCGen.eval a b TCGen.B = (c3188 a b) := tc_inv a b (p45930 a b)
theorem p45932 : (c3189 a b) = (c3193 a b) := tc_sym (p45928 a b)
theorem p45933 : (c3189 a b) * TCGen.eval a b TCGen.B = (c3194 a b) := tc_cong a b (p45932 a b) (p10429 a b) rfl
theorem p45934 : (c3194 a b) * TCGen.eval a b TCGen.b = (c3189 a b) := tc_inv a b (p45933 a b)
theorem p45935 : (c8411 a b) * TCGen.eval a b TCGen.b = (c438 a b) := tc_ded a b [TCGen.b, TCGen.b, TCGen.b] [] [TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c438 a b)) (p13671 a b)) (p43362 a b)) (p43360 a b)) (path_nil a b (c438 a b)) rfl
theorem p45936 : (c8411 a b) = (c1003 a b) := tc_col_i a b (p45935 a b) (p2998 a b) rfl
theorem p45937 : (c1003 a b) = (c8411 a b) := tc_sym (p45936 a b)
theorem p45938 : (c8411 a b) = (c1003 a b) := tc_sym (p45937 a b)
theorem p45939 : (c1003 a b) = (c8411 a b) := tc_sym (p45938 a b)
theorem p45940 : (c8228 a b) = (c8410 a b) := tc_col a b (p45939 a b) (p43215 a b) (p43358 a b)
theorem p45941 : (c8410 a b) = (c8228 a b) := tc_sym (p45940 a b)
theorem p45942 : (c1003 a b) = (c8411 a b) := tc_sym (p45938 a b)
theorem p45943 : (c8413 a b) = (c8412 a b) := tc_col a b (p45942 a b) (p43363 a b) (p43359 a b)
theorem p45944 : (c8412 a b) = (c8413 a b) := tc_sym (p45943 a b)
theorem p45945 : (c8413 a b) = (c8412 a b) := tc_sym (p45944 a b)
theorem p45946 : (c8228 a b) = (c8410 a b) := tc_sym (p45941 a b)
theorem p45947 : (c8414 a b) = (c8409 a b) := tc_col a b (p45946 a b) (p43366 a b) (p43356 a b)
theorem p45948 : (c8409 a b) = (c8414 a b) := tc_sym (p45947 a b)
theorem p45949 : (c8414 a b) = (c8409 a b) := tc_sym (p45948 a b)
theorem p45950 : (c8412 a b) = (c8413 a b) := tc_sym (p45945 a b)

end BurnsideFiniteness.B24
