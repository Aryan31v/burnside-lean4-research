import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf18

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p61851 : (c10301 a b) * TCGen.eval a b TCGen.b = (c7531 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c999 a b)) (p31206 a b)) (p23158 a b)) (p34275 a b)) (p34291 a b)) (p61849 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c999 a b)) (p2987 a b)) (p2989 a b)) (p3030 a b)) (p3082 a b)) (p3080 a b)) (p9071 a b)) (p16059 a b)) (p34576 a b)) (p32999 a b)) (p33288 a b)) rfl
theorem p61852 : (c7531 a b) * TCGen.eval a b TCGen.B = (c10301 a b) := tc_inv a b (p61851 a b)
theorem p61853 : (c9570 a b) * TCGen.eval a b TCGen.b = (c10226 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c999 a b)) (p31206 a b)) (p23158 a b)) (p23165 a b)) (p23163 a b)) (p31211 a b)) (p10084 a b)) (p59609 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c999 a b)) (p2987 a b)) (p5852 a b)) (p20478 a b)) (p27249 a b)) (p27247 a b)) (p61104 a b)) (p54197 a b)) (p60742 a b)) rfl
theorem p61854 : (c10226 a b) * TCGen.eval a b TCGen.B = (c9570 a b) := tc_inv a b (p61853 a b)
theorem p61855 : (c3380 a b) * TCGen.eval a b TCGen.a = (c8134 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1001 a b)) (p11918 a b)) (p1252 a b)) (p11136 a b)) (p10902 a b)) (p10904 a b)) (p11141 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1001 a b)) (p2993 a b)) (p2995 a b)) (p48270 a b)) (p44046 a b)) (p41478 a b)) rfl
theorem p61856 : (c8134 a b) * TCGen.eval a b TCGen.A = (c3380 a b) := tc_inv a b (p61855 a b)
theorem p61857 : (c7855 a b) * TCGen.eval a b TCGen.b = (c4348 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1001 a b)) (p11918 a b)) (p46864 a b)) (p48586 a b)) (p48591 a b)) (p49790 a b)) (p53013 a b)) (p58104 a b)) (p57928 a b)) (p37596 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1001 a b)) (p10849 a b)) (p10851 a b)) (p48344 a b)) (p22595 a b)) (p35932 a b)) (p14865 a b)) rfl
theorem p61858 : (c7855 a b) = (c4349 a b) := tc_col_i a b (p61857 a b) (p14867 a b) rfl
theorem p61859 : (c4349 a b) = (c7855 a b) := tc_sym (p61858 a b)
theorem p61860 : (c7855 a b) = (c4349 a b) := tc_sym (p61859 a b)
theorem p61861 : (c4349 a b) = (c7855 a b) := tc_sym (p61860 a b)
theorem p61862 : (c4349 a b) * TCGen.eval a b TCGen.A = (c7856 a b) := tc_cong a b (p61861 a b) (p37595 a b) rfl
theorem p61863 : (c7856 a b) * TCGen.eval a b TCGen.a = (c4349 a b) := tc_inv a b (p61862 a b)
theorem p61864 : (c4349 a b) = (c7855 a b) := tc_sym (p61860 a b)
theorem p61865 : (c4349 a b) * TCGen.eval a b TCGen.B = (c7854 a b) := tc_cong a b (p61864 a b) (p37594 a b) rfl
theorem p61866 : (c7854 a b) * TCGen.eval a b TCGen.b = (c4349 a b) := tc_inv a b (p61865 a b)
theorem p61867 : (c7449 a b) * TCGen.eval a b TCGen.a = (c8132 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1002 a b)) (p45420 a b)) (p48273 a b)) (p44046 a b)) (p41477 a b)) (p48278 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1002 a b)) (p2994 a b)) (p10849 a b)) (p30520 a b)) (p30517 a b)) (p3893 a b)) (p3862 a b)) (p41924 a b)) (p21552 a b)) (p41932 a b)) (p41776 a b)) rfl
theorem p61868 : (c7449 a b) = (c8149 a b) := tc_col_i a b (p61867 a b) (p41658 a b) rfl
theorem p61869 : (c8149 a b) = (c7449 a b) := tc_sym (p61868 a b)
theorem p61870 : (c7449 a b) = (c8149 a b) := tc_sym (p61869 a b)
theorem p61871 : (c7449 a b) * TCGen.eval a b TCGen.a = (c8132 a b) := tc_cong a b (p61870 a b) (p41659 a b) rfl
theorem p61872 : (c8132 a b) * TCGen.eval a b TCGen.A = (c7449 a b) := tc_inv a b (p61871 a b)
theorem p61873 : (c7449 a b) = (c8149 a b) := tc_sym (p61869 a b)
theorem p61874 : (c4064 a b) = (c9079 a b) := tc_col a b (p61873 a b) (p48280 a b) (p48801 a b)
theorem p61875 : (c9079 a b) = (c4064 a b) := tc_sym (p61874 a b)
theorem p61876 : (c4064 a b) = (c9079 a b) := tc_sym (p61875 a b)
theorem p61877 : (c4064 a b) * TCGen.eval a b TCGen.A = (c2917 a b) := tc_cong a b (p61876 a b) (p48799 a b) rfl
theorem p61878 : (c2917 a b) * TCGen.eval a b TCGen.a = (c4064 a b) := tc_inv a b (p61877 a b)
theorem p61879 : (c10282 a b) * TCGen.eval a b TCGen.B = (c10104 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1002 a b)) (p45420 a b)) (p42056 a b)) (p55272 a b)) (p55245 a b)) (p53782 a b)) (p54770 a b)) (p54773 a b)) (p14769 a b)) (p52203 a b)) (p61768 a b)) (p61767 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1002 a b)) (p47884 a b)) (p48342 a b)) (p57418 a b)) (p59566 a b)) rfl
theorem p61880 : (c10282 a b) = (c10283 a b) := tc_col_i a b (p61879 a b) (p61773 a b) rfl
theorem p61881 : (c10283 a b) = (c10282 a b) := tc_sym (p61880 a b)
theorem p61882 : (c10282 a b) = (c10283 a b) := tc_sym (p61881 a b)
theorem p61883 : (c10282 a b) * TCGen.eval a b TCGen.A = (c10212 a b) := tc_cong a b (p61882 a b) (p61771 a b) rfl
theorem p61884 : (c10212 a b) * TCGen.eval a b TCGen.a = (c10282 a b) := tc_inv a b (p61883 a b)
theorem p61885 : (c10282 a b) = (c10283 a b) := tc_sym (p61881 a b)
theorem p61886 : (c10282 a b) * TCGen.eval a b TCGen.B = (c10104 a b) := tc_cong a b (p61885 a b) (p61772 a b) rfl
theorem p61887 : (c10104 a b) * TCGen.eval a b TCGen.b = (c10282 a b) := tc_inv a b (p61886 a b)
theorem p61888 : (c8134 a b) * TCGen.eval a b TCGen.b = (c9751 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1003 a b)) (p2996 a b)) (p45420 a b)) (p48273 a b)) (p44046 a b)) (p41498 a b)) (p40443 a b)) (p61855 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1003 a b)) (p46035 a b)) (p46074 a b)) (p45546 a b)) (p45614 a b)) (p47826 a b)) (p56826 a b)) (p55524 a b)) (p55458 a b)) rfl
theorem p61889 : (c9751 a b) * TCGen.eval a b TCGen.B = (c8134 a b) := tc_inv a b (p61888 a b)
theorem p61890 : (c10292 a b) * TCGen.eval a b TCGen.a = (c9478 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1004 a b)) (p3001 a b)) (p3003 a b)) (p30677 a b)) (p20401 a b)) (p5408 a b)) (p5410 a b)) (p61290 a b)) (p61802 a b)) (p61804 a b)) (p61806 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1004 a b)) (p3000 a b)) (p11932 a b)) (p21535 a b)) (p25353 a b)) (p53834 a b)) rfl
theorem p61891 : (c10292 a b) = (c9735 a b) := tc_col_i a b (p61890 a b) (p55158 a b) rfl
theorem p61892 : (c9735 a b) = (c10292 a b) := tc_sym (p61891 a b)
theorem p61893 : (c10292 a b) = (c9735 a b) := tc_sym (p61892 a b)
theorem p61894 : (c9735 a b) = (c10292 a b) := tc_sym (p61893 a b)
theorem p61895 : (c9735 a b) * TCGen.eval a b TCGen.A = (c1734 a b) := tc_cong a b (p61894 a b) (p61808 a b) rfl
theorem p61896 : (c1734 a b) * TCGen.eval a b TCGen.a = (c9735 a b) := tc_inv a b (p61895 a b)
theorem p61897 : (c9735 a b) = (c10292 a b) := tc_sym (p61893 a b)
theorem p61898 : (c9735 a b) * TCGen.eval a b TCGen.B = (c10291 a b) := tc_cong a b (p61897 a b) (p61807 a b) rfl
theorem p61899 : (c10291 a b) * TCGen.eval a b TCGen.b = (c9735 a b) := tc_inv a b (p61898 a b)
theorem p61900 : (c5537 a b) * TCGen.eval a b TCGen.a = (c10302 a b) := rfl
theorem p61901 : (c10302 a b) * TCGen.eval a b TCGen.A = (c5537 a b) := tc_inv a b (p61900 a b)
theorem p61902 : (c10302 a b) * TCGen.eval a b TCGen.B = (c10303 a b) := rfl
theorem p61903 : (c10303 a b) * TCGen.eval a b TCGen.b = (c10302 a b) := tc_inv a b (p61902 a b)
theorem p61904 : (c10303 a b) * TCGen.eval a b TCGen.a = (c9617 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1006 a b)) (p30677 a b)) (p4960 a b)) (p4962 a b)) (p11434 a b)) (p30583 a b)) (p21680 a b)) (p61900 a b)) (p61902 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1006 a b)) (p30684 a b)) (p20363 a b)) (p20263 a b)) (p3100 a b)) (p21190 a b)) (p21192 a b)) (p56159 a b)) rfl
theorem p61905 : (c9617 a b) * TCGen.eval a b TCGen.A = (c10303 a b) := tc_inv a b (p61904 a b)
theorem p61906 : (c7061 a b) * TCGen.eval a b TCGen.A = (c10304 a b) := rfl
theorem p61907 : (c10304 a b) * TCGen.eval a b TCGen.a = (c7061 a b) := tc_inv a b (p61906 a b)
theorem p61909 : (c8437 a b) * TCGen.eval a b TCGen.b = (c1305 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1011 a b)) (p3014 a b)) (p30765 a b)) (p42732 a b)) (p7888 a b)) (p49716 a b)) (p6070 a b)) (p47283 a b)) (p42049 a b)) (p47132 a b)) (p43530 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1011 a b)) (p3015 a b)) (p20284 a b)) (p20271 a b)) (p3906 a b)) (p3904 a b)) rfl
theorem p61910 : (c1305 a b) * TCGen.eval a b TCGen.B = (c8437 a b) := tc_inv a b (p61909 a b)
theorem p61911 : (c3400 a b) * TCGen.eval a b TCGen.a = (c5537 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1013 a b)) (p9053 a b)) (p29855 a b)) (p9299 a b)) (p9297 a b)) (p46709 a b)) (p26149 a b)) (p26151 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1013 a b)) (p3021 a b)) (p30562 a b)) (p30580 a b)) (p21680 a b)) rfl
theorem p61912 : (c5537 a b) * TCGen.eval a b TCGen.A = (c3400 a b) := tc_inv a b (p61911 a b)
theorem p61913 : (c10302 a b) * TCGen.eval a b TCGen.a = (c6516 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1014 a b)) (p30570 a b)) (p30583 a b)) (p21680 a b)) (p61900 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1014 a b)) (p3022 a b)) (p9024 a b)) (p9021 a b)) (p9299 a b)) (p46697 a b)) (p26147 a b)) (p26149 a b)) rfl
theorem p61914 : (c6516 a b) * TCGen.eval a b TCGen.A = (c10302 a b) := tc_inv a b (p61913 a b)
theorem p61915 : (c10302 a b) * TCGen.eval a b TCGen.b = (c10305 a b) := rfl
theorem p61916 : (c10305 a b) * TCGen.eval a b TCGen.B = (c10302 a b) := tc_inv a b (p61915 a b)
theorem p61917 : (c10305 a b) * TCGen.eval a b TCGen.A = (c10306 a b) := rfl
theorem p61918 : (c10306 a b) * TCGen.eval a b TCGen.a = (c10305 a b) := tc_inv a b (p61917 a b)
theorem p61919 : (c10305 a b) * TCGen.eval a b TCGen.a = (c10244 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1014 a b)) (p30570 a b)) (p30583 a b)) (p21680 a b)) (p61912 a b)) (p61911 a b)) (p61900 a b)) (p61915 a b)) (p61917 a b)) (p61918 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1014 a b)) (p30570 a b)) (p30598 a b)) (p30594 a b)) (p22595 a b)) (p22594 a b)) (p61095 a b)) rfl
theorem p61920 : (c10244 a b) * TCGen.eval a b TCGen.A = (c10305 a b) := tc_inv a b (p61919 a b)
theorem p61921 : (c7980 a b) * TCGen.eval a b TCGen.A = (c10307 a b) := rfl
theorem p61922 : (c10307 a b) * TCGen.eval a b TCGen.a = (c7980 a b) := tc_inv a b (p61921 a b)
theorem p61924 : (c9191 a b) * TCGen.eval a b TCGen.a = (c10308 a b) := rfl
theorem p61925 : (c10308 a b) * TCGen.eval a b TCGen.A = (c9191 a b) := tc_inv a b (p61924 a b)
theorem p61926 : (c10308 a b) * TCGen.eval a b TCGen.b = (c10309 a b) := rfl
theorem p61927 : (c10309 a b) * TCGen.eval a b TCGen.B = (c10308 a b) := tc_inv a b (p61926 a b)
theorem p61928 : (c10309 a b) * TCGen.eval a b TCGen.a = (c10060 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1018 a b)) (p21629 a b)) (p7532 a b)) (p7534 a b)) (p49696 a b)) (p61924 a b)) (p61926 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1018 a b)) (p3032 a b)) (p42712 a b)) (p40706 a b)) (p7961 a b)) (p23288 a b)) (p25168 a b)) (p25166 a b)) (p54160 a b)) (p58917 a b)) rfl
theorem p61929 : (c10060 a b) * TCGen.eval a b TCGen.A = (c10309 a b) := tc_inv a b (p61928 a b)
theorem p61930 : (c7981 a b) * TCGen.eval a b TCGen.a = (c9146 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1018 a b)) (p21629 a b)) (p7532 a b)) (p21656 a b)) (p39728 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1018 a b)) (p21135 a b)) (p2749 a b)) (p21127 a b)) (p21142 a b)) (p20199 a b)) (p56114 a b)) (p54214 a b)) (p27239 a b)) (p27237 a b)) (p59056 a b)) (p55887 a b)) rfl
theorem p61931 : (c9146 a b) * TCGen.eval a b TCGen.A = (c7981 a b) := tc_inv a b (p61930 a b)
theorem p61932 : (c8238 a b) * TCGen.eval a b TCGen.a = (c6426 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1029 a b)) (p3063 a b)) (p13647 a b)) (p978 a b)) (p27743 a b)) (p38459 a b)) (p38432 a b)) (p21559 a b)) (p42227 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1029 a b)) (p3352 a b)) (p3398 a b)) (p17565 a b)) (p41318 a b)) (p17613 a b)) (p17615 a b)) (p48505 a b)) rfl
theorem p61933 : (c6426 a b) * TCGen.eval a b TCGen.A = (c8238 a b) := tc_inv a b (p61932 a b)
theorem p61934 : (c10273 a b) * TCGen.eval a b TCGen.b = (c10310 a b) := rfl
theorem p61935 : (c10310 a b) * TCGen.eval a b TCGen.B = (c10273 a b) := tc_inv a b (p61934 a b)
theorem p61936 : (c10310 a b) * TCGen.eval a b TCGen.a = (c8951 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1029 a b)) (p3063 a b)) (p3065 a b)) (p20461 a b)) (p42204 a b)) (p42206 a b)) (p61284 a b)) (p61633 a b)) (p61934 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1029 a b)) (p3352 a b)) (p3354 a b)) (p17596 a b)) (p41272 a b)) (p7288 a b)) (p7290 a b)) (p60431 a b)) rfl
theorem p61937 : (c8951 a b) * TCGen.eval a b TCGen.A = (c10310 a b) := tc_inv a b (p61936 a b)
theorem p61938 : (c1053 a b) * TCGen.eval a b TCGen.a = (c10206 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1030 a b)) (p13647 a b)) (p977 a b)) (p3117 a b)) (p3119 a b)) (p3121 a b)) (p3123 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1030 a b)) (p10734 a b)) (p10732 a b)) (p42217 a b)) (p42032 a b)) (p60475 a b)) rfl
theorem p61939 : (c10206 a b) * TCGen.eval a b TCGen.A = (c1053 a b) := tc_inv a b (p61938 a b)
theorem p61940 : (c10165 a b) * TCGen.eval a b TCGen.B = (c8705 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1030 a b)) (p13647 a b)) (p3372 a b)) (p21215 a b)) (p38459 a b)) (p29367 a b)) (p60006 a b)) (p60220 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1030 a b)) (p3065 a b)) (p42004 a b)) (p52933 a b)) (p45769 a b)) rfl
theorem p61941 : (c8705 a b) * TCGen.eval a b TCGen.b = (c10165 a b) := tc_inv a b (p61940 a b)
theorem p61942 : (c9856 a b) * TCGen.eval a b TCGen.a = (c10032 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1031 a b)) (p3067 a b)) (p42002 a b)) (p44734 a b)) (p17765 a b)) (p57593 a b)) (p45706 a b)) (p44949 a b)) (p5790 a b)) (p43095 a b)) (p52576 a b)) (p52572 a b)) (p56672 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1031 a b)) (p42004 a b)) (p42006 a b)) (p58732 a b)) rfl
theorem p61943 : (c10032 a b) * TCGen.eval a b TCGen.A = (c9856 a b) := tc_inv a b (p61942 a b)
theorem p61944 : (c8236 a b) * TCGen.eval a b TCGen.b = (c7335 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1032 a b)) (p3069 a b)) (p20458 a b)) (p42204 a b)) (p42206 a b)) (p42208 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1032 a b)) (p49193 a b)) (p60754 a b)) (p27676 a b)) (p27293 a b)) (p27291 a b)) (p61536 a b)) rfl
theorem p61945 : (c7335 a b) * TCGen.eval a b TCGen.B = (c8236 a b) := tc_inv a b (p61944 a b)
theorem p61946 : (c8728 a b) * TCGen.eval a b TCGen.a = (c10311 a b) := rfl
theorem p61947 : (c10311 a b) * TCGen.eval a b TCGen.A = (c8728 a b) := tc_inv a b (p61946 a b)
theorem p61948 : (c10311 a b) * TCGen.eval a b TCGen.b = (c10312 a b) := rfl
theorem p61950 : (c10312 a b) * TCGen.eval a b TCGen.b = (c10313 a b) := rfl
theorem p61952 : (c10313 a b) * TCGen.eval a b TCGen.a = (c10277 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1032 a b)) (p3069 a b)) (p20458 a b)) (p42204 a b)) (p60948 a b)) (p5821 a b)) (p5569 a b)) (p5571 a b)) (p15328 a b)) (p45915 a b)) (p61946 a b)) (p61948 a b)) (p61950 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1032 a b)) (p49193 a b)) (p60757 a b)) (p61714 a b)) rfl
theorem p61953 : (c10277 a b) * TCGen.eval a b TCGen.A = (c10313 a b) := tc_inv a b (p61952 a b)
theorem p61954 : (c10311 a b) * TCGen.eval a b TCGen.B = (c10314 a b) := rfl
theorem p61956 : (c10314 a b) * TCGen.eval a b TCGen.B = (c10313 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1032 a b)) (p3069 a b)) (p20458 a b)) (p20476 a b)) (p5819 a b)) (p5821 a b)) (p5569 a b)) (p35235 a b)) (p15331 a b)) (p45915 a b)) (p61946 a b)) (p61954 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1032 a b)) (p42002 a b)) (p54230 a b)) (p61714 a b)) (p61953 a b)) rfl
theorem p61957 : (c10313 a b) * TCGen.eval a b TCGen.b = (c10314 a b) := tc_inv a b (p61956 a b)
theorem p61958 : (c10035 a b) * TCGen.eval a b TCGen.b = (c8134 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1041 a b)) (p7791 a b)) (p3040 a b)) (p21142 a b)) (p21147 a b)) (p56299 a b)) (p56369 a b)) (p58751 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1041 a b)) (p20029 a b)) (p20051 a b)) (p7506 a b)) (p41384 a b)) (p36503 a b)) (p26667 a b)) (p41476 a b)) (p41478 a b)) rfl
theorem p61959 : (c8134 a b) * TCGen.eval a b TCGen.B = (c10035 a b) := tc_inv a b (p61958 a b)
theorem p61960 : (c10239 a b) * TCGen.eval a b TCGen.b = (c10315 a b) := rfl
theorem p61961 : (c10315 a b) * TCGen.eval a b TCGen.B = (c10239 a b) := tc_inv a b (p61960 a b)
theorem p61962 : (c10315 a b) * TCGen.eval a b TCGen.b = (c10316 a b) := rfl
theorem p61963 : (c10316 a b) * TCGen.eval a b TCGen.B = (c10315 a b) := tc_inv a b (p61962 a b)
theorem p61964 : (c10316 a b) * TCGen.eval a b TCGen.a = (c6551 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1042 a b)) (p3097 a b)) (p21190 a b)) (p56147 a b)) (p60958 a b)) (p61960 a b)) (p61962 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1042 a b)) (p3096 a b)) (p20029 a b)) (p20031 a b)) (p38027 a b)) (p34086 a b)) rfl
theorem p61965 : (c6551 a b) * TCGen.eval a b TCGen.A = (c10316 a b) := tc_inv a b (p61964 a b)
theorem p61966 : (c10239 a b) * TCGen.eval a b TCGen.B = (c10317 a b) := rfl
theorem p61967 : (c10317 a b) * TCGen.eval a b TCGen.b = (c10239 a b) := tc_inv a b (p61966 a b)
theorem p61968 : (c10317 a b) * TCGen.eval a b TCGen.B = (c10316 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1042 a b)) (p3097 a b)) (p20268 a b)) (p56153 a b)) (p60958 a b)) (p61966 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1042 a b)) (p20357 a b)) (p21163 a b)) (p20031 a b)) (p21756 a b)) (p38015 a b)) (p61965 a b)) rfl
theorem p61969 : (c10316 a b) * TCGen.eval a b TCGen.b = (c10317 a b) := tc_inv a b (p61968 a b)
theorem p61970 : (c9600 a b) * TCGen.eval a b TCGen.a = (c9471 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1042 a b)) (p3097 a b)) (p21190 a b)) (p56141 a b)) (p22927 a b)) (p6456 a b)) (p13794 a b)) (p53858 a b)) (p53717 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1042 a b)) (p20357 a b)) (p13064 a b)) (p52575 a b)) (p43096 a b)) (p5789 a b)) (p5791 a b)) (p52586 a b)) rfl
theorem p61971 : (c9471 a b) * TCGen.eval a b TCGen.A = (c9600 a b) := tc_inv a b (p61970 a b)
theorem p61972 : (c9617 a b) * TCGen.eval a b TCGen.a = (c6703 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1042 a b)) (p3097 a b)) (p21190 a b)) (p21192 a b)) (p56159 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1042 a b)) (p20357 a b)) (p52584 a b)) (p57464 a b)) (p51457 a b)) (p51453 a b)) (p17736 a b)) (p5730 a b)) (p5728 a b)) (p5914 a b)) (p17745 a b)) (p26831 a b)) rfl
theorem p61973 : (c6703 a b) * TCGen.eval a b TCGen.A = (c9617 a b) := tc_inv a b (p61972 a b)
theorem p61974 : (c9798 a b) * TCGen.eval a b TCGen.a = (c6201 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1043 a b)) (p3099 a b)) (p20262 a b)) (p13367 a b)) (p13395 a b)) (p51953 a b)) (p16346 a b)) (p56050 a b)) (p56275 a b)) (p56277 a b)) (path_step a b (path_step a b (path_nil a b (c1043 a b)) (p20268 a b)) (p56153 a b)) rfl
theorem p61975 : (c9798 a b) = (c10238 a b) := tc_col_i a b (p61974 a b) (p60953 a b) rfl
theorem p61976 : (c10238 a b) = (c9798 a b) := tc_sym (p61975 a b)
theorem p61977 : (c9798 a b) = (c10238 a b) := tc_sym (p61976 a b)
theorem p61978 : (c9798 a b) * TCGen.eval a b TCGen.a = (c6201 a b) := tc_cong a b (p61977 a b) (p60952 a b) rfl
theorem p61979 : (c6201 a b) * TCGen.eval a b TCGen.A = (c9798 a b) := tc_inv a b (p61978 a b)
theorem p61980 : (c9798 a b) = (c10238 a b) := tc_sym (p61976 a b)
theorem p61981 : (c9798 a b) * TCGen.eval a b TCGen.A = (c6026 a b) := tc_cong a b (p61980 a b) (p60951 a b) rfl
theorem p61982 : (c6026 a b) * TCGen.eval a b TCGen.a = (c9798 a b) := tc_inv a b (p61981 a b)
theorem p61983 : (c10206 a b) * TCGen.eval a b TCGen.b = (c10298 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1050 a b)) (p3119 a b)) (p3121 a b)) (p3123 a b)) (p32217 a b)) (p32216 a b)) (p61938 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1050 a b)) (p3119 a b)) (p3269 a b)) (p15462 a b)) (p45921 a b)) (p45920 a b)) (p15755 a b)) (p61834 a b)) (p61832 a b)) (p61831 a b)) rfl
theorem p61984 : (c10298 a b) * TCGen.eval a b TCGen.B = (c10206 a b) := tc_inv a b (p61983 a b)
theorem p61985 : (c7402 a b) * TCGen.eval a b TCGen.B = (c4597 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1050 a b)) (p3119 a b)) (p3121 a b)) (p3261 a b)) (p23647 a b)) (p23648 a b)) (p44366 a b)) (p12418 a b)) (p12416 a b)) (p12415 a b)) (p44387 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1050 a b)) (p3119 a b)) (p3263 a b)) (p15721 a b)) (p40071 a b)) (p40072 a b)) rfl
theorem p61986 : (c7402 a b) = (c4596 a b) := tc_col_i a b (p61985 a b) (p15719 a b) rfl
theorem p61987 : (c4596 a b) = (c7402 a b) := tc_sym (p61986 a b)
theorem p61988 : (c7402 a b) = (c4596 a b) := tc_sym (p61987 a b)
theorem p61989 : (c4596 a b) = (c7402 a b) := tc_sym (p61988 a b)
theorem p61990 : (c8028 a b) = (c3755 a b) := tc_col a b (p61989 a b) (p40080 a b) (p39124 a b)
theorem p61991 : (c3755 a b) = (c8028 a b) := tc_sym (p61990 a b)
theorem p61992 : (c8028 a b) = (c3755 a b) := tc_sym (p61991 a b)
theorem p61993 : (c4596 a b) = (c7402 a b) := tc_sym (p61988 a b)
theorem p61994 : (c4595 a b) = (c3757 a b) := tc_col a b (p61993 a b) (p15717 a b) (p44388 a b)
theorem p61995 : (c3757 a b) = (c4595 a b) := tc_sym (p61994 a b)
theorem p61996 : (c4595 a b) = (c3757 a b) := tc_sym (p61995 a b)
theorem p61997 : (c3755 a b) = (c8028 a b) := tc_sym (p61992 a b)
theorem p61998 : (c3756 a b) = (c5538 a b) := tc_col a b (p61997 a b) (p12413 a b) (p44297 a b)
theorem p61999 : (c5538 a b) = (c3756 a b) := tc_sym (p61998 a b)
theorem p62000 : (c3755 a b) = (c8028 a b) := tc_sym (p61992 a b)
theorem p62001 : (c3755 a b) * TCGen.eval a b TCGen.A = (c4596 a b) := tc_cong a b (p62000 a b) (p40081 a b) rfl
theorem p62002 : (c4596 a b) * TCGen.eval a b TCGen.a = (c3755 a b) := tc_inv a b (p62001 a b)
theorem p62003 : (c3755 a b) = (c8028 a b) := tc_sym (p61992 a b)
theorem p62004 : (c3755 a b) * TCGen.eval a b TCGen.b = (c8957 a b) := tc_cong a b (p62003 a b) (p47780 a b) rfl
theorem p62005 : (c8957 a b) * TCGen.eval a b TCGen.B = (c3755 a b) := tc_inv a b (p62004 a b)
theorem p62006 : (c3757 a b) = (c4595 a b) := tc_sym (p61996 a b)
theorem p62007 : (c3757 a b) * TCGen.eval a b TCGen.a = (c4596 a b) := tc_cong a b (p62006 a b) (p15716 a b) rfl
theorem p62008 : (c4596 a b) * TCGen.eval a b TCGen.A = (c3757 a b) := tc_inv a b (p62007 a b)
theorem p62009 : (c3757 a b) = (c4595 a b) := tc_sym (p61996 a b)
theorem p62010 : (c3757 a b) * TCGen.eval a b TCGen.B = (c4594 a b) := tc_cong a b (p62009 a b) (p15715 a b) rfl
theorem p62011 : (c4594 a b) * TCGen.eval a b TCGen.b = (c3757 a b) := tc_inv a b (p62010 a b)
theorem p62012 : (c3756 a b) = (c5538 a b) := tc_sym (p61999 a b)
theorem p62013 : (c3756 a b) * TCGen.eval a b TCGen.b = (c5542 a b) := tc_cong a b (p62012 a b) (p44299 a b) rfl
theorem p62014 : (c5542 a b) * TCGen.eval a b TCGen.B = (c3756 a b) := tc_inv a b (p62013 a b)
theorem p62015 : (c3756 a b) = (c5538 a b) := tc_sym (p61999 a b)
theorem p62016 : (c3756 a b) * TCGen.eval a b TCGen.B = (c5537 a b) := tc_cong a b (p62015 a b) (p21683 a b) rfl
theorem p62017 : (c5537 a b) * TCGen.eval a b TCGen.b = (c3756 a b) := tc_inv a b (p62016 a b)
theorem p62018 : (c8957 a b) * TCGen.eval a b TCGen.A = (c7851 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1050 a b)) (p3119 a b)) (p3263 a b)) (p15721 a b)) (p15719 a b)) (p62002 a b)) (p62004 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1050 a b)) (p3118 a b)) (p3061 a b)) (p3352 a b)) (p5919 a b)) (p5917 a b)) (p17745 a b)) (p26831 a b)) (p61973 a b)) (p56169 a b)) rfl
theorem p62019 : (c8957 a b) = (c9352 a b) := tc_col_i a b (p62018 a b) (p51215 a b) rfl
theorem p62020 : (c9352 a b) = (c8957 a b) := tc_sym (p62019 a b)
theorem p62021 : (c8957 a b) = (c9352 a b) := tc_sym (p62020 a b)
theorem p62022 : (c8957 a b) * TCGen.eval a b TCGen.A = (c7851 a b) := tc_cong a b (p62021 a b) (p51216 a b) rfl
theorem p62023 : (c7851 a b) * TCGen.eval a b TCGen.a = (c8957 a b) := tc_inv a b (p62022 a b)
theorem p62024 : (c8957 a b) = (c9352 a b) := tc_sym (p62020 a b)
theorem p62025 : (c8957 a b) * TCGen.eval a b TCGen.b = (c8427 a b) := tc_cong a b (p62024 a b) (p51217 a b) rfl
theorem p62026 : (c8427 a b) * TCGen.eval a b TCGen.B = (c8957 a b) := tc_inv a b (p62025 a b)
theorem p62027 : (c10308 a b) * TCGen.eval a b TCGen.B = (c8038 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1051 a b)) (p3121 a b)) (p44333 a b)) (p21173 a b)) (p42240 a b)) (p48555 a b)) (p60147 a b)) (p51557 a b)) (p61924 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1051 a b)) (p3263 a b)) (p15721 a b)) (p40071 a b)) rfl
theorem p62028 : (c8038 a b) * TCGen.eval a b TCGen.b = (c10308 a b) := tc_inv a b (p62027 a b)
theorem p62029 : (c10006 a b) * TCGen.eval a b TCGen.b = (c3757 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1051 a b)) (p3121 a b)) (p3123 a b)) (p3125 a b)) (p32039 a b)) (p44366 a b)) (p51871 a b)) (p60852 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1051 a b)) (p3269 a b)) (p3271 a b)) (p3266 a b)) (p15721 a b)) (p40077 a b)) (p47535 a b)) (p47537 a b)) (p62008 a b)) rfl
theorem p62030 : (c10006 a b) = (c4594 a b) := tc_col_i a b (p62029 a b) (p62010 a b) rfl
theorem p62031 : (c4594 a b) = (c10006 a b) := tc_sym (p62030 a b)
theorem p62032 : (c10006 a b) = (c4594 a b) := tc_sym (p62031 a b)
theorem p62033 : (c4594 a b) = (c10006 a b) := tc_sym (p62032 a b)
theorem p62034 : (c4594 a b) * TCGen.eval a b TCGen.a = (c8275 a b) := tc_cong a b (p62033 a b) (p61466 a b) rfl
theorem p62035 : (c8275 a b) * TCGen.eval a b TCGen.A = (c4594 a b) := tc_inv a b (p62034 a b)
theorem p62036 : (c4594 a b) = (c10006 a b) := tc_sym (p62032 a b)
theorem p62037 : (c4594 a b) * TCGen.eval a b TCGen.B = (c9421 a b) := tc_cong a b (p62036 a b) (p60853 a b) rfl
theorem p62038 : (c9421 a b) * TCGen.eval a b TCGen.b = (c4594 a b) := tc_inv a b (p62037 a b)
theorem p62039 : (c7909 a b) * TCGen.eval a b TCGen.B = (c10298 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1051 a b)) (p3121 a b)) (p3261 a b)) (p32040 a b)) (p3126 a b)) (p61938 a b)) (p60473 a b)) (p60278 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1051 a b)) (p3263 a b)) (p3265 a b)) (p3272 a b)) (p15462 a b)) (p15458 a b)) (p15750 a b)) (p15752 a b)) (p61834 a b)) rfl
theorem p62040 : (c10298 a b) * TCGen.eval a b TCGen.b = (c7909 a b) := tc_inv a b (p62039 a b)
theorem p62041 : (c8008 a b) * TCGen.eval a b TCGen.a = (c10303 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1052 a b)) (p44333 a b)) (p41189 a b)) (p6847 a b)) (p17597 a b)) (p41286 a b)) (p42855 a b)) (p27621 a b)) (p61686 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1052 a b)) (p3261 a b)) (p44366 a b)) (p12418 a b)) (p12416 a b)) (p62016 a b)) (p61900 a b)) (p61902 a b)) rfl
theorem p62042 : (c10303 a b) * TCGen.eval a b TCGen.A = (c8008 a b) := tc_inv a b (p62041 a b)
theorem p62043 : (c10293 a b) * TCGen.eval a b TCGen.A = (c10318 a b) := rfl
theorem p62044 : (c10318 a b) * TCGen.eval a b TCGen.a = (c10293 a b) := tc_inv a b (p62043 a b)
theorem p62046 : (c8428 a b) * TCGen.eval a b TCGen.b = (c9239 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1053 a b)) (p61938 a b)) (p61983 a b)) (p61833 a b)) (p15753 a b)) (p48326 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1053 a b)) (p3125 a b)) (p44375 a b)) (p44397 a b)) (p61411 a b)) (p38109 a b)) (p22858 a b)) (p48116 a b)) (p44921 a b)) (p46209 a b)) (p50184 a b)) rfl
theorem p62047 : (c9239 a b) * TCGen.eval a b TCGen.B = (c8428 a b) := tc_inv a b (p62046 a b)
theorem p62048 : (c6835 a b) * TCGen.eval a b TCGen.a = (c8914 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1053 a b)) (p61938 a b)) (p61983 a b)) (p61832 a b)) (p61814 a b)) (p61804 a b)) (p61899 a b)) (p61895 a b)) (p32459 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1053 a b)) (p3124 a b)) (p44333 a b)) (p21173 a b)) (p42051 a b)) (p47284 a b)) (p47277 a b)) (p47351 a b)) rfl
theorem p62049 : (c8914 a b) * TCGen.eval a b TCGen.A = (c6835 a b) := tc_inv a b (p62048 a b)
theorem p62050 : (c9257 a b) * TCGen.eval a b TCGen.b = (c8435 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1054 a b)) (p3127 a b)) (p32020 a b)) (p32009 a b)) (p12125 a b)) (p61352 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1054 a b)) (p32039 a b)) (p44366 a b)) (p12418 a b)) (p12416 a b)) (p62013 a b)) (p30600 a b)) (p23182 a b)) (p22878 a b)) (p52125 a b)) (p43526 a b)) rfl
theorem p62051 : (c9257 a b) = (c8925 a b) := tc_col_i a b (p62050 a b) (p47764 a b) rfl
theorem p62052 : (c8925 a b) = (c9257 a b) := tc_sym (p62051 a b)
theorem p62053 : (c9257 a b) = (c8925 a b) := tc_sym (p62052 a b)
theorem p62054 : (c8925 a b) = (c9257 a b) := tc_sym (p62053 a b)
theorem p62055 : (c8925 a b) * TCGen.eval a b TCGen.a = (c3852 a b) := tc_cong a b (p62054 a b) (p50543 a b) rfl
theorem p62056 : (c3852 a b) * TCGen.eval a b TCGen.A = (c8925 a b) := tc_inv a b (p62055 a b)
theorem p62057 : (c8925 a b) = (c9257 a b) := tc_sym (p62053 a b)
theorem p62058 : (c8925 a b) * TCGen.eval a b TCGen.A = (c3645 a b) := tc_cong a b (p62057 a b) (p61353 a b) rfl
theorem p62059 : (c3645 a b) * TCGen.eval a b TCGen.a = (c8925 a b) := tc_inv a b (p62058 a b)
theorem p62060 : (c8925 a b) = (c9257 a b) := tc_sym (p62053 a b)
theorem p62061 : (c8924 a b) = (c9270 a b) := tc_col a b (p62060 a b) (p47393 a b) (p50546 a b)
theorem p62062 : (c9270 a b) = (c8924 a b) := tc_sym (p62061 a b)
theorem p62063 : (c8924 a b) = (c9270 a b) := tc_sym (p62062 a b)
theorem p62064 : (c8924 a b) * TCGen.eval a b TCGen.a = (c9269 a b) := tc_cong a b (p62063 a b) (p50465 a b) rfl
theorem p62065 : (c9269 a b) * TCGen.eval a b TCGen.A = (c8924 a b) := tc_inv a b (p62064 a b)
theorem p62066 : (c9268 a b) * TCGen.eval a b TCGen.a = (c9050 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1055 a b)) (p3129 a b)) (p32052 a b)) (p44397 a b)) (p12516 a b)) (p60060 a b)) (p60062 a b)) (p50460 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1055 a b)) (p32020 a b)) (p32009 a b)) (p61335 a b)) (p61081 a b)) rfl
theorem p62067 : (c9050 a b) * TCGen.eval a b TCGen.A = (c9268 a b) := tc_inv a b (p62066 a b)
theorem p62068 : (c9915 a b) * TCGen.eval a b TCGen.a = (c9275 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1055 a b)) (p3129 a b)) (p3131 a b)) (p31180 a b)) (p5252 a b)) (p16705 a b)) (p31139 a b)) (p23102 a b)) (p57456 a b)) (p57475 a b)) (p57477 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1055 a b)) (p32020 a b)) (p32009 a b)) (p12125 a b)) (p61355 a b)) (p50488 a b)) rfl
theorem p62069 : (c9275 a b) * TCGen.eval a b TCGen.A = (c9915 a b) := tc_inv a b (p62068 a b)
theorem p62070 : (c10200 a b) * TCGen.eval a b TCGen.b = (c2758 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1056 a b)) (p32052 a b)) (p56305 a b)) (p60323 a b)) (p54330 a b)) (p54332 a b)) (p60385 a b)) (p60428 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1056 a b)) (p32033 a b)) (p20118 a b)) (p20144 a b)) (p20140 a b)) (p3617 a b)) (p25573 a b)) (p3862 a b)) (p41924 a b)) rfl
theorem p62071 : (c10200 a b) = (c2757 a b) := tc_col_i a b (p62070 a b) (p9124 a b) rfl
theorem p62072 : (c2757 a b) = (c10200 a b) := tc_sym (p62071 a b)
theorem p62073 : (c10200 a b) = (c2757 a b) := tc_sym (p62072 a b)
theorem p62074 : (c2757 a b) = (c10200 a b) := tc_sym (p62073 a b)
theorem p62075 : (c2757 a b) * TCGen.eval a b TCGen.a = (c10142 a b) := tc_cong a b (p62074 a b) (p60429 a b) rfl
theorem p62076 : (c10142 a b) * TCGen.eval a b TCGen.A = (c2757 a b) := tc_inv a b (p62075 a b)
theorem p62077 : (c10285 a b) * TCGen.eval a b TCGen.b = (c8860 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1058 a b)) (p3157 a b)) (p3186 a b)) (p3188 a b)) (p9750 a b)) (p21512 a b)) (p4312 a b)) (p4314 a b)) (p38549 a b)) (p58922 a b)) (p61778 a b)) (p61780 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1058 a b)) (p3397 a b)) (p3395 a b)) (p49717 a b)) (p52736 a b)) rfl
theorem p62078 : (c10285 a b) = (c8914 a b) := tc_col_i a b (p62077 a b) (p47351 a b) rfl
theorem p62079 : (c8914 a b) = (c10285 a b) := tc_sym (p62078 a b)
theorem p62080 : (c10285 a b) = (c8914 a b) := tc_sym (p62079 a b)
theorem p62081 : (c8914 a b) = (c10285 a b) := tc_sym (p62080 a b)
theorem p62082 : (c6835 a b) = (c10286 a b) := tc_col a b (p62081 a b) (p62049 a b) (p61782 a b)
theorem p62083 : (c10286 a b) = (c6835 a b) := tc_sym (p62082 a b)
theorem p62084 : (c8914 a b) = (c10285 a b) := tc_sym (p62080 a b)
theorem p62085 : (c8562 a b) = (c10284 a b) := tc_col a b (p62084 a b) (p58877 a b) (p61781 a b)
theorem p62086 : (c10284 a b) = (c8562 a b) := tc_sym (p62085 a b)
theorem p62087 : (c6835 a b) = (c10286 a b) := tc_sym (p62083 a b)
theorem p62088 : (c1734 a b) = (c10287 a b) := tc_col a b (p62087 a b) (p32460 a b) (p61784 a b)
theorem p62089 : (c10287 a b) = (c1734 a b) := tc_sym (p62088 a b)
theorem p62090 : (c8562 a b) = (c10284 a b) := tc_sym (p62086 a b)
theorem p62091 : (c10198 a b) = (c10062 a b) := tc_col a b (p62090 a b) (p60405 a b) (p61779 a b)
theorem p62092 : (c10062 a b) = (c10198 a b) := tc_sym (p62091 a b)
theorem p62093 : (c10198 a b) = (c10062 a b) := tc_sym (p62092 a b)
theorem p62094 : (c1734 a b) = (c10287 a b) := tc_sym (p62089 a b)
theorem p62095 : (c9735 a b) = (c10288 a b) := tc_col a b (p62094 a b) (p61896 a b) (p61786 a b)
theorem p62096 : (c10288 a b) = (c9735 a b) := tc_sym (p62095 a b)
theorem p62097 : (c10062 a b) = (c10198 a b) := tc_sym (p62093 a b)
theorem p62098 : (c10062 a b) * TCGen.eval a b TCGen.a = (c8562 a b) := tc_cong a b (p62097 a b) (p60406 a b) rfl
theorem p62099 : (c8562 a b) * TCGen.eval a b TCGen.A = (c10062 a b) := tc_inv a b (p62098 a b)
theorem p62100 : (c9735 a b) = (c10288 a b) := tc_sym (p62096 a b)
theorem p62101 : (c9735 a b) * TCGen.eval a b TCGen.b = (c10289 a b) := tc_cong a b (p62100 a b) (p61788 a b) rfl
theorem p62102 : (c10289 a b) * TCGen.eval a b TCGen.B = (c9735 a b) := tc_inv a b (p62101 a b)
theorem p62103 : (c8155 a b) * TCGen.eval a b TCGen.a = (c5359 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1062 a b)) (p3151 a b)) (p1597 a b)) (p3055 a b)) (p3174 a b)) (p3176 a b)) (p38769 a b)) (p38765 a b)) (p15243 a b)) (p16086 a b)) (p42107 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1062 a b)) (p3245 a b)) (p3243 a b)) (p3241 a b)) (p20581 a b)) (p20600 a b)) rfl
theorem p62104 : (c8155 a b) = (c5360 a b) := tc_col_i a b (p62103 a b) (p20602 a b) rfl
theorem p62105 : (c5360 a b) = (c8155 a b) := tc_sym (p62104 a b)
theorem p62106 : (c8155 a b) = (c5360 a b) := tc_sym (p62105 a b)
theorem p62107 : (c5360 a b) = (c8155 a b) := tc_sym (p62106 a b)
theorem p62108 : (c5360 a b) * TCGen.eval a b TCGen.A = (c4658 a b) := tc_cong a b (p62107 a b) (p42108 a b) rfl
theorem p62109 : (c4658 a b) * TCGen.eval a b TCGen.a = (c5360 a b) := tc_inv a b (p62108 a b)
theorem p62110 : (c5360 a b) = (c8155 a b) := tc_sym (p62106 a b)
theorem p62111 : (c5360 a b) * TCGen.eval a b TCGen.b = (c5591 a b) := tc_cong a b (p62110 a b) (p41675 a b) rfl
theorem p62112 : (c5591 a b) * TCGen.eval a b TCGen.B = (c5360 a b) := tc_inv a b (p62111 a b)
theorem p62113 : (c5360 a b) = (c8155 a b) := tc_sym (p62106 a b)
theorem p62114 : (c10234 a b) = (c8160 a b) := tc_col a b (p62113 a b) (p60859 a b) (p42113 a b)
theorem p62115 : (c8160 a b) = (c10234 a b) := tc_sym (p62114 a b)
theorem p62116 : (c10234 a b) = (c8160 a b) := tc_sym (p62115 a b)
theorem p62117 : (c8160 a b) = (c10234 a b) := tc_sym (p62116 a b)
theorem p62118 : (c8160 a b) * TCGen.eval a b TCGen.A = (c10233 a b) := tc_cong a b (p62117 a b) (p60857 a b) rfl
theorem p62119 : (c10233 a b) * TCGen.eval a b TCGen.a = (c8160 a b) := tc_inv a b (p62118 a b)
theorem p62120 : (c8160 a b) = (c10234 a b) := tc_sym (p62116 a b)
theorem p62121 : (c8160 a b) * TCGen.eval a b TCGen.b = (c5360 a b) := tc_cong a b (p62120 a b) (p60858 a b) rfl
theorem p62122 : (c5360 a b) * TCGen.eval a b TCGen.B = (c8160 a b) := tc_inv a b (p62121 a b)
theorem p62123 : (c8451 a b) * TCGen.eval a b TCGen.a = (c4510 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1070 a b)) (p3176 a b)) (p38769 a b)) (p42174 a b)) (p7126 a b)) (p7125 a b)) (p52006 a b)) (p47625 a b)) (p61001 a b)) (p61002 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1070 a b)) (p3176 a b)) (p3178 a b)) (p35339 a b)) (p11192 a b)) (p11191 a b)) (p35550 a b)) rfl
theorem p62124 : (c4510 a b) * TCGen.eval a b TCGen.A = (c8451 a b) := tc_inv a b (p62123 a b)
theorem p62125 : (c10058 a b) * TCGen.eval a b TCGen.a = (c8160 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1072 a b)) (p3180 a b)) (p35538 a b)) (p35540 a b)) (p58908 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1072 a b)) (p3179 a b)) (p3177 a b)) (p3391 a b)) (p15243 a b)) (p20605 a b)) (p20602 a b)) (p62122 a b)) rfl
theorem p62126 : (c10058 a b) = (c10233 a b) := tc_col_i a b (p62125 a b) (p62118 a b) rfl
theorem p62127 : (c10233 a b) = (c10058 a b) := tc_sym (p62126 a b)
theorem p62128 : (c10058 a b) = (c10233 a b) := tc_sym (p62127 a b)
theorem p62129 : (c10058 a b) * TCGen.eval a b TCGen.a = (c8160 a b) := tc_cong a b (p62128 a b) (p62119 a b) rfl
theorem p62130 : (c8160 a b) * TCGen.eval a b TCGen.A = (c10058 a b) := tc_inv a b (p62129 a b)
theorem p62131 : (c10058 a b) = (c10233 a b) := tc_sym (p62127 a b)
theorem p62132 : (c10059 a b) = (c9575 a b) := tc_col a b (p62131 a b) (p58910 a b) (p60855 a b)
theorem p62133 : (c9575 a b) = (c10059 a b) := tc_sym (p62132 a b)
theorem p62134 : (c10059 a b) = (c9575 a b) := tc_sym (p62133 a b)
theorem p62135 : (c9575 a b) = (c10059 a b) := tc_sym (p62134 a b)
theorem p62136 : (c9575 a b) * TCGen.eval a b TCGen.b = (c9637 a b) := tc_cong a b (p62135 a b) (p58912 a b) rfl
theorem p62137 : (c9637 a b) * TCGen.eval a b TCGen.B = (c9575 a b) := tc_inv a b (p62136 a b)
theorem p62138 : (c9575 a b) = (c10059 a b) := tc_sym (p62134 a b)
theorem p62139 : (c9575 a b) * TCGen.eval a b TCGen.B = (c10058 a b) := tc_cong a b (p62138 a b) (p58911 a b) rfl
theorem p62140 : (c10058 a b) * TCGen.eval a b TCGen.b = (c9575 a b) := tc_inv a b (p62139 a b)
theorem p62141 : (c9981 a b) * TCGen.eval a b TCGen.a = (c10319 a b) := rfl
theorem p62142 : (c10319 a b) * TCGen.eval a b TCGen.A = (c9981 a b) := tc_inv a b (p62141 a b)
theorem p62143 : (c10319 a b) * TCGen.eval a b TCGen.b = (c8243 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1073 a b)) (p35538 a b)) (p35540 a b)) (p58368 a b)) (p58226 a b)) (p62141 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1073 a b)) (p15012 a b)) (p22902 a b)) (p59996 a b)) (p60015 a b)) (p58386 a b)) (p57276 a b)) (p45890 a b)) (p48071 a b)) (p58434 a b)) (p61276 a b)) rfl
theorem p62144 : (c8243 a b) * TCGen.eval a b TCGen.B = (c10319 a b) := tc_inv a b (p62143 a b)
theorem p62145 : (c9471 a b) * TCGen.eval a b TCGen.a = (c10272 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1074 a b)) (p6427 a b)) (p14178 a b)) (p25290 a b)) (p14421 a b)) (p21184 a b)) (p56750 a b)) (p14519 a b)) (p53882 a b)) (p61970 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1074 a b)) (p14341 a b)) (p22897 a b)) (p22661 a b)) (p16233 a b)) (p53891 a b)) (p61692 a b)) rfl
theorem p62146 : (c10272 a b) * TCGen.eval a b TCGen.A = (c9471 a b) := tc_inv a b (p62145 a b)
theorem p62147 : (c8416 a b) * TCGen.eval a b TCGen.a = (c10320 a b) := rfl
theorem p62148 : (c10320 a b) * TCGen.eval a b TCGen.A = (c8416 a b) := tc_inv a b (p62147 a b)
theorem p62149 : (c10320 a b) * TCGen.eval a b TCGen.b = (c7168 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1075 a b)) (p20596 a b)) (p20598 a b)) (p47607 a b)) (p7124 a b)) (p13624 a b)) (p13626 a b)) (p43438 a b)) (p43376 a b)) (p62147 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1075 a b)) (p3188 a b)) (p3190 a b)) (p16688 a b)) (p53530 a b)) (p39940 a b)) (p39942 a b)) rfl
theorem p62150 : (c7168 a b) * TCGen.eval a b TCGen.B = (c10320 a b) := tc_inv a b (p62149 a b)
theorem p62151 : (c9056 a b) * TCGen.eval a b TCGen.a = (c9938 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c1076 a b)) (p49971 a b)) (p51580 a b)) (p48379 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1076 a b)) (p9750 a b)) (p4705 a b)) (p33099 a b)) (p4314 a b)) (p32899 a b)) (p38580 a b)) (p57675 a b)) (p57677 a b)) rfl
theorem p62152 : (c9938 a b) * TCGen.eval a b TCGen.A = (c9056 a b) := tc_inv a b (p62151 a b)
theorem p62153 : (c9883 a b) * TCGen.eval a b TCGen.b = (c10321 a b) := rfl
theorem p62154 : (c10321 a b) * TCGen.eval a b TCGen.B = (c9883 a b) := tc_inv a b (p62153 a b)
theorem p62155 : (c10321 a b) * TCGen.eval a b TCGen.A = (c10322 a b) := rfl
theorem p62156 : (c10322 a b) * TCGen.eval a b TCGen.a = (c10321 a b) := tc_inv a b (p62155 a b)
theorem p62157 : (c10321 a b) * TCGen.eval a b TCGen.a = (c10323 a b) := rfl
theorem p62158 : (c10323 a b) * TCGen.eval a b TCGen.A = (c10321 a b) := tc_inv a b (p62157 a b)
theorem p62159 : (c10323 a b) * TCGen.eval a b TCGen.b = (c9202 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1076 a b)) (p49971 a b)) (p51580 a b)) (p48385 a b)) (p51573 a b)) (p51574 a b)) (p58241 a b)) (p62153 a b)) (p62155 a b)) (p62156 a b)) (p62157 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1076 a b)) (p49971 a b)) (p49973 a b)) (p50579 a b)) (p49950 a b)) (p49949 a b)) rfl
theorem p62160 : (c9202 a b) * TCGen.eval a b TCGen.B = (c10323 a b) := tc_inv a b (p62159 a b)
theorem p62161 : (c9938 a b) * TCGen.eval a b TCGen.B = (c10324 a b) := rfl
theorem p62162 : (c10324 a b) * TCGen.eval a b TCGen.b = (c9938 a b) := tc_inv a b (p62161 a b)
theorem p62163 : (c10324 a b) * TCGen.eval a b TCGen.A = (c10325 a b) := rfl
theorem p62164 : (c10325 a b) * TCGen.eval a b TCGen.a = (c10324 a b) := tc_inv a b (p62163 a b)
theorem p62165 : (c10325 a b) * TCGen.eval a b TCGen.a = (c7731 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1076 a b)) (p49971 a b)) (p51580 a b)) (p48379 a b)) (p51540 a b)) (p51539 a b)) (p62151 a b)) (p62161 a b)) (p62163 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1076 a b)) (p49971 a b)) (p52026 a b)) (p16016 a b)) (p38799 a b)) (p38800 a b)) (p39938 a b)) (p34278 a b)) rfl
theorem p62166 : (c10324 a b) = (c7731 a b) := tc_col a b rfl (p62164 a b) (p62165 a b)
theorem p62167 : (c7731 a b) = (c10324 a b) := tc_sym (p62166 a b)
theorem p62168 : (c10324 a b) = (c7731 a b) := tc_sym (p62167 a b)
theorem p62169 : (c7731 a b) = (c10324 a b) := tc_sym (p62168 a b)
theorem p62170 : (c7731 a b) * TCGen.eval a b TCGen.A = (c10325 a b) := tc_cong a b (p62169 a b) (p62163 a b) rfl
theorem p62171 : (c10325 a b) * TCGen.eval a b TCGen.a = (c7731 a b) := tc_inv a b (p62170 a b)
theorem p62172 : (c7731 a b) = (c10324 a b) := tc_sym (p62168 a b)
theorem p62173 : (c7731 a b) * TCGen.eval a b TCGen.b = (c9938 a b) := tc_cong a b (p62172 a b) (p62162 a b) rfl
theorem p62174 : (c9938 a b) * TCGen.eval a b TCGen.B = (c7731 a b) := tc_inv a b (p62173 a b)
theorem p62175 : (c10301 a b) * TCGen.eval a b TCGen.B = (c8030 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1077 a b)) (p3191 a b)) (p3189 a b)) (p9563 a b)) (p4707 a b)) (p21512 a b)) (p35160 a b)) (p35020 a b)) (p32999 a b)) (p33288 a b)) (p61852 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1077 a b)) (p3192 a b)) (p16540 a b)) (p16685 a b)) (p53530 a b)) (p39940 a b)) rfl
theorem p62176 : (c8030 a b) * TCGen.eval a b TCGen.b = (c10301 a b) := tc_inv a b (p62175 a b)
theorem p62177 : (c6747 a b) * TCGen.eval a b TCGen.B = (c10218 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1078 a b)) (p3194 a b)) (p16699 a b)) (p38981 a b)) (p51063 a b)) (p16824 a b)) (p59044 a b)) (p27234 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1078 a b)) (p16540 a b)) (p31082 a b)) (p6514 a b)) (p31104 a b)) (p16985 a b)) (p60693 a b)) (p60591 a b)) (p60626 a b)) rfl
theorem p62178 : (c6747 a b) = (c10219 a b) := tc_col_i a b (p62177 a b) (p60660 a b) rfl
theorem p62179 : (c10219 a b) = (c6747 a b) := tc_sym (p62178 a b)
theorem p62180 : (c6747 a b) = (c10219 a b) := tc_sym (p62179 a b)
theorem p62181 : (c4925 a b) = (c10220 a b) := tc_col a b (p62180 a b) (p59056 a b) (p60662 a b)
theorem p62182 : (c10220 a b) = (c4925 a b) := tc_sym (p62181 a b)
theorem p62183 : (c6747 a b) = (c10219 a b) := tc_sym (p62179 a b)
theorem p62184 : (c6747 a b) * TCGen.eval a b TCGen.B = (c10218 a b) := tc_cong a b (p62183 a b) (p60661 a b) rfl
theorem p62185 : (c10218 a b) * TCGen.eval a b TCGen.b = (c6747 a b) := tc_inv a b (p62184 a b)
theorem p62186 : (c4925 a b) = (c10220 a b) := tc_sym (p62182 a b)
theorem p62187 : (c4924 a b) = (c7550 a b) := tc_col a b (p62186 a b) (p16824 a b) (p60684 a b)
theorem p62188 : (c7550 a b) = (c4924 a b) := tc_sym (p62187 a b)
theorem p62189 : (c4924 a b) = (c7550 a b) := tc_sym (p62188 a b)
theorem p62190 : (c6746 a b) = (c7551 a b) := tc_col a b (p62189 a b) (p59044 a b) (p33342 a b)
theorem p62191 : (c7551 a b) = (c6746 a b) := tc_sym (p62190 a b)
theorem p62192 : (c4924 a b) = (c7550 a b) := tc_sym (p62188 a b)
theorem p62193 : (c4924 a b) * TCGen.eval a b TCGen.b = (c7549 a b) := tc_cong a b (p62192 a b) (p33341 a b) rfl
theorem p62194 : (c7549 a b) * TCGen.eval a b TCGen.B = (c4924 a b) := tc_inv a b (p62193 a b)
theorem p62195 : (c6746 a b) = (c7551 a b) := tc_sym (p62191 a b)
theorem p62196 : (c6745 a b) = (c7552 a b) := tc_col a b (p62195 a b) (p27233 a b) (p33344 a b)
theorem p62197 : (c7552 a b) = (c6745 a b) := tc_sym (p62196 a b)
theorem p62198 : (c6745 a b) = (c7552 a b) := tc_sym (p62197 a b)
theorem p62199 : (c9766 a b) = (c7553 a b) := tc_col a b (p62198 a b) (p59031 a b) (p33346 a b)
theorem p62200 : (c7553 a b) = (c9766 a b) := tc_sym (p62199 a b)
theorem p62201 : (c9766 a b) = (c7553 a b) := tc_sym (p62200 a b)
theorem p62202 : (c7553 a b) = (c9766 a b) := tc_sym (p62201 a b)
theorem p62203 : (c7553 a b) * TCGen.eval a b TCGen.a = (c8359 a b) := tc_cong a b (p62202 a b) (p58987 a b) rfl
theorem p62204 : (c8359 a b) * TCGen.eval a b TCGen.A = (c7553 a b) := tc_inv a b (p62203 a b)
theorem p62205 : (c7553 a b) = (c9766 a b) := tc_sym (p62201 a b)
theorem p62206 : (c7553 a b) * TCGen.eval a b TCGen.A = (c6745 a b) := tc_cong a b (p62205 a b) (p59030 a b) rfl
theorem p62207 : (c6745 a b) * TCGen.eval a b TCGen.a = (c7553 a b) := tc_inv a b (p62206 a b)
theorem p62208 : (c7553 a b) = (c9766 a b) := tc_sym (p62201 a b)
theorem p62209 : (c8727 a b) = (c9767 a b) := tc_col a b (p62208 a b) (p59197 a b) (p55842 a b)
theorem p62210 : (c9767 a b) = (c8727 a b) := tc_sym (p62209 a b)
theorem p62214 : (c8727 a b) = (c9767 a b) := tc_sym (p62210 a b)
theorem p62215 : (c8727 a b) * TCGen.eval a b TCGen.a = (c4921 a b) := tc_cong a b (p62214 a b) (p60178 a b) rfl
theorem p62216 : (c4921 a b) * TCGen.eval a b TCGen.A = (c8727 a b) := tc_inv a b (p62215 a b)
theorem p62217 : (c8727 a b) = (c9767 a b) := tc_sym (p62210 a b)
theorem p62218 : (c8728 a b) = (c9886 a b) := tc_col a b (p62217 a b) (p45912 a b) (p59063 a b)
theorem p62219 : (c9886 a b) = (c8728 a b) := tc_sym (p62218 a b)
theorem p62220 : (c8728 a b) = (c9886 a b) := tc_sym (p62219 a b)
theorem p62221 : (c10311 a b) = (c9887 a b) := tc_col a b (p62220 a b) (p61946 a b) (p57293 a b)
theorem p62222 : (c9887 a b) = (c10311 a b) := tc_sym (p62221 a b)
theorem p62223 : (c10311 a b) = (c9887 a b) := tc_sym (p62222 a b)
theorem p62224 : (c8728 a b) = (c9886 a b) := tc_sym (p62219 a b)
theorem p62225 : (c4501 a b) = (c9898 a b) := tc_col a b (p62224 a b) (p45914 a b) (p59059 a b)
theorem p62226 : (c9898 a b) = (c4501 a b) := tc_sym (p62225 a b)
theorem p62227 : (c9887 a b) = (c10311 a b) := tc_sym (p62223 a b)
theorem p62228 : (c9887 a b) * TCGen.eval a b TCGen.A = (c8728 a b) := tc_cong a b (p62227 a b) (p61947 a b) rfl
theorem p62229 : (c8728 a b) * TCGen.eval a b TCGen.a = (c9887 a b) := tc_inv a b (p62228 a b)
theorem p62230 : (c9887 a b) = (c10311 a b) := tc_sym (p62223 a b)
theorem p62231 : (c9887 a b) * TCGen.eval a b TCGen.b = (c10312 a b) := tc_cong a b (p62230 a b) (p61948 a b) rfl
theorem p62232 : (c10312 a b) * TCGen.eval a b TCGen.B = (c9887 a b) := tc_inv a b (p62231 a b)
theorem p62233 : (c9887 a b) = (c10311 a b) := tc_sym (p62223 a b)
theorem p62234 : (c9887 a b) * TCGen.eval a b TCGen.B = (c10314 a b) := tc_cong a b (p62233 a b) (p61954 a b) rfl
theorem p62235 : (c10314 a b) * TCGen.eval a b TCGen.b = (c9887 a b) := tc_inv a b (p62234 a b)
theorem p62236 : (c4501 a b) = (c9898 a b) := tc_sym (p62226 a b)
theorem p62237 : (c4501 a b) * TCGen.eval a b TCGen.A = (c9878 a b) := tc_cong a b (p62236 a b) (p57399 a b) rfl
theorem p62238 : (c9878 a b) * TCGen.eval a b TCGen.a = (c4501 a b) := tc_inv a b (p62237 a b)
theorem p62239 : (c9146 a b) * TCGen.eval a b TCGen.a = (c10307 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1079 a b)) (p16699 a b)) (p38981 a b)) (p50524 a b)) (p50519 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1079 a b)) (p38954 a b)) (p7862 a b)) (p5514 a b)) (p7849 a b)) (p27132 a b)) (p5105 a b)) (p42963 a b)) (p42943 a b)) (p46485 a b)) (p59330 a b)) (p61921 a b)) rfl
theorem p62240 : (c10307 a b) * TCGen.eval a b TCGen.A = (c9146 a b) := tc_inv a b (p62239 a b)
theorem p62241 : (c4923 a b) * TCGen.eval a b TCGen.a = (c7853 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1079 a b)) (p16699 a b)) (p38981 a b)) (p51063 a b)) (p59057 a b)) (p59056 a b)) (p16824 a b)) (p16822 a b)) (p16820 a b)) (p16819 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1079 a b)) (p16699 a b)) (p37585 a b)) (p37587 a b)) (p56171 a b)) (p56172 a b)) (p37589 a b)) rfl
theorem p62242 : (c7853 a b) * TCGen.eval a b TCGen.A = (c4923 a b) := tc_inv a b (p62241 a b)
theorem p62243 : (c9915 a b) * TCGen.eval a b TCGen.A = (c10326 a b) := rfl
theorem p62244 : (c10326 a b) * TCGen.eval a b TCGen.a = (c9915 a b) := tc_inv a b (p62243 a b)
theorem p62245 : (c10326 a b) * TCGen.eval a b TCGen.B = (c10064 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1079 a b)) (p16699 a b)) (p37585 a b)) (p37587 a b)) (p57609 a b)) (p57657 a b)) (p31504 a b)) (p23105 a b)) (p57456 a b)) (p57475 a b)) (p57477 a b)) (p62243 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1079 a b)) (p3196 a b)) (p53184 a b)) (p59513 a b)) (p58980 a b)) rfl
theorem p62246 : (c10064 a b) * TCGen.eval a b TCGen.b = (c10326 a b) := tc_inv a b (p62245 a b)
theorem p62247 : (c10276 a b) * TCGen.eval a b TCGen.A = (c10327 a b) := rfl
theorem p62248 : (c10327 a b) * TCGen.eval a b TCGen.a = (c10276 a b) := tc_inv a b (p62247 a b)
theorem p62249 : (c10276 a b) * TCGen.eval a b TCGen.a = (c10328 a b) := rfl
theorem p62250 : (c10328 a b) * TCGen.eval a b TCGen.A = (c10276 a b) := tc_inv a b (p62249 a b)
theorem p62251 : (c10328 a b) * TCGen.eval a b TCGen.b = (c10064 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1080 a b)) (p53184 a b)) (p20473 a b)) (p53177 a b)) (p56267 a b)) (p56268 a b)) (p56264 a b)) (p61709 a b)) (p62247 a b)) (p62248 a b)) (p62249 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1080 a b)) (p53184 a b)) (p59513 a b)) (p58980 a b)) (p58978 a b)) (p58977 a b)) rfl
theorem p62252 : (c10064 a b) * TCGen.eval a b TCGen.B = (c10328 a b) := tc_inv a b (p62251 a b)
theorem p62253 : (c10017 a b) * TCGen.eval a b TCGen.B = (c7726 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1080 a b)) (p53184 a b)) (p53186 a b)) (p57680 a b)) (p57676 a b)) (p38581 a b)) (p38620 a b)) (p13124 a b)) (p37715 a b)) (p23104 a b)) (p23106 a b)) (p58499 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1080 a b)) (p38964 a b)) (p5515 a b)) (p43206 a b)) (p44821 a b)) rfl
theorem p62254 : (c7726 a b) * TCGen.eval a b TCGen.b = (c10017 a b) := tc_inv a b (p62253 a b)
theorem p62255 : (c9938 a b) * TCGen.eval a b TCGen.b = (c7764 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1081 a b)) (p3199 a b)) (p53184 a b)) (p53186 a b)) (p51539 a b)) (p62151 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1081 a b)) (p13370 a b)) (p60764 a b)) (p59737 a b)) (p56269 a b)) (p60065 a b)) (p37217 a b)) rfl
theorem p62256 : (c7764 a b) * TCGen.eval a b TCGen.B = (c9938 a b) := tc_inv a b (p62255 a b)
theorem p62257 : (c7784 a b) * TCGen.eval a b TCGen.a = (c10230 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1081 a b)) (p3199 a b)) (p38964 a b)) (p5515 a b)) (p43206 a b)) (p5594 a b)) (p37276 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1081 a b)) (p20266 a b)) (p3100 a b)) (p20268 a b)) (p56150 a b)) (p7494 a b)) (p6342 a b)) (p14449 a b)) (p24653 a b)) (p60826 a b)) rfl
theorem p62258 : (c10230 a b) * TCGen.eval a b TCGen.A = (c7784 a b) := tc_inv a b (p62257 a b)
theorem p62259 : (c9529 a b) * TCGen.eval a b TCGen.a = (c10144 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1090 a b)) (p15543 a b)) (p44952 a b)) (p45060 a b)) (p61631 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1090 a b)) (p15557 a b)) (p20558 a b)) (p20244 a b)) (p34825 a b)) (p39743 a b)) (p60909 a b)) (p60144 a b)) rfl
theorem p62260 : (c10144 a b) * TCGen.eval a b TCGen.A = (c9529 a b) := tc_inv a b (p62259 a b)
theorem p62261 : (c4947 a b) * TCGen.eval a b TCGen.a = (c10056 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1090 a b)) (p15543 a b)) (p44952 a b)) (p45064 a b)) (p58981 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1090 a b)) (p3221 a b)) (p3391 a b)) (p38766 a b)) (p6698 a b)) (p6696 a b)) (p38832 a b)) (p58902 a b)) rfl
theorem p62262 : (c10056 a b) * TCGen.eval a b TCGen.A = (c4947 a b) := tc_inv a b (p62261 a b)
theorem p62263 : (c8642 a b) * TCGen.eval a b TCGen.a = (c6554 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1090 a b)) (p15543 a b)) (p6036 a b)) (p5805 a b)) (p32813 a b)) (p46419 a b)) (p45117 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1090 a b)) (p3221 a b)) (p3391 a b)) (p15243 a b)) (p20605 a b)) (p49699 a b)) (p51558 a b)) (p51556 a b)) (p57235 a b)) (p26279 a b)) rfl
theorem p62264 : (c6554 a b) * TCGen.eval a b TCGen.A = (c8642 a b) := tc_inv a b (p62263 a b)
theorem p62265 : (c8242 a b) * TCGen.eval a b TCGen.a = (c5706 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1094 a b)) (p20243 a b)) (p34755 a b)) (p34734 a b)) (p61273 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1094 a b)) (p34822 a b)) (p5145 a b)) (p842 a b)) (p20396 a b)) (p4960 a b)) (p20416 a b)) (p6414 a b)) (p6495 a b)) (p6507 a b)) (p22489 a b)) (p22817 a b)) rfl
theorem p62266 : (c8242 a b) = (c10018 a b) := tc_col_i a b (p62265 a b) (p58500 a b) rfl
theorem p62267 : (c10018 a b) = (c8242 a b) := tc_sym (p62266 a b)
theorem p62268 : (c8242 a b) = (c10018 a b) := tc_sym (p62267 a b)
theorem p62269 : (c8242 a b) * TCGen.eval a b TCGen.a = (c5706 a b) := tc_cong a b (p62268 a b) (p58501 a b) rfl
theorem p62270 : (c5706 a b) * TCGen.eval a b TCGen.A = (c8242 a b) := tc_inv a b (p62269 a b)
theorem p62271 : (c7703 a b) * TCGen.eval a b TCGen.b = (c4069 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1096 a b)) (p3240 a b)) (p3242 a b)) (p43782 a b)) (p3449 a b)) (p34630 a b)) (p38800 a b)) (p39938 a b)) (p34277 a b)) (p33900 a b)) (p33902 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1096 a b)) (p29952 a b)) (p29937 a b)) (p27613 a b)) (p27418 a b)) (p49344 a b)) rfl
theorem p62272 : (c7703 a b) = (c7680 a b) := tc_col_i a b (p62271 a b) (p51245 a b) rfl
theorem p62273 : (c7680 a b) = (c7703 a b) := tc_sym (p62272 a b)
theorem p62274 : (c7703 a b) = (c7680 a b) := tc_sym (p62273 a b)
theorem p62275 : (c7680 a b) = (c7703 a b) := tc_sym (p62274 a b)
theorem p62276 : (c7680 a b) * TCGen.eval a b TCGen.A = (c7702 a b) := tc_cong a b (p62275 a b) (p33903 a b) rfl
theorem p62277 : (c7702 a b) * TCGen.eval a b TCGen.a = (c7680 a b) := tc_inv a b (p62276 a b)
theorem p62278 : (c7680 a b) = (c7703 a b) := tc_sym (p62274 a b)
theorem p62279 : (c7680 a b) * TCGen.eval a b TCGen.B = (c7068 a b) := tc_cong a b (p62278 a b) (p34888 a b) rfl
theorem p62280 : (c7068 a b) * TCGen.eval a b TCGen.b = (c7680 a b) := tc_inv a b (p62279 a b)
theorem p62281 : (c10308 a b) * TCGen.eval a b TCGen.a = (c10329 a b) := rfl
theorem p62282 : (c10329 a b) * TCGen.eval a b TCGen.A = (c10308 a b) := tc_inv a b (p62281 a b)
theorem p62283 : (c10329 a b) * TCGen.eval a b TCGen.b = (c10330 a b) := rfl
theorem p62284 : (c10330 a b) * TCGen.eval a b TCGen.B = (c10329 a b) := tc_inv a b (p62283 a b)
theorem p62285 : (c10330 a b) * TCGen.eval a b TCGen.b = (c9268 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1097 a b)) (p3242 a b)) (p20578 a b)) (p20600 a b)) (p49699 a b)) (p61924 a b)) (p62281 a b)) (p62283 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1097 a b)) (p28012 a b)) (p51981 a b)) (p54855 a b)) (p9180 a b)) (p9178 a b)) (p61072 a b)) (p48348 a b)) (p62067 a b)) rfl
theorem p62287 : (c10329 a b) * TCGen.eval a b TCGen.B = (c9269 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1097 a b)) (p3242 a b)) (p20578 a b)) (p28125 a b)) (p49696 a b)) (p61924 a b)) (p62281 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1097 a b)) (p29987 a b)) (p29983 a b)) (p54855 a b)) (p9180 a b)) (p61066 a b)) (p48346 a b)) (p48348 a b)) (p62067 a b)) (p50462 a b)) rfl
theorem p62288 : (c9269 a b) * TCGen.eval a b TCGen.b = (c10329 a b) := tc_inv a b (p62287 a b)
theorem p62289 : (c10309 a b) * TCGen.eval a b TCGen.b = (c9202 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1098 a b)) (p20578 a b)) (p20600 a b)) (p49699 a b)) (p61924 a b)) (p61926 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1098 a b)) (p3244 a b)) (p3452 a b)) (p16018 a b)) (p52025 a b)) (p49973 a b)) (p50579 a b)) rfl
theorem p62290 : (c10309 a b) = (c10323 a b) := tc_col_i a b (p62289 a b) (p62160 a b) rfl
theorem p62291 : (c10323 a b) = (c10309 a b) := tc_sym (p62290 a b)
theorem p62292 : (c10309 a b) = (c10323 a b) := tc_sym (p62291 a b)
theorem p62293 : (c10309 a b) * TCGen.eval a b TCGen.A = (c10321 a b) := tc_cong a b (p62292 a b) (p62158 a b) rfl
theorem p62294 : (c10321 a b) * TCGen.eval a b TCGen.a = (c10309 a b) := tc_inv a b (p62293 a b)
theorem p62295 : (c10309 a b) = (c10323 a b) := tc_sym (p62291 a b)
theorem p62296 : (c10309 a b) * TCGen.eval a b TCGen.b = (c9202 a b) := tc_cong a b (p62295 a b) (p62159 a b) rfl
theorem p62297 : (c9202 a b) * TCGen.eval a b TCGen.B = (c10309 a b) := tc_inv a b (p62296 a b)
theorem p62298 : (c10241 a b) * TCGen.eval a b TCGen.a = (c10009 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1098 a b)) (p20578 a b)) (p20580 a b)) (p3240 a b)) (p28012 a b)) (p28014 a b)) (p28204 a b)) (p51533 a b)) (p51977 a b)) (p61050 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1098 a b)) (p43782 a b)) (p3448 a b)) (p3446 a b)) (p43776 a b)) (p60033 a b)) (p58461 a b)) rfl
theorem p62299 : (c10009 a b) * TCGen.eval a b TCGen.A = (c10241 a b) := tc_inv a b (p62298 a b)
theorem p62300 : (c10329 a b) * TCGen.eval a b TCGen.a = (c9390 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1099 a b)) (p3247 a b)) (p3119 a b)) (p3263 a b)) (p15511 a b)) (p44328 a b)) (p62028 a b)) (p62281 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1099 a b)) (p21173 a b)) (p42051 a b)) (p52879 a b)) (p60147 a b)) rfl
theorem p62301 : (c9390 a b) * TCGen.eval a b TCGen.A = (c10329 a b) := tc_inv a b (p62300 a b)
theorem p62302 : (c4243 a b) * TCGen.eval a b TCGen.B = (c10331 a b) := rfl
theorem p62303 : (c10331 a b) * TCGen.eval a b TCGen.b = (c4243 a b) := tc_inv a b (p62302 a b)
theorem p62304 : (c10331 a b) * TCGen.eval a b TCGen.B = (c8126 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1100 a b)) (p15511 a b)) (p40203 a b)) (p42244 a b)) (p56750 a b)) (p62302 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1100 a b)) (p3265 a b)) (p3272 a b)) (p15462 a b)) (p15458 a b)) (p15750 a b)) (p42076 a b)) rfl
theorem p62305 : (c8126 a b) * TCGen.eval a b TCGen.b = (c10331 a b) := tc_inv a b (p62304 a b)
theorem p62306 : (c10330 a b) * TCGen.eval a b TCGen.A = (c1486 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1100 a b)) (p15511 a b)) (p44328 a b)) (p62028 a b)) (p61925 a b)) (p61924 a b)) (p62281 a b)) (p62283 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1100 a b)) (p15511 a b)) (p40203 a b)) (p40201 a b)) (p60259 a b)) (p60258 a b)) (p40199 a b)) (p52096 a b)) (p60545 a b)) rfl
theorem p62307 : (c10330 a b) = (c8290 a b) := tc_col_i a b (p62306 a b) (p60544 a b) rfl
theorem p62308 : (c8290 a b) = (c10330 a b) := tc_sym (p62307 a b)
theorem p62309 : (c10330 a b) = (c8290 a b) := tc_sym (p62308 a b)
theorem p62310 : (c8290 a b) = (c10330 a b) := tc_sym (p62309 a b)
theorem p62311 : (c8290 a b) * TCGen.eval a b TCGen.b = (c9268 a b) := tc_cong a b (p62310 a b) (p62285 a b) rfl
theorem p62312 : (c9268 a b) * TCGen.eval a b TCGen.B = (c8290 a b) := tc_inv a b (p62311 a b)
theorem p62313 : (c8290 a b) = (c10330 a b) := tc_sym (p62309 a b)
theorem p62314 : (c8290 a b) * TCGen.eval a b TCGen.B = (c10329 a b) := tc_cong a b (p62313 a b) (p62284 a b) rfl
theorem p62315 : (c10329 a b) * TCGen.eval a b TCGen.b = (c8290 a b) := tc_inv a b (p62314 a b)
theorem p62316 : (c5915 a b) * TCGen.eval a b TCGen.b = (c9228 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1100 a b)) (p15511 a b)) (p15513 a b)) (p42130 a b)) (p21215 a b)) (p38459 a b)) (p59299 a b)) (p59963 a b)) (p23717 a b)) (p23715 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1100 a b)) (p3265 a b)) (p35994 a b)) (p36065 a b)) (p36121 a b)) (p48406 a b)) (p51211 a b)) rfl
theorem p62317 : (c5915 a b) = (c9236 a b) := tc_col_i a b (p62316 a b) (p50172 a b) rfl
theorem p62318 : (c9236 a b) = (c5915 a b) := tc_sym (p62317 a b)
theorem p62319 : (c5915 a b) = (c9236 a b) := tc_sym (p62318 a b)
theorem p62320 : (c5915 a b) * TCGen.eval a b TCGen.a = (c9235 a b) := tc_cong a b (p62319 a b) (p50170 a b) rfl
theorem p62321 : (c9235 a b) * TCGen.eval a b TCGen.A = (c5915 a b) := tc_inv a b (p62320 a b)
theorem p62322 : (c5915 a b) = (c9236 a b) := tc_sym (p62318 a b)
theorem p62323 : (c5915 a b) * TCGen.eval a b TCGen.b = (c9228 a b) := tc_cong a b (p62322 a b) (p50171 a b) rfl
theorem p62324 : (c9228 a b) * TCGen.eval a b TCGen.B = (c5915 a b) := tc_inv a b (p62323 a b)
theorem p62325 : (c10139 a b) * TCGen.eval a b TCGen.a = (c10321 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1102 a b)) (p8351 a b)) (p18356 a b)) (p18358 a b)) (p10564 a b)) (p47842 a b)) (p43028 a b)) (p48858 a b)) (p60059 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1102 a b)) (p3271 a b)) (p3266 a b)) (p15721 a b)) (p40071 a b)) (p49952 a b)) (p62297 a b)) (p62293 a b)) rfl
theorem p62326 : (c10139 a b) = (c10322 a b) := tc_col_i a b (p62325 a b) (p62155 a b) rfl
theorem p62327 : (c10322 a b) = (c10139 a b) := tc_sym (p62326 a b)
theorem p62328 : (c10139 a b) = (c10322 a b) := tc_sym (p62327 a b)
theorem p62329 : (c10139 a b) * TCGen.eval a b TCGen.a = (c10321 a b) := tc_cong a b (p62328 a b) (p62156 a b) rfl
theorem p62330 : (c10321 a b) * TCGen.eval a b TCGen.A = (c10139 a b) := tc_inv a b (p62329 a b)
theorem p62331 : (c10236 a b) * TCGen.eval a b TCGen.b = (c7069 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1114 a b)) (p3301 a b)) (p41098 a b)) (p21147 a b)) (p40524 a b)) (p40523 a b)) (p56299 a b)) (p56369 a b)) (p58751 a b)) (p58750 a b)) (p60879 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1114 a b)) (p3301 a b)) (p21153 a b)) (p41094 a b)) (p28213 a b)) (p28212 a b)) rfl
theorem p62332 : (c7069 a b) * TCGen.eval a b TCGen.B = (c10236 a b) := tc_inv a b (p62331 a b)
theorem p62333 : (c1843 a b) * TCGen.eval a b TCGen.B = (c6081 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1114 a b)) (p3301 a b)) (p41098 a b)) (p20199 a b)) (p22936 a b)) (p22937 a b)) (p56114 a b)) (p54214 a b)) (p27239 a b)) (p27238 a b)) (p5733 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1114 a b)) (p3301 a b)) (p3303 a b)) (p34778 a b)) (p41074 a b)) (p41073 a b)) rfl
theorem p62334 : (c1843 a b) = (c6127 a b) := tc_col_i a b (p62333 a b) (p24428 a b) rfl
theorem p62335 : (c6127 a b) = (c1843 a b) := tc_sym (p62334 a b)
theorem p62336 : (c1843 a b) = (c6127 a b) := tc_sym (p62335 a b)
theorem p62337 : (c1844 a b) = (c6128 a b) := tc_col a b (p62336 a b) (p5735 a b) (p24430 a b)
theorem p62338 : (c6128 a b) = (c1844 a b) := tc_sym (p62337 a b)
theorem p62342 : (c1843 a b) = (c6127 a b) := tc_sym (p62335 a b)
theorem p62343 : (c1843 a b) * TCGen.eval a b TCGen.B = (c6081 a b) := tc_cong a b (p62342 a b) (p24429 a b) rfl
theorem p62344 : (c6081 a b) * TCGen.eval a b TCGen.b = (c1843 a b) := tc_inv a b (p62343 a b)
theorem p62345 : (c1844 a b) = (c6128 a b) := tc_sym (p62338 a b)
theorem p62346 : (c6748 a b) = (c6129 a b) := tc_col a b (p62345 a b) (p31642 a b) (p24432 a b)
theorem p62347 : (c6129 a b) = (c6748 a b) := tc_sym (p62346 a b)
theorem p62348 : (c6748 a b) = (c6129 a b) := tc_sym (p62347 a b)
theorem p62349 : (c1842 a b) * TCGen.eval a b TCGen.A = (c6129 a b) := tc_cong a b rfl (p27239 a b) (p62348 a b)
theorem p62350 : (c6129 a b) * TCGen.eval a b TCGen.a = (c1842 a b) := tc_inv a b (p62349 a b)
theorem p62351 : (c1842 a b) * TCGen.eval a b TCGen.A = (c6129 a b) := tc_inv a b (p62350 a b)
theorem p62352 : (c6129 a b) = (c6748 a b) := tc_sym (p62348 a b)
theorem p62353 : (c6129 a b) * TCGen.eval a b TCGen.A = (c1844 a b) := tc_cong a b (p62352 a b) (p31643 a b) rfl
theorem p62354 : (c1844 a b) * TCGen.eval a b TCGen.a = (c6129 a b) := tc_inv a b (p62353 a b)
theorem p62355 : (c6129 a b) = (c6748 a b) := tc_sym (p62348 a b)
theorem p62356 : (c6129 a b) * TCGen.eval a b TCGen.B = (c6747 a b) := tc_cong a b (p62355 a b) (p27237 a b) rfl
theorem p62357 : (c6747 a b) * TCGen.eval a b TCGen.b = (c6129 a b) := tc_inv a b (p62356 a b)
theorem p62358 : (c7369 a b) * TCGen.eval a b TCGen.b = (c10307 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1114 a b)) (p3301 a b)) (p3303 a b)) (p34778 a b)) (p62344 a b)) (p5735 a b)) (p5737 a b)) (p32497 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1114 a b)) (p41130 a b)) (p7083 a b)) (p7186 a b)) (p48665 a b)) (p42454 a b)) (p49700 a b)) (p59330 a b)) (p61921 a b)) rfl
theorem p62359 : (c10307 a b) * TCGen.eval a b TCGen.B = (c7369 a b) := tc_inv a b (p62358 a b)
theorem p62360 : (c9609 a b) * TCGen.eval a b TCGen.a = (c10332 a b) := rfl
theorem p62362 : (c10332 a b) * TCGen.eval a b TCGen.b = (c10333 a b) := rfl
theorem p62364 : (c10333 a b) * TCGen.eval a b TCGen.A = (c10334 a b) := rfl
theorem p62366 : (c10334 a b) * TCGen.eval a b TCGen.B = (c10335 a b) := rfl
theorem p62368 : (c10335 a b) * TCGen.eval a b TCGen.a = (c10336 a b) := rfl
theorem p62370 : (c10336 a b) * TCGen.eval a b TCGen.b = (c10337 a b) := rfl
theorem p62372 : (c10337 a b) * TCGen.eval a b TCGen.A = (c10317 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1114 a b)) (p3301 a b)) (p3303 a b)) (p34778 a b)) (p53743 a b)) (p62360 a b)) (p62362 a b)) (p62364 a b)) (p62366 a b)) (p62368 a b)) (p62370 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1114 a b)) (p21164 a b)) (p34062 a b)) (p34086 a b)) (p61965 a b)) (p61969 a b)) rfl
theorem p62374 : (c8709 a b) * TCGen.eval a b TCGen.b = (c6081 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1115 a b)) (p41098 a b)) (p21147 a b)) (p56299 a b)) (p53315 a b)) (p54795 a b)) (p23230 a b)) (p54788 a b)) (p14642 a b)) (p54735 a b)) (p9059 a b)) (p9061 a b)) (p43330 a b)) (p45783 a b)) (path_step a b (path_step a b (path_nil a b (c1115 a b)) (p3303 a b)) (p34778 a b)) rfl
theorem p62375 : (c8709 a b) = (c9609 a b) := tc_col_i a b (p62374 a b) (p53743 a b) rfl
theorem p62376 : (c9609 a b) = (c8709 a b) := tc_sym (p62375 a b)
theorem p62377 : (c8709 a b) = (c9609 a b) := tc_sym (p62376 a b)
theorem p62378 : (c6881 a b) = (c10332 a b) := tc_col a b (p62377 a b) (p45785 a b) (p62360 a b)
theorem p62379 : (c10332 a b) = (c6881 a b) := tc_sym (p62378 a b)
theorem p62380 : (c8709 a b) = (c9609 a b) := tc_sym (p62376 a b)
theorem p62381 : (c8399 a b) = (c9608 a b) := tc_col a b (p62380 a b) (p45784 a b) (p53741 a b)
theorem p62382 : (c9608 a b) = (c8399 a b) := tc_sym (p62381 a b)
theorem p62383 : (c8709 a b) = (c9609 a b) := tc_sym (p62376 a b)
theorem p62384 : (c8709 a b) * TCGen.eval a b TCGen.b = (c6081 a b) := tc_cong a b (p62383 a b) (p53742 a b) rfl
theorem p62385 : (c6081 a b) * TCGen.eval a b TCGen.B = (c8709 a b) := tc_inv a b (p62384 a b)
theorem p62386 : (c6881 a b) = (c10332 a b) := tc_sym (p62379 a b)
theorem p62387 : (c5643 a b) = (c10333 a b) := tc_col a b (p62386 a b) (p41304 a b) (p62362 a b)
theorem p62388 : (c10333 a b) = (c5643 a b) := tc_sym (p62387 a b)
theorem p62389 : (c8399 a b) = (c9608 a b) := tc_sym (p62382 a b)
theorem p62390 : (c8400 a b) = (c9607 a b) := tc_col a b (p62389 a b) (p43331 a b) (p53739 a b)
theorem p62391 : (c9607 a b) = (c8400 a b) := tc_sym (p62390 a b)
theorem p62392 : (c5643 a b) = (c10333 a b) := tc_sym (p62388 a b)
theorem p62393 : (c2017 a b) = (c10334 a b) := tc_col a b (p62392 a b) (p42262 a b) (p62364 a b)
theorem p62394 : (c10334 a b) = (c2017 a b) := tc_sym (p62393 a b)
theorem p62395 : (c8400 a b) = (c9607 a b) := tc_sym (p62391 a b)
theorem p62396 : (c8400 a b) * TCGen.eval a b TCGen.a = (c9606 a b) := tc_cong a b (p62395 a b) (p53737 a b) rfl
theorem p62397 : (c9606 a b) * TCGen.eval a b TCGen.A = (c8400 a b) := tc_inv a b (p62396 a b)
theorem p62398 : (c8400 a b) = (c9607 a b) := tc_sym (p62391 a b)
theorem p62399 : (c8400 a b) * TCGen.eval a b TCGen.A = (c6183 a b) := tc_cong a b (p62398 a b) (p57315 a b) rfl
theorem p62400 : (c6183 a b) * TCGen.eval a b TCGen.a = (c8400 a b) := tc_inv a b (p62399 a b)
theorem p62401 : (c2017 a b) = (c10334 a b) := tc_sym (p62394 a b)
theorem p62402 : (c2016 a b) = (c10335 a b) := tc_col a b (p62401 a b) (p6361 a b) (p62366 a b)
theorem p62403 : (c10335 a b) = (c2016 a b) := tc_sym (p62402 a b)
theorem p62404 : (c2016 a b) = (c10335 a b) := tc_sym (p62403 a b)
theorem p62405 : (c2010 a b) = (c10336 a b) := tc_col a b (p62404 a b) (p11985 a b) (p62368 a b)
theorem p62406 : (c10336 a b) = (c2010 a b) := tc_sym (p62405 a b)
theorem p62407 : (c2010 a b) = (c10336 a b) := tc_sym (p62406 a b)
theorem p62408 : (c6195 a b) = (c10337 a b) := tc_col a b (p62407 a b) (p24619 a b) (p62370 a b)
theorem p62409 : (c10337 a b) = (c6195 a b) := tc_sym (p62408 a b)
theorem p62410 : (c6195 a b) = (c10337 a b) := tc_sym (p62409 a b)
theorem p62411 : (c9652 a b) = (c10317 a b) := tc_col a b (p62410 a b) (p54252 a b) (p62372 a b)
theorem p62412 : (c10317 a b) = (c9652 a b) := tc_sym (p62411 a b)
theorem p62413 : (c9652 a b) = (c10317 a b) := tc_sym (p62412 a b)
theorem p62414 : (c9652 a b) * TCGen.eval a b TCGen.b = (c10239 a b) := tc_cong a b (p62413 a b) (p61967 a b) rfl
theorem p62415 : (c10239 a b) * TCGen.eval a b TCGen.B = (c9652 a b) := tc_inv a b (p62414 a b)
theorem p62416 : (c9652 a b) = (c10317 a b) := tc_sym (p62412 a b)
theorem p62417 : (c10235 a b) = (c10316 a b) := tc_col a b (p62416 a b) (p60869 a b) (p61968 a b)
theorem p62418 : (c10316 a b) = (c10235 a b) := tc_sym (p62417 a b)
theorem p62419 : (c10235 a b) = (c10316 a b) := tc_sym (p62418 a b)
theorem p62420 : (c10235 a b) * TCGen.eval a b TCGen.a = (c6551 a b) := tc_cong a b (p62419 a b) (p61964 a b) rfl
theorem p62421 : (c6551 a b) * TCGen.eval a b TCGen.A = (c10235 a b) := tc_inv a b (p62420 a b)
theorem p62422 : (c10235 a b) = (c10316 a b) := tc_sym (p62418 a b)
theorem p62423 : (c10235 a b) * TCGen.eval a b TCGen.B = (c10315 a b) := tc_cong a b (p62422 a b) (p61963 a b) rfl
theorem p62424 : (c10315 a b) * TCGen.eval a b TCGen.b = (c10235 a b) := tc_inv a b (p62423 a b)
theorem p62425 : (c9816 a b) * TCGen.eval a b TCGen.b = (c8709 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1115 a b)) (p41098 a b)) (p21147 a b)) (p20201 a b)) (p20196 a b)) (p56114 a b)) (p5906 a b)) (p5729 a b)) (p5731 a b)) (p5733 a b)) (p56361 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1115 a b)) (p21153 a b)) (p15770 a b)) (p3306 a b)) (p34778 a b)) (p62385 a b)) rfl
theorem p62426 : (c9816 a b) = (c9561 a b) := tc_col_i a b (p62425 a b) (p53229 a b) rfl
theorem p62427 : (c9561 a b) = (c9816 a b) := tc_sym (p62426 a b)
theorem p62428 : (c9816 a b) = (c9561 a b) := tc_sym (p62427 a b)
theorem p62429 : (c9561 a b) = (c9816 a b) := tc_sym (p62428 a b)
theorem p62430 : (c9561 a b) * TCGen.eval a b TCGen.a = (c9817 a b) := tc_cong a b (p62429 a b) (p56363 a b) rfl
theorem p62431 : (c9817 a b) * TCGen.eval a b TCGen.A = (c9561 a b) := tc_inv a b (p62430 a b)
theorem p62432 : (c9561 a b) = (c9816 a b) := tc_sym (p62428 a b)
theorem p62433 : (c9561 a b) * TCGen.eval a b TCGen.B = (c1843 a b) := tc_cong a b (p62432 a b) (p56362 a b) rfl
theorem p62434 : (c1843 a b) * TCGen.eval a b TCGen.b = (c9561 a b) := tc_inv a b (p62433 a b)
theorem p62435 : (c10062 a b) * TCGen.eval a b TCGen.B = (c7069 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1115 a b)) (p41098 a b)) (p20199 a b)) (p20197 a b)) (p20200 a b)) (p56299 a b)) (p53315 a b)) (p56374 a b)) (p56372 a b)) (p60879 a b)) (p60877 a b)) (p58925 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1115 a b)) (p3303 a b)) (p3305 a b)) (p15769 a b)) (p41094 a b)) rfl
theorem p62436 : (c7069 a b) * TCGen.eval a b TCGen.b = (c10062 a b) := tc_inv a b (p62435 a b)
theorem p62437 : (c8068 a b) * TCGen.eval a b TCGen.A = (c9059 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1116 a b)) (p41038 a b)) (p6635 a b)) (p40036 a b)) (p7266 a b)) (p40120 a b)) (p40810 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1116 a b)) (p3304 a b)) (p41098 a b)) (p20199 a b)) (p22936 a b)) (p49010 a b)) (p11517 a b)) (p30706 a b)) (p43688 a b)) (p48388 a b)) rfl
theorem p62438 : (c9059 a b) * TCGen.eval a b TCGen.a = (c8068 a b) := tc_inv a b (p62437 a b)
theorem p62439 : (c8520 a b) * TCGen.eval a b TCGen.a = (c7871 a b) := tc_ded a b [TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_nil a b (c1117 a b)) (p3307 a b)) (p44240 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1117 a b)) (p15769 a b)) (p41094 a b)) (p62436 a b)) (p58923 a b)) (p37692 a b)) rfl
theorem p62440 : (c7871 a b) * TCGen.eval a b TCGen.A = (c8520 a b) := tc_inv a b (p62439 a b)
theorem p62441 : (c6025 a b) * TCGen.eval a b TCGen.a = (c7554 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1117 a b)) (p3307 a b)) (p3309 a b)) (p16025 a b)) (p34686 a b)) (p24158 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1117 a b)) (p15769 a b)) (p41094 a b)) (p28213 a b)) (p61031 a b)) (p55756 a b)) (p55606 a b)) (p8105 a b)) (p48386 a b)) (p31918 a b)) (p55770 a b)) rfl
theorem p62442 : (c7554 a b) * TCGen.eval a b TCGen.A = (c6025 a b) := tc_inv a b (p62441 a b)
theorem p62443 : (c8196 a b) * TCGen.eval a b TCGen.B = (c9239 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1119 a b)) (p16025 a b)) (p34683 a b)) (p13314 a b)) (p21528 a b)) (p55362 a b)) (p55364 a b)) (p54233 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1119 a b)) (p3311 a b)) (p3414 a b)) (p10309 a b)) (p10518 a b)) (p10516 a b)) (p15597 a b)) (p46067 a b)) (p50184 a b)) rfl
theorem p62444 : (c9239 a b) * TCGen.eval a b TCGen.b = (c8196 a b) := tc_inv a b (p62443 a b)
theorem p62445 : (c1379 a b) * TCGen.eval a b TCGen.b = (c10325 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1120 a b)) (p15847 a b)) (p8547 a b)) (p10126 a b)) (p10233 a b)) (p9938 a b)) (p4125 a b)) (p4127 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1120 a b)) (p3312 a b)) (p15763 a b)) (p15814 a b)) (p38793 a b)) (p38756 a b)) (p34276 a b)) (p34278 a b)) (p62170 a b)) rfl
theorem p62446 : (c10325 a b) * TCGen.eval a b TCGen.B = (c1379 a b) := tc_inv a b (p62445 a b)
theorem p62447 : (c7740 a b) * TCGen.eval a b TCGen.a = (c7731 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1120 a b)) (p15847 a b)) (p8547 a b)) (p8549 a b)) (p8534 a b)) (p9938 a b)) (p4125 a b)) (p13745 a b)) (p42902 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1120 a b)) (p15827 a b)) (p15818 a b)) (p15814 a b)) (p38793 a b)) (p16013 a b)) (p39938 a b)) (p34278 a b)) rfl
theorem p62448 : (c7740 a b) = (c10325 a b) := tc_col_i a b (p62447 a b) (p62170 a b) rfl
theorem p62449 : (c10325 a b) = (c7740 a b) := tc_sym (p62448 a b)
theorem p62450 : (c7740 a b) = (c10325 a b) := tc_sym (p62449 a b)
theorem p62451 : (c7740 a b) * TCGen.eval a b TCGen.a = (c7731 a b) := tc_cong a b (p62450 a b) (p62171 a b) rfl
theorem p62452 : (c7731 a b) * TCGen.eval a b TCGen.A = (c7740 a b) := tc_inv a b (p62451 a b)
theorem p62453 : (c7740 a b) = (c10325 a b) := tc_sym (p62449 a b)
theorem p62454 : (c7740 a b) * TCGen.eval a b TCGen.B = (c1379 a b) := tc_cong a b (p62453 a b) (p62446 a b) rfl
theorem p62455 : (c1379 a b) * TCGen.eval a b TCGen.b = (c7740 a b) := tc_inv a b (p62454 a b)
theorem p62456 : (c8270 a b) * TCGen.eval a b TCGen.a = (c9561 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1127 a b)) (p41091 a b)) (p55756 a b)) (p31915 a b)) (p59284 a b)) (p16169 a b)) (p60979 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1127 a b)) (p15770 a b)) (p3306 a b)) (p34778 a b)) (p62385 a b)) (p53229 a b)) rfl
theorem p62457 : (c8270 a b) = (c9560 a b) := tc_col_i a b (p62456 a b) (p53227 a b) rfl
theorem p62458 : (c9560 a b) = (c8270 a b) := tc_sym (p62457 a b)
theorem p62459 : (c8270 a b) = (c9560 a b) := tc_sym (p62458 a b)
theorem p62460 : (c8270 a b) * TCGen.eval a b TCGen.a = (c9561 a b) := tc_cong a b (p62459 a b) (p53226 a b) rfl
theorem p62461 : (c9561 a b) * TCGen.eval a b TCGen.A = (c8270 a b) := tc_inv a b (p62460 a b)
theorem p62462 : (c8270 a b) = (c9560 a b) := tc_sym (p62458 a b)
theorem p62463 : (c4692 a b) = (c9559 a b) := tc_col a b (p62462 a b) (p60980 a b) (p53225 a b)
theorem p62464 : (c9559 a b) = (c4692 a b) := tc_sym (p62463 a b)
theorem p62465 : (c4692 a b) = (c9559 a b) := tc_sym (p62464 a b)
theorem p62466 : (c4693 a b) = (c9558 a b) := tc_col a b (p62465 a b) (p16171 a b) (p53223 a b)
theorem p62467 : (c9558 a b) = (c4693 a b) := tc_sym (p62466 a b)
theorem p62468 : (c4693 a b) = (c9558 a b) := tc_sym (p62467 a b)
theorem p62469 : (c7008 a b) = (c9557 a b) := tc_col a b (p62468 a b) (p60986 a b) (p53221 a b)
theorem p62470 : (c9557 a b) = (c7008 a b) := tc_sym (p62469 a b)
theorem p62471 : (c7008 a b) = (c9557 a b) := tc_sym (p62470 a b)
theorem p62472 : (c7008 a b) * TCGen.eval a b TCGen.A = (c7738 a b) := tc_cong a b (p62471 a b) (p53219 a b) rfl
theorem p62473 : (c7738 a b) * TCGen.eval a b TCGen.a = (c7008 a b) := tc_inv a b (p62472 a b)
theorem p62474 : (c10086 a b) * TCGen.eval a b TCGen.B = (c8270 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1127 a b)) (p41091 a b)) (p35490 a b)) (p38575 a b)) (p59284 a b)) (p59277 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1127 a b)) (p21154 a b)) (p3303 a b)) (p34778 a b)) (p62344 a b)) (p62434 a b)) (p62461 a b)) rfl
theorem p62475 : (c8270 a b) * TCGen.eval a b TCGen.b = (c10086 a b) := tc_inv a b (p62474 a b)
theorem p62476 : (c10084 a b) * TCGen.eval a b TCGen.b = (c7977 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1131 a b)) (p15327 a b)) (p16019 a b)) (p37334 a b)) (p37336 a b)) (p59270 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1131 a b)) (p15817 a b)) (p15828 a b)) (p3414 a b)) (p10309 a b)) (p10355 a b)) (p39720 a b)) rfl
theorem p62477 : (c10084 a b) = (c8384 a b) := tc_col_i a b (p62476 a b) (p43023 a b) rfl
theorem p62478 : (c8384 a b) = (c10084 a b) := tc_sym (p62477 a b)
theorem p62479 : (c10084 a b) = (c8384 a b) := tc_sym (p62478 a b)
theorem p62480 : (c8384 a b) = (c10084 a b) := tc_sym (p62479 a b)
theorem p62481 : (c8384 a b) * TCGen.eval a b TCGen.a = (c10085 a b) := tc_cong a b (p62480 a b) (p59272 a b) rfl
theorem p62482 : (c10085 a b) * TCGen.eval a b TCGen.A = (c8384 a b) := tc_inv a b (p62481 a b)
theorem p62483 : (c8384 a b) = (c10084 a b) := tc_sym (p62479 a b)
theorem p62484 : (c8384 a b) * TCGen.eval a b TCGen.B = (c7793 a b) := tc_cong a b (p62483 a b) (p59271 a b) rfl
theorem p62485 : (c7793 a b) * TCGen.eval a b TCGen.b = (c8384 a b) := tc_inv a b (p62484 a b)
theorem p62486 : (c10320 a b) * TCGen.eval a b TCGen.a = (c10170 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1133 a b)) (p41286 a b)) (p17600 a b)) (p5917 a b)) (p5915 a b)) (p5727 a b)) (p20163 a b)) (p31492 a b)) (p31140 a b)) (p16707 a b)) (p51094 a b)) (p31164 a b)) (p62150 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1133 a b)) (p3356 a b)) (p42115 a b)) (p60714 a b)) rfl
theorem p62487 : (c10320 a b) = (c10204 a b) := tc_col_i a b (p62486 a b) (p60649 a b) rfl
theorem p62488 : (c10204 a b) = (c10320 a b) := tc_sym (p62487 a b)
theorem p62489 : (c10320 a b) = (c10204 a b) := tc_sym (p62488 a b)
theorem p62490 : (c10204 a b) = (c10320 a b) := tc_sym (p62489 a b)
theorem p62491 : (c10204 a b) * TCGen.eval a b TCGen.A = (c8416 a b) := tc_cong a b (p62490 a b) (p62148 a b) rfl
theorem p62492 : (c8416 a b) * TCGen.eval a b TCGen.a = (c10204 a b) := tc_inv a b (p62491 a b)
theorem p62493 : (c10204 a b) = (c10320 a b) := tc_sym (p62489 a b)
theorem p62494 : (c10204 a b) * TCGen.eval a b TCGen.b = (c7168 a b) := tc_cong a b (p62493 a b) (p62149 a b) rfl
theorem p62495 : (c7168 a b) * TCGen.eval a b TCGen.B = (c10204 a b) := tc_inv a b (p62494 a b)
theorem p62496 : (c9519 a b) * TCGen.eval a b TCGen.B = (c8314 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1133 a b)) (p41286 a b)) (p42855 a b)) (p61652 a b)) (p41233 a b)) (p10455 a b)) (p10457 a b)) (p61576 a b)) (p61581 a b)) (p59804 a b)) (p58083 a b)) (p52894 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1133 a b)) (p3356 a b)) (p17636 a b)) (p53541 a b)) (p47167 a b)) rfl
theorem p62497 : (c8314 a b) * TCGen.eval a b TCGen.b = (c9519 a b) := tc_inv a b (p62496 a b)
theorem p62498 : (c8643 a b) * TCGen.eval a b TCGen.a = (c10338 a b) := rfl
theorem p62499 : (c10338 a b) * TCGen.eval a b TCGen.A = (c8643 a b) := tc_inv a b (p62498 a b)
theorem p62500 : (c10338 a b) * TCGen.eval a b TCGen.a = (c8314 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1134 a b)) (p3358 a b)) (p41934 a b)) (p53539 a b)) (p53541 a b)) (p47164 a b)) (p62498 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1134 a b)) (p42115 a b)) (p60714 a b)) (p60649 a b)) (p62491 a b)) (p43375 a b)) (p43439 a b)) (p8328 a b)) (p52117 a b)) (p42498 a b)) rfl
theorem p62502 : (c10338 a b) * TCGen.eval a b TCGen.B = (c8126 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1135 a b)) (p41934 a b)) (p53539 a b)) (p53541 a b)) (p47164 a b)) (p62498 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1135 a b)) (p41913 a b)) (p41793 a b)) (p57498 a b)) (p43407 a b)) (p48325 a b)) (p42076 a b)) rfl
theorem p62503 : (c10338 a b) = (c10331 a b) := tc_col_i a b (p62502 a b) (p62305 a b) rfl
theorem p62504 : (c10331 a b) = (c10338 a b) := tc_sym (p62503 a b)
theorem p62505 : (c10338 a b) = (c10331 a b) := tc_sym (p62504 a b)
theorem p62506 : (c10331 a b) = (c10338 a b) := tc_sym (p62505 a b)
theorem p62507 : (c10331 a b) * TCGen.eval a b TCGen.a = (c8314 a b) := tc_cong a b (p62506 a b) (p62500 a b) rfl
theorem p62508 : (c8314 a b) * TCGen.eval a b TCGen.A = (c10331 a b) := tc_inv a b (p62507 a b)
theorem p62509 : (c10331 a b) = (c10338 a b) := tc_sym (p62505 a b)
theorem p62510 : (c10331 a b) * TCGen.eval a b TCGen.A = (c8643 a b) := tc_cong a b (p62509 a b) (p62499 a b) rfl
theorem p62511 : (c8643 a b) * TCGen.eval a b TCGen.a = (c10331 a b) := tc_inv a b (p62510 a b)
theorem p62512 : (c6796 a b) * TCGen.eval a b TCGen.a = (c4054 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1135 a b)) (p41934 a b)) (p58258 a b)) (p57945 a b)) (p32193 a b)) (p57860 a b)) (p20682 a b)) (p57820 a b)) (p58114 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1135 a b)) (p41913 a b)) (p41793 a b)) (p57505 a b)) (p59199 a b)) (p44031 a b)) (p61798 a b)) (p23267 a b)) rfl
theorem p62513 : (c4054 a b) * TCGen.eval a b TCGen.A = (c6796 a b) := tc_inv a b (p62512 a b)
theorem p62514 : (c9978 a b) * TCGen.eval a b TCGen.A = (c10032 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1135 a b)) (p41934 a b)) (p58258 a b)) (p59511 a b)) (p45690 a b)) (p41594 a b)) (p41415 a b)) (p41474 a b)) (p41661 a b)) (p60274 a b)) (p60276 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1135 a b)) (p41913 a b)) (p16069 a b)) (p41957 a b)) (p41953 a b)) (p58729 a b)) rfl
theorem p62515 : (c10032 a b) * TCGen.eval a b TCGen.a = (c9978 a b) := tc_inv a b (p62514 a b)
theorem p62516 : (c10158 a b) * TCGen.eval a b TCGen.a = (c10339 a b) := rfl
theorem p62517 : (c10339 a b) * TCGen.eval a b TCGen.A = (c10158 a b) := tc_inv a b (p62516 a b)
theorem p62518 : (c10339 a b) * TCGen.eval a b TCGen.b = (c10340 a b) := rfl
theorem p62520 : (c10340 a b) * TCGen.eval a b TCGen.b = (c10341 a b) := rfl
theorem p62522 : (c10341 a b) * TCGen.eval a b TCGen.a = (c10113 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1137 a b)) (p41892 a b)) (p21749 a b)) (p21751 a b)) (p38000 a b)) (p60149 a b)) (p62516 a b)) (p62518 a b)) (p62520 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1137 a b)) (p51942 a b)) (p37317 a b)) (p9476 a b)) (p29177 a b)) (p44306 a b)) (p49992 a b)) (p60593 a b)) rfl
theorem p62523 : (c10113 a b) * TCGen.eval a b TCGen.A = (c10341 a b) := tc_inv a b (p62522 a b)
theorem p62524 : (c10339 a b) * TCGen.eval a b TCGen.B = (c10342 a b) := rfl
theorem p62525 : (c10342 a b) * TCGen.eval a b TCGen.b = (c10339 a b) := tc_inv a b (p62524 a b)
theorem p62526 : (c10342 a b) * TCGen.eval a b TCGen.B = (c10341 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1137 a b)) (p41892 a b)) (p21749 a b)) (p39447 a b)) (p26028 a b)) (p60149 a b)) (p62516 a b)) (p62524 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1137 a b)) (p3364 a b)) (p42773 a b)) (p9476 a b)) (p29177 a b)) (p37206 a b)) (p44312 a b)) (p60593 a b)) (p62523 a b)) rfl
theorem p62527 : (c10341 a b) * TCGen.eval a b TCGen.b = (c10342 a b) := tc_inv a b (p62526 a b)
theorem p62528 : (c7731 a b) * TCGen.eval a b TCGen.B = (c7889 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1137 a b)) (p41892 a b)) (p21748 a b)) (p29855 a b)) (p9299 a b)) (p9297 a b)) (p29648 a b)) (p11893 a b)) (p4132 a b)) (p4130 a b)) (p62455 a b)) (p62451 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1137 a b)) (p3364 a b)) (p44180 a b)) (p52867 a b)) (p37745 a b)) rfl
theorem p62529 : (c7889 a b) * TCGen.eval a b TCGen.b = (c7731 a b) := tc_inv a b (p62528 a b)
theorem p62530 : (c9481 a b) * TCGen.eval a b TCGen.a = (c10222 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1138 a b)) (p3366 a b)) (p15950 a b)) (p34555 a b)) (p52867 a b)) (p52863 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1138 a b)) (p42773 a b)) (p9476 a b)) (p29177 a b)) (p13292 a b)) (p37212 a b)) (p56272 a b)) (p60065 a b)) (p37217 a b)) (p37742 a b)) (p60697 a b)) rfl
theorem p62531 : (c10222 a b) * TCGen.eval a b TCGen.A = (c9481 a b) := tc_inv a b (p62530 a b)
theorem p62532 : (c10146 a b) * TCGen.eval a b TCGen.a = (c10178 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1138 a b)) (p3366 a b)) (p15950 a b)) (p59382 a b)) (p59378 a b)) (p42608 a b)) (p7600 a b)) (p7602 a b)) (p59170 a b)) (p61194 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1138 a b)) (p3365 a b)) (p51942 a b)) (p60635 a b)) (p37323 a b)) (p37378 a b)) (p60266 a b)) rfl
theorem p62533 : (c10146 a b) = (c10191 a b) := tc_col_i a b (p62532 a b) (p60336 a b) rfl
theorem p62534 : (c10191 a b) = (c10146 a b) := tc_sym (p62533 a b)
theorem p62535 : (c10146 a b) = (c10191 a b) := tc_sym (p62534 a b)
theorem p62536 : (c10146 a b) * TCGen.eval a b TCGen.a = (c10178 a b) := tc_cong a b (p62535 a b) (p60337 a b) rfl
theorem p62537 : (c10178 a b) * TCGen.eval a b TCGen.A = (c10146 a b) := tc_inv a b (p62536 a b)
theorem p62538 : (c10188 a b) * TCGen.eval a b TCGen.B = (c7791 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1138 a b)) (p3366 a b)) (p15950 a b)) (p11063 a b)) (p34549 a b)) (p42608 a b)) (p7600 a b)) (p59176 a b)) (p59173 a b)) (p61194 a b)) (p62536 a b)) (p60303 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1138 a b)) (p42773 a b)) (p37316 a b)) (p60635 a b)) (p37323 a b)) rfl
theorem p62539 : (c10188 a b) = (c10184 a b) := tc_col_i a b (p62538 a b) (p60292 a b) rfl
theorem p62540 : (c10184 a b) = (c10188 a b) := tc_sym (p62539 a b)
theorem p62541 : (c10188 a b) = (c10184 a b) := tc_sym (p62540 a b)
theorem p62542 : (c10184 a b) = (c10188 a b) := tc_sym (p62541 a b)
theorem p62543 : (c10185 a b) = (c10178 a b) := tc_col a b (p62542 a b) (p60294 a b) (p60304 a b)
theorem p62544 : (c10178 a b) = (c10185 a b) := tc_sym (p62543 a b)
theorem p62545 : (c10185 a b) = (c10178 a b) := tc_sym (p62544 a b)
theorem p62546 : (c10178 a b) = (c10185 a b) := tc_sym (p62545 a b)
theorem p62547 : (c10177 a b) = (c10186 a b) := tc_col a b (p62546 a b) (p60268 a b) (p60296 a b)
theorem p62548 : (c10186 a b) = (c10177 a b) := tc_sym (p62547 a b)
theorem p62549 : (c10178 a b) = (c10185 a b) := tc_sym (p62545 a b)
theorem p62550 : (c10178 a b) * TCGen.eval a b TCGen.B = (c10184 a b) := tc_cong a b (p62549 a b) (p60295 a b) rfl
theorem p62551 : (c10184 a b) * TCGen.eval a b TCGen.b = (c10178 a b) := tc_inv a b (p62550 a b)
theorem p62552 : (c10177 a b) = (c10186 a b) := tc_sym (p62548 a b)
theorem p62553 : (c10176 a b) = (c10172 a b) := tc_col a b (p62552 a b) (p60255 a b) (p60298 a b)
theorem p62554 : (c10172 a b) = (c10176 a b) := tc_sym (p62553 a b)
theorem p62555 : (c10176 a b) = (c10172 a b) := tc_sym (p62554 a b)
theorem p62556 : (c10172 a b) = (c10176 a b) := tc_sym (p62555 a b)
theorem p62557 : (c10171 a b) = (c10175 a b) := tc_col a b (p62556 a b) (p60243 a b) (p60253 a b)
theorem p62558 : (c10175 a b) = (c10171 a b) := tc_sym (p62557 a b)
theorem p62559 : (c10172 a b) = (c10176 a b) := tc_sym (p62555 a b)
theorem p62560 : (c10172 a b) * TCGen.eval a b TCGen.B = (c10177 a b) := tc_cong a b (p62559 a b) (p60254 a b) rfl
theorem p62561 : (c10177 a b) * TCGen.eval a b TCGen.b = (c10172 a b) := tc_inv a b (p62560 a b)
theorem p62562 : (c10171 a b) = (c10175 a b) := tc_sym (p62558 a b)
theorem p62563 : (c10171 a b) * TCGen.eval a b TCGen.b = (c10174 a b) := tc_cong a b (p62562 a b) (p60251 a b) rfl
theorem p62564 : (c10174 a b) * TCGen.eval a b TCGen.B = (c10171 a b) := tc_inv a b (p62563 a b)
theorem p62565 : (c7712 a b) * TCGen.eval a b TCGen.A = (c9741 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1138 a b)) (p3366 a b)) (p16088 a b)) (p34576 a b)) (p35021 a b)) (p35013 a b)) (p8905 a b)) (p35193 a b)) (p15245 a b)) (p15046 a b)) (p35498 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1138 a b)) (p3365 a b)) (p41892 a b)) (p21769 a b)) (p38102 a b)) (p55426 a b)) rfl
theorem p62566 : (c9741 a b) * TCGen.eval a b TCGen.a = (c7712 a b) := tc_inv a b (p62565 a b)
theorem p62567 : (c10222 a b) * TCGen.eval a b TCGen.B = (c10343 a b) := rfl
theorem p62568 : (c10343 a b) * TCGen.eval a b TCGen.b = (c10222 a b) := tc_inv a b (p62567 a b)
theorem p62569 : (c10343 a b) * TCGen.eval a b TCGen.a = (c7450 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1139 a b)) (p15950 a b)) (p34555 a b)) (p52867 a b)) (p52863 a b)) (p62530 a b)) (p62567 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1139 a b)) (p16088 a b)) (p34576 a b)) (p32979 a b)) (p32977 a b)) (p32975 a b)) rfl
theorem p62570 : (c7450 a b) * TCGen.eval a b TCGen.A = (c10343 a b) := tc_inv a b (p62569 a b)
theorem p62571 : (c10180 a b) * TCGen.eval a b TCGen.a = (c5293 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1141 a b)) (p3374 a b)) (p3376 a b)) (p38532 a b)) (p18114 a b)) (p34544 a b)) (p11064 a b)) (p34555 a b)) (p52867 a b)) (p52863 a b)) (p60281 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1141 a b)) (p3373 a b)) (p13648 a b)) (p10734 a b)) (p10732 a b)) (p42536 a b)) rfl
theorem p62572 : (c10180 a b) = (c8283 a b) := tc_col_i a b (p62571 a b) (p42529 a b) rfl
theorem p62573 : (c8283 a b) = (c10180 a b) := tc_sym (p62572 a b)
theorem p62574 : (c10180 a b) = (c8283 a b) := tc_sym (p62573 a b)
theorem p62575 : (c8283 a b) = (c10180 a b) := tc_sym (p62574 a b)
theorem p62576 : (c8283 a b) * TCGen.eval a b TCGen.A = (c5505 a b) := tc_cong a b (p62575 a b) (p60275 a b) rfl
theorem p62577 : (c5505 a b) * TCGen.eval a b TCGen.a = (c8283 a b) := tc_inv a b (p62576 a b)
theorem p62578 : (c8283 a b) = (c10180 a b) := tc_sym (p62574 a b)
theorem p62579 : (c8283 a b) * TCGen.eval a b TCGen.b = (c9978 a b) := tc_cong a b (p62578 a b) (p60276 a b) rfl
theorem p62580 : (c9978 a b) * TCGen.eval a b TCGen.B = (c8283 a b) := tc_inv a b (p62579 a b)
theorem p62581 : (c8283 a b) = (c10180 a b) := tc_sym (p62574 a b)
theorem p62582 : (c8283 a b) * TCGen.eval a b TCGen.B = (c9481 a b) := tc_cong a b (p62581 a b) (p60280 a b) rfl
theorem p62583 : (c9481 a b) * TCGen.eval a b TCGen.b = (c8283 a b) := tc_inv a b (p62582 a b)
theorem p62584 : (c10319 a b) * TCGen.eval a b TCGen.B = (c7335 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1142 a b)) (p42143 a b)) (p42159 a b)) (p15137 a b)) (p35734 a b)) (p24372 a b)) (p24370 a b)) (p53917 a b)) (p58486 a b)) (p61276 a b)) (p62144 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1142 a b)) (p3376 a b)) (p38572 a b)) (p51998 a b)) (p42211 a b)) (p61944 a b)) rfl
theorem p62585 : (c7335 a b) * TCGen.eval a b TCGen.b = (c10319 a b) := tc_inv a b (p62584 a b)
theorem p62586 : (c9914 a b) * TCGen.eval a b TCGen.a = (c10113 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1146 a b)) (p38628 a b)) (p6371 a b)) (p1833 a b)) (p17683 a b)) (p5727 a b)) (p5729 a b)) (p17735 a b)) (p57482 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1146 a b)) (p38637 a b)) (p1379 a b)) (p7456 a b)) (p7548 a b)) (p47535 a b)) (p16946 a b)) (p59634 a b)) rfl
theorem p62587 : (c9914 a b) = (c10341 a b) := tc_col_i a b (p62586 a b) (p62523 a b) rfl
theorem p62588 : (c10341 a b) = (c9914 a b) := tc_sym (p62587 a b)
theorem p62589 : (c9914 a b) = (c10341 a b) := tc_sym (p62588 a b)
theorem p62590 : (c9914 a b) * TCGen.eval a b TCGen.a = (c10113 a b) := tc_cong a b (p62589 a b) (p62522 a b) rfl
theorem p62591 : (c10113 a b) * TCGen.eval a b TCGen.A = (c9914 a b) := tc_inv a b (p62590 a b)
theorem p62592 : (c9914 a b) = (c10341 a b) := tc_sym (p62588 a b)
theorem p62593 : (c9915 a b) = (c10342 a b) := tc_col a b (p62592 a b) (p57477 a b) (p62527 a b)
theorem p62594 : (c10342 a b) = (c9915 a b) := tc_sym (p62593 a b)
theorem p62598 : (c9915 a b) = (c10342 a b) := tc_sym (p62594 a b)
theorem p62599 : (c9372 a b) = (c10339 a b) := tc_col a b (p62598 a b) (p57479 a b) (p62525 a b)
theorem p62600 : (c10339 a b) = (c9372 a b) := tc_sym (p62599 a b)
theorem p62601 : (c9372 a b) = (c10339 a b) := tc_sym (p62600 a b)
theorem p62602 : (c9373 a b) = (c10158 a b) := tc_col a b (p62601 a b) (p51454 a b) (p62517 a b)
theorem p62603 : (c10158 a b) = (c9373 a b) := tc_sym (p62602 a b)
theorem p62604 : (c9373 a b) = (c10158 a b) := tc_sym (p62603 a b)
theorem p62605 : (c9373 a b) * TCGen.eval a b TCGen.A = (c6468 a b) := tc_cong a b (p62604 a b) (p60150 a b) rfl
theorem p62606 : (c6468 a b) * TCGen.eval a b TCGen.a = (c9373 a b) := tc_inv a b (p62605 a b)
theorem p62607 : (c9373 a b) = (c10158 a b) := tc_sym (p62603 a b)
theorem p62608 : (c9373 a b) * TCGen.eval a b TCGen.B = (c10159 a b) := tc_cong a b (p62607 a b) (p60151 a b) rfl
theorem p62609 : (c10159 a b) * TCGen.eval a b TCGen.b = (c9373 a b) := tc_inv a b (p62608 a b)
theorem p62610 : (c6857 a b) * TCGen.eval a b TCGen.a = (c9154 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1151 a b)) (p9818 a b)) (p42184 a b)) (p53493 a b)) (p21768 a b)) (p21766 a b)) (p28671 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1151 a b)) (p3396 a b)) (p3137 a b)) (p47620 a b)) (p12738 a b)) (p12716 a b)) (p1417 a b)) (p12775 a b)) (p12762 a b)) (p49408 a b)) rfl
theorem p62611 : (c6857 a b) = (c9402 a b) := tc_col_i a b (p62610 a b) (p51640 a b) rfl
theorem p62612 : (c9402 a b) = (c6857 a b) := tc_sym (p62611 a b)
theorem p62613 : (c6857 a b) = (c9402 a b) := tc_sym (p62612 a b)
theorem p62614 : (c6857 a b) * TCGen.eval a b TCGen.a = (c9154 a b) := tc_cong a b (p62613 a b) (p51641 a b) rfl
theorem p62615 : (c9154 a b) * TCGen.eval a b TCGen.A = (c6857 a b) := tc_inv a b (p62614 a b)
theorem p62616 : (c9238 a b) * TCGen.eval a b TCGen.a = (c10276 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1152 a b)) (p17558 a b)) (p17591 a b)) (p12331 a b)) (p8364 a b)) (p13967 a b)) (p13969 a b)) (p44003 a b)) (p50177 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1152 a b)) (p3399 a b)) (p5919 a b)) (p5917 a b)) (p17649 a b)) (p54230 a b)) (p61714 a b)) (p61712 a b)) rfl
theorem p62617 : (c9238 a b) = (c10327 a b) := tc_col_i a b (p62616 a b) (p62247 a b) rfl
theorem p62618 : (c10327 a b) = (c9238 a b) := tc_sym (p62617 a b)
theorem p62619 : (c9238 a b) = (c10327 a b) := tc_sym (p62618 a b)
theorem p62620 : (c9238 a b) * TCGen.eval a b TCGen.a = (c10276 a b) := tc_cong a b (p62619 a b) (p62248 a b) rfl
theorem p62621 : (c10276 a b) * TCGen.eval a b TCGen.A = (c9238 a b) := tc_inv a b (p62620 a b)
theorem p62622 : (c7708 a b) * TCGen.eval a b TCGen.a = (c3194 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1156 a b)) (p3411 a b)) (p10309 a b)) (p10311 a b)) (p35690 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1156 a b)) (p10126 a b)) (p10219 a b)) (p10432 a b)) rfl
theorem p62623 : (c3194 a b) * TCGen.eval a b TCGen.A = (c7708 a b) := tc_inv a b (p62622 a b)
theorem p62624 : (c4591 a b) * TCGen.eval a b TCGen.b = (c1740 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1156 a b)) (p3411 a b)) (p10209 a b)) (p10358 a b)) (p15704 a b)) (p15706 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1156 a b)) (p8549 a b)) (p8534 a b)) (p3729 a b)) (p3727 a b)) (p46136 a b)) (p47883 a b)) rfl
theorem p62625 : (c4591 a b) = (c9000 a b) := tc_col_i a b (p62624 a b) (p47918 a b) rfl
theorem p62626 : (c9000 a b) = (c4591 a b) := tc_sym (p62625 a b)
theorem p62627 : (c4591 a b) = (c9000 a b) := tc_sym (p62626 a b)
theorem p62628 : (c7982 a b) = (c8998 a b) := tc_col a b (p62627 a b) (p39729 a b) (p47916 a b)
theorem p62629 : (c8998 a b) = (c7982 a b) := tc_sym (p62628 a b)
theorem p62630 : (c4591 a b) = (c9000 a b) := tc_sym (p62626 a b)
theorem p62631 : (c4591 a b) * TCGen.eval a b TCGen.b = (c1740 a b) := tc_cong a b (p62630 a b) (p47917 a b) rfl
theorem p62632 : (c1740 a b) * TCGen.eval a b TCGen.B = (c4591 a b) := tc_inv a b (p62631 a b)
theorem p62636 : (c7982 a b) = (c8998 a b) := tc_sym (p62629 a b)
theorem p62637 : (c7982 a b) * TCGen.eval a b TCGen.B = (c2733 a b) := tc_cong a b (p62636 a b) (p47912 a b) rfl
theorem p62638 : (c2733 a b) * TCGen.eval a b TCGen.b = (c7982 a b) := tc_inv a b (p62637 a b)
theorem p62639 : (c2368 a b) * TCGen.eval a b TCGen.a = (c9198 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1160 a b)) (p3423 a b)) (p3425 a b)) (p15873 a b)) (p35743 a b)) (p7600 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1160 a b)) (p4876 a b)) (p4978 a b)) (p4980 a b)) (p30114 a b)) (p30091 a b)) (p54621 a b)) (p57174 a b)) (p57940 a b)) (p60045 a b)) (p58459 a b)) rfl
theorem p62640 : (c9198 a b) * TCGen.eval a b TCGen.A = (c2368 a b) := tc_inv a b (p62639 a b)
theorem p62641 : (c10241 a b) * TCGen.eval a b TCGen.b = (c1662 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1170 a b)) (p3447 a b)) (p43778 a b)) (p60033 a b)) (p57441 a b)) (p61050 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1170 a b)) (p54460 a b)) (p53428 a b)) (p21449 a b)) (p54464 a b)) (p54519 a b)) (p5155 a b)) rfl
theorem p62642 : (c10241 a b) = (c10255 a b) := tc_col_i a b (p62641 a b) (p61226 a b) rfl
theorem p62643 : (c10255 a b) = (c10241 a b) := tc_sym (p62642 a b)
theorem p62644 : (c10241 a b) = (c10255 a b) := tc_sym (p62643 a b)
theorem p62645 : (c10241 a b) * TCGen.eval a b TCGen.b = (c1662 a b) := tc_cong a b (p62644 a b) (p61227 a b) rfl
theorem p62646 : (c1662 a b) * TCGen.eval a b TCGen.B = (c10241 a b) := tc_inv a b (p62645 a b)
theorem p62647 : (c10241 a b) = (c10255 a b) := tc_sym (p62643 a b)
theorem p62648 : (c10240 a b) = (c10248 a b) := tc_col a b (p62647 a b) (p61048 a b) (p61258 a b)
theorem p62649 : (c10248 a b) = (c10240 a b) := tc_sym (p62648 a b)
theorem p62650 : (c10240 a b) = (c10248 a b) := tc_sym (p62649 a b)
theorem p62651 : (c10240 a b) * TCGen.eval a b TCGen.a = (c7082 a b) := tc_cong a b (p62650 a b) (p61208 a b) rfl
theorem p62652 : (c7082 a b) * TCGen.eval a b TCGen.A = (c10240 a b) := tc_inv a b (p62651 a b)
theorem p62656 : (c10240 a b) = (c10248 a b) := tc_sym (p62649 a b)
theorem p62657 : (c10240 a b) * TCGen.eval a b TCGen.B = (c9417 a b) := tc_cong a b (p62656 a b) (p61205 a b) rfl
theorem p62658 : (c9417 a b) * TCGen.eval a b TCGen.b = (c10240 a b) := tc_inv a b (p62657 a b)
theorem p62659 : (c2501 a b) * TCGen.eval a b TCGen.a = (c10226 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c1179 a b)) (p3470 a b)) (p55839 a b)) (p8188 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1179 a b)) (p40957 a b)) (p20617 a b)) (p59134 a b)) (p61168 a b)) (p61107 a b)) (p54199 a b)) (p54197 a b)) (p60742 a b)) rfl
theorem p62660 : (c2501 a b) = (c10296 a b) := tc_col_i a b (p62659 a b) (p61822 a b) rfl
theorem p62661 : (c10296 a b) = (c2501 a b) := tc_sym (p62660 a b)
theorem p62662 : (c2501 a b) = (c10296 a b) := tc_sym (p62661 a b)
theorem p62663 : (c2501 a b) * TCGen.eval a b TCGen.a = (c10226 a b) := tc_cong a b (p62662 a b) (p61823 a b) rfl
theorem p62664 : (c10226 a b) * TCGen.eval a b TCGen.A = (c2501 a b) := tc_inv a b (p62663 a b)
theorem p62665 : (c7723 a b) * TCGen.eval a b TCGen.B = (c10344 a b) := rfl
theorem p62666 : (c10344 a b) * TCGen.eval a b TCGen.b = (c7723 a b) := tc_inv a b (p62665 a b)
theorem p62667 : (c10344 a b) * TCGen.eval a b TCGen.a = (c9392 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1182 a b)) (p12017 a b)) (p7640 a b)) (p28401 a b)) (p49373 a b)) (p44475 a b)) (p62665 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1182 a b)) (p7159 a b)) (p7994 a b)) (p41473 a b)) (p41487 a b)) (p51564 a b)) rfl
theorem p62668 : (c9392 a b) * TCGen.eval a b TCGen.A = (c10344 a b) := tc_inv a b (p62667 a b)
theorem p62669 : (c9460 a b) * TCGen.eval a b TCGen.B = (c10310 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1184 a b)) (p3482 a b)) (p49688 a b)) (p8083 a b)) (p53674 a b)) (p59155 a b)) (p59151 a b)) (p58540 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1184 a b)) (p53682 a b)) (p59674 a b)) (p56530 a b)) (p34785 a b)) (p59675 a b)) (p42233 a b)) (p47699 a b)) (p61937 a b)) rfl
theorem p62670 : (c10310 a b) * TCGen.eval a b TCGen.b = (c9460 a b) := tc_inv a b (p62669 a b)
theorem p62671 : (c8272 a b) * TCGen.eval a b TCGen.b = (c4349 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1185 a b)) (p49688 a b)) (p57264 a b)) (p62204 a b)) (p59197 a b)) (p62215 a b)) (p16817 a b)) (p61437 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1185 a b)) (p54874 a b)) (p23293 a b)) (p55077 a b)) (p56500 a b)) (p56505 a b)) (p57078 a b)) (p14872 a b)) (p14870 a b)) rfl
theorem p62672 : (c8272 a b) = (c7854 a b) := tc_col_i a b (p62671 a b) (p61865 a b) rfl
theorem p62673 : (c7854 a b) = (c8272 a b) := tc_sym (p62672 a b)
theorem p62674 : (c8272 a b) = (c7854 a b) := tc_sym (p62673 a b)
theorem p62675 : (c7854 a b) = (c8272 a b) := tc_sym (p62674 a b)
theorem p62676 : (c9504 a b) = (c4922 a b) := tc_col a b (p62675 a b) (p57933 a b) (p61436 a b)
theorem p62677 : (c4922 a b) = (c9504 a b) := tc_sym (p62676 a b)
theorem p62678 : (c9504 a b) = (c4922 a b) := tc_sym (p62677 a b)
theorem p62679 : (c7854 a b) = (c8272 a b) := tc_sym (p62674 a b)
theorem p62680 : (c8834 a b) = (c8271 a b) := tc_col a b (p62679 a b) (p60803 a b) (p42352 a b)
theorem p62681 : (c8271 a b) = (c8834 a b) := tc_sym (p62680 a b)
theorem p62682 : (c8834 a b) = (c8271 a b) := tc_sym (p62681 a b)
theorem p62683 : (c4922 a b) = (c9504 a b) := tc_sym (p62678 a b)
theorem p62684 : (c4922 a b) * TCGen.eval a b TCGen.A = (c7854 a b) := tc_cong a b (p62683 a b) (p57934 a b) rfl
theorem p62685 : (c7854 a b) * TCGen.eval a b TCGen.a = (c4922 a b) := tc_inv a b (p62684 a b)
theorem p62686 : (c4922 a b) = (c9504 a b) := tc_sym (p62678 a b)
theorem p62687 : (c8274 a b) = (c9505 a b) := tc_col a b (p62686 a b) (p61433 a b) (p52750 a b)
theorem p62688 : (c9505 a b) = (c8274 a b) := tc_sym (p62687 a b)
theorem p62689 : (c8271 a b) = (c8834 a b) := tc_sym (p62682 a b)
theorem p62690 : (c8270 a b) = (c9307 a b) := tc_col a b (p62689 a b) (p42350 a b) (p60799 a b)
theorem p62691 : (c9307 a b) = (c8270 a b) := tc_sym (p62690 a b)
theorem p62692 : (c8271 a b) = (c8834 a b) := tc_sym (p62682 a b)
theorem p62693 : (c10159 a b) = (c8833 a b) := tc_col a b (p62692 a b) (p61442 a b) (p46888 a b)
theorem p62694 : (c8833 a b) = (c10159 a b) := tc_sym (p62693 a b)
theorem p62695 : (c10159 a b) = (c8833 a b) := tc_sym (p62694 a b)
theorem p62696 : (c8271 a b) = (c8834 a b) := tc_sym (p62682 a b)
theorem p62697 : (c8271 a b) * TCGen.eval a b TCGen.b = (c7854 a b) := tc_cong a b (p62696 a b) (p60802 a b) rfl
theorem p62698 : (c7854 a b) * TCGen.eval a b TCGen.B = (c8271 a b) := tc_inv a b (p62697 a b)
theorem p62699 : (c8271 a b) = (c8834 a b) := tc_sym (p62682 a b)
theorem p62700 : (c8271 a b) * TCGen.eval a b TCGen.B = (c8835 a b) := tc_cong a b (p62699 a b) (p46889 a b) rfl
theorem p62701 : (c8835 a b) * TCGen.eval a b TCGen.b = (c8271 a b) := tc_inv a b (p62700 a b)
theorem p62702 : (c8274 a b) = (c9505 a b) := tc_sym (p62688 a b)
theorem p62703 : (c8274 a b) * TCGen.eval a b TCGen.a = (c4593 a b) := tc_cong a b (p62702 a b) (p56648 a b) rfl
theorem p62704 : (c4593 a b) * TCGen.eval a b TCGen.A = (c8274 a b) := tc_inv a b (p62703 a b)
theorem p62705 : (c8270 a b) = (c9307 a b) := tc_sym (p62691 a b)
theorem p62706 : (c10086 a b) = (c9308 a b) := tc_col a b (p62705 a b) (p62475 a b) (p50749 a b)
theorem p62707 : (c9308 a b) = (c10086 a b) := tc_sym (p62706 a b)
theorem p62708 : (c10086 a b) = (c9308 a b) := tc_sym (p62707 a b)
theorem p62709 : (c8833 a b) = (c10159 a b) := tc_sym (p62695 a b)
theorem p62710 : (c8833 a b) * TCGen.eval a b TCGen.a = (c8271 a b) := tc_cong a b (p62709 a b) (p61443 a b) rfl
theorem p62711 : (c8271 a b) * TCGen.eval a b TCGen.A = (c8833 a b) := tc_inv a b (p62710 a b)
theorem p62712 : (c8833 a b) = (c10159 a b) := tc_sym (p62695 a b)
theorem p62713 : (c8833 a b) * TCGen.eval a b TCGen.b = (c9373 a b) := tc_cong a b (p62712 a b) (p62609 a b) rfl
theorem p62714 : (c9373 a b) * TCGen.eval a b TCGen.B = (c8833 a b) := tc_inv a b (p62713 a b)
theorem p62715 : (c9308 a b) = (c10086 a b) := tc_sym (p62708 a b)
theorem p62716 : (c10106 a b) = (c10085 a b) := tc_col a b (p62715 a b) (p59590 a b) (p59275 a b)
theorem p62717 : (c10085 a b) = (c10106 a b) := tc_sym (p62716 a b)
theorem p62718 : (c10106 a b) = (c10085 a b) := tc_sym (p62717 a b)
theorem p62719 : (c9308 a b) = (c10086 a b) := tc_sym (p62708 a b)
theorem p62720 : (c9308 a b) * TCGen.eval a b TCGen.b = (c4691 a b) := tc_cong a b (p62719 a b) (p59276 a b) rfl
theorem p62721 : (c4691 a b) * TCGen.eval a b TCGen.B = (c9308 a b) := tc_inv a b (p62720 a b)
theorem p62722 : (c9308 a b) = (c10086 a b) := tc_sym (p62708 a b)
theorem p62723 : (c9308 a b) * TCGen.eval a b TCGen.B = (c8270 a b) := tc_cong a b (p62722 a b) (p62474 a b) rfl
theorem p62724 : (c8270 a b) * TCGen.eval a b TCGen.b = (c9308 a b) := tc_inv a b (p62723 a b)
theorem p62725 : (c10085 a b) = (c10106 a b) := tc_sym (p62718 a b)
theorem p62726 : (c10085 a b) * TCGen.eval a b TCGen.a = (c9308 a b) := tc_cong a b (p62725 a b) (p59589 a b) rfl
theorem p62727 : (c9308 a b) * TCGen.eval a b TCGen.A = (c10085 a b) := tc_inv a b (p62726 a b)
theorem p62728 : (c10085 a b) = (c10106 a b) := tc_sym (p62718 a b)
theorem p62729 : (c10085 a b) * TCGen.eval a b TCGen.b = (c9247 a b) := tc_cong a b (p62728 a b) (p59592 a b) rfl
theorem p62730 : (c9247 a b) * TCGen.eval a b TCGen.B = (c10085 a b) := tc_inv a b (p62729 a b)
theorem p62731 : (c10085 a b) = (c10106 a b) := tc_sym (p62718 a b)
theorem p62732 : (c10085 a b) * TCGen.eval a b TCGen.B = (c10105 a b) := tc_cong a b (p62731 a b) (p59588 a b) rfl
theorem p62733 : (c10105 a b) * TCGen.eval a b TCGen.b = (c10085 a b) := tc_inv a b (p62732 a b)
theorem p62734 : (c7451 a b) * TCGen.eval a b TCGen.a = (c10345 a b) := rfl
theorem p62735 : (c10345 a b) * TCGen.eval a b TCGen.A = (c7451 a b) := tc_inv a b (p62734 a b)
theorem p62736 : (c10345 a b) * TCGen.eval a b TCGen.B = (c7702 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1198 a b)) (p11857 a b)) (p4172 a b)) (p29807 a b)) (p29812 a b)) (p29787 a b)) (p971 a b)) (p36915 a b)) (p16064 a b)) (p40550 a b)) (p32977 a b)) (p62734 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1198 a b)) (p11869 a b)) (p49323 a b)) (p51245 a b)) (p62276 a b)) rfl
theorem p62737 : (c7702 a b) * TCGen.eval a b TCGen.b = (c10345 a b) := tc_inv a b (p62736 a b)
theorem p62738 : (c9380 a b) * TCGen.eval a b TCGen.a = (c7025 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1200 a b)) (p11346 a b)) (p3978 a b)) (p28592 a b)) (p39139 a b)) (p9408 a b)) (p51507 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1200 a b)) (p11472 a b)) (p11470 a b)) (p11467 a b)) (p32165 a b)) (p60021 a b)) rfl
theorem p62739 : (c9380 a b) = (c10271 a b) := tc_col_i a b (p62738 a b) (p61517 a b) rfl
theorem p62740 : (c10271 a b) = (c9380 a b) := tc_sym (p62739 a b)
theorem p62741 : (c9380 a b) = (c10271 a b) := tc_sym (p62740 a b)
theorem p62742 : (c9380 a b) * TCGen.eval a b TCGen.a = (c7025 a b) := tc_cong a b (p62741 a b) (p61518 a b) rfl
theorem p62744 : (c10223 a b) * TCGen.eval a b TCGen.b = (c8832 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1200 a b)) (p11346 a b)) (p3978 a b)) (p11375 a b)) (p12111 a b)) (p12120 a b)) (p61358 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1200 a b)) (p34057 a b)) (p34059 a b)) (p13840 a b)) (p57098 a b)) (p62721 a b)) (p62723 a b)) (p42349 a b)) (p62711 a b)) (p46886 a b)) rfl
theorem p62746 : (c10223 a b) * TCGen.eval a b TCGen.a = (c3643 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1201 a b)) (p3577 a b)) (p3614 a b)) (p3616 a b)) (p20141 a b)) (p10884 a b)) (p61362 a b)) (p61358 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1201 a b)) (p3806 a b)) (p6357 a b)) (p29613 a b)) (p46668 a b)) rfl
theorem p62747 : (c10223 a b) = (c6560 a b) := tc_col_i a b (p62746 a b) (p46664 a b) rfl
theorem p62748 : (c6560 a b) = (c10223 a b) := tc_sym (p62747 a b)
theorem p62749 : (c10223 a b) = (c6560 a b) := tc_sym (p62748 a b)
theorem p62750 : (c6560 a b) = (c10223 a b) := tc_sym (p62749 a b)
theorem p62751 : (c6560 a b) * TCGen.eval a b TCGen.A = (c3644 a b) := tc_cong a b (p62750 a b) (p61359 a b) rfl
theorem p62752 : (c3644 a b) * TCGen.eval a b TCGen.a = (c6560 a b) := tc_inv a b (p62751 a b)
theorem p62753 : (c6560 a b) = (c10223 a b) := tc_sym (p62749 a b)
theorem p62754 : (c6559 a b) = (c8832 a b) := tc_col a b (p62753 a b) (p26292 a b) (p62744 a b)
theorem p62755 : (c8832 a b) = (c6559 a b) := tc_sym (p62754 a b)
theorem p62756 : (c6560 a b) = (c10223 a b) := tc_sym (p62749 a b)
theorem p62757 : (c6560 a b) * TCGen.eval a b TCGen.B = (c9373 a b) := tc_cong a b (p62756 a b) (p60717 a b) rfl
theorem p62758 : (c9373 a b) * TCGen.eval a b TCGen.b = (c6560 a b) := tc_inv a b (p62757 a b)
theorem p62759 : (c6559 a b) = (c8832 a b) := tc_sym (p62755 a b)
theorem p62760 : (c6558 a b) = (c4592 a b) := tc_col a b (p62759 a b) (p26290 a b) (p56657 a b)
theorem p62761 : (c4592 a b) = (c6558 a b) := tc_sym (p62760 a b)
theorem p62762 : (c6558 a b) = (c4592 a b) := tc_sym (p62761 a b)
theorem p62763 : (c6559 a b) = (c8832 a b) := tc_sym (p62755 a b)
theorem p62764 : (c9817 a b) = (c8833 a b) := tc_col a b (p62763 a b) (p59476 a b) (p46885 a b)
theorem p62765 : (c8833 a b) = (c9817 a b) := tc_sym (p62764 a b)
theorem p62766 : (c9817 a b) = (c8833 a b) := tc_sym (p62765 a b)
theorem p62767 : (c4592 a b) = (c6558 a b) := tc_sym (p62762 a b)
theorem p62768 : (c4592 a b) * TCGen.eval a b TCGen.a = (c6559 a b) := tc_cong a b (p62767 a b) (p26289 a b) rfl
theorem p62769 : (c6559 a b) * TCGen.eval a b TCGen.A = (c4592 a b) := tc_inv a b (p62768 a b)
theorem p62770 : (c4592 a b) = (c6558 a b) := tc_sym (p62762 a b)
theorem p62771 : (c4593 a b) = (c6557 a b) := tc_col a b (p62770 a b) (p15710 a b) (p26288 a b)
theorem p62772 : (c6557 a b) = (c4593 a b) := tc_sym (p62771 a b)
theorem p62773 : (c8833 a b) = (c9817 a b) := tc_sym (p62766 a b)
theorem p62774 : (c8833 a b) * TCGen.eval a b TCGen.A = (c9561 a b) := tc_cong a b (p62773 a b) (p62431 a b) rfl
theorem p62775 : (c9561 a b) * TCGen.eval a b TCGen.a = (c8833 a b) := tc_inv a b (p62774 a b)
theorem p62776 : (c8833 a b) = (c9817 a b) := tc_sym (p62766 a b)
theorem p62777 : (c8833 a b) * TCGen.eval a b TCGen.B = (c6559 a b) := tc_cong a b (p62776 a b) (p59477 a b) rfl
theorem p62778 : (c6559 a b) * TCGen.eval a b TCGen.b = (c8833 a b) := tc_inv a b (p62777 a b)
theorem p62779 : (c4593 a b) = (c6557 a b) := tc_sym (p62772 a b)
theorem p62780 : (c8274 a b) = (c6556 a b) := tc_col a b (p62779 a b) (p62704 a b) (p26286 a b)
theorem p62781 : (c6556 a b) = (c8274 a b) := tc_sym (p62780 a b)
theorem p62782 : (c8274 a b) = (c6556 a b) := tc_sym (p62781 a b)
theorem p62783 : (c6556 a b) = (c8274 a b) := tc_sym (p62782 a b)
theorem p62784 : (c6556 a b) * TCGen.eval a b TCGen.a = (c4593 a b) := tc_cong a b (p62783 a b) (p62703 a b) rfl
theorem p62785 : (c4593 a b) * TCGen.eval a b TCGen.A = (c6556 a b) := tc_inv a b (p62784 a b)
theorem p62786 : (c6556 a b) = (c8274 a b) := tc_sym (p62782 a b)
theorem p62787 : (c6556 a b) * TCGen.eval a b TCGen.A = (c8275 a b) := tc_cong a b (p62786 a b) (p42357 a b) rfl
theorem p62788 : (c8275 a b) * TCGen.eval a b TCGen.a = (c6556 a b) := tc_inv a b (p62787 a b)
theorem p62789 : (c6556 a b) = (c8274 a b) := tc_sym (p62782 a b)
theorem p62790 : (c6556 a b) * TCGen.eval a b TCGen.B = (c4922 a b) := tc_cong a b (p62789 a b) (p61434 a b) rfl
theorem p62791 : (c4922 a b) * TCGen.eval a b TCGen.b = (c6556 a b) := tc_inv a b (p62790 a b)
theorem p62792 : (c6496 a b) * TCGen.eval a b TCGen.a = (c8349 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1202 a b)) (p25573 a b)) (p3863 a b)) (p3816 a b)) (p25995 a b)) (p26105 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1202 a b)) (p3622 a b)) (p5316 a b)) (p35209 a b)) (p5147 a b)) (p34823 a b)) (p34825 a b)) (p39743 a b)) (p60909 a b)) (p60144 a b)) (p60533 a b)) rfl
theorem p62793 : (c8349 a b) * TCGen.eval a b TCGen.A = (c6496 a b) := tc_inv a b (p62792 a b)
theorem p62794 : (c5737 a b) * TCGen.eval a b TCGen.b = (c9879 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1211 a b)) (p11370 a b)) (p392 a b)) (p6495 a b)) (p6507 a b)) (p22820 a b)) (p23028 a b)) (p23030 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1211 a b)) (p11411 a b)) (p19052 a b)) (p10138 a b)) (p9900 a b)) (p37062 a b)) (p5629 a b)) (p54621 a b)) (p57174 a b)) rfl
theorem p62795 : (c9879 a b) * TCGen.eval a b TCGen.B = (c5737 a b) := tc_inv a b (p62794 a b)
theorem p62796 : (c5018 a b) * TCGen.eval a b TCGen.a = (c10346 a b) := rfl
theorem p62797 : (c10346 a b) * TCGen.eval a b TCGen.A = (c5018 a b) := tc_inv a b (p62796 a b)
theorem p62798 : (c10346 a b) * TCGen.eval a b TCGen.B = (c10347 a b) := rfl
theorem p62799 : (c10347 a b) * TCGen.eval a b TCGen.b = (c10346 a b) := tc_inv a b (p62798 a b)
theorem p62800 : (c10347 a b) * TCGen.eval a b TCGen.a = (c5881 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1214 a b)) (p3963 a b)) (p25453 a b)) (p36854 a b)) (p52990 a b)) (p17038 a b)) (p17105 a b)) (p62796 a b)) (p62798 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1214 a b)) (p3659 a b)) (p3655 a b)) (p3771 a b)) (p3769 a b)) (p30143 a b)) (p23440 a b)) (p30160 a b)) rfl
theorem p62801 : (c5881 a b) * TCGen.eval a b TCGen.A = (c10347 a b) := tc_inv a b (p62800 a b)
theorem p62802 : (c8768 a b) * TCGen.eval a b TCGen.B = (c1416 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1217 a b)) (p3662 a b)) (p3664 a b)) (p3795 a b)) (p46248 a b)) (p46247 a b)) (p45225 a b)) (p46469 a b)) (p60576 a b)) (p60575 a b)) (p46471 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1217 a b)) (p3662 a b)) (p3797 a b)) (p43213 a b)) (p4248 a b)) (p4247 a b)) rfl
theorem p62803 : (c8768 a b) = (c9554 a b) := tc_col_i a b (p62802 a b) (p53206 a b) rfl
theorem p62804 : (c9554 a b) = (c8768 a b) := tc_sym (p62803 a b)
theorem p62805 : (c8768 a b) = (c9554 a b) := tc_sym (p62804 a b)
theorem p62806 : (c8768 a b) * TCGen.eval a b TCGen.a = (c9556 a b) := tc_cong a b (p62805 a b) (p53210 a b) rfl
theorem p62807 : (c9556 a b) * TCGen.eval a b TCGen.A = (c8768 a b) := tc_inv a b (p62806 a b)
theorem p62811 : (c8768 a b) = (c9554 a b) := tc_sym (p62804 a b)
theorem p62812 : (c8768 a b) * TCGen.eval a b TCGen.B = (c1416 a b) := tc_cong a b (p62811 a b) (p53207 a b) rfl
theorem p62813 : (c1416 a b) * TCGen.eval a b TCGen.b = (c8768 a b) := tc_inv a b (p62812 a b)
theorem p62814 : (c8666 a b) * TCGen.eval a b TCGen.b = (c10348 a b) := rfl
theorem p62815 : (c10348 a b) * TCGen.eval a b TCGen.B = (c8666 a b) := tc_inv a b (p62814 a b)
theorem p62816 : (c10348 a b) * TCGen.eval a b TCGen.b = (c10349 a b) := rfl
theorem p62818 : (c10349 a b) * TCGen.eval a b TCGen.b = (c8767 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1218 a b)) (p3664 a b)) (p3666 a b)) (p3668 a b)) (p5100 a b)) (p45225 a b)) (p62814 a b)) (p62816 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1218 a b)) (p3807 a b)) (p25990 a b)) (p3800 a b)) (p43213 a b)) (p52273 a b)) (p58856 a b)) (p46474 a b)) (p46472 a b)) rfl
theorem p62820 : (c9977 a b) * TCGen.eval a b TCGen.a = (c1642 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1219 a b)) (p43169 a b)) (p4042 a b)) (p34178 a b)) (p51016 a b)) (p57610 a b)) (p58205 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1219 a b)) (p3795 a b)) (p5101 a b)) (p43163 a b)) (p5112 a b)) (p27132 a b)) rfl
theorem p62821 : (c9977 a b) = (c8366 a b) := tc_col_i a b (p62820 a b) (p42954 a b) rfl
theorem p62822 : (c8366 a b) = (c9977 a b) := tc_sym (p62821 a b)
theorem p62823 : (c9977 a b) = (c8366 a b) := tc_sym (p62822 a b)
theorem p62824 : (c8366 a b) = (c9977 a b) := tc_sym (p62823 a b)
theorem p62825 : (c8366 a b) * TCGen.eval a b TCGen.A = (c2207 a b) := tc_cong a b (p62824 a b) (p58207 a b) rfl
theorem p62826 : (c2207 a b) * TCGen.eval a b TCGen.a = (c8366 a b) := tc_inv a b (p62825 a b)
theorem p62827 : (c8366 a b) = (c9977 a b) := tc_sym (p62823 a b)
theorem p62828 : (c8366 a b) * TCGen.eval a b TCGen.B = (c9926 a b) := tc_cong a b (p62827 a b) (p58206 a b) rfl
theorem p62829 : (c9926 a b) * TCGen.eval a b TCGen.b = (c8366 a b) := tc_inv a b (p62828 a b)
theorem p62830 : (c7726 a b) * TCGen.eval a b TCGen.B = (c8666 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1221 a b)) (p3670 a b)) (p3672 a b)) (p5092 a b)) (p5112 a b)) (p7850 a b)) (p5513 a b)) (p5515 a b)) (p43206 a b)) (p5594 a b)) (p34760 a b)) (p34266 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1221 a b)) (p5100 a b)) (p46248 a b)) (p57543 a b)) (p57545 a b)) rfl
theorem p62831 : (c7726 a b) = (c10348 a b) := tc_col_i a b (p62830 a b) (p62814 a b) rfl
theorem p62832 : (c10348 a b) = (c7726 a b) := tc_sym (p62831 a b)
theorem p62833 : (c7726 a b) = (c10348 a b) := tc_sym (p62832 a b)
theorem p62834 : (c10017 a b) = (c10349 a b) := tc_col a b (p62833 a b) (p62254 a b) (p62816 a b)
theorem p62835 : (c10349 a b) = (c10017 a b) := tc_sym (p62834 a b)
theorem p62836 : (c7726 a b) = (c10348 a b) := tc_sym (p62832 a b)
theorem p62837 : (c7726 a b) * TCGen.eval a b TCGen.B = (c8666 a b) := tc_cong a b (p62836 a b) (p62815 a b) rfl
theorem p62838 : (c8666 a b) * TCGen.eval a b TCGen.b = (c7726 a b) := tc_inv a b (p62837 a b)
theorem p62839 : (c10017 a b) = (c10349 a b) := tc_sym (p62835 a b)
theorem p62840 : (c10017 a b) * TCGen.eval a b TCGen.b = (c8767 a b) := tc_cong a b (p62839 a b) (p62818 a b) rfl
theorem p62841 : (c8767 a b) * TCGen.eval a b TCGen.B = (c10017 a b) := tc_inv a b (p62840 a b)
theorem p62842 : (c10264 a b) * TCGen.eval a b TCGen.b = (c10163 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1221 a b)) (p3670 a b)) (p5339 a b)) (p45348 a b)) (p61624 a b)) (p61302 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1221 a b)) (p5100 a b)) (p45225 a b)) (p46469 a b)) (p60576 a b)) (p61853 a b)) (p60741 a b)) (p60923 a b)) (p60926 a b)) (p28157 a b)) (p60937 a b)) rfl
theorem p62843 : (c10163 a b) * TCGen.eval a b TCGen.B = (c10264 a b) := tc_inv a b (p62842 a b)
theorem p62844 : (c6731 a b) * TCGen.eval a b TCGen.b = (c7373 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1227 a b)) (p3720 a b)) (p3722 a b)) (p46880 a b)) (p9294 a b)) (p46709 a b)) (p46711 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1227 a b)) (p3684 a b)) (p3551 a b)) (p3952 a b)) (p10996 a b)) (p10994 a b)) (p10992 a b)) (p11672 a b)) (p26152 a b)) (p32512 a b)) rfl
theorem p62845 : (c7373 a b) * TCGen.eval a b TCGen.B = (c6731 a b) := tc_inv a b (p62844 a b)
theorem p62846 : (c10346 a b) * TCGen.eval a b TCGen.a = (c7340 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1237 a b)) (p52711 a b)) (p13893 a b)) (p46824 a b)) (p10944 a b)) (p11226 a b)) (p51020 a b)) (p51909 a b)) (p53279 a b)) (p17108 a b)) (p62796 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1237 a b)) (p3708 a b)) (p52494 a b)) (p4112 a b)) (p52631 a b)) (p32169 a b)) rfl
theorem p62847 : (c7340 a b) * TCGen.eval a b TCGen.A = (c10346 a b) := tc_inv a b (p62846 a b)
theorem p62848 : (c4493 a b) * TCGen.eval a b TCGen.b = (c10350 a b) := rfl
theorem p62849 : (c10350 a b) * TCGen.eval a b TCGen.B = (c4493 a b) := tc_inv a b (p62848 a b)
theorem p62850 : (c10350 a b) * TCGen.eval a b TCGen.a = (c10209 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1237 a b)) (p52711 a b)) (p54054 a b)) (p23262 a b)) (p23260 a b)) (p6470 a b)) (p24518 a b)) (p38374 a b)) (p62848 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1237 a b)) (p3708 a b)) (p3710 a b)) (p32169 a b)) (p62847 a b)) (p62798 a b)) (p62800 a b)) (p60484 a b)) rfl
theorem p62851 : (c10209 a b) * TCGen.eval a b TCGen.A = (c10350 a b) := tc_inv a b (p62850 a b)
theorem p62852 : (c10165 a b) * TCGen.eval a b TCGen.a = (c10347 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1238 a b)) (p3710 a b)) (p52630 a b)) (p4110 a b)) (p4108 a b)) (p4107 a b)) (p52685 a b)) (p61941 a b)) (p60221 a b)) (p60220 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1238 a b)) (p3710 a b)) (p32169 a b)) (p62847 a b)) (p62797 a b)) (p62796 a b)) (p62798 a b)) rfl
theorem p62853 : (c10347 a b) * TCGen.eval a b TCGen.A = (c10165 a b) := tc_inv a b (p62852 a b)
theorem p62854 : (c10347 a b) * TCGen.eval a b TCGen.B = (c10351 a b) := rfl
theorem p62855 : (c10351 a b) * TCGen.eval a b TCGen.b = (c10347 a b) := tc_inv a b (p62854 a b)
theorem p62856 : (c10351 a b) * TCGen.eval a b TCGen.B = (c10352 a b) := rfl
theorem p62858 : (c10352 a b) * TCGen.eval a b TCGen.B = (c10346 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1239 a b)) (p52630 a b)) (p61826 a b)) (p27514 a b)) (p60955 a b)) (p52685 a b)) (p45770 a b)) (p58907 a b)) (p61593 a b)) (p62852 a b)) (p62854 a b)) (p62856 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1239 a b)) (p3712 a b)) (p31910 a b)) (p32166 a b)) (p62847 a b)) rfl
theorem p62860 : (c4675 a b) * TCGen.eval a b TCGen.b = (c10347 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1240 a b)) (p3714 a b)) (p11604 a b)) (p4999 a b)) (p30065 a b)) (p5072 a b)) (p40317 a b)) (p40339 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1240 a b)) (p3713 a b)) (p32169 a b)) (p62847 a b)) (p62798 a b)) rfl
theorem p62861 : (c4675 a b) = (c10351 a b) := tc_col_i a b (p62860 a b) (p62854 a b) rfl
theorem p62862 : (c10351 a b) = (c4675 a b) := tc_sym (p62861 a b)
theorem p62863 : (c4675 a b) = (c10351 a b) := tc_sym (p62862 a b)
theorem p62864 : (c4675 a b) * TCGen.eval a b TCGen.b = (c10347 a b) := tc_cong a b (p62863 a b) (p62855 a b) rfl
theorem p62865 : (c10347 a b) * TCGen.eval a b TCGen.B = (c4675 a b) := tc_inv a b (p62864 a b)
theorem p62866 : (c4675 a b) = (c10351 a b) := tc_sym (p62862 a b)
theorem p62867 : (c6157 a b) = (c10352 a b) := tc_col a b (p62866 a b) (p44665 a b) (p62856 a b)
theorem p62868 : (c10352 a b) = (c6157 a b) := tc_sym (p62867 a b)
theorem p62869 : (c6157 a b) = (c10352 a b) := tc_sym (p62868 a b)
theorem p62870 : (c6157 a b) * TCGen.eval a b TCGen.B = (c10346 a b) := tc_cong a b (p62869 a b) (p62858 a b) rfl
theorem p62871 : (c10346 a b) * TCGen.eval a b TCGen.b = (c6157 a b) := tc_inv a b (p62870 a b)
theorem p62872 : (c5743 a b) * TCGen.eval a b TCGen.B = (c10353 a b) := rfl
theorem p62873 : (c10353 a b) * TCGen.eval a b TCGen.b = (c5743 a b) := tc_inv a b (p62872 a b)
theorem p62874 : (c10353 a b) * TCGen.eval a b TCGen.B = (c5018 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1240 a b)) (p3714 a b)) (p13127 a b)) (p17775 a b)) (p12369 a b)) (p17750 a b)) (p37820 a b)) (p37825 a b)) (p53911 a b)) (p16097 a b)) (p53898 a b)) (p62872 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1240 a b)) (p31910 a b)) (p32166 a b)) (p62847 a b)) (p62797 a b)) rfl
theorem p62875 : (c5018 a b) * TCGen.eval a b TCGen.b = (c10353 a b) := tc_inv a b (p62874 a b)
theorem p62876 : (c7371 a b) * TCGen.eval a b TCGen.a = (c10354 a b) := rfl
theorem p62877 : (c10354 a b) * TCGen.eval a b TCGen.A = (c7371 a b) := tc_inv a b (p62876 a b)
theorem p62879 : (c10354 a b) * TCGen.eval a b TCGen.a = (c1845 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1247 a b)) (p9938 a b)) (p4125 a b)) (p13718 a b)) (p46145 a b)) (p5017 a b)) (p47767 a b)) (p12231 a b)) (p46913 a b)) (p62876 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1247 a b)) (p10232 a b)) (p10219 a b)) (p10462 a b)) (p41119 a b)) (p10249 a b)) (p32500 a b)) rfl
theorem p62880 : (c10354 a b) = (c7369 a b) := tc_col_i a b (p62879 a b) (p32497 a b) rfl
theorem p62881 : (c7369 a b) = (c10354 a b) := tc_sym (p62880 a b)
theorem p62882 : (c10354 a b) = (c7369 a b) := tc_sym (p62881 a b)
theorem p62883 : (c7369 a b) = (c10354 a b) := tc_sym (p62882 a b)
theorem p62884 : (c7369 a b) * TCGen.eval a b TCGen.A = (c7371 a b) := tc_cong a b (p62883 a b) (p62877 a b) rfl
theorem p62885 : (c7371 a b) * TCGen.eval a b TCGen.a = (c7369 a b) := tc_inv a b (p62884 a b)
theorem p62886 : (c10061 a b) * TCGen.eval a b TCGen.B = (c8044 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1247 a b)) (p9938 a b)) (p4124 a b)) (p9971 a b)) (p10135 a b)) (p49063 a b)) (p53213 a b)) (p58918 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1247 a b)) (p8535 a b)) (p8550 a b)) (p10126 a b)) (p10219 a b)) (p10432 a b)) (p45934 a b)) (p10419 a b)) (p49070 a b)) rfl
theorem p62887 : (c10061 a b) = (c10166 a b) := tc_col_i a b (p62886 a b) (p60224 a b) rfl
theorem p62888 : (c10166 a b) = (c10061 a b) := tc_sym (p62887 a b)
theorem p62889 : (c10061 a b) = (c10166 a b) := tc_sym (p62888 a b)
theorem p62890 : (c10061 a b) * TCGen.eval a b TCGen.A = (c9632 a b) := tc_cong a b (p62889 a b) (p60226 a b) rfl
theorem p62891 : (c9632 a b) * TCGen.eval a b TCGen.a = (c10061 a b) := tc_inv a b (p62890 a b)
theorem p62892 : (c10061 a b) = (c10166 a b) := tc_sym (p62888 a b)
theorem p62893 : (c10061 a b) * TCGen.eval a b TCGen.B = (c8044 a b) := tc_cong a b (p62892 a b) (p60225 a b) rfl
theorem p62894 : (c8044 a b) * TCGen.eval a b TCGen.b = (c10061 a b) := tc_inv a b (p62893 a b)
theorem p62895 : (c5860 a b) * TCGen.eval a b TCGen.b = (c10355 a b) := rfl
theorem p62896 : (c10355 a b) * TCGen.eval a b TCGen.B = (c5860 a b) := tc_inv a b (p62895 a b)
theorem p62897 : (c10355 a b) * TCGen.eval a b TCGen.b = (c10356 a b) := rfl
theorem p62898 : (c10356 a b) * TCGen.eval a b TCGen.B = (c10355 a b) := tc_inv a b (p62897 a b)
theorem p62899 : (c10356 a b) * TCGen.eval a b TCGen.a = (c10357 a b) := rfl
theorem p62900 : (c10357 a b) * TCGen.eval a b TCGen.A = (c10356 a b) := tc_inv a b (p62899 a b)
theorem p62901 : (c10357 a b) * TCGen.eval a b TCGen.a = (c10000 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1248 a b)) (p33982 a b)) (p33966 a b)) (p28483 a b)) (p29873 a b)) (p23435 a b)) (p23437 a b)) (p62895 a b)) (p62897 a b)) (p62899 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1248 a b)) (p3733 a b)) (p20156 a b)) (p11015 a b)) (p11013 a b)) (p48213 a b)) (p58425 a b)) rfl
theorem p62902 : (c10000 a b) * TCGen.eval a b TCGen.A = (c10357 a b) := tc_inv a b (p62901 a b)
theorem p62903 : (c10208 a b) * TCGen.eval a b TCGen.a = (c10000 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1248 a b)) (p33982 a b)) (p33966 a b)) (p10839 a b)) (p29870 a b)) (p23435 a b)) (p23437 a b)) (p30160 a b)) (p60484 a b)) (p60482 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1248 a b)) (p19229 a b)) (p22794 a b)) (p11015 a b)) (p11013 a b)) (p22193 a b)) (p58489 a b)) rfl
theorem p62904 : (c10208 a b) = (c10357 a b) := tc_col_i a b (p62903 a b) (p62902 a b) rfl
theorem p62905 : (c10357 a b) = (c10208 a b) := tc_sym (p62904 a b)
theorem p62906 : (c10208 a b) = (c10357 a b) := tc_sym (p62905 a b)
theorem p62907 : (c10208 a b) * TCGen.eval a b TCGen.a = (c10000 a b) := tc_cong a b (p62906 a b) (p62901 a b) rfl
theorem p62908 : (c10000 a b) * TCGen.eval a b TCGen.A = (c10208 a b) := tc_inv a b (p62907 a b)
theorem p62909 : (c10208 a b) = (c10357 a b) := tc_sym (p62905 a b)
theorem p62910 : (c10209 a b) = (c10356 a b) := tc_col a b (p62909 a b) (p60481 a b) (p62900 a b)
theorem p62911 : (c10356 a b) = (c10209 a b) := tc_sym (p62910 a b)
theorem p62912 : (c10209 a b) = (c10356 a b) := tc_sym (p62911 a b)
theorem p62913 : (c10209 a b) * TCGen.eval a b TCGen.B = (c10355 a b) := tc_cong a b (p62912 a b) (p62898 a b) rfl
theorem p62914 : (c10355 a b) * TCGen.eval a b TCGen.b = (c10209 a b) := tc_inv a b (p62913 a b)
theorem p62915 : (c10184 a b) * TCGen.eval a b TCGen.a = (c4661 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1253 a b)) (p3743 a b)) (p19536 a b)) (p9021 a b)) (p36860 a b)) (p4380 a b)) (p52996 a b)) (p37323 a b)) (p60292 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1253 a b)) (p3744 a b)) (p3746 a b)) (p6414 a b)) (p6495 a b)) (p6493 a b)) (p23067 a b)) (p53911 a b)) rfl
theorem p62916 : (c10184 a b) = (c5742 a b) := tc_col_i a b (p62915 a b) (p53907 a b) rfl
theorem p62917 : (c5742 a b) = (c10184 a b) := tc_sym (p62916 a b)
theorem p62918 : (c10184 a b) = (c5742 a b) := tc_sym (p62917 a b)
theorem p62919 : (c5742 a b) = (c10184 a b) := tc_sym (p62918 a b)
theorem p62920 : (c5742 a b) * TCGen.eval a b TCGen.b = (c10178 a b) := tc_cong a b (p62919 a b) (p62551 a b) rfl
theorem p62921 : (c10178 a b) * TCGen.eval a b TCGen.B = (c5742 a b) := tc_inv a b (p62920 a b)
theorem p62922 : (c5742 a b) = (c10184 a b) := tc_sym (p62918 a b)
theorem p62923 : (c5742 a b) * TCGen.eval a b TCGen.B = (c7791 a b) := tc_cong a b (p62922 a b) (p60293 a b) rfl
theorem p62924 : (c7791 a b) * TCGen.eval a b TCGen.b = (c5742 a b) := tc_inv a b (p62923 a b)
theorem p62925 : (c10306 a b) * TCGen.eval a b TCGen.b = (c7369 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1259 a b)) (p11354 a b)) (p11427 a b)) (p30580 a b)) (p21680 a b)) (p61900 a b)) (p61915 a b)) (p61917 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1259 a b)) (p11729 a b)) (p31812 a b)) (p28740 a b)) (p23854 a b)) (p5498 a b)) (p31625 a b)) (p5740 a b)) (p32497 a b)) rfl
theorem p62926 : (c7369 a b) * TCGen.eval a b TCGen.B = (c10306 a b) := tc_inv a b (p62925 a b)
theorem p62927 : (c6430 a b) * TCGen.eval a b TCGen.a = (c10355 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1261 a b)) (p3766 a b)) (p3768 a b)) (p10915 a b)) (p10913 a b)) (p10912 a b)) (p40386 a b)) (p40377 a b)) (p41977 a b)) (p41976 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1261 a b)) (p3766 a b)) (p30143 a b)) (p23440 a b)) (p23438 a b)) (p23437 a b)) (p62895 a b)) rfl
theorem p62928 : (c10355 a b) * TCGen.eval a b TCGen.A = (c6430 a b) := tc_inv a b (p62927 a b)
theorem p62929 : (c10355 a b) * TCGen.eval a b TCGen.a = (c9839 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1261 a b)) (p3766 a b)) (p30143 a b)) (p23440 a b)) (p62895 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1261 a b)) (p8556 a b)) (p489 a b)) (p4022 a b)) (p8585 a b)) (p36095 a b)) (p20752 a b)) (p14564 a b)) (p20775 a b)) (p51822 a b)) (p57312 a b)) (p56489 a b)) rfl
theorem p62930 : (c9839 a b) * TCGen.eval a b TCGen.A = (c10355 a b) := tc_inv a b (p62929 a b)
theorem p62931 : (c10190 a b) * TCGen.eval a b TCGen.b = (c10358 a b) := rfl
theorem p62932 : (c10358 a b) * TCGen.eval a b TCGen.B = (c10190 a b) := tc_inv a b (p62931 a b)
theorem p62933 : (c10358 a b) * TCGen.eval a b TCGen.b = (c8770 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1262 a b)) (p3768 a b)) (p25467 a b)) (p24860 a b)) (p9807 a b)) (p60824 a b)) (p60332 a b)) (p62931 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1262 a b)) (p28576 a b)) (p8892 a b)) (p5068 a b)) (p9052 a b)) (p23409 a b)) (p23516 a b)) (p42931 a b)) (p60498 a b)) rfl
theorem p62934 : (c8770 a b) * TCGen.eval a b TCGen.B = (c10358 a b) := tc_inv a b (p62933 a b)
theorem p62935 : (c10213 a b) * TCGen.eval a b TCGen.a = (c10025 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1268 a b)) (p7441 a b)) (p4245 a b)) (p49098 a b)) (p20691 a b)) (p34292 a b)) (p49125 a b)) (p44006 a b)) (p58324 a b)) (p60509 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1268 a b)) (p3798 a b)) (p3807 a b)) (p4353 a b)) (p37946 a b)) (p60339 a b)) (p60331 a b)) rfl
theorem p62936 : (c10213 a b) = (c10026 a b) := tc_col_i a b (p62935 a b) (p58676 a b) rfl
theorem p62937 : (c10026 a b) = (c10213 a b) := tc_sym (p62936 a b)
theorem p62938 : (c10213 a b) = (c10026 a b) := tc_sym (p62937 a b)
theorem p62939 : (c10026 a b) = (c10213 a b) := tc_sym (p62938 a b)
theorem p62940 : (c10026 a b) * TCGen.eval a b TCGen.A = (c8453 a b) := tc_cong a b (p62939 a b) (p60510 a b) rfl
theorem p62941 : (c8453 a b) * TCGen.eval a b TCGen.a = (c10026 a b) := tc_inv a b (p62940 a b)
theorem p62942 : (c10026 a b) = (c10213 a b) := tc_sym (p62938 a b)
theorem p62943 : (c10026 a b) * TCGen.eval a b TCGen.b = (c7287 a b) := tc_cong a b (p62942 a b) (p60511 a b) rfl
theorem p62944 : (c7287 a b) * TCGen.eval a b TCGen.B = (c10026 a b) := tc_inv a b (p62943 a b)
theorem p62945 : (c8075 a b) * TCGen.eval a b TCGen.a = (c8642 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1269 a b)) (p3801 a b)) (p3803 a b)) (p11093 a b)) (p41167 a b)) (p43860 a b)) (p61707 a b)) (p61093 a b)) (p46085 a b)) (p45968 a b)) (p40833 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1269 a b)) (p25989 a b)) (p4353 a b)) (p46429 a b)) (p46412 a b)) (p45117 a b)) rfl
theorem p62946 : (c8075 a b) = (c8740 a b) := tc_col_i a b (p62945 a b) (p46217 a b) rfl
theorem p62947 : (c8740 a b) = (c8075 a b) := tc_sym (p62946 a b)
theorem p62948 : (c8075 a b) = (c8740 a b) := tc_sym (p62947 a b)
theorem p62949 : (c8075 a b) * TCGen.eval a b TCGen.a = (c8642 a b) := tc_cong a b (p62948 a b) (p46216 a b) rfl
theorem p62950 : (c8642 a b) * TCGen.eval a b TCGen.A = (c8075 a b) := tc_inv a b (p62949 a b)
theorem p62951 : (c8075 a b) = (c8740 a b) := tc_sym (p62947 a b)
theorem p62952 : (c8072 a b) = (c8741 a b) := tc_col a b (p62951 a b) (p40831 a b) (p46392 a b)
theorem p62953 : (c8741 a b) = (c8072 a b) := tc_sym (p62952 a b)
theorem p62957 : (c8072 a b) = (c8741 a b) := tc_sym (p62953 a b)
theorem p62958 : (c8073 a b) = (c8738 a b) := tc_col a b (p62957 a b) (p40824 a b) (p46219 a b)
theorem p62959 : (c8738 a b) = (c8073 a b) := tc_sym (p62958 a b)
theorem p62960 : (c8073 a b) = (c8738 a b) := tc_sym (p62959 a b)
theorem p62961 : (c8073 a b) * TCGen.eval a b TCGen.A = (c8617 a b) := tc_cong a b (p62960 a b) (p46211 a b) rfl
theorem p62962 : (c8617 a b) * TCGen.eval a b TCGen.a = (c8073 a b) := tc_inv a b (p62961 a b)
theorem p62963 : (c9986 a b) * TCGen.eval a b TCGen.a = (c8769 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1272 a b)) (p26328 a b)) (p31562 a b)) (p27211 a b)) (p26843 a b)) (p53856 a b)) (p58250 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1272 a b)) (p25990 a b)) (p3800 a b)) (p43213 a b)) (p52273 a b)) (p58856 a b)) rfl
theorem p62964 : (c8769 a b) * TCGen.eval a b TCGen.A = (c9986 a b) := tc_inv a b (p62963 a b)
theorem p62965 : (c8030 a b) * TCGen.eval a b TCGen.a = (c10359 a b) := rfl
theorem p62966 : (c10359 a b) * TCGen.eval a b TCGen.A = (c8030 a b) := tc_inv a b (p62965 a b)
theorem p62967 : (c10359 a b) * TCGen.eval a b TCGen.B = (c10016 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1275 a b)) (p37104 a b)) (p7297 a b)) (p9724 a b)) (p39347 a b)) (p21591 a b)) (p39940 a b)) (p62965 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1275 a b)) (p25995 a b)) (p3802 a b)) (p3800 a b)) (p43213 a b)) (p62813 a b)) (p46472 a b)) (p62841 a b)) (p58497 a b)) rfl
theorem p62969 : (c9931 a b) * TCGen.eval a b TCGen.a = (c10313 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c1287 a b)) (p24861 a b)) (p39673 a b)) (p57628 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1287 a b)) (p3852 a b)) (p4014 a b)) (p28362 a b)) (p54390 a b)) (p57159 a b)) (p57296 a b)) (p62234 a b)) (p61956 a b)) rfl
theorem p62970 : (c10313 a b) * TCGen.eval a b TCGen.A = (c9931 a b) := tc_inv a b (p62969 a b)
theorem p62971 : (c9680 a b) * TCGen.eval a b TCGen.a = (c8835 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1288 a b)) (p3855 a b)) (p3857 a b)) (p54570 a b)) (p54555 a b)) (p54578 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1288 a b)) (p3854 a b)) (p42551 a b)) (p20061 a b)) (p42544 a b)) (p42442 a b)) (p39897 a b)) (p20684 a b)) (p57861 a b)) (p39903 a b)) (p57875 a b)) rfl
theorem p62973 : (c9681 a b) * TCGen.eval a b TCGen.A = (c5777 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1289 a b)) (p3857 a b)) (p54570 a b)) (p54555 a b)) (p57873 a b)) (p57872 a b)) (p54578 a b)) (p54580 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1289 a b)) (p3857 a b)) (p54573 a b)) (p10854 a b)) (p10852 a b)) (p10851 a b)) (p48344 a b)) (p22595 a b)) (p54306 a b)) rfl
theorem p62974 : (c9681 a b) = (c5690 a b) := tc_col_i a b (p62973 a b) (p54307 a b) rfl
theorem p62975 : (c5690 a b) = (c9681 a b) := tc_sym (p62974 a b)
theorem p62976 : (c9681 a b) = (c5690 a b) := tc_sym (p62975 a b)
theorem p62977 : (c5690 a b) = (c9681 a b) := tc_sym (p62976 a b)
theorem p62978 : (c5693 a b) = (c9682 a b) := tc_col a b (p62977 a b) (p30665 a b) (p54582 a b)
theorem p62979 : (c9682 a b) = (c5693 a b) := tc_sym (p62978 a b)
theorem p62980 : (c5690 a b) = (c9681 a b) := tc_sym (p62976 a b)
theorem p62981 : (c4347 a b) = (c9680 a b) := tc_col a b (p62980 a b) (p35932 a b) (p54581 a b)
theorem p62982 : (c9680 a b) = (c4347 a b) := tc_sym (p62981 a b)
theorem p62983 : (c5693 a b) = (c9682 a b) := tc_sym (p62979 a b)
theorem p62984 : (c5693 a b) * TCGen.eval a b TCGen.a = (c9677 a b) := tc_cong a b (p62983 a b) (p54584 a b) rfl
theorem p62985 : (c9677 a b) * TCGen.eval a b TCGen.A = (c5693 a b) := tc_inv a b (p62984 a b)
theorem p62989 : (c4347 a b) = (c9680 a b) := tc_sym (p62982 a b)
theorem p62990 : (c4348 a b) = (c8835 a b) := tc_col a b (p62989 a b) (p14865 a b) (p62971 a b)
theorem p62991 : (c8835 a b) = (c4348 a b) := tc_sym (p62990 a b)
theorem p62992 : (c4347 a b) = (c9680 a b) := tc_sym (p62982 a b)
theorem p62993 : (c4347 a b) * TCGen.eval a b TCGen.A = (c9379 a b) := tc_cong a b (p62992 a b) (p54579 a b) rfl
theorem p62994 : (c9379 a b) * TCGen.eval a b TCGen.a = (c4347 a b) := tc_inv a b (p62993 a b)
theorem p62995 : (c4348 a b) = (c8835 a b) := tc_sym (p62991 a b)
theorem p62996 : (c4348 a b) * TCGen.eval a b TCGen.a = (c7353 a b) := tc_cong a b (p62995 a b) (p57876 a b) rfl
theorem p62997 : (c7353 a b) * TCGen.eval a b TCGen.A = (c4348 a b) := tc_inv a b (p62996 a b)
theorem p62998 : (c4348 a b) = (c8835 a b) := tc_sym (p62991 a b)
theorem p62999 : (c4348 a b) * TCGen.eval a b TCGen.b = (c8271 a b) := tc_cong a b (p62998 a b) (p62701 a b) rfl
theorem p63000 : (c8271 a b) * TCGen.eval a b TCGen.B = (c4348 a b) := tc_inv a b (p62999 a b)
theorem p63001 : (c9950 a b) * TCGen.eval a b TCGen.B = (c7195 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1290 a b)) (p54570 a b)) (p54555 a b)) (p57873 a b)) (p39453 a b)) (p32196 a b)) (p39446 a b)) (p21750 a b)) (p21769 a b)) (p38007 a b)) (p54327 a b)) (p57962 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1290 a b)) (p3859 a b)) (p30502 a b)) (p30525 a b)) (p30527 a b)) rfl
theorem p63002 : (c7195 a b) * TCGen.eval a b TCGen.b = (c9950 a b) := tc_inv a b (p63001 a b)
theorem p63003 : (c10303 a b) * TCGen.eval a b TCGen.B = (c10360 a b) := rfl
theorem p63004 : (c10360 a b) * TCGen.eval a b TCGen.b = (c10303 a b) := tc_inv a b (p63003 a b)
theorem p63005 : (c10360 a b) * TCGen.eval a b TCGen.B = (c10305 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1291 a b)) (p30502 a b)) (p30525 a b)) (p39828 a b)) (p62041 a b)) (p63003 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1291 a b)) (p3861 a b)) (p3894 a b)) (p10854 a b)) (p42646 a b)) (p61707 a b)) (p61920 a b)) rfl
theorem p63006 : (c10305 a b) * TCGen.eval a b TCGen.b = (c10360 a b) := tc_inv a b (p63005 a b)
theorem p63007 : (c10031 a b) * TCGen.eval a b TCGen.b = (c8224 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1302 a b)) (p3897 a b)) (p58837 a b)) (p16955 a b)) (p4444 a b)) (p50087 a b)) (p16712 a b)) (p50109 a b)) (p44511 a b)) (p10331 a b)) (p36975 a b)) (p62826 a b)) (p62828 a b)) (p58723 a b)) (path_step a b (path_step a b (path_nil a b (c1302 a b)) (p4354 a b)) (p47700 a b)) rfl
theorem p63008 : (c10031 a b) = (c10216 a b) := tc_col_i a b (p63007 a b) (p60572 a b) rfl
theorem p63009 : (c10216 a b) = (c10031 a b) := tc_sym (p63008 a b)
theorem p63010 : (c10031 a b) = (c10216 a b) := tc_sym (p63009 a b)
theorem p63011 : (c10031 a b) * TCGen.eval a b TCGen.b = (c8224 a b) := tc_cong a b (p63010 a b) (p60571 a b) rfl
theorem p63012 : (c8224 a b) * TCGen.eval a b TCGen.B = (c10031 a b) := tc_inv a b (p63011 a b)
theorem p63013 : (c10031 a b) = (c10216 a b) := tc_sym (p63009 a b)
theorem p63014 : (c10031 a b) * TCGen.eval a b TCGen.B = (c10215 a b) := tc_cong a b (p63013 a b) (p60570 a b) rfl
theorem p63015 : (c10215 a b) * TCGen.eval a b TCGen.b = (c10031 a b) := tc_inv a b (p63014 a b)
theorem p63016 : (c10214 a b) * TCGen.eval a b TCGen.a = (c10164 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1302 a b)) (p3897 a b)) (p58837 a b)) (p45980 a b)) (p40830 a b)) (p62949 a b)) (p45479 a b)) (p46375 a b)) (p46380 a b)) (p38103 a b)) (p39578 a b)) (p39580 a b)) (p60524 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1302 a b)) (p4354 a b)) (p58853 a b)) (p60216 a b)) rfl
theorem p63017 : (c10164 a b) * TCGen.eval a b TCGen.A = (c10214 a b) := tc_inv a b (p63016 a b)
theorem p63018 : (c9464 a b) * TCGen.eval a b TCGen.a = (c9870 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1303 a b)) (p48962 a b)) (p46340 a b)) (p53993 a b)) (p53971 a b)) (p20657 a b)) (p2204 a b)) (p38111 a b)) (p51006 a b)) (p54048 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1303 a b)) (p3899 a b)) (p60560 a b)) (p30536 a b)) (p61367 a b)) (p60565 a b)) (p56800 a b)) rfl
theorem p63019 : (c9870 a b) * TCGen.eval a b TCGen.A = (c9464 a b) := tc_inv a b (p63018 a b)
theorem p63020 : (c10193 a b) * TCGen.eval a b TCGen.a = (c9388 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1309 a b)) (p22173 a b)) (p22175 a b)) (p28429 a b)) (p36524 a b)) (p32224 a b)) (p60467 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1309 a b)) (p4694 a b)) (p4726 a b)) (p28439 a b)) (p46344 a b)) (p51529 a b)) rfl
theorem p63021 : (c9388 a b) * TCGen.eval a b TCGen.A = (c10193 a b) := tc_inv a b (p63020 a b)
theorem p63022 : (c9388 a b) * TCGen.eval a b TCGen.B = (c9386 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1309 a b)) (p22173 a b)) (p10826 a b)) (p39663 a b)) (p36524 a b)) (p57431 a b)) (p60391 a b)) (p63020 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1309 a b)) (p3913 a b)) (p14584 a b)) (p28439 a b)) (p51523 a b)) rfl
theorem p63023 : (c9388 a b) = (c9387 a b) := tc_col_i a b (p63022 a b) (p51525 a b) rfl
theorem p63024 : (c9387 a b) = (c9388 a b) := tc_sym (p63023 a b)
theorem p63025 : (c9388 a b) = (c9387 a b) := tc_sym (p63024 a b)
theorem p63026 : (c9387 a b) = (c9388 a b) := tc_sym (p63025 a b)
theorem p63027 : (c9243 a b) = (c9383 a b) := tc_col a b (p63026 a b) (p60052 a b) (p51531 a b)
theorem p63028 : (c9383 a b) = (c9243 a b) := tc_sym (p63027 a b)
theorem p63029 : (c9387 a b) = (c9388 a b) := tc_sym (p63025 a b)
theorem p63030 : (c9387 a b) * TCGen.eval a b TCGen.A = (c10193 a b) := tc_cong a b (p63029 a b) (p63021 a b) rfl
theorem p63031 : (c10193 a b) * TCGen.eval a b TCGen.a = (c9387 a b) := tc_inv a b (p63030 a b)
theorem p63032 : (c9387 a b) = (c9388 a b) := tc_sym (p63025 a b)
theorem p63033 : (c9387 a b) * TCGen.eval a b TCGen.b = (c8753 a b) := tc_cong a b (p63032 a b) (p51530 a b) rfl
theorem p63034 : (c8753 a b) * TCGen.eval a b TCGen.B = (c9387 a b) := tc_inv a b (p63033 a b)
theorem p63035 : (c9243 a b) = (c9383 a b) := tc_sym (p63028 a b)
theorem p63036 : (c4814 a b) = (c9382 a b) := tc_col a b (p63035 a b) (p60054 a b) (p51514 a b)
theorem p63037 : (c9382 a b) = (c4814 a b) := tc_sym (p63036 a b)
theorem p63038 : (c9243 a b) = (c9383 a b) := tc_sym (p63028 a b)
theorem p63039 : (c9243 a b) * TCGen.eval a b TCGen.B = (c8065 a b) := tc_cong a b (p63038 a b) (p51515 a b) rfl
theorem p63040 : (c8065 a b) * TCGen.eval a b TCGen.b = (c9243 a b) := tc_inv a b (p63039 a b)
theorem p63041 : (c4814 a b) = (c9382 a b) := tc_sym (p63037 a b)
theorem p63042 : (c9369 a b) = (c9381 a b) := tc_col a b (p63041 a b) (p51426 a b) (p51512 a b)
theorem p63043 : (c9381 a b) = (c9369 a b) := tc_sym (p63042 a b)
theorem p63044 : (c9369 a b) = (c9381 a b) := tc_sym (p63043 a b)
theorem p63045 : (c9385 a b) = (c9380 a b) := tc_col a b (p63044 a b) (p51520 a b) (p51510 a b)
theorem p63046 : (c9380 a b) = (c9385 a b) := tc_sym (p63045 a b)
theorem p63047 : (c9385 a b) = (c9380 a b) := tc_sym (p63046 a b)
theorem p63048 : (c9380 a b) = (c9385 a b) := tc_sym (p63047 a b)
theorem p63049 : (c9380 a b) * TCGen.eval a b TCGen.B = (c9369 a b) := tc_cong a b (p63048 a b) (p51521 a b) rfl
theorem p63051 : (c10045 a b) * TCGen.eval a b TCGen.a = (c10344 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1310 a b)) (p4471 a b)) (p4738 a b)) (p45632 a b)) (p41487 a b)) (p58792 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1310 a b)) (p3914 a b)) (p4694 a b)) (p34231 a b)) (p9441 a b)) (p35672 a b)) (p35483 a b)) (p33741 a b)) (p62276 a b)) (p34202 a b)) (p62665 a b)) rfl
theorem p63052 : (c10344 a b) * TCGen.eval a b TCGen.A = (c10045 a b) := tc_inv a b (p63051 a b)
theorem p63053 : (c10344 a b) * TCGen.eval a b TCGen.B = (c10345 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1310 a b)) (p4471 a b)) (p4738 a b)) (p45641 a b)) (p41484 a b)) (p58792 a b)) (p63051 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1310 a b)) (p14584 a b)) (p4727 a b)) (p34231 a b)) (p9441 a b)) (p9439 a b)) (p36057 a b)) (p33741 a b)) (p62276 a b)) (p62737 a b)) rfl
theorem p63054 : (c10345 a b) * TCGen.eval a b TCGen.b = (c10344 a b) := tc_inv a b (p63053 a b)
theorem p63055 : (c7391 a b) * TCGen.eval a b TCGen.a = (c9544 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1312 a b)) (p3919 a b)) (p32639 a b)) (p50717 a b)) (p50596 a b)) (p32663 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1312 a b)) (p3918 a b)) (p54020 a b)) (p54010 a b)) (p53999 a b)) (p54004 a b)) (p49436 a b)) (p53255 a b)) (p52331 a b)) (p52963 a b)) (p61743 a b)) rfl
theorem p63056 : (c9544 a b) * TCGen.eval a b TCGen.A = (c7391 a b) := tc_inv a b (p63055 a b)
theorem p63057 : (c9235 a b) * TCGen.eval a b TCGen.b = (c2857 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1313 a b)) (p32639 a b)) (p50717 a b)) (p50596 a b)) (p32663 a b)) (p50606 a b)) (p29881 a b)) (p62320 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1313 a b)) (p55066 a b)) (p43402 a b)) (p51420 a b)) (p39152 a b)) rfl
theorem p63058 : (c9235 a b) = (c9380 a b) := tc_col_i a b (p63057 a b) (p51507 a b) rfl
theorem p63059 : (c9380 a b) = (c9235 a b) := tc_sym (p63058 a b)
theorem p63060 : (c9235 a b) = (c9380 a b) := tc_sym (p63059 a b)
theorem p63061 : (c9235 a b) * TCGen.eval a b TCGen.a = (c7025 a b) := tc_cong a b (p63060 a b) (p62742 a b) rfl
theorem p63062 : (c7025 a b) * TCGen.eval a b TCGen.A = (c9235 a b) := tc_inv a b (p63061 a b)
theorem p63063 : (c9235 a b) = (c9380 a b) := tc_sym (p63059 a b)
theorem p63064 : (c9235 a b) * TCGen.eval a b TCGen.b = (c2857 a b) := tc_cong a b (p63063 a b) (p51508 a b) rfl
theorem p63065 : (c2857 a b) * TCGen.eval a b TCGen.B = (c9235 a b) := tc_inv a b (p63064 a b)
theorem p63066 : (c9235 a b) = (c9380 a b) := tc_sym (p63059 a b)
theorem p63067 : (c9234 a b) = (c9369 a b) := tc_col a b (p63066 a b) (p50168 a b) (p63049 a b)
theorem p63068 : (c9369 a b) = (c9234 a b) := tc_sym (p63067 a b)
theorem p63069 : (c9234 a b) = (c9369 a b) := tc_sym (p63068 a b)
theorem p63070 : (c9234 a b) * TCGen.eval a b TCGen.a = (c4814 a b) := tc_cong a b (p63069 a b) (p51425 a b) rfl
theorem p63071 : (c4814 a b) * TCGen.eval a b TCGen.A = (c9234 a b) := tc_inv a b (p63070 a b)
theorem p63075 : (c9234 a b) = (c9369 a b) := tc_sym (p63068 a b)
theorem p63076 : (c9234 a b) * TCGen.eval a b TCGen.B = (c3833 a b) := tc_cong a b (p63075 a b) (p51422 a b) rfl
theorem p63077 : (c3833 a b) * TCGen.eval a b TCGen.b = (c9234 a b) := tc_inv a b (p63076 a b)
theorem p63078 : (c7391 a b) * TCGen.eval a b TCGen.B = (c9228 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1313 a b)) (p32639 a b)) (p10818 a b)) (p32661 a b)) (p32663 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1313 a b)) (p3921 a b)) (p55069 a b)) (p51420 a b)) (p63077 a b)) (p50167 a b)) (p62321 a b)) (p62323 a b)) rfl
theorem p63079 : (c9228 a b) * TCGen.eval a b TCGen.b = (c7391 a b) := tc_inv a b (p63078 a b)
theorem p63080 : (c10215 a b) * TCGen.eval a b TCGen.a = (c10361 a b) := rfl
theorem p63081 : (c10361 a b) * TCGen.eval a b TCGen.A = (c10215 a b) := tc_inv a b (p63080 a b)
theorem p63082 : (c10361 a b) * TCGen.eval a b TCGen.b = (c5737 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1322 a b)) (p31305 a b)) (p34265 a b)) (p4320 a b)) (p4030 a b)) (p51016 a b)) (p57610 a b)) (p58723 a b)) (p63014 a b)) (p63080 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1322 a b)) (p3943 a b)) (p11074 a b)) (p31287 a b)) (p22860 a b)) (p23028 a b)) (p23030 a b)) rfl
theorem p63084 : (c10193 a b) * TCGen.eval a b TCGen.A = (c10362 a b) := rfl
theorem p63085 : (c10362 a b) * TCGen.eval a b TCGen.a = (c10193 a b) := tc_inv a b (p63084 a b)
theorem p63087 : (c9740 a b) * TCGen.eval a b TCGen.a = (c10363 a b) := rfl
theorem p63088 : (c10363 a b) * TCGen.eval a b TCGen.A = (c9740 a b) := tc_inv a b (p63087 a b)
theorem p63089 : (c10363 a b) * TCGen.eval a b TCGen.b = (c6206 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1346 a b)) (p4362 a b)) (p31564 a b)) (p61051 a b)) (p63087 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1346 a b)) (p4041 a b)) (p4032 a b)) (p4321 a b)) (p34264 a b)) (p38596 a b)) (p57788 a b)) (p57731 a b)) rfl
theorem p63091 : (c10363 a b) * TCGen.eval a b TCGen.B = (c6446 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1346 a b)) (p4362 a b)) (p58823 a b)) (p55401 a b)) (p63087 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1346 a b)) (p34178 a b)) (p4029 a b)) (p4321 a b)) (p4319 a b)) (p33287 a b)) (p57788 a b)) (p25891 a b)) rfl
theorem p63093 : (c10030 a b) * TCGen.eval a b TCGen.a = (c7163 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1368 a b)) (p30192 a b)) (p9830 a b)) (p29870 a b)) (p29872 a b)) (p8922 a b)) (p9218 a b)) (p23700 a b)) (p23726 a b)) (p30539 a b)) (p61683 a b)) (p61561 a b)) (p58722 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1368 a b)) (p4105 a b)) (p25043 a b)) (p30429 a b)) rfl
theorem p63094 : (c10030 a b) = (c7164 a b) := tc_col_i a b (p63093 a b) (p30426 a b) rfl
theorem p63095 : (c7164 a b) = (c10030 a b) := tc_sym (p63094 a b)
theorem p63096 : (c10030 a b) = (c7164 a b) := tc_sym (p63095 a b)
theorem p63097 : (c7164 a b) = (c10030 a b) := tc_sym (p63096 a b)
theorem p63098 : (c7164 a b) * TCGen.eval a b TCGen.A = (c3961 a b) := tc_cong a b (p63097 a b) (p58720 a b) rfl
theorem p63099 : (c3961 a b) * TCGen.eval a b TCGen.a = (c7164 a b) := tc_inv a b (p63098 a b)
theorem p63100 : (c7164 a b) = (c10030 a b) := tc_sym (p63096 a b)
theorem p63101 : (c7164 a b) * TCGen.eval a b TCGen.b = (c9979 a b) := tc_cong a b (p63100 a b) (p58721 a b) rfl
theorem p63102 : (c9979 a b) * TCGen.eval a b TCGen.B = (c7164 a b) := tc_inv a b (p63101 a b)
theorem p63103 : (c9439 a b) * TCGen.eval a b TCGen.a = (c10029 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1373 a b)) (p4115 a b)) (p45782 a b)) (p53011 a b)) (p16867 a b)) (p36534 a b)) (p9668 a b)) (p16846 a b)) (p52165 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1373 a b)) (p4114 a b)) (p52263 a b)) (p58727 a b)) (p58353 a b)) (p59203 a b)) (p58707 a b)) (p58709 a b)) rfl
theorem p63104 : (c10029 a b) * TCGen.eval a b TCGen.A = (c9439 a b) := tc_inv a b (p63103 a b)
theorem p63105 : (c10028 a b) * TCGen.eval a b TCGen.B = (c10364 a b) := rfl
theorem p63106 : (c10364 a b) * TCGen.eval a b TCGen.b = (c10028 a b) := tc_inv a b (p63105 a b)
theorem p63107 : (c10364 a b) * TCGen.eval a b TCGen.B = (c9988 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1373 a b)) (p4115 a b)) (p45782 a b)) (p34424 a b)) (p34426 a b)) (p36534 a b)) (p9668 a b)) (p16959 a b)) (p52162 a b)) (p63103 a b)) (p58710 a b)) (p63105 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1373 a b)) (p52234 a b)) (p52260 a b)) (p58727 a b)) (p58353 a b)) rfl
theorem p63108 : (c9988 a b) * TCGen.eval a b TCGen.b = (c10364 a b) := tc_inv a b (p63107 a b)
theorem p63109 : (c10123 a b) * TCGen.eval a b TCGen.B = (c9159 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1374 a b)) (p45782 a b)) (p39586 a b)) (p39588 a b)) (p48561 a b)) (p52492 a b)) (p59442 a b)) (p59702 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1374 a b)) (p31593 a b)) (p27507 a b)) (p7440 a b)) (p43213 a b)) (p62813 a b)) (p46473 a b)) (p62964 a b)) (p58244 a b)) rfl
theorem p63110 : (c10123 a b) = (c10011 a b) := tc_col_i a b (p63109 a b) (p58466 a b) rfl
theorem p63111 : (c10011 a b) = (c10123 a b) := tc_sym (p63110 a b)
theorem p63112 : (c10123 a b) = (c10011 a b) := tc_sym (p63111 a b)
theorem p63113 : (c10011 a b) = (c10123 a b) := tc_sym (p63112 a b)
theorem p63114 : (c10012 a b) = (c9518 a b) := tc_col a b (p63113 a b) (p58468 a b) (p59810 a b)
theorem p63115 : (c9518 a b) = (c10012 a b) := tc_sym (p63114 a b)
theorem p63116 : (c10012 a b) = (c9518 a b) := tc_sym (p63115 a b)
theorem p63117 : (c10011 a b) = (c10123 a b) := tc_sym (p63112 a b)
theorem p63118 : (c10011 a b) * TCGen.eval a b TCGen.b = (c8954 a b) := tc_cong a b (p63117 a b) (p59701 a b) rfl
theorem p63119 : (c8954 a b) * TCGen.eval a b TCGen.B = (c10011 a b) := tc_inv a b (p63118 a b)
theorem p63120 : (c9518 a b) = (c10012 a b) := tc_sym (p63116 a b)
theorem p63121 : (c9518 a b) * TCGen.eval a b TCGen.A = (c10011 a b) := tc_cong a b (p63120 a b) (p58469 a b) rfl
theorem p63122 : (c10011 a b) * TCGen.eval a b TCGen.a = (c9518 a b) := tc_inv a b (p63121 a b)
theorem p63123 : (c9518 a b) = (c10012 a b) := tc_sym (p63116 a b)
theorem p63124 : (c9432 a b) = (c10013 a b) := tc_col a b (p63123 a b) (p58084 a b) (p58470 a b)
theorem p63125 : (c10013 a b) = (c9432 a b) := tc_sym (p63124 a b)
theorem p63126 : (c9432 a b) = (c10013 a b) := tc_sym (p63125 a b)
theorem p63127 : (c9433 a b) = (c10014 a b) := tc_col a b (p63126 a b) (p52144 a b) (p58472 a b)
theorem p63128 : (c10014 a b) = (c9433 a b) := tc_sym (p63127 a b)
theorem p63129 : (c9433 a b) = (c10014 a b) := tc_sym (p63128 a b)
theorem p63130 : (c9433 a b) * TCGen.eval a b TCGen.b = (c4525 a b) := tc_cong a b (p63129 a b) (p58474 a b) rfl
theorem p63131 : (c4525 a b) * TCGen.eval a b TCGen.B = (c9433 a b) := tc_inv a b (p63130 a b)
theorem p63132 : (c10011 a b) * TCGen.eval a b TCGen.A = (c10365 a b) := rfl
theorem p63133 : (c10365 a b) * TCGen.eval a b TCGen.a = (c10011 a b) := tc_inv a b (p63132 a b)
theorem p63134 : (c10365 a b) * TCGen.eval a b TCGen.B = (c10222 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1379 a b)) (p57745 a b)) (p27522 a b)) (p24213 a b)) (p24211 a b)) (p57714 a b)) (p58248 a b)) (p58240 a b)) (p33250 a b)) (p49423 a b)) (p58466 a b)) (p63132 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1379 a b)) (p62455 a b)) (p62451 a b)) (p62528 a b)) (p60697 a b)) rfl
theorem p63135 : (c10222 a b) * TCGen.eval a b TCGen.b = (c10365 a b) := tc_inv a b (p63134 a b)
theorem p63136 : (c6857 a b) * TCGen.eval a b TCGen.A = (c10366 a b) := rfl
theorem p63137 : (c10366 a b) * TCGen.eval a b TCGen.a = (c6857 a b) := tc_inv a b (p63136 a b)
theorem p63139 : (c6427 a b) * TCGen.eval a b TCGen.A = (c10367 a b) := rfl
theorem p63140 : (c10367 a b) * TCGen.eval a b TCGen.a = (c6427 a b) := tc_inv a b (p63139 a b)
theorem p63142 : (c10358 a b) * TCGen.eval a b TCGen.a = (c10368 a b) := rfl
theorem p63143 : (c10368 a b) * TCGen.eval a b TCGen.A = (c10358 a b) := tc_inv a b (p63142 a b)
theorem p63144 : (c10368 a b) * TCGen.eval a b TCGen.a = (c10214 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1402 a b)) (p4187 a b)) (p4362 a b)) (p43209 a b)) (p48750 a b)) (p9810 a b)) (p60824 a b)) (p60332 a b)) (p62931 a b)) (p63142 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1402 a b)) (p34198 a b)) (p47700 a b)) (p42043 a b)) (p45031 a b)) (p60216 a b)) (p63017 a b)) rfl
theorem p63145 : (c10214 a b) * TCGen.eval a b TCGen.A = (c10368 a b) := tc_inv a b (p63144 a b)
theorem p63146 : (c10363 a b) * TCGen.eval a b TCGen.a = (c7061 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1402 a b)) (p4187 a b)) (p4362 a b)) (p31564 a b)) (p61051 a b)) (p63087 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1402 a b)) (p34198 a b)) (p4355 a b)) (p42478 a b)) (p46339 a b)) (p45559 a b)) (p48783 a b)) (p48779 a b)) (p46233 a b)) (p60494 a b)) (p61412 a b)) rfl
theorem p63147 : (c10363 a b) = (c10304 a b) := tc_col_i a b (p63146 a b) (p61906 a b) rfl
theorem p63148 : (c10304 a b) = (c10363 a b) := tc_sym (p63147 a b)
theorem p63149 : (c10363 a b) = (c10304 a b) := tc_sym (p63148 a b)
theorem p63150 : (c10304 a b) = (c10363 a b) := tc_sym (p63149 a b)
theorem p63151 : (c10304 a b) * TCGen.eval a b TCGen.A = (c9740 a b) := tc_cong a b (p63150 a b) (p63088 a b) rfl
theorem p63152 : (c9740 a b) * TCGen.eval a b TCGen.a = (c10304 a b) := tc_inv a b (p63151 a b)
theorem p63153 : (c10304 a b) = (c10363 a b) := tc_sym (p63149 a b)
theorem p63154 : (c10304 a b) * TCGen.eval a b TCGen.b = (c6206 a b) := tc_cong a b (p63153 a b) (p63089 a b) rfl
theorem p63155 : (c6206 a b) * TCGen.eval a b TCGen.B = (c10304 a b) := tc_inv a b (p63154 a b)
theorem p63156 : (c10304 a b) = (c10363 a b) := tc_sym (p63149 a b)
theorem p63157 : (c10304 a b) * TCGen.eval a b TCGen.B = (c6446 a b) := tc_cong a b (p63156 a b) (p63091 a b) rfl
theorem p63158 : (c6446 a b) * TCGen.eval a b TCGen.b = (c10304 a b) := tc_inv a b (p63157 a b)
theorem p63159 : (c6555 a b) * TCGen.eval a b TCGen.b = (c10369 a b) := rfl
theorem p63160 : (c10369 a b) * TCGen.eval a b TCGen.B = (c6555 a b) := tc_inv a b (p63159 a b)
theorem p63161 : (c10369 a b) * TCGen.eval a b TCGen.b = (c10370 a b) := rfl
theorem p63163 : (c10370 a b) * TCGen.eval a b TCGen.a = (c7005 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1403 a b)) (p43119 a b)) (p4590 a b)) (p46404 a b)) (p45117 a b)) (p62263 a b)) (p26281 a b)) (p63159 a b)) (p63161 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1403 a b)) (p45311 a b)) (p45313 a b)) (p57471 a b)) (p57658 a b)) (p60995 a b)) (p27976 a b)) (p27974 a b)) rfl
theorem p63165 : (c6555 a b) * TCGen.eval a b TCGen.a = (c8075 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1404 a b)) (p4201 a b)) (p4219 a b)) (p4221 a b)) (p21075 a b)) (p41813 a b)) (p26279 a b)) (p26281 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1404 a b)) (p4446 a b)) (p16954 a b)) (p45980 a b)) (p40830 a b)) rfl
theorem p63166 : (c6555 a b) = (c8984 a b) := tc_col_i a b (p63165 a b) (p47870 a b) rfl
theorem p63167 : (c8984 a b) = (c6555 a b) := tc_sym (p63166 a b)
theorem p63168 : (c6555 a b) = (c8984 a b) := tc_sym (p63167 a b)
theorem p63169 : (c6555 a b) * TCGen.eval a b TCGen.a = (c8075 a b) := tc_cong a b (p63168 a b) (p47871 a b) rfl
theorem p63170 : (c8075 a b) * TCGen.eval a b TCGen.A = (c6555 a b) := tc_inv a b (p63169 a b)
theorem p63171 : (c6555 a b) = (c8984 a b) := tc_sym (p63167 a b)
theorem p63172 : (c10369 a b) = (c4921 a b) := tc_col a b (p63171 a b) (p63159 a b) (p60184 a b)
theorem p63173 : (c4921 a b) = (c10369 a b) := tc_sym (p63172 a b)
theorem p63174 : (c10369 a b) = (c4921 a b) := tc_sym (p63173 a b)
theorem p63175 : (c4921 a b) = (c10369 a b) := tc_sym (p63174 a b)
theorem p63176 : (c4922 a b) = (c10370 a b) := tc_col a b (p63175 a b) (p16817 a b) (p63161 a b)
theorem p63177 : (c10370 a b) = (c4922 a b) := tc_sym (p63176 a b)
theorem p63178 : (c4921 a b) = (c10369 a b) := tc_sym (p63174 a b)
theorem p63179 : (c4921 a b) * TCGen.eval a b TCGen.B = (c6555 a b) := tc_cong a b (p63178 a b) (p63160 a b) rfl
theorem p63180 : (c6555 a b) * TCGen.eval a b TCGen.b = (c4921 a b) := tc_inv a b (p63179 a b)
theorem p63181 : (c4922 a b) = (c10370 a b) := tc_sym (p63177 a b)
theorem p63182 : (c4923 a b) = (c7005 a b) := tc_col a b (p63181 a b) (p16819 a b) (p63163 a b)
theorem p63183 : (c7005 a b) = (c4923 a b) := tc_sym (p63182 a b)
theorem p63184 : (c4923 a b) = (c7005 a b) := tc_sym (p63183 a b)
theorem p63185 : (c7853 a b) = (c7006 a b) := tc_col a b (p63184 a b) (p62241 a b) (p27973 a b)
theorem p63186 : (c7006 a b) = (c7853 a b) := tc_sym (p63185 a b)
theorem p63187 : (c7853 a b) = (c7006 a b) := tc_sym (p63186 a b)
theorem p63188 : (c4923 a b) = (c7005 a b) := tc_sym (p63183 a b)
theorem p63189 : (c4923 a b) * TCGen.eval a b TCGen.B = (c7004 a b) := tc_cong a b (p63188 a b) (p27972 a b) rfl
theorem p63190 : (c7004 a b) * TCGen.eval a b TCGen.b = (c4923 a b) := tc_inv a b (p63189 a b)
theorem p63191 : (c7006 a b) = (c7853 a b) := tc_sym (p63187 a b)
theorem p63192 : (c7006 a b) * TCGen.eval a b TCGen.a = (c7854 a b) := tc_cong a b (p63191 a b) (p37591 a b) rfl
theorem p63193 : (c7854 a b) * TCGen.eval a b TCGen.A = (c7006 a b) := tc_inv a b (p63192 a b)
theorem p63194 : (c7006 a b) = (c7853 a b) := tc_sym (p63187 a b)
theorem p63195 : (c7006 a b) * TCGen.eval a b TCGen.A = (c4923 a b) := tc_cong a b (p63194 a b) (p62242 a b) rfl
theorem p63196 : (c4923 a b) * TCGen.eval a b TCGen.a = (c7006 a b) := tc_inv a b (p63195 a b)
theorem p63197 : (c7006 a b) = (c7853 a b) := tc_sym (p63187 a b)
theorem p63198 : (c7006 a b) * TCGen.eval a b TCGen.B = (c7852 a b) := tc_cong a b (p63197 a b) (p37590 a b) rfl
theorem p63199 : (c7852 a b) * TCGen.eval a b TCGen.b = (c7006 a b) := tc_inv a b (p63198 a b)
theorem p63200 : (c7287 a b) * TCGen.eval a b TCGen.b = (c10029 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1404 a b)) (p4201 a b)) (p4219 a b)) (p31600 a b)) (p4508 a b)) (p31758 a b)) (p31929 a b)) (p49924 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1404 a b)) (p4446 a b)) (p16954 a b)) (p45980 a b)) (p40823 a b)) (p52162 a b)) (p58714 a b)) (p58712 a b)) (p58709 a b)) rfl
theorem p63201 : (c10029 a b) * TCGen.eval a b TCGen.B = (c7287 a b) := tc_inv a b (p63200 a b)
theorem p63202 : (c8557 a b) * TCGen.eval a b TCGen.a = (c6857 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1405 a b)) (p31600 a b)) (p4491 a b)) (p4456 a b)) (p9516 a b)) (p50087 a b)) (p16713 a b)) (p50080 a b)) (p51638 a b)) (p51442 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1405 a b)) (p4227 a b)) (p24970 a b)) (p30025 a b)) (p32606 a b)) (p28630 a b)) (p61553 a b)) rfl
theorem p63203 : (c8557 a b) = (c10366 a b) := tc_col_i a b (p63202 a b) (p63136 a b) rfl
theorem p63204 : (c10366 a b) = (c8557 a b) := tc_sym (p63203 a b)
theorem p63205 : (c8557 a b) = (c10366 a b) := tc_sym (p63204 a b)
theorem p63206 : (c8557 a b) * TCGen.eval a b TCGen.a = (c6857 a b) := tc_cong a b (p63205 a b) (p63137 a b) rfl
theorem p63207 : (c6857 a b) * TCGen.eval a b TCGen.A = (c8557 a b) := tc_inv a b (p63206 a b)
theorem p63208 : (c9585 a b) * TCGen.eval a b TCGen.a = (c6730 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1408 a b)) (p30002 a b)) (p29355 a b)) (p29351 a b)) (p23816 a b)) (p13804 a b)) (p53599 a b)) (p21824 a b)) (p53647 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1408 a b)) (p24970 a b)) (p24966 a b)) (p4169 a b)) (p12154 a b)) (p28310 a b)) (p26843 a b)) (p27133 a b)) rfl
theorem p63209 : (c6730 a b) * TCGen.eval a b TCGen.A = (c9585 a b) := tc_inv a b (p63208 a b)
theorem p63210 : (c10164 a b) * TCGen.eval a b TCGen.a = (c10358 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1423 a b)) (p4284 a b)) (p39304 a b)) (p39283 a b)) (p60219 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1423 a b)) (p39310 a b)) (p8394 a b)) (p39318 a b)) (p9285 a b)) (p9283 a b)) (p53062 a b)) (p53064 a b)) (p39726 a b)) (p39724 a b)) (p46477 a b)) (p62934 a b)) rfl
theorem p63211 : (c10358 a b) * TCGen.eval a b TCGen.A = (c10164 a b) := tc_inv a b (p63210 a b)
theorem p63212 : (c10301 a b) * TCGen.eval a b TCGen.a = (c10300 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c1434 a b)) (p4308 a b)) (p33288 a b)) (p61852 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1434 a b)) (p40463 a b)) (p37533 a b)) (p16491 a b)) (p37542 a b)) (p23930 a b)) (p48705 a b)) (p37773 a b)) (p61844 a b)) rfl
theorem p63213 : (c10300 a b) * TCGen.eval a b TCGen.A = (c10301 a b) := tc_inv a b (p63212 a b)
theorem p63214 : (c10359 a b) * TCGen.eval a b TCGen.a = (c7167 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1434 a b)) (p4308 a b)) (p33288 a b)) (p53533 a b)) (p39940 a b)) (p62965 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1434 a b)) (p4307 a b)) (p19628 a b)) (p8708 a b)) (p8574 a b)) (p8572 a b)) (p8671 a b)) (p38314 a b)) (p5205 a b)) (p56082 a b)) (p30436 a b)) rfl
theorem p63215 : (c10359 a b) = (c10246 a b) := tc_col_i a b (p63214 a b) (p61135 a b) rfl
theorem p63216 : (c10246 a b) = (c10359 a b) := tc_sym (p63215 a b)
theorem p63217 : (c10359 a b) = (c10246 a b) := tc_sym (p63216 a b)
theorem p63218 : (c10246 a b) = (c10359 a b) := tc_sym (p63217 a b)
theorem p63219 : (c10246 a b) * TCGen.eval a b TCGen.A = (c8030 a b) := tc_cong a b (p63218 a b) (p62966 a b) rfl
theorem p63220 : (c8030 a b) * TCGen.eval a b TCGen.a = (c10246 a b) := tc_inv a b (p63219 a b)
theorem p63221 : (c10246 a b) = (c10359 a b) := tc_sym (p63217 a b)
theorem p63222 : (c10246 a b) * TCGen.eval a b TCGen.B = (c10016 a b) := tc_cong a b (p63221 a b) (p62967 a b) rfl
theorem p63223 : (c10016 a b) * TCGen.eval a b TCGen.b = (c10246 a b) := tc_inv a b (p63222 a b)
theorem p63224 : (c10300 a b) * TCGen.eval a b TCGen.B = (c7450 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1434 a b)) (p4308 a b)) (p33288 a b)) (p61852 a b)) (p61850 a b)) (p61849 a b)) (p63212 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1434 a b)) (p4308 a b)) (p32998 a b)) (p32979 a b)) (p40549 a b)) (p40550 a b)) (p32977 a b)) (p32975 a b)) (p62570 a b)) (p62569 a b)) rfl
theorem p63225 : (c7450 a b) * TCGen.eval a b TCGen.b = (c10300 a b) := tc_inv a b (p63224 a b)
theorem p63226 : (c10300 a b) * TCGen.eval a b TCGen.b = (c4064 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1435 a b)) (p33288 a b)) (p53533 a b)) (p39940 a b)) (p62176 a b)) (p63212 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1435 a b)) (p4310 a b)) (p35160 a b)) (p35020 a b)) (p32979 a b)) (p40516 a b)) (p41981 a b)) (p41979 a b)) (p32975 a b)) (p32973 a b)) (p48280 a b)) rfl
theorem p63227 : (c4064 a b) * TCGen.eval a b TCGen.B = (c10300 a b) := tc_inv a b (p63226 a b)
theorem p63228 : (c10163 a b) * TCGen.eval a b TCGen.a = (c10297 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c1438 a b)) (p4316 a b)) (p56870 a b)) (p60215 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1438 a b)) (p38549 a b)) (p60448 a b)) (p44794 a b)) (p58876 a b)) (p62049 a b)) (p27479 a b)) (p28152 a b)) (p61830 a b)) rfl
theorem p63229 : (c10297 a b) * TCGen.eval a b TCGen.A = (c10163 a b) := tc_inv a b (p63228 a b)
theorem p63230 : (c10297 a b) * TCGen.eval a b TCGen.B = (c10371 a b) := rfl
theorem p63231 : (c10371 a b) * TCGen.eval a b TCGen.b = (c10297 a b) := tc_inv a b (p63230 a b)
theorem p63232 : (c10371 a b) * TCGen.eval a b TCGen.A = (c10372 a b) := rfl
theorem p63233 : (c10372 a b) * TCGen.eval a b TCGen.a = (c10371 a b) := tc_inv a b (p63232 a b)
theorem p63234 : (c10372 a b) * TCGen.eval a b TCGen.a = (c10087 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1438 a b)) (p4316 a b)) (p56870 a b)) (p60215 a b)) (p60938 a b)) (p60937 a b)) (p63228 a b)) (p63230 a b)) (p63232 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1438 a b)) (p4316 a b)) (p33287 a b)) (p57788 a b)) (p57728 a b)) (p57729 a b)) (p25891 a b)) (p59332 a b)) rfl
theorem p63235 : (c10371 a b) = (c10087 a b) := tc_col a b rfl (p63233 a b) (p63234 a b)
theorem p63236 : (c10087 a b) = (c10371 a b) := tc_sym (p63235 a b)
theorem p63237 : (c10371 a b) = (c10087 a b) := tc_sym (p63236 a b)
theorem p63238 : (c10087 a b) = (c10371 a b) := tc_sym (p63237 a b)
theorem p63239 : (c10087 a b) * TCGen.eval a b TCGen.A = (c10372 a b) := tc_cong a b (p63238 a b) (p63232 a b) rfl
theorem p63240 : (c10372 a b) * TCGen.eval a b TCGen.a = (c10087 a b) := tc_inv a b (p63239 a b)
theorem p63241 : (c10087 a b) = (c10371 a b) := tc_sym (p63237 a b)
theorem p63242 : (c10087 a b) * TCGen.eval a b TCGen.b = (c10297 a b) := tc_cong a b (p63241 a b) (p63231 a b) rfl
theorem p63243 : (c10297 a b) * TCGen.eval a b TCGen.B = (c10087 a b) := tc_inv a b (p63242 a b)
theorem p63244 : (c10294 a b) * TCGen.eval a b TCGen.b = (c10373 a b) := rfl
theorem p63245 : (c10373 a b) * TCGen.eval a b TCGen.B = (c10294 a b) := tc_inv a b (p63244 a b)
theorem p63246 : (c10373 a b) * TCGen.eval a b TCGen.b = (c10087 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1439 a b)) (p56870 a b)) (p57675 a b)) (p61720 a b)) (p62842 a b)) (p63228 a b)) (p61828 a b)) (p63244 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1439 a b)) (p4318 a b)) (p34264 a b)) (p38596 a b)) (p57788 a b)) (p57731 a b)) (p63155 a b)) (p63157 a b)) (p59332 a b)) rfl
theorem p63247 : (c10087 a b) * TCGen.eval a b TCGen.B = (c10373 a b) := tc_inv a b (p63246 a b)
theorem p63248 : (c10307 a b) * TCGen.eval a b TCGen.b = (c10374 a b) := rfl
theorem p63249 : (c10374 a b) * TCGen.eval a b TCGen.B = (c10307 a b) := tc_inv a b (p63248 a b)
theorem p63250 : (c10374 a b) * TCGen.eval a b TCGen.A = (c10375 a b) := rfl
theorem p63251 : (c10375 a b) * TCGen.eval a b TCGen.a = (c10374 a b) := tc_inv a b (p63250 a b)
theorem p63252 : (c10375 a b) * TCGen.eval a b TCGen.b = (c10368 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1441 a b)) (p43181 a b)) (p45757 a b)) (p45750 a b)) (p44681 a b)) (p17017 a b)) (p47502 a b)) (p50499 a b)) (p50519 a b)) (p62239 a b)) (p63248 a b)) (p63250 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1441 a b)) (p37302 a b)) (p45587 a b)) (p60524 a b)) (p63145 a b)) rfl
theorem p63253 : (c10368 a b) * TCGen.eval a b TCGen.B = (c10375 a b) := tc_inv a b (p63252 a b)
theorem p63254 : (c9660 a b) * TCGen.eval a b TCGen.a = (c9875 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1442 a b)) (p25333 a b)) (p9641 a b)) (p9450 a b)) (p16725 a b)) (p60636 a b)) (p51941 a b)) (p41892 a b)) (p21769 a b)) (p38007 a b)) (p54327 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1442 a b)) (p25336 a b)) (p16782 a b)) (p37314 a b)) (p57268 a b)) (p57127 a b)) rfl
theorem p63255 : (c9875 a b) * TCGen.eval a b TCGen.A = (c9660 a b) := tc_inv a b (p63254 a b)
theorem p63256 : (c8241 a b) * TCGen.eval a b TCGen.a = (c10310 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1443 a b)) (p4327 a b)) (p25333 a b)) (p36473 a b)) (p56900 a b)) (p56893 a b)) (p11207 a b)) (p56909 a b)) (p56906 a b)) (p47698 a b)) (p42232 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1443 a b)) (p37343 a b)) (p59152 a b)) (p59154 a b)) (p58537 a b)) (p62669 a b)) rfl
theorem p63257 : (c10310 a b) * TCGen.eval a b TCGen.A = (c8241 a b) := tc_inv a b (p63256 a b)
theorem p63258 : (c9541 a b) * TCGen.eval a b TCGen.b = (c9203 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1448 a b)) (p26295 a b)) (p54143 a b)) (p39585 a b)) (p36246 a b)) (p27602 a b)) (p27604 a b)) (p56745 a b)) (p56741 a b)) (p51005 a b)) (p58702 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1448 a b)) (p4339 a b)) (p26313 a b)) (p54131 a b)) (p60146 a b)) (p49955 a b)) rfl
theorem p63259 : (c9203 a b) * TCGen.eval a b TCGen.B = (c9541 a b) := tc_inv a b (p63258 a b)
theorem p63260 : (c9049 a b) * TCGen.eval a b TCGen.a = (c9267 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1452 a b)) (p28755 a b)) (p1016 a b)) (p804 a b)) (p9019 a b)) (p9023 a b)) (p3021 a b)) (p30570 a b)) (p30598 a b)) (p30643 a b)) (p48346 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1452 a b)) (p28761 a b)) (p9331 a b)) (p9471 a b)) (p39583 a b)) (p51136 a b)) rfl
theorem p63261 : (c9267 a b) * TCGen.eval a b TCGen.A = (c9049 a b) := tc_inv a b (p63260 a b)
theorem p63262 : (c10368 a b) * TCGen.eval a b TCGen.b = (c10376 a b) := rfl
theorem p63263 : (c10376 a b) * TCGen.eval a b TCGen.B = (c10368 a b) := tc_inv a b (p63262 a b)
theorem p63264 : (c10376 a b) * TCGen.eval a b TCGen.A = (c10105 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1458 a b)) (p43209 a b)) (p48750 a b)) (p60335 a b)) (p62931 a b)) (p63142 a b)) (p63262 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1458 a b)) (p58823 a b)) (p35812 a b)) (p15233 a b)) (p15231 a b)) (p38575 a b)) (p59284 a b)) (p62721 a b)) (p62727 a b)) (p62732 a b)) rfl
theorem p63265 : (c10105 a b) * TCGen.eval a b TCGen.a = (c10376 a b) := tc_inv a b (p63264 a b)
theorem p63266 : (c5743 a b) * TCGen.eval a b TCGen.a = (c5742 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1464 a b)) (p4380 a b)) (p36854 a b)) (p52990 a b)) (p16869 a b)) (p16868 a b)) (p17038 a b)) (p53001 a b)) (p53899 a b)) (p53898 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1464 a b)) (p4380 a b)) (p52996 a b)) (p37323 a b)) (p37321 a b)) (p37320 a b)) (p62924 a b)) rfl
theorem p63267 : (c5742 a b) * TCGen.eval a b TCGen.A = (c5743 a b) := tc_inv a b (p63266 a b)
theorem p63268 : (c10029 a b) * TCGen.eval a b TCGen.b = (c10157 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1466 a b)) (p4441 a b)) (p4443 a b)) (p16956 a b)) (p52162 a b)) (p63103 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1466 a b)) (p9512 a b)) (p4818 a b)) (p40943 a b)) (p12504 a b)) (p8253 a b)) (p13974 a b)) (p13972 a b)) (p44184 a b)) (p59069 a b)) (p60131 a b)) rfl
theorem p63269 : (c10157 a b) * TCGen.eval a b TCGen.B = (c10029 a b) := tc_inv a b (p63268 a b)
theorem p63270 : (c9677 a b) * TCGen.eval a b TCGen.a = (c8617 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1467 a b)) (p50087 a b)) (p16713 a b)) (p39479 a b)) (p21943 a b)) (p54420 a b)) (p54529 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1467 a b)) (p4443 a b)) (p16954 a b)) (p45980 a b)) (p40824 a b)) (p62961 a b)) rfl
theorem p63271 : (c9677 a b) = (c8737 a b) := tc_col_i a b (p63270 a b) (p46188 a b) rfl
theorem p63272 : (c8737 a b) = (c9677 a b) := tc_sym (p63271 a b)
theorem p63273 : (c9677 a b) = (c8737 a b) := tc_sym (p63272 a b)
theorem p63274 : (c8737 a b) = (c9677 a b) := tc_sym (p63273 a b)
theorem p63275 : (c8737 a b) * TCGen.eval a b TCGen.A = (c5693 a b) := tc_cong a b (p63274 a b) (p62985 a b) rfl
theorem p63276 : (c5693 a b) * TCGen.eval a b TCGen.a = (c8737 a b) := tc_inv a b (p63275 a b)
theorem p63277 : (c8737 a b) = (c9677 a b) := tc_sym (p63273 a b)
theorem p63278 : (c8737 a b) * TCGen.eval a b TCGen.b = (c9671 a b) := tc_cong a b (p63277 a b) (p54530 a b) rfl
theorem p63279 : (c9671 a b) * TCGen.eval a b TCGen.B = (c8737 a b) := tc_inv a b (p63278 a b)
theorem p63280 : (c8737 a b) = (c9677 a b) := tc_sym (p63273 a b)
theorem p63281 : (c8737 a b) * TCGen.eval a b TCGen.B = (c4311 a b) := tc_cong a b (p63280 a b) (p54767 a b) rfl
theorem p63282 : (c4311 a b) * TCGen.eval a b TCGen.b = (c8737 a b) := tc_inv a b (p63281 a b)
theorem p63283 : (c9343 a b) * TCGen.eval a b TCGen.b = (c10361 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1479 a b)) (p4738 a b)) (p45632 a b)) (p45708 a b)) (p8044 a b)) (p42789 a b)) (p47702 a b)) (p47704 a b)) (p57988 a b)) (p57997 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1479 a b)) (p14576 a b)) (p43746 a b)) (p43752 a b)) (p58726 a b)) (p63014 a b)) (p63080 a b)) rfl
theorem p63284 : (c10361 a b) * TCGen.eval a b TCGen.B = (c9343 a b) := tc_inv a b (p63283 a b)
theorem p63285 : (c9936 a b) * TCGen.eval a b TCGen.A = (c10377 a b) := rfl
theorem p63286 : (c10377 a b) * TCGen.eval a b TCGen.a = (c9936 a b) := tc_inv a b (p63285 a b)
theorem p63288 : (c9936 a b) * TCGen.eval a b TCGen.a = (c10378 a b) := rfl
theorem p63289 : (c10378 a b) * TCGen.eval a b TCGen.A = (c9936 a b) := tc_inv a b (p63288 a b)
theorem p63290 : (c10378 a b) * TCGen.eval a b TCGen.b = (c10379 a b) := rfl
theorem p63292 : (c10379 a b) * TCGen.eval a b TCGen.b = (c10380 a b) := rfl
theorem p63293 : (c10380 a b) * TCGen.eval a b TCGen.B = (c10379 a b) := tc_inv a b (p63292 a b)
theorem p63294 : (c10380 a b) * TCGen.eval a b TCGen.a = (c9954 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1482 a b)) (p53341 a b)) (p56795 a b)) (p58945 a b)) (p63288 a b)) (p63290 a b)) (p63292 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1482 a b)) (p4480 a b)) (p4624 a b)) (p22234 a b)) (p48863 a b)) (p58009 a b)) rfl
theorem p63295 : (c9954 a b) * TCGen.eval a b TCGen.A = (c10380 a b) := tc_inv a b (p63294 a b)
theorem p63296 : (c10378 a b) * TCGen.eval a b TCGen.B = (c10381 a b) := rfl
theorem p63297 : (c10381 a b) * TCGen.eval a b TCGen.b = (c10378 a b) := tc_inv a b (p63296 a b)
theorem p63298 : (c10381 a b) * TCGen.eval a b TCGen.B = (c10380 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1482 a b)) (p53341 a b)) (p56459 a b)) (p58951 a b)) (p63288 a b)) (p63296 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1482 a b)) (p4481 a b)) (p56771 a b)) (p22234 a b)) (p53013 a b)) (p58012 a b)) (p63295 a b)) rfl
theorem p63299 : (c10380 a b) * TCGen.eval a b TCGen.b = (c10381 a b) := tc_inv a b (p63298 a b)
theorem p63300 : (c10050 a b) * TCGen.eval a b TCGen.a = (c9973 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1482 a b)) (p53341 a b)) (p56795 a b)) (p56797 a b)) (p58957 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1482 a b)) (p4481 a b)) (p4483 a b)) (p56777 a b)) (p57084 a b)) (p14871 a b)) (p14873 a b)) (p14875 a b)) (p50876 a b)) (p25163 a b)) (p54074 a b)) (p58191 a b)) rfl
theorem p63301 : (c9973 a b) * TCGen.eval a b TCGen.A = (c10050 a b) := tc_inv a b (p63300 a b)
theorem p63302 : (c9269 a b) * TCGen.eval a b TCGen.a = (c10382 a b) := rfl
theorem p63303 : (c10382 a b) * TCGen.eval a b TCGen.A = (c9269 a b) := tc_inv a b (p63302 a b)
theorem p63304 : (c10382 a b) * TCGen.eval a b TCGen.b = (c10383 a b) := rfl
theorem p63306 : (c10383 a b) * TCGen.eval a b TCGen.b = (c10384 a b) := rfl
theorem p63308 : (c10384 a b) * TCGen.eval a b TCGen.a = (c10157 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1486 a b)) (p60544 a b)) (p62311 a b)) (p50462 a b)) (p63302 a b)) (p63304 a b)) (p63306 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1486 a b)) (p4488 a b)) (p56789 a b)) (p31738 a b)) (p62944 a b)) (p60204 a b)) rfl
theorem p63309 : (c10157 a b) * TCGen.eval a b TCGen.A = (c10384 a b) := tc_inv a b (p63308 a b)
theorem p63310 : (c10382 a b) * TCGen.eval a b TCGen.B = (c10385 a b) := rfl
theorem p63311 : (c10385 a b) * TCGen.eval a b TCGen.b = (c10382 a b) := tc_inv a b (p63310 a b)
theorem p63312 : (c10385 a b) * TCGen.eval a b TCGen.B = (c10384 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1486 a b)) (p60544 a b)) (p62314 a b)) (p62287 a b)) (p63302 a b)) (p63310 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1486 a b)) (p4489 a b)) (p4508 a b)) (p31738 a b)) (p63200 a b)) (p63268 a b)) (p63309 a b)) rfl
theorem p63313 : (c10384 a b) * TCGen.eval a b TCGen.b = (c10385 a b) := tc_inv a b (p63312 a b)
theorem p63314 : (c9658 a b) * TCGen.eval a b TCGen.a = (c7784 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1495 a b)) (p4511 a b)) (p48664 a b)) (p7187 a b)) (p57460 a b)) (p57462 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1495 a b)) (p7369 a b)) (p7456 a b)) (p7548 a b)) (p15859 a b)) (p7462 a b)) (p15836 a b)) (p6003 a b)) (p38882 a b)) (p37143 a b)) (p51324 a b)) rfl
theorem p63315 : (c7784 a b) * TCGen.eval a b TCGen.A = (c9658 a b) := tc_inv a b (p63314 a b)
theorem p63316 : (c7298 a b) * TCGen.eval a b TCGen.a = (c9535 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1507 a b)) (p8394 a b)) (p37124 a b)) (p37126 a b)) (p31777 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1507 a b)) (p4538 a b)) (p37141 a b)) (p30951 a b)) (p49436 a b)) (p53255 a b)) (p52331 a b)) (p52963 a b)) rfl
theorem p63317 : (c7298 a b) = (c9550 a b) := tc_col_i a b (p63316 a b) (p53099 a b) rfl
theorem p63318 : (c9550 a b) = (c7298 a b) := tc_sym (p63317 a b)
theorem p63319 : (c7298 a b) = (c9550 a b) := tc_sym (p63318 a b)
theorem p63320 : (c7298 a b) * TCGen.eval a b TCGen.a = (c9535 a b) := tc_cong a b (p63319 a b) (p53100 a b) rfl
theorem p63321 : (c9535 a b) * TCGen.eval a b TCGen.A = (c7298 a b) := tc_inv a b (p63320 a b)
theorem p63322 : (c9275 a b) * TCGen.eval a b TCGen.a = (c9936 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1516 a b)) (p4636 a b)) (p2508 a b)) (p22282 a b)) (p22438 a b)) (p22430 a b)) (p8354 a b)) (p12737 a b)) (p12745 a b)) (p50476 a b)) (p50488 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1516 a b)) (p4641 a b)) (p22228 a b)) (p54052 a b)) (p58940 a b)) (p58945 a b)) rfl
theorem p63323 : (c9275 a b) = (c10377 a b) := tc_col_i a b (p63322 a b) (p63285 a b) rfl
theorem p63324 : (c10377 a b) = (c9275 a b) := tc_sym (p63323 a b)
theorem p63325 : (c9275 a b) = (c10377 a b) := tc_sym (p63324 a b)
theorem p63326 : (c9275 a b) * TCGen.eval a b TCGen.a = (c9936 a b) := tc_cong a b (p63325 a b) (p63286 a b) rfl
theorem p63327 : (c9936 a b) * TCGen.eval a b TCGen.A = (c9275 a b) := tc_inv a b (p63326 a b)
theorem p63328 : (c9973 a b) * TCGen.eval a b TCGen.a = (c10364 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1544 a b)) (p4713 a b)) (p43500 a b)) (p43484 a b)) (p6757 a b)) (p25161 a b)) (p25163 a b)) (p54074 a b)) (p58191 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1544 a b)) (p4714 a b)) (p22616 a b)) (p22624 a b)) (p16278 a b)) (p57447 a b)) (p58712 a b)) (p63105 a b)) rfl
theorem p63329 : (c10364 a b) * TCGen.eval a b TCGen.A = (c9973 a b) := tc_inv a b (p63328 a b)
theorem p63330 : (c8422 a b) * TCGen.eval a b TCGen.a = (c10386 a b) := rfl
theorem p63331 : (c10386 a b) * TCGen.eval a b TCGen.A = (c8422 a b) := tc_inv a b (p63330 a b)
theorem p63332 : (c10386 a b) * TCGen.eval a b TCGen.a = (c4218 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1548 a b)) (p4721 a b)) (p19325 a b)) (p35596 a b)) (p15126 a b)) (p15427 a b)) (p43436 a b)) (p63330 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1548 a b)) (p45766 a b)) (p45764 a b)) (p50493 a b)) (p60211 a b)) rfl
theorem p63333 : (c4218 a b) * TCGen.eval a b TCGen.A = (c10386 a b) := tc_inv a b (p63332 a b)
theorem p63334 : (c7335 a b) * TCGen.eval a b TCGen.A = (c7336 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1548 a b)) (p4721 a b)) (p19328 a b)) (p61692 a b)) (p61557 a b)) (p42208 a b)) (p61944 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1548 a b)) (p45766 a b)) (p46319 a b)) (p52161 a b)) (p21942 a b)) (p51856 a b)) (p51442 a b)) (p44765 a b)) (p51534 a b)) (p51986 a b)) rfl
theorem p63335 : (c7336 a b) * TCGen.eval a b TCGen.a = (c7335 a b) := tc_inv a b (p63334 a b)
theorem p63336 : (c9519 a b) * TCGen.eval a b TCGen.a = (c10365 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1566 a b)) (p4775 a b)) (p52769 a b)) (p52892 a b)) (p52894 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1566 a b)) (p21101 a b)) (p34311 a b)) (p52852 a b)) (p37747 a b)) (p37745 a b)) (p60697 a b)) (p63135 a b)) rfl
theorem p63337 : (c10365 a b) * TCGen.eval a b TCGen.A = (c9519 a b) := tc_inv a b (p63336 a b)
theorem p63338 : (c10279 a b) * TCGen.eval a b TCGen.a = (c10115 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1570 a b)) (p4783 a b)) (p59244 a b)) (p59263 a b)) (p61758 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1570 a b)) (p47483 a b)) (p44112 a b)) (p59409 a b)) (p52886 a b)) (p62668 a b)) (p63052 a b)) (p59659 a b)) rfl
theorem p63339 : (c10115 a b) * TCGen.eval a b TCGen.A = (c10279 a b) := tc_inv a b (p63338 a b)
theorem p63340 : (c10279 a b) * TCGen.eval a b TCGen.B = (c9940 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1570 a b)) (p4783 a b)) (p59244 a b)) (p59263 a b)) (p51706 a b)) (p51705 a b)) (p61758 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1570 a b)) (p4783 a b)) (p42418 a b)) (p42009 a b)) (p42007 a b)) (p42006 a b)) (p42467 a b)) (p57798 a b)) (p58794 a b)) (p58793 a b)) rfl
theorem p63341 : (c9940 a b) * TCGen.eval a b TCGen.b = (c10279 a b) := tc_inv a b (p63340 a b)
theorem p63342 : (c10280 a b) * TCGen.eval a b TCGen.b = (c10046 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1571 a b)) (p59244 a b)) (p59246 a b)) (p17027 a b)) (p59266 a b)) (p61758 a b)) (p61760 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1571 a b)) (p4785 a b)) (p30945 a b)) (p42011 a b)) (p42009 a b)) (p58732 a b)) (p58730 a b)) (p57802 a b)) (p57798 a b)) (p58798 a b)) rfl
theorem p63343 : (c10046 a b) * TCGen.eval a b TCGen.B = (c10280 a b) := tc_inv a b (p63342 a b)
theorem p63344 : (c10312 a b) * TCGen.eval a b TCGen.a = (c5604 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1586 a b)) (p30065 a b)) (p5072 a b)) (p30099 a b)) (p23409 a b)) (p32825 a b)) (p46796 a b)) (p62441 a b)) (p59195 a b)) (p62229 a b)) (p62231 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1586 a b)) (p4891 a b)) (p30121 a b)) (p11435 a b)) (p30151 a b)) (p21906 a b)) rfl
theorem p63345 : (c10312 a b) = (c5682 a b) := tc_col_i a b (p63344 a b) (p22701 a b) rfl
theorem p63346 : (c5682 a b) = (c10312 a b) := tc_sym (p63345 a b)
theorem p63347 : (c10312 a b) = (c5682 a b) := tc_sym (p63346 a b)
theorem p63348 : (c5682 a b) = (c10312 a b) := tc_sym (p63347 a b)
theorem p63349 : (c5682 a b) * TCGen.eval a b TCGen.b = (c10313 a b) := tc_cong a b (p63348 a b) (p61950 a b) rfl
theorem p63350 : (c10313 a b) * TCGen.eval a b TCGen.B = (c5682 a b) := tc_inv a b (p63349 a b)
theorem p63351 : (c5682 a b) = (c10312 a b) := tc_sym (p63347 a b)
theorem p63352 : (c5682 a b) * TCGen.eval a b TCGen.B = (c9887 a b) := tc_cong a b (p63351 a b) (p62232 a b) rfl
theorem p63353 : (c9887 a b) * TCGen.eval a b TCGen.b = (c5682 a b) := tc_inv a b (p63352 a b)
theorem p63354 : (c9983 a b) * TCGen.eval a b TCGen.a = (c6427 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1609 a b)) (p4994 a b)) (p4996 a b)) (p5012 a b)) (p30091 a b)) (p37042 a b)) (p17405 a b)) (p37048 a b)) (p58229 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1609 a b)) (p5072 a b)) (p5070 a b)) (p30140 a b)) (p23440 a b)) (p62895 a b)) (p62928 a b)) (p26431 a b)) rfl
theorem p63355 : (c9983 a b) = (c10367 a b) := tc_col_i a b (p63354 a b) (p63139 a b) rfl
theorem p63356 : (c10367 a b) = (c9983 a b) := tc_sym (p63355 a b)
theorem p63357 : (c9983 a b) = (c10367 a b) := tc_sym (p63356 a b)
theorem p63358 : (c9983 a b) * TCGen.eval a b TCGen.a = (c6427 a b) := tc_cong a b (p63357 a b) (p63140 a b) rfl
theorem p63359 : (c6427 a b) * TCGen.eval a b TCGen.A = (c9983 a b) := tc_inv a b (p63358 a b)
theorem p63360 : (c10289 a b) * TCGen.eval a b TCGen.a = (c5968 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1615 a b)) (p42742 a b)) (p5380 a b)) (p5382 a b)) (p5384 a b)) (p61896 a b)) (p62101 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1615 a b)) (p6385 a b)) (p7723 a b)) (p7092 a b)) (p48736 a b)) (p23930 a b)) rfl
theorem p63361 : (c10289 a b) = (c7902 a b) := tc_col_i a b (p63360 a b) (p48705 a b) rfl
theorem p63362 : (c7902 a b) = (c10289 a b) := tc_sym (p63361 a b)
theorem p63363 : (c10289 a b) = (c7902 a b) := tc_sym (p63362 a b)
theorem p63364 : (c7902 a b) = (c10289 a b) := tc_sym (p63363 a b)
theorem p63365 : (c7902 a b) * TCGen.eval a b TCGen.A = (c9965 a b) := tc_cong a b (p63364 a b) (p61790 a b) rfl
theorem p63366 : (c9965 a b) * TCGen.eval a b TCGen.a = (c7902 a b) := tc_inv a b (p63365 a b)
theorem p63367 : (c7902 a b) = (c10289 a b) := tc_sym (p63363 a b)
theorem p63368 : (c7902 a b) * TCGen.eval a b TCGen.B = (c9735 a b) := tc_cong a b (p63367 a b) (p62102 a b) rfl
theorem p63369 : (c9735 a b) * TCGen.eval a b TCGen.b = (c7902 a b) := tc_inv a b (p63368 a b)
theorem p63370 : (c10208 a b) * TCGen.eval a b TCGen.b = (c10387 a b) := rfl
theorem p63371 : (c10387 a b) * TCGen.eval a b TCGen.B = (c10208 a b) := tc_inv a b (p63370 a b)
theorem p63372 : (c10387 a b) * TCGen.eval a b TCGen.a = (c10388 a b) := rfl
theorem p63373 : (c10388 a b) * TCGen.eval a b TCGen.A = (c10387 a b) := tc_inv a b (p63372 a b)
theorem p63374 : (c10388 a b) * TCGen.eval a b TCGen.B = (c10389 a b) := rfl
theorem p63375 : (c10389 a b) * TCGen.eval a b TCGen.b = (c10388 a b) := tc_inv a b (p63374 a b)
theorem p63376 : (c10389 a b) * TCGen.eval a b TCGen.a = (c5737 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1617 a b)) (p47767 a b)) (p12232 a b)) (p30082 a b)) (p13017 a b)) (p40339 a b)) (p62864 a b)) (p62800 a b)) (p60484 a b)) (p60482 a b)) (p63370 a b)) (p63372 a b)) (p63374 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1617 a b)) (p54624 a b)) (p57174 a b)) (p62795 a b)) rfl
theorem p63377 : (c5737 a b) * TCGen.eval a b TCGen.A = (c10389 a b) := tc_inv a b (p63376 a b)
theorem p63378 : (c6494 a b) * TCGen.eval a b TCGen.a = (c10261 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1640 a b)) (p30099 a b)) (p9050 a b)) (p30367 a b)) (p32584 a b)) (p58611 a b)) (p31965 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1640 a b)) (p40317 a b)) (p13015 a b)) (p40303 a b)) (p8582 a b)) (p53599 a b)) (p21824 a b)) (p53580 a b)) (p25356 a b)) (p61286 a b)) rfl
theorem p63379 : (c10261 a b) * TCGen.eval a b TCGen.A = (c6494 a b) := tc_inv a b (p63378 a b)
theorem p63380 : (c10361 a b) * TCGen.eval a b TCGen.a = (c10173 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1643 a b)) (p12952 a b)) (p6960 a b)) (p57994 a b)) (p63283 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1643 a b)) (p27125 a b)) (p37937 a b)) (p23127 a b)) (p23125 a b)) (p13831 a b)) (p11399 a b)) (p56888 a b)) (p11085 a b)) (p55920 a b)) (p57153 a b)) (p60247 a b)) rfl
theorem p63381 : (c10361 a b) = (c10182 a b) := tc_col_i a b (p63380 a b) (p60287 a b) rfl
theorem p63382 : (c10182 a b) = (c10361 a b) := tc_sym (p63381 a b)
theorem p63383 : (c10361 a b) = (c10182 a b) := tc_sym (p63382 a b)
theorem p63384 : (c10182 a b) = (c10361 a b) := tc_sym (p63383 a b)
theorem p63385 : (c10182 a b) * TCGen.eval a b TCGen.A = (c10215 a b) := tc_cong a b (p63384 a b) (p63081 a b) rfl
theorem p63386 : (c10215 a b) * TCGen.eval a b TCGen.a = (c10182 a b) := tc_inv a b (p63385 a b)
theorem p63387 : (c10182 a b) = (c10361 a b) := tc_sym (p63383 a b)
theorem p63388 : (c10181 a b) = (c5737 a b) := tc_col a b (p63387 a b) (p60285 a b) (p63082 a b)
theorem p63389 : (c5737 a b) = (c10181 a b) := tc_sym (p63388 a b)
theorem p63390 : (c10181 a b) = (c5737 a b) := tc_sym (p63389 a b)
theorem p63391 : (c10182 a b) = (c10361 a b) := tc_sym (p63383 a b)
theorem p63392 : (c10182 a b) * TCGen.eval a b TCGen.B = (c9343 a b) := tc_cong a b (p63391 a b) (p63284 a b) rfl
theorem p63393 : (c9343 a b) * TCGen.eval a b TCGen.b = (c10182 a b) := tc_inv a b (p63392 a b)
theorem p63394 : (c5737 a b) = (c10181 a b) := tc_sym (p63390 a b)
theorem p63395 : (c10389 a b) = (c5772 a b) := tc_col a b (p63394 a b) (p63377 a b) (p60283 a b)
theorem p63396 : (c5772 a b) = (c10389 a b) := tc_sym (p63395 a b)
theorem p63397 : (c10389 a b) = (c5772 a b) := tc_sym (p63396 a b)
theorem p63398 : (c5737 a b) = (c10181 a b) := tc_sym (p63390 a b)
theorem p63399 : (c5737 a b) * TCGen.eval a b TCGen.B = (c10182 a b) := tc_cong a b (p63398 a b) (p60284 a b) rfl
theorem p63400 : (c10182 a b) * TCGen.eval a b TCGen.b = (c5737 a b) := tc_inv a b (p63399 a b)
theorem p63401 : (c5772 a b) = (c10389 a b) := tc_sym (p63397 a b)
theorem p63402 : (c5772 a b) * TCGen.eval a b TCGen.a = (c5737 a b) := tc_cong a b (p63401 a b) (p63376 a b) rfl
theorem p63403 : (c5737 a b) * TCGen.eval a b TCGen.A = (c5772 a b) := tc_inv a b (p63402 a b)
theorem p63404 : (c5772 a b) = (c10389 a b) := tc_sym (p63397 a b)
theorem p63405 : (c9980 a b) = (c10388 a b) := tc_col a b (p63404 a b) (p58221 a b) (p63375 a b)
theorem p63406 : (c10388 a b) = (c9980 a b) := tc_sym (p63405 a b)
theorem p63407 : (c9980 a b) = (c10388 a b) := tc_sym (p63406 a b)
theorem p63408 : (c9980 a b) * TCGen.eval a b TCGen.A = (c10387 a b) := tc_cong a b (p63407 a b) (p63373 a b) rfl
theorem p63409 : (c10387 a b) * TCGen.eval a b TCGen.a = (c9980 a b) := tc_inv a b (p63408 a b)
theorem p63410 : (c10281 a b) * TCGen.eval a b TCGen.a = (c10390 a b) := rfl
theorem p63411 : (c10390 a b) * TCGen.eval a b TCGen.A = (c10281 a b) := tc_inv a b (p63410 a b)
theorem p63412 : (c10390 a b) * TCGen.eval a b TCGen.B = (c10318 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1677 a b)) (p56390 a b)) (p50343 a b)) (p24693 a b)) (p30672 a b)) (p48789 a b)) (p11259 a b)) (p54843 a b)) (p60494 a b)) (p61884 a b)) (p61765 a b)) (p63410 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1677 a b)) (p5198 a b)) (p53870 a b)) (p61810 a b)) (p62043 a b)) rfl
theorem p63413 : (c10318 a b) * TCGen.eval a b TCGen.b = (c10390 a b) := tc_inv a b (p63412 a b)
theorem p63414 : (c10295 a b) * TCGen.eval a b TCGen.b = (c9613 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1677 a b)) (p56390 a b)) (p50343 a b)) (p24694 a b)) (p56572 a b)) (p25389 a b)) (p56550 a b)) (p23194 a b)) (p56567 a b)) (p53860 a b)) (p61286 a b)) (p61821 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1677 a b)) (p31177 a b)) (p61624 a b)) (p61301 a b)) (p53870 a b)) rfl
theorem p63415 : (c10295 a b) = (c10293 a b) := tc_col_i a b (p63414 a b) (p61810 a b) rfl
theorem p63416 : (c10293 a b) = (c10295 a b) := tc_sym (p63415 a b)
theorem p63417 : (c10295 a b) = (c10293 a b) := tc_sym (p63416 a b)
theorem p63418 : (c10293 a b) = (c10295 a b) := tc_sym (p63417 a b)
theorem p63419 : (c10318 a b) = (c10294 a b) := tc_col a b (p63418 a b) (p62043 a b) (p61819 a b)
theorem p63420 : (c10294 a b) = (c10318 a b) := tc_sym (p63419 a b)
theorem p63421 : (c10318 a b) = (c10294 a b) := tc_sym (p63420 a b)
theorem p63422 : (c10293 a b) = (c10295 a b) := tc_sym (p63417 a b)
theorem p63423 : (c10293 a b) * TCGen.eval a b TCGen.B = (c10261 a b) := tc_cong a b (p63422 a b) (p61820 a b) rfl
theorem p63424 : (c10261 a b) * TCGen.eval a b TCGen.b = (c10293 a b) := tc_inv a b (p63423 a b)
theorem p63425 : (c10294 a b) = (c10318 a b) := tc_sym (p63421 a b)
theorem p63426 : (c10294 a b) * TCGen.eval a b TCGen.a = (c10293 a b) := tc_cong a b (p63425 a b) (p62044 a b) rfl
theorem p63427 : (c10293 a b) * TCGen.eval a b TCGen.A = (c10294 a b) := tc_inv a b (p63426 a b)
theorem p63428 : (c10294 a b) = (c10318 a b) := tc_sym (p63421 a b)
theorem p63429 : (c10373 a b) = (c10390 a b) := tc_col a b (p63428 a b) (p63244 a b) (p63413 a b)
theorem p63430 : (c10390 a b) = (c10373 a b) := tc_sym (p63429 a b)
theorem p63431 : (c10373 a b) = (c10390 a b) := tc_sym (p63430 a b)
theorem p63432 : (c10373 a b) * TCGen.eval a b TCGen.A = (c10281 a b) := tc_cong a b (p63431 a b) (p63411 a b) rfl
theorem p63433 : (c10281 a b) * TCGen.eval a b TCGen.a = (c10373 a b) := tc_inv a b (p63432 a b)
theorem p63434 : (c8041 a b) * TCGen.eval a b TCGen.a = (c10016 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1679 a b)) (p61717 a b)) (p61690 a b)) (p44353 a b)) (p59779 a b)) (p59772 a b)) (p7128 a b)) (p52006 a b)) (p47625 a b)) (p62123 a b)) (p15349 a b)) (p35355 a b)) (p40094 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1679 a b)) (p60771 a b)) (p61135 a b)) (p63222 a b)) rfl
theorem p63435 : (c10016 a b) * TCGen.eval a b TCGen.A = (c8041 a b) := tc_inv a b (p63434 a b)
theorem p63436 : (c7080 a b) * TCGen.eval a b TCGen.b = (c10391 a b) := rfl
theorem p63437 : (c10391 a b) * TCGen.eval a b TCGen.B = (c7080 a b) := tc_inv a b (p63436 a b)
theorem p63438 : (c10391 a b) * TCGen.eval a b TCGen.A = (c10392 a b) := rfl
theorem p63439 : (c10392 a b) * TCGen.eval a b TCGen.a = (c10391 a b) := tc_inv a b (p63438 a b)
theorem p63440 : (c10391 a b) * TCGen.eval a b TCGen.a = (c9527 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1713 a b)) (p60912 a b)) (p60908 a b)) (p61249 a b)) (p61240 a b)) (p61239 a b)) (p28248 a b)) (p63436 a b)) (p63438 a b)) (p63439 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1713 a b)) (p60912 a b)) (p60144 a b)) (p62260 a b)) (p61632 a b)) (p61631 a b)) (p61757 a b)) rfl
theorem p63441 : (c9527 a b) * TCGen.eval a b TCGen.A = (c10391 a b) := tc_inv a b (p63440 a b)
theorem p63442 : (c10315 a b) * TCGen.eval a b TCGen.a = (c10360 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1737 a b)) (p30618 a b)) (p11217 a b)) (p3001 a b)) (p30851 a b)) (p30831 a b)) (p6747 a b)) (p56151 a b)) (p56153 a b)) (p60958 a b)) (p61960 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1737 a b)) (p30631 a b)) (p30594 a b)) (p61095 a b)) (p61920 a b)) (p63006 a b)) rfl
theorem p63443 : (c10360 a b) * TCGen.eval a b TCGen.A = (c10315 a b) := tc_inv a b (p63442 a b)
theorem p63444 : (c7336 a b) * TCGen.eval a b TCGen.B = (c10391 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1761 a b)) (p20432 a b)) (p20434 a b)) (p51992 a b)) (p28204 a b)) (p51986 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1761 a b)) (p6026 a b)) (p6028 a b)) (p52460 a b)) (p27510 a b)) (p52935 a b)) (p63441 a b)) rfl
theorem p63445 : (c10391 a b) * TCGen.eval a b TCGen.b = (c7336 a b) := tc_inv a b (p63444 a b)
theorem p63446 : (c8735 a b) * TCGen.eval a b TCGen.a = (c10306 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1770 a b)) (p31625 a b)) (p5741 a b)) (p5710 a b)) (p35076 a b)) (p35075 a b)) (p40970 a b)) (p46084 a b)) (p61092 a b)) (p61093 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1770 a b)) (p31625 a b)) (p5740 a b)) (p32497 a b)) (p62884 a b)) (p62885 a b)) (p62926 a b)) rfl
theorem p63447 : (c10306 a b) * TCGen.eval a b TCGen.A = (c8735 a b) := tc_inv a b (p63446 a b)
theorem p63448 : (c10071 a b) * TCGen.eval a b TCGen.a = (c10105 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1772 a b)) (p5501 a b)) (p5436 a b)) (p5224 a b)) (p32291 a b)) (p32406 a b)) (p32391 a b)) (p13833 a b)) (p13841 a b)) (p57108 a b)) (p59069 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1772 a b)) (p23568 a b)) (p31768 a b)) (p57219 a b)) (p59617 a b)) (p59585 a b)) rfl
theorem p63449 : (c10105 a b) * TCGen.eval a b TCGen.A = (c10071 a b) := tc_inv a b (p63448 a b)
theorem p63450 : (c10381 a b) * TCGen.eval a b TCGen.a = (c9932 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1777 a b)) (p5515 a b)) (p44815 a b)) (p44808 a b)) (p23126 a b)) (p23128 a b)) (p58031 a b)) (p62513 a b)) (p58113 a b)) (p58103 a b)) (p58012 a b)) (p63295 a b)) (p63299 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c1777 a b)) (p38963 a b)) (p53184 a b)) (p59513 a b)) rfl
theorem p63451 : (c10381 a b) = (c10064 a b) := tc_col_i a b (p63450 a b) (p58980 a b) rfl
theorem p63452 : (c10064 a b) = (c10381 a b) := tc_sym (p63451 a b)
theorem p63453 : (c10381 a b) = (c10064 a b) := tc_sym (p63452 a b)
theorem p63454 : (c10064 a b) = (c10381 a b) := tc_sym (p63453 a b)
theorem p63455 : (c10326 a b) = (c10378 a b) := tc_col a b (p63454 a b) (p62246 a b) (p63297 a b)
theorem p63456 : (c10378 a b) = (c10326 a b) := tc_sym (p63455 a b)
theorem p63457 : (c10064 a b) = (c10381 a b) := tc_sym (p63453 a b)
theorem p63458 : (c10328 a b) = (c10380 a b) := tc_col a b (p63457 a b) (p62252 a b) (p63298 a b)
theorem p63459 : (c10380 a b) = (c10328 a b) := tc_sym (p63458 a b)
theorem p63460 : (c10326 a b) = (c10378 a b) := tc_sym (p63456 a b)
theorem p63461 : (c10326 a b) * TCGen.eval a b TCGen.A = (c9936 a b) := tc_cong a b (p63460 a b) (p63289 a b) rfl
theorem p63462 : (c9936 a b) * TCGen.eval a b TCGen.a = (c10326 a b) := tc_inv a b (p63461 a b)
theorem p63463 : (c10326 a b) = (c10378 a b) := tc_sym (p63456 a b)
theorem p63464 : (c10326 a b) * TCGen.eval a b TCGen.b = (c10379 a b) := tc_cong a b (p63463 a b) (p63290 a b) rfl
theorem p63465 : (c10379 a b) * TCGen.eval a b TCGen.B = (c10326 a b) := tc_inv a b (p63464 a b)
theorem p63466 : (c10328 a b) = (c10380 a b) := tc_sym (p63459 a b)
theorem p63467 : (c10328 a b) * TCGen.eval a b TCGen.a = (c9954 a b) := tc_cong a b (p63466 a b) (p63294 a b) rfl
theorem p63468 : (c9954 a b) * TCGen.eval a b TCGen.A = (c10328 a b) := tc_inv a b (p63467 a b)
theorem p63469 : (c10328 a b) = (c10380 a b) := tc_sym (p63459 a b)
theorem p63470 : (c10328 a b) * TCGen.eval a b TCGen.B = (c10379 a b) := tc_cong a b (p63469 a b) (p63293 a b) rfl
theorem p63471 : (c10379 a b) * TCGen.eval a b TCGen.b = (c10328 a b) := tc_inv a b (p63470 a b)
theorem p63472 : (c10315 a b) * TCGen.eval a b TCGen.A = (c10314 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1801 a b)) (p22729 a b)) (p5983 a b)) (p5981 a b)) (p22970 a b)) (p20168 a b)) (p22926 a b)) (p56142 a b)) (p56147 a b)) (p60958 a b)) (p61960 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1801 a b)) (p13198 a b)) (p54387 a b)) (p57159 a b)) (p57296 a b)) (p62234 a b)) rfl
theorem p63473 : (c10314 a b) * TCGen.eval a b TCGen.a = (c10315 a b) := tc_inv a b (p63472 a b)
theorem p63474 : (c9797 a b) * TCGen.eval a b TCGen.a = (c10111 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1804 a b)) (p15815 a b)) (p15764 a b)) (p16025 a b)) (p34686 a b)) (p24158 a b)) (p24160 a b)) (p61982 a b)) (p56278 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1804 a b)) (p5587 a b)) (p34674 a b)) (p21474 a b)) (p37211 a b)) (p44312 a b)) (p60593 a b)) (p59636 a b)) rfl
theorem p63475 : (c9797 a b) = (c10116 a b) := tc_col_i a b (p63474 a b) (p59668 a b) rfl
theorem p63476 : (c10116 a b) = (c9797 a b) := tc_sym (p63475 a b)
theorem p63477 : (c9797 a b) = (c10116 a b) := tc_sym (p63476 a b)
theorem p63478 : (c9797 a b) * TCGen.eval a b TCGen.a = (c10111 a b) := tc_cong a b (p63477 a b) (p59667 a b) rfl
theorem p63479 : (c10111 a b) * TCGen.eval a b TCGen.A = (c9797 a b) := tc_inv a b (p63478 a b)
theorem p63480 : (c9797 a b) = (c10116 a b) := tc_sym (p63476 a b)
theorem p63481 : (c9797 a b) * TCGen.eval a b TCGen.A = (c10107 a b) := tc_cong a b (p63480 a b) (p59666 a b) rfl
theorem p63482 : (c10107 a b) * TCGen.eval a b TCGen.a = (c9797 a b) := tc_inv a b (p63481 a b)
theorem p63483 : (c10345 a b) * TCGen.eval a b TCGen.a = (c10343 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1808 a b)) (p5594 a b)) (p34760 a b)) (p36057 a b)) (p33599 a b)) (p33900 a b)) (p62737 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1808 a b)) (p44824 a b)) (p49941 a b)) (p61844 a b)) (p63224 a b)) (p62570 a b)) rfl
theorem p63484 : (c10343 a b) * TCGen.eval a b TCGen.A = (c10345 a b) := tc_inv a b (p63483 a b)
theorem p63485 : (c10306 a b) * TCGen.eval a b TCGen.B = (c10393 a b) := rfl
theorem p63486 : (c10393 a b) * TCGen.eval a b TCGen.b = (c10306 a b) := tc_inv a b (p63485 a b)
theorem p63487 : (c10393 a b) * TCGen.eval a b TCGen.a = (c8924 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1832 a b)) (p40970 a b)) (p46084 a b)) (p63446 a b)) (p63485 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1832 a b)) (p10412 a b)) (p5698 a b)) (p5696 a b)) (p35384 a b)) (p35390 a b)) (p8339 a b)) (p7607 a b)) (p47608 a b)) (p47613 a b)) (p62056 a b)) (p47393 a b)) rfl
theorem p63489 : (c10393 a b) * TCGen.eval a b TCGen.B = (c10307 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1832 a b)) (p40970 a b)) (p45964 a b)) (p42965 a b)) (p46087 a b)) (p63446 a b)) (p63485 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1832 a b)) (p10412 a b)) (p5699 a b)) (p5701 a b)) (p5742 a b)) (p5766 a b)) (p54220 a b)) (p5737 a b)) (p32497 a b)) (p62358 a b)) rfl
theorem p63490 : (c10393 a b) = (c10374 a b) := tc_col_i a b (p63489 a b) (p63248 a b) rfl
theorem p63491 : (c10374 a b) = (c10393 a b) := tc_sym (p63490 a b)
theorem p63492 : (c10393 a b) = (c10374 a b) := tc_sym (p63491 a b)
theorem p63493 : (c10374 a b) = (c10393 a b) := tc_sym (p63492 a b)
theorem p63494 : (c10374 a b) * TCGen.eval a b TCGen.a = (c8924 a b) := tc_cong a b (p63493 a b) (p63487 a b) rfl
theorem p63495 : (c8924 a b) * TCGen.eval a b TCGen.A = (c10374 a b) := tc_inv a b (p63494 a b)
theorem p63496 : (c10374 a b) = (c10393 a b) := tc_sym (p63492 a b)
theorem p63497 : (c10374 a b) * TCGen.eval a b TCGen.b = (c10306 a b) := tc_cong a b (p63496 a b) (p63486 a b) rfl
theorem p63498 : (c10306 a b) * TCGen.eval a b TCGen.B = (c10374 a b) := tc_inv a b (p63497 a b)
theorem p63499 : (c5076 a b) * TCGen.eval a b TCGen.a = (c9585 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1841 a b)) (p17732 a b)) (p6907 a b)) (p6903 a b)) (p28936 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1841 a b)) (p5730 a b)) (p20163 a b)) (p31492 a b)) (p31498 a b)) (p60726 a b)) (p62663 a b)) (p61854 a b)) (p53302 a b)) (p58918 a b)) (p58920 a b)) (p53650 a b)) rfl
theorem p63500 : (c9585 a b) * TCGen.eval a b TCGen.A = (c5076 a b) := tc_inv a b (p63499 a b)
theorem p63501 : (c10376 a b) * TCGen.eval a b TCGen.b = (c10394 a b) := rfl
theorem p63502 : (c10394 a b) * TCGen.eval a b TCGen.B = (c10376 a b) := tc_inv a b (p63501 a b)
theorem p63503 : (c10394 a b) * TCGen.eval a b TCGen.b = (c10375 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1856 a b)) (p50370 a b)) (p50372 a b)) (p59585 a b)) (p63265 a b)) (p63501 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1856 a b)) (p5765 a b)) (p5740 a b)) (p32497 a b)) (p62926 a b)) (p63498 a b)) (p63250 a b)) rfl
theorem p63505 : (c7152 a b) * TCGen.eval a b TCGen.a = (c9983 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1861 a b)) (p5777 a b)) (p36905 a b)) (p23702 a b)) (p23704 a b)) (p23706 a b)) (p36707 a b)) (p13054 a b)) (p26428 a b)) (p31888 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1861 a b)) (p41974 a b)) (p58773 a b)) (p62930 a b)) (p62928 a b)) (p26431 a b)) (p63359 a b)) rfl
theorem p63506 : (c9983 a b) * TCGen.eval a b TCGen.A = (c7152 a b) := tc_inv a b (p63505 a b)
theorem p63507 : (c10046 a b) * TCGen.eval a b TCGen.A = (c10395 a b) := rfl
theorem p63508 : (c10395 a b) * TCGen.eval a b TCGen.a = (c10046 a b) := tc_inv a b (p63507 a b)
theorem p63510 : (c10319 a b) * TCGen.eval a b TCGen.a = (c10387 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1927 a b)) (p45270 a b)) (p15426 a b)) (p20477 a b)) (p42204 a b)) (p42206 a b)) (p42208 a b)) (p61944 a b)) (p62585 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1927 a b)) (p6011 a b)) (p41735 a b)) (p44788 a b)) (p44786 a b)) (p58229 a b)) (p58275 a b)) (p63408 a b)) rfl
theorem p63511 : (c10387 a b) * TCGen.eval a b TCGen.A = (c10319 a b) := tc_inv a b (p63510 a b)
theorem p63512 : (c10353 a b) * TCGen.eval a b TCGen.A = (c10205 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1986 a b)) (p6163 a b)) (p22955 a b)) (p13898 a b)) (p13896 a b)) (p46824 a b)) (p10944 a b)) (p30948 a b)) (p53279 a b)) (p17108 a b)) (p62875 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c1986 a b)) (p23269 a b)) (p23271 a b)) (p58425 a b)) (p62908 a b)) (p60480 a b)) rfl
theorem p63514 : (c10000 a b) * TCGen.eval a b TCGen.a = (c10396 a b) := rfl
theorem p63515 : (c10396 a b) * TCGen.eval a b TCGen.A = (c10000 a b) := tc_inv a b (p63514 a b)
theorem p63516 : (c10396 a b) * TCGen.eval a b TCGen.b = (c6067 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2037 a b)) (p6456 a b)) (p6458 a b)) (p23079 a b)) (p55697 a b)) (p55696 a b)) (p11204 a b)) (p58489 a b)) (p62908 a b)) (p62907 a b)) (p63514 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2037 a b)) (p6456 a b)) (p37364 a b)) (p40569 a b)) (p24271 a b)) (p24270 a b)) rfl
theorem p63518 : (c10396 a b) * TCGen.eval a b TCGen.B = (c4493 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2038 a b)) (p6458 a b)) (p20180 a b)) (p55677 a b)) (p11206 a b)) (p11204 a b)) (p22194 a b)) (p48213 a b)) (p58425 a b)) (p63514 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2038 a b)) (p13794 a b)) (p47579 a b)) (p52930 a b)) (p40569 a b)) (p35858 a b)) (p15308 a b)) rfl
theorem p63519 : (c10396 a b) = (c10350 a b) := tc_col_i a b (p63518 a b) (p62848 a b) rfl
theorem p63520 : (c10350 a b) = (c10396 a b) := tc_sym (p63519 a b)
theorem p63521 : (c10396 a b) = (c10350 a b) := tc_sym (p63520 a b)
theorem p63522 : (c10350 a b) = (c10396 a b) := tc_sym (p63521 a b)
theorem p63523 : (c10350 a b) * TCGen.eval a b TCGen.A = (c10000 a b) := tc_cong a b (p63522 a b) (p63515 a b) rfl
theorem p63524 : (c10000 a b) * TCGen.eval a b TCGen.a = (c10350 a b) := tc_inv a b (p63523 a b)
theorem p63525 : (c10350 a b) = (c10396 a b) := tc_sym (p63521 a b)
theorem p63526 : (c10350 a b) * TCGen.eval a b TCGen.b = (c6067 a b) := tc_cong a b (p63525 a b) (p63516 a b) rfl
theorem p63527 : (c6067 a b) * TCGen.eval a b TCGen.B = (c10350 a b) := tc_inv a b (p63526 a b)
theorem p63528 : (c10353 a b) * TCGen.eval a b TCGen.a = (c9889 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2078 a b)) (p7764 a b)) (p6508 a b)) (p31051 a b)) (p17038 a b)) (p17105 a b)) (p62875 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2078 a b)) (p20335 a b)) (p39354 a b)) (p51563 a b)) (p57279 a b)) (p57304 a b)) rfl
theorem p63529 : (c10353 a b) = (c10207 a b) := tc_col_i a b (p63528 a b) (p60476 a b) rfl
theorem p63530 : (c10207 a b) = (c10353 a b) := tc_sym (p63529 a b)
theorem p63531 : (c10353 a b) = (c10207 a b) := tc_sym (p63530 a b)
theorem p63532 : (c10207 a b) = (c10353 a b) := tc_sym (p63531 a b)
theorem p63533 : (c10207 a b) * TCGen.eval a b TCGen.A = (c10205 a b) := tc_cong a b (p63532 a b) (p63512 a b) rfl
theorem p63534 : (c10205 a b) * TCGen.eval a b TCGen.a = (c10207 a b) := tc_inv a b (p63533 a b)
theorem p63535 : (c10207 a b) = (c10353 a b) := tc_sym (p63531 a b)
theorem p63536 : (c10207 a b) * TCGen.eval a b TCGen.b = (c5743 a b) := tc_cong a b (p63535 a b) (p62873 a b) rfl
theorem p63537 : (c5743 a b) * TCGen.eval a b TCGen.B = (c10207 a b) := tc_inv a b (p63536 a b)
theorem p63538 : (c10207 a b) = (c10353 a b) := tc_sym (p63531 a b)
theorem p63539 : (c10207 a b) * TCGen.eval a b TCGen.B = (c5018 a b) := tc_cong a b (p63538 a b) (p62874 a b) rfl
theorem p63540 : (c5018 a b) * TCGen.eval a b TCGen.b = (c10207 a b) := tc_inv a b (p63539 a b)
theorem p63541 : (c10386 a b) * TCGen.eval a b TCGen.b = (c10104 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2124 a b)) (p43440 a b)) (p46268 a b)) (p46260 a b)) (p43436 a b)) (p63330 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2124 a b)) (p6697 a b)) (p38765 a b)) (p15243 a b)) (p20605 a b)) (p20601 a b)) (p20580 a b)) (p29952 a b)) (p29930 a b)) (p61043 a b)) (p59562 a b)) rfl
theorem p63542 : (c10104 a b) * TCGen.eval a b TCGen.B = (c10386 a b) := tc_inv a b (p63541 a b)
theorem p63543 : (c10386 a b) * TCGen.eval a b TCGen.B = (c10281 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2143 a b)) (p26890 a b)) (p54943 a b)) (p27269 a b)) (p27267 a b)) (p43391 a b)) (p63330 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2143 a b)) (p16480 a b)) (p40531 a b)) (p7950 a b)) (p53317 a b)) (p56369 a b)) (p56371 a b)) (p61724 a b)) (p61767 a b)) (p61765 a b)) rfl
theorem p63544 : (c10281 a b) * TCGen.eval a b TCGen.b = (c10386 a b) := tc_inv a b (p63543 a b)
theorem p63545 : (c9541 a b) * TCGen.eval a b TCGen.a = (c9893 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2164 a b)) (p7022 a b)) (p7055 a b)) (p7288 a b)) (p7290 a b)) (p60108 a b)) (p63259 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2164 a b)) (p7279 a b)) (p7277 a b)) (p7274 a b)) (p56741 a b)) (p57343 a b)) rfl
theorem p63546 : (c9541 a b) = (c9894 a b) := tc_col_i a b (p63545 a b) (p57340 a b) rfl
theorem p63547 : (c9894 a b) = (c9541 a b) := tc_sym (p63546 a b)
theorem p63548 : (c9541 a b) = (c9894 a b) := tc_sym (p63547 a b)
theorem p63549 : (c9541 a b) * TCGen.eval a b TCGen.a = (c9893 a b) := tc_cong a b (p63548 a b) (p57341 a b) rfl
theorem p63550 : (c9893 a b) * TCGen.eval a b TCGen.A = (c9541 a b) := tc_inv a b (p63549 a b)
theorem p63551 : (c10364 a b) * TCGen.eval a b TCGen.a = (c10397 a b) := rfl
theorem p63552 : (c10397 a b) * TCGen.eval a b TCGen.A = (c10364 a b) := tc_inv a b (p63551 a b)
theorem p63553 : (c10397 a b) * TCGen.eval a b TCGen.a = (c10050 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2190 a b)) (p22229 a b)) (p22273 a b)) (p52260 a b)) (p59500 a b)) (p58350 a b)) (p63108 a b)) (p63551 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2190 a b)) (p54052 a b)) (p58940 a b)) (p56797 a b)) (p58957 a b)) rfl
theorem p63554 : (c10050 a b) * TCGen.eval a b TCGen.A = (c10397 a b) := tc_inv a b (p63553 a b)
theorem p63555 : (c8428 a b) * TCGen.eval a b TCGen.a = (c10046 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2215 a b)) (p58477 a b)) (p54233 a b)) (p41869 a b)) (p43407 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2215 a b)) (p41641 a b)) (p41635 a b)) (p38374 a b)) (p15310 a b)) (p14389 a b)) (p29372 a b)) (p14522 a b)) (p14520 a b)) (p62302 a b)) (p62304 a b)) (p58795 a b)) rfl
theorem p63556 : (c8428 a b) = (c10395 a b) := tc_col_i a b (p63555 a b) (p63507 a b) rfl
theorem p63557 : (c10395 a b) = (c8428 a b) := tc_sym (p63556 a b)
theorem p63558 : (c8428 a b) = (c10395 a b) := tc_sym (p63557 a b)
theorem p63559 : (c8428 a b) * TCGen.eval a b TCGen.a = (c10046 a b) := tc_cong a b (p63558 a b) (p63508 a b) rfl
theorem p63560 : (c10046 a b) * TCGen.eval a b TCGen.A = (c8428 a b) := tc_inv a b (p63559 a b)
theorem p63561 : (c10174 a b) * TCGen.eval a b TCGen.a = (c8949 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2227 a b)) (p7065 a b)) (p47448 a b)) (p7260 a b)) (p7605 a b)) (p61174 a b)) (p58557 a b)) (p61520 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2227 a b)) (p7338 a b)) (p51330 a b)) (p44898 a b)) (p51320 a b)) rfl
theorem p63562 : (c8949 a b) * TCGen.eval a b TCGen.A = (c10174 a b) := tc_inv a b (p63561 a b)
theorem p63563 : (c10112 a b) * TCGen.eval a b TCGen.b = (c9883 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2258 a b)) (p44584 a b)) (p57482 a b)) (p62590 a b)) (p59636 a b)) (p59630 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2258 a b)) (p29452 a b)) (p12878 a b)) (p12876 a b)) (p29478 a b)) (p21328 a b)) (p42891 a b)) (p42917 a b)) (p42913 a b)) (p57187 a b)) (p57283 a b)) rfl
theorem p63564 : (c9883 a b) * TCGen.eval a b TCGen.B = (c10112 a b) := tc_inv a b (p63563 a b)
theorem p63565 : (c10172 a b) * TCGen.eval a b TCGen.a = (c10398 a b) := rfl
theorem p63566 : (c10398 a b) * TCGen.eval a b TCGen.A = (c10172 a b) := tc_inv a b (p63565 a b)
theorem p63567 : (c10398 a b) * TCGen.eval a b TCGen.a = (c10399 a b) := rfl
theorem p63568 : (c10399 a b) * TCGen.eval a b TCGen.A = (c10398 a b) := tc_inv a b (p63567 a b)
theorem p63569 : (c10399 a b) * TCGen.eval a b TCGen.a = (c10171 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2284 a b)) (p7245 a b)) (p7246 a b)) (p7605 a b)) (p59170 a b)) (p61194 a b)) (p62536 a b)) (p60268 a b)) (p62561 a b)) (p63565 a b)) (p63567 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2284 a b)) (p58557 a b)) (p60003 a b)) (p57849 a b)) (p63562 a b)) (p62564 a b)) rfl
theorem p63570 : (c10171 a b) * TCGen.eval a b TCGen.A = (c10399 a b) := tc_inv a b (p63569 a b)
theorem p63571 : (c10362 a b) * TCGen.eval a b TCGen.b = (c10399 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2284 a b)) (p7245 a b)) (p54953 a b)) (p49930 a b)) (p50833 a b)) (p50829 a b)) (p12656 a b)) (p12654 a b)) (p57375 a b)) (p32227 a b)) (p60467 a b)) (p63084 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2284 a b)) (p58557 a b)) (p61520 a b)) (p62564 a b)) (p63570 a b)) rfl
theorem p63573 : (c10398 a b) * TCGen.eval a b TCGen.b = (c10205 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2285 a b)) (p7605 a b)) (p59170 a b)) (p61187 a b)) (p62561 a b)) (p63565 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2285 a b)) (p54965 a b)) (p12340 a b)) (p12342 a b)) (p50835 a b)) (p50848 a b)) (p21004 a b)) (p57378 a b)) (p32116 a b)) (p60464 a b)) (p60469 a b)) rfl
theorem p63574 : (c10205 a b) * TCGen.eval a b TCGen.B = (c10398 a b) := tc_inv a b (p63573 a b)
theorem p63575 : (c10376 a b) * TCGen.eval a b TCGen.a = (c10157 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2343 a b)) (p7544 a b)) (p21884 a b)) (p48836 a b)) (p59125 a b)) (p50375 a b)) (p59585 a b)) (p63265 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2343 a b)) (p41435 a b)) (p58679 a b)) (p58676 a b)) (p60204 a b)) rfl
theorem p63576 : (c10376 a b) = (c10384 a b) := tc_col_i a b (p63575 a b) (p63309 a b) rfl
theorem p63577 : (c10384 a b) = (c10376 a b) := tc_sym (p63576 a b)
theorem p63578 : (c10376 a b) = (c10384 a b) := tc_sym (p63577 a b)
theorem p63579 : (c10376 a b) * TCGen.eval a b TCGen.a = (c10157 a b) := tc_cong a b (p63578 a b) (p63308 a b) rfl
theorem p63580 : (c10157 a b) * TCGen.eval a b TCGen.A = (c10376 a b) := tc_inv a b (p63579 a b)
theorem p63581 : (c10376 a b) = (c10384 a b) := tc_sym (p63577 a b)
theorem p63582 : (c10394 a b) = (c10385 a b) := tc_col a b (p63581 a b) (p63501 a b) (p63313 a b)
theorem p63583 : (c10385 a b) = (c10394 a b) := tc_sym (p63582 a b)
theorem p63584 : (c10394 a b) = (c10385 a b) := tc_sym (p63583 a b)
theorem p63588 : (c10385 a b) = (c10394 a b) := tc_sym (p63584 a b)
theorem p63589 : (c10382 a b) = (c10375 a b) := tc_col a b (p63588 a b) (p63311 a b) (p63503 a b)
theorem p63590 : (c10375 a b) = (c10382 a b) := tc_sym (p63589 a b)
theorem p63591 : (c10382 a b) = (c10375 a b) := tc_sym (p63590 a b)
theorem p63592 : (c10385 a b) = (c10394 a b) := tc_sym (p63584 a b)
theorem p63593 : (c10385 a b) * TCGen.eval a b TCGen.B = (c10376 a b) := tc_cong a b (p63592 a b) (p63502 a b) rfl
theorem p63594 : (c10376 a b) * TCGen.eval a b TCGen.b = (c10385 a b) := tc_inv a b (p63593 a b)
theorem p63595 : (c10375 a b) = (c10382 a b) := tc_sym (p63591 a b)
theorem p63596 : (c10375 a b) * TCGen.eval a b TCGen.A = (c9269 a b) := tc_cong a b (p63595 a b) (p63303 a b) rfl
theorem p63597 : (c9269 a b) * TCGen.eval a b TCGen.a = (c10375 a b) := tc_inv a b (p63596 a b)
theorem p63598 : (c10375 a b) = (c10382 a b) := tc_sym (p63591 a b)
theorem p63599 : (c10375 a b) * TCGen.eval a b TCGen.B = (c10385 a b) := tc_cong a b (p63598 a b) (p63310 a b) rfl
theorem p63600 : (c10385 a b) * TCGen.eval a b TCGen.b = (c10375 a b) := tc_inv a b (p63599 a b)
theorem p63601 : (c10360 a b) * TCGen.eval a b TCGen.a = (c10400 a b) := rfl
theorem p63602 : (c10400 a b) * TCGen.eval a b TCGen.A = (c10360 a b) := tc_inv a b (p63601 a b)
theorem p63603 : (c10400 a b) * TCGen.eval a b TCGen.a = (c10314 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2412 a b)) (p17650 a b)) (p17745 a b)) (p26831 a b)) (p39825 a b)) (p62041 a b)) (p63003 a b)) (p63601 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2412 a b)) (p54230 a b)) (p61714 a b)) (p61953 a b)) (p61957 a b)) rfl
theorem p63604 : (c10314 a b) * TCGen.eval a b TCGen.A = (c10400 a b) := tc_inv a b (p63603 a b)
theorem p63605 : (c9528 a b) * TCGen.eval a b TCGen.a = (c10401 a b) := rfl
theorem p63606 : (c10401 a b) * TCGen.eval a b TCGen.A = (c9528 a b) := tc_inv a b (p63605 a b)
theorem p63607 : (c10401 a b) * TCGen.eval a b TCGen.b = (c9227 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2525 a b)) (p45803 a b)) (p10415 a b)) (p45815 a b)) (p52940 a b)) (p63605 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2525 a b)) (p12584 a b)) (p12447 a b)) (p12595 a b)) (p40785 a b)) (p40787 a b)) (p50237 a b)) (p50194 a b)) (p49684 a b)) (p48397 a b)) (p50147 a b)) rfl
theorem p63608 : (c9227 a b) * TCGen.eval a b TCGen.B = (c10401 a b) := tc_inv a b (p63607 a b)
theorem p63609 : (c10365 a b) * TCGen.eval a b TCGen.b = (c10402 a b) := rfl
theorem p63610 : (c10402 a b) * TCGen.eval a b TCGen.B = (c10365 a b) := tc_inv a b (p63609 a b)
theorem p63611 : (c10402 a b) * TCGen.eval a b TCGen.a = (c10280 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2539 a b)) (p49114 a b)) (p10089 a b)) (p50028 a b)) (p59550 a b)) (p63336 a b)) (p63609 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2539 a b)) (p50346 a b)) (p12512 a b)) (p12510 a b)) (p45519 a b)) (p8432 a b)) (p56354 a b)) (p59663 a b)) (p63339 a b)) (p61760 a b)) rfl
theorem p63612 : (c10280 a b) * TCGen.eval a b TCGen.A = (c10402 a b) := tc_inv a b (p63611 a b)
theorem p63613 : (c9242 a b) * TCGen.eval a b TCGen.a = (c10193 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2640 a b)) (p51838 a b)) (p45535 a b)) (p40949 a b)) (p40943 a b)) (p43643 a b)) (p44068 a b)) (p48364 a b)) (p51192 a b)) (p50147 a b)) (p50291 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2640 a b)) (p55616 a b)) (p57758 a b)) (p58799 a b)) (p60390 a b)) (p60467 a b)) rfl
theorem p63614 : (c9242 a b) = (c10362 a b) := tc_col_i a b (p63613 a b) (p63084 a b) rfl
theorem p63615 : (c10362 a b) = (c9242 a b) := tc_sym (p63614 a b)
theorem p63616 : (c9242 a b) = (c10362 a b) := tc_sym (p63615 a b)
theorem p63617 : (c9242 a b) * TCGen.eval a b TCGen.a = (c10193 a b) := tc_cong a b (p63616 a b) (p63085 a b) rfl
theorem p63618 : (c10193 a b) * TCGen.eval a b TCGen.A = (c9242 a b) := tc_inv a b (p63617 a b)
theorem p63619 : (c9242 a b) = (c10362 a b) := tc_sym (p63615 a b)
theorem p63620 : (c9242 a b) * TCGen.eval a b TCGen.b = (c10399 a b) := tc_cong a b (p63619 a b) (p63571 a b) rfl
theorem p63621 : (c10399 a b) * TCGen.eval a b TCGen.B = (c9242 a b) := tc_inv a b (p63620 a b)
theorem p63622 : (c9950 a b) * TCGen.eval a b TCGen.A = (c10403 a b) := rfl
theorem p63623 : (c10403 a b) * TCGen.eval a b TCGen.a = (c9950 a b) := tc_inv a b (p63622 a b)
theorem p63625 : (c9875 a b) * TCGen.eval a b TCGen.a = (c10403 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2731 a b)) (p21674 a b)) (p54739 a b)) (p54735 a b)) (p61403 a b)) (p39733 a b)) (p30531 a b)) (p61391 a b)) (p61396 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2731 a b)) (p26022 a b)) (p38102 a b)) (p41338 a b)) (p41351 a b)) (p54327 a b)) (p57962 a b)) (p63622 a b)) rfl
theorem p63626 : (c10403 a b) * TCGen.eval a b TCGen.A = (c9875 a b) := tc_inv a b (p63625 a b)
theorem p63627 : (c10401 a b) * TCGen.eval a b TCGen.B = (c10399 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2944 a b)) (p29086 a b)) (p37189 a b)) (p51192 a b)) (p50147 a b)) (p63608 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c2944 a b)) (p37176 a b)) (p56710 a b)) (p48424 a b)) (p58706 a b)) (p60240 a b)) (p63570 a b)) rfl
theorem p63629 : (c10373 a b) * TCGen.eval a b TCGen.a = (c10402 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3032 a b)) (p52367 a b)) (p52361 a b)) (p13908 a b)) (p13906 a b)) (p52922 a b)) (p5387 a b)) (p61896 a b)) (p61898 a b)) (p61816 a b)) (p63244 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3032 a b)) (p9955 a b)) (p47711 a b)) (p63119 a b)) (p63132 a b)) (p63609 a b)) rfl
theorem p63630 : (c10402 a b) * TCGen.eval a b TCGen.A = (c10373 a b) := tc_inv a b (p63629 a b)
theorem p63631 : (c10402 a b) * TCGen.eval a b TCGen.b = (c10343 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3083 a b)) (p50028 a b)) (p52123 a b)) (p42498 a b)) (p62497 a b)) (p63336 a b)) (p63609 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3083 a b)) (p10088 a b)) (p38295 a b)) (p37219 a b)) (p37217 a b)) (p62256 a b)) (p62174 a b)) (p62528 a b)) (p60697 a b)) (p62567 a b)) rfl
theorem p63632 : (c10343 a b) * TCGen.eval a b TCGen.B = (c10402 a b) := tc_inv a b (p63631 a b)
theorem p63633 : (c10401 a b) * TCGen.eval a b TCGen.a = (c10391 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3188 a b)) (p10417 a b)) (p45824 a b)) (p49676 a b)) (p52940 a b)) (p63605 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3188 a b)) (p45930 a b)) (p43724 a b)) (p43726 a b)) (p30961 a b)) (p60507 a b)) (p52472 a b)) (p60900 a b)) (p27513 a b)) (p52935 a b)) (p63441 a b)) rfl
theorem p63634 : (c10401 a b) = (c10392 a b) := tc_col_i a b (p63633 a b) (p63438 a b) rfl
theorem p63635 : (c10392 a b) = (c10401 a b) := tc_sym (p63634 a b)
theorem p63636 : (c10401 a b) = (c10392 a b) := tc_sym (p63635 a b)
theorem p63637 : (c10392 a b) = (c10401 a b) := tc_sym (p63636 a b)
theorem p63638 : (c10392 a b) * TCGen.eval a b TCGen.A = (c9528 a b) := tc_cong a b (p63637 a b) (p63606 a b) rfl
theorem p63639 : (c9528 a b) * TCGen.eval a b TCGen.a = (c10392 a b) := tc_inv a b (p63638 a b)
theorem p63640 : (c10392 a b) = (c10401 a b) := tc_sym (p63636 a b)
theorem p63641 : (c10392 a b) * TCGen.eval a b TCGen.b = (c9227 a b) := tc_cong a b (p63640 a b) (p63607 a b) rfl
theorem p63642 : (c9227 a b) * TCGen.eval a b TCGen.B = (c10392 a b) := tc_inv a b (p63641 a b)
theorem p63643 : (c10392 a b) = (c10401 a b) := tc_sym (p63636 a b)
theorem p63644 : (c10392 a b) * TCGen.eval a b TCGen.B = (c10399 a b) := tc_cong a b (p63643 a b) (p63627 a b) rfl
theorem p63645 : (c10399 a b) * TCGen.eval a b TCGen.b = (c10392 a b) := tc_inv a b (p63644 a b)
theorem p63646 : (c10398 a b) * TCGen.eval a b TCGen.B = (c10387 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3404 a b)) (p11012 a b)) (p20165 a b)) (p55920 a b)) (p57153 a b)) (p60247 a b)) (p60245 a b)) (p63565 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3404 a b)) (p22193 a b)) (p58489 a b)) (p62908 a b)) (p63370 a b)) rfl
theorem p63647 : (c10387 a b) * TCGen.eval a b TCGen.b = (c10398 a b) := tc_inv a b (p63646 a b)
theorem p63648 : (c9604 a b) * TCGen.eval a b TCGen.a = (c10087 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3428 a b)) (p11069 a b)) (p34501 a b)) (p33250 a b)) (p49423 a b)) (p58243 a b)) (p58249 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3428 a b)) (p35041 a b)) (p35038 a b)) (p57788 a b)) (p25891 a b)) (p59332 a b)) rfl
theorem p63649 : (c9604 a b) = (c10372 a b) := tc_col_i a b (p63648 a b) (p63239 a b) rfl
theorem p63650 : (c10372 a b) = (c9604 a b) := tc_sym (p63649 a b)
theorem p63651 : (c9604 a b) = (c10372 a b) := tc_sym (p63650 a b)
theorem p63652 : (c9604 a b) * TCGen.eval a b TCGen.a = (c10087 a b) := tc_cong a b (p63651 a b) (p63240 a b) rfl
theorem p63653 : (c10087 a b) * TCGen.eval a b TCGen.A = (c9604 a b) := tc_inv a b (p63652 a b)
theorem p63654 : (c10403 a b) * TCGen.eval a b TCGen.B = (c10397 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3448 a b)) (p30531 a b)) (p61391 a b)) (p61396 a b)) (p63255 a b)) (p63254 a b)) (p63625 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3448 a b)) (p30531 a b)) (p30533 a b)) (p61367 a b)) (p58806 a b)) (p58805 a b)) (p58807 a b)) (p63554 a b)) (p63552 a b)) (p63551 a b)) rfl
theorem p63655 : (c10397 a b) * TCGen.eval a b TCGen.b = (c10403 a b) := tc_inv a b (p63654 a b)
theorem p63656 : (c10403 a b) * TCGen.eval a b TCGen.b = (c10400 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3556 a b)) (p11499 a b)) (p11501 a b)) (p26931 a b)) (p54489 a b)) (p53404 a b)) (p50124 a b)) (p57268 a b)) (p57127 a b)) (p63625 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3556 a b)) (p29533 a b)) (p60956 a b)) (p56159 a b)) (p61905 a b)) (p63003 a b)) (p63601 a b)) rfl
theorem p63657 : (c10400 a b) * TCGen.eval a b TCGen.B = (c10403 a b) := tc_inv a b (p63656 a b)
theorem p63658 : (c10385 a b) * TCGen.eval a b TCGen.A = (c10404 a b) := rfl
theorem p63659 : (c10404 a b) * TCGen.eval a b TCGen.a = (c10385 a b) := tc_inv a b (p63658 a b)
theorem p63660 : (c10404 a b) * TCGen.eval a b TCGen.b = (c10397 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3726 a b)) (p50861 a b)) (p57204 a b)) (p59617 a b)) (p59585 a b)) (p63265 a b)) (p63594 a b)) (p63658 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3726 a b)) (p12342 a b)) (p12344 a b)) (p50832 a b)) (p49932 a b)) (p58029 a b)) (p63018 a b)) (p58957 a b)) (p63554 a b)) rfl
theorem p63661 : (c10397 a b) * TCGen.eval a b TCGen.B = (c10404 a b) := tc_inv a b (p63660 a b)
theorem p63662 : (c10385 a b) * TCGen.eval a b TCGen.a = (c10405 a b) := rfl
theorem p63663 : (c10405 a b) * TCGen.eval a b TCGen.A = (c10385 a b) := tc_inv a b (p63662 a b)
theorem p63664 : (c10405 a b) * TCGen.eval a b TCGen.b = (c10112 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3784 a b)) (p12493 a b)) (p12495 a b)) (p42863 a b)) (p52165 a b)) (p63103 a b)) (p63268 a b)) (p63580 a b)) (p63594 a b)) (p63662 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3784 a b)) (p31186 a b)) (p49990 a b)) (p49992 a b)) (p60593 a b)) (p59636 a b)) (p59630 a b)) rfl
theorem p63665 : (c10112 a b) * TCGen.eval a b TCGen.B = (c10405 a b) := tc_inv a b (p63664 a b)
theorem p63666 : (c10379 a b) * TCGen.eval a b TCGen.A = (c10405 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3830 a b)) (p50805 a b)) (p51006 a b)) (p58940 a b)) (p58945 a b)) (p63462 a b)) (p63464 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c3830 a b)) (p12655 a b)) (p12657 a b)) (p50848 a b)) (p20989 a b)) (p50854 a b)) (p59125 a b)) (p59595 a b)) (p59633 a b)) (p63665 a b)) rfl
theorem p63667 : (c10405 a b) * TCGen.eval a b TCGen.a = (c10379 a b) := tc_inv a b (p63666 a b)
theorem p63668 : (c10400 a b) * TCGen.eval a b TCGen.b = (c10404 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4356 a b)) (p14884 a b)) (p44154 a b)) (p26532 a b)) (p54327 a b)) (p63254 a b)) (p63625 a b)) (p63656 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4356 a b)) (p54466 a b)) (p50760 a b)) (p57286 a b)) (p57283 a b)) (p63564 a b)) (p63665 a b)) (p63663 a b)) (p63658 a b)) rfl
theorem p63669 : (c10404 a b) * TCGen.eval a b TCGen.B = (c10400 a b) := tc_inv a b (p63668 a b)
theorem p63670 : (c10405 a b) * TCGen.eval a b TCGen.B = (c10321 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4356 a b)) (p14884 a b)) (p44154 a b)) (p54323 a b)) (p54324 a b)) (p63254 a b)) (p63625 a b)) (p63654 a b)) (p63661 a b)) (p63659 a b)) (p63662 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4356 a b)) (p14885 a b)) (p57751 a b)) (p57286 a b)) (p57283 a b)) (p62153 a b)) rfl
theorem p63671 : (c10321 a b) * TCGen.eval a b TCGen.b = (c10405 a b) := tc_inv a b (p63670 a b)
theorem p63672 : (c10379 a b) * TCGen.eval a b TCGen.a = (c10404 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4791 a b)) (p16455 a b)) (p52064 a b)) (p58949 a b)) (p58951 a b)) (p63462 a b)) (p63464 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c4791 a b)) (p39653 a b)) (p14453 a b)) (p36016 a b)) (p57158 a b)) (p57162 a b)) (p57296 a b)) (p62234 a b)) (p63604 a b)) (p63668 a b)) rfl
theorem p63673 : (c10404 a b) * TCGen.eval a b TCGen.A = (c10379 a b) := tc_inv a b (p63672 a b)

end BurnsideFiniteness.B24
