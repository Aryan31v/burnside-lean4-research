import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf13

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p45951 : (c8412 a b) * TCGen.eval a b TCGen.b = (c1003 a b) := tc_cong a b (p45950 a b) (p43364 a b) rfl
theorem p45952 : (c1003 a b) * TCGen.eval a b TCGen.B = (c8412 a b) := tc_inv a b (p45951 a b)
theorem p45953 : (c8409 a b) = (c8414 a b) := tc_sym (p45949 a b)
theorem p45954 : (c8409 a b) * TCGen.eval a b TCGen.B = (c8228 a b) := tc_cong a b (p45953 a b) (p43367 a b) rfl
theorem p45955 : (c8228 a b) * TCGen.eval a b TCGen.b = (c8409 a b) := tc_inv a b (p45954 a b)
theorem p45956 : (c8092 a b) * TCGen.eval a b TCGen.B = (c3244 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c438 a b)) (p1203 a b)) (p10409 a b)) (p5697 a b)) (p10411 a b)) (p40970 a b)) (path_step a b (path_step a b (path_nil a b (c438 a b)) (p13671 a b)) (p13667 a b)) rfl
theorem p45957 : (c8092 a b) = (c8710 a b) := tc_col_i a b (p45956 a b) (p45868 a b) rfl
theorem p45958 : (c8710 a b) = (c8092 a b) := tc_sym (p45957 a b)
theorem p45959 : (c8092 a b) = (c8710 a b) := tc_sym (p45958 a b)
theorem p45960 : (c8093 a b) = (c8074 a b) := tc_col a b (p45959 a b) (p40972 a b) (p45870 a b)
theorem p45961 : (c8074 a b) = (c8093 a b) := tc_sym (p45960 a b)
theorem p45962 : (c8093 a b) = (c8074 a b) := tc_sym (p45961 a b)
theorem p45963 : (c8092 a b) = (c8710 a b) := tc_sym (p45958 a b)
theorem p45964 : (c8092 a b) * TCGen.eval a b TCGen.B = (c3244 a b) := tc_cong a b (p45963 a b) (p45869 a b) rfl
theorem p45965 : (c3244 a b) * TCGen.eval a b TCGen.b = (c8092 a b) := tc_inv a b (p45964 a b)
theorem p45966 : (c8074 a b) = (c8093 a b) := tc_sym (p45962 a b)
theorem p45967 : (c8074 a b) * TCGen.eval a b TCGen.A = (c8092 a b) := tc_cong a b (p45966 a b) (p40973 a b) rfl
theorem p45968 : (c8092 a b) * TCGen.eval a b TCGen.a = (c8074 a b) := tc_inv a b (p45967 a b)
theorem p45969 : (c8074 a b) = (c8093 a b) := tc_sym (p45962 a b)
theorem p45970 : (c8075 a b) = (c8094 a b) := tc_col a b (p45969 a b) (p40833 a b) (p40974 a b)
theorem p45971 : (c8094 a b) = (c8075 a b) := tc_sym (p45970 a b)
theorem p45975 : (c8075 a b) = (c8094 a b) := tc_sym (p45971 a b)
theorem p45976 : (c8072 a b) = (c8095 a b) := tc_col a b (p45975 a b) (p40831 a b) (p40976 a b)
theorem p45977 : (c8095 a b) = (c8072 a b) := tc_sym (p45976 a b)
theorem p45978 : (c8072 a b) = (c8095 a b) := tc_sym (p45977 a b)
theorem p45979 : (c8072 a b) * TCGen.eval a b TCGen.a = (c4957 a b) := tc_cong a b (p45978 a b) (p40978 a b) rfl
theorem p45980 : (c4957 a b) * TCGen.eval a b TCGen.A = (c8072 a b) := tc_inv a b (p45979 a b)
theorem p45981 : (c4076 a b) * TCGen.eval a b TCGen.a = (c8729 a b) := rfl
theorem p45982 : (c8729 a b) * TCGen.eval a b TCGen.A = (c4076 a b) := tc_inv a b (p45981 a b)
theorem p45983 : (c8729 a b) * TCGen.eval a b TCGen.b = (c8229 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c438 a b)) (p1203 a b)) (p1204 a b)) (p10395 a b)) (p10390 a b)) (p10273 a b)) (p10275 a b)) (p43697 a b)) (p45981 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c438 a b)) (p2998 a b)) (p43215 a b)) (p42054 a b)) rfl
theorem p45984 : (c8229 a b) * TCGen.eval a b TCGen.B = (c8729 a b) := tc_inv a b (p45983 a b)
theorem p45985 : (c1918 a b) * TCGen.eval a b TCGen.a = (c8730 a b) := rfl
theorem p45986 : (c8730 a b) * TCGen.eval a b TCGen.A = (c1918 a b) := tc_inv a b (p45985 a b)
theorem p45987 : (c8730 a b) * TCGen.eval a b TCGen.b = (c8731 a b) := rfl
theorem p45989 : (c8731 a b) * TCGen.eval a b TCGen.b = (c8732 a b) := rfl
theorem p45990 : (c8732 a b) * TCGen.eval a b TCGen.B = (c8731 a b) := tc_inv a b (p45989 a b)
theorem p45991 : (c8732 a b) * TCGen.eval a b TCGen.a = (c8412 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c438 a b)) (p1203 a b)) (p1201 a b)) (p5693 a b)) (p19933 a b)) (p32819 a b)) (p5991 a b)) (p45985 a b)) (p45987 a b)) (p45989 a b)) (path_step a b (path_step a b (path_nil a b (c438 a b)) (p2998 a b)) (p45952 a b)) rfl
theorem p45992 : (c8412 a b) * TCGen.eval a b TCGen.A = (c8732 a b) := tc_inv a b (p45991 a b)
theorem p45993 : (c8730 a b) * TCGen.eval a b TCGen.B = (c8733 a b) := rfl
theorem p45994 : (c8733 a b) * TCGen.eval a b TCGen.b = (c8730 a b) := tc_inv a b (p45993 a b)
theorem p45995 : (c8733 a b) * TCGen.eval a b TCGen.B = (c8732 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c438 a b)) (p1203 a b)) (p10409 a b)) (p5696 a b)) (p19933 a b)) (p15140 a b)) (p22747 a b)) (p45985 a b)) (p45993 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c438 a b)) (p13671 a b)) (p43362 a b)) (p45992 a b)) rfl
theorem p45996 : (c8732 a b) * TCGen.eval a b TCGen.b = (c8733 a b) := tc_inv a b (p45995 a b)
theorem p46000 : (c5122 a b) * TCGen.eval a b TCGen.a = (c3026 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c438 a b)) (p1203 a b)) (p1204 a b)) (p1244 a b)) (p41568 a b)) (p41648 a b)) (p6973 a b)) (p17178 a b)) (p41729 a b)) (p37048 a b)) (p44785 a b)) (p44787 a b)) (p17480 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c438 a b)) (p13671 a b)) (p13667 a b)) (p10554 a b)) rfl
theorem p46001 : (c5122 a b) = (c3133 a b) := tc_col_i a b (p46000 a b) (p32856 a b) rfl
theorem p46002 : (c3133 a b) = (c5122 a b) := tc_sym (p46001 a b)
theorem p46003 : (c5122 a b) = (c3133 a b) := tc_sym (p46002 a b)
theorem p46004 : (c3133 a b) = (c5122 a b) := tc_sym (p46003 a b)
theorem p46005 : (c3132 a b) = (c5348 a b) := tc_col a b (p46004 a b) (p10216 a b) (p20494 a b)
theorem p46006 : (c5348 a b) = (c3132 a b) := tc_sym (p46005 a b)
theorem p46007 : (c3133 a b) = (c5122 a b) := tc_sym (p46003 a b)
theorem p46008 : (c3133 a b) * TCGen.eval a b TCGen.b = (c5123 a b) := tc_cong a b (p46007 a b) (p17479 a b) rfl
theorem p46009 : (c5123 a b) * TCGen.eval a b TCGen.B = (c3133 a b) := tc_inv a b (p46008 a b)
theorem p46010 : (c3133 a b) = (c5122 a b) := tc_sym (p46003 a b)
theorem p46011 : (c8577 a b) = (c1927 a b) := tc_col a b (p46010 a b) (p44937 a b) (p37071 a b)
theorem p46012 : (c1927 a b) = (c8577 a b) := tc_sym (p46011 a b)
theorem p46013 : (c8577 a b) = (c1927 a b) := tc_sym (p46012 a b)
theorem p46014 : (c3132 a b) = (c5348 a b) := tc_sym (p46006 a b)
theorem p46015 : (c8412 a b) = (c5349 a b) := tc_col a b (p46014 a b) (p43362 a b) (p20496 a b)
theorem p46016 : (c5349 a b) = (c8412 a b) := tc_sym (p46015 a b)
theorem p46017 : (c8412 a b) = (c5349 a b) := tc_sym (p46016 a b)
theorem p46018 : (c1927 a b) = (c8577 a b) := tc_sym (p46013 a b)
theorem p46019 : (c4424 a b) = (c8612 a b) := tc_col a b (p46018 a b) (p45270 a b) (p45502 a b)
theorem p46020 : (c8612 a b) = (c4424 a b) := tc_sym (p46019 a b)
theorem p46021 : (c1927 a b) = (c8577 a b) := tc_sym (p46013 a b)
theorem p46022 : (c1879 a b) = (c8576 a b) := tc_col a b (p46021 a b) (p37067 a b) (p44935 a b)
theorem p46023 : (c8576 a b) = (c1879 a b) := tc_sym (p46022 a b)
theorem p46024 : (c1927 a b) = (c8577 a b) := tc_sym (p46013 a b)
theorem p46025 : (c1927 a b) * TCGen.eval a b TCGen.b = (c3133 a b) := tc_cong a b (p46024 a b) (p44936 a b) rfl
theorem p46026 : (c3133 a b) * TCGen.eval a b TCGen.B = (c1927 a b) := tc_inv a b (p46025 a b)
theorem p46030 : (c5349 a b) = (c8412 a b) := tc_sym (p46017 a b)
theorem p46031 : (c5349 a b) * TCGen.eval a b TCGen.A = (c8732 a b) := tc_cong a b (p46030 a b) (p45992 a b) rfl
theorem p46032 : (c8732 a b) * TCGen.eval a b TCGen.a = (c5349 a b) := tc_inv a b (p46031 a b)
theorem p46033 : (c5349 a b) = (c8412 a b) := tc_sym (p46017 a b)
theorem p46034 : (c5349 a b) * TCGen.eval a b TCGen.b = (c1003 a b) := tc_cong a b (p46033 a b) (p45951 a b) rfl
theorem p46035 : (c1003 a b) * TCGen.eval a b TCGen.B = (c5349 a b) := tc_inv a b (p46034 a b)
theorem p46036 : (c5349 a b) = (c8412 a b) := tc_sym (p46017 a b)
theorem p46037 : (c5349 a b) * TCGen.eval a b TCGen.B = (c3132 a b) := tc_cong a b (p46036 a b) (p43361 a b) rfl
theorem p46038 : (c3132 a b) * TCGen.eval a b TCGen.b = (c5349 a b) := tc_inv a b (p46037 a b)
theorem p46039 : (c4424 a b) = (c8612 a b) := tc_sym (p46020 a b)
theorem p46040 : (c4425 a b) = (c8613 a b) := tc_col a b (p46039 a b) (p15112 a b) (p45024 a b)
theorem p46041 : (c8613 a b) = (c4425 a b) := tc_sym (p46040 a b)
theorem p46042 : (c1879 a b) = (c8576 a b) := tc_sym (p46023 a b)
theorem p46043 : (c4534 a b) = (c8575 a b) := tc_col a b (p46042 a b) (p15675 a b) (p44933 a b)
theorem p46044 : (c8575 a b) = (c4534 a b) := tc_sym (p46043 a b)
theorem p46045 : (c4425 a b) = (c8613 a b) := tc_sym (p46041 a b)
theorem p46046 : (c7627 a b) = (c8614 a b) := tc_col a b (p46045 a b) (p45254 a b) (p45026 a b)
theorem p46047 : (c8614 a b) = (c7627 a b) := tc_sym (p46046 a b)
theorem p46048 : (c4534 a b) = (c8575 a b) := tc_sym (p46044 a b)
theorem p46049 : (c4515 a b) = (c8574 a b) := tc_col a b (p46048 a b) (p15456 a b) (p44931 a b)
theorem p46050 : (c8574 a b) = (c4515 a b) := tc_sym (p46049 a b)
theorem p46051 : (c7627 a b) = (c8614 a b) := tc_sym (p46047 a b)
theorem p46052 : (c7627 a b) * TCGen.eval a b TCGen.B = (c8615 a b) := tc_cong a b (p46051 a b) (p45028 a b) rfl
theorem p46053 : (c8615 a b) * TCGen.eval a b TCGen.b = (c7627 a b) := tc_inv a b (p46052 a b)
theorem p46054 : (c4515 a b) = (c8574 a b) := tc_sym (p46050 a b)
theorem p46055 : (c3229 a b) = (c8573 a b) := tc_col a b (p46054 a b) (p15607 a b) (p44929 a b)
theorem p46056 : (c8573 a b) = (c3229 a b) := tc_sym (p46055 a b)
theorem p46057 : (c3229 a b) = (c8573 a b) := tc_sym (p46056 a b)
theorem p46058 : (c4569 a b) = (c8572 a b) := tc_col a b (p46057 a b) (p15597 a b) (p44927 a b)
theorem p46059 : (c8572 a b) = (c4569 a b) := tc_sym (p46058 a b)
theorem p46060 : (c4569 a b) = (c8572 a b) := tc_sym (p46059 a b)
theorem p46061 : (c4569 a b) * TCGen.eval a b TCGen.A = (c3284 a b) := tc_cong a b (p46060 a b) (p45345 a b) rfl
theorem p46062 : (c3284 a b) * TCGen.eval a b TCGen.a = (c4569 a b) := tc_inv a b (p46061 a b)
theorem p46063 : (c4569 a b) = (c8572 a b) := tc_sym (p46059 a b)
theorem p46064 : (c4569 a b) * TCGen.eval a b TCGen.b = (c1785 a b) := tc_cong a b (p46063 a b) (p44925 a b) rfl
theorem p46065 : (c1785 a b) * TCGen.eval a b TCGen.B = (c4569 a b) := tc_inv a b (p46064 a b)
theorem p46066 : (c4569 a b) = (c8572 a b) := tc_sym (p46059 a b)
theorem p46067 : (c4569 a b) * TCGen.eval a b TCGen.B = (c8620 a b) := tc_cong a b (p46066 a b) (p45043 a b) rfl
theorem p46068 : (c8620 a b) * TCGen.eval a b TCGen.b = (c4569 a b) := tc_inv a b (p46067 a b)
theorem p46069 : (c8679 a b) * TCGen.eval a b TCGen.a = (c5349 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c438 a b)) (p1203 a b)) (p1204 a b)) (p10395 a b)) (p8223 a b)) (p1258 a b)) (p9834 a b)) (p40897 a b)) (p40944 a b)) (p4817 a b)) (p8430 a b)) (p8432 a b)) (p45736 a b)) (p45545 a b)) (path_step a b (path_step a b (path_nil a b (c438 a b)) (p2998 a b)) (p46035 a b)) rfl
theorem p46070 : (c8679 a b) = (c8732 a b) := tc_col_i a b (p46069 a b) (p46031 a b) rfl
theorem p46071 : (c8732 a b) = (c8679 a b) := tc_sym (p46070 a b)
theorem p46072 : (c8679 a b) = (c8732 a b) := tc_sym (p46071 a b)
theorem p46073 : (c8679 a b) * TCGen.eval a b TCGen.a = (c5349 a b) := tc_cong a b (p46072 a b) (p46032 a b) rfl
theorem p46074 : (c5349 a b) * TCGen.eval a b TCGen.A = (c8679 a b) := tc_inv a b (p46073 a b)
theorem p46075 : (c8679 a b) = (c8732 a b) := tc_sym (p46071 a b)
theorem p46076 : (c8680 a b) = (c8733 a b) := tc_col a b (p46075 a b) (p45547 a b) (p45996 a b)
theorem p46077 : (c8733 a b) = (c8680 a b) := tc_sym (p46076 a b)
theorem p46078 : (c8679 a b) = (c8732 a b) := tc_sym (p46071 a b)
theorem p46079 : (c8679 a b) * TCGen.eval a b TCGen.B = (c8731 a b) := tc_cong a b (p46078 a b) (p45990 a b) rfl
theorem p46080 : (c8731 a b) * TCGen.eval a b TCGen.b = (c8679 a b) := tc_inv a b (p46079 a b)
theorem p46081 : (c8680 a b) = (c8733 a b) := tc_sym (p46077 a b)
theorem p46082 : (c8680 a b) * TCGen.eval a b TCGen.b = (c8730 a b) := tc_cong a b (p46081 a b) (p45994 a b) rfl
theorem p46083 : (c8730 a b) * TCGen.eval a b TCGen.B = (c8680 a b) := tc_inv a b (p46082 a b)
theorem p46084 : (c8092 a b) * TCGen.eval a b TCGen.b = (c8735 a b) := rfl
theorem p46085 : (c8735 a b) * TCGen.eval a b TCGen.B = (c8092 a b) := tc_inv a b (p46084 a b)
theorem p46086 : (c8735 a b) * TCGen.eval a b TCGen.b = (c8367 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c438 a b)) (p1203 a b)) (p1201 a b)) (p5693 a b)) (p5695 a b)) (p5697 a b)) (p5699 a b)) (p5701 a b)) (p5710 a b)) (p40970 a b)) (p46084 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c438 a b)) (p2998 a b)) (p46035 a b)) (p46037 a b)) (p13667 a b)) (p42965 a b)) rfl
theorem p46087 : (c8367 a b) * TCGen.eval a b TCGen.B = (c8735 a b) := tc_inv a b (p46086 a b)
theorem p46088 : (c8729 a b) * TCGen.eval a b TCGen.a = (c8736 a b) := rfl
theorem p46089 : (c8736 a b) * TCGen.eval a b TCGen.A = (c8729 a b) := tc_inv a b (p46088 a b)
theorem p46090 : (c8736 a b) * TCGen.eval a b TCGen.a = (c3148 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c439 a b)) (p1244 a b)) (p13661 a b)) (p2998 a b)) (p2996 a b)) (p45420 a b)) (p45984 a b)) (p46088 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c439 a b)) (p10395 a b)) (p10379 a b)) (p43671 a b)) (p10275 a b)) rfl
theorem p46091 : (c3148 a b) * TCGen.eval a b TCGen.A = (c8736 a b) := tc_inv a b (p46090 a b)
theorem p46092 : (c3242 a b) * TCGen.eval a b TCGen.A = (c1987 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c439 a b)) (p1244 a b)) (p1246 a b)) (p1248 a b)) (p1249 a b)) (p10547 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c439 a b)) (p1244 a b)) (p41568 a b)) (p6170 a b)) (p6171 a b)) (p6169 a b)) (p6167 a b)) rfl
theorem p46093 : (c3242 a b) = (c1988 a b) := tc_col_i a b (p46092 a b) (p6166 a b) rfl
theorem p46094 : (c1988 a b) = (c3242 a b) := tc_sym (p46093 a b)
theorem p46095 : (c3242 a b) = (c1988 a b) := tc_sym (p46094 a b)
theorem p46096 : (c1988 a b) = (c3242 a b) := tc_sym (p46095 a b)
theorem p46097 : (c8716 a b) = (c8711 a b) := tc_col a b (p46096 a b) (p45884 a b) (p45872 a b)
theorem p46098 : (c8711 a b) = (c8716 a b) := tc_sym (p46097 a b)
theorem p46099 : (c8716 a b) = (c8711 a b) := tc_sym (p46098 a b)
theorem p46100 : (c1988 a b) = (c3242 a b) := tc_sym (p46095 a b)
theorem p46101 : (c3236 a b) = (c457 a b) := tc_col a b (p46100 a b) (p41573 a b) (p10548 a b)
theorem p46102 : (c457 a b) = (c3236 a b) := tc_sym (p46101 a b)
theorem p46103 : (c3236 a b) = (c457 a b) := tc_sym (p46102 a b)
theorem p46104 : (c8711 a b) = (c8716 a b) := tc_sym (p46099 a b)
theorem p46105 : (c8712 a b) = (c8717 a b) := tc_col a b (p46104 a b) (p45874 a b) (p45886 a b)
theorem p46106 : (c8717 a b) = (c8712 a b) := tc_sym (p46105 a b)
theorem p46107 : (c8711 a b) = (c8716 a b) := tc_sym (p46099 a b)
theorem p46108 : (c8711 a b) * TCGen.eval a b TCGen.A = (c1988 a b) := tc_cong a b (p46107 a b) (p45885 a b) rfl
theorem p46109 : (c1988 a b) * TCGen.eval a b TCGen.a = (c8711 a b) := tc_inv a b (p46108 a b)
theorem p46110 : (c457 a b) = (c3236 a b) := tc_sym (p46103 a b)
theorem p46111 : (c1245 a b) = (c3237 a b) := tc_col a b (p46110 a b) (p10269 a b) (p10533 a b)
theorem p46112 : (c3237 a b) = (c1245 a b) := tc_sym (p46111 a b)
theorem p46113 : (c457 a b) = (c3236 a b) := tc_sym (p46103 a b)
theorem p46114 : (c457 a b) * TCGen.eval a b TCGen.b = (c1988 a b) := tc_cong a b (p46113 a b) (p41574 a b) rfl
theorem p46115 : (c1988 a b) * TCGen.eval a b TCGen.B = (c457 a b) := tc_inv a b (p46114 a b)
theorem p46116 : (c8712 a b) = (c8717 a b) := tc_sym (p46106 a b)
theorem p46117 : (c8712 a b) * TCGen.eval a b TCGen.B = (c8718 a b) := tc_cong a b (p46116 a b) (p45888 a b) rfl
theorem p46119 : (c1245 a b) = (c3237 a b) := tc_sym (p46112 a b)
theorem p46120 : (c3241 a b) = (c3238 a b) := tc_col a b (p46119 a b) (p10544 a b) (p10535 a b)
theorem p46121 : (c3238 a b) = (c3241 a b) := tc_sym (p46120 a b)
theorem p46122 : (c3241 a b) = (c3238 a b) := tc_sym (p46121 a b)
theorem p46123 : (c3238 a b) = (c3241 a b) := tc_sym (p46122 a b)
theorem p46124 : (c3238 a b) * TCGen.eval a b TCGen.b = (c1245 a b) := tc_cong a b (p46123 a b) (p10545 a b) rfl
theorem p46125 : (c1245 a b) * TCGen.eval a b TCGen.B = (c3238 a b) := tc_inv a b (p46124 a b)
theorem p46126 : (c8711 a b) * TCGen.eval a b TCGen.b = (c5392 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c439 a b)) (p1244 a b)) (p1246 a b)) (p46114 a b)) (p46109 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c439 a b)) (p1206 a b)) (p1256 a b)) (p8198 a b)) (p10448 a b)) (p10669 a b)) (p20698 a b)) (p20696 a b)) rfl
theorem p46128 : (c8711 a b) * TCGen.eval a b TCGen.B = (c8481 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c439 a b)) (p1244 a b)) (p41568 a b)) (p6169 a b)) (p46109 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c439 a b)) (p10395 a b)) (p8223 a b)) (p8198 a b)) (p8196 a b)) (p10672 a b)) (p20698 a b)) (p43897 a b)) rfl
theorem p46129 : (c8481 a b) * TCGen.eval a b TCGen.b = (c8711 a b) := tc_inv a b (p46128 a b)
theorem p46130 : (c3238 a b) * TCGen.eval a b TCGen.a = (c1620 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c439 a b)) (p1244 a b)) (p1246 a b)) (p10269 a b)) (p46125 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c439 a b)) (p10395 a b)) (p10379 a b)) (p18359 a b)) (p18355 a b)) (p35756 a b)) (p36251 a b)) (p12243 a b)) (p12241 a b)) (p12239 a b)) (p20444 a b)) (p5023 a b)) rfl
theorem p46131 : (c3238 a b) = (c1619 a b) := tc_col_i a b (p46130 a b) (p5021 a b) rfl
theorem p46132 : (c1619 a b) = (c3238 a b) := tc_sym (p46131 a b)
theorem p46133 : (c3238 a b) = (c1619 a b) := tc_sym (p46132 a b)
theorem p46134 : (c1619 a b) = (c3238 a b) := tc_sym (p46133 a b)
theorem p46135 : (c1619 a b) * TCGen.eval a b TCGen.b = (c1245 a b) := tc_cong a b (p46134 a b) (p46124 a b) rfl
theorem p46136 : (c1245 a b) * TCGen.eval a b TCGen.B = (c1619 a b) := tc_inv a b (p46135 a b)
theorem p46137 : (c1619 a b) = (c3238 a b) := tc_sym (p46133 a b)
theorem p46138 : (c1618 a b) = (c3239 a b) := tc_col a b (p46137 a b) (p5019 a b) (p10537 a b)
theorem p46139 : (c3239 a b) = (c1618 a b) := tc_sym (p46138 a b)
theorem p46140 : (c1618 a b) = (c3239 a b) := tc_sym (p46139 a b)
theorem p46141 : (c1617 a b) = (c8378 a b) := tc_col a b (p46140 a b) (p5017 a b) (p43002 a b)
theorem p46142 : (c8378 a b) = (c1617 a b) := tc_sym (p46141 a b)
theorem p46143 : (c1618 a b) = (c3239 a b) := tc_sym (p46139 a b)
theorem p46144 : (c1618 a b) * TCGen.eval a b TCGen.B = (c1246 a b) := tc_cong a b (p46143 a b) (p10539 a b) rfl
theorem p46145 : (c1246 a b) * TCGen.eval a b TCGen.b = (c1618 a b) := tc_inv a b (p46144 a b)
theorem p46146 : (c1617 a b) = (c8378 a b) := tc_sym (p46142 a b)
theorem p46147 : (c1616 a b) = (c8377 a b) := tc_col a b (p46146 a b) (p5015 a b) (p43000 a b)
theorem p46148 : (c8377 a b) = (c1616 a b) := tc_sym (p46147 a b)
theorem p46149 : (c1616 a b) = (c8377 a b) := tc_sym (p46148 a b)
theorem p46150 : (c1607 a b) = (c8376 a b) := tc_col a b (p46149 a b) (p5013 a b) (p42998 a b)
theorem p46151 : (c8376 a b) = (c1607 a b) := tc_sym (p46150 a b)
theorem p46152 : (c1607 a b) = (c8376 a b) := tc_sym (p46151 a b)
theorem p46153 : (c1700 a b) = (c8375 a b) := tc_col a b (p46152 a b) (p5494 a b) (p42996 a b)
theorem p46154 : (c8375 a b) = (c1700 a b) := tc_sym (p46153 a b)
theorem p46155 : (c1700 a b) = (c8375 a b) := tc_sym (p46154 a b)
theorem p46156 : (c3181 a b) = (c8374 a b) := tc_col a b (p46155 a b) (p18549 a b) (p42994 a b)
theorem p46157 : (c8374 a b) = (c3181 a b) := tc_sym (p46156 a b)
theorem p46158 : (c3181 a b) = (c8374 a b) := tc_sym (p46157 a b)
theorem p46159 : (c3876 a b) = (c8373 a b) := tc_col a b (p46158 a b) (p18066 a b) (p42992 a b)
theorem p46160 : (c8373 a b) = (c3876 a b) := tc_sym (p46159 a b)
theorem p46161 : (c3876 a b) = (c8373 a b) := tc_sym (p46160 a b)
theorem p46162 : (c3875 a b) = (c8372 a b) := tc_col a b (p46161 a b) (p12814 a b) (p42990 a b)
theorem p46163 : (c8372 a b) = (c3875 a b) := tc_sym (p46162 a b)
theorem p46164 : (c3875 a b) = (c8372 a b) := tc_sym (p46163 a b)
theorem p46165 : (c3874 a b) = (c8362 a b) := tc_col a b (p46164 a b) (p12812 a b) (p42988 a b)
theorem p46166 : (c8362 a b) = (c3874 a b) := tc_sym (p46165 a b)
theorem p46167 : (c3874 a b) = (c8362 a b) := tc_sym (p46166 a b)
theorem p46168 : (c3874 a b) * TCGen.eval a b TCGen.a = (c449 a b) := tc_cong a b (p46167 a b) (p42939 a b) rfl
theorem p46169 : (c449 a b) * TCGen.eval a b TCGen.A = (c3874 a b) := tc_inv a b (p46168 a b)
theorem p46170 : (c3874 a b) = (c8362 a b) := tc_sym (p46166 a b)
theorem p46171 : (c3873 a b) = (c8371 a b) := tc_col a b (p46170 a b) (p12810 a b) (p42980 a b)
theorem p46172 : (c8371 a b) = (c3873 a b) := tc_sym (p46171 a b)
theorem p46173 : (c3874 a b) = (c8362 a b) := tc_sym (p46166 a b)
theorem p46174 : (c3874 a b) * TCGen.eval a b TCGen.b = (c4117 a b) := tc_cong a b (p46173 a b) (p44461 a b) rfl
theorem p46175 : (c4117 a b) * TCGen.eval a b TCGen.B = (c3874 a b) := tc_inv a b (p46174 a b)
theorem p46176 : (c3873 a b) = (c8371 a b) := tc_sym (p46172 a b)
theorem p46177 : (c3873 a b) * TCGen.eval a b TCGen.A = (c8383 a b) := tc_cong a b (p46176 a b) (p43019 a b) rfl
theorem p46178 : (c8383 a b) * TCGen.eval a b TCGen.a = (c3873 a b) := tc_inv a b (p46177 a b)
theorem p46179 : (c7248 a b) * TCGen.eval a b TCGen.a = (c577 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c439 a b)) (p1244 a b)) (p1246 a b)) (p1248 a b)) (p31470 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c439 a b)) (p10395 a b)) (p10390 a b)) (p10423 a b)) (p43724 a b)) (p12215 a b)) (p43836 a b)) (p41543 a b)) (p41535 a b)) (p13965 a b)) (p1680 a b)) (p1678 a b)) rfl
theorem p46180 : (c7248 a b) = (c576 a b) := tc_col_i a b (p46179 a b) (p1676 a b) rfl
theorem p46181 : (c576 a b) = (c7248 a b) := tc_sym (p46180 a b)
theorem p46182 : (c7248 a b) = (c576 a b) := tc_sym (p46181 a b)
theorem p46183 : (c576 a b) = (c7248 a b) := tc_sym (p46182 a b)
theorem p46184 : (c576 a b) * TCGen.eval a b TCGen.b = (c458 a b) := tc_cong a b (p46183 a b) (p31471 a b) rfl
theorem p46185 : (c458 a b) * TCGen.eval a b TCGen.B = (c576 a b) := tc_inv a b (p46184 a b)
theorem p46186 : (c2214 a b) * TCGen.eval a b TCGen.b = (c2423 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c439 a b)) (p1244 a b)) (p1246 a b)) (p46114 a b)) (p6168 a b)) (p41648 a b)) (p6974 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c439 a b)) (p1206 a b)) (p1256 a b)) (p8224 a b)) (p10379 a b)) (p18359 a b)) (p18408 a b)) (p7946 a b)) (p7944 a b)) (p7942 a b)) rfl
theorem p46187 : (c2423 a b) * TCGen.eval a b TCGen.B = (c2214 a b) := tc_inv a b (p46186 a b)
theorem p46188 : (c8617 a b) * TCGen.eval a b TCGen.A = (c8737 a b) := rfl
theorem p46189 : (c8737 a b) * TCGen.eval a b TCGen.a = (c8617 a b) := tc_inv a b (p46188 a b)
theorem p46190 : (c8737 a b) * TCGen.eval a b TCGen.a = (c8622 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p43369 a b)) (p45441 a b)) (p17948 a b)) (p17947 a b)) (p45437 a b)) (p46188 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p43369 a b)) (p44912 a b)) (p44914 a b)) (p44915 a b)) (p45048 a b)) rfl
theorem p46191 : (c8617 a b) = (c8622 a b) := tc_col a b rfl (p46189 a b) (p46190 a b)
theorem p46192 : (c8622 a b) = (c8617 a b) := tc_sym (p46191 a b)
theorem p46193 : (c8617 a b) = (c8622 a b) := tc_sym (p46192 a b)
theorem p46194 : (c8618 a b) = (c8568 a b) := tc_col a b (p46193 a b) (p45036 a b) (p45049 a b)
theorem p46195 : (c8568 a b) = (c8618 a b) := tc_sym (p46194 a b)
theorem p46196 : (c8618 a b) = (c8568 a b) := tc_sym (p46195 a b)
theorem p46197 : (c8568 a b) = (c8618 a b) := tc_sym (p46196 a b)
theorem p46198 : (c8570 a b) = (c8619 a b) := tc_col a b (p46197 a b) (p44916 a b) (p45038 a b)
theorem p46199 : (c8619 a b) = (c8570 a b) := tc_sym (p46198 a b)
theorem p46200 : (c8568 a b) = (c8618 a b) := tc_sym (p46196 a b)
theorem p46201 : (c8568 a b) * TCGen.eval a b TCGen.B = (c8617 a b) := tc_cong a b (p46200 a b) (p45037 a b) rfl
theorem p46202 : (c8617 a b) * TCGen.eval a b TCGen.b = (c8568 a b) := tc_inv a b (p46201 a b)
theorem p46203 : (c8570 a b) = (c8619 a b) := tc_sym (p46199 a b)
theorem p46204 : (c8625 a b) = (c8620 a b) := tc_col a b (p46203 a b) (p45057 a b) (p45040 a b)
theorem p46205 : (c8620 a b) = (c8625 a b) := tc_sym (p46204 a b)
theorem p46206 : (c8625 a b) = (c8620 a b) := tc_sym (p46205 a b)
theorem p46207 : (c8620 a b) = (c8625 a b) := tc_sym (p46206 a b)
theorem p46208 : (c8620 a b) * TCGen.eval a b TCGen.B = (c8570 a b) := tc_cong a b (p46207 a b) (p45058 a b) rfl
theorem p46209 : (c8570 a b) * TCGen.eval a b TCGen.b = (c8620 a b) := tc_inv a b (p46208 a b)
theorem p46210 : (c8617 a b) * TCGen.eval a b TCGen.a = (c8738 a b) := rfl
theorem p46211 : (c8738 a b) * TCGen.eval a b TCGen.A = (c8617 a b) := tc_inv a b (p46210 a b)
theorem p46212 : (c8738 a b) * TCGen.eval a b TCGen.b = (c8739 a b) := rfl
theorem p46214 : (c8739 a b) * TCGen.eval a b TCGen.b = (c8740 a b) := rfl
theorem p46216 : (c8740 a b) * TCGen.eval a b TCGen.a = (c8642 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p43369 a b)) (p45441 a b)) (p45437 a b)) (p46210 a b)) (p46212 a b)) (p46214 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p4425 a b)) (p1191 a b)) (p4593 a b)) (p45476 a b)) (p45478 a b)) rfl
theorem p46217 : (c8642 a b) * TCGen.eval a b TCGen.A = (c8740 a b) := tc_inv a b (p46216 a b)
theorem p46218 : (c8738 a b) * TCGen.eval a b TCGen.B = (c8741 a b) := rfl
theorem p46219 : (c8741 a b) * TCGen.eval a b TCGen.b = (c8738 a b) := tc_inv a b (p46218 a b)
theorem p46220 : (c8741 a b) * TCGen.eval a b TCGen.B = (c8742 a b) := rfl
theorem p46221 : (c8742 a b) * TCGen.eval a b TCGen.b = (c8741 a b) := tc_inv a b (p46220 a b)
theorem p46222 : (c8742 a b) * TCGen.eval a b TCGen.a = (c8652 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p43369 a b)) (p44912 a b)) (p46201 a b)) (p46210 a b)) (p46218 a b)) (p46220 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p5689 a b)) (p1188 a b)) (p4593 a b)) (p44971 a b)) (p45145 a b)) rfl
theorem p46223 : (c8652 a b) * TCGen.eval a b TCGen.A = (c8742 a b) := tc_inv a b (p46222 a b)
theorem p46224 : (c8648 a b) * TCGen.eval a b TCGen.a = (c1868 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p43369 a b)) (p43371 a b)) (p45361 a b)) (p44951 a b)) (p45133 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p5689 a b)) (p1187 a b)) (p1185 a b)) (p5683 a b)) (p5750 a b)) (p5748 a b)) (p5745 a b)) (p43096 a b)) (p5789 a b)) (p5791 a b)) rfl
theorem p46225 : (c8648 a b) = (c7964 a b) := tc_col_i a b (p46224 a b) (p39591 a b) rfl
theorem p46226 : (c7964 a b) = (c8648 a b) := tc_sym (p46225 a b)
theorem p46227 : (c8648 a b) = (c7964 a b) := tc_sym (p46226 a b)
theorem p46228 : (c7964 a b) = (c8648 a b) := tc_sym (p46227 a b)
theorem p46229 : (c7964 a b) * TCGen.eval a b TCGen.A = (c8581 a b) := tc_cong a b (p46228 a b) (p45134 a b) rfl
theorem p46230 : (c8581 a b) * TCGen.eval a b TCGen.a = (c7964 a b) := tc_inv a b (p46229 a b)
theorem p46231 : (c4105 a b) * TCGen.eval a b TCGen.b = (c8743 a b) := rfl
theorem p46232 : (c8743 a b) * TCGen.eval a b TCGen.B = (c4105 a b) := tc_inv a b (p46231 a b)
theorem p46233 : (c8743 a b) * TCGen.eval a b TCGen.A = (c8744 a b) := rfl
theorem p46234 : (c8744 a b) * TCGen.eval a b TCGen.a = (c8743 a b) := tc_inv a b (p46233 a b)
theorem p46235 : (c8743 a b) * TCGen.eval a b TCGen.a = (c8641 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p43369 a b)) (p43371 a b)) (p12800 a b)) (p12798 a b)) (p12797 a b)) (p45376 a b)) (p46231 a b)) (p46233 a b)) (p46234 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p43369 a b)) (p44912 a b)) (p44914 a b)) (p45407 a b)) (p45408 a b)) (p45101 a b)) rfl
theorem p46236 : (c8641 a b) * TCGen.eval a b TCGen.A = (c8743 a b) := tc_inv a b (p46235 a b)
theorem p46237 : (c4976 a b) * TCGen.eval a b TCGen.a = (c8745 a b) := rfl
theorem p46239 : (c8745 a b) * TCGen.eval a b TCGen.a = (c8746 a b) := rfl
theorem p46241 : (c8746 a b) * TCGen.eval a b TCGen.b = (c8747 a b) := rfl
theorem p46243 : (c8747 a b) * TCGen.eval a b TCGen.b = (c8748 a b) := rfl
theorem p46245 : (c8748 a b) * TCGen.eval a b TCGen.a = (c8749 a b) := rfl
theorem p46247 : (c8749 a b) * TCGen.eval a b TCGen.a = (c1231 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p43369 a b)) (p43371 a b)) (p12800 a b)) (p17002 a b)) (p46237 a b)) (p46239 a b)) (p46241 a b)) (p46243 a b)) (p46245 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p4425 a b)) (p1191 a b)) (p4593 a b)) (p4591 a b)) (p3667 a b)) (p3795 a b)) rfl
theorem p46248 : (c1231 a b) * TCGen.eval a b TCGen.A = (c8749 a b) := tc_inv a b (p46247 a b)
theorem p46249 : (c8402 a b) * TCGen.eval a b TCGen.B = (c4024 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p43369 a b)) (p43371 a b)) (p43286 a b)) (p45396 a b)) (p45395 a b)) (p43282 a b)) (p43434 a b)) (p15430 a b)) (p15429 a b)) (p43427 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p43369 a b)) (p45441 a b)) (p17948 a b)) (p19326 a b)) (p19325 a b)) rfl
theorem p46250 : (c8402 a b) = (c4430 a b) := tc_col_i a b (p46249 a b) (p35596 a b) rfl
theorem p46251 : (c4430 a b) = (c8402 a b) := tc_sym (p46250 a b)
theorem p46252 : (c8402 a b) = (c4430 a b) := tc_sym (p46251 a b)
theorem p46253 : (c4430 a b) = (c8402 a b) := tc_sym (p46252 a b)
theorem p46254 : (c4487 a b) = (c4523 a b) := tc_col a b (p46253 a b) (p15297 a b) (p43428 a b)
theorem p46255 : (c4523 a b) = (c4487 a b) := tc_sym (p46254 a b)
theorem p46256 : (c4430 a b) = (c8402 a b) := tc_sym (p46252 a b)
theorem p46257 : (c4388 a b) = (c8403 a b) := tc_col a b (p46256 a b) (p15125 a b) (p43339 a b)
theorem p46258 : (c8403 a b) = (c4388 a b) := tc_sym (p46257 a b)
theorem p46259 : (c4487 a b) = (c4523 a b) := tc_sym (p46255 a b)
theorem p46260 : (c4487 a b) * TCGen.eval a b TCGen.A = (c4522 a b) := tc_cong a b (p46259 a b) (p15430 a b) rfl
theorem p46261 : (c4522 a b) * TCGen.eval a b TCGen.a = (c4487 a b) := tc_inv a b (p46260 a b)
theorem p46262 : (c4487 a b) = (c4523 a b) := tc_sym (p46255 a b)
theorem p46263 : (c4486 a b) = (c3220 a b) := tc_col a b (p46262 a b) (p15295 a b) (p43433 a b)
theorem p46264 : (c3220 a b) = (c4486 a b) := tc_sym (p46263 a b)
theorem p46265 : (c4486 a b) = (c3220 a b) := tc_sym (p46264 a b)
theorem p46266 : (c4487 a b) = (c4523 a b) := tc_sym (p46255 a b)
theorem p46267 : (c4487 a b) * TCGen.eval a b TCGen.B = (c4524 a b) := tc_cong a b (p46266 a b) (p15431 a b) rfl
theorem p46268 : (c4524 a b) * TCGen.eval a b TCGen.b = (c4487 a b) := tc_inv a b (p46267 a b)
theorem p46269 : (c4388 a b) = (c8403 a b) := tc_sym (p46258 a b)
theorem p46270 : (c4414 a b) = (c8404 a b) := tc_col a b (p46269 a b) (p15085 a b) (p43341 a b)
theorem p46271 : (c8404 a b) = (c4414 a b) := tc_sym (p46270 a b)
theorem p46272 : (c3220 a b) = (c4486 a b) := tc_sym (p46265 a b)
theorem p46273 : (c3865 a b) = (c4485 a b) := tc_col a b (p46272 a b) (p43283 a b) (p15293 a b)
theorem p46274 : (c4485 a b) = (c3865 a b) := tc_sym (p46273 a b)
theorem p46275 : (c3220 a b) = (c4486 a b) := tc_sym (p46265 a b)
theorem p46276 : (c3220 a b) * TCGen.eval a b TCGen.B = (c4487 a b) := tc_cong a b (p46275 a b) (p15294 a b) rfl
theorem p46277 : (c4487 a b) * TCGen.eval a b TCGen.b = (c3220 a b) := tc_inv a b (p46276 a b)
theorem p46278 : (c4414 a b) = (c8404 a b) := tc_sym (p46271 a b)
theorem p46279 : (c4515 a b) = (c8405 a b) := tc_col a b (p46278 a b) (p15394 a b) (p43343 a b)
theorem p46280 : (c8405 a b) = (c4515 a b) := tc_sym (p46279 a b)
theorem p46281 : (c3865 a b) = (c4485 a b) := tc_sym (p46274 a b)
theorem p46282 : (c3864 a b) = (c4484 a b) := tc_col a b (p46281 a b) (p12786 a b) (p15291 a b)
theorem p46283 : (c4484 a b) = (c3864 a b) := tc_sym (p46282 a b)
theorem p46284 : (c4515 a b) = (c8405 a b) := tc_sym (p46280 a b)
theorem p46285 : (c4516 a b) = (c8406 a b) := tc_col a b (p46284 a b) (p15396 a b) (p43345 a b)
theorem p46286 : (c8406 a b) = (c4516 a b) := tc_sym (p46285 a b)
theorem p46287 : (c3864 a b) = (c4484 a b) := tc_sym (p46283 a b)
theorem p46288 : (c8670 a b) = (c4483 a b) := tc_col a b (p46287 a b) (p45401 a b) (p15289 a b)
theorem p46289 : (c4483 a b) = (c8670 a b) := tc_sym (p46288 a b)
theorem p46290 : (c8670 a b) = (c4483 a b) := tc_sym (p46289 a b)
theorem p46291 : (c4516 a b) = (c8406 a b) := tc_sym (p46286 a b)
theorem p46292 : (c4610 a b) = (c8407 a b) := tc_col a b (p46291 a b) (p15750 a b) (p43347 a b)
theorem p46293 : (c8407 a b) = (c4610 a b) := tc_sym (p46292 a b)
theorem p46294 : (c4483 a b) = (c8670 a b) := tc_sym (p46290 a b)
theorem p46295 : (c4483 a b) * TCGen.eval a b TCGen.a = (c3864 a b) := tc_cong a b (p46294 a b) (p45402 a b) rfl
theorem p46296 : (c3864 a b) * TCGen.eval a b TCGen.A = (c4483 a b) := tc_inv a b (p46295 a b)
theorem p46297 : (c4483 a b) = (c8670 a b) := tc_sym (p46290 a b)
theorem p46298 : (c4483 a b) * TCGen.eval a b TCGen.A = (c8669 a b) := tc_cong a b (p46297 a b) (p45234 a b) rfl
theorem p46299 : (c8669 a b) * TCGen.eval a b TCGen.a = (c4483 a b) := tc_inv a b (p46298 a b)
theorem p46300 : (c4610 a b) = (c8407 a b) := tc_sym (p46293 a b)
theorem p46301 : (c8126 a b) = (c8408 a b) := tc_col a b (p46300 a b) (p42076 a b) (p43349 a b)
theorem p46302 : (c8408 a b) = (c8126 a b) := tc_sym (p46301 a b)
theorem p46303 : (c8126 a b) = (c8408 a b) := tc_sym (p46302 a b)
theorem p46304 : (c8125 a b) = (c4328 a b) := tc_col a b (p46303 a b) (p41366 a b) (p43351 a b)
theorem p46305 : (c4328 a b) = (c8125 a b) := tc_sym (p46304 a b)
theorem p46306 : (c8125 a b) = (c4328 a b) := tc_sym (p46305 a b)
theorem p46307 : (c4328 a b) = (c8125 a b) := tc_sym (p46306 a b)
theorem p46308 : (c4328 a b) * TCGen.eval a b TCGen.A = (c8124 a b) := tc_cong a b (p46307 a b) (p41364 a b) rfl
theorem p46309 : (c8124 a b) * TCGen.eval a b TCGen.a = (c4328 a b) := tc_inv a b (p46308 a b)
theorem p46310 : (c4328 a b) = (c8125 a b) := tc_sym (p46306 a b)
theorem p46311 : (c4328 a b) * TCGen.eval a b TCGen.b = (c8126 a b) := tc_cong a b (p46310 a b) (p41365 a b) rfl
theorem p46313 : (c7051 a b) * TCGen.eval a b TCGen.a = (c8750 a b) := rfl
theorem p46319 : (c4589 a b) * TCGen.eval a b TCGen.a = (c8752 a b) := rfl
theorem p46320 : (c8752 a b) * TCGen.eval a b TCGen.A = (c4589 a b) := tc_inv a b (p46319 a b)
theorem p46321 : (c8752 a b) * TCGen.eval a b TCGen.b = (c4329 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p43369 a b)) (p45441 a b)) (p45760 a b)) (p45766 a b)) (p46319 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p5689 a b)) (p1187 a b)) (p5767 a b)) (p36900 a b)) (p4945 a b)) (p2054 a b)) (p13048 a b)) (p21412 a b)) (p11501 a b)) (p26931 a b)) rfl
theorem p46322 : (c4329 a b) * TCGen.eval a b TCGen.B = (c8752 a b) := tc_inv a b (p46321 a b)
theorem p46323 : (c5162 a b) * TCGen.eval a b TCGen.a = (c8680 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p43369 a b)) (p45441 a b)) (p17948 a b)) (p13337 a b)) (p17928 a b)) (p5820 a b)) (p15425 a b)) (p45272 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c443 a b)) (p5689 a b)) (p43064 a b)) (p5803 a b)) (p5993 a b)) (p5991 a b)) (p45985 a b)) (p46083 a b)) rfl
theorem p46324 : (c5162 a b) = (c8681 a b) := tc_col_i a b (p46323 a b) (p45549 a b) rfl
theorem p46325 : (c8681 a b) = (c5162 a b) := tc_sym (p46324 a b)
theorem p46326 : (c5162 a b) = (c8681 a b) := tc_sym (p46325 a b)
theorem p46327 : (c5162 a b) * TCGen.eval a b TCGen.a = (c8680 a b) := tc_cong a b (p46326 a b) (p45550 a b) rfl
theorem p46328 : (c8680 a b) * TCGen.eval a b TCGen.A = (c5162 a b) := tc_inv a b (p46327 a b)
theorem p46329 : (c5162 a b) = (c8681 a b) := tc_sym (p46325 a b)
theorem p46330 : (c4856 a b) = (c8682 a b) := tc_col a b (p46329 a b) (p45267 a b) (p45551 a b)
theorem p46331 : (c8682 a b) = (c4856 a b) := tc_sym (p46330 a b)
theorem p46332 : (c4856 a b) = (c8682 a b) := tc_sym (p46331 a b)
theorem p46333 : (c5159 a b) = (c8683 a b) := tc_col a b (p46332 a b) (p45263 a b) (p45553 a b)
theorem p46334 : (c8683 a b) = (c5159 a b) := tc_sym (p46333 a b)
theorem p46335 : (c5159 a b) = (c8683 a b) := tc_sym (p46334 a b)
theorem p46336 : (c8306 a b) = (c8684 a b) := tc_col a b (p46335 a b) (p45728 a b) (p45555 a b)
theorem p46337 : (c8684 a b) = (c8306 a b) := tc_sym (p46336 a b)
theorem p46338 : (c8306 a b) = (c8684 a b) := tc_sym (p46337 a b)
theorem p46339 : (c8306 a b) * TCGen.eval a b TCGen.A = (c8685 a b) := tc_cong a b (p46338 a b) (p45557 a b) rfl
theorem p46340 : (c8685 a b) * TCGen.eval a b TCGen.a = (c8306 a b) := tc_inv a b (p46339 a b)
theorem p46341 : (c4344 a b) * TCGen.eval a b TCGen.a = (c8753 a b) := rfl
theorem p46342 : (c8753 a b) * TCGen.eval a b TCGen.A = (c4344 a b) := tc_inv a b (p46341 a b)
theorem p46343 : (c8753 a b) * TCGen.eval a b TCGen.b = (c7113 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c447 a b)) (p1561 a b)) (p1613 a b)) (p1617 a b)) (p9500 a b)) (p9400 a b)) (p9517 a b)) (p26997 a b)) (p27021 a b)) (p46341 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c447 a b)) (p4418 a b)) (p1195 a b)) (p4474 a b)) (p4472 a b)) (p14584 a b)) (p28439 a b)) rfl
theorem p46344 : (c7113 a b) * TCGen.eval a b TCGen.B = (c8753 a b) := tc_inv a b (p46343 a b)
theorem p46345 : (c8529 a b) * TCGen.eval a b TCGen.a = (c8754 a b) := rfl
theorem p46346 : (c8754 a b) * TCGen.eval a b TCGen.A = (c8529 a b) := tc_inv a b (p46345 a b)
theorem p46347 : (c8754 a b) * TCGen.eval a b TCGen.a = (c8755 a b) := rfl
theorem p46348 : (c8755 a b) * TCGen.eval a b TCGen.A = (c8754 a b) := tc_inv a b (p46347 a b)
theorem p46349 : (c8755 a b) * TCGen.eval a b TCGen.B = (c3873 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p9904 a b)) (p32838 a b)) (p8813 a b)) (p10359 a b)) (p32825 a b)) (p44266 a b)) (p46345 a b)) (p46347 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p1228 a b)) (p46169 a b)) (p12810 a b)) rfl
theorem p46350 : (c3873 a b) * TCGen.eval a b TCGen.b = (c8755 a b) := tc_inv a b (p46349 a b)
theorem p46351 : (c3018 a b) * TCGen.eval a b TCGen.b = (c3026 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p9904 a b)) (p9906 a b)) (p42943 a b)) (p42944 a b)) (p9908 a b)) (p32866 a b)) (p32867 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p9904 a b)) (p9939 a b)) (p32856 a b)) (p32857 a b)) rfl
theorem p46352 : (c3018 a b) = (c3027 a b) := tc_col_i a b (p46351 a b) (p9941 a b) rfl
theorem p46353 : (c3027 a b) = (c3018 a b) := tc_sym (p46352 a b)
theorem p46354 : (c3018 a b) = (c3027 a b) := tc_sym (p46353 a b)
theorem p46355 : (c3019 a b) = (c3028 a b) := tc_col a b (p46354 a b) (p9910 a b) (p9943 a b)
theorem p46356 : (c3028 a b) = (c3019 a b) := tc_sym (p46355 a b)
theorem p46357 : (c3018 a b) = (c3027 a b) := tc_sym (p46353 a b)
theorem p46358 : (c3125 a b) = (c3119 a b) := tc_col a b (p46357 a b) (p32866 a b) (p32869 a b)
theorem p46359 : (c3119 a b) = (c3125 a b) := tc_sym (p46358 a b)
theorem p46360 : (c3125 a b) = (c3119 a b) := tc_sym (p46359 a b)
theorem p46361 : (c3018 a b) = (c3027 a b) := tc_sym (p46353 a b)
theorem p46362 : (c3018 a b) * TCGen.eval a b TCGen.b = (c3026 a b) := tc_cong a b (p46361 a b) (p9942 a b) rfl
theorem p46363 : (c3026 a b) * TCGen.eval a b TCGen.B = (c3018 a b) := tc_inv a b (p46362 a b)
theorem p46364 : (c3019 a b) = (c3028 a b) := tc_sym (p46356 a b)
theorem p46365 : (c3020 a b) = (c3029 a b) := tc_col a b (p46364 a b) (p9912 a b) (p9945 a b)
theorem p46366 : (c3029 a b) = (c3020 a b) := tc_sym (p46365 a b)
theorem p46367 : (c3119 a b) = (c3125 a b) := tc_sym (p46360 a b)
theorem p46368 : (c3119 a b) * TCGen.eval a b TCGen.a = (c3018 a b) := tc_cong a b (p46367 a b) (p32867 a b) rfl
theorem p46369 : (c3018 a b) * TCGen.eval a b TCGen.A = (c3119 a b) := tc_inv a b (p46368 a b)
theorem p46370 : (c3119 a b) * TCGen.eval a b TCGen.A = (c3020 a b) := tc_cong a b rfl (p36241 a b) (p46366 a b)
theorem p46371 : (c3020 a b) * TCGen.eval a b TCGen.a = (c3119 a b) := tc_inv a b (p46370 a b)
theorem p46372 : (c3119 a b) = (c3125 a b) := tc_sym (p46360 a b)
theorem p46373 : (c8642 a b) = (c8652 a b) := tc_col a b (p46372 a b) (p45478 a b) (p45571 a b)
theorem p46374 : (c8652 a b) = (c8642 a b) := tc_sym (p46373 a b)
theorem p46375 : (c3119 a b) * TCGen.eval a b TCGen.A = (c3020 a b) := tc_inv a b (p46371 a b)
theorem p46376 : (c3020 a b) = (c3029 a b) := tc_sym (p46366 a b)
theorem p46377 : (c3021 a b) = (c8638 a b) := tc_col a b (p46376 a b) (p9914 a b) (p45469 a b)
theorem p46378 : (c8638 a b) = (c3021 a b) := tc_sym (p46377 a b)
theorem p46379 : (c3020 a b) = (c3029 a b) := tc_sym (p46366 a b)
theorem p46380 : (c3020 a b) * TCGen.eval a b TCGen.B = (c3030 a b) := tc_cong a b (p46379 a b) (p9947 a b) rfl
theorem p46381 : (c3030 a b) * TCGen.eval a b TCGen.b = (c3020 a b) := tc_inv a b (p46380 a b)
theorem p46382 : (c8642 a b) = (c8652 a b) := tc_sym (p46374 a b)
theorem p46383 : (c8740 a b) = (c8742 a b) := tc_col a b (p46382 a b) (p46217 a b) (p46223 a b)
theorem p46384 : (c8742 a b) = (c8740 a b) := tc_sym (p46383 a b)
theorem p46385 : (c8642 a b) = (c8652 a b) := tc_sym (p46374 a b)
theorem p46386 : (c2803 a b) = (c2809 a b) := tc_col a b (p46385 a b) (p45118 a b) (p45146 a b)
theorem p46387 : (c2809 a b) = (c2803 a b) := tc_sym (p46386 a b)
theorem p46388 : (c3021 a b) = (c8638 a b) := tc_sym (p46378 a b)
theorem p46389 : (c6240 a b) = (c8637 a b) := tc_col a b (p46388 a b) (p24752 a b) (p45091 a b)
theorem p46390 : (c8637 a b) = (c6240 a b) := tc_sym (p46389 a b)
theorem p46391 : (c8740 a b) = (c8742 a b) := tc_sym (p46384 a b)
theorem p46392 : (c8740 a b) * TCGen.eval a b TCGen.b = (c8741 a b) := tc_cong a b (p46391 a b) (p46221 a b) rfl
theorem p46394 : (c2803 a b) = (c2809 a b) := tc_sym (p46387 a b)
theorem p46395 : (c2719 a b) = (c2711 a b) := tc_col a b (p46394 a b) (p36605 a b) (p36602 a b)
theorem p46396 : (c2711 a b) = (c2719 a b) := tc_sym (p46395 a b)
theorem p46397 : (c2719 a b) = (c2711 a b) := tc_sym (p46396 a b)
theorem p46398 : (c2803 a b) = (c2809 a b) := tc_sym (p46387 a b)
theorem p46399 : (c2721 a b) = (c2713 a b) := tc_col a b (p46398 a b) (p32804 a b) (p32810 a b)
theorem p46400 : (c2713 a b) = (c2721 a b) := tc_sym (p46399 a b)
theorem p46401 : (c2721 a b) = (c2713 a b) := tc_sym (p46400 a b)
theorem p46402 : (c2803 a b) = (c2809 a b) := tc_sym (p46387 a b)
theorem p46403 : (c2803 a b) * TCGen.eval a b TCGen.B = (c1513 a b) := tc_cong a b (p46402 a b) (p44970 a b) rfl
theorem p46404 : (c1513 a b) * TCGen.eval a b TCGen.b = (c2803 a b) := tc_inv a b (p46403 a b)
theorem p46405 : (c6240 a b) = (c8637 a b) := tc_sym (p46390 a b)
theorem p46406 : (c6240 a b) * TCGen.eval a b TCGen.B = (c8636 a b) := tc_cong a b (p46405 a b) (p45089 a b) rfl
theorem p46407 : (c8636 a b) * TCGen.eval a b TCGen.b = (c6240 a b) := tc_inv a b (p46406 a b)
theorem p46411 : (c2711 a b) = (c2719 a b) := tc_sym (p46397 a b)
theorem p46412 : (c2711 a b) * TCGen.eval a b TCGen.A = (c2803 a b) := tc_cong a b (p46411 a b) (p36604 a b) rfl
theorem p46413 : (c2803 a b) * TCGen.eval a b TCGen.a = (c2711 a b) := tc_inv a b (p46412 a b)
theorem p46414 : (c2711 a b) = (c2719 a b) := tc_sym (p46397 a b)
theorem p46415 : (c8604 a b) = (c1454 a b) := tc_col a b (p46414 a b) (p45004 a b) (p36607 a b)
theorem p46416 : (c1454 a b) = (c8604 a b) := tc_sym (p46415 a b)
theorem p46417 : (c8604 a b) = (c1454 a b) := tc_sym (p46416 a b)
theorem p46418 : (c2713 a b) = (c2721 a b) := tc_sym (p46401 a b)
theorem p46419 : (c2713 a b) * TCGen.eval a b TCGen.a = (c2803 a b) := tc_cong a b (p46418 a b) (p32803 a b) rfl
theorem p46420 : (c2803 a b) * TCGen.eval a b TCGen.A = (c2713 a b) := tc_inv a b (p46419 a b)
theorem p46421 : (c2713 a b) = (c2721 a b) := tc_sym (p46401 a b)
theorem p46422 : (c8649 a b) = (c2722 a b) := tc_col a b (p46421 a b) (p45136 a b) (p9033 a b)
theorem p46423 : (c2722 a b) = (c8649 a b) := tc_sym (p46422 a b)
theorem p46424 : (c8649 a b) = (c2722 a b) := tc_sym (p46423 a b)
theorem p46425 : (c1454 a b) = (c8604 a b) := tc_sym (p46417 a b)
theorem p46426 : (c7921 a b) = (c8605 a b) := tc_col a b (p46425 a b) (p37946 a b) (p45006 a b)
theorem p46427 : (c8605 a b) = (c7921 a b) := tc_sym (p46426 a b)
theorem p46428 : (c1454 a b) = (c8604 a b) := tc_sym (p46417 a b)
theorem p46429 : (c1454 a b) * TCGen.eval a b TCGen.B = (c2711 a b) := tc_cong a b (p46428 a b) (p45005 a b) rfl
theorem p46430 : (c2711 a b) * TCGen.eval a b TCGen.b = (c1454 a b) := tc_inv a b (p46429 a b)
theorem p46431 : (c2722 a b) = (c8649 a b) := tc_sym (p46424 a b)
theorem p46432 : (c2722 a b) * TCGen.eval a b TCGen.b = (c2713 a b) := tc_cong a b (p46431 a b) (p45137 a b) rfl
theorem p46433 : (c2713 a b) * TCGen.eval a b TCGen.B = (c2722 a b) := tc_inv a b (p46432 a b)
theorem p46434 : (c7921 a b) = (c8605 a b) := tc_sym (p46427 a b)
theorem p46435 : (c7921 a b) * TCGen.eval a b TCGen.b = (c8606 a b) := tc_cong a b (p46434 a b) (p45008 a b) rfl
theorem p46436 : (c8606 a b) * TCGen.eval a b TCGen.B = (c7921 a b) := tc_inv a b (p46435 a b)
theorem p46437 : (c3019 a b) * TCGen.eval a b TCGen.b = (c8756 a b) := rfl
theorem p46438 : (c8756 a b) * TCGen.eval a b TCGen.B = (c3019 a b) := tc_inv a b (p46437 a b)
theorem p46439 : (c8756 a b) * TCGen.eval a b TCGen.b = (c8757 a b) := rfl
theorem p46440 : (c8757 a b) * TCGen.eval a b TCGen.B = (c8756 a b) := tc_inv a b (p46439 a b)
theorem p46441 : (c8757 a b) * TCGen.eval a b TCGen.a = (c8758 a b) := rfl
theorem p46442 : (c8758 a b) * TCGen.eval a b TCGen.A = (c8757 a b) := tc_inv a b (p46441 a b)
theorem p46443 : (c8758 a b) * TCGen.eval a b TCGen.b = (c8759 a b) := rfl
theorem p46444 : (c8759 a b) * TCGen.eval a b TCGen.B = (c8758 a b) := tc_inv a b (p46443 a b)
theorem p46445 : (c8759 a b) * TCGen.eval a b TCGen.b = (c8363 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p9904 a b)) (p9906 a b)) (p9908 a b)) (p9910 a b)) (p46437 a b)) (p46439 a b)) (p46441 a b)) (p46443 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p10034 a b)) (p29212 a b)) (p42940 a b)) rfl
theorem p46446 : (c8363 a b) * TCGen.eval a b TCGen.B = (c8759 a b) := tc_inv a b (p46445 a b)
theorem p46447 : (c3019 a b) * TCGen.eval a b TCGen.B = (c8760 a b) := rfl
theorem p46448 : (c8760 a b) * TCGen.eval a b TCGen.b = (c3019 a b) := tc_inv a b (p46447 a b)
theorem p46449 : (c8760 a b) * TCGen.eval a b TCGen.B = (c8761 a b) := rfl
theorem p46450 : (c8761 a b) * TCGen.eval a b TCGen.b = (c8760 a b) := tc_inv a b (p46449 a b)
theorem p46451 : (c8761 a b) * TCGen.eval a b TCGen.a = (c8762 a b) := rfl
theorem p46452 : (c8762 a b) * TCGen.eval a b TCGen.A = (c8761 a b) := tc_inv a b (p46451 a b)
theorem p46453 : (c8762 a b) * TCGen.eval a b TCGen.B = (c8391 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p9904 a b)) (p9939 a b)) (p46363 a b)) (p9910 a b)) (p46447 a b)) (p46449 a b)) (p46451 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p1228 a b)) (p10026 a b)) (p42940 a b)) (p43047 a b)) rfl
theorem p46454 : (c8391 a b) * TCGen.eval a b TCGen.b = (c8762 a b) := tc_inv a b (p46453 a b)
theorem p46455 : (c5367 a b) * TCGen.eval a b TCGen.a = (c8763 a b) := rfl
theorem p46456 : (c8763 a b) * TCGen.eval a b TCGen.A = (c5367 a b) := tc_inv a b (p46455 a b)
theorem p46457 : (c8763 a b) * TCGen.eval a b TCGen.b = (c8764 a b) := rfl
theorem p46458 : (c8764 a b) * TCGen.eval a b TCGen.B = (c8763 a b) := tc_inv a b (p46457 a b)
theorem p46459 : (c8764 a b) * TCGen.eval a b TCGen.b = (c8765 a b) := rfl
theorem p46460 : (c8765 a b) * TCGen.eval a b TCGen.B = (c8764 a b) := tc_inv a b (p46459 a b)
theorem p46461 : (c8765 a b) * TCGen.eval a b TCGen.a = (c8363 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p9904 a b)) (p32838 a b)) (p8822 a b)) (p5607 a b)) (p17951 a b)) (p32755 a b)) (p34758 a b)) (p34755 a b)) (p34734 a b)) (p46455 a b)) (p46457 a b)) (p46459 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p10034 a b)) (p29212 a b)) (p42940 a b)) rfl
theorem p46462 : (c8363 a b) * TCGen.eval a b TCGen.A = (c8765 a b) := tc_inv a b (p46461 a b)
theorem p46463 : (c7979 a b) * TCGen.eval a b TCGen.B = (c8364 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p9904 a b)) (p32838 a b)) (p8813 a b)) (p10212 a b)) (p10211 a b)) (p10359 a b)) (p23516 a b)) (p42931 a b)) (p42930 a b)) (p39721 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p9904 a b)) (p9906 a b)) (p42943 a b)) (p43013 a b)) (p43012 a b)) rfl
theorem p46464 : (c8364 a b) * TCGen.eval a b TCGen.b = (c7979 a b) := tc_inv a b (p46463 a b)
theorem p46465 : (c8763 a b) * TCGen.eval a b TCGen.B = (c8766 a b) := rfl
theorem p46466 : (c8766 a b) * TCGen.eval a b TCGen.b = (c8763 a b) := tc_inv a b (p46465 a b)
theorem p46467 : (c8766 a b) * TCGen.eval a b TCGen.B = (c8765 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p9904 a b)) (p32838 a b)) (p8813 a b)) (p8811 a b)) (p17951 a b)) (p32755 a b)) (p8962 a b)) (p8960 a b)) (p34734 a b)) (p46455 a b)) (p46465 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p1228 a b)) (p10026 a b)) (p42940 a b)) (p46462 a b)) rfl
theorem p46468 : (c8765 a b) * TCGen.eval a b TCGen.b = (c8766 a b) := tc_inv a b (p46467 a b)
theorem p46469 : (c8666 a b) * TCGen.eval a b TCGen.B = (c8767 a b) := rfl
theorem p46470 : (c8767 a b) * TCGen.eval a b TCGen.b = (c8666 a b) := tc_inv a b (p46469 a b)
theorem p46471 : (c8767 a b) * TCGen.eval a b TCGen.a = (c8768 a b) := rfl
theorem p46472 : (c8768 a b) * TCGen.eval a b TCGen.A = (c8767 a b) := tc_inv a b (p46471 a b)
theorem p46473 : (c8768 a b) * TCGen.eval a b TCGen.b = (c8769 a b) := rfl
theorem p46474 : (c8769 a b) * TCGen.eval a b TCGen.B = (c8768 a b) := tc_inv a b (p46473 a b)
theorem p46475 : (c8769 a b) * TCGen.eval a b TCGen.a = (c7490 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p9904 a b)) (p9906 a b)) (p42964 a b)) (p5103 a b)) (p43162 a b)) (p5100 a b)) (p45225 a b)) (p46469 a b)) (p46471 a b)) (p46473 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p1228 a b)) (p46169 a b)) (p12811 a b)) (p33143 a b)) (p40232 a b)) rfl
theorem p46476 : (c7490 a b) * TCGen.eval a b TCGen.A = (c8769 a b) := tc_inv a b (p46475 a b)
theorem p46477 : (c7979 a b) * TCGen.eval a b TCGen.a = (c8770 a b) := rfl
theorem p46478 : (c8770 a b) * TCGen.eval a b TCGen.A = (c7979 a b) := tc_inv a b (p46477 a b)
theorem p46479 : (c8770 a b) * TCGen.eval a b TCGen.b = (c8771 a b) := rfl
theorem p46480 : (c8771 a b) * TCGen.eval a b TCGen.B = (c8770 a b) := tc_inv a b (p46479 a b)
theorem p46481 : (c8771 a b) * TCGen.eval a b TCGen.A = (c8772 a b) := rfl
theorem p46482 : (c8772 a b) * TCGen.eval a b TCGen.a = (c8771 a b) := tc_inv a b (p46481 a b)
theorem p46483 : (c8772 a b) * TCGen.eval a b TCGen.b = (c8355 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p9904 a b)) (p9906 a b)) (p42943 a b)) (p46464 a b)) (p46477 a b)) (p46479 a b)) (p46481 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p10034 a b)) (p10605 a b)) (p8157 a b)) (p19768 a b)) (p3456 a b)) (p42888 a b)) (p42917 a b)) (p42913 a b)) rfl
theorem p46484 : (c8355 a b) * TCGen.eval a b TCGen.B = (c8772 a b) := tc_inv a b (p46483 a b)
theorem p46485 : (c8364 a b) * TCGen.eval a b TCGen.B = (c8773 a b) := rfl
theorem p46486 : (c8773 a b) * TCGen.eval a b TCGen.b = (c8364 a b) := tc_inv a b (p46485 a b)
theorem p46487 : (c8773 a b) * TCGen.eval a b TCGen.a = (c8774 a b) := rfl
theorem p46488 : (c8774 a b) * TCGen.eval a b TCGen.A = (c8773 a b) := tc_inv a b (p46487 a b)
theorem p46489 : (c8774 a b) * TCGen.eval a b TCGen.b = (c8775 a b) := rfl
theorem p46490 : (c8775 a b) * TCGen.eval a b TCGen.B = (c8774 a b) := tc_inv a b (p46489 a b)
theorem p46491 : (c8775 a b) * TCGen.eval a b TCGen.A = (c8776 a b) := rfl
theorem p46492 : (c8776 a b) * TCGen.eval a b TCGen.a = (c8775 a b) := tc_inv a b (p46491 a b)
theorem p46493 : (c8776 a b) * TCGen.eval a b TCGen.B = (c8777 a b) := rfl
theorem p46494 : (c8777 a b) * TCGen.eval a b TCGen.b = (c8776 a b) := tc_inv a b (p46493 a b)
theorem p46495 : (c8777 a b) * TCGen.eval a b TCGen.a = (c8778 a b) := rfl
theorem p46496 : (c8778 a b) * TCGen.eval a b TCGen.A = (c8777 a b) := tc_inv a b (p46495 a b)
theorem p46497 : (c8778 a b) * TCGen.eval a b TCGen.b = (c8779 a b) := rfl
theorem p46498 : (c8779 a b) * TCGen.eval a b TCGen.B = (c8778 a b) := tc_inv a b (p46497 a b)
theorem p46499 : (c8779 a b) * TCGen.eval a b TCGen.A = (c8780 a b) := rfl
theorem p46500 : (c8780 a b) * TCGen.eval a b TCGen.a = (c8779 a b) := tc_inv a b (p46499 a b)
theorem p46501 : (c8780 a b) * TCGen.eval a b TCGen.B = (c8781 a b) := rfl
theorem p46502 : (c8781 a b) * TCGen.eval a b TCGen.b = (c8780 a b) := tc_inv a b (p46501 a b)
theorem p46503 : (c8781 a b) * TCGen.eval a b TCGen.a = (c451 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p9904 a b)) (p9906 a b)) (p42943 a b)) (p46485 a b)) (p46487 a b)) (p46489 a b)) (p46491 a b)) (p46493 a b)) (p46495 a b)) (p46497 a b)) (p46499 a b)) (p46501 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c448 a b)) (p1228 a b)) (p1230 a b)) (p1232 a b)) rfl
theorem p46504 : (c451 a b) * TCGen.eval a b TCGen.A = (c8781 a b) := tc_inv a b (p46503 a b)
theorem p46505 : (c8379 a b) * TCGen.eval a b TCGen.a = (c3874 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1230 a b)) (p43005 a b)) (path_step a b (path_nil a b (c449 a b)) (p46169 a b)) rfl
theorem p46506 : (c8379 a b) = (c3873 a b) := tc_col_i a b (p46505 a b) (p12810 a b) rfl
theorem p46507 : (c3873 a b) = (c8379 a b) := tc_sym (p46506 a b)
theorem p46508 : (c8379 a b) = (c3873 a b) := tc_sym (p46507 a b)
theorem p46509 : (c3873 a b) = (c8379 a b) := tc_sym (p46508 a b)
theorem p46510 : (c8383 a b) = (c450 a b) := tc_col a b (p46509 a b) (p46177 a b) (p43006 a b)
theorem p46511 : (c450 a b) = (c8383 a b) := tc_sym (p46510 a b)
theorem p46512 : (c8383 a b) = (c450 a b) := tc_sym (p46511 a b)
theorem p46513 : (c450 a b) = (c8383 a b) := tc_sym (p46512 a b)
theorem p46514 : (c450 a b) * TCGen.eval a b TCGen.a = (c3873 a b) := tc_cong a b (p46513 a b) (p46178 a b) rfl
theorem p46515 : (c3873 a b) * TCGen.eval a b TCGen.A = (c450 a b) := tc_inv a b (p46514 a b)
theorem p46516 : (c450 a b) = (c8383 a b) := tc_sym (p46512 a b)
theorem p46517 : (c570 a b) = (c8382 a b) := tc_col a b (p46516 a b) (p42932 a b) (p43017 a b)
theorem p46518 : (c8382 a b) = (c570 a b) := tc_sym (p46517 a b)
theorem p46519 : (c570 a b) = (c8382 a b) := tc_sym (p46518 a b)
theorem p46520 : (c570 a b) * TCGen.eval a b TCGen.A = (c1569 a b) := tc_cong a b (p46519 a b) (p43015 a b) rfl
theorem p46521 : (c1569 a b) * TCGen.eval a b TCGen.a = (c570 a b) := tc_inv a b (p46520 a b)
theorem p46522 : (c8755 a b) * TCGen.eval a b TCGen.a = (c8528 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1230 a b)) (p46514 a b)) (p46350 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1229 a b)) (p1227 a b)) (p8216 a b)) (p8813 a b)) (p10212 a b)) (p15899 a b)) (p44266 a b)) (p44264 a b)) rfl
theorem p46524 : (c3872 a b) * TCGen.eval a b TCGen.a = (c8782 a b) := rfl
theorem p46525 : (c8782 a b) * TCGen.eval a b TCGen.A = (c3872 a b) := tc_inv a b (p46524 a b)
theorem p46526 : (c8782 a b) * TCGen.eval a b TCGen.a = (c8783 a b) := rfl
theorem p46527 : (c8783 a b) * TCGen.eval a b TCGen.A = (c8782 a b) := tc_inv a b (p46526 a b)
theorem p46528 : (c8783 a b) * TCGen.eval a b TCGen.B = (c8784 a b) := rfl
theorem p46529 : (c8784 a b) * TCGen.eval a b TCGen.b = (c8783 a b) := tc_inv a b (p46528 a b)
theorem p46530 : (c8784 a b) * TCGen.eval a b TCGen.a = (c8785 a b) := rfl
theorem p46531 : (c8785 a b) * TCGen.eval a b TCGen.A = (c8784 a b) := tc_inv a b (p46530 a b)
theorem p46532 : (c8785 a b) * TCGen.eval a b TCGen.a = (c8766 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1230 a b)) (p46514 a b)) (p12808 a b)) (p46524 a b)) (p46526 a b)) (p46528 a b)) (p46530 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p10026 a b)) (p42940 a b)) (p46462 a b)) (p46468 a b)) rfl
theorem p46533 : (c8766 a b) * TCGen.eval a b TCGen.A = (c8785 a b) := tc_inv a b (p46532 a b)
theorem p46534 : (c569 a b) * TCGen.eval a b TCGen.a = (c1612 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1230 a b)) (p42932 a b)) (p1660 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1229 a b)) (p10034 a b)) (p36879 a b)) (p5109 a b)) (p27125 a b)) (p6159 a b)) (p6157 a b)) (p30404 a b)) rfl
theorem p46535 : (c1612 a b) * TCGen.eval a b TCGen.A = (c569 a b) := tc_inv a b (p46534 a b)
theorem p46536 : (c4118 a b) * TCGen.eval a b TCGen.a = (c8368 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1230 a b)) (p46514 a b)) (p12809 a b)) (p46174 a b)) (p14031 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1229 a b)) (p1227 a b)) (p8216 a b)) (p32839 a b)) (p9939 a b)) (p32856 a b)) (p10216 a b)) (p13667 a b)) (p42965 a b)) (p42967 a b)) rfl
theorem p46537 : (c8368 a b) * TCGen.eval a b TCGen.A = (c4118 a b) := tc_inv a b (p46536 a b)
theorem p46538 : (c8091 a b) * TCGen.eval a b TCGen.a = (c8786 a b) := rfl
theorem p46539 : (c8786 a b) * TCGen.eval a b TCGen.A = (c8091 a b) := tc_inv a b (p46538 a b)
theorem p46540 : (c8786 a b) * TCGen.eval a b TCGen.B = (c8787 a b) := rfl
theorem p46541 : (c8787 a b) * TCGen.eval a b TCGen.b = (c8786 a b) := tc_inv a b (p46540 a b)
theorem p46542 : (c8787 a b) * TCGen.eval a b TCGen.a = (c8788 a b) := rfl
theorem p46543 : (c8788 a b) * TCGen.eval a b TCGen.A = (c8787 a b) := tc_inv a b (p46542 a b)
theorem p46544 : (c8788 a b) * TCGen.eval a b TCGen.a = (c8789 a b) := rfl
theorem p46545 : (c8789 a b) * TCGen.eval a b TCGen.A = (c8788 a b) := tc_inv a b (p46544 a b)
theorem p46546 : (c8789 a b) * TCGen.eval a b TCGen.a = (c8790 a b) := rfl
theorem p46548 : (c8790 a b) * TCGen.eval a b TCGen.B = (c8791 a b) := rfl
theorem p46550 : (c8791 a b) * TCGen.eval a b TCGen.a = (c8765 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1230 a b)) (p46514 a b)) (p12809 a b)) (p12811 a b)) (p12813 a b)) (p40964 a b)) (p46538 a b)) (p46540 a b)) (p46542 a b)) (p46544 a b)) (p46546 a b)) (p46548 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p10026 a b)) (p42940 a b)) (p46462 a b)) rfl
theorem p46552 : (c8527 a b) * TCGen.eval a b TCGen.a = (c8792 a b) := rfl
theorem p46553 : (c8792 a b) * TCGen.eval a b TCGen.A = (c8527 a b) := tc_inv a b (p46552 a b)
theorem p46554 : (c8792 a b) * TCGen.eval a b TCGen.b = (c8793 a b) := rfl
theorem p46555 : (c8793 a b) * TCGen.eval a b TCGen.B = (c8792 a b) := tc_inv a b (p46554 a b)
theorem p46556 : (c8793 a b) * TCGen.eval a b TCGen.A = (c8794 a b) := rfl
theorem p46557 : (c8794 a b) * TCGen.eval a b TCGen.a = (c8793 a b) := tc_inv a b (p46556 a b)
theorem p46558 : (c8794 a b) * TCGen.eval a b TCGen.a = (c8781 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1230 a b)) (p46514 a b)) (p46350 a b)) (p46348 a b)) (p46347 a b)) (p46522 a b)) (p44262 a b)) (p44260 a b)) (p44259 a b)) (p46552 a b)) (p46554 a b)) (p46556 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1230 a b)) (p1232 a b)) (p46504 a b)) rfl
theorem p46559 : (c8793 a b) = (c8781 a b) := tc_col a b rfl (p46557 a b) (p46558 a b)
theorem p46560 : (c8781 a b) = (c8793 a b) := tc_sym (p46559 a b)
theorem p46561 : (c8793 a b) = (c8781 a b) := tc_sym (p46560 a b)
theorem p46562 : (c8781 a b) = (c8793 a b) := tc_sym (p46561 a b)
theorem p46563 : (c8781 a b) * TCGen.eval a b TCGen.A = (c8794 a b) := tc_cong a b (p46562 a b) (p46556 a b) rfl
theorem p46564 : (c8794 a b) * TCGen.eval a b TCGen.a = (c8781 a b) := tc_inv a b (p46563 a b)
theorem p46565 : (c8781 a b) = (c8793 a b) := tc_sym (p46561 a b)
theorem p46566 : (c8781 a b) * TCGen.eval a b TCGen.B = (c8792 a b) := tc_cong a b (p46565 a b) (p46555 a b) rfl
theorem p46568 : (c8755 a b) * TCGen.eval a b TCGen.b = (c8795 a b) := rfl
theorem p46570 : (c8795 a b) * TCGen.eval a b TCGen.a = (c8796 a b) := rfl
theorem p46572 : (c8796 a b) * TCGen.eval a b TCGen.a = (c5728 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1230 a b)) (p46514 a b)) (p46350 a b)) (p46568 a b)) (p46570 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1229 a b)) (p10034 a b)) (p36879 a b)) (p12946 a b)) (p6953 a b)) (p13048 a b)) (p21412 a b)) (p11500 a b)) (p29533 a b)) (p22930 a b)) rfl
theorem p46574 : (c8782 a b) * TCGen.eval a b TCGen.B = (c8797 a b) := rfl
theorem p46575 : (c8797 a b) * TCGen.eval a b TCGen.b = (c8782 a b) := tc_inv a b (p46574 a b)
theorem p46576 : (c8797 a b) * TCGen.eval a b TCGen.A = (c8798 a b) := rfl
theorem p46577 : (c8798 a b) * TCGen.eval a b TCGen.a = (c8797 a b) := tc_inv a b (p46576 a b)
theorem p46578 : (c8797 a b) * TCGen.eval a b TCGen.a = (c1570 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1230 a b)) (p46514 a b)) (p12808 a b)) (p22363 a b)) (p22362 a b)) (p46524 a b)) (p46574 a b)) (p46576 a b)) (p46577 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1230 a b)) (p42932 a b)) (p46520 a b)) (p4780 a b)) (p4779 a b)) (p4781 a b)) rfl
theorem p46579 : (c1570 a b) * TCGen.eval a b TCGen.A = (c8797 a b) := tc_inv a b (p46578 a b)
theorem p46580 : (c3872 a b) * TCGen.eval a b TCGen.B = (c8799 a b) := rfl
theorem p46581 : (c8799 a b) * TCGen.eval a b TCGen.b = (c3872 a b) := tc_inv a b (p46580 a b)
theorem p46582 : (c8799 a b) * TCGen.eval a b TCGen.a = (c8800 a b) := rfl
theorem p46584 : (c8800 a b) * TCGen.eval a b TCGen.a = (c6598 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1230 a b)) (p46514 a b)) (p12808 a b)) (p46580 a b)) (p46582 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p10026 a b)) (p29213 a b)) (p36879 a b)) (p12946 a b)) (p36894 a b)) (p36890 a b)) (p21412 a b)) (p11500 a b)) (p11498 a b)) (p26798 a b)) rfl
theorem p46586 : (c4812 a b) * TCGen.eval a b TCGen.B = (c8801 a b) := rfl
theorem p46587 : (c8801 a b) * TCGen.eval a b TCGen.b = (c4812 a b) := tc_inv a b (p46586 a b)
theorem p46588 : (c8801 a b) * TCGen.eval a b TCGen.a = (c8759 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1230 a b)) (p42932 a b)) (p1661 a b)) (p11660 a b)) (p9276 a b)) (p32228 a b)) (p31781 a b)) (p23019 a b)) (p11455 a b)) (p23009 a b)) (p16502 a b)) (p46586 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p10026 a b)) (p42940 a b)) (p46446 a b)) rfl
theorem p46589 : (c8759 a b) * TCGen.eval a b TCGen.A = (c8801 a b) := tc_inv a b (p46588 a b)
theorem p46590 : (c1569 a b) * TCGen.eval a b TCGen.B = (c8802 a b) := rfl
theorem p46591 : (c8802 a b) * TCGen.eval a b TCGen.b = (c1569 a b) := tc_inv a b (p46590 a b)
theorem p46592 : (c8802 a b) * TCGen.eval a b TCGen.a = (c8803 a b) := rfl
theorem p46594 : (c8803 a b) * TCGen.eval a b TCGen.b = (c8804 a b) := rfl
theorem p46596 : (c8804 a b) * TCGen.eval a b TCGen.A = (c8805 a b) := rfl
theorem p46598 : (c8805 a b) * TCGen.eval a b TCGen.B = (c8806 a b) := rfl
theorem p46599 : (c8806 a b) * TCGen.eval a b TCGen.b = (c8805 a b) := tc_inv a b (p46598 a b)
theorem p46600 : (c8806 a b) * TCGen.eval a b TCGen.a = (c8807 a b) := rfl
theorem p46601 : (c8807 a b) * TCGen.eval a b TCGen.A = (c8806 a b) := tc_inv a b (p46600 a b)
theorem p46602 : (c8807 a b) * TCGen.eval a b TCGen.b = (c8808 a b) := rfl
theorem p46603 : (c8808 a b) * TCGen.eval a b TCGen.B = (c8807 a b) := tc_inv a b (p46602 a b)
theorem p46604 : (c8808 a b) * TCGen.eval a b TCGen.A = (c8809 a b) := rfl
theorem p46605 : (c8809 a b) * TCGen.eval a b TCGen.a = (c8808 a b) := tc_inv a b (p46604 a b)
theorem p46606 : (c8809 a b) * TCGen.eval a b TCGen.B = (c8810 a b) := rfl
theorem p46607 : (c8810 a b) * TCGen.eval a b TCGen.b = (c8809 a b) := tc_inv a b (p46606 a b)
theorem p46608 : (c8810 a b) * TCGen.eval a b TCGen.a = (c3068 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1230 a b)) (p42932 a b)) (p46520 a b)) (p46590 a b)) (p46592 a b)) (p46594 a b)) (p46596 a b)) (p46598 a b)) (p46600 a b)) (p46602 a b)) (p46604 a b)) (p46606 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p10026 a b)) (p10028 a b)) (p29199 a b)) rfl
theorem p46609 : (c3068 a b) * TCGen.eval a b TCGen.A = (c8810 a b) := tc_inv a b (p46608 a b)
theorem p46610 : (c8762 a b) * TCGen.eval a b TCGen.b = (c8759 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1230 a b)) (p42932 a b)) (p1660 a b)) (p43004 a b)) (p1234 a b)) (p1236 a b)) (p7117 a b)) (p7338 a b)) (p43044 a b)) (p46454 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c449 a b)) (p1229 a b)) (p10034 a b)) (p29212 a b)) (p42940 a b)) (p46446 a b)) rfl
theorem p46611 : (c8762 a b) = (c8758 a b) := tc_col_i a b (p46610 a b) (p46444 a b) rfl
theorem p46612 : (c8758 a b) = (c8762 a b) := tc_sym (p46611 a b)
theorem p46613 : (c8762 a b) = (c8758 a b) := tc_sym (p46612 a b)
theorem p46614 : (c8758 a b) = (c8762 a b) := tc_sym (p46613 a b)
theorem p46615 : (c8757 a b) = (c8761 a b) := tc_col a b (p46614 a b) (p46442 a b) (p46452 a b)
theorem p46616 : (c8761 a b) = (c8757 a b) := tc_sym (p46615 a b)
theorem p46617 : (c8758 a b) = (c8762 a b) := tc_sym (p46613 a b)
theorem p46618 : (c8758 a b) * TCGen.eval a b TCGen.B = (c8391 a b) := tc_cong a b (p46617 a b) (p46453 a b) rfl
theorem p46619 : (c8391 a b) * TCGen.eval a b TCGen.b = (c8758 a b) := tc_inv a b (p46618 a b)
theorem p46620 : (c8757 a b) = (c8761 a b) := tc_sym (p46616 a b)
theorem p46621 : (c8757 a b) * TCGen.eval a b TCGen.b = (c8760 a b) := tc_cong a b (p46620 a b) (p46450 a b) rfl
theorem p46622 : (c8760 a b) * TCGen.eval a b TCGen.B = (c8757 a b) := tc_inv a b (p46621 a b)
theorem p46623 : (c452 a b) * TCGen.eval a b TCGen.a = (c8811 a b) := rfl
theorem p46624 : (c8811 a b) * TCGen.eval a b TCGen.A = (c452 a b) := tc_inv a b (p46623 a b)
theorem p46625 : (c8391 a b) * TCGen.eval a b TCGen.a = (c8812 a b) := rfl
theorem p46626 : (c8812 a b) * TCGen.eval a b TCGen.A = (c8391 a b) := tc_inv a b (p46625 a b)
theorem p46628 : (c8437 a b) * TCGen.eval a b TCGen.a = (c8813 a b) := rfl
theorem p46629 : (c8813 a b) * TCGen.eval a b TCGen.A = (c8437 a b) := tc_inv a b (p46628 a b)
theorem p46630 : (c8813 a b) * TCGen.eval a b TCGen.a = (c8814 a b) := rfl
theorem p46631 : (c8814 a b) * TCGen.eval a b TCGen.A = (c8813 a b) := tc_inv a b (p46630 a b)
theorem p46632 : (c8814 a b) * TCGen.eval a b TCGen.b = (c8794 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p46514 a b)) (p12809 a b)) (p46174 a b)) (p14031 a b)) (p46536 a b)) (p43533 a b)) (p46628 a b)) (p46630 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p1232 a b)) (p46504 a b)) (p46563 a b)) rfl
theorem p46633 : (c8794 a b) * TCGen.eval a b TCGen.B = (c8814 a b) := tc_inv a b (p46632 a b)
theorem p46634 : (c8795 a b) * TCGen.eval a b TCGen.A = (c8815 a b) := rfl
theorem p46635 : (c8815 a b) * TCGen.eval a b TCGen.a = (c8795 a b) := tc_inv a b (p46634 a b)
theorem p46636 : (c8815 a b) * TCGen.eval a b TCGen.a = (c8799 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p46514 a b)) (p46350 a b)) (p46348 a b)) (p46347 a b)) (p46568 a b)) (p46634 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p46514 a b)) (p12808 a b)) (p22363 a b)) (p22362 a b)) (p46580 a b)) rfl
theorem p46637 : (c8795 a b) = (c8799 a b) := tc_col a b rfl (p46635 a b) (p46636 a b)
theorem p46638 : (c8799 a b) = (c8795 a b) := tc_sym (p46637 a b)
theorem p46639 : (c8795 a b) = (c8799 a b) := tc_sym (p46638 a b)
theorem p46640 : (c8796 a b) = (c8800 a b) := tc_col a b (p46639 a b) (p46570 a b) (p46582 a b)
theorem p46641 : (c8800 a b) = (c8796 a b) := tc_sym (p46640 a b)
theorem p46642 : (c8795 a b) = (c8799 a b) := tc_sym (p46638 a b)
theorem p46643 : (c8795 a b) * TCGen.eval a b TCGen.b = (c3872 a b) := tc_cong a b (p46642 a b) (p46581 a b) rfl
theorem p46644 : (c3872 a b) * TCGen.eval a b TCGen.B = (c8795 a b) := tc_inv a b (p46643 a b)
theorem p46645 : (c8796 a b) = (c8800 a b) := tc_sym (p46641 a b)
theorem p46646 : (c5728 a b) = (c6598 a b) := tc_col a b (p46645 a b) (p46572 a b) (p46584 a b)
theorem p46647 : (c6598 a b) = (c5728 a b) := tc_sym (p46646 a b)
theorem p46648 : (c5728 a b) = (c6598 a b) := tc_sym (p46647 a b)
theorem p46649 : (c5729 a b) = (c6580 a b) := tc_col a b (p46648 a b) (p22932 a b) (p26438 a b)
theorem p46650 : (c6580 a b) = (c5729 a b) := tc_sym (p46649 a b)
theorem p46651 : (c5728 a b) = (c6598 a b) := tc_sym (p46647 a b)
theorem p46652 : (c5728 a b) * TCGen.eval a b TCGen.B = (c3555 a b) := tc_cong a b (p46651 a b) (p26799 a b) rfl
theorem p46653 : (c3555 a b) * TCGen.eval a b TCGen.b = (c5728 a b) := tc_inv a b (p46652 a b)
theorem p46654 : (c5729 a b) = (c6580 a b) := tc_sym (p46650 a b)
theorem p46655 : (c3643 a b) = (c6508 a b) := tc_col a b (p46654 a b) (p22934 a b) (p26339 a b)
theorem p46656 : (c6508 a b) = (c3643 a b) := tc_sym (p46655 a b)
theorem p46657 : (c5729 a b) = (c6580 a b) := tc_sym (p46650 a b)
theorem p46658 : (c6233 a b) = (c6579 a b) := tc_col a b (p46657 a b) (p29634 a b) (p26338 a b)
theorem p46659 : (c6579 a b) = (c6233 a b) := tc_sym (p46658 a b)
theorem p46660 : (c3643 a b) = (c6508 a b) := tc_sym (p46656 a b)
theorem p46661 : (c3582 a b) = (c6509 a b) := tc_col a b (p46660 a b) (p12102 a b) (p26135 a b)
theorem p46662 : (c6509 a b) = (c3582 a b) := tc_sym (p46661 a b)
theorem p46663 : (c3643 a b) = (c6508 a b) := tc_sym (p46656 a b)
theorem p46664 : (c3643 a b) * TCGen.eval a b TCGen.A = (c6560 a b) := tc_cong a b (p46663 a b) (p26294 a b) rfl
theorem p46665 : (c6560 a b) * TCGen.eval a b TCGen.a = (c3643 a b) := tc_inv a b (p46664 a b)
theorem p46666 : (c3643 a b) = (c6508 a b) := tc_sym (p46656 a b)
theorem p46667 : (c3643 a b) * TCGen.eval a b TCGen.b = (c6232 a b) := tc_cong a b (p46666 a b) (p29622 a b) rfl
theorem p46668 : (c6232 a b) * TCGen.eval a b TCGen.B = (c3643 a b) := tc_inv a b (p46667 a b)
theorem p46669 : (c6233 a b) = (c6579 a b) := tc_sym (p46659 a b)
theorem p46670 : (c6488 a b) = (c6578 a b) := tc_col a b (p46669 a b) (p29630 a b) (p26336 a b)
theorem p46671 : (c6578 a b) = (c6488 a b) := tc_sym (p46670 a b)
theorem p46672 : (c3582 a b) = (c6509 a b) := tc_sym (p46662 a b)
theorem p46673 : (c2967 a b) = (c6510 a b) := tc_col a b (p46672 a b) (p28595 a b) (p26137 a b)
theorem p46674 : (c6510 a b) = (c2967 a b) := tc_sym (p46673 a b)
theorem p46675 : (c6488 a b) = (c6578 a b) := tc_sym (p46671 a b)
theorem p46676 : (c6586 a b) = (c6577 a b) := tc_col a b (p46675 a b) (p26354 a b) (p26334 a b)
theorem p46677 : (c6577 a b) = (c6586 a b) := tc_sym (p46676 a b)
theorem p46678 : (c6586 a b) = (c6577 a b) := tc_sym (p46677 a b)
theorem p46679 : (c2967 a b) = (c6510 a b) := tc_sym (p46674 a b)
theorem p46680 : (c2858 a b) = (c6511 a b) := tc_col a b (p46679 a b) (p29833 a b) (p26139 a b)
theorem p46681 : (c6511 a b) = (c2858 a b) := tc_sym (p46680 a b)
theorem p46682 : (c6577 a b) = (c6586 a b) := tc_sym (p46678 a b)
theorem p46683 : (c6577 a b) * TCGen.eval a b TCGen.b = (c6488 a b) := tc_cong a b (p46682 a b) (p26355 a b) rfl
theorem p46684 : (c6488 a b) * TCGen.eval a b TCGen.B = (c6577 a b) := tc_inv a b (p46683 a b)
theorem p46685 : (c2858 a b) = (c6511 a b) := tc_sym (p46681 a b)
theorem p46686 : (c2865 a b) = (c6512 a b) := tc_col a b (p46685 a b) (p29851 a b) (p26141 a b)
theorem p46687 : (c6512 a b) = (c2865 a b) := tc_sym (p46686 a b)
theorem p46688 : (c2865 a b) = (c6512 a b) := tc_sym (p46687 a b)
theorem p46689 : (c3735 a b) = (c6513 a b) := tc_col a b (p46688 a b) (p29803 a b) (p26143 a b)
theorem p46690 : (c6513 a b) = (c3735 a b) := tc_sym (p46689 a b)
theorem p46691 : (c3735 a b) = (c6513 a b) := tc_sym (p46690 a b)
theorem p46692 : (c6572 a b) = (c6514 a b) := tc_col a b (p46691 a b) (p42824 a b) (p26145 a b)
theorem p46693 : (c6514 a b) = (c6572 a b) := tc_sym (p46692 a b)
theorem p46694 : (c6572 a b) = (c6514 a b) := tc_sym (p46693 a b)
theorem p46695 : (c6514 a b) = (c6572 a b) := tc_sym (p46694 a b)
theorem p46696 : (c6514 a b) * TCGen.eval a b TCGen.a = (c2823 a b) := tc_cong a b (p46695 a b) (p42827 a b) rfl
theorem p46697 : (c2823 a b) * TCGen.eval a b TCGen.A = (c6514 a b) := tc_inv a b (p46696 a b)
theorem p46698 : (c6514 a b) = (c6572 a b) := tc_sym (p46694 a b)
theorem p46699 : (c6515 a b) = (c7244 a b) := tc_col a b (p46698 a b) (p26147 a b) (p42816 a b)
theorem p46700 : (c7244 a b) = (c6515 a b) := tc_sym (p46699 a b)
theorem p46701 : (c6514 a b) = (c6572 a b) := tc_sym (p46694 a b)
theorem p46702 : (c6514 a b) * TCGen.eval a b TCGen.b = (c6878 a b) := tc_cong a b (p46701 a b) (p42840 a b) rfl
theorem p46703 : (c6878 a b) * TCGen.eval a b TCGen.B = (c6514 a b) := tc_inv a b (p46702 a b)
theorem p46704 : (c6514 a b) = (c6572 a b) := tc_sym (p46694 a b)
theorem p46705 : (c6514 a b) * TCGen.eval a b TCGen.B = (c3735 a b) := tc_cong a b (p46704 a b) (p42823 a b) rfl
theorem p46706 : (c3735 a b) * TCGen.eval a b TCGen.b = (c6514 a b) := tc_inv a b (p46705 a b)
theorem p46707 : (c6515 a b) = (c7244 a b) := tc_sym (p46700 a b)
theorem p46708 : (c6515 a b) * TCGen.eval a b TCGen.A = (c2822 a b) := tc_cong a b (p46707 a b) (p31268 a b) rfl
theorem p46709 : (c2822 a b) * TCGen.eval a b TCGen.a = (c6515 a b) := tc_inv a b (p46708 a b)
theorem p46710 : (c6515 a b) = (c7244 a b) := tc_sym (p46700 a b)
theorem p46711 : (c6515 a b) * TCGen.eval a b TCGen.b = (c6731 a b) := tc_cong a b (p46710 a b) (p31269 a b) rfl
theorem p46712 : (c6731 a b) * TCGen.eval a b TCGen.B = (c6515 a b) := tc_inv a b (p46711 a b)
theorem p46713 : (c8796 a b) * TCGen.eval a b TCGen.b = (c8816 a b) := rfl
theorem p46715 : (c8816 a b) * TCGen.eval a b TCGen.b = (c8817 a b) := rfl
theorem p46716 : (c8817 a b) * TCGen.eval a b TCGen.B = (c8816 a b) := tc_inv a b (p46715 a b)
theorem p46717 : (c8817 a b) * TCGen.eval a b TCGen.a = (c2817 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p46514 a b)) (p46350 a b)) (p46568 a b)) (p46570 a b)) (p46713 a b)) (p46715 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p1232 a b)) (p43003 a b)) (p1658 a b)) (p1656 a b)) (p42672 a b)) rfl
theorem p46718 : (c2817 a b) * TCGen.eval a b TCGen.A = (c8817 a b) := tc_inv a b (p46717 a b)
theorem p46719 : (c8796 a b) * TCGen.eval a b TCGen.B = (c8818 a b) := rfl
theorem p46721 : (c8818 a b) * TCGen.eval a b TCGen.B = (c8817 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p46514 a b)) (p12808 a b)) (p46644 a b)) (p46570 a b)) (p46719 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p42932 a b)) (p1660 a b)) (p1658 a b)) (p42749 a b)) (p9282 a b)) (p46718 a b)) rfl
theorem p46723 : (c3063 a b) * TCGen.eval a b TCGen.a = (c8819 a b) := rfl
theorem p46724 : (c8819 a b) * TCGen.eval a b TCGen.A = (c3063 a b) := tc_inv a b (p46723 a b)
theorem p46725 : (c8819 a b) * TCGen.eval a b TCGen.a = (c8820 a b) := rfl
theorem p46727 : (c8820 a b) * TCGen.eval a b TCGen.b = (c8821 a b) := rfl
theorem p46729 : (c8821 a b) * TCGen.eval a b TCGen.a = (c8822 a b) := rfl
theorem p46731 : (c8822 a b) * TCGen.eval a b TCGen.a = (c8823 a b) := rfl
theorem p46732 : (c8823 a b) * TCGen.eval a b TCGen.A = (c8822 a b) := tc_inv a b (p46731 a b)
theorem p46733 : (c8823 a b) * TCGen.eval a b TCGen.a = (c8824 a b) := rfl
theorem p46734 : (c8824 a b) * TCGen.eval a b TCGen.A = (c8823 a b) := tc_inv a b (p46733 a b)
theorem p46735 : (c8824 a b) * TCGen.eval a b TCGen.b = (c8825 a b) := rfl
theorem p46736 : (c8825 a b) * TCGen.eval a b TCGen.B = (c8824 a b) := tc_inv a b (p46735 a b)
theorem p46737 : (c8825 a b) * TCGen.eval a b TCGen.a = (c8794 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p46514 a b)) (p12809 a b)) (p46168 a b)) (p10026 a b)) (p10028 a b)) (p46723 a b)) (p46725 a b)) (p46727 a b)) (p46729 a b)) (p46731 a b)) (p46733 a b)) (p46735 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p1232 a b)) (p46504 a b)) (p46563 a b)) rfl
theorem p46738 : (c8794 a b) * TCGen.eval a b TCGen.A = (c8825 a b) := tc_inv a b (p46737 a b)
theorem p46739 : (c3423 a b) * TCGen.eval a b TCGen.A = (c8826 a b) := rfl
theorem p46740 : (c8826 a b) * TCGen.eval a b TCGen.a = (c3423 a b) := tc_inv a b (p46739 a b)
theorem p46742 : (c4078 a b) * TCGen.eval a b TCGen.a = (c8827 a b) := rfl
theorem p46743 : (c8827 a b) * TCGen.eval a b TCGen.A = (c4078 a b) := tc_inv a b (p46742 a b)
theorem p46744 : (c8827 a b) * TCGen.eval a b TCGen.a = (c8828 a b) := rfl
theorem p46745 : (c8828 a b) * TCGen.eval a b TCGen.A = (c8827 a b) := tc_inv a b (p46744 a b)
theorem p46746 : (c8828 a b) * TCGen.eval a b TCGen.b = (c8829 a b) := rfl
theorem p46747 : (c8829 a b) * TCGen.eval a b TCGen.B = (c8828 a b) := tc_inv a b (p46746 a b)
theorem p46748 : (c8829 a b) * TCGen.eval a b TCGen.b = (c8830 a b) := rfl
theorem p46749 : (c8830 a b) * TCGen.eval a b TCGen.B = (c8829 a b) := tc_inv a b (p46748 a b)
theorem p46750 : (c8830 a b) * TCGen.eval a b TCGen.a = (c568 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p46514 a b)) (p12809 a b)) (p46174 a b)) (p14030 a b)) (p43843 a b)) (p12212 a b)) (p43839 a b)) (p13896 a b)) (p46742 a b)) (p46744 a b)) (p46746 a b)) (p46748 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p1232 a b)) (p43003 a b)) (p1658 a b)) rfl
theorem p46751 : (c568 a b) * TCGen.eval a b TCGen.A = (c8830 a b) := tc_inv a b (p46750 a b)
theorem p46752 : (c8097 a b) * TCGen.eval a b TCGen.B = (c3873 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p46514 a b)) (p12809 a b)) (p12811 a b)) (p33143 a b)) (p33142 a b)) (p12813 a b)) (p40230 a b)) (p9288 a b)) (p9289 a b)) (p23866 a b)) (p40273 a b)) (p40289 a b)) (p40288 a b)) (p40986 a b)) (path_step a b (path_nil a b (c450 a b)) (p46514 a b)) rfl
theorem p46753 : (c8097 a b) = (c8755 a b) := tc_col_i a b (p46752 a b) (p46350 a b) rfl
theorem p46754 : (c8755 a b) = (c8097 a b) := tc_sym (p46753 a b)
theorem p46755 : (c8097 a b) = (c8755 a b) := tc_sym (p46754 a b)
theorem p46756 : (c8097 a b) * TCGen.eval a b TCGen.a = (c8528 a b) := tc_cong a b (p46755 a b) (p46522 a b) rfl
theorem p46757 : (c8528 a b) * TCGen.eval a b TCGen.A = (c8097 a b) := tc_inv a b (p46756 a b)
theorem p46758 : (c8097 a b) = (c8755 a b) := tc_sym (p46754 a b)
theorem p46759 : (c6016 a b) = (c8754 a b) := tc_col a b (p46758 a b) (p40987 a b) (p46348 a b)
theorem p46760 : (c8754 a b) = (c6016 a b) := tc_sym (p46759 a b)
theorem p46761 : (c8097 a b) = (c8755 a b) := tc_sym (p46754 a b)
theorem p46762 : (c8098 a b) = (c8795 a b) := tc_col a b (p46761 a b) (p40988 a b) (p46568 a b)
theorem p46763 : (c8795 a b) = (c8098 a b) := tc_sym (p46762 a b)
theorem p46764 : (c8097 a b) = (c8755 a b) := tc_sym (p46754 a b)
theorem p46765 : (c8097 a b) * TCGen.eval a b TCGen.B = (c3873 a b) := tc_cong a b (p46764 a b) (p46349 a b) rfl
theorem p46766 : (c3873 a b) * TCGen.eval a b TCGen.b = (c8097 a b) := tc_inv a b (p46765 a b)
theorem p46767 : (c6016 a b) = (c8754 a b) := tc_sym (p46760 a b)
theorem p46768 : (c6027 a b) = (c8529 a b) := tc_col a b (p46767 a b) (p40289 a b) (p46346 a b)
theorem p46769 : (c8529 a b) = (c6027 a b) := tc_sym (p46768 a b)
theorem p46770 : (c8098 a b) = (c8795 a b) := tc_sym (p46763 a b)
theorem p46771 : (c8099 a b) = (c8796 a b) := tc_col a b (p46770 a b) (p40990 a b) (p46570 a b)
theorem p46772 : (c8796 a b) = (c8099 a b) := tc_sym (p46771 a b)
theorem p46773 : (c8098 a b) = (c8795 a b) := tc_sym (p46763 a b)
theorem p46774 : (c8098 a b) * TCGen.eval a b TCGen.A = (c8815 a b) := tc_cong a b (p46773 a b) (p46634 a b) rfl
theorem p46775 : (c8815 a b) * TCGen.eval a b TCGen.a = (c8098 a b) := tc_inv a b (p46774 a b)
theorem p46776 : (c8098 a b) = (c8795 a b) := tc_sym (p46763 a b)
theorem p46777 : (c8098 a b) * TCGen.eval a b TCGen.b = (c3872 a b) := tc_cong a b (p46776 a b) (p46643 a b) rfl
theorem p46778 : (c3872 a b) * TCGen.eval a b TCGen.B = (c8098 a b) := tc_inv a b (p46777 a b)
theorem p46779 : (c6027 a b) = (c8529 a b) := tc_sym (p46769 a b)
theorem p46780 : (c6027 a b) * TCGen.eval a b TCGen.A = (c8528 a b) := tc_cong a b (p46779 a b) (p44264 a b) rfl
theorem p46781 : (c8528 a b) * TCGen.eval a b TCGen.a = (c6027 a b) := tc_inv a b (p46780 a b)
theorem p46782 : (c6027 a b) = (c8529 a b) := tc_sym (p46769 a b)
theorem p46783 : (c6028 a b) = (c3198 a b) := tc_col a b (p46782 a b) (p40291 a b) (p44265 a b)
theorem p46784 : (c3198 a b) = (c6028 a b) := tc_sym (p46783 a b)
theorem p46785 : (c6028 a b) = (c3198 a b) := tc_sym (p46784 a b)
theorem p46786 : (c8099 a b) = (c8796 a b) := tc_sym (p46772 a b)
theorem p46787 : (c8099 a b) * TCGen.eval a b TCGen.a = (c5728 a b) := tc_cong a b (p46786 a b) (p46572 a b) rfl
theorem p46788 : (c5728 a b) * TCGen.eval a b TCGen.A = (c8099 a b) := tc_inv a b (p46787 a b)
theorem p46789 : (c8099 a b) = (c8796 a b) := tc_sym (p46772 a b)
theorem p46790 : (c8099 a b) * TCGen.eval a b TCGen.b = (c8816 a b) := tc_cong a b (p46789 a b) (p46713 a b) rfl
theorem p46791 : (c8816 a b) * TCGen.eval a b TCGen.B = (c8099 a b) := tc_inv a b (p46790 a b)
theorem p46792 : (c8099 a b) = (c8796 a b) := tc_sym (p46772 a b)
theorem p46793 : (c3848 a b) = (c8818 a b) := tc_col a b (p46792 a b) (p40992 a b) (p46719 a b)
theorem p46794 : (c8818 a b) = (c3848 a b) := tc_sym (p46793 a b)
theorem p46795 : (c3198 a b) = (c6028 a b) := tc_sym (p46785 a b)
theorem p46796 : (c3198 a b) * TCGen.eval a b TCGen.b = (c6025 a b) := tc_cong a b (p46795 a b) (p24167 a b) rfl
theorem p46797 : (c6025 a b) * TCGen.eval a b TCGen.B = (c3198 a b) := tc_inv a b (p46796 a b)
theorem p46798 : (c3198 a b) = (c6028 a b) := tc_sym (p46785 a b)
theorem p46799 : (c3198 a b) * TCGen.eval a b TCGen.B = (c6027 a b) := tc_cong a b (p46798 a b) (p40292 a b) rfl
theorem p46800 : (c6027 a b) * TCGen.eval a b TCGen.b = (c3198 a b) := tc_inv a b (p46799 a b)
theorem p46801 : (c3848 a b) = (c8818 a b) := tc_sym (p46794 a b)
theorem p46802 : (c3848 a b) * TCGen.eval a b TCGen.B = (c8817 a b) := tc_cong a b (p46801 a b) (p46721 a b) rfl
theorem p46803 : (c8817 a b) * TCGen.eval a b TCGen.b = (c3848 a b) := tc_inv a b (p46802 a b)
theorem p46804 : (c1613 a b) * TCGen.eval a b TCGen.a = (c568 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p46514 a b)) (p12809 a b)) (p12811 a b)) (p43834 a b)) (p43843 a b)) (p12212 a b)) (p12214 a b)) (p43729 a b)) (p30947 a b)) (p3706 a b)) (p3708 a b)) (p30999 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p42932 a b)) (p1660 a b)) (p1658 a b)) rfl
theorem p46805 : (c1613 a b) = (c8830 a b) := tc_col_i a b (p46804 a b) (p46751 a b) rfl
theorem p46806 : (c8830 a b) = (c1613 a b) := tc_sym (p46805 a b)
theorem p46807 : (c1613 a b) = (c8830 a b) := tc_sym (p46806 a b)
theorem p46808 : (c1613 a b) * TCGen.eval a b TCGen.a = (c568 a b) := tc_cong a b (p46807 a b) (p46750 a b) rfl
theorem p46809 : (c568 a b) * TCGen.eval a b TCGen.A = (c1613 a b) := tc_inv a b (p46808 a b)
theorem p46810 : (c1613 a b) = (c8830 a b) := tc_sym (p46806 a b)
theorem p46811 : (c1614 a b) = (c8829 a b) := tc_col a b (p46810 a b) (p5006 a b) (p46749 a b)
theorem p46812 : (c8829 a b) = (c1614 a b) := tc_sym (p46811 a b)
theorem p46813 : (c1614 a b) = (c8829 a b) := tc_sym (p46812 a b)
theorem p46814 : (c1237 a b) = (c8828 a b) := tc_col a b (p46813 a b) (p30939 a b) (p46747 a b)
theorem p46815 : (c8828 a b) = (c1237 a b) := tc_sym (p46814 a b)
theorem p46816 : (c1237 a b) = (c8828 a b) := tc_sym (p46815 a b)
theorem p46817 : (c1236 a b) = (c8827 a b) := tc_col a b (p46816 a b) (p3707 a b) (p46745 a b)
theorem p46818 : (c8827 a b) = (c1236 a b) := tc_sym (p46817 a b)
theorem p46819 : (c1236 a b) = (c8827 a b) := tc_sym (p46818 a b)
theorem p46820 : (c7205 a b) = (c4078 a b) := tc_col a b (p46819 a b) (p30946 a b) (p46743 a b)
theorem p46821 : (c4078 a b) = (c7205 a b) := tc_sym (p46820 a b)
theorem p46822 : (c7205 a b) = (c4078 a b) := tc_sym (p46821 a b)
theorem p46823 : (c4078 a b) = (c7205 a b) := tc_sym (p46822 a b)
theorem p46824 : (c4078 a b) * TCGen.eval a b TCGen.a = (c1236 a b) := tc_cong a b (p46823 a b) (p30947 a b) rfl
theorem p46825 : (c1236 a b) * TCGen.eval a b TCGen.A = (c4078 a b) := tc_inv a b (p46824 a b)
theorem p46826 : (c4078 a b) = (c7205 a b) := tc_sym (p46822 a b)
theorem p46827 : (c4077 a b) = (c7214 a b) := tc_col a b (p46826 a b) (p13894 a b) (p30974 a b)
theorem p46828 : (c7214 a b) = (c4077 a b) := tc_sym (p46827 a b)
theorem p46829 : (c4078 a b) = (c7205 a b) := tc_sym (p46822 a b)
theorem p46830 : (c4078 a b) * TCGen.eval a b TCGen.b = (c3679 a b) := tc_cong a b (p46829 a b) (p43730 a b) rfl
theorem p46831 : (c3679 a b) * TCGen.eval a b TCGen.B = (c4078 a b) := tc_inv a b (p46830 a b)
theorem p46832 : (c4078 a b) = (c7205 a b) := tc_sym (p46822 a b)
theorem p46833 : (c4079 a b) = (c7215 a b) := tc_col a b (p46832 a b) (p13895 a b) (p30981 a b)
theorem p46834 : (c7215 a b) = (c4079 a b) := tc_sym (p46833 a b)
theorem p46835 : (c4077 a b) = (c7214 a b) := tc_sym (p46828 a b)
theorem p46836 : (c4077 a b) * TCGen.eval a b TCGen.A = (c7228 a b) := tc_cong a b (p46835 a b) (p31017 a b) rfl
theorem p46837 : (c7228 a b) * TCGen.eval a b TCGen.a = (c4077 a b) := tc_inv a b (p46836 a b)
theorem p46838 : (c4079 a b) = (c7215 a b) := tc_sym (p46834 a b)
theorem p46839 : (c4080 a b) = (c7216 a b) := tc_col a b (p46838 a b) (p13897 a b) (p30983 a b)
theorem p46840 : (c7216 a b) = (c4080 a b) := tc_sym (p46839 a b)
theorem p46841 : (c4080 a b) = (c7216 a b) := tc_sym (p46840 a b)
theorem p46842 : (c2071 a b) = (c7217 a b) := tc_col a b (p46841 a b) (p22837 a b) (p30985 a b)
theorem p46843 : (c7217 a b) = (c2071 a b) := tc_sym (p46842 a b)
theorem p46844 : (c2071 a b) = (c7217 a b) := tc_sym (p46843 a b)
theorem p46845 : (c1317 a b) = (c7218 a b) := tc_col a b (p46844 a b) (p19484 a b) (p30987 a b)
theorem p46846 : (c7218 a b) = (c1317 a b) := tc_sym (p46845 a b)
theorem p46847 : (c1317 a b) = (c7218 a b) := tc_sym (p46846 a b)
theorem p46848 : (c560 a b) = (c7219 a b) := tc_col a b (p46847 a b) (p3930 a b) (p30989 a b)
theorem p46849 : (c7219 a b) = (c560 a b) := tc_sym (p46848 a b)
theorem p46850 : (c560 a b) = (c7219 a b) := tc_sym (p46849 a b)
theorem p46851 : (c573 a b) = (c7220 a b) := tc_col a b (p46850 a b) (p1667 a b) (p30991 a b)
theorem p46852 : (c7220 a b) = (c573 a b) := tc_sym (p46851 a b)
theorem p46853 : (c573 a b) = (c7220 a b) := tc_sym (p46852 a b)
theorem p46854 : (c574 a b) = (c7221 a b) := tc_col a b (p46853 a b) (p1669 a b) (p30993 a b)
theorem p46855 : (c7221 a b) = (c574 a b) := tc_sym (p46854 a b)
theorem p46856 : (c574 a b) = (c7221 a b) := tc_sym (p46855 a b)
theorem p46857 : (c575 a b) = (c7222 a b) := tc_col a b (p46856 a b) (p1671 a b) (p30995 a b)
theorem p46858 : (c7222 a b) = (c575 a b) := tc_sym (p46857 a b)
theorem p46859 : (c575 a b) = (c7222 a b) := tc_sym (p46858 a b)
theorem p46860 : (c576 a b) = (c7247 a b) := tc_col a b (p46859 a b) (p1673 a b) (p31469 a b)
theorem p46861 : (c7247 a b) = (c576 a b) := tc_sym (p46860 a b)
theorem p46862 : (c575 a b) = (c7222 a b) := tc_sym (p46858 a b)
theorem p46863 : (c575 a b) * TCGen.eval a b TCGen.B = (c459 a b) := tc_cong a b (p46862 a b) (p30997 a b) rfl
theorem p46864 : (c459 a b) * TCGen.eval a b TCGen.b = (c575 a b) := tc_inv a b (p46863 a b)
theorem p46865 : (c576 a b) = (c7247 a b) := tc_sym (p46861 a b)
theorem p46866 : (c458 a b) = (c7246 a b) := tc_col a b (p46865 a b) (p46184 a b) (p31467 a b)
theorem p46867 : (c7246 a b) = (c458 a b) := tc_sym (p46866 a b)
theorem p46868 : (c458 a b) = (c7246 a b) := tc_sym (p46867 a b)
theorem p46869 : (c1244 a b) = (c7245 a b) := tc_col a b (p46868 a b) (p11162 a b) (p31465 a b)
theorem p46870 : (c7245 a b) = (c1244 a b) := tc_sym (p46869 a b)
theorem p46871 : (c1244 a b) = (c7245 a b) := tc_sym (p46870 a b)
theorem p46872 : (c7249 a b) = (c2821 a b) := tc_col a b (p46871 a b) (p31473 a b) (p31463 a b)
theorem p46873 : (c2821 a b) = (c7249 a b) := tc_sym (p46872 a b)
theorem p46874 : (c7249 a b) = (c2821 a b) := tc_sym (p46873 a b)
theorem p46875 : (c2821 a b) = (c7249 a b) := tc_sym (p46874 a b)
theorem p46876 : (c2821 a b) * TCGen.eval a b TCGen.a = (c2733 a b) := tc_cong a b (p46875 a b) (p45866 a b) rfl
theorem p46877 : (c2733 a b) * TCGen.eval a b TCGen.A = (c2821 a b) := tc_inv a b (p46876 a b)
theorem p46878 : (c2821 a b) = (c7249 a b) := tc_sym (p46874 a b)
theorem p46879 : (c2821 a b) * TCGen.eval a b TCGen.B = (c1244 a b) := tc_cong a b (p46878 a b) (p31474 a b) rfl
theorem p46880 : (c1244 a b) * TCGen.eval a b TCGen.b = (c2821 a b) := tc_inv a b (p46879 a b)
theorem p46881 : (c8528 a b) * TCGen.eval a b TCGen.B = (c8831 a b) := rfl
theorem p46882 : (c8831 a b) * TCGen.eval a b TCGen.b = (c8528 a b) := tc_inv a b (p46881 a b)
theorem p46883 : (c8831 a b) * TCGen.eval a b TCGen.a = (c8832 a b) := rfl
theorem p46885 : (c8832 a b) * TCGen.eval a b TCGen.b = (c8833 a b) := rfl
theorem p46886 : (c8833 a b) * TCGen.eval a b TCGen.B = (c8832 a b) := tc_inv a b (p46885 a b)
theorem p46887 : (c8833 a b) * TCGen.eval a b TCGen.a = (c8834 a b) := rfl
theorem p46888 : (c8834 a b) * TCGen.eval a b TCGen.A = (c8833 a b) := tc_inv a b (p46887 a b)
theorem p46889 : (c8834 a b) * TCGen.eval a b TCGen.B = (c8835 a b) := rfl
theorem p46890 : (c8835 a b) * TCGen.eval a b TCGen.b = (c8834 a b) := tc_inv a b (p46889 a b)
theorem p46891 : (c8835 a b) * TCGen.eval a b TCGen.a = (c8836 a b) := rfl
theorem p46892 : (c8836 a b) * TCGen.eval a b TCGen.A = (c8835 a b) := tc_inv a b (p46891 a b)
theorem p46893 : (c8836 a b) * TCGen.eval a b TCGen.b = (c8837 a b) := rfl
theorem p46894 : (c8837 a b) * TCGen.eval a b TCGen.B = (c8836 a b) := tc_inv a b (p46893 a b)
theorem p46895 : (c8837 a b) * TCGen.eval a b TCGen.a = (c8838 a b) := rfl
theorem p46896 : (c8838 a b) * TCGen.eval a b TCGen.A = (c8837 a b) := tc_inv a b (p46895 a b)
theorem p46897 : (c8838 a b) * TCGen.eval a b TCGen.B = (c8839 a b) := rfl
theorem p46898 : (c8839 a b) * TCGen.eval a b TCGen.b = (c8838 a b) := tc_inv a b (p46897 a b)
theorem p46899 : (c8839 a b) * TCGen.eval a b TCGen.a = (c8802 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p46514 a b)) (p46766 a b)) (p46756 a b)) (p46881 a b)) (p46883 a b)) (p46885 a b)) (p46887 a b)) (p46889 a b)) (p46891 a b)) (p46893 a b)) (p46895 a b)) (p46897 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p42932 a b)) (p46520 a b)) (p46590 a b)) rfl
theorem p46900 : (c8802 a b) * TCGen.eval a b TCGen.A = (c8839 a b) := tc_inv a b (p46899 a b)
theorem p46901 : (c6194 a b) * TCGen.eval a b TCGen.b = (c8840 a b) := rfl
theorem p46902 : (c8840 a b) * TCGen.eval a b TCGen.B = (c6194 a b) := tc_inv a b (p46901 a b)
theorem p46903 : (c8840 a b) * TCGen.eval a b TCGen.a = (c8841 a b) := rfl
theorem p46904 : (c8841 a b) * TCGen.eval a b TCGen.A = (c8840 a b) := tc_inv a b (p46903 a b)
theorem p46905 : (c8841 a b) * TCGen.eval a b TCGen.b = (c8842 a b) := rfl
theorem p46906 : (c8842 a b) * TCGen.eval a b TCGen.B = (c8841 a b) := tc_inv a b (p46905 a b)
theorem p46907 : (c8842 a b) * TCGen.eval a b TCGen.A = (c8843 a b) := rfl
theorem p46908 : (c8843 a b) * TCGen.eval a b TCGen.a = (c8842 a b) := tc_inv a b (p46907 a b)
theorem p46909 : (c8843 a b) * TCGen.eval a b TCGen.b = (c8844 a b) := rfl
theorem p46910 : (c8844 a b) * TCGen.eval a b TCGen.B = (c8843 a b) := tc_inv a b (p46909 a b)
theorem p46911 : (c8844 a b) * TCGen.eval a b TCGen.a = (c2320 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p46514 a b)) (p46766 a b)) (p40987 a b)) (p40272 a b)) (p40260 a b)) (p40262 a b)) (p41228 a b)) (p46901 a b)) (p46903 a b)) (p46905 a b)) (p46907 a b)) (p46909 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p1232 a b)) (p1234 a b)) (p7341 a b)) rfl
theorem p46912 : (c2320 a b) * TCGen.eval a b TCGen.A = (c8844 a b) := tc_inv a b (p46911 a b)
theorem p46913 : (c3685 a b) * TCGen.eval a b TCGen.b = (c7371 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p46514 a b)) (p46766 a b)) (p40987 a b)) (p40301 a b)) (p13014 a b)) (p13016 a b)) (p30081 a b)) (p12233 a b)) (p12231 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p42932 a b)) (p1661 a b)) (p11660 a b)) (p11676 a b)) (p11678 a b)) (p32505 a b)) rfl
theorem p46914 : (c7371 a b) * TCGen.eval a b TCGen.B = (c3685 a b) := tc_inv a b (p46913 a b)
theorem p46915 : (c8782 a b) * TCGen.eval a b TCGen.b = (c8845 a b) := rfl
theorem p46916 : (c8845 a b) * TCGen.eval a b TCGen.B = (c8782 a b) := tc_inv a b (p46915 a b)
theorem p46917 : (c8845 a b) * TCGen.eval a b TCGen.b = (c8846 a b) := rfl
theorem p46919 : (c8846 a b) * TCGen.eval a b TCGen.b = (c8847 a b) := rfl
theorem p46920 : (c8847 a b) * TCGen.eval a b TCGen.B = (c8846 a b) := tc_inv a b (p46919 a b)
theorem p46921 : (c8847 a b) * TCGen.eval a b TCGen.a = (c8848 a b) := rfl
theorem p46922 : (c8848 a b) * TCGen.eval a b TCGen.A = (c8847 a b) := tc_inv a b (p46921 a b)
theorem p46923 : (c8848 a b) * TCGen.eval a b TCGen.b = (c8849 a b) := rfl
theorem p46924 : (c8849 a b) * TCGen.eval a b TCGen.B = (c8848 a b) := tc_inv a b (p46923 a b)
theorem p46925 : (c8849 a b) * TCGen.eval a b TCGen.b = (c8802 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p46514 a b)) (p46766 a b)) (p40988 a b)) (p46777 a b)) (p46524 a b)) (p46915 a b)) (p46917 a b)) (p46919 a b)) (p46921 a b)) (p46923 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p1232 a b)) (p43003 a b)) (p1659 a b)) (p46520 a b)) (p46590 a b)) rfl
theorem p46926 : (c8802 a b) * TCGen.eval a b TCGen.B = (c8849 a b) := tc_inv a b (p46925 a b)
theorem p46927 : (c8831 a b) * TCGen.eval a b TCGen.B = (c8850 a b) := rfl
theorem p46928 : (c8850 a b) * TCGen.eval a b TCGen.b = (c8831 a b) := tc_inv a b (p46927 a b)
theorem p46929 : (c8850 a b) * TCGen.eval a b TCGen.B = (c8851 a b) := rfl
theorem p46930 : (c8851 a b) * TCGen.eval a b TCGen.b = (c8850 a b) := tc_inv a b (p46929 a b)
theorem p46931 : (c8851 a b) * TCGen.eval a b TCGen.a = (c8852 a b) := rfl
theorem p46932 : (c8852 a b) * TCGen.eval a b TCGen.A = (c8851 a b) := tc_inv a b (p46931 a b)
theorem p46933 : (c8852 a b) * TCGen.eval a b TCGen.B = (c8853 a b) := rfl
theorem p46934 : (c8853 a b) * TCGen.eval a b TCGen.b = (c8852 a b) := tc_inv a b (p46933 a b)
theorem p46935 : (c8853 a b) * TCGen.eval a b TCGen.B = (c8780 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p46514 a b)) (p12808 a b)) (p46778 a b)) (p40989 a b)) (p46756 a b)) (p46881 a b)) (p46927 a b)) (p46929 a b)) (p46931 a b)) (p46933 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c450 a b)) (p42932 a b)) (p1660 a b)) (p43004 a b)) (p46504 a b)) (p46502 a b)) rfl
theorem p46936 : (c8780 a b) * TCGen.eval a b TCGen.b = (c8853 a b) := tc_inv a b (p46935 a b)
theorem p46937 : (c8792 a b) * TCGen.eval a b TCGen.a = (c8854 a b) := rfl
theorem p46938 : (c8854 a b) * TCGen.eval a b TCGen.A = (c8792 a b) := tc_inv a b (p46937 a b)
theorem p46940 : (c8797 a b) * TCGen.eval a b TCGen.B = (c8855 a b) := rfl
theorem p46941 : (c8855 a b) * TCGen.eval a b TCGen.b = (c8797 a b) := tc_inv a b (p46940 a b)
theorem p46943 : (c8792 a b) * TCGen.eval a b TCGen.B = (c8856 a b) := rfl
theorem p46944 : (c8856 a b) * TCGen.eval a b TCGen.b = (c8792 a b) := tc_inv a b (p46943 a b)
theorem p46946 : (c8527 a b) * TCGen.eval a b TCGen.b = (c8857 a b) := rfl
theorem p46947 : (c8857 a b) * TCGen.eval a b TCGen.B = (c8527 a b) := tc_inv a b (p46946 a b)
theorem p46949 : (c1570 a b) * TCGen.eval a b TCGen.b = (c8858 a b) := rfl
theorem p46950 : (c8858 a b) * TCGen.eval a b TCGen.B = (c1570 a b) := tc_inv a b (p46949 a b)
theorem p46952 : (c8811 a b) * TCGen.eval a b TCGen.a = (c8781 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1234 a b)) (p46623 a b)) (path_step a b (path_nil a b (c451 a b)) (p46504 a b)) rfl
theorem p46953 : (c8811 a b) = (c8794 a b) := tc_col_i a b (p46952 a b) (p46563 a b) rfl
theorem p46954 : (c8794 a b) = (c8811 a b) := tc_sym (p46953 a b)
theorem p46955 : (c8811 a b) = (c8794 a b) := tc_sym (p46954 a b)
theorem p46956 : (c8794 a b) = (c8811 a b) := tc_sym (p46955 a b)
theorem p46957 : (c8825 a b) = (c452 a b) := tc_col a b (p46956 a b) (p46738 a b) (p46624 a b)
theorem p46958 : (c452 a b) = (c8825 a b) := tc_sym (p46957 a b)
theorem p46959 : (c8825 a b) = (c452 a b) := tc_sym (p46958 a b)
theorem p46960 : (c452 a b) = (c8825 a b) := tc_sym (p46959 a b)
theorem p46961 : (c452 a b) * TCGen.eval a b TCGen.a = (c8794 a b) := tc_cong a b (p46960 a b) (p46737 a b) rfl
theorem p46962 : (c8794 a b) * TCGen.eval a b TCGen.A = (c452 a b) := tc_inv a b (p46961 a b)
theorem p46963 : (c452 a b) = (c8825 a b) := tc_sym (p46959 a b)
theorem p46964 : (c2320 a b) = (c8824 a b) := tc_col a b (p46963 a b) (p7341 a b) (p46736 a b)
theorem p46965 : (c8824 a b) = (c2320 a b) := tc_sym (p46964 a b)
theorem p46966 : (c2320 a b) = (c8824 a b) := tc_sym (p46965 a b)
theorem p46967 : (c8844 a b) = (c8823 a b) := tc_col a b (p46966 a b) (p46912 a b) (p46734 a b)
theorem p46968 : (c8823 a b) = (c8844 a b) := tc_sym (p46967 a b)
theorem p46969 : (c8844 a b) = (c8823 a b) := tc_sym (p46968 a b)
theorem p46970 : (c8823 a b) = (c8844 a b) := tc_sym (p46969 a b)
theorem p46971 : (c8823 a b) * TCGen.eval a b TCGen.a = (c2320 a b) := tc_cong a b (p46970 a b) (p46911 a b) rfl
theorem p46972 : (c2320 a b) * TCGen.eval a b TCGen.A = (c8823 a b) := tc_inv a b (p46971 a b)
theorem p46973 : (c8823 a b) = (c8844 a b) := tc_sym (p46969 a b)
theorem p46974 : (c8823 a b) * TCGen.eval a b TCGen.B = (c8843 a b) := tc_cong a b (p46973 a b) (p46910 a b) rfl
theorem p46976 : (c8794 a b) * TCGen.eval a b TCGen.b = (c8859 a b) := rfl
theorem p46978 : (c8859 a b) * TCGen.eval a b TCGen.a = (c8860 a b) := rfl
theorem p46980 : (c8860 a b) * TCGen.eval a b TCGen.a = (c8861 a b) := rfl
theorem p46981 : (c8861 a b) * TCGen.eval a b TCGen.A = (c8860 a b) := tc_inv a b (p46980 a b)
theorem p46982 : (c8861 a b) * TCGen.eval a b TCGen.b = (c8862 a b) := rfl
theorem p46983 : (c8862 a b) * TCGen.eval a b TCGen.B = (c8861 a b) := tc_inv a b (p46982 a b)
theorem p46984 : (c8862 a b) * TCGen.eval a b TCGen.a = (c8863 a b) := rfl
theorem p46985 : (c8863 a b) * TCGen.eval a b TCGen.A = (c8862 a b) := tc_inv a b (p46984 a b)
theorem p46986 : (c8863 a b) * TCGen.eval a b TCGen.a = (c1614 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1234 a b)) (p46961 a b)) (p46976 a b)) (p46978 a b)) (p46980 a b)) (p46982 a b)) (p46984 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p43003 a b)) (p1658 a b)) (p46809 a b)) (p5006 a b)) rfl
theorem p46987 : (c1614 a b) * TCGen.eval a b TCGen.A = (c8863 a b) := tc_inv a b (p46986 a b)
theorem p46988 : (c8814 a b) * TCGen.eval a b TCGen.a = (c8436 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1234 a b)) (p46961 a b)) (p46633 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1233 a b)) (p1231 a b)) (p46169 a b)) (p46174 a b)) (p44457 a b)) (p42967 a b)) (p43533 a b)) (p43531 a b)) rfl
theorem p46990 : (c2228 a b) * TCGen.eval a b TCGen.b = (c8864 a b) := rfl
theorem p46991 : (c8864 a b) * TCGen.eval a b TCGen.B = (c2228 a b) := tc_inv a b (p46990 a b)
theorem p46992 : (c8864 a b) * TCGen.eval a b TCGen.b = (c8865 a b) := rfl
theorem p46993 : (c8865 a b) * TCGen.eval a b TCGen.B = (c8864 a b) := tc_inv a b (p46992 a b)
theorem p46994 : (c8865 a b) * TCGen.eval a b TCGen.a = (c8849 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1234 a b)) (p1236 a b)) (p7117 a b)) (p7065 a b)) (p46990 a b)) (p46992 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p43003 a b)) (p1659 a b)) (p46520 a b)) (p46590 a b)) (p46926 a b)) rfl
theorem p46996 : (c2229 a b) * TCGen.eval a b TCGen.B = (c8866 a b) := rfl
theorem p46997 : (c8866 a b) * TCGen.eval a b TCGen.b = (c2229 a b) := tc_inv a b (p46996 a b)
theorem p46998 : (c8866 a b) * TCGen.eval a b TCGen.a = (c8858 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1234 a b)) (p7341 a b)) (p7339 a b)) (p7065 a b)) (p7067 a b)) (p46996 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1233 a b)) (p42932 a b)) (p46520 a b)) (p4781 a b)) (p46949 a b)) rfl
theorem p47000 : (c8779 a b) * TCGen.eval a b TCGen.a = (c8867 a b) := rfl
theorem p47002 : (c8867 a b) * TCGen.eval a b TCGen.a = (c8868 a b) := rfl
theorem p47004 : (c8868 a b) * TCGen.eval a b TCGen.b = (c996 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1234 a b)) (p46961 a b)) (p46564 a b)) (p46502 a b)) (p46500 a b)) (p47000 a b)) (p47002 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p43003 a b)) (p1658 a b)) (p46809 a b)) (p5005 a b)) (p5003 a b)) (p5001 a b)) (p32339 a b)) (p2982 a b)) rfl
theorem p47006 : (c8854 a b) * TCGen.eval a b TCGen.a = (c8526 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1234 a b)) (p46961 a b)) (p46564 a b)) (p46566 a b)) (p46937 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1233 a b)) (p1231 a b)) (p46169 a b)) (p12810 a b)) (p46766 a b)) (p40987 a b)) (p40289 a b)) (p46780 a b)) (p44262 a b)) (p44260 a b)) rfl
theorem p47007 : (c8526 a b) * TCGen.eval a b TCGen.A = (c8854 a b) := tc_inv a b (p47006 a b)
theorem p47008 : (c8859 a b) * TCGen.eval a b TCGen.A = (c8869 a b) := rfl
theorem p47009 : (c8869 a b) * TCGen.eval a b TCGen.a = (c8859 a b) := tc_inv a b (p47008 a b)
theorem p47010 : (c8860 a b) * TCGen.eval a b TCGen.b = (c8870 a b) := rfl
theorem p47011 : (c8870 a b) * TCGen.eval a b TCGen.B = (c8860 a b) := tc_inv a b (p47010 a b)
theorem p47012 : (c8870 a b) * TCGen.eval a b TCGen.A = (c8871 a b) := rfl
theorem p47013 : (c8871 a b) * TCGen.eval a b TCGen.a = (c8870 a b) := tc_inv a b (p47012 a b)
theorem p47014 : (c8870 a b) * TCGen.eval a b TCGen.a = (c8843 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1234 a b)) (p46961 a b)) (p46976 a b)) (p47008 a b)) (p47009 a b)) (p46978 a b)) (p47010 a b)) (p47012 a b)) (p47013 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1234 a b)) (p7341 a b)) (p46972 a b)) (p46732 a b)) (p46731 a b)) (p46974 a b)) rfl
theorem p47015 : (c8843 a b) * TCGen.eval a b TCGen.A = (c8870 a b) := tc_inv a b (p47014 a b)
theorem p47016 : (c8859 a b) * TCGen.eval a b TCGen.b = (c8872 a b) := rfl
theorem p47017 : (c8872 a b) * TCGen.eval a b TCGen.B = (c8859 a b) := tc_inv a b (p47016 a b)
theorem p47018 : (c8872 a b) * TCGen.eval a b TCGen.a = (c8873 a b) := rfl
theorem p47019 : (c8873 a b) * TCGen.eval a b TCGen.A = (c8872 a b) := tc_inv a b (p47018 a b)
theorem p47020 : (c8873 a b) * TCGen.eval a b TCGen.a = (c8874 a b) := rfl
theorem p47022 : (c8874 a b) * TCGen.eval a b TCGen.b = (c8875 a b) := rfl
theorem p47024 : (c8875 a b) * TCGen.eval a b TCGen.b = (c8876 a b) := rfl
theorem p47026 : (c8876 a b) * TCGen.eval a b TCGen.a = (c8200 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1234 a b)) (p46961 a b)) (p46976 a b)) (p47016 a b)) (p47018 a b)) (p47020 a b)) (p47022 a b)) (p47024 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p43003 a b)) (p1659 a b)) (p46520 a b)) (p4780 a b)) (p39037 a b)) (p32240 a b)) (p41943 a b)) rfl
theorem p47027 : (c8200 a b) * TCGen.eval a b TCGen.A = (c8876 a b) := tc_inv a b (p47026 a b)
theorem p47028 : (c8435 a b) * TCGen.eval a b TCGen.a = (c8877 a b) := rfl
theorem p47029 : (c8877 a b) * TCGen.eval a b TCGen.A = (c8435 a b) := tc_inv a b (p47028 a b)
theorem p47030 : (c8877 a b) * TCGen.eval a b TCGen.B = (c8878 a b) := rfl
theorem p47031 : (c8878 a b) * TCGen.eval a b TCGen.b = (c8877 a b) := tc_inv a b (p47030 a b)
theorem p47032 : (c8878 a b) * TCGen.eval a b TCGen.A = (c8879 a b) := rfl
theorem p47033 : (c8879 a b) * TCGen.eval a b TCGen.a = (c8878 a b) := tc_inv a b (p47032 a b)
theorem p47034 : (c8879 a b) * TCGen.eval a b TCGen.a = (c2245 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1234 a b)) (p46961 a b)) (p46633 a b)) (p46631 a b)) (p46630 a b)) (p46988 a b)) (p43529 a b)) (p43527 a b)) (p43526 a b)) (p47028 a b)) (p47030 a b)) (p47032 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1234 a b)) (p1236 a b)) (p7114 a b)) rfl
theorem p47035 : (c8878 a b) = (c2245 a b) := tc_col a b rfl (p47033 a b) (p47034 a b)
theorem p47036 : (c2245 a b) = (c8878 a b) := tc_sym (p47035 a b)
theorem p47037 : (c8878 a b) = (c2245 a b) := tc_sym (p47036 a b)
theorem p47038 : (c2245 a b) = (c8878 a b) := tc_sym (p47037 a b)
theorem p47039 : (c2245 a b) * TCGen.eval a b TCGen.A = (c8879 a b) := tc_cong a b (p47038 a b) (p47032 a b) rfl
theorem p47040 : (c8879 a b) * TCGen.eval a b TCGen.a = (c2245 a b) := tc_inv a b (p47039 a b)
theorem p47041 : (c2245 a b) = (c8878 a b) := tc_sym (p47037 a b)
theorem p47042 : (c2245 a b) * TCGen.eval a b TCGen.b = (c8877 a b) := tc_cong a b (p47041 a b) (p47031 a b) rfl
theorem p47043 : (c8877 a b) * TCGen.eval a b TCGen.B = (c2245 a b) := tc_inv a b (p47042 a b)
theorem p47044 : (c8814 a b) * TCGen.eval a b TCGen.B = (c8880 a b) := rfl
theorem p47045 : (c8880 a b) * TCGen.eval a b TCGen.b = (c8814 a b) := tc_inv a b (p47044 a b)
theorem p47046 : (c8880 a b) * TCGen.eval a b TCGen.a = (c8881 a b) := rfl
theorem p47048 : (c8881 a b) * TCGen.eval a b TCGen.a = (c8882 a b) := rfl
theorem p47050 : (c8882 a b) * TCGen.eval a b TCGen.B = (c8883 a b) := rfl
theorem p47052 : (c8883 a b) * TCGen.eval a b TCGen.B = (c8876 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1234 a b)) (p46961 a b)) (p46633 a b)) (p47044 a b)) (p47046 a b)) (p47048 a b)) (p47050 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1233 a b)) (p42932 a b)) (p46520 a b)) (p4780 a b)) (p4778 a b)) (p39028 a b)) (p41943 a b)) (p47027 a b)) rfl
theorem p47053 : (c8876 a b) * TCGen.eval a b TCGen.b = (c8883 a b) := tc_inv a b (p47052 a b)
theorem p47054 : (c8877 a b) * TCGen.eval a b TCGen.a = (c3690 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1234 a b)) (p1236 a b)) (p7114 a b)) (p47042 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p43003 a b)) (p46534 a b)) (p5003 a b)) (p5001 a b)) (p11605 a b)) (p13127 a b)) (p17775 a b)) (p12370 a b)) (p36217 a b)) (p12245 a b)) (p12243 a b)) rfl
theorem p47055 : (c8877 a b) = (c3689 a b) := tc_col_i a b (p47054 a b) (p12241 a b) rfl
theorem p47056 : (c3689 a b) = (c8877 a b) := tc_sym (p47055 a b)
theorem p47057 : (c8877 a b) = (c3689 a b) := tc_sym (p47056 a b)
theorem p47058 : (c3689 a b) = (c8877 a b) := tc_sym (p47057 a b)
theorem p47059 : (c3689 a b) * TCGen.eval a b TCGen.A = (c8435 a b) := tc_cong a b (p47058 a b) (p47029 a b) rfl
theorem p47060 : (c8435 a b) * TCGen.eval a b TCGen.a = (c3689 a b) := tc_inv a b (p47059 a b)
theorem p47061 : (c3689 a b) = (c8877 a b) := tc_sym (p47057 a b)
theorem p47062 : (c3689 a b) * TCGen.eval a b TCGen.B = (c2245 a b) := tc_cong a b (p47061 a b) (p47043 a b) rfl
theorem p47063 : (c2245 a b) * TCGen.eval a b TCGen.b = (c3689 a b) := tc_inv a b (p47062 a b)
theorem p47064 : (c2245 a b) * TCGen.eval a b TCGen.B = (c8884 a b) := rfl
theorem p47065 : (c8884 a b) * TCGen.eval a b TCGen.b = (c2245 a b) := tc_inv a b (p47064 a b)
theorem p47066 : (c8884 a b) * TCGen.eval a b TCGen.a = (c8885 a b) := rfl
theorem p47068 : (c8885 a b) * TCGen.eval a b TCGen.b = (c8886 a b) := rfl
theorem p47070 : (c8886 a b) * TCGen.eval a b TCGen.A = (c5166 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1234 a b)) (p1236 a b)) (p7114 a b)) (p47064 a b)) (p47066 a b)) (p47068 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c451 a b)) (p1233 a b)) (p46514 a b)) (p12808 a b)) (p22363 a b)) (p22418 a b)) (p44427 a b)) (p44452 a b)) (p13912 a b)) (p44463 a b)) rfl
theorem p47072 : (c8867 a b) * TCGen.eval a b TCGen.b = (c8887 a b) := rfl
theorem p47073 : (c8887 a b) * TCGen.eval a b TCGen.B = (c8867 a b) := tc_inv a b (p47072 a b)
theorem p47074 : (c8887 a b) * TCGen.eval a b TCGen.a = (c8888 a b) := rfl
theorem p47075 : (c8888 a b) * TCGen.eval a b TCGen.A = (c8887 a b) := tc_inv a b (p47074 a b)
theorem p47076 : (c8888 a b) * TCGen.eval a b TCGen.a = (c8889 a b) := rfl
theorem p47077 : (c8889 a b) * TCGen.eval a b TCGen.A = (c8888 a b) := tc_inv a b (p47076 a b)
theorem p47078 : (c8889 a b) * TCGen.eval a b TCGen.b = (c8822 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p46961 a b)) (p46564 a b)) (p46502 a b)) (p46500 a b)) (p47000 a b)) (p47072 a b)) (p47074 a b)) (p47076 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p7341 a b)) (p46972 a b)) (p46732 a b)) rfl
theorem p47079 : (c8822 a b) * TCGen.eval a b TCGen.B = (c8889 a b) := tc_inv a b (p47078 a b)
theorem p47080 : (c8525 a b) * TCGen.eval a b TCGen.a = (c8890 a b) := rfl
theorem p47081 : (c8890 a b) * TCGen.eval a b TCGen.A = (c8525 a b) := tc_inv a b (p47080 a b)
theorem p47082 : (c8890 a b) * TCGen.eval a b TCGen.a = (c8891 a b) := rfl
theorem p47083 : (c8891 a b) * TCGen.eval a b TCGen.A = (c8890 a b) := tc_inv a b (p47082 a b)
theorem p47084 : (c8891 a b) * TCGen.eval a b TCGen.B = (c8879 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p46961 a b)) (p46564 a b)) (p46566 a b)) (p46937 a b)) (p47006 a b)) (p44258 a b)) (p47080 a b)) (p47082 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p1236 a b)) (p7114 a b)) (p47039 a b)) rfl
theorem p47085 : (c8879 a b) * TCGen.eval a b TCGen.b = (c8891 a b) := tc_inv a b (p47084 a b)
theorem p47086 : (c8872 a b) * TCGen.eval a b TCGen.A = (c8892 a b) := rfl
theorem p47087 : (c8892 a b) * TCGen.eval a b TCGen.a = (c8872 a b) := tc_inv a b (p47086 a b)
theorem p47088 : (c8892 a b) * TCGen.eval a b TCGen.a = (c8880 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p46961 a b)) (p46976 a b)) (p47008 a b)) (p47009 a b)) (p47016 a b)) (p47086 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p46961 a b)) (p46633 a b)) (p46631 a b)) (p46630 a b)) (p47044 a b)) rfl
theorem p47089 : (c8872 a b) = (c8880 a b) := tc_col a b rfl (p47087 a b) (p47088 a b)
theorem p47090 : (c8880 a b) = (c8872 a b) := tc_sym (p47089 a b)
theorem p47091 : (c8872 a b) = (c8880 a b) := tc_sym (p47090 a b)
theorem p47092 : (c8873 a b) = (c8881 a b) := tc_col a b (p47091 a b) (p47018 a b) (p47046 a b)
theorem p47093 : (c8881 a b) = (c8873 a b) := tc_sym (p47092 a b)
theorem p47094 : (c8872 a b) = (c8880 a b) := tc_sym (p47090 a b)
theorem p47095 : (c8872 a b) * TCGen.eval a b TCGen.b = (c8814 a b) := tc_cong a b (p47094 a b) (p47045 a b) rfl
theorem p47097 : (c8873 a b) = (c8881 a b) := tc_sym (p47093 a b)
theorem p47098 : (c8874 a b) = (c8882 a b) := tc_col a b (p47097 a b) (p47020 a b) (p47048 a b)
theorem p47099 : (c8882 a b) = (c8874 a b) := tc_sym (p47098 a b)
theorem p47100 : (c8874 a b) = (c8882 a b) := tc_sym (p47099 a b)
theorem p47101 : (c8874 a b) * TCGen.eval a b TCGen.B = (c8883 a b) := tc_cong a b (p47100 a b) (p47050 a b) rfl
theorem p47103 : (c8873 a b) * TCGen.eval a b TCGen.b = (c1099 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p46961 a b)) (p46976 a b)) (p47016 a b)) (p47018 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p7341 a b)) (p7339 a b)) (p7064 a b)) (p7204 a b)) (p6485 a b)) (p7021 a b)) (p41190 a b)) rfl
theorem p47104 : (c8873 a b) = (c5455 a b) := tc_col_i a b (p47103 a b) (p21173 a b) rfl
theorem p47105 : (c5455 a b) = (c8873 a b) := tc_sym (p47104 a b)
theorem p47106 : (c8873 a b) = (c5455 a b) := tc_sym (p47105 a b)
theorem p47107 : (c5455 a b) = (c8873 a b) := tc_sym (p47106 a b)
theorem p47108 : (c8244 a b) = (c8874 a b) := tc_col a b (p47107 a b) (p42240 a b) (p47020 a b)
theorem p47109 : (c8874 a b) = (c8244 a b) := tc_sym (p47108 a b)
theorem p47110 : (c5455 a b) = (c8873 a b) := tc_sym (p47106 a b)
theorem p47111 : (c8227 a b) = (c8872 a b) := tc_col a b (p47110 a b) (p42051 a b) (p47019 a b)
theorem p47112 : (c8872 a b) = (c8227 a b) := tc_sym (p47111 a b)
theorem p47113 : (c8244 a b) = (c8874 a b) := tc_sym (p47109 a b)
theorem p47114 : (c7663 a b) = (c8875 a b) := tc_col a b (p47113 a b) (p42242 a b) (p47022 a b)
theorem p47115 : (c8875 a b) = (c7663 a b) := tc_sym (p47114 a b)
theorem p47116 : (c8244 a b) = (c8874 a b) := tc_sym (p47109 a b)
theorem p47117 : (c8244 a b) * TCGen.eval a b TCGen.B = (c8883 a b) := tc_cong a b (p47116 a b) (p47101 a b) rfl
theorem p47118 : (c8883 a b) * TCGen.eval a b TCGen.b = (c8244 a b) := tc_inv a b (p47117 a b)
theorem p47119 : (c8227 a b) = (c8872 a b) := tc_sym (p47112 a b)
theorem p47120 : (c8227 a b) * TCGen.eval a b TCGen.A = (c8892 a b) := tc_cong a b (p47119 a b) (p47086 a b) rfl
theorem p47121 : (c8892 a b) * TCGen.eval a b TCGen.a = (c8227 a b) := tc_inv a b (p47120 a b)
theorem p47122 : (c8227 a b) = (c8872 a b) := tc_sym (p47112 a b)
theorem p47123 : (c8226 a b) = (c8814 a b) := tc_col a b (p47122 a b) (p42049 a b) (p47095 a b)
theorem p47124 : (c8814 a b) = (c8226 a b) := tc_sym (p47123 a b)
theorem p47125 : (c8227 a b) = (c8872 a b) := tc_sym (p47112 a b)
theorem p47126 : (c8227 a b) * TCGen.eval a b TCGen.B = (c8859 a b) := tc_cong a b (p47125 a b) (p47017 a b) rfl
theorem p47127 : (c8859 a b) * TCGen.eval a b TCGen.b = (c8227 a b) := tc_inv a b (p47126 a b)
theorem p47128 : (c7663 a b) = (c8875 a b) := tc_sym (p47115 a b)
theorem p47129 : (c7355 a b) = (c8876 a b) := tc_col a b (p47128 a b) (p38762 a b) (p47024 a b)
theorem p47130 : (c8876 a b) = (c7355 a b) := tc_sym (p47129 a b)
theorem p47131 : (c8226 a b) = (c8814 a b) := tc_sym (p47124 a b)
theorem p47132 : (c8226 a b) * TCGen.eval a b TCGen.a = (c8436 a b) := tc_cong a b (p47131 a b) (p46988 a b) rfl
theorem p47133 : (c8436 a b) * TCGen.eval a b TCGen.A = (c8226 a b) := tc_inv a b (p47132 a b)
theorem p47134 : (c8226 a b) = (c8814 a b) := tc_sym (p47124 a b)
theorem p47135 : (c8225 a b) = (c8813 a b) := tc_col a b (p47134 a b) (p42047 a b) (p46631 a b)
theorem p47136 : (c8813 a b) = (c8225 a b) := tc_sym (p47135 a b)
theorem p47137 : (c8226 a b) = (c8814 a b) := tc_sym (p47124 a b)
theorem p47138 : (c8226 a b) * TCGen.eval a b TCGen.b = (c8794 a b) := tc_cong a b (p47137 a b) (p46632 a b) rfl
theorem p47139 : (c8794 a b) * TCGen.eval a b TCGen.B = (c8226 a b) := tc_inv a b (p47138 a b)
theorem p47140 : (c7355 a b) = (c8876 a b) := tc_sym (p47130 a b)
theorem p47141 : (c8276 a b) = (c8200 a b) := tc_col a b (p47140 a b) (p42364 a b) (p47026 a b)
theorem p47142 : (c8200 a b) = (c8276 a b) := tc_sym (p47141 a b)
theorem p47143 : (c8276 a b) = (c8200 a b) := tc_sym (p47142 a b)
theorem p47144 : (c7355 a b) = (c8876 a b) := tc_sym (p47130 a b)
theorem p47145 : (c7356 a b) = (c8883 a b) := tc_col a b (p47144 a b) (p32210 a b) (p47053 a b)
theorem p47146 : (c8883 a b) = (c7356 a b) := tc_sym (p47145 a b)
theorem p47147 : (c8225 a b) = (c8813 a b) := tc_sym (p47136 a b)
theorem p47148 : (c8225 a b) * TCGen.eval a b TCGen.A = (c8437 a b) := tc_cong a b (p47147 a b) (p46629 a b) rfl
theorem p47149 : (c8437 a b) * TCGen.eval a b TCGen.a = (c8225 a b) := tc_inv a b (p47148 a b)
theorem p47150 : (c8200 a b) = (c8276 a b) := tc_sym (p47143 a b)
theorem p47151 : (c8200 a b) * TCGen.eval a b TCGen.A = (c7355 a b) := tc_cong a b (p47150 a b) (p42363 a b) rfl
theorem p47152 : (c7355 a b) * TCGen.eval a b TCGen.a = (c8200 a b) := tc_inv a b (p47151 a b)
theorem p47153 : (c8200 a b) = (c8276 a b) := tc_sym (p47143 a b)
theorem p47154 : (c8203 a b) = (c8313 a b) := tc_col a b (p47153 a b) (p41961 a b) (p44433 a b)
theorem p47155 : (c8313 a b) = (c8203 a b) := tc_sym (p47154 a b)
theorem p47156 : (c8200 a b) = (c8276 a b) := tc_sym (p47143 a b)
theorem p47157 : (c8199 a b) = (c5578 a b) := tc_col a b (p47156 a b) (p41941 a b) (p42362 a b)
theorem p47158 : (c5578 a b) = (c8199 a b) := tc_sym (p47157 a b)
theorem p47159 : (c8199 a b) = (c5578 a b) := tc_sym (p47158 a b)
theorem p47160 : (c7356 a b) = (c8883 a b) := tc_sym (p47146 a b)
theorem p47161 : (c7356 a b) * TCGen.eval a b TCGen.b = (c8244 a b) := tc_cong a b (p47160 a b) (p47118 a b) rfl
theorem p47162 : (c8244 a b) * TCGen.eval a b TCGen.B = (c7356 a b) := tc_inv a b (p47161 a b)
theorem p47163 : (c8203 a b) = (c8313 a b) := tc_sym (p47155 a b)
theorem p47164 : (c8203 a b) * TCGen.eval a b TCGen.a = (c8643 a b) := tc_cong a b (p47163 a b) (p45716 a b) rfl
theorem p47165 : (c8643 a b) * TCGen.eval a b TCGen.A = (c8203 a b) := tc_inv a b (p47164 a b)
theorem p47166 : (c8203 a b) = (c8313 a b) := tc_sym (p47155 a b)
theorem p47167 : (c8203 a b) * TCGen.eval a b TCGen.A = (c8314 a b) := tc_cong a b (p47166 a b) (p42495 a b) rfl
theorem p47168 : (c8314 a b) * TCGen.eval a b TCGen.a = (c8203 a b) := tc_inv a b (p47167 a b)
theorem p47169 : (c5578 a b) = (c8199 a b) := tc_sym (p47159 a b)
theorem p47170 : (c5578 a b) * TCGen.eval a b TCGen.b = (c8200 a b) := tc_cong a b (p47169 a b) (p41940 a b) rfl
theorem p47172 : (c5578 a b) = (c8199 a b) := tc_sym (p47159 a b)
theorem p47173 : (c5578 a b) * TCGen.eval a b TCGen.B = (c8198 a b) := tc_cong a b (p47172 a b) (p41939 a b) rfl
theorem p47175 : (c8232 a b) * TCGen.eval a b TCGen.a = (c2049 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p46961 a b)) (p47139 a b)) (p42048 a b)) (p42050 a b)) (p21171 a b)) (p42122 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p1236 a b)) (p7117 a b)) (p7064 a b)) (p6497 a b)) (p6482 a b)) rfl
theorem p47176 : (c8232 a b) = (c2164 a b) := tc_col_i a b (p47175 a b) (p7021 a b) rfl
theorem p47177 : (c2164 a b) = (c8232 a b) := tc_sym (p47176 a b)
theorem p47178 : (c8232 a b) = (c2164 a b) := tc_sym (p47177 a b)
theorem p47179 : (c2164 a b) = (c8232 a b) := tc_sym (p47178 a b)
theorem p47180 : (c2163 a b) = (c8231 a b) := tc_col a b (p47179 a b) (p6847 a b) (p42120 a b)
theorem p47181 : (c8231 a b) = (c2163 a b) := tc_sym (p47180 a b)
theorem p47182 : (c2164 a b) = (c8232 a b) := tc_sym (p47178 a b)
theorem p47183 : (c2294 a b) = (c5454 a b) := tc_col a b (p47182 a b) (p7279 a b) (p42121 a b)
theorem p47184 : (c5454 a b) = (c2294 a b) := tc_sym (p47183 a b)
theorem p47185 : (c2163 a b) = (c8231 a b) := tc_sym (p47181 a b)
theorem p47186 : (c8233 a b) = (c8230 a b) := tc_col a b (p47185 a b) (p42123 a b) (p42118 a b)
theorem p47187 : (c8230 a b) = (c8233 a b) := tc_sym (p47186 a b)
theorem p47188 : (c8233 a b) = (c8230 a b) := tc_sym (p47187 a b)
theorem p47189 : (c2294 a b) = (c5454 a b) := tc_sym (p47184 a b)
theorem p47190 : (c2292 a b) = (c5453 a b) := tc_col a b (p47189 a b) (p7277 a b) (p21169 a b)
theorem p47191 : (c5453 a b) = (c2292 a b) := tc_sym (p47190 a b)
theorem p47192 : (c2294 a b) = (c5454 a b) := tc_sym (p47184 a b)
theorem p47193 : (c2294 a b) * TCGen.eval a b TCGen.b = (c5455 a b) := tc_cong a b (p47192 a b) (p21170 a b) rfl
theorem p47194 : (c5455 a b) * TCGen.eval a b TCGen.B = (c2294 a b) := tc_inv a b (p47193 a b)
theorem p47195 : (c8230 a b) = (c8233 a b) := tc_sym (p47188 a b)
theorem p47196 : (c8416 a b) = (c8418 a b) := tc_col a b (p47195 a b) (p43373 a b) (p43379 a b)
theorem p47197 : (c8418 a b) = (c8416 a b) := tc_sym (p47196 a b)
theorem p47198 : (c8230 a b) = (c8233 a b) := tc_sym (p47188 a b)
theorem p47199 : (c8230 a b) * TCGen.eval a b TCGen.b = (c2163 a b) := tc_cong a b (p47198 a b) (p42124 a b) rfl
theorem p47200 : (c2163 a b) * TCGen.eval a b TCGen.B = (c8230 a b) := tc_inv a b (p47199 a b)
theorem p47201 : (c2292 a b) = (c5453 a b) := tc_sym (p47191 a b)
theorem p47202 : (c2292 a b) * TCGen.eval a b TCGen.B = (c5452 a b) := tc_cong a b (p47201 a b) (p21167 a b) rfl
theorem p47203 : (c5452 a b) * TCGen.eval a b TCGen.b = (c2292 a b) := tc_inv a b (p47202 a b)
theorem p47204 : (c8416 a b) = (c8418 a b) := tc_sym (p47197 a b)
theorem p47205 : (c8417 a b) = (c8441 a b) := tc_col a b (p47204 a b) (p43375 a b) (p43545 a b)
theorem p47206 : (c8441 a b) = (c8417 a b) := tc_sym (p47205 a b)
theorem p47207 : (c8416 a b) = (c8418 a b) := tc_sym (p47197 a b)
theorem p47208 : (c8416 a b) * TCGen.eval a b TCGen.B = (c4063 a b) := tc_cong a b (p47207 a b) (p43381 a b) rfl
theorem p47209 : (c4063 a b) * TCGen.eval a b TCGen.b = (c8416 a b) := tc_inv a b (p47208 a b)
theorem p47210 : (c8417 a b) = (c8441 a b) := tc_sym (p47206 a b)
theorem p47211 : (c2535 a b) = (c8440 a b) := tc_col a b (p47210 a b) (p43439 a b) (p43543 a b)
theorem p47212 : (c8440 a b) = (c2535 a b) := tc_sym (p47211 a b)
theorem p47213 : (c2535 a b) = (c8440 a b) := tc_sym (p47212 a b)
theorem p47214 : (c8443 a b) = (c8439 a b) := tc_col a b (p47213 a b) (p43549 a b) (p43541 a b)
theorem p47215 : (c8439 a b) = (c8443 a b) := tc_sym (p47214 a b)
theorem p47216 : (c8443 a b) = (c8439 a b) := tc_sym (p47215 a b)
theorem p47217 : (c8439 a b) = (c8443 a b) := tc_sym (p47216 a b)
theorem p47218 : (c8439 a b) * TCGen.eval a b TCGen.B = (c2535 a b) := tc_cong a b (p47217 a b) (p43550 a b) rfl
theorem p47219 : (c2535 a b) * TCGen.eval a b TCGen.b = (c8439 a b) := tc_inv a b (p47218 a b)
theorem p47220 : (c8335 a b) * TCGen.eval a b TCGen.a = (c8893 a b) := rfl
theorem p47221 : (c8893 a b) * TCGen.eval a b TCGen.A = (c8335 a b) := tc_inv a b (p47220 a b)
theorem p47222 : (c8893 a b) * TCGen.eval a b TCGen.a = (c8894 a b) := rfl
theorem p47223 : (c8894 a b) * TCGen.eval a b TCGen.A = (c8893 a b) := tc_inv a b (p47222 a b)
theorem p47224 : (c8894 a b) * TCGen.eval a b TCGen.B = (c8895 a b) := rfl
theorem p47225 : (c8895 a b) * TCGen.eval a b TCGen.b = (c8894 a b) := tc_inv a b (p47224 a b)
theorem p47226 : (c8895 a b) * TCGen.eval a b TCGen.a = (c8879 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p46961 a b)) (p46564 a b)) (p46503 a b)) (p43003 a b)) (p46534 a b)) (p5004 a b)) (p46808 a b)) (p1656 a b)) (p42751 a b)) (p47220 a b)) (p47222 a b)) (p47224 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p1236 a b)) (p7114 a b)) (p47039 a b)) rfl
theorem p47227 : (c8879 a b) * TCGen.eval a b TCGen.A = (c8895 a b) := tc_inv a b (p47226 a b)
theorem p47228 : (c8780 a b) * TCGen.eval a b TCGen.A = (c8896 a b) := rfl
theorem p47229 : (c8896 a b) * TCGen.eval a b TCGen.a = (c8780 a b) := tc_inv a b (p47228 a b)
theorem p47230 : (c8896 a b) * TCGen.eval a b TCGen.a = (c1952 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p46961 a b)) (p46564 a b)) (p46502 a b)) (p47228 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p46961 a b)) (p47139 a b)) (p42047 a b)) (p47148 a b)) (p47149 a b)) (p42045 a b)) (p42043 a b)) (p45031 a b)) (p45030 a b)) (p5869 a b)) (p6079 a b)) rfl
theorem p47231 : (c8780 a b) = (c1952 a b) := tc_col a b rfl (p47229 a b) (p47230 a b)
theorem p47232 : (c1952 a b) = (c8780 a b) := tc_sym (p47231 a b)
theorem p47233 : (c8780 a b) = (c1952 a b) := tc_sym (p47232 a b)
theorem p47234 : (c1952 a b) = (c8780 a b) := tc_sym (p47233 a b)
theorem p47235 : (c1886 a b) = (c8779 a b) := tc_col a b (p47234 a b) (p6078 a b) (p46500 a b)
theorem p47236 : (c8779 a b) = (c1886 a b) := tc_sym (p47235 a b)
theorem p47237 : (c1952 a b) = (c8780 a b) := tc_sym (p47233 a b)
theorem p47238 : (c1952 a b) * TCGen.eval a b TCGen.A = (c8896 a b) := tc_cong a b (p47237 a b) (p47228 a b) rfl
theorem p47239 : (c8896 a b) * TCGen.eval a b TCGen.a = (c1952 a b) := tc_inv a b (p47238 a b)
theorem p47240 : (c1952 a b) = (c8780 a b) := tc_sym (p47233 a b)
theorem p47241 : (c1952 a b) * TCGen.eval a b TCGen.b = (c8853 a b) := tc_cong a b (p47240 a b) (p46936 a b) rfl
theorem p47242 : (c8853 a b) * TCGen.eval a b TCGen.B = (c1952 a b) := tc_inv a b (p47241 a b)
theorem p47243 : (c1952 a b) = (c8780 a b) := tc_sym (p47233 a b)
theorem p47244 : (c1951 a b) = (c8781 a b) := tc_col a b (p47243 a b) (p6077 a b) (p46501 a b)
theorem p47245 : (c8781 a b) = (c1951 a b) := tc_sym (p47244 a b)
theorem p47246 : (c1886 a b) = (c8779 a b) := tc_sym (p47236 a b)
theorem p47247 : (c1886 a b) * TCGen.eval a b TCGen.a = (c8867 a b) := tc_cong a b (p47246 a b) (p47000 a b) rfl
theorem p47248 : (c8867 a b) * TCGen.eval a b TCGen.A = (c1886 a b) := tc_inv a b (p47247 a b)
theorem p47249 : (c1886 a b) = (c8779 a b) := tc_sym (p47236 a b)
theorem p47250 : (c1606 a b) = (c8778 a b) := tc_col a b (p47249 a b) (p5871 a b) (p46498 a b)
theorem p47251 : (c8778 a b) = (c1606 a b) := tc_sym (p47250 a b)
theorem p47252 : (c1951 a b) = (c8781 a b) := tc_sym (p47245 a b)
theorem p47253 : (c1951 a b) * TCGen.eval a b TCGen.a = (c451 a b) := tc_cong a b (p47252 a b) (p46503 a b) rfl
theorem p47254 : (c451 a b) * TCGen.eval a b TCGen.A = (c1951 a b) := tc_inv a b (p47253 a b)
theorem p47255 : (c1951 a b) = (c8781 a b) := tc_sym (p47245 a b)
theorem p47256 : (c1950 a b) = (c8794 a b) := tc_col a b (p47255 a b) (p6075 a b) (p46563 a b)
theorem p47257 : (c8794 a b) = (c1950 a b) := tc_sym (p47256 a b)
theorem p47258 : (c1951 a b) = (c8781 a b) := tc_sym (p47245 a b)
theorem p47259 : (c1951 a b) * TCGen.eval a b TCGen.B = (c8792 a b) := tc_cong a b (p47258 a b) (p46566 a b) rfl
theorem p47260 : (c8792 a b) * TCGen.eval a b TCGen.b = (c1951 a b) := tc_inv a b (p47259 a b)
theorem p47261 : (c1606 a b) = (c8778 a b) := tc_sym (p47251 a b)
theorem p47262 : (c1616 a b) = (c8777 a b) := tc_col a b (p47261 a b) (p30114 a b) (p46496 a b)
theorem p47263 : (c8777 a b) = (c1616 a b) := tc_sym (p47262 a b)
theorem p47264 : (c1950 a b) = (c8794 a b) := tc_sym (p47257 a b)
theorem p47265 : (c1950 a b) * TCGen.eval a b TCGen.A = (c452 a b) := tc_cong a b (p47264 a b) (p46962 a b) rfl
theorem p47266 : (c452 a b) * TCGen.eval a b TCGen.a = (c1950 a b) := tc_inv a b (p47265 a b)
theorem p47267 : (c1950 a b) = (c8794 a b) := tc_sym (p47257 a b)
theorem p47268 : (c1949 a b) = (c8859 a b) := tc_col a b (p47267 a b) (p6073 a b) (p46976 a b)
theorem p47269 : (c8859 a b) = (c1949 a b) := tc_sym (p47268 a b)
theorem p47270 : (c1950 a b) = (c8794 a b) := tc_sym (p47257 a b)
theorem p47271 : (c1950 a b) * TCGen.eval a b TCGen.B = (c8226 a b) := tc_cong a b (p47270 a b) (p47139 a b) rfl
theorem p47272 : (c8226 a b) * TCGen.eval a b TCGen.b = (c1950 a b) := tc_inv a b (p47271 a b)
theorem p47273 : (c1616 a b) = (c8777 a b) := tc_sym (p47263 a b)
theorem p47274 : (c1617 a b) = (c8776 a b) := tc_col a b (p47273 a b) (p5014 a b) (p46494 a b)
theorem p47275 : (c8776 a b) = (c1617 a b) := tc_sym (p47274 a b)
theorem p47276 : (c1949 a b) = (c8859 a b) := tc_sym (p47269 a b)
theorem p47277 : (c1949 a b) * TCGen.eval a b TCGen.a = (c8860 a b) := tc_cong a b (p47276 a b) (p46978 a b) rfl
theorem p47278 : (c8860 a b) * TCGen.eval a b TCGen.A = (c1949 a b) := tc_inv a b (p47277 a b)
theorem p47282 : (c1949 a b) = (c8859 a b) := tc_sym (p47269 a b)
theorem p47283 : (c1949 a b) * TCGen.eval a b TCGen.b = (c8227 a b) := tc_cong a b (p47282 a b) (p47127 a b) rfl
theorem p47284 : (c8227 a b) * TCGen.eval a b TCGen.B = (c1949 a b) := tc_inv a b (p47283 a b)
theorem p47285 : (c1617 a b) = (c8776 a b) := tc_sym (p47275 a b)
theorem p47286 : (c5166 a b) = (c8775 a b) := tc_col a b (p47285 a b) (p18506 a b) (p46492 a b)
theorem p47287 : (c8775 a b) = (c5166 a b) := tc_sym (p47286 a b)
theorem p47288 : (c5166 a b) = (c8775 a b) := tc_sym (p47287 a b)
theorem p47289 : (c4085 a b) = (c8774 a b) := tc_col a b (p47288 a b) (p44464 a b) (p46490 a b)
theorem p47290 : (c8774 a b) = (c4085 a b) := tc_sym (p47289 a b)
theorem p47291 : (c4085 a b) = (c8774 a b) := tc_sym (p47290 a b)
theorem p47292 : (c4085 a b) * TCGen.eval a b TCGen.A = (c8773 a b) := tc_cong a b (p47291 a b) (p46488 a b) rfl
theorem p47293 : (c8773 a b) * TCGen.eval a b TCGen.a = (c4085 a b) := tc_inv a b (p47292 a b)
theorem p47294 : (c8853 a b) * TCGen.eval a b TCGen.a = (c8897 a b) := rfl
theorem p47296 : (c8897 a b) * TCGen.eval a b TCGen.a = (c8898 a b) := rfl
theorem p47298 : (c8898 a b) * TCGen.eval a b TCGen.b = (c8899 a b) := rfl
theorem p47299 : (c8899 a b) * TCGen.eval a b TCGen.B = (c8898 a b) := tc_inv a b (p47298 a b)
theorem p47300 : (c8899 a b) * TCGen.eval a b TCGen.b = (c8900 a b) := rfl
theorem p47301 : (c8900 a b) * TCGen.eval a b TCGen.B = (c8899 a b) := tc_inv a b (p47300 a b)
theorem p47302 : (c8900 a b) * TCGen.eval a b TCGen.a = (c8901 a b) := rfl
theorem p47303 : (c8901 a b) * TCGen.eval a b TCGen.A = (c8900 a b) := tc_inv a b (p47302 a b)
theorem p47304 : (c8901 a b) * TCGen.eval a b TCGen.a = (c8902 a b) := rfl
theorem p47305 : (c8902 a b) * TCGen.eval a b TCGen.A = (c8901 a b) := tc_inv a b (p47304 a b)
theorem p47306 : (c8902 a b) * TCGen.eval a b TCGen.b = (c2285 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p47266 a b)) (p6074 a b)) (p6076 a b)) (p47241 a b)) (p47294 a b)) (p47296 a b)) (p47298 a b)) (p47300 a b)) (p47302 a b)) (p47304 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p7341 a b)) (p7339 a b)) (p7064 a b)) (p7103 a b)) (p7260 a b)) rfl
theorem p47307 : (c2285 a b) * TCGen.eval a b TCGen.B = (c8902 a b) := tc_inv a b (p47306 a b)
theorem p47308 : (c8854 a b) * TCGen.eval a b TCGen.B = (c8903 a b) := rfl
theorem p47309 : (c8903 a b) * TCGen.eval a b TCGen.b = (c8854 a b) := tc_inv a b (p47308 a b)
theorem p47310 : (c8903 a b) * TCGen.eval a b TCGen.A = (c8904 a b) := rfl
theorem p47311 : (c8904 a b) * TCGen.eval a b TCGen.a = (c8903 a b) := tc_inv a b (p47310 a b)
theorem p47312 : (c8903 a b) * TCGen.eval a b TCGen.a = (c8905 a b) := rfl
theorem p47313 : (c8905 a b) * TCGen.eval a b TCGen.A = (c8903 a b) := tc_inv a b (p47312 a b)
theorem p47314 : (c8905 a b) * TCGen.eval a b TCGen.B = (c8906 a b) := rfl
theorem p47315 : (c8906 a b) * TCGen.eval a b TCGen.b = (c8905 a b) := tc_inv a b (p47314 a b)
theorem p47316 : (c8906 a b) * TCGen.eval a b TCGen.A = (c8907 a b) := rfl
theorem p47317 : (c8907 a b) * TCGen.eval a b TCGen.a = (c8906 a b) := tc_inv a b (p47316 a b)
theorem p47318 : (c8907 a b) * TCGen.eval a b TCGen.a = (c1150 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p47266 a b)) (p6074 a b)) (p47259 a b)) (p46553 a b)) (p46552 a b)) (p46937 a b)) (p47308 a b)) (p47310 a b)) (p47311 a b)) (p47312 a b)) (p47314 a b)) (p47316 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p47266 a b)) (p6073 a b)) (p6071 a b)) rfl
theorem p47319 : (c8906 a b) = (c1150 a b) := tc_col a b rfl (p47317 a b) (p47318 a b)
theorem p47320 : (c1150 a b) = (c8906 a b) := tc_sym (p47319 a b)
theorem p47321 : (c8906 a b) = (c1150 a b) := tc_sym (p47320 a b)
theorem p47322 : (c1150 a b) = (c8906 a b) := tc_sym (p47321 a b)
theorem p47323 : (c1150 a b) * TCGen.eval a b TCGen.A = (c8907 a b) := tc_cong a b (p47322 a b) (p47316 a b) rfl
theorem p47324 : (c8907 a b) * TCGen.eval a b TCGen.a = (c1150 a b) := tc_inv a b (p47323 a b)
theorem p47325 : (c1150 a b) = (c8906 a b) := tc_sym (p47321 a b)
theorem p47326 : (c1151 a b) = (c8905 a b) := tc_col a b (p47325 a b) (p3394 a b) (p47315 a b)
theorem p47327 : (c8905 a b) = (c1151 a b) := tc_sym (p47326 a b)
theorem p47328 : (c1151 a b) = (c8905 a b) := tc_sym (p47327 a b)
theorem p47329 : (c8340 a b) = (c8903 a b) := tc_col a b (p47328 a b) (p42771 a b) (p47313 a b)
theorem p47330 : (c8903 a b) = (c8340 a b) := tc_sym (p47329 a b)
theorem p47334 : (c8340 a b) = (c8903 a b) := tc_sym (p47330 a b)
theorem p47335 : (c8340 a b) * TCGen.eval a b TCGen.b = (c8854 a b) := tc_cong a b (p47334 a b) (p47309 a b) rfl
theorem p47336 : (c8854 a b) * TCGen.eval a b TCGen.B = (c8340 a b) := tc_inv a b (p47335 a b)
theorem p47337 : (c8856 a b) * TCGen.eval a b TCGen.a = (c8908 a b) := rfl
theorem p47339 : (c8908 a b) * TCGen.eval a b TCGen.a = (c8909 a b) := rfl
theorem p47341 : (c8909 a b) * TCGen.eval a b TCGen.B = (c8910 a b) := rfl
theorem p47343 : (c8910 a b) * TCGen.eval a b TCGen.B = (c8911 a b) := rfl
theorem p47344 : (c8911 a b) * TCGen.eval a b TCGen.b = (c8910 a b) := tc_inv a b (p47343 a b)
theorem p47345 : (c8911 a b) * TCGen.eval a b TCGen.a = (c8912 a b) := rfl
theorem p47346 : (c8912 a b) * TCGen.eval a b TCGen.A = (c8911 a b) := tc_inv a b (p47345 a b)
theorem p47347 : (c8912 a b) * TCGen.eval a b TCGen.a = (c8913 a b) := rfl
theorem p47348 : (c8913 a b) * TCGen.eval a b TCGen.A = (c8912 a b) := tc_inv a b (p47347 a b)
theorem p47349 : (c8913 a b) * TCGen.eval a b TCGen.B = (c2478 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p47266 a b)) (p6074 a b)) (p47259 a b)) (p46943 a b)) (p47337 a b)) (p47339 a b)) (p47341 a b)) (p47343 a b)) (p47345 a b)) (p47347 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p1236 a b)) (p7117 a b)) (p7064 a b)) (p7103 a b)) (p8127 a b)) rfl
theorem p47350 : (c2478 a b) * TCGen.eval a b TCGen.b = (c8913 a b) := tc_inv a b (p47349 a b)
theorem p47351 : (c8860 a b) * TCGen.eval a b TCGen.B = (c8914 a b) := rfl
theorem p47352 : (c8914 a b) * TCGen.eval a b TCGen.b = (c8860 a b) := tc_inv a b (p47351 a b)
theorem p47353 : (c8914 a b) * TCGen.eval a b TCGen.a = (c8915 a b) := rfl
theorem p47354 : (c8915 a b) * TCGen.eval a b TCGen.A = (c8914 a b) := tc_inv a b (p47353 a b)
theorem p47355 : (c8915 a b) * TCGen.eval a b TCGen.b = (c8916 a b) := rfl
theorem p47356 : (c8916 a b) * TCGen.eval a b TCGen.B = (c8915 a b) := tc_inv a b (p47355 a b)
theorem p47357 : (c8916 a b) * TCGen.eval a b TCGen.a = (c8917 a b) := rfl
theorem p47358 : (c8917 a b) * TCGen.eval a b TCGen.A = (c8916 a b) := tc_inv a b (p47357 a b)
theorem p47359 : (c8917 a b) * TCGen.eval a b TCGen.B = (c8918 a b) := rfl
theorem p47360 : (c8918 a b) * TCGen.eval a b TCGen.b = (c8917 a b) := tc_inv a b (p47359 a b)
theorem p47361 : (c8918 a b) * TCGen.eval a b TCGen.a = (c8919 a b) := rfl
theorem p47362 : (c8919 a b) * TCGen.eval a b TCGen.A = (c8918 a b) := tc_inv a b (p47361 a b)
theorem p47363 : (c8919 a b) * TCGen.eval a b TCGen.b = (c8920 a b) := rfl
theorem p47364 : (c8920 a b) * TCGen.eval a b TCGen.B = (c8919 a b) := tc_inv a b (p47363 a b)
theorem p47365 : (c8920 a b) * TCGen.eval a b TCGen.a = (c8921 a b) := rfl
theorem p47366 : (c8921 a b) * TCGen.eval a b TCGen.A = (c8920 a b) := tc_inv a b (p47365 a b)
theorem p47367 : (c8921 a b) * TCGen.eval a b TCGen.B = (c8922 a b) := rfl
theorem p47368 : (c8922 a b) * TCGen.eval a b TCGen.b = (c8921 a b) := tc_inv a b (p47367 a b)
theorem p47369 : (c8922 a b) * TCGen.eval a b TCGen.a = (c8884 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p47266 a b)) (p6073 a b)) (p47277 a b)) (p47351 a b)) (p47353 a b)) (p47355 a b)) (p47357 a b)) (p47359 a b)) (p47361 a b)) (p47363 a b)) (p47365 a b)) (p47367 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p1236 a b)) (p7114 a b)) (p47064 a b)) rfl
theorem p47370 : (c8884 a b) * TCGen.eval a b TCGen.A = (c8922 a b) := tc_inv a b (p47369 a b)
theorem p47371 : (c5137 a b) * TCGen.eval a b TCGen.b = (c8923 a b) := rfl
theorem p47372 : (c8923 a b) * TCGen.eval a b TCGen.B = (c5137 a b) := tc_inv a b (p47371 a b)
theorem p47373 : (c8923 a b) * TCGen.eval a b TCGen.A = (c8764 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p47266 a b)) (p6073 a b)) (p6071 a b)) (p3394 a b)) (p9818 a b)) (p42184 a b)) (p29130 a b)) (p35565 a b)) (p35558 a b)) (p47371 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p7341 a b)) (p43044 a b)) (p43046 a b)) (p46462 a b)) (p46460 a b)) rfl
theorem p47374 : (c8764 a b) * TCGen.eval a b TCGen.a = (c8923 a b) := tc_inv a b (p47373 a b)
theorem p47375 : (c4086 a b) * TCGen.eval a b TCGen.a = (c8296 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p47266 a b)) (p6073 a b)) (p6071 a b)) (p3393 a b)) (p7754 a b)) (p11034 a b)) (p22444 a b)) (p44452 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p1236 a b)) (p1238 a b)) (p1240 a b)) (p7363 a b)) (p7368 a b)) (p4511 a b)) (p42454 a b)) rfl
theorem p47376 : (c4086 a b) = (c8295 a b) := tc_col_i a b (p47375 a b) (p42452 a b) rfl
theorem p47377 : (c8295 a b) = (c4086 a b) := tc_sym (p47376 a b)
theorem p47378 : (c4086 a b) = (c8295 a b) := tc_sym (p47377 a b)
theorem p47379 : (c4086 a b) * TCGen.eval a b TCGen.a = (c8296 a b) := tc_cong a b (p47378 a b) (p42451 a b) rfl
theorem p47380 : (c8296 a b) * TCGen.eval a b TCGen.A = (c4086 a b) := tc_inv a b (p47379 a b)
theorem p47381 : (c4086 a b) = (c8295 a b) := tc_sym (p47377 a b)
theorem p47382 : (c4085 a b) = (c8294 a b) := tc_col a b (p47381 a b) (p13912 a b) (p42450 a b)
theorem p47383 : (c8294 a b) = (c4085 a b) := tc_sym (p47382 a b)
theorem p47384 : (c4085 a b) = (c8294 a b) := tc_sym (p47383 a b)
theorem p47385 : (c4084 a b) = (c8293 a b) := tc_col a b (p47384 a b) (p13910 a b) (p42448 a b)
theorem p47386 : (c8293 a b) = (c4084 a b) := tc_sym (p47385 a b)
theorem p47387 : (c4084 a b) = (c8293 a b) := tc_sym (p47386 a b)
theorem p47388 : (c4084 a b) * TCGen.eval a b TCGen.B = (c8292 a b) := tc_cong a b (p47387 a b) (p42446 a b) rfl
theorem p47389 : (c8292 a b) * TCGen.eval a b TCGen.b = (c4084 a b) := tc_inv a b (p47388 a b)
theorem p47390 : (c8436 a b) * TCGen.eval a b TCGen.b = (c8924 a b) := rfl
theorem p47391 : (c8924 a b) * TCGen.eval a b TCGen.B = (c8436 a b) := tc_inv a b (p47390 a b)
theorem p47392 : (c8924 a b) * TCGen.eval a b TCGen.b = (c8925 a b) := rfl
theorem p47393 : (c8925 a b) * TCGen.eval a b TCGen.B = (c8924 a b) := tc_inv a b (p47392 a b)
theorem p47394 : (c8925 a b) * TCGen.eval a b TCGen.b = (c8926 a b) := rfl
theorem p47395 : (c8926 a b) * TCGen.eval a b TCGen.B = (c8925 a b) := tc_inv a b (p47394 a b)
theorem p47396 : (c8926 a b) * TCGen.eval a b TCGen.a = (c8927 a b) := rfl
theorem p47397 : (c8927 a b) * TCGen.eval a b TCGen.A = (c8926 a b) := tc_inv a b (p47396 a b)
theorem p47398 : (c8927 a b) * TCGen.eval a b TCGen.b = (c8928 a b) := rfl
theorem p47399 : (c8928 a b) * TCGen.eval a b TCGen.B = (c8927 a b) := tc_inv a b (p47398 a b)
theorem p47400 : (c8928 a b) * TCGen.eval a b TCGen.b = (c8884 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p47266 a b)) (p6073 a b)) (p47283 a b)) (p42049 a b)) (p47132 a b)) (p47390 a b)) (p47392 a b)) (p47394 a b)) (p47396 a b)) (p47398 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p7341 a b)) (p7339 a b)) (p7118 a b)) (p7114 a b)) (p47064 a b)) rfl
theorem p47401 : (c8884 a b) * TCGen.eval a b TCGen.B = (c8928 a b) := tc_inv a b (p47400 a b)
theorem p47402 : (c8914 a b) * TCGen.eval a b TCGen.B = (c8929 a b) := rfl
theorem p47403 : (c8929 a b) * TCGen.eval a b TCGen.b = (c8914 a b) := tc_inv a b (p47402 a b)
theorem p47404 : (c8929 a b) * TCGen.eval a b TCGen.B = (c8930 a b) := rfl
theorem p47405 : (c8930 a b) * TCGen.eval a b TCGen.b = (c8929 a b) := tc_inv a b (p47404 a b)
theorem p47406 : (c8930 a b) * TCGen.eval a b TCGen.a = (c8931 a b) := rfl
theorem p47407 : (c8931 a b) * TCGen.eval a b TCGen.A = (c8930 a b) := tc_inv a b (p47406 a b)
theorem p47408 : (c8931 a b) * TCGen.eval a b TCGen.B = (c8932 a b) := rfl
theorem p47409 : (c8932 a b) * TCGen.eval a b TCGen.b = (c8931 a b) := tc_inv a b (p47408 a b)
theorem p47410 : (c8932 a b) * TCGen.eval a b TCGen.B = (c8933 a b) := rfl
theorem p47411 : (c8933 a b) * TCGen.eval a b TCGen.b = (c8932 a b) := tc_inv a b (p47410 a b)
theorem p47412 : (c8933 a b) * TCGen.eval a b TCGen.B = (c8823 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p47266 a b)) (p47271 a b)) (p42048 a b)) (p47284 a b)) (p47277 a b)) (p47351 a b)) (p47402 a b)) (p47404 a b)) (p47406 a b)) (p47408 a b)) (p47410 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c452 a b)) (p1236 a b)) (p7117 a b)) (p7338 a b)) (p46972 a b)) rfl
theorem p47413 : (c8823 a b) * TCGen.eval a b TCGen.b = (c8933 a b) := tc_inv a b (p47412 a b)
theorem p47414 : (c8435 a b) * TCGen.eval a b TCGen.B = (c8934 a b) := rfl
theorem p47415 : (c8934 a b) * TCGen.eval a b TCGen.b = (c8435 a b) := tc_inv a b (p47414 a b)
theorem p47417 : (c8843 a b) * TCGen.eval a b TCGen.B = (c8935 a b) := rfl
theorem p47418 : (c8935 a b) * TCGen.eval a b TCGen.b = (c8843 a b) := tc_inv a b (p47417 a b)
theorem p47420 : (c8870 a b) * TCGen.eval a b TCGen.b = (c8936 a b) := rfl
theorem p47421 : (c8936 a b) * TCGen.eval a b TCGen.B = (c8870 a b) := tc_inv a b (p47420 a b)
theorem p47423 : (c453 a b) = (c2333 a b) := tc_rel a b [TCGen.a, TCGen.a, TCGen.a, TCGen.a] [TCGen.a] (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p1238 a b)) (p7135 a b)) (p7508 a b)) (p7510 a b)) rfl
theorem p47424 : (c2333 a b) = (c453 a b) := tc_sym (p47423 a b)
theorem p47425 : (c453 a b) = (c2333 a b) := tc_sym (p47424 a b)
theorem p47426 : (c2245 a b) = (c2332 a b) := tc_col a b (p47425 a b) (p7114 a b) (p7511 a b)
theorem p47427 : (c2332 a b) = (c2245 a b) := tc_sym (p47426 a b)
theorem p47428 : (c453 a b) = (c2333 a b) := tc_sym (p47424 a b)
theorem p47429 : (c2227 a b) = (c2334 a b) := tc_col a b (p47428 a b) (p7117 a b) (p7512 a b)
theorem p47430 : (c2334 a b) = (c2227 a b) := tc_sym (p47429 a b)
theorem p47431 : (c2245 a b) = (c2332 a b) := tc_sym (p47427 a b)
theorem p47432 : (c8879 a b) = (c2253 a b) := tc_col a b (p47431 a b) (p47039 a b) (p7509 a b)
theorem p47433 : (c2253 a b) = (c8879 a b) := tc_sym (p47432 a b)
theorem p47434 : (c8879 a b) = (c2253 a b) := tc_sym (p47433 a b)
theorem p47435 : (c2227 a b) = (c2334 a b) := tc_sym (p47430 a b)
theorem p47436 : (c2228 a b) = (c2287 a b) := tc_col a b (p47435 a b) (p7065 a b) (p7514 a b)
theorem p47437 : (c2287 a b) = (c2228 a b) := tc_sym (p47436 a b)
theorem p47438 : (c2253 a b) = (c8879 a b) := tc_sym (p47434 a b)
theorem p47439 : (c2253 a b) * TCGen.eval a b TCGen.a = (c2245 a b) := tc_cong a b (p47438 a b) (p47040 a b) rfl
theorem p47440 : (c2245 a b) * TCGen.eval a b TCGen.A = (c2253 a b) := tc_inv a b (p47439 a b)
theorem p47441 : (c2253 a b) = (c8879 a b) := tc_sym (p47434 a b)
theorem p47442 : (c454 a b) = (c8895 a b) := tc_col a b (p47441 a b) (p7136 a b) (p47227 a b)
theorem p47443 : (c8895 a b) = (c454 a b) := tc_sym (p47442 a b)
theorem p47444 : (c2253 a b) = (c8879 a b) := tc_sym (p47434 a b)
theorem p47445 : (c2254 a b) = (c8891 a b) := tc_col a b (p47444 a b) (p7137 a b) (p47085 a b)
theorem p47446 : (c8891 a b) = (c2254 a b) := tc_sym (p47445 a b)
theorem p47447 : (c2228 a b) = (c2287 a b) := tc_sym (p47437 a b)
theorem p47448 : (c2228 a b) * TCGen.eval a b TCGen.a = (c2243 a b) := tc_cong a b (p47447 a b) (p7258 a b) rfl
theorem p47449 : (c2243 a b) * TCGen.eval a b TCGen.A = (c2228 a b) := tc_inv a b (p47448 a b)
theorem p47450 : (c2228 a b) = (c2287 a b) := tc_sym (p47437 a b)
theorem p47451 : (c2229 a b) = (c2398 a b) := tc_col a b (p47450 a b) (p7067 a b) (p7876 a b)
theorem p47452 : (c2398 a b) = (c2229 a b) := tc_sym (p47451 a b)
theorem p47453 : (c454 a b) = (c8895 a b) := tc_sym (p47443 a b)
theorem p47454 : (c566 a b) = (c8894 a b) := tc_col a b (p47453 a b) (p6329 a b) (p47225 a b)
theorem p47455 : (c8894 a b) = (c566 a b) := tc_sym (p47454 a b)
theorem p47456 : (c2254 a b) = (c8891 a b) := tc_sym (p47446 a b)
theorem p47457 : (c2255 a b) = (c8890 a b) := tc_col a b (p47456 a b) (p7139 a b) (p47083 a b)
theorem p47458 : (c8890 a b) = (c2255 a b) := tc_sym (p47457 a b)
theorem p47459 : (c2229 a b) = (c2398 a b) := tc_sym (p47452 a b)
theorem p47460 : (c2229 a b) * TCGen.eval a b TCGen.A = (c856 a b) := tc_cong a b (p47459 a b) (p22250 a b) rfl
theorem p47461 : (c856 a b) * TCGen.eval a b TCGen.a = (c2229 a b) := tc_inv a b (p47460 a b)
theorem p47462 : (c2229 a b) = (c2398 a b) := tc_sym (p47452 a b)
theorem p47463 : (c8866 a b) = (c8513 a b) := tc_col a b (p47462 a b) (p46996 a b) (p44109 a b)
theorem p47464 : (c8513 a b) = (c8866 a b) := tc_sym (p47463 a b)
theorem p47465 : (c8866 a b) = (c8513 a b) := tc_sym (p47464 a b)
theorem p47466 : (c566 a b) = (c8894 a b) := tc_sym (p47455 a b)
theorem p47467 : (c2447 a b) = (c8893 a b) := tc_col a b (p47466 a b) (p8049 a b) (p47223 a b)
theorem p47468 : (c8893 a b) = (c2447 a b) := tc_sym (p47467 a b)
theorem p47469 : (c2255 a b) = (c8890 a b) := tc_sym (p47458 a b)
theorem p47470 : (c2255 a b) * TCGen.eval a b TCGen.A = (c8525 a b) := tc_cong a b (p47469 a b) (p47081 a b) rfl
theorem p47471 : (c8525 a b) * TCGen.eval a b TCGen.a = (c2255 a b) := tc_inv a b (p47470 a b)
theorem p47472 : (c8513 a b) = (c8866 a b) := tc_sym (p47465 a b)
theorem p47473 : (c8514 a b) = (c8858 a b) := tc_col a b (p47472 a b) (p44111 a b) (p46998 a b)
theorem p47474 : (c8858 a b) = (c8514 a b) := tc_sym (p47473 a b)
theorem p47475 : (c8513 a b) = (c8866 a b) := tc_sym (p47465 a b)
theorem p47476 : (c8513 a b) * TCGen.eval a b TCGen.b = (c2229 a b) := tc_cong a b (p47475 a b) (p46997 a b) rfl
theorem p47477 : (c2229 a b) * TCGen.eval a b TCGen.B = (c8513 a b) := tc_inv a b (p47476 a b)
theorem p47478 : (c2447 a b) = (c8893 a b) := tc_sym (p47468 a b)
theorem p47479 : (c3035 a b) = (c8335 a b) := tc_col a b (p47478 a b) (p22404 a b) (p47221 a b)
theorem p47480 : (c8335 a b) = (c3035 a b) := tc_sym (p47479 a b)
theorem p47481 : (c8514 a b) = (c8858 a b) := tc_sym (p47474 a b)
theorem p47482 : (c8514 a b) * TCGen.eval a b TCGen.B = (c1570 a b) := tc_cong a b (p47481 a b) (p46950 a b) rfl
theorem p47483 : (c1570 a b) * TCGen.eval a b TCGen.b = (c8514 a b) := tc_inv a b (p47482 a b)
theorem p47484 : (c3035 a b) = (c8335 a b) := tc_sym (p47480 a b)
theorem p47485 : (c8339 a b) = (c567 a b) := tc_col a b (p47484 a b) (p42765 a b) (p42752 a b)
theorem p47486 : (c567 a b) = (c8339 a b) := tc_sym (p47485 a b)
theorem p47487 : (c8339 a b) = (c567 a b) := tc_sym (p47486 a b)
theorem p47488 : (c567 a b) = (c8339 a b) := tc_sym (p47487 a b)
theorem p47489 : (c567 a b) * TCGen.eval a b TCGen.a = (c3035 a b) := tc_cong a b (p47488 a b) (p42764 a b) rfl
theorem p47490 : (c3035 a b) * TCGen.eval a b TCGen.A = (c567 a b) := tc_inv a b (p47489 a b)
theorem p47491 : (c567 a b) = (c8339 a b) := tc_sym (p47487 a b)
theorem p47492 : (c2817 a b) = (c8338 a b) := tc_col a b (p47491 a b) (p42672 a b) (p42763 a b)
theorem p47493 : (c8338 a b) = (c2817 a b) := tc_sym (p47492 a b)
theorem p47494 : (c2817 a b) = (c8338 a b) := tc_sym (p47493 a b)
theorem p47495 : (c8817 a b) = (c4981 a b) := tc_col a b (p47494 a b) (p46718 a b) (p44629 a b)
theorem p47496 : (c4981 a b) = (c8817 a b) := tc_sym (p47495 a b)
theorem p47497 : (c8817 a b) = (c4981 a b) := tc_sym (p47496 a b)
theorem p47498 : (c4981 a b) = (c8817 a b) := tc_sym (p47497 a b)
theorem p47499 : (c4981 a b) * TCGen.eval a b TCGen.a = (c2817 a b) := tc_cong a b (p47498 a b) (p46717 a b) rfl
theorem p47500 : (c2817 a b) * TCGen.eval a b TCGen.A = (c4981 a b) := tc_inv a b (p47499 a b)
theorem p47501 : (c4981 a b) = (c8817 a b) := tc_sym (p47497 a b)
theorem p47502 : (c4981 a b) * TCGen.eval a b TCGen.b = (c3848 a b) := tc_cong a b (p47501 a b) (p46803 a b) rfl
theorem p47503 : (c3848 a b) * TCGen.eval a b TCGen.B = (c4981 a b) := tc_inv a b (p47502 a b)
theorem p47504 : (c4981 a b) = (c8817 a b) := tc_sym (p47497 a b)
theorem p47505 : (c4720 a b) = (c8816 a b) := tc_col a b (p47504 a b) (p17015 a b) (p46716 a b)
theorem p47506 : (c8816 a b) = (c4720 a b) := tc_sym (p47505 a b)
theorem p47507 : (c4720 a b) = (c8816 a b) := tc_sym (p47506 a b)
theorem p47508 : (c4720 a b) * TCGen.eval a b TCGen.B = (c8099 a b) := tc_cong a b (p47507 a b) (p46791 a b) rfl
theorem p47509 : (c8099 a b) * TCGen.eval a b TCGen.b = (c4720 a b) := tc_inv a b (p47508 a b)
theorem p47510 : (c4954 a b) * TCGen.eval a b TCGen.b = (c8526 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p1238 a b)) (p7135 a b)) (p7137 a b)) (p39184 a b)) (p16946 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p1237 a b)) (p1235 a b)) (p47254 a b)) (p47259 a b)) (p46553 a b)) (p44260 a b)) rfl
theorem p47511 : (c4954 a b) = (c8525 a b) := tc_col_i a b (p47510 a b) (p44258 a b) rfl
theorem p47512 : (c8525 a b) = (c4954 a b) := tc_sym (p47511 a b)
theorem p47513 : (c4954 a b) = (c8525 a b) := tc_sym (p47512 a b)
theorem p47514 : (c4955 a b) = (c2255 a b) := tc_col a b (p47513 a b) (p16948 a b) (p47471 a b)
theorem p47515 : (c2255 a b) = (c4955 a b) := tc_sym (p47514 a b)
theorem p47516 : (c4955 a b) = (c2255 a b) := tc_sym (p47515 a b)
theorem p47517 : (c4954 a b) = (c8525 a b) := tc_sym (p47512 a b)
theorem p47518 : (c4953 a b) = (c5541 a b) := tc_col a b (p47517 a b) (p16947 a b) (p44256 a b)
theorem p47519 : (c5541 a b) = (c4953 a b) := tc_sym (p47518 a b)
theorem p47520 : (c4954 a b) = (c8525 a b) := tc_sym (p47512 a b)
theorem p47521 : (c4954 a b) * TCGen.eval a b TCGen.b = (c8526 a b) := tc_cong a b (p47520 a b) (p44257 a b) rfl
theorem p47522 : (c8526 a b) * TCGen.eval a b TCGen.B = (c4954 a b) := tc_inv a b (p47521 a b)
theorem p47523 : (c2255 a b) = (c4955 a b) := tc_sym (p47516 a b)
theorem p47524 : (c2255 a b) * TCGen.eval a b TCGen.A = (c4954 a b) := tc_cong a b (p47523 a b) (p16949 a b) rfl
theorem p47525 : (c4954 a b) * TCGen.eval a b TCGen.a = (c2255 a b) := tc_inv a b (p47524 a b)
theorem p47526 : (c2255 a b) = (c4955 a b) := tc_sym (p47516 a b)
theorem p47527 : (c4830 a b) = (c2133 a b) := tc_col a b (p47526 a b) (p16586 a b) (p22338 a b)
theorem p47528 : (c2133 a b) = (c4830 a b) := tc_sym (p47527 a b)
theorem p47529 : (c4830 a b) = (c2133 a b) := tc_sym (p47528 a b)
theorem p47530 : (c4953 a b) = (c5541 a b) := tc_sym (p47519 a b)
theorem p47531 : (c2254 a b) = (c8546 a b) := tc_col a b (p47530 a b) (p39183 a b) (p44490 a b)
theorem p47532 : (c8546 a b) = (c2254 a b) := tc_sym (p47531 a b)
theorem p47533 : (c4953 a b) = (c5541 a b) := tc_sym (p47519 a b)
theorem p47534 : (c4953 a b) * TCGen.eval a b TCGen.b = (c2345 a b) := tc_cong a b (p47533 a b) (p21690 a b) rfl
theorem p47535 : (c2345 a b) * TCGen.eval a b TCGen.B = (c4953 a b) := tc_inv a b (p47534 a b)
theorem p47536 : (c4953 a b) = (c5541 a b) := tc_sym (p47519 a b)
theorem p47537 : (c4953 a b) * TCGen.eval a b TCGen.B = (c4596 a b) := tc_cong a b (p47536 a b) (p44287 a b) rfl
theorem p47538 : (c4596 a b) * TCGen.eval a b TCGen.b = (c4953 a b) := tc_inv a b (p47537 a b)
theorem p47539 : (c2133 a b) = (c4830 a b) := tc_sym (p47529 a b)
theorem p47540 : (c2134 a b) = (c5031 a b) := tc_col a b (p47539 a b) (p6717 a b) (p17135 a b)
theorem p47541 : (c5031 a b) = (c2134 a b) := tc_sym (p47540 a b)
theorem p47542 : (c2133 a b) = (c4830 a b) := tc_sym (p47529 a b)
theorem p47543 : (c2133 a b) * TCGen.eval a b TCGen.A = (c2061 a b) := tc_cong a b (p47542 a b) (p31067 a b) rfl
theorem p47544 : (c2061 a b) * TCGen.eval a b TCGen.a = (c2133 a b) := tc_inv a b (p47543 a b)
theorem p47545 : (c2133 a b) = (c4830 a b) := tc_sym (p47529 a b)
theorem p47546 : (c2133 a b) * TCGen.eval a b TCGen.b = (c2255 a b) := tc_cong a b (p47545 a b) (p16585 a b) rfl
theorem p47547 : (c2255 a b) * TCGen.eval a b TCGen.B = (c2133 a b) := tc_inv a b (p47546 a b)
theorem p47548 : (c2133 a b) = (c4830 a b) := tc_sym (p47529 a b)
theorem p47549 : (c2132 a b) = (c4831 a b) := tc_col a b (p47548 a b) (p6716 a b) (p16587 a b)
theorem p47550 : (c4831 a b) = (c2132 a b) := tc_sym (p47549 a b)
theorem p47551 : (c2254 a b) = (c8546 a b) := tc_sym (p47532 a b)
theorem p47552 : (c2886 a b) = (c8545 a b) := tc_col a b (p47551 a b) (p9674 a b) (p44488 a b)
theorem p47553 : (c8545 a b) = (c2886 a b) := tc_sym (p47552 a b)
theorem p47554 : (c2134 a b) = (c5031 a b) := tc_sym (p47541 a b)
theorem p47555 : (c2135 a b) = (c7842 a b) := tc_col a b (p47554 a b) (p6719 a b) (p37563 a b)
theorem p47556 : (c7842 a b) = (c2135 a b) := tc_sym (p47555 a b)
theorem p47557 : (c2134 a b) = (c5031 a b) := tc_sym (p47541 a b)
theorem p47558 : (c4903 a b) = (c7846 a b) := tc_col a b (p47557 a b) (p22321 a b) (p37573 a b)
theorem p47559 : (c7846 a b) = (c4903 a b) := tc_sym (p47558 a b)
theorem p47560 : (c2132 a b) = (c4831 a b) := tc_sym (p47550 a b)
theorem p47561 : (c2131 a b) = (c5012 a b) := tc_col a b (p47560 a b) (p6714 a b) (p17091 a b)
theorem p47562 : (c5012 a b) = (c2131 a b) := tc_sym (p47561 a b)
theorem p47563 : (c2132 a b) = (c4831 a b) := tc_sym (p47550 a b)
theorem p47564 : (c2132 a b) * TCGen.eval a b TCGen.A = (c4987 a b) := tc_cong a b (p47563 a b) (p17029 a b) rfl
theorem p47565 : (c4987 a b) * TCGen.eval a b TCGen.a = (c2132 a b) := tc_inv a b (p47564 a b)
theorem p47566 : (c2132 a b) = (c4831 a b) := tc_sym (p47550 a b)
theorem p47567 : (c2132 a b) * TCGen.eval a b TCGen.B = (c2256 a b) := tc_cong a b (p47566 a b) (p16589 a b) rfl
theorem p47568 : (c2256 a b) * TCGen.eval a b TCGen.b = (c2132 a b) := tc_inv a b (p47567 a b)
theorem p47569 : (c2886 a b) = (c8545 a b) := tc_sym (p47553 a b)
theorem p47570 : (c2598 a b) = (c8544 a b) := tc_col a b (p47569 a b) (p9482 a b) (p44486 a b)
theorem p47571 : (c8544 a b) = (c2598 a b) := tc_sym (p47570 a b)
theorem p47572 : (c2135 a b) = (c7842 a b) := tc_sym (p47556 a b)
theorem p47573 : (c3879 a b) = (c7843 a b) := tc_col a b (p47572 a b) (p22296 a b) (p37565 a b)
theorem p47574 : (c7843 a b) = (c3879 a b) := tc_sym (p47573 a b)
theorem p47575 : (c4903 a b) = (c7846 a b) := tc_sym (p47559 a b)
theorem p47576 : (c4902 a b) = (c7847 a b) := tc_col a b (p47575 a b) (p16772 a b) (p37575 a b)
theorem p47577 : (c7847 a b) = (c4902 a b) := tc_sym (p47576 a b)
theorem p47578 : (c2131 a b) = (c5012 a b) := tc_sym (p47562 a b)
theorem p47579 : (c2131 a b) * TCGen.eval a b TCGen.b = (c5013 a b) := tc_cong a b (p47578 a b) (p17093 a b) rfl
theorem p47580 : (c5013 a b) * TCGen.eval a b TCGen.B = (c2131 a b) := tc_inv a b (p47579 a b)
theorem p47581 : (c2598 a b) = (c8544 a b) := tc_sym (p47571 a b)
theorem p47582 : (c526 a b) = (c8543 a b) := tc_col a b (p47581 a b) (p8482 a b) (p44484 a b)
theorem p47583 : (c8543 a b) = (c526 a b) := tc_sym (p47582 a b)
theorem p47584 : (c3879 a b) = (c7843 a b) := tc_sym (p47574 a b)
theorem p47585 : (c3879 a b) * TCGen.eval a b TCGen.a = (c7844 a b) := tc_cong a b (p47584 a b) (p37567 a b) rfl
theorem p47586 : (c7844 a b) * TCGen.eval a b TCGen.A = (c3879 a b) := tc_inv a b (p47585 a b)
theorem p47587 : (c4902 a b) = (c7847 a b) := tc_sym (p47577 a b)
theorem p47588 : (c4902 a b) * TCGen.eval a b TCGen.a = (c4084 a b) := tc_cong a b (p47587 a b) (p37652 a b) rfl
theorem p47590 : (c526 a b) = (c8543 a b) := tc_sym (p47583 a b)
theorem p47591 : (c1542 a b) = (c8542 a b) := tc_col a b (p47590 a b) (p4709 a b) (p44482 a b)
theorem p47592 : (c8542 a b) = (c1542 a b) := tc_sym (p47591 a b)
theorem p47593 : (c1542 a b) = (c8542 a b) := tc_sym (p47592 a b)
theorem p47594 : (c1075 a b) = (c8541 a b) := tc_col a b (p47593 a b) (p9564 a b) (p44480 a b)
theorem p47595 : (c8541 a b) = (c1075 a b) := tc_sym (p47594 a b)
theorem p47596 : (c1075 a b) = (c8541 a b) := tc_sym (p47595 a b)
theorem p47597 : (c1059 a b) = (c3850 a b) := tc_col a b (p47596 a b) (p20596 a b) (p44478 a b)
theorem p47598 : (c3850 a b) = (c1059 a b) := tc_sym (p47597 a b)
theorem p47599 : (c1059 a b) = (c3850 a b) := tc_sym (p47598 a b)
theorem p47600 : (c2920 a b) = (c3851 a b) := tc_col a b (p47599 a b) (p20598 a b) (p12741 a b)
theorem p47601 : (c3851 a b) = (c2920 a b) := tc_sym (p47600 a b)
theorem p47602 : (c1059 a b) = (c3850 a b) := tc_sym (p47598 a b)
theorem p47603 : (c5467 a b) = (c3849 a b) := tc_col a b (p47602 a b) (p21203 a b) (p12740 a b)
theorem p47604 : (c3849 a b) = (c5467 a b) := tc_sym (p47603 a b)
theorem p47605 : (c5467 a b) = (c3849 a b) := tc_sym (p47604 a b)
theorem p47606 : (c2920 a b) = (c3851 a b) := tc_sym (p47601 a b)
theorem p47607 : (c2920 a b) * TCGen.eval a b TCGen.a = (c2248 a b) := tc_cong a b (p47606 a b) (p12743 a b) rfl
theorem p47608 : (c2248 a b) * TCGen.eval a b TCGen.A = (c2920 a b) := tc_inv a b (p47607 a b)
theorem p47609 : (c2920 a b) = (c3851 a b) := tc_sym (p47601 a b)
theorem p47610 : (c2921 a b) = (c8452 a b) := tc_col a b (p47609 a b) (p9599 a b) (p43577 a b)
theorem p47611 : (c8452 a b) = (c2921 a b) := tc_sym (p47610 a b)
theorem p47612 : (c2920 a b) = (c3851 a b) := tc_sym (p47601 a b)
theorem p47613 : (c2920 a b) * TCGen.eval a b TCGen.b = (c3852 a b) := tc_cong a b (p47612 a b) (p12748 a b) rfl
theorem p47614 : (c3852 a b) * TCGen.eval a b TCGen.B = (c2920 a b) := tc_inv a b (p47613 a b)
theorem p47615 : (c3849 a b) = (c5467 a b) := tc_sym (p47605 a b)
theorem p47616 : (c3849 a b) * TCGen.eval a b TCGen.a = (c5466 a b) := tc_cong a b (p47615 a b) (p21201 a b) rfl
theorem p47617 : (c5466 a b) * TCGen.eval a b TCGen.A = (c3849 a b) := tc_inv a b (p47616 a b)
theorem p47618 : (c3849 a b) = (c5467 a b) := tc_sym (p47605 a b)
theorem p47619 : (c3849 a b) * TCGen.eval a b TCGen.b = (c1059 a b) := tc_cong a b (p47618 a b) (p21202 a b) rfl
theorem p47620 : (c1059 a b) * TCGen.eval a b TCGen.B = (c3849 a b) := tc_inv a b (p47619 a b)
theorem p47621 : (c2921 a b) = (c8452 a b) := tc_sym (p47611 a b)
theorem p47622 : (c2922 a b) = (c8457 a b) := tc_col a b (p47621 a b) (p9601 a b) (p43589 a b)
theorem p47623 : (c8457 a b) = (c2922 a b) := tc_sym (p47622 a b)
theorem p47624 : (c2921 a b) = (c8452 a b) := tc_sym (p47611 a b)
theorem p47625 : (c2921 a b) * TCGen.eval a b TCGen.B = (c8451 a b) := tc_cong a b (p47624 a b) (p43575 a b) rfl
theorem p47626 : (c8451 a b) * TCGen.eval a b TCGen.b = (c2921 a b) := tc_inv a b (p47625 a b)
theorem p47627 : (c2922 a b) = (c8457 a b) := tc_sym (p47623 a b)
theorem p47628 : (c2922 a b) * TCGen.eval a b TCGen.b = (c8456 a b) := tc_cong a b (p47627 a b) (p43587 a b) rfl
theorem p47629 : (c8456 a b) * TCGen.eval a b TCGen.B = (c2922 a b) := tc_inv a b (p47628 a b)
theorem p47630 : (c2951 a b) * TCGen.eval a b TCGen.a = (c8937 a b) := rfl
theorem p47631 : (c8937 a b) * TCGen.eval a b TCGen.A = (c2951 a b) := tc_inv a b (p47630 a b)
theorem p47632 : (c8937 a b) * TCGen.eval a b TCGen.a = (c8938 a b) := rfl
theorem p47633 : (c8938 a b) * TCGen.eval a b TCGen.A = (c8937 a b) := tc_inv a b (p47632 a b)
theorem p47634 : (c8938 a b) * TCGen.eval a b TCGen.B = (c8939 a b) := rfl
theorem p47636 : (c8939 a b) * TCGen.eval a b TCGen.a = (c8940 a b) := rfl
theorem p47638 : (c8940 a b) * TCGen.eval a b TCGen.a = (c2478 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p1238 a b)) (p7135 a b)) (p9676 a b)) (p47630 a b)) (p47632 a b)) (p47634 a b)) (p47636 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p7117 a b)) (p7064 a b)) (p7103 a b)) (p8127 a b)) rfl
theorem p47640 : (c2902 a b) * TCGen.eval a b TCGen.b = (c8843 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p1238 a b)) (p6329 a b)) (p7381 a b)) (p1385 a b)) (p2354 a b)) (p40608 a b)) (p40620 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p1237 a b)) (p7341 a b)) (p46972 a b)) (p46974 a b)) rfl
theorem p47641 : (c2902 a b) = (c8935 a b) := tc_col_i a b (p47640 a b) (p47417 a b) rfl
theorem p47642 : (c8935 a b) = (c2902 a b) := tc_sym (p47641 a b)
theorem p47643 : (c2902 a b) = (c8935 a b) := tc_sym (p47642 a b)
theorem p47644 : (c2902 a b) * TCGen.eval a b TCGen.b = (c8843 a b) := tc_cong a b (p47643 a b) (p47418 a b) rfl
theorem p47645 : (c8843 a b) * TCGen.eval a b TCGen.B = (c2902 a b) := tc_inv a b (p47644 a b)
theorem p47646 : (c5268 a b) * TCGen.eval a b TCGen.B = (c8823 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p1238 a b)) (p1240 a b)) (p7378 a b)) (p1385 a b)) (p9565 a b)) (p40706 a b)) (p40620 a b)) (p19834 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p7117 a b)) (p7338 a b)) (p46972 a b)) rfl
theorem p47647 : (c5268 a b) = (c8933 a b) := tc_col_i a b (p47646 a b) (p47413 a b) rfl
theorem p47648 : (c8933 a b) = (c5268 a b) := tc_sym (p47647 a b)
theorem p47649 : (c5268 a b) = (c8933 a b) := tc_sym (p47648 a b)
theorem p47650 : (c2902 a b) = (c8932 a b) := tc_col a b (p47649 a b) (p19835 a b) (p47411 a b)
theorem p47651 : (c8932 a b) = (c2902 a b) := tc_sym (p47650 a b)
theorem p47652 : (c5268 a b) = (c8933 a b) := tc_sym (p47648 a b)
theorem p47653 : (c5268 a b) * TCGen.eval a b TCGen.B = (c8823 a b) := tc_cong a b (p47652 a b) (p47412 a b) rfl
theorem p47654 : (c8823 a b) * TCGen.eval a b TCGen.b = (c5268 a b) := tc_inv a b (p47653 a b)
theorem p47655 : (c2902 a b) = (c8932 a b) := tc_sym (p47651 a b)
theorem p47656 : (c8843 a b) = (c8931 a b) := tc_col a b (p47655 a b) (p47644 a b) (p47409 a b)
theorem p47657 : (c8931 a b) = (c8843 a b) := tc_sym (p47656 a b)
theorem p47658 : (c8843 a b) = (c8931 a b) := tc_sym (p47657 a b)
theorem p47659 : (c8870 a b) = (c8930 a b) := tc_col a b (p47658 a b) (p47015 a b) (p47407 a b)
theorem p47660 : (c8930 a b) = (c8870 a b) := tc_sym (p47659 a b)
theorem p47661 : (c8870 a b) = (c8930 a b) := tc_sym (p47660 a b)
theorem p47662 : (c8936 a b) = (c8929 a b) := tc_col a b (p47661 a b) (p47420 a b) (p47405 a b)
theorem p47663 : (c8929 a b) = (c8936 a b) := tc_sym (p47662 a b)
theorem p47664 : (c8936 a b) = (c8929 a b) := tc_sym (p47663 a b)
theorem p47665 : (c8929 a b) = (c8936 a b) := tc_sym (p47664 a b)
theorem p47666 : (c8929 a b) * TCGen.eval a b TCGen.B = (c8870 a b) := tc_cong a b (p47665 a b) (p47421 a b) rfl
theorem p47667 : (c8870 a b) * TCGen.eval a b TCGen.b = (c8929 a b) := tc_inv a b (p47666 a b)
theorem p47668 : (c8885 a b) * TCGen.eval a b TCGen.a = (c8941 a b) := rfl
theorem p47670 : (c8941 a b) * TCGen.eval a b TCGen.a = (c8942 a b) := rfl
theorem p47672 : (c8942 a b) * TCGen.eval a b TCGen.B = (c8943 a b) := rfl
theorem p47674 : (c8943 a b) * TCGen.eval a b TCGen.a = (c8944 a b) := rfl
theorem p47675 : (c8944 a b) * TCGen.eval a b TCGen.A = (c8943 a b) := tc_inv a b (p47674 a b)
theorem p47676 : (c8944 a b) * TCGen.eval a b TCGen.a = (c8945 a b) := rfl
theorem p47677 : (c8945 a b) * TCGen.eval a b TCGen.A = (c8944 a b) := tc_inv a b (p47676 a b)
theorem p47678 : (c8945 a b) * TCGen.eval a b TCGen.a = (c8864 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p1238 a b)) (p7135 a b)) (p47439 a b)) (p47064 a b)) (p47066 a b)) (p47668 a b)) (p47670 a b)) (p47672 a b)) (p47674 a b)) (p47676 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p7117 a b)) (p7064 a b)) (p7103 a b)) (p47449 a b)) (p46990 a b)) rfl
theorem p47679 : (c8864 a b) * TCGen.eval a b TCGen.A = (c8945 a b) := tc_inv a b (p47678 a b)
theorem p47680 : (c2889 a b) * TCGen.eval a b TCGen.a = (c8946 a b) := rfl
theorem p47681 : (c8946 a b) * TCGen.eval a b TCGen.A = (c2889 a b) := tc_inv a b (p47680 a b)
theorem p47682 : (c8946 a b) * TCGen.eval a b TCGen.b = (c8889 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p1238 a b)) (p7135 a b)) (p7137 a b)) (p9674 a b)) (p9482 a b)) (p9400 a b)) (p9517 a b)) (p9519 a b)) (p9521 a b)) (p47680 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p1237 a b)) (p7341 a b)) (p46972 a b)) (p46732 a b)) (p47079 a b)) rfl
theorem p47684 : (c8937 a b) * TCGen.eval a b TCGen.B = (c8947 a b) := rfl
theorem p47685 : (c8947 a b) * TCGen.eval a b TCGen.b = (c8937 a b) := tc_inv a b (p47684 a b)
theorem p47686 : (c8947 a b) * TCGen.eval a b TCGen.A = (c8948 a b) := rfl
theorem p47687 : (c8948 a b) * TCGen.eval a b TCGen.a = (c8947 a b) := tc_inv a b (p47686 a b)
theorem p47688 : (c8947 a b) * TCGen.eval a b TCGen.a = (c2448 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p1238 a b)) (p7135 a b)) (p9676 a b)) (p36258 a b)) (p36257 a b)) (p47630 a b)) (p47684 a b)) (p47686 a b)) (p47687 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p1238 a b)) (p6329 a b)) (p8049 a b)) (p22404 a b)) (p22405 a b)) (p8053 a b)) rfl
theorem p47689 : (c2448 a b) * TCGen.eval a b TCGen.A = (c8947 a b) := tc_inv a b (p47688 a b)
theorem p47690 : (c8066 a b) * TCGen.eval a b TCGen.B = (c8949 a b) := rfl
theorem p47691 : (c8949 a b) * TCGen.eval a b TCGen.b = (c8066 a b) := tc_inv a b (p47690 a b)
theorem p47692 : (c8949 a b) * TCGen.eval a b TCGen.B = (c8822 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p1238 a b)) (p7135 a b)) (p9676 a b)) (p9678 a b)) (p9482 a b)) (p9400 a b)) (p9527 a b)) (p9529 a b)) (p9531 a b)) (p40789 a b)) (p47690 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p7117 a b)) (p7338 a b)) (p46972 a b)) (p46732 a b)) rfl
theorem p47693 : (c8822 a b) * TCGen.eval a b TCGen.b = (c8949 a b) := tc_inv a b (p47692 a b)
theorem p47694 : (c3477 a b) * TCGen.eval a b TCGen.a = (c8950 a b) := rfl
theorem p47695 : (c8950 a b) * TCGen.eval a b TCGen.A = (c3477 a b) := tc_inv a b (p47694 a b)
theorem p47696 : (c8950 a b) * TCGen.eval a b TCGen.b = (c8951 a b) := rfl
theorem p47698 : (c8951 a b) * TCGen.eval a b TCGen.a = (c3782 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p1238 a b)) (p6329 a b)) (p1653 a b)) (p42672 a b)) (p9284 a b)) (p39319 a b)) (p37124 a b)) (p11210 a b)) (p47694 a b)) (p47696 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p7117 a b)) (p7064 a b)) (p7204 a b)) (p7210 a b)) (p12488 a b)) rfl
theorem p47699 : (c3782 a b) * TCGen.eval a b TCGen.A = (c8951 a b) := tc_inv a b (p47698 a b)
theorem p47700 : (c1455 a b) * TCGen.eval a b TCGen.A = (c8224 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p1238 a b)) (p6329 a b)) (p8049 a b)) (p8053 a b)) (p39527 a b)) (p39529 a b)) (p19173 a b)) (p45728 a b)) (p42477 a b)) (p4354 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p1237 a b)) (p47266 a b)) (p47271 a b)) (p42047 a b)) (p42045 a b)) rfl
theorem p47701 : (c8224 a b) * TCGen.eval a b TCGen.a = (c1455 a b) := tc_inv a b (p47700 a b)
theorem p47702 : (c8347 a b) * TCGen.eval a b TCGen.b = (c8952 a b) := rfl
theorem p47703 : (c8952 a b) * TCGen.eval a b TCGen.B = (c8347 a b) := tc_inv a b (p47702 a b)
theorem p47704 : (c8952 a b) * TCGen.eval a b TCGen.A = (c8953 a b) := rfl
theorem p47705 : (c8953 a b) * TCGen.eval a b TCGen.a = (c8952 a b) := tc_inv a b (p47704 a b)
theorem p47706 : (c8953 a b) * TCGen.eval a b TCGen.B = (c3462 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p1238 a b)) (p6329 a b)) (p8049 a b)) (p8047 a b)) (p42789 a b)) (p47702 a b)) (p47704 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c453 a b)) (p7117 a b)) (p7065 a b)) (p7067 a b)) (p47460 a b)) (p2508 a b)) (p22282 a b)) (p22438 a b)) (p22444 a b)) rfl
theorem p47707 : (c3462 a b) * TCGen.eval a b TCGen.b = (c8953 a b) := tc_inv a b (p47706 a b)
theorem p47708 : (c8941 a b) * TCGen.eval a b TCGen.B = (c8954 a b) := rfl
theorem p47709 : (c8954 a b) * TCGen.eval a b TCGen.b = (c8941 a b) := tc_inv a b (p47708 a b)
theorem p47710 : (c8954 a b) * TCGen.eval a b TCGen.a = (c3033 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c454 a b)) (p7135 a b)) (p47439 a b)) (p47064 a b)) (p47066 a b)) (p47668 a b)) (p47708 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c454 a b)) (p6329 a b)) (p8049 a b)) (p22404 a b)) (p9960 a b)) (p9958 a b)) rfl
theorem p47711 : (c3033 a b) * TCGen.eval a b TCGen.A = (c8954 a b) := tc_inv a b (p47710 a b)
theorem p47712 : (c8885 a b) * TCGen.eval a b TCGen.B = (c8955 a b) := rfl
theorem p47714 : (c8955 a b) * TCGen.eval a b TCGen.A = (c8956 a b) := rfl
theorem p47715 : (c8956 a b) * TCGen.eval a b TCGen.a = (c8955 a b) := tc_inv a b (p47714 a b)
theorem p47716 : (c8955 a b) * TCGen.eval a b TCGen.a = (c2256 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c454 a b)) (p7135 a b)) (p47439 a b)) (p47064 a b)) (p47370 a b)) (p47369 a b)) (p47066 a b)) (p47712 a b)) (p47714 a b)) (p47715 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c454 a b)) (p7135 a b)) (p7137 a b)) (p7139 a b)) (p47524 a b)) (p47525 a b)) (p7141 a b)) rfl
theorem p47718 : (c8928 a b) * TCGen.eval a b TCGen.a = (c3507 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c454 a b)) (p7135 a b)) (p47439 a b)) (p47064 a b)) (p47401 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c454 a b)) (p6329 a b)) (p7381 a b)) (p7374 a b)) (p1537 a b)) (p1638 a b)) (p3929 a b)) (p19515 a b)) (p3742 a b)) (p29596 a b)) (p29573 a b)) (p11380 a b)) rfl
theorem p47719 : (c8928 a b) = (c3508 a b) := tc_col_i a b (p47718 a b) (p11377 a b) rfl
theorem p47720 : (c3508 a b) = (c8928 a b) := tc_sym (p47719 a b)
theorem p47721 : (c8928 a b) = (c3508 a b) := tc_sym (p47720 a b)
theorem p47722 : (c3508 a b) = (c8928 a b) := tc_sym (p47721 a b)
theorem p47723 : (c3668 a b) = (c8884 a b) := tc_col a b (p47722 a b) (p12191 a b) (p47400 a b)
theorem p47724 : (c8884 a b) = (c3668 a b) := tc_sym (p47723 a b)
theorem p47725 : (c3508 a b) = (c8928 a b) := tc_sym (p47721 a b)
theorem p47726 : (c3689 a b) = (c8927 a b) := tc_col a b (p47725 a b) (p12238 a b) (p47399 a b)
theorem p47727 : (c8927 a b) = (c3689 a b) := tc_sym (p47726 a b)
theorem p47728 : (c3668 a b) = (c8884 a b) := tc_sym (p47724 a b)
theorem p47729 : (c3684 a b) = (c8885 a b) := tc_col a b (p47728 a b) (p12226 a b) (p47066 a b)
theorem p47730 : (c8885 a b) = (c3684 a b) := tc_sym (p47729 a b)
theorem p47731 : (c3668 a b) = (c8884 a b) := tc_sym (p47724 a b)
theorem p47732 : (c3666 a b) = (c8922 a b) := tc_col a b (p47731 a b) (p12189 a b) (p47370 a b)
theorem p47733 : (c8922 a b) = (c3666 a b) := tc_sym (p47732 a b)
theorem p47734 : (c3668 a b) = (c8884 a b) := tc_sym (p47724 a b)
theorem p47735 : (c3668 a b) * TCGen.eval a b TCGen.b = (c2245 a b) := tc_cong a b (p47734 a b) (p47065 a b) rfl
theorem p47736 : (c2245 a b) * TCGen.eval a b TCGen.B = (c3668 a b) := tc_inv a b (p47735 a b)
theorem p47737 : (c3689 a b) = (c8927 a b) := tc_sym (p47727 a b)
theorem p47738 : (c8435 a b) = (c8926 a b) := tc_col a b (p47737 a b) (p47059 a b) (p47397 a b)
theorem p47739 : (c8926 a b) = (c8435 a b) := tc_sym (p47738 a b)
theorem p47740 : (c3684 a b) = (c8885 a b) := tc_sym (p47730 a b)
theorem p47741 : (c3684 a b) * TCGen.eval a b TCGen.a = (c8941 a b) := tc_cong a b (p47740 a b) (p47668 a b) rfl
theorem p47742 : (c8941 a b) * TCGen.eval a b TCGen.A = (c3684 a b) := tc_inv a b (p47741 a b)
theorem p47743 : (c3684 a b) = (c8885 a b) := tc_sym (p47730 a b)
theorem p47744 : (c3685 a b) = (c8886 a b) := tc_col a b (p47743 a b) (p12228 a b) (p47068 a b)
theorem p47745 : (c8886 a b) = (c3685 a b) := tc_sym (p47744 a b)
theorem p47746 : (c3684 a b) = (c8885 a b) := tc_sym (p47730 a b)
theorem p47747 : (c3684 a b) * TCGen.eval a b TCGen.B = (c8955 a b) := tc_cong a b (p47746 a b) (p47712 a b) rfl
theorem p47748 : (c8955 a b) * TCGen.eval a b TCGen.b = (c3684 a b) := tc_inv a b (p47747 a b)
theorem p47749 : (c3666 a b) = (c8922 a b) := tc_sym (p47733 a b)
theorem p47750 : (c1534 a b) = (c8921 a b) := tc_col a b (p47749 a b) (p12185 a b) (p47368 a b)
theorem p47751 : (c8921 a b) = (c1534 a b) := tc_sym (p47750 a b)
theorem p47752 : (c8435 a b) = (c8926 a b) := tc_sym (p47739 a b)
theorem p47753 : (c8934 a b) = (c8925 a b) := tc_col a b (p47752 a b) (p47414 a b) (p47395 a b)
theorem p47754 : (c8925 a b) = (c8934 a b) := tc_sym (p47753 a b)
theorem p47755 : (c8934 a b) = (c8925 a b) := tc_sym (p47754 a b)
theorem p47756 : (c3685 a b) = (c8886 a b) := tc_sym (p47745 a b)
theorem p47757 : (c3686 a b) = (c5166 a b) := tc_col a b (p47756 a b) (p12230 a b) (p47070 a b)
theorem p47758 : (c5166 a b) = (c3686 a b) := tc_sym (p47757 a b)
theorem p47759 : (c1534 a b) = (c8921 a b) := tc_sym (p47751 a b)
theorem p47760 : (c1422 a b) = (c8920 a b) := tc_col a b (p47759 a b) (p11848 a b) (p47366 a b)
theorem p47761 : (c8920 a b) = (c1422 a b) := tc_sym (p47760 a b)
theorem p47762 : (c8925 a b) = (c8934 a b) := tc_sym (p47755 a b)
theorem p47763 : (c8925 a b) * TCGen.eval a b TCGen.b = (c8435 a b) := tc_cong a b (p47762 a b) (p47415 a b) rfl
theorem p47764 : (c8435 a b) * TCGen.eval a b TCGen.B = (c8925 a b) := tc_inv a b (p47763 a b)
theorem p47765 : (c3686 a b) = (c5166 a b) := tc_sym (p47758 a b)
theorem p47766 : (c3686 a b) * TCGen.eval a b TCGen.A = (c1617 a b) := tc_cong a b (p47765 a b) (p18507 a b) rfl
theorem p47767 : (c1617 a b) * TCGen.eval a b TCGen.a = (c3686 a b) := tc_inv a b (p47766 a b)
theorem p47768 : (c3686 a b) = (c5166 a b) := tc_sym (p47758 a b)
theorem p47769 : (c3686 a b) * TCGen.eval a b TCGen.B = (c4085 a b) := tc_cong a b (p47768 a b) (p44464 a b) rfl
theorem p47770 : (c4085 a b) * TCGen.eval a b TCGen.b = (c3686 a b) := tc_inv a b (p47769 a b)
theorem p47771 : (c1422 a b) = (c8920 a b) := tc_sym (p47761 a b)
theorem p47772 : (c3669 a b) = (c8919 a b) := tc_col a b (p47771 a b) (p12192 a b) (p47364 a b)
theorem p47773 : (c8919 a b) = (c3669 a b) := tc_sym (p47772 a b)
theorem p47774 : (c3669 a b) = (c8919 a b) := tc_sym (p47773 a b)
theorem p47775 : (c4069 a b) = (c8918 a b) := tc_col a b (p47774 a b) (p13872 a b) (p47362 a b)
theorem p47776 : (c8918 a b) = (c4069 a b) := tc_sym (p47775 a b)
theorem p47777 : (c4069 a b) = (c8918 a b) := tc_sym (p47776 a b)
theorem p47778 : (c4069 a b) * TCGen.eval a b TCGen.b = (c8917 a b) := tc_cong a b (p47777 a b) (p47360 a b) rfl
theorem p47779 : (c8917 a b) * TCGen.eval a b TCGen.B = (c4069 a b) := tc_inv a b (p47778 a b)
theorem p47780 : (c8028 a b) * TCGen.eval a b TCGen.b = (c8957 a b) := rfl
theorem p47782 : (c8957 a b) * TCGen.eval a b TCGen.a = (c8958 a b) := rfl
theorem p47783 : (c8958 a b) * TCGen.eval a b TCGen.A = (c8957 a b) := tc_inv a b (p47782 a b)
theorem p47784 : (c8958 a b) * TCGen.eval a b TCGen.B = (c8959 a b) := rfl
theorem p47785 : (c8959 a b) * TCGen.eval a b TCGen.b = (c8958 a b) := tc_inv a b (p47784 a b)
theorem p47786 : (c8959 a b) * TCGen.eval a b TCGen.a = (c7201 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c454 a b)) (p7135 a b)) (p7137 a b)) (p39184 a b)) (p47537 a b)) (p40080 a b)) (p47780 a b)) (p47782 a b)) (p47784 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c454 a b)) (p6329 a b)) (p8049 a b)) (p8047 a b)) (p42683 a b)) (p21247 a b)) (p30548 a b)) (p30546 a b)) rfl
theorem p47787 : (c7201 a b) * TCGen.eval a b TCGen.A = (c8959 a b) := tc_inv a b (p47786 a b)
theorem p47788 : (c8937 a b) * TCGen.eval a b TCGen.b = (c8960 a b) := rfl
theorem p47789 : (c8960 a b) * TCGen.eval a b TCGen.B = (c8937 a b) := tc_inv a b (p47788 a b)
theorem p47790 : (c8960 a b) * TCGen.eval a b TCGen.b = (c8961 a b) := rfl
theorem p47791 : (c8961 a b) * TCGen.eval a b TCGen.B = (c8960 a b) := tc_inv a b (p47790 a b)
theorem p47792 : (c8961 a b) * TCGen.eval a b TCGen.b = (c8947 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c454 a b)) (p7135 a b)) (p7137 a b)) (p9674 a b)) (p9679 a b)) (p47630 a b)) (p47788 a b)) (p47790 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c454 a b)) (p1240 a b)) (p7378 a b)) (p7380 a b)) (p8049 a b)) (p8047 a b)) (p8045 a b)) (p8050 a b)) (p47689 a b)) rfl
theorem p47793 : (c8947 a b) * TCGen.eval a b TCGen.B = (c8961 a b) := tc_inv a b (p47792 a b)
theorem p47794 : (c2323 a b) * TCGen.eval a b TCGen.a = (c8962 a b) := rfl
theorem p47795 : (c8962 a b) * TCGen.eval a b TCGen.A = (c2323 a b) := tc_inv a b (p47794 a b)
theorem p47796 : (c8962 a b) * TCGen.eval a b TCGen.b = (c8963 a b) := rfl
theorem p47797 : (c8963 a b) * TCGen.eval a b TCGen.B = (c8962 a b) := tc_inv a b (p47796 a b)
theorem p47798 : (c8963 a b) * TCGen.eval a b TCGen.a = (c8337 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c455 a b)) (p1242 a b)) (p1377 a b)) (p1379 a b)) (p7368 a b)) (p4511 a b)) (p7450 a b)) (p47794 a b)) (p47796 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c455 a b)) (p7378 a b)) (p7374 a b)) (p1537 a b)) (p1388 a b)) (p9565 a b)) (p14046 a b)) (p42759 a b)) rfl
theorem p47799 : (c8337 a b) * TCGen.eval a b TCGen.A = (c8963 a b) := tc_inv a b (p47798 a b)
theorem p47800 : (c4519 a b) * TCGen.eval a b TCGen.b = (c8964 a b) := rfl
theorem p47801 : (c8964 a b) * TCGen.eval a b TCGen.B = (c4519 a b) := tc_inv a b (p47800 a b)
theorem p47802 : (c8964 a b) * TCGen.eval a b TCGen.b = (c8965 a b) := rfl
theorem p47804 : (c8965 a b) * TCGen.eval a b TCGen.a = (c8966 a b) := rfl
theorem p47806 : (c8966 a b) * TCGen.eval a b TCGen.a = (c8967 a b) := rfl
theorem p47808 : (c8967 a b) * TCGen.eval a b TCGen.b = (c8968 a b) := rfl
theorem p47810 : (c8968 a b) * TCGen.eval a b TCGen.b = (c3035 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c455 a b)) (p1242 a b)) (p1377 a b)) (p38638 a b)) (p3384 a b)) (p38668 a b)) (p42087 a b)) (p47800 a b)) (p47802 a b)) (p47804 a b)) (p47806 a b)) (p47808 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c455 a b)) (p7378 a b)) (p7380 a b)) (p8049 a b)) (p22404 a b)) rfl
theorem p47812 : (c4519 a b) * TCGen.eval a b TCGen.B = (c8969 a b) := rfl
theorem p47813 : (c8969 a b) * TCGen.eval a b TCGen.b = (c4519 a b) := tc_inv a b (p47812 a b)
theorem p47814 : (c8969 a b) * TCGen.eval a b TCGen.B = (c8970 a b) := rfl
theorem p47816 : (c8970 a b) * TCGen.eval a b TCGen.a = (c8971 a b) := rfl
theorem p47818 : (c8971 a b) * TCGen.eval a b TCGen.a = (c8972 a b) := rfl
theorem p47820 : (c8972 a b) * TCGen.eval a b TCGen.B = (c3034 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c455 a b)) (p1242 a b)) (p1377 a b)) (p7119 a b)) (p38675 a b)) (p38668 a b)) (p42087 a b)) (p47812 a b)) (p47814 a b)) (p47816 a b)) (p47818 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c455 a b)) (p1241 a b)) (p6329 a b)) (p8049 a b)) (p22404 a b)) (p9960 a b)) rfl
theorem p47822 : (c5351 a b) * TCGen.eval a b TCGen.b = (c8973 a b) := rfl
theorem p47823 : (c8973 a b) * TCGen.eval a b TCGen.B = (c5351 a b) := tc_inv a b (p47822 a b)
theorem p47824 : (c8973 a b) * TCGen.eval a b TCGen.a = (c5813 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p13661 a b)) (p13671 a b)) (p46038 a b)) (p20498 a b)) (p20500 a b)) (p47822 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p41568 a b)) (p6169 a b)) (p6167 a b)) (p6165 a b)) (p23269 a b)) rfl
theorem p47825 : (c5813 a b) * TCGen.eval a b TCGen.A = (c8973 a b) := tc_inv a b (p47824 a b)
theorem p47826 : (c5350 a b) * TCGen.eval a b TCGen.B = (c8974 a b) := rfl
theorem p47827 : (c8974 a b) * TCGen.eval a b TCGen.b = (c5350 a b) := tc_inv a b (p47826 a b)
theorem p47828 : (c8974 a b) * TCGen.eval a b TCGen.B = (c8975 a b) := rfl
theorem p47829 : (c8975 a b) * TCGen.eval a b TCGen.b = (c8974 a b) := tc_inv a b (p47828 a b)
theorem p47830 : (c8975 a b) * TCGen.eval a b TCGen.a = (c8976 a b) := rfl
theorem p47831 : (c8976 a b) * TCGen.eval a b TCGen.A = (c8975 a b) := tc_inv a b (p47830 a b)
theorem p47832 : (c8976 a b) * TCGen.eval a b TCGen.B = (c8977 a b) := rfl
theorem p47833 : (c8977 a b) * TCGen.eval a b TCGen.b = (c8976 a b) := tc_inv a b (p47832 a b)
theorem p47834 : (c8977 a b) * TCGen.eval a b TCGen.B = (c1987 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p13661 a b)) (p2998 a b)) (p46035 a b)) (p20498 a b)) (p47826 a b)) (p47828 a b)) (p47830 a b)) (p47832 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p1246 a b)) (p46114 a b)) (p6167 a b)) rfl
theorem p47835 : (c1987 a b) * TCGen.eval a b TCGen.b = (c8977 a b) := tc_inv a b (p47834 a b)
theorem p47836 : (c8723 a b) * TCGen.eval a b TCGen.a = (c8386 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p13661 a b)) (p1203 a b)) (p1204 a b)) (p10395 a b)) (p10390 a b)) (p10273 a b)) (p43670 a b)) (p10564 a b)) (p45902 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p41568 a b)) (p6170 a b)) (p17179 a b)) (p6972 a b)) (p44052 a b)) (p43031 a b)) rfl
theorem p47837 : (c8723 a b) = (c5615 a b) := tc_col_i a b (p47836 a b) (p43029 a b) rfl
theorem p47838 : (c5615 a b) = (c8723 a b) := tc_sym (p47837 a b)
theorem p47839 : (c8723 a b) = (c5615 a b) := tc_sym (p47838 a b)
theorem p47840 : (c5615 a b) = (c8723 a b) := tc_sym (p47839 a b)
theorem p47841 : (c5615 a b) * TCGen.eval a b TCGen.A = (c2425 a b) := tc_cong a b (p47840 a b) (p45903 a b) rfl
theorem p47842 : (c2425 a b) * TCGen.eval a b TCGen.a = (c5615 a b) := tc_inv a b (p47841 a b)
theorem p47843 : (c5615 a b) = (c8723 a b) := tc_sym (p47839 a b)
theorem p47844 : (c5614 a b) = (c8724 a b) := tc_col a b (p47843 a b) (p21933 a b) (p45904 a b)
theorem p47845 : (c8724 a b) = (c5614 a b) := tc_sym (p47844 a b)
theorem p47846 : (c5614 a b) = (c8724 a b) := tc_sym (p47845 a b)
theorem p47847 : (c5613 a b) = (c8725 a b) := tc_col a b (p47846 a b) (p21931 a b) (p45906 a b)
theorem p47848 : (c8725 a b) = (c5613 a b) := tc_sym (p47847 a b)
theorem p47849 : (c5613 a b) = (c8725 a b) := tc_sym (p47848 a b)
theorem p47850 : (c5613 a b) * TCGen.eval a b TCGen.b = (c8726 a b) := tc_cong a b (p47849 a b) (p45908 a b) rfl
theorem p47852 : (c6103 a b) * TCGen.eval a b TCGen.a = (c8978 a b) := rfl
theorem p47853 : (c8978 a b) * TCGen.eval a b TCGen.A = (c6103 a b) := tc_inv a b (p47852 a b)
theorem p47854 : (c8978 a b) * TCGen.eval a b TCGen.b = (c8979 a b) := rfl
theorem p47856 : (c8979 a b) * TCGen.eval a b TCGen.b = (c714 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p13661 a b)) (p1203 a b)) (p1201 a b)) (p5693 a b)) (p19933 a b)) (p15139 a b)) (p42158 a b)) (p42145 a b)) (p24372 a b)) (p47852 a b)) (p47854 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p41568 a b)) (p6169 a b)) (p6167 a b)) (p23246 a b)) rfl
theorem p47857 : (c714 a b) * TCGen.eval a b TCGen.B = (c8979 a b) := tc_inv a b (p47856 a b)
theorem p47858 : (c8978 a b) * TCGen.eval a b TCGen.B = (c715 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p13661 a b)) (p1203 a b)) (p10409 a b)) (p5696 a b)) (p19933 a b)) (p15139 a b)) (p15137 a b)) (p35734 a b)) (p24372 a b)) (p47852 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p1246 a b)) (p46114 a b)) (p6167 a b)) (p23246 a b)) (p2123 a b)) rfl
theorem p47859 : (c715 a b) * TCGen.eval a b TCGen.b = (c8978 a b) := tc_inv a b (p47858 a b)
theorem p47860 : (c8558 a b) * TCGen.eval a b TCGen.a = (c8980 a b) := rfl
theorem p47861 : (c8980 a b) * TCGen.eval a b TCGen.A = (c8558 a b) := tc_inv a b (p47860 a b)
theorem p47862 : (c8980 a b) * TCGen.eval a b TCGen.b = (c8981 a b) := rfl
theorem p47863 : (c8981 a b) * TCGen.eval a b TCGen.B = (c8980 a b) := tc_inv a b (p47862 a b)
theorem p47864 : (c8981 a b) * TCGen.eval a b TCGen.a = (c8982 a b) := rfl
theorem p47865 : (c8982 a b) * TCGen.eval a b TCGen.A = (c8981 a b) := tc_inv a b (p47864 a b)
theorem p47866 : (c8982 a b) * TCGen.eval a b TCGen.B = (c8983 a b) := rfl
theorem p47867 : (c8983 a b) * TCGen.eval a b TCGen.b = (c8982 a b) := tc_inv a b (p47866 a b)
theorem p47868 : (c8983 a b) * TCGen.eval a b TCGen.a = (c576 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p13661 a b)) (p13671 a b)) (p10215 a b)) (p46026 a b)) (p45270 a b)) (p15112 a b)) (p15114 a b)) (p44780 a b)) (p47860 a b)) (p47862 a b)) (p47864 a b)) (p47866 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p1246 a b)) (p1248 a b)) (p46185 a b)) rfl
theorem p47869 : (c576 a b) * TCGen.eval a b TCGen.A = (c8983 a b) := tc_inv a b (p47868 a b)
theorem p47870 : (c8075 a b) * TCGen.eval a b TCGen.A = (c8984 a b) := rfl
theorem p47871 : (c8984 a b) * TCGen.eval a b TCGen.a = (c8075 a b) := tc_inv a b (p47870 a b)
theorem p47872 : (c8984 a b) * TCGen.eval a b TCGen.b = (c8985 a b) := rfl
theorem p47873 : (c8985 a b) * TCGen.eval a b TCGen.B = (c8984 a b) := tc_inv a b (p47872 a b)
theorem p47874 : (c8985 a b) * TCGen.eval a b TCGen.a = (c8986 a b) := rfl
theorem p47875 : (c8986 a b) * TCGen.eval a b TCGen.A = (c8985 a b) := tc_inv a b (p47874 a b)
theorem p47876 : (c8986 a b) * TCGen.eval a b TCGen.b = (c8987 a b) := rfl
theorem p47877 : (c8987 a b) * TCGen.eval a b TCGen.B = (c8986 a b) := tc_inv a b (p47876 a b)
theorem p47878 : (c8987 a b) * TCGen.eval a b TCGen.A = (c8988 a b) := rfl
theorem p47879 : (c8988 a b) * TCGen.eval a b TCGen.a = (c8987 a b) := tc_inv a b (p47878 a b)
theorem p47880 : (c8988 a b) * TCGen.eval a b TCGen.b = (c8386 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p13661 a b)) (p13671 a b)) (p13667 a b)) (p45965 a b)) (p45968 a b)) (p40833 a b)) (p47870 a b)) (p47872 a b)) (p47874 a b)) (p47876 a b)) (p47878 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p41568 a b)) (p41648 a b)) (p44052 a b)) (p43031 a b)) rfl
theorem p47881 : (c8386 a b) * TCGen.eval a b TCGen.B = (c8988 a b) := tc_inv a b (p47880 a b)
theorem p47882 : (c1740 a b) * TCGen.eval a b TCGen.a = (c1619 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p13661 a b)) (p13671 a b)) (p13667 a b)) (p42965 a b)) (p44458 a b)) (p14030 a b)) (p14028 a b)) (p41543 a b)) (p46062 a b)) (p46064 a b)) (p43115 a b)) (p5401 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p1246 a b)) (p10269 a b)) (p46136 a b)) rfl
theorem p47883 : (c1619 a b) * TCGen.eval a b TCGen.A = (c1740 a b) := tc_inv a b (p47882 a b)
theorem p47884 : (c1002 a b) * TCGen.eval a b TCGen.b = (c4598 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p13661 a b)) (p13671 a b)) (p46038 a b)) (p46034 a b)) (p2996 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c456 a b)) (p41568 a b)) (p6169 a b)) (p46115 a b)) (p1248 a b)) (p46185 a b)) (p1674 a b)) (p46863 a b)) (p11919 a b)) (p10849 a b)) (p30523 a b)) rfl
theorem p47885 : (c4598 a b) * TCGen.eval a b TCGen.B = (c1002 a b) := tc_inv a b (p47884 a b)
theorem p47886 : (c1620 a b) * TCGen.eval a b TCGen.B = (c8989 a b) := rfl
theorem p47887 : (c8989 a b) * TCGen.eval a b TCGen.b = (c1620 a b) := tc_inv a b (p47886 a b)
theorem p47888 : (c8989 a b) * TCGen.eval a b TCGen.a = (c8977 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c457 a b)) (p10269 a b)) (p46136 a b)) (p5020 a b)) (p47886 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c457 a b)) (p46114 a b)) (p6167 a b)) (p47835 a b)) rfl
theorem p47889 : (c8977 a b) * TCGen.eval a b TCGen.A = (c8989 a b) := tc_inv a b (p47888 a b)
theorem p47890 : (c1618 a b) * TCGen.eval a b TCGen.A = (c8990 a b) := rfl
theorem p47891 : (c8990 a b) * TCGen.eval a b TCGen.a = (c1618 a b) := tc_inv a b (p47890 a b)
theorem p47893 : (c1617 a b) * TCGen.eval a b TCGen.b = (c8991 a b) := rfl
theorem p47894 : (c8991 a b) * TCGen.eval a b TCGen.B = (c1617 a b) := tc_inv a b (p47893 a b)
theorem p47895 : (c8991 a b) * TCGen.eval a b TCGen.b = (c1822 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c457 a b)) (p10269 a b)) (p3726 a b)) (p46145 a b)) (p5017 a b)) (p47893 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c457 a b)) (p1247 a b)) (p41568 a b)) (p6170 a b)) (p41729 a b)) (p17404 a b)) (p37043 a b)) rfl
theorem p47896 : (c1822 a b) * TCGen.eval a b TCGen.B = (c8991 a b) := tc_inv a b (p47895 a b)
theorem p47897 : (c577 a b) * TCGen.eval a b TCGen.a = (c8992 a b) := rfl
theorem p47898 : (c8992 a b) * TCGen.eval a b TCGen.A = (c577 a b) := tc_inv a b (p47897 a b)
theorem p47899 : (c8992 a b) * TCGen.eval a b TCGen.a = (c8993 a b) := rfl
theorem p47901 : (c8993 a b) * TCGen.eval a b TCGen.B = (c8994 a b) := rfl
theorem p47903 : (c8994 a b) * TCGen.eval a b TCGen.a = (c8995 a b) := rfl
theorem p47904 : (c8995 a b) * TCGen.eval a b TCGen.A = (c8994 a b) := tc_inv a b (p47903 a b)
theorem p47905 : (c8995 a b) * TCGen.eval a b TCGen.a = (c8996 a b) := rfl
theorem p47906 : (c8996 a b) * TCGen.eval a b TCGen.A = (c8995 a b) := tc_inv a b (p47905 a b)
theorem p47907 : (c8996 a b) * TCGen.eval a b TCGen.a = (c8997 a b) := rfl
theorem p47908 : (c8997 a b) * TCGen.eval a b TCGen.A = (c8996 a b) := tc_inv a b (p47907 a b)
theorem p47909 : (c8997 a b) * TCGen.eval a b TCGen.B = (c713 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c457 a b)) (p10269 a b)) (p3725 a b)) (p11161 a b)) (p46185 a b)) (p1675 a b)) (p47897 a b)) (p47899 a b)) (p47901 a b)) (p47903 a b)) (p47905 a b)) (p47907 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c457 a b)) (p46114 a b)) (p6167 a b)) (p23246 a b)) (p2122 a b)) rfl
theorem p47910 : (c713 a b) * TCGen.eval a b TCGen.b = (c8997 a b) := tc_inv a b (p47909 a b)
theorem p47911 : (c2733 a b) * TCGen.eval a b TCGen.b = (c8998 a b) := rfl
theorem p47912 : (c8998 a b) * TCGen.eval a b TCGen.B = (c2733 a b) := tc_inv a b (p47911 a b)
theorem p47913 : (c8998 a b) * TCGen.eval a b TCGen.A = (c8999 a b) := rfl
theorem p47914 : (c8999 a b) * TCGen.eval a b TCGen.a = (c8998 a b) := tc_inv a b (p47913 a b)
theorem p47915 : (c8998 a b) * TCGen.eval a b TCGen.a = (c9000 a b) := rfl
theorem p47916 : (c9000 a b) * TCGen.eval a b TCGen.A = (c8998 a b) := tc_inv a b (p47915 a b)
theorem p47917 : (c9000 a b) * TCGen.eval a b TCGen.b = (c1740 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c457 a b)) (p10269 a b)) (p3725 a b)) (p46880 a b)) (p9293 a b)) (p9292 a b)) (p46876 a b)) (p47911 a b)) (p47913 a b)) (p47914 a b)) (p47915 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c457 a b)) (p10269 a b)) (p46136 a b)) (p47883 a b)) (p5399 a b)) (p5398 a b)) rfl
theorem p47918 : (c1740 a b) * TCGen.eval a b TCGen.B = (c9000 a b) := tc_inv a b (p47917 a b)
theorem p47919 : (c1380 a b) * TCGen.eval a b TCGen.A = (c9001 a b) := rfl
theorem p47920 : (c9001 a b) * TCGen.eval a b TCGen.a = (c1380 a b) := tc_inv a b (p47919 a b)
theorem p47922 : (c1379 a b) * TCGen.eval a b TCGen.a = (c9002 a b) := rfl
theorem p47923 : (c9002 a b) * TCGen.eval a b TCGen.A = (c1379 a b) := tc_inv a b (p47922 a b)
theorem p47924 : (c9002 a b) * TCGen.eval a b TCGen.b = (c9003 a b) := rfl
theorem p47925 : (c9003 a b) * TCGen.eval a b TCGen.B = (c9002 a b) := tc_inv a b (p47924 a b)
theorem p47926 : (c9003 a b) * TCGen.eval a b TCGen.A = (c9004 a b) := rfl
theorem p47927 : (c9004 a b) * TCGen.eval a b TCGen.a = (c9003 a b) := tc_inv a b (p47926 a b)
theorem p47928 : (c9004 a b) * TCGen.eval a b TCGen.b = (c4483 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c457 a b)) (p10269 a b)) (p3726 a b)) (p13719 a b)) (p4127 a b)) (p47922 a b)) (p47924 a b)) (p47926 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c457 a b)) (p1247 a b)) (p13661 a b)) (p2998 a b)) (p43215 a b)) (p42053 a b)) (p45395 a b)) (p12786 a b)) (p46296 a b)) rfl
theorem p47929 : (c4483 a b) * TCGen.eval a b TCGen.B = (c9004 a b) := tc_inv a b (p47928 a b)
theorem p47930 : (c7481 a b) * TCGen.eval a b TCGen.a = (c8481 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c457 a b)) (p10269 a b)) (p3726 a b)) (p13719 a b)) (p13745 a b)) (p13741 a b)) (p35945 a b)) (p15450 a b)) (p15639 a b)) (p14027 a b)) (p43833 a b)) (p33143 a b)) (p33141 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c457 a b)) (p46114 a b)) (p46109 a b)) (p46128 a b)) rfl
theorem p47931 : (c8481 a b) * TCGen.eval a b TCGen.A = (c7481 a b) := tc_inv a b (p47930 a b)
theorem p47932 : (c1621 a b) * TCGen.eval a b TCGen.b = (c9005 a b) := rfl
theorem p47933 : (c9005 a b) * TCGen.eval a b TCGen.B = (c1621 a b) := tc_inv a b (p47932 a b)
theorem p47934 : (c9005 a b) * TCGen.eval a b TCGen.b = (c9006 a b) := rfl
theorem p47935 : (c9006 a b) * TCGen.eval a b TCGen.B = (c9005 a b) := tc_inv a b (p47934 a b)
theorem p47936 : (c9006 a b) * TCGen.eval a b TCGen.a = (c9007 a b) := rfl
theorem p47937 : (c9007 a b) * TCGen.eval a b TCGen.A = (c9006 a b) := tc_inv a b (p47936 a b)
theorem p47938 : (c9007 a b) * TCGen.eval a b TCGen.b = (c5813 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c457 a b)) (p10269 a b)) (p3726 a b)) (p46145 a b)) (p5018 a b)) (p5020 a b)) (p5022 a b)) (p47932 a b)) (p47934 a b)) (p47936 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c457 a b)) (p1247 a b)) (p41568 a b)) (p6169 a b)) (p6167 a b)) (p6165 a b)) (p23269 a b)) rfl
theorem p47939 : (c5813 a b) * TCGen.eval a b TCGen.B = (c9007 a b) := tc_inv a b (p47938 a b)
theorem p47940 : (c1620 a b) * TCGen.eval a b TCGen.a = (c9008 a b) := rfl
theorem p47941 : (c9008 a b) * TCGen.eval a b TCGen.A = (c1620 a b) := tc_inv a b (p47940 a b)
theorem p47942 : (c8977 a b) * TCGen.eval a b TCGen.a = (c9009 a b) := rfl
theorem p47945 : (c8989 a b) * TCGen.eval a b TCGen.B = (c9010 a b) := rfl
theorem p47946 : (c9010 a b) * TCGen.eval a b TCGen.b = (c8989 a b) := tc_inv a b (p47945 a b)
theorem p47948 : (c5391 a b) * TCGen.eval a b TCGen.b = (c8983 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p1249 a b)) (p46114 a b)) (p46109 a b)) (p46126 a b)) (p20694 a b)) (path_step a b (path_step a b (path_nil a b (c458 a b)) (p46185 a b)) (p47869 a b)) rfl
theorem p47949 : (c8983 a b) * TCGen.eval a b TCGen.B = (c5391 a b) := tc_inv a b (p47948 a b)
theorem p47950 : (c8080 a b) * TCGen.eval a b TCGen.a = (c9011 a b) := rfl
theorem p47951 : (c9011 a b) * TCGen.eval a b TCGen.A = (c8080 a b) := tc_inv a b (p47950 a b)
theorem p47952 : (c9011 a b) * TCGen.eval a b TCGen.b = (c9012 a b) := rfl
theorem p47953 : (c9012 a b) * TCGen.eval a b TCGen.B = (c9011 a b) := tc_inv a b (p47952 a b)
theorem p47954 : (c9012 a b) * TCGen.eval a b TCGen.a = (c8983 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p1249 a b)) (p10269 a b)) (p3726 a b)) (p3728 a b)) (p9938 a b)) (p10240 a b)) (p40848 a b)) (p47950 a b)) (p47952 a b)) (path_step a b (path_step a b (path_nil a b (c458 a b)) (p46185 a b)) (p47869 a b)) rfl
theorem p47955 : (c8983 a b) * TCGen.eval a b TCGen.A = (c9012 a b) := tc_inv a b (p47954 a b)
theorem p47956 : (c9008 a b) * TCGen.eval a b TCGen.B = (c1738 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p1249 a b)) (p10269 a b)) (p46136 a b)) (p5020 a b)) (p47940 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p1250 a b)) (p11919 a b)) (p2992 a b)) (p11215 a b)) (p30617 a b)) (p5394 a b)) rfl
theorem p47957 : (c9008 a b) = (c1739 a b) := tc_col_i a b (p47956 a b) (p5396 a b) rfl
theorem p47958 : (c1739 a b) = (c9008 a b) := tc_sym (p47957 a b)
theorem p47959 : (c9008 a b) = (c1739 a b) := tc_sym (p47958 a b)
theorem p47960 : (c1739 a b) = (c9008 a b) := tc_sym (p47959 a b)
theorem p47961 : (c1739 a b) * TCGen.eval a b TCGen.A = (c1620 a b) := tc_cong a b (p47960 a b) (p47941 a b) rfl
theorem p47962 : (c1620 a b) * TCGen.eval a b TCGen.a = (c1739 a b) := tc_inv a b (p47961 a b)
theorem p47963 : (c2422 a b) * TCGen.eval a b TCGen.b = (c9013 a b) := rfl
theorem p47964 : (c9013 a b) * TCGen.eval a b TCGen.B = (c2422 a b) := tc_inv a b (p47963 a b)
theorem p47965 : (c9013 a b) * TCGen.eval a b TCGen.b = (c9014 a b) := rfl
theorem p47966 : (c9014 a b) * TCGen.eval a b TCGen.B = (c9013 a b) := tc_inv a b (p47965 a b)
theorem p47967 : (c9014 a b) * TCGen.eval a b TCGen.a = (c575 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p1249 a b)) (p46114 a b)) (p6168 a b)) (p41648 a b)) (p6974 a b)) (p46186 a b)) (p7940 a b)) (p47963 a b)) (p47965 a b)) (path_step a b (path_step a b (path_nil a b (c458 a b)) (p46185 a b)) (p1674 a b)) rfl
theorem p47968 : (c575 a b) * TCGen.eval a b TCGen.A = (c9014 a b) := tc_inv a b (p47967 a b)
theorem p47969 : (c2421 a b) * TCGen.eval a b TCGen.B = (c9014 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p1249 a b)) (p1247 a b)) (p41568 a b)) (p41648 a b)) (p44052 a b)) (p7942 a b)) (p7940 a b)) (p7938 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p1250 a b)) (p46864 a b)) (p47968 a b)) rfl
theorem p47970 : (c9014 a b) * TCGen.eval a b TCGen.b = (c2421 a b) := tc_inv a b (p47969 a b)
theorem p47971 : (c2820 a b) * TCGen.eval a b TCGen.b = (c9015 a b) := rfl
theorem p47972 : (c9015 a b) * TCGen.eval a b TCGen.B = (c2820 a b) := tc_inv a b (p47971 a b)
theorem p47973 : (c9015 a b) * TCGen.eval a b TCGen.a = (c9016 a b) := rfl
theorem p47975 : (c9016 a b) * TCGen.eval a b TCGen.a = (c9017 a b) := rfl
theorem p47977 : (c9017 a b) * TCGen.eval a b TCGen.a = (c9018 a b) := rfl
theorem p47978 : (c9018 a b) * TCGen.eval a b TCGen.A = (c9017 a b) := tc_inv a b (p47977 a b)
theorem p47979 : (c9018 a b) * TCGen.eval a b TCGen.b = (c9019 a b) := rfl
theorem p47980 : (c9019 a b) * TCGen.eval a b TCGen.B = (c9018 a b) := tc_inv a b (p47979 a b)
theorem p47981 : (c9019 a b) * TCGen.eval a b TCGen.a = (c9012 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p1249 a b)) (p10269 a b)) (p3725 a b)) (p46880 a b)) (p46876 a b)) (p9061 a b)) (p40980 a b)) (p47971 a b)) (p47973 a b)) (p47975 a b)) (p47977 a b)) (p47979 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p46185 a b)) (p47869 a b)) (p47955 a b)) rfl
theorem p47982 : (c9012 a b) * TCGen.eval a b TCGen.A = (c9019 a b) := tc_inv a b (p47981 a b)
theorem p47983 : (c8116 a b) * TCGen.eval a b TCGen.a = (c9020 a b) := rfl
theorem p47984 : (c9020 a b) * TCGen.eval a b TCGen.A = (c8116 a b) := tc_inv a b (p47983 a b)
theorem p47985 : (c9020 a b) * TCGen.eval a b TCGen.b = (c9021 a b) := rfl
theorem p47986 : (c9021 a b) * TCGen.eval a b TCGen.B = (c9020 a b) := tc_inv a b (p47985 a b)
theorem p47987 : (c9021 a b) * TCGen.eval a b TCGen.b = (c9022 a b) := rfl
theorem p47988 : (c9022 a b) * TCGen.eval a b TCGen.B = (c9021 a b) := tc_inv a b (p47987 a b)
theorem p47989 : (c9022 a b) * TCGen.eval a b TCGen.a = (c9014 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p1249 a b)) (p10269 a b)) (p3726 a b)) (p46145 a b)) (p5017 a b)) (p47767 a b)) (p12232 a b)) (p41218 a b)) (p41220 a b)) (p47983 a b)) (p47985 a b)) (p47987 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p46185 a b)) (p1674 a b)) (p47968 a b)) rfl
theorem p47990 : (c9014 a b) * TCGen.eval a b TCGen.A = (c9022 a b) := tc_inv a b (p47989 a b)
theorem p47991 : (c8989 a b) * TCGen.eval a b TCGen.A = (c9023 a b) := rfl
theorem p47992 : (c9023 a b) * TCGen.eval a b TCGen.a = (c8989 a b) := tc_inv a b (p47991 a b)
theorem p47994 : (c4083 a b) * TCGen.eval a b TCGen.a = (c9024 a b) := rfl
theorem p47995 : (c9024 a b) * TCGen.eval a b TCGen.A = (c4083 a b) := tc_inv a b (p47994 a b)
theorem p47996 : (c9024 a b) * TCGen.eval a b TCGen.B = (c9025 a b) := rfl
theorem p47997 : (c9025 a b) * TCGen.eval a b TCGen.b = (c9024 a b) := tc_inv a b (p47996 a b)
theorem p47998 : (c9025 a b) * TCGen.eval a b TCGen.B = (c9022 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p1249 a b)) (p10269 a b)) (p46136 a b)) (p5019 a b)) (p5017 a b)) (p47767 a b)) (p47769 a b)) (p13910 a b)) (p13908 a b)) (p47994 a b)) (p47996 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p1250 a b)) (p46864 a b)) (p47968 a b)) (p47990 a b)) rfl
theorem p47999 : (c9022 a b) * TCGen.eval a b TCGen.b = (c9025 a b) := tc_inv a b (p47998 a b)
theorem p48000 : (c8480 a b) * TCGen.eval a b TCGen.b = (c5138 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p1249 a b)) (p46114 a b)) (p46109 a b)) (p46128 a b)) (p43895 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p1250 a b)) (p11919 a b)) (p10849 a b)) (p30520 a b)) (p15728 a b)) (p19664 a b)) (p19971 a b)) (p14883 a b)) (p14885 a b)) (p42653 a b)) rfl
theorem p48001 : (c8480 a b) = (c711 a b) := tc_col_i a b (p48000 a b) (p29166 a b) rfl
theorem p48002 : (c711 a b) = (c8480 a b) := tc_sym (p48001 a b)
theorem p48003 : (c8480 a b) = (c711 a b) := tc_sym (p48002 a b)
theorem p48004 : (c711 a b) = (c8480 a b) := tc_sym (p48003 a b)
theorem p48005 : (c712 a b) = (c8481 a b) := tc_col a b (p48004 a b) (p2117 a b) (p43894 a b)
theorem p48006 : (c8481 a b) = (c712 a b) := tc_sym (p48005 a b)
theorem p48007 : (c711 a b) = (c8480 a b) := tc_sym (p48003 a b)
theorem p48008 : (c710 a b) = (c8479 a b) := tc_col a b (p48007 a b) (p2116 a b) (p43893 a b)
theorem p48009 : (c8479 a b) = (c710 a b) := tc_sym (p48008 a b)
theorem p48010 : (c712 a b) = (c8481 a b) := tc_sym (p48006 a b)
theorem p48011 : (c5601 a b) = (c7481 a b) := tc_col a b (p48010 a b) (p21901 a b) (p47931 a b)
theorem p48012 : (c7481 a b) = (c5601 a b) := tc_sym (p48011 a b)
theorem p48013 : (c712 a b) = (c8481 a b) := tc_sym (p48006 a b)
theorem p48014 : (c713 a b) = (c8711 a b) := tc_col a b (p48013 a b) (p2119 a b) (p46129 a b)
theorem p48015 : (c8711 a b) = (c713 a b) := tc_sym (p48014 a b)
theorem p48016 : (c712 a b) = (c8481 a b) := tc_sym (p48006 a b)
theorem p48017 : (c712 a b) * TCGen.eval a b TCGen.B = (c5393 a b) := tc_cong a b (p48016 a b) (p43896 a b) rfl
theorem p48018 : (c5393 a b) * TCGen.eval a b TCGen.b = (c712 a b) := tc_inv a b (p48017 a b)
theorem p48019 : (c710 a b) = (c8479 a b) := tc_sym (p48009 a b)
theorem p48020 : (c693 a b) = (c8478 a b) := tc_col a b (p48019 a b) (p2114 a b) (p43891 a b)
theorem p48021 : (c8478 a b) = (c693 a b) := tc_sym (p48020 a b)
theorem p48022 : (c5601 a b) = (c7481 a b) := tc_sym (p48012 a b)
theorem p48023 : (c5601 a b) * TCGen.eval a b TCGen.b = (c7482 a b) := tc_cong a b (p48022 a b) (p33140 a b) rfl
theorem p48025 : (c5601 a b) = (c7481 a b) := tc_sym (p48012 a b)
theorem p48026 : (c5601 a b) * TCGen.eval a b TCGen.B = (c7480 a b) := tc_cong a b (p48025 a b) (p33139 a b) rfl
theorem p48028 : (c713 a b) = (c8711 a b) := tc_sym (p48015 a b)
theorem p48029 : (c714 a b) = (c8712 a b) := tc_col a b (p48028 a b) (p2121 a b) (p45874 a b)
theorem p48030 : (c8712 a b) = (c714 a b) := tc_sym (p48029 a b)
theorem p48031 : (c713 a b) = (c8711 a b) := tc_sym (p48015 a b)
theorem p48032 : (c713 a b) * TCGen.eval a b TCGen.A = (c1988 a b) := tc_cong a b (p48031 a b) (p46108 a b) rfl
theorem p48033 : (c1988 a b) * TCGen.eval a b TCGen.a = (c713 a b) := tc_inv a b (p48032 a b)
theorem p48034 : (c713 a b) = (c8711 a b) := tc_sym (p48015 a b)
theorem p48035 : (c8997 a b) = (c5392 a b) := tc_col a b (p48034 a b) (p47910 a b) (p46126 a b)
theorem p48036 : (c5392 a b) = (c8997 a b) := tc_sym (p48035 a b)
theorem p48037 : (c8997 a b) = (c5392 a b) := tc_sym (p48036 a b)
theorem p48038 : (c693 a b) = (c8478 a b) := tc_sym (p48021 a b)
theorem p48039 : (c2439 a b) = (c8477 a b) := tc_col a b (p48038 a b) (p18297 a b) (p43889 a b)
theorem p48040 : (c8477 a b) = (c2439 a b) := tc_sym (p48039 a b)
theorem p48041 : (c714 a b) = (c8712 a b) := tc_sym (p48030 a b)
theorem p48042 : (c715 a b) = (c8713 a b) := tc_col a b (p48041 a b) (p2123 a b) (p45876 a b)
theorem p48043 : (c8713 a b) = (c715 a b) := tc_sym (p48042 a b)
theorem p48044 : (c714 a b) = (c8712 a b) := tc_sym (p48030 a b)
theorem p48045 : (c8979 a b) = (c8718 a b) := tc_col a b (p48044 a b) (p47857 a b) (p46117 a b)
theorem p48046 : (c8718 a b) = (c8979 a b) := tc_sym (p48045 a b)
theorem p48047 : (c8979 a b) = (c8718 a b) := tc_sym (p48046 a b)
theorem p48048 : (c5392 a b) = (c8997 a b) := tc_sym (p48037 a b)
theorem p48049 : (c8165 a b) = (c8996 a b) := tc_col a b (p48048 a b) (p43935 a b) (p47908 a b)
theorem p48050 : (c8996 a b) = (c8165 a b) := tc_sym (p48049 a b)
theorem p48051 : (c5392 a b) = (c8997 a b) := tc_sym (p48037 a b)
theorem p48052 : (c5392 a b) * TCGen.eval a b TCGen.B = (c713 a b) := tc_cong a b (p48051 a b) (p47909 a b) rfl
theorem p48053 : (c713 a b) * TCGen.eval a b TCGen.b = (c5392 a b) := tc_inv a b (p48052 a b)
theorem p48054 : (c2439 a b) = (c8477 a b) := tc_sym (p48040 a b)
theorem p48055 : (c2376 a b) = (c8476 a b) := tc_col a b (p48054 a b) (p20857 a b) (p43887 a b)
theorem p48056 : (c8476 a b) = (c2376 a b) := tc_sym (p48055 a b)
theorem p48057 : (c715 a b) = (c8713 a b) := tc_sym (p48043 a b)
theorem p48058 : (c8978 a b) = (c8714 a b) := tc_col a b (p48057 a b) (p47859 a b) (p45878 a b)
theorem p48059 : (c8714 a b) = (c8978 a b) := tc_sym (p48058 a b)
theorem p48060 : (c8978 a b) = (c8714 a b) := tc_sym (p48059 a b)
theorem p48061 : (c8718 a b) = (c8979 a b) := tc_sym (p48047 a b)
theorem p48062 : (c8718 a b) * TCGen.eval a b TCGen.b = (c714 a b) := tc_cong a b (p48061 a b) (p47856 a b) rfl
theorem p48063 : (c714 a b) * TCGen.eval a b TCGen.B = (c8718 a b) := tc_inv a b (p48062 a b)
theorem p48064 : (c8165 a b) = (c8996 a b) := tc_sym (p48050 a b)
theorem p48065 : (c8164 a b) = (c8995 a b) := tc_col a b (p48064 a b) (p41698 a b) (p47906 a b)
theorem p48066 : (c8995 a b) = (c8164 a b) := tc_sym (p48065 a b)
theorem p48067 : (c2376 a b) = (c8476 a b) := tc_sym (p48056 a b)
theorem p48068 : (c5575 a b) = (c8475 a b) := tc_col a b (p48067 a b) (p21791 a b) (p43885 a b)
theorem p48069 : (c8475 a b) = (c5575 a b) := tc_sym (p48068 a b)
theorem p48070 : (c8714 a b) = (c8978 a b) := tc_sym (p48060 a b)
theorem p48071 : (c8714 a b) * TCGen.eval a b TCGen.A = (c6103 a b) := tc_cong a b (p48070 a b) (p47853 a b) rfl
theorem p48072 : (c6103 a b) * TCGen.eval a b TCGen.a = (c8714 a b) := tc_inv a b (p48071 a b)
theorem p48073 : (c8714 a b) = (c8978 a b) := tc_sym (p48060 a b)
theorem p48074 : (c8714 a b) * TCGen.eval a b TCGen.B = (c715 a b) := tc_cong a b (p48073 a b) (p47858 a b) rfl
theorem p48075 : (c715 a b) * TCGen.eval a b TCGen.b = (c8714 a b) := tc_inv a b (p48074 a b)
theorem p48076 : (c8164 a b) = (c8995 a b) := tc_sym (p48066 a b)
theorem p48077 : (c8164 a b) * TCGen.eval a b TCGen.A = (c8994 a b) := tc_cong a b (p48076 a b) (p47904 a b) rfl
theorem p48078 : (c8994 a b) * TCGen.eval a b TCGen.a = (c8164 a b) := tc_inv a b (p48077 a b)
theorem p48079 : (c5575 a b) = (c8475 a b) := tc_sym (p48069 a b)
theorem p48080 : (c8040 a b) = (c8474 a b) := tc_col a b (p48079 a b) (p40093 a b) (p43883 a b)
theorem p48081 : (c8474 a b) = (c8040 a b) := tc_sym (p48080 a b)
theorem p48082 : (c8040 a b) = (c8474 a b) := tc_sym (p48081 a b)
theorem p48083 : (c8040 a b) * TCGen.eval a b TCGen.b = (c3294 a b) := tc_cong a b (p48082 a b) (p43881 a b) rfl
theorem p48084 : (c3294 a b) * TCGen.eval a b TCGen.B = (c8040 a b) := tc_inv a b (p48083 a b)
theorem p48085 : (c9009 a b) * TCGen.eval a b TCGen.b = (c9026 a b) := rfl
theorem p48087 : (c9026 a b) * TCGen.eval a b TCGen.A = (c9027 a b) := rfl
theorem p48089 : (c9027 a b) * TCGen.eval a b TCGen.b = (c9028 a b) := rfl
theorem p48090 : (c9028 a b) * TCGen.eval a b TCGen.B = (c9027 a b) := tc_inv a b (p48089 a b)
theorem p48091 : (c9028 a b) * TCGen.eval a b TCGen.a = (c9029 a b) := rfl
theorem p48092 : (c9029 a b) * TCGen.eval a b TCGen.A = (c9028 a b) := tc_inv a b (p48091 a b)
theorem p48093 : (c9029 a b) * TCGen.eval a b TCGen.b = (c9030 a b) := rfl
theorem p48094 : (c9030 a b) * TCGen.eval a b TCGen.B = (c9029 a b) := tc_inv a b (p48093 a b)
theorem p48095 : (c9030 a b) * TCGen.eval a b TCGen.A = (c9031 a b) := rfl
theorem p48096 : (c9031 a b) * TCGen.eval a b TCGen.a = (c9030 a b) := tc_inv a b (p48095 a b)
theorem p48097 : (c9031 a b) * TCGen.eval a b TCGen.b = (c9032 a b) := rfl
theorem p48098 : (c9032 a b) * TCGen.eval a b TCGen.B = (c9031 a b) := tc_inv a b (p48097 a b)
theorem p48099 : (c9032 a b) * TCGen.eval a b TCGen.a = (c9033 a b) := rfl
theorem p48100 : (c9033 a b) * TCGen.eval a b TCGen.A = (c9032 a b) := tc_inv a b (p48099 a b)
theorem p48101 : (c9033 a b) * TCGen.eval a b TCGen.b = (c577 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p1249 a b)) (p46114 a b)) (p6167 a b)) (p47835 a b)) (p47942 a b)) (p48085 a b)) (p48087 a b)) (p48089 a b)) (p48091 a b)) (p48093 a b)) (p48095 a b)) (p48097 a b)) (p48099 a b)) (path_step a b (path_step a b (path_nil a b (c458 a b)) (p46185 a b)) (p1675 a b)) rfl
theorem p48102 : (c577 a b) * TCGen.eval a b TCGen.B = (c9033 a b) := tc_inv a b (p48101 a b)
theorem p48103 : (c5390 a b) * TCGen.eval a b TCGen.B = (c8982 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p1249 a b)) (p1247 a b)) (p41568 a b)) (p6169 a b)) (p48033 a b)) (p2120 a b)) (p48017 a b)) (p20696 a b)) (p20694 a b)) (p20692 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c458 a b)) (p1250 a b)) (p46864 a b)) (p1673 a b)) (p47869 a b)) (p47867 a b)) rfl
theorem p48104 : (c8982 a b) * TCGen.eval a b TCGen.b = (c5390 a b) := tc_inv a b (p48103 a b)
theorem p48105 : (c5774 a b) * TCGen.eval a b TCGen.a = (c1738 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c459 a b)) (p1252 a b)) (p2939 a b)) (p11215 a b)) (p30614 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c459 a b)) (p1251 a b)) (p11162 a b)) (p3724 a b)) (p46136 a b)) (p47883 a b)) (p5399 a b)) (p5397 a b)) rfl
theorem p48106 : (c5774 a b) = (c5713 a b) := tc_col_i a b (p48105 a b) (p22858 a b) rfl
theorem p48107 : (c5713 a b) = (c5774 a b) := tc_sym (p48106 a b)
theorem p48108 : (c5774 a b) = (c5713 a b) := tc_sym (p48107 a b)
theorem p48109 : (c5713 a b) = (c5774 a b) := tc_sym (p48108 a b)
theorem p48110 : (c5713 a b) * TCGen.eval a b TCGen.A = (c3480 a b) := tc_cong a b (p48109 a b) (p30615 a b) rfl
theorem p48111 : (c3480 a b) * TCGen.eval a b TCGen.a = (c5713 a b) := tc_inv a b (p48110 a b)
theorem p48112 : (c5713 a b) = (c5774 a b) := tc_sym (p48108 a b)
theorem p48113 : (c5712 a b) = (c5740 a b) := tc_col a b (p48112 a b) (p22856 a b) (p23156 a b)
theorem p48114 : (c5740 a b) = (c5712 a b) := tc_sym (p48113 a b)
theorem p48115 : (c5713 a b) = (c5774 a b) := tc_sym (p48108 a b)
theorem p48116 : (c5713 a b) * TCGen.eval a b TCGen.B = (c8571 a b) := tc_cong a b (p48115 a b) (p44923 a b) rfl
theorem p48117 : (c8571 a b) * TCGen.eval a b TCGen.b = (c5713 a b) := tc_inv a b (p48116 a b)
theorem p48118 : (c5712 a b) = (c5740 a b) := tc_sym (p48114 a b)
theorem p48119 : (c5712 a b) * TCGen.eval a b TCGen.a = (c5723 a b) := tc_cong a b (p48118 a b) (p23044 a b) rfl
theorem p48120 : (c5723 a b) * TCGen.eval a b TCGen.A = (c5712 a b) := tc_inv a b (p48119 a b)
theorem p48121 : (c5712 a b) = (c5740 a b) := tc_sym (p48114 a b)
theorem p48122 : (c5711 a b) = (c5752 a b) := tc_col a b (p48121 a b) (p22854 a b) (p23097 a b)
theorem p48123 : (c5752 a b) = (c5711 a b) := tc_sym (p48122 a b)
theorem p48124 : (c5711 a b) = (c5752 a b) := tc_sym (p48123 a b)
theorem p48125 : (c637 a b) = (c5751 a b) := tc_col a b (p48124 a b) (p22925 a b) (p23095 a b)
theorem p48126 : (c5751 a b) = (c637 a b) := tc_sym (p48125 a b)
theorem p48127 : (c637 a b) = (c5751 a b) := tc_sym (p48126 a b)
theorem p48128 : (c5725 a b) = (c5750 a b) := tc_col a b (p48127 a b) (p22921 a b) (p23093 a b)
theorem p48129 : (c5750 a b) = (c5725 a b) := tc_sym (p48128 a b)
theorem p48130 : (c5725 a b) = (c5750 a b) := tc_sym (p48129 a b)
theorem p48131 : (c5725 a b) * TCGen.eval a b TCGen.A = (c5305 a b) := tc_cong a b (p48130 a b) (p23091 a b) rfl
theorem p48132 : (c5305 a b) * TCGen.eval a b TCGen.a = (c5725 a b) := tc_inv a b (p48131 a b)
theorem p48133 : (c7039 a b) * TCGen.eval a b TCGen.a = (c9014 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c459 a b)) (p1252 a b)) (p2939 a b)) (p2954 a b)) (p2744 a b)) (p2663 a b)) (p2971 a b)) (p2973 a b)) (p28126 a b)) (p28140 a b)) (path_step a b (path_step a b (path_nil a b (c459 a b)) (p46864 a b)) (p47968 a b)) rfl
theorem p48134 : (c7039 a b) = (c9022 a b) := tc_col_i a b (p48133 a b) (p47990 a b) rfl
theorem p48135 : (c9022 a b) = (c7039 a b) := tc_sym (p48134 a b)
theorem p48136 : (c7039 a b) = (c9022 a b) := tc_sym (p48135 a b)
theorem p48137 : (c7039 a b) * TCGen.eval a b TCGen.a = (c9014 a b) := tc_cong a b (p48136 a b) (p47989 a b) rfl
theorem p48138 : (c9014 a b) * TCGen.eval a b TCGen.A = (c7039 a b) := tc_inv a b (p48137 a b)
theorem p48139 : (c7039 a b) = (c9022 a b) := tc_sym (p48135 a b)
theorem p48140 : (c7034 a b) = (c9025 a b) := tc_col a b (p48139 a b) (p28141 a b) (p47999 a b)
theorem p48141 : (c9025 a b) = (c7034 a b) := tc_sym (p48140 a b)
theorem p48142 : (c7039 a b) = (c9022 a b) := tc_sym (p48135 a b)
theorem p48143 : (c7040 a b) = (c9021 a b) := tc_col a b (p48142 a b) (p28142 a b) (p47988 a b)
theorem p48144 : (c9021 a b) = (c7040 a b) := tc_sym (p48143 a b)
theorem p48145 : (c7034 a b) = (c9025 a b) := tc_sym (p48141 a b)
theorem p48146 : (c7035 a b) = (c9024 a b) := tc_col a b (p48145 a b) (p28128 a b) (p47997 a b)
theorem p48147 : (c9024 a b) = (c7035 a b) := tc_sym (p48146 a b)
theorem p48148 : (c7040 a b) = (c9021 a b) := tc_sym (p48144 a b)
theorem p48149 : (c7040 a b) * TCGen.eval a b TCGen.B = (c9020 a b) := tc_cong a b (p48148 a b) (p47986 a b) rfl
theorem p48151 : (c7035 a b) = (c9024 a b) := tc_sym (p48147 a b)
theorem p48152 : (c7035 a b) * TCGen.eval a b TCGen.A = (c4083 a b) := tc_cong a b (p48151 a b) (p47995 a b) rfl
theorem p48154 : (c4600 a b) * TCGen.eval a b TCGen.B = (c9034 a b) := rfl
theorem p48155 : (c9034 a b) * TCGen.eval a b TCGen.b = (c4600 a b) := tc_inv a b (p48154 a b)
theorem p48156 : (c9034 a b) * TCGen.eval a b TCGen.a = (c9035 a b) := rfl
theorem p48158 : (c9035 a b) * TCGen.eval a b TCGen.a = (c9036 a b) := rfl
theorem p48159 : (c9036 a b) * TCGen.eval a b TCGen.A = (c9035 a b) := tc_inv a b (p48158 a b)
theorem p48160 : (c9036 a b) * TCGen.eval a b TCGen.a = (c9037 a b) := rfl
theorem p48161 : (c9037 a b) * TCGen.eval a b TCGen.A = (c9036 a b) := tc_inv a b (p48160 a b)
theorem p48162 : (c9037 a b) * TCGen.eval a b TCGen.B = (c9038 a b) := rfl
theorem p48163 : (c9038 a b) * TCGen.eval a b TCGen.b = (c9037 a b) := tc_inv a b (p48162 a b)
theorem p48164 : (c9038 a b) * TCGen.eval a b TCGen.a = (c7039 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c459 a b)) (p1252 a b)) (p2939 a b)) (p2991 a b)) (p10849 a b)) (p10851 a b)) (p10853 a b)) (p30518 a b)) (p48154 a b)) (p48156 a b)) (p48158 a b)) (p48160 a b)) (p48162 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c459 a b)) (p46864 a b)) (p47968 a b)) (p48138 a b)) rfl
theorem p48165 : (c7039 a b) * TCGen.eval a b TCGen.A = (c9038 a b) := tc_inv a b (p48164 a b)
theorem p48166 : (c5820 a b) * TCGen.eval a b TCGen.A = (c3372 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b] [TCGen.a, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c459 a b)) (p1252 a b)) (p2939 a b)) (p11215 a b)) (p30617 a b)) (p30618 a b)) (p48111 a b)) (p22856 a b)) (p22854 a b)) (p22853 a b)) (p48119 a b)) (p23286 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c459 a b)) (p1252 a b)) (p11136 a b)) (p11126 a b)) (p40467 a b)) rfl
theorem p48167 : (c5820 a b) = (c3452 a b) := tc_col_i a b (p48166 a b) (p40466 a b) rfl
theorem p48168 : (c3452 a b) = (c5820 a b) := tc_sym (p48167 a b)
theorem p48169 : (c5820 a b) = (c3452 a b) := tc_sym (p48168 a b)
theorem p48170 : (c3452 a b) = (c5820 a b) := tc_sym (p48169 a b)
theorem p48171 : (c3370 a b) = (c5819 a b) := tc_col a b (p48170 a b) (p11127 a b) (p23284 a b)
theorem p48172 : (c5819 a b) = (c3370 a b) := tc_sym (p48171 a b)
theorem p48173 : (c3452 a b) = (c5820 a b) := tc_sym (p48169 a b)
theorem p48174 : (c7240 a b) = (c5723 a b) := tc_col a b (p48173 a b) (p31258 a b) (p23285 a b)
theorem p48175 : (c5723 a b) = (c7240 a b) := tc_sym (p48174 a b)
theorem p48176 : (c7240 a b) = (c5723 a b) := tc_sym (p48175 a b)
theorem p48177 : (c3370 a b) = (c5819 a b) := tc_sym (p48172 a b)
theorem p48178 : (c1266 a b) = (c5818 a b) := tc_col a b (p48177 a b) (p10901 a b) (p23282 a b)
theorem p48179 : (c5818 a b) = (c1266 a b) := tc_sym (p48178 a b)
theorem p48180 : (c5723 a b) = (c7240 a b) := tc_sym (p48176 a b)
theorem p48181 : (c5723 a b) * TCGen.eval a b TCGen.b = (c3452 a b) := tc_cong a b (p48180 a b) (p31257 a b) rfl
theorem p48182 : (c3452 a b) * TCGen.eval a b TCGen.B = (c5723 a b) := tc_inv a b (p48181 a b)
theorem p48183 : (c5723 a b) = (c7240 a b) := tc_sym (p48176 a b)
theorem p48184 : (c5738 a b) = (c7239 a b) := tc_col a b (p48183 a b) (p23046 a b) (p31256 a b)
theorem p48185 : (c7239 a b) = (c5738 a b) := tc_sym (p48184 a b)
theorem p48186 : (c1266 a b) = (c5818 a b) := tc_sym (p48179 a b)
theorem p48187 : (c1265 a b) = (c5817 a b) := tc_col a b (p48186 a b) (p3777 a b) (p23280 a b)
theorem p48188 : (c5817 a b) = (c1265 a b) := tc_sym (p48187 a b)
theorem p48189 : (c5738 a b) = (c7239 a b) := tc_sym (p48185 a b)
theorem p48190 : (c5736 a b) = (c7238 a b) := tc_col a b (p48189 a b) (p23033 a b) (p31254 a b)
theorem p48191 : (c7238 a b) = (c5736 a b) := tc_sym (p48190 a b)
theorem p48192 : (c1265 a b) = (c5817 a b) := tc_sym (p48188 a b)
theorem p48193 : (c3403 a b) = (c5816 a b) := tc_col a b (p48192 a b) (p22185 a b) (p23278 a b)
theorem p48194 : (c5816 a b) = (c3403 a b) := tc_sym (p48193 a b)
theorem p48195 : (c5736 a b) = (c7238 a b) := tc_sym (p48191 a b)
theorem p48196 : (c5708 a b) = (c7237 a b) := tc_col a b (p48195 a b) (p23029 a b) (p31252 a b)
theorem p48197 : (c7237 a b) = (c5708 a b) := tc_sym (p48196 a b)
theorem p48198 : (c3403 a b) = (c5816 a b) := tc_sym (p48194 a b)
theorem p48199 : (c3404 a b) = (c5815 a b) := tc_col a b (p48198 a b) (p11010 a b) (p23276 a b)
theorem p48200 : (c5815 a b) = (c3404 a b) := tc_sym (p48199 a b)
theorem p48201 : (c5708 a b) = (c7237 a b) := tc_sym (p48197 a b)
theorem p48202 : (c5708 a b) * TCGen.eval a b TCGen.B = (c3401 a b) := tc_cong a b (p48201 a b) (p31250 a b) rfl
theorem p48203 : (c3401 a b) * TCGen.eval a b TCGen.b = (c5708 a b) := tc_inv a b (p48202 a b)
theorem p48204 : (c3404 a b) = (c5815 a b) := tc_sym (p48200 a b)
theorem p48205 : (c7184 a b) = (c5814 a b) := tc_col a b (p48204 a b) (p30483 a b) (p23274 a b)
theorem p48206 : (c5814 a b) = (c7184 a b) := tc_sym (p48205 a b)
theorem p48207 : (c7184 a b) = (c5814 a b) := tc_sym (p48206 a b)
theorem p48208 : (c5814 a b) = (c7184 a b) := tc_sym (p48207 a b)
theorem p48209 : (c5813 a b) = (c7183 a b) := tc_col a b (p48208 a b) (p23272 a b) (p30481 a b)
theorem p48210 : (c7183 a b) = (c5813 a b) := tc_sym (p48209 a b)
theorem p48211 : (c5814 a b) = (c7184 a b) := tc_sym (p48207 a b)
theorem p48212 : (c5814 a b) * TCGen.eval a b TCGen.b = (c3404 a b) := tc_cong a b (p48211 a b) (p30482 a b) rfl
theorem p48213 : (c3404 a b) * TCGen.eval a b TCGen.B = (c5814 a b) := tc_inv a b (p48212 a b)
theorem p48214 : (c5813 a b) = (c7183 a b) := tc_sym (p48210 a b)
theorem p48215 : (c9007 a b) = (c7182 a b) := tc_col a b (p48214 a b) (p47939 a b) (p30479 a b)
theorem p48216 : (c7182 a b) = (c9007 a b) := tc_sym (p48215 a b)
theorem p48217 : (c9007 a b) = (c7182 a b) := tc_sym (p48216 a b)
theorem p48218 : (c7182 a b) = (c9007 a b) := tc_sym (p48217 a b)
theorem p48219 : (c7182 a b) * TCGen.eval a b TCGen.A = (c9006 a b) := tc_cong a b (p48218 a b) (p47937 a b) rfl
theorem p48220 : (c9006 a b) * TCGen.eval a b TCGen.a = (c7182 a b) := tc_inv a b (p48219 a b)
theorem p48221 : (c7182 a b) = (c9007 a b) := tc_sym (p48217 a b)
theorem p48222 : (c7182 a b) * TCGen.eval a b TCGen.b = (c5813 a b) := tc_cong a b (p48221 a b) (p47938 a b) rfl
theorem p48223 : (c5813 a b) * TCGen.eval a b TCGen.B = (c7182 a b) := tc_inv a b (p48222 a b)
theorem p48224 : (c6221 a b) * TCGen.eval a b TCGen.b = (c9039 a b) := rfl
theorem p48225 : (c9039 a b) * TCGen.eval a b TCGen.B = (c6221 a b) := tc_inv a b (p48224 a b)
theorem p48226 : (c9039 a b) * TCGen.eval a b TCGen.a = (c9040 a b) := rfl
theorem p48228 : (c9040 a b) * TCGen.eval a b TCGen.a = (c9041 a b) := rfl
theorem p48230 : (c9041 a b) * TCGen.eval a b TCGen.b = (c9011 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c459 a b)) (p1252 a b)) (p2939 a b)) (p11215 a b)) (p11217 a b)) (p3001 a b)) (p30669 a b)) (p30671 a b)) (p48224 a b)) (p48226 a b)) (p48228 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c459 a b)) (p1251 a b)) (p46185 a b)) (p47869 a b)) (p47955 a b)) (p47953 a b)) rfl
theorem p48232 : (c6986 a b) * TCGen.eval a b TCGen.a = (c9042 a b) := rfl
theorem p48233 : (c9042 a b) * TCGen.eval a b TCGen.A = (c6986 a b) := tc_inv a b (p48232 a b)
theorem p48234 : (c9042 a b) * TCGen.eval a b TCGen.a = (c9043 a b) := rfl
theorem p48235 : (c9043 a b) * TCGen.eval a b TCGen.A = (c9042 a b) := tc_inv a b (p48234 a b)
theorem p48236 : (c9043 a b) * TCGen.eval a b TCGen.B = (c9044 a b) := rfl
theorem p48237 : (c9044 a b) * TCGen.eval a b TCGen.b = (c9043 a b) := tc_inv a b (p48236 a b)
theorem p48238 : (c9044 a b) * TCGen.eval a b TCGen.B = (c9012 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c459 a b)) (p1252 a b)) (p2939 a b)) (p2954 a b)) (p2999 a b)) (p3001 a b)) (p30669 a b)) (p11520 a b)) (p30706 a b)) (p48232 a b)) (p48234 a b)) (p48236 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c459 a b)) (p46864 a b)) (p1673 a b)) (p47869 a b)) (p47955 a b)) rfl
theorem p48239 : (c9012 a b) * TCGen.eval a b TCGen.b = (c9044 a b) := tc_inv a b (p48238 a b)
theorem p48240 : (c7343 a b) * TCGen.eval a b TCGen.B = (c9045 a b) := rfl
theorem p48241 : (c9045 a b) * TCGen.eval a b TCGen.b = (c7343 a b) := tc_inv a b (p48240 a b)
theorem p48242 : (c9045 a b) * TCGen.eval a b TCGen.a = (c9013 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c459 a b)) (p1252 a b)) (p1254 a b)) (p3549 a b)) (p3551 a b)) (p2844 a b)) (p3732 a b)) (p33982 a b)) (p33973 a b)) (p12371 a b)) (p17774 a b)) (p32176 a b)) (p48240 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c459 a b)) (p46864 a b)) (p47968 a b)) (p47966 a b)) rfl
theorem p48244 : (c2421 a b) * TCGen.eval a b TCGen.a = (c9046 a b) := rfl
theorem p48245 : (c9046 a b) * TCGen.eval a b TCGen.A = (c2421 a b) := tc_inv a b (p48244 a b)
theorem p48247 : (c8409 a b) * TCGen.eval a b TCGen.a = (c5999 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c460 a b)) (p2939 a b)) (p2991 a b)) (p2993 a b)) (p45420 a b)) (p42055 a b)) (p45955 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c460 a b)) (p11136 a b)) (p11126 a b)) (p40467 a b)) (p11141 a b)) (p40442 a b)) rfl
theorem p48248 : (c8409 a b) = (c8133 a b) := tc_col_i a b (p48247 a b) (p41497 a b) rfl
theorem p48249 : (c8133 a b) = (c8409 a b) := tc_sym (p48248 a b)
theorem p48250 : (c8409 a b) = (c8133 a b) := tc_sym (p48249 a b)
theorem p48251 : (c8133 a b) = (c8409 a b) := tc_sym (p48250 a b)
theorem p48252 : (c6679 a b) = (c7448 a b) := tc_col a b (p48251 a b) (p41477 a b) (p43354 a b)
theorem p48253 : (c7448 a b) = (c6679 a b) := tc_sym (p48252 a b)
theorem p48254 : (c8133 a b) = (c8409 a b) := tc_sym (p48250 a b)
theorem p48255 : (c8167 a b) = (c8228 a b) := tc_col a b (p48254 a b) (p44047 a b) (p45954 a b)
theorem p48256 : (c8228 a b) = (c8167 a b) := tc_sym (p48255 a b)
theorem p48257 : (c6679 a b) = (c7448 a b) := tc_sym (p48253 a b)
theorem p48258 : (c8128 a b) = (c7449 a b) := tc_col a b (p48257 a b) (p41423 a b) (p32970 a b)
theorem p48259 : (c7449 a b) = (c8128 a b) := tc_sym (p48258 a b)
theorem p48260 : (c8128 a b) = (c7449 a b) := tc_sym (p48259 a b)
theorem p48261 : (c6679 a b) = (c7448 a b) := tc_sym (p48253 a b)
theorem p48262 : (c6678 a b) = (c8434 a b) := tc_col a b (p48261 a b) (p26668 a b) (p43422 a b)
theorem p48263 : (c8434 a b) = (c6678 a b) := tc_sym (p48262 a b)
theorem p48264 : (c6679 a b) = (c7448 a b) := tc_sym (p48253 a b)
theorem p48265 : (c6680 a b) = (c4101 a b) := tc_col a b (p48264 a b) (p26669 a b) (p32969 a b)
theorem p48266 : (c4101 a b) = (c6680 a b) := tc_sym (p48265 a b)
theorem p48267 : (c6680 a b) = (c4101 a b) := tc_sym (p48266 a b)
theorem p48268 : (c8167 a b) = (c8228 a b) := tc_sym (p48256 a b)
theorem p48269 : (c8167 a b) * TCGen.eval a b TCGen.a = (c1003 a b) := tc_cong a b (p48268 a b) (p43214 a b) rfl
theorem p48270 : (c1003 a b) * TCGen.eval a b TCGen.A = (c8167 a b) := tc_inv a b (p48269 a b)
theorem p48271 : (c8167 a b) = (c8228 a b) := tc_sym (p48256 a b)
theorem p48272 : (c8167 a b) * TCGen.eval a b TCGen.A = (c8229 a b) := tc_cong a b (p48271 a b) (p42054 a b) rfl
theorem p48273 : (c8229 a b) * TCGen.eval a b TCGen.a = (c8167 a b) := tc_inv a b (p48272 a b)
theorem p48274 : (c8167 a b) * TCGen.eval a b TCGen.B = (c4101 a b) := tc_cong a b rfl (p41737 a b) (p48267 a b)
theorem p48275 : (c4101 a b) * TCGen.eval a b TCGen.b = (c8167 a b) := tc_inv a b (p48274 a b)
theorem p48276 : (c7449 a b) = (c8128 a b) := tc_sym (p48260 a b)
theorem p48277 : (c7449 a b) * TCGen.eval a b TCGen.A = (c6679 a b) := tc_cong a b (p48276 a b) (p41424 a b) rfl
theorem p48278 : (c6679 a b) * TCGen.eval a b TCGen.a = (c7449 a b) := tc_inv a b (p48277 a b)
theorem p48279 : (c7449 a b) = (c8128 a b) := tc_sym (p48260 a b)
theorem p48280 : (c7449 a b) * TCGen.eval a b TCGen.B = (c4064 a b) := tc_cong a b (p48279 a b) (p41425 a b) rfl
theorem p48281 : (c4064 a b) * TCGen.eval a b TCGen.b = (c7449 a b) := tc_inv a b (p48280 a b)
theorem p48282 : (c6678 a b) = (c8434 a b) := tc_sym (p48263 a b)
theorem p48283 : (c5274 a b) = (c8433 a b) := tc_col a b (p48282 a b) (p36504 a b) (p43420 a b)
theorem p48284 : (c8433 a b) = (c5274 a b) := tc_sym (p48283 a b)
theorem p48285 : (c4101 a b) = (c6680 a b) := tc_sym (p48267 a b)
theorem p48286 : (c3865 a b) = (c6681 a b) := tc_col a b (p48285 a b) (p45395 a b) (p26671 a b)
theorem p48287 : (c6681 a b) = (c3865 a b) := tc_sym (p48286 a b)
theorem p48288 : (c8167 a b) * TCGen.eval a b TCGen.B = (c4101 a b) := tc_inv a b (p48275 a b)
theorem p48289 : (c4101 a b) = (c6680 a b) := tc_sym (p48267 a b)
theorem p48290 : (c4101 a b) * TCGen.eval a b TCGen.B = (c6679 a b) := tc_cong a b (p48289 a b) (p26670 a b) rfl
theorem p48291 : (c6679 a b) * TCGen.eval a b TCGen.b = (c4101 a b) := tc_inv a b (p48290 a b)
theorem p48292 : (c5274 a b) = (c8433 a b) := tc_sym (p48284 a b)
theorem p48293 : (c2330 a b) = (c8432 a b) := tc_col a b (p48292 a b) (p41383 a b) (p43418 a b)
theorem p48294 : (c8432 a b) = (c2330 a b) := tc_sym (p48293 a b)
theorem p48295 : (c3865 a b) = (c6681 a b) := tc_sym (p48287 a b)
theorem p48296 : (c3864 a b) = (c6682 a b) := tc_col a b (p48295 a b) (p12786 a b) (p26673 a b)
theorem p48297 : (c6682 a b) = (c3864 a b) := tc_sym (p48296 a b)
theorem p48298 : (c2330 a b) = (c8432 a b) := tc_sym (p48294 a b)
theorem p48299 : (c2329 a b) = (c8431 a b) := tc_col a b (p48298 a b) (p7501 a b) (p43416 a b)
theorem p48300 : (c8431 a b) = (c2329 a b) := tc_sym (p48299 a b)
theorem p48301 : (c3864 a b) = (c6682 a b) := tc_sym (p48297 a b)
theorem p48302 : (c7051 a b) = (c6683 a b) := tc_col a b (p48301 a b) (p43303 a b) (p26675 a b)
theorem p48303 : (c6683 a b) = (c7051 a b) := tc_sym (p48302 a b)
theorem p48304 : (c7051 a b) = (c6683 a b) := tc_sym (p48303 a b)
theorem p48305 : (c2329 a b) = (c8431 a b) := tc_sym (p48300 a b)
theorem p48306 : (c4516 a b) = (c8430 a b) := tc_col a b (p48305 a b) (p42070 a b) (p43414 a b)
theorem p48307 : (c8430 a b) = (c4516 a b) := tc_sym (p48306 a b)
theorem p48308 : (c6683 a b) = (c7051 a b) := tc_sym (p48304 a b)
theorem p48309 : (c6683 a b) * TCGen.eval a b TCGen.a = (c8750 a b) := tc_cong a b (p48308 a b) (p46313 a b) rfl
theorem p48310 : (c8750 a b) * TCGen.eval a b TCGen.A = (c6683 a b) := tc_inv a b (p48309 a b)
theorem p48311 : (c6683 a b) = (c7051 a b) := tc_sym (p48304 a b)
theorem p48312 : (c6683 a b) * TCGen.eval a b TCGen.A = (c3864 a b) := tc_cong a b (p48311 a b) (p43304 a b) rfl
theorem p48313 : (c3864 a b) * TCGen.eval a b TCGen.a = (c6683 a b) := tc_inv a b (p48312 a b)
theorem p48314 : (c6683 a b) = (c7051 a b) := tc_sym (p48304 a b)
theorem p48315 : (c6683 a b) * TCGen.eval a b TCGen.B = (c6215 a b) := tc_cong a b (p48314 a b) (p28169 a b) rfl
theorem p48316 : (c6215 a b) * TCGen.eval a b TCGen.b = (c6683 a b) := tc_inv a b (p48315 a b)
theorem p48317 : (c4516 a b) = (c8430 a b) := tc_sym (p48307 a b)
theorem p48318 : (c4610 a b) = (c8429 a b) := tc_col a b (p48317 a b) (p15750 a b) (p43412 a b)
theorem p48319 : (c8429 a b) = (c4610 a b) := tc_sym (p48318 a b)
theorem p48320 : (c4610 a b) = (c8429 a b) := tc_sym (p48319 a b)
theorem p48321 : (c8521 a b) = (c8428 a b) := tc_col a b (p48320 a b) (p44243 a b) (p43410 a b)
theorem p48322 : (c8428 a b) = (c8521 a b) := tc_sym (p48321 a b)
theorem p48323 : (c8521 a b) = (c8428 a b) := tc_sym (p48322 a b)
theorem p48324 : (c8428 a b) = (c8521 a b) := tc_sym (p48323 a b)
theorem p48325 : (c8428 a b) * TCGen.eval a b TCGen.A = (c4610 a b) := tc_cong a b (p48324 a b) (p44244 a b) rfl
theorem p48326 : (c4610 a b) * TCGen.eval a b TCGen.a = (c8428 a b) := tc_inv a b (p48325 a b)
theorem p48327 : (c8428 a b) = (c8521 a b) := tc_sym (p48323 a b)
theorem p48328 : (c8187 a b) = (c8522 a b) := tc_col a b (p48327 a b) (p43408 a b) (p44245 a b)
theorem p48329 : (c8522 a b) = (c8187 a b) := tc_sym (p48328 a b)
theorem p48330 : (c8187 a b) = (c8522 a b) := tc_sym (p48329 a b)
theorem p48331 : (c8188 a b) = (c8523 a b) := tc_col a b (p48330 a b) (p41828 a b) (p44247 a b)
theorem p48332 : (c8523 a b) = (c8188 a b) := tc_sym (p48331 a b)
theorem p48333 : (c8188 a b) = (c8523 a b) := tc_sym (p48332 a b)
theorem p48334 : (c8188 a b) * TCGen.eval a b TCGen.b = (c4979 a b) := tc_cong a b (p48333 a b) (p44249 a b) rfl
theorem p48336 : (c7127 a b) * TCGen.eval a b TCGen.a = (c9047 a b) := rfl
theorem p48338 : (c9047 a b) * TCGen.eval a b TCGen.b = (c9048 a b) := rfl
theorem p48340 : (c9048 a b) * TCGen.eval a b TCGen.a = (c2414 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c460 a b)) (p2939 a b)) (p2991 a b)) (p11918 a b)) (p46864 a b)) (p1672 a b)) (p29660 a b)) (p48336 a b)) (p48338 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c460 a b)) (p11136 a b)) (p11126 a b)) (p40467 a b)) (p10905 a b)) (p11145 a b)) (p22232 a b)) (p22234 a b)) rfl
theorem p48342 : (c4598 a b) * TCGen.eval a b TCGen.a = (c4585 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c460 a b)) (p2939 a b)) (p2991 a b)) (p2993 a b)) (p47884 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c460 a b)) (p11136 a b)) (p10901 a b)) (p3777 a b)) (p3775 a b)) (p43491 a b)) (p43501 a b)) (p4712 a b)) (p39607 a b)) (p39616 a b)) (p15688 a b)) (p15690 a b)) rfl
theorem p48343 : (c4585 a b) * TCGen.eval a b TCGen.A = (c4598 a b) := tc_inv a b (p48342 a b)
theorem p48344 : (c3361 a b) * TCGen.eval a b TCGen.B = (c5691 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c460 a b)) (p2939 a b)) (p2991 a b)) (p10849 a b)) (p30520 a b)) (p30521 a b)) (p10851 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c460 a b)) (p2939 a b)) (p11215 a b)) (p30617 a b)) (p5394 a b)) (p5395 a b)) (p30631 a b)) (p30594 a b)) (p22595 a b)) (p22594 a b)) rfl
theorem p48345 : (c5691 a b) * TCGen.eval a b TCGen.b = (c3361 a b) := tc_inv a b (p48344 a b)
theorem p48346 : (c5777 a b) * TCGen.eval a b TCGen.b = (c9049 a b) := rfl
theorem p48347 : (c9049 a b) * TCGen.eval a b TCGen.B = (c5777 a b) := tc_inv a b (p48346 a b)
theorem p48348 : (c9049 a b) * TCGen.eval a b TCGen.A = (c9050 a b) := rfl
theorem p48349 : (c9050 a b) * TCGen.eval a b TCGen.a = (c9049 a b) := tc_inv a b (p48348 a b)
theorem p48350 : (c9050 a b) * TCGen.eval a b TCGen.b = (c8205 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c460 a b)) (p2939 a b)) (p11215 a b)) (p30617 a b)) (p30631 a b)) (p30643 a b)) (p48346 a b)) (p48348 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c460 a b)) (p11136 a b)) (p10902 a b)) (p11145 a b)) (p22232 a b)) (p4499 a b)) (p4501 a b)) (p41969 a b)) (p41967 a b)) rfl
theorem p48351 : (c8205 a b) * TCGen.eval a b TCGen.B = (c9050 a b) := tc_inv a b (p48350 a b)
theorem p48352 : (c8571 a b) * TCGen.eval a b TCGen.B = (c9051 a b) := rfl
theorem p48353 : (c9051 a b) * TCGen.eval a b TCGen.b = (c8571 a b) := tc_inv a b (p48352 a b)
theorem p48354 : (c9051 a b) * TCGen.eval a b TCGen.B = (c9052 a b) := rfl
theorem p48356 : (c9052 a b) * TCGen.eval a b TCGen.a = (c9053 a b) := rfl
theorem p48358 : (c9053 a b) * TCGen.eval a b TCGen.B = (c7243 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c460 a b)) (p2939 a b)) (p2954 a b)) (p2999 a b)) (p11218 a b)) (p48111 a b)) (p48116 a b)) (p48352 a b)) (p48354 a b)) (p48356 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c460 a b)) (p1254 a b)) (p3779 a b)) (p10900 a b)) (p11126 a b)) (p19844 a b)) (p31266 a b)) rfl
theorem p48360 : (c7968 a b) * TCGen.eval a b TCGen.a = (c9054 a b) := rfl
theorem p48361 : (c9054 a b) * TCGen.eval a b TCGen.A = (c7968 a b) := tc_inv a b (p48360 a b)
theorem p48362 : (c9054 a b) * TCGen.eval a b TCGen.b = (c7211 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c461 a b)) (p1258 a b)) (p9834 a b)) (p20930 a b)) (p8196 a b)) (p39464 a b)) (p39601 a b)) (p48360 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c461 a b)) (p8224 a b)) (p10379 a b)) (p43671 a b)) (p10274 a b)) (p10423 a b)) (p43724 a b)) (p43726 a b)) (p30961 a b)) rfl
theorem p48364 : (c8499 a b) * TCGen.eval a b TCGen.a = (c3282 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c461 a b)) (p1258 a b)) (p9834 a b)) (p40897 a b)) (p12504 a b)) (p12503 a b)) (p43643 a b)) (p44068 a b)) (p44070 a b)) (p44071 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c461 a b)) (p1258 a b)) (p37192 a b)) (p9394 a b)) (p29085 a b)) (p29086 a b)) (p37189 a b)) rfl
theorem p48365 : (c3282 a b) * TCGen.eval a b TCGen.A = (c8499 a b) := tc_inv a b (p48364 a b)
theorem p48366 : (c3685 a b) * TCGen.eval a b TCGen.a = (c1618 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c461 a b)) (p1258 a b)) (p1260 a b)) (p18186 a b)) (p36264 a b)) (p36257 a b)) (p9677 a b)) (p47439 a b)) (p47736 a b)) (p12226 a b)) (p12228 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c461 a b)) (p1257 a b)) (p158 a b)) (p8534 a b)) (p3729 a b)) (p46145 a b)) rfl
theorem p48367 : (c3685 a b) = (c8990 a b) := tc_col_i a b (p48366 a b) (p47890 a b) rfl
theorem p48368 : (c8990 a b) = (c3685 a b) := tc_sym (p48367 a b)
theorem p48369 : (c3685 a b) = (c8990 a b) := tc_sym (p48368 a b)
theorem p48370 : (c3685 a b) * TCGen.eval a b TCGen.a = (c1618 a b) := tc_cong a b (p48369 a b) (p47891 a b) rfl
theorem p48371 : (c1618 a b) * TCGen.eval a b TCGen.A = (c3685 a b) := tc_inv a b (p48370 a b)
theorem p48372 : (c7968 a b) * TCGen.eval a b TCGen.b = (c9055 a b) := rfl
theorem p48373 : (c9055 a b) * TCGen.eval a b TCGen.B = (c7968 a b) := tc_inv a b (p48372 a b)
theorem p48374 : (c9055 a b) * TCGen.eval a b TCGen.a = (c8100 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c462 a b)) (p9834 a b)) (p20930 a b)) (p8196 a b)) (p39464 a b)) (p39601 a b)) (p48372 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c462 a b)) (p37192 a b)) (p9394 a b)) (p29085 a b)) (p45862 a b)) (p40997 a b)) rfl
theorem p48375 : (c8100 a b) * TCGen.eval a b TCGen.A = (c9055 a b) := tc_inv a b (p48374 a b)
theorem p48376 : (c8506 a b) * TCGen.eval a b TCGen.b = (c9056 a b) := rfl
theorem p48378 : (c9056 a b) * TCGen.eval a b TCGen.b = (c9057 a b) := rfl
theorem p48379 : (c9057 a b) * TCGen.eval a b TCGen.B = (c9056 a b) := tc_inv a b (p48378 a b)
theorem p48380 : (c9057 a b) * TCGen.eval a b TCGen.a = (c1077 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c462 a b)) (p9834 a b)) (p20930 a b)) (p8196 a b)) (p10672 a b)) (p42918 a b)) (p44086 a b)) (p48376 a b)) (p48378 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c462 a b)) (p37192 a b)) (p9393 a b)) (p1467 a b)) (p4709 a b)) (p4707 a b)) (p9751 a b)) (p3190 a b)) rfl
theorem p48381 : (c1077 a b) * TCGen.eval a b TCGen.A = (c9057 a b) := tc_inv a b (p48380 a b)
theorem p48382 : (c8506 a b) * TCGen.eval a b TCGen.B = (c9058 a b) := rfl
theorem p48384 : (c9058 a b) * TCGen.eval a b TCGen.B = (c9057 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c462 a b)) (p9834 a b)) (p20930 a b)) (p10448 a b)) (p10669 a b)) (p42918 a b)) (p44086 a b)) (p48382 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c462 a b)) (p1260 a b)) (p18349 a b)) (p1467 a b)) (p4709 a b)) (p9564 a b)) (p3188 a b)) (p3190 a b)) (p48381 a b)) rfl
theorem p48385 : (c9057 a b) * TCGen.eval a b TCGen.b = (c9058 a b) := tc_inv a b (p48384 a b)
theorem p48386 : (c2468 a b) * TCGen.eval a b TCGen.A = (c7324 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c462 a b)) (p9834 a b)) (p40897 a b)) (p12504 a b)) (p8253 a b)) (p8100 a b)) (p8102 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c462 a b)) (p37192 a b)) (p9396 a b)) (p37187 a b)) (p15846 a b)) (p3312 a b)) (p16025 a b)) (p34686 a b)) (p24139 a b)) (p31919 a b)) rfl
theorem p48387 : (c7324 a b) * TCGen.eval a b TCGen.a = (c2468 a b) := tc_inv a b (p48386 a b)
theorem p48388 : (c7415 a b) * TCGen.eval a b TCGen.B = (c9059 a b) := rfl
theorem p48389 : (c9059 a b) * TCGen.eval a b TCGen.b = (c7415 a b) := tc_inv a b (p48388 a b)
theorem p48390 : (c9059 a b) * TCGen.eval a b TCGen.B = (c9060 a b) := rfl
theorem p48391 : (c9060 a b) * TCGen.eval a b TCGen.b = (c9059 a b) := tc_inv a b (p48390 a b)
theorem p48392 : (c9060 a b) * TCGen.eval a b TCGen.a = (c9061 a b) := rfl
theorem p48393 : (c9061 a b) * TCGen.eval a b TCGen.A = (c9060 a b) := tc_inv a b (p48392 a b)
theorem p48394 : (c9061 a b) * TCGen.eval a b TCGen.B = (c9062 a b) := rfl
theorem p48395 : (c9062 a b) * TCGen.eval a b TCGen.b = (c9061 a b) := tc_inv a b (p48394 a b)
theorem p48396 : (c9062 a b) * TCGen.eval a b TCGen.B = (c9063 a b) := rfl
theorem p48397 : (c9063 a b) * TCGen.eval a b TCGen.b = (c9062 a b) := tc_inv a b (p48396 a b)
theorem p48398 : (c9063 a b) * TCGen.eval a b TCGen.B = (c2851 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c462 a b)) (p9834 a b)) (p39508 a b)) (p4815 a b)) (p40943 a b)) (p43643 a b)) (p32727 a b)) (p48388 a b)) (p48390 a b)) (p48392 a b)) (p48394 a b)) (p48396 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c462 a b)) (p1260 a b)) (p18349 a b)) (p9392 a b)) (p9394 a b)) rfl
theorem p48399 : (c2851 a b) * TCGen.eval a b TCGen.b = (c9063 a b) := tc_inv a b (p48398 a b)
theorem p48400 : (c3282 a b) * TCGen.eval a b TCGen.B = (c9064 a b) := rfl
theorem p48401 : (c9064 a b) * TCGen.eval a b TCGen.b = (c3282 a b) := tc_inv a b (p48400 a b)
theorem p48403 : (c8499 a b) * TCGen.eval a b TCGen.b = (c9065 a b) := rfl
theorem p48404 : (c9065 a b) * TCGen.eval a b TCGen.B = (c8499 a b) := tc_inv a b (p48403 a b)
theorem p48406 : (c3844 a b) * TCGen.eval a b TCGen.b = (c9066 a b) := rfl
theorem p48407 : (c9066 a b) * TCGen.eval a b TCGen.B = (c3844 a b) := tc_inv a b (p48406 a b)
theorem p48408 : (c9066 a b) * TCGen.eval a b TCGen.a = (c9064 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c463 a b)) (p18186 a b)) (p8348 a b)) (p35756 a b)) (p36219 a b)) (p12685 a b)) (p48406 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c463 a b)) (p1261 a b)) (p37192 a b)) (p9394 a b)) (p37189 a b)) (p48400 a b)) rfl
theorem p48409 : (c9064 a b) * TCGen.eval a b TCGen.A = (c9066 a b) := tc_inv a b (p48408 a b)
theorem p48410 : (c4125 a b) * TCGen.eval a b TCGen.B = (c9067 a b) := rfl
theorem p48411 : (c9067 a b) * TCGen.eval a b TCGen.b = (c4125 a b) := tc_inv a b (p48410 a b)
theorem p48412 : (c9067 a b) * TCGen.eval a b TCGen.a = (c9062 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c463 a b)) (p18186 a b)) (p36264 a b)) (p12530 a b)) (p36219 a b)) (p36179 a b)) (p48410 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c463 a b)) (p18349 a b)) (p9392 a b)) (p9394 a b)) (p48399 a b)) (p48397 a b)) rfl
theorem p48413 : (c9062 a b) * TCGen.eval a b TCGen.A = (c9067 a b) := tc_inv a b (p48412 a b)
theorem p48414 : (c803 a b) * TCGen.eval a b TCGen.A = (c9068 a b) := rfl
theorem p48415 : (c9068 a b) * TCGen.eval a b TCGen.a = (c803 a b) := tc_inv a b (p48414 a b)
theorem p48417 : (c825 a b) * TCGen.eval a b TCGen.b = (c9069 a b) := rfl
theorem p48418 : (c9069 a b) * TCGen.eval a b TCGen.B = (c825 a b) := tc_inv a b (p48417 a b)
theorem p48419 : (c9069 a b) * TCGen.eval a b TCGen.b = (c9070 a b) := rfl
theorem p48420 : (c9070 a b) * TCGen.eval a b TCGen.B = (c9069 a b) := tc_inv a b (p48419 a b)
theorem p48421 : (c9070 a b) * TCGen.eval a b TCGen.a = (c9071 a b) := rfl
theorem p48423 : (c9071 a b) * TCGen.eval a b TCGen.a = (c9072 a b) := rfl
theorem p48424 : (c9072 a b) * TCGen.eval a b TCGen.A = (c9071 a b) := tc_inv a b (p48423 a b)
theorem p48425 : (c9072 a b) * TCGen.eval a b TCGen.b = (c8101 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c463 a b)) (p18186 a b)) (p18176 a b)) (p2493 a b)) (p2439 a b)) (p2474 a b)) (p23291 a b)) (p48417 a b)) (p48419 a b)) (p48421 a b)) (p48423 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c463 a b)) (p1261 a b)) (p37192 a b)) (p9394 a b)) (p29085 a b)) (p45862 a b)) rfl
theorem p48426 : (c8101 a b) * TCGen.eval a b TCGen.B = (c9072 a b) := tc_inv a b (p48425 a b)
theorem p48427 : (c5831 a b) * TCGen.eval a b TCGen.B = (c9073 a b) := rfl
theorem p48428 : (c9073 a b) * TCGen.eval a b TCGen.b = (c5831 a b) := tc_inv a b (p48427 a b)
theorem p48429 : (c9073 a b) * TCGen.eval a b TCGen.a = (c9074 a b) := rfl
theorem p48431 : (c9074 a b) * TCGen.eval a b TCGen.a = (c9075 a b) := rfl
theorem p48433 : (c9075 a b) * TCGen.eval a b TCGen.B = (c3169 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c463 a b)) (p18186 a b)) (p18176 a b)) (p17254 a b)) (p7770 a b)) (p2474 a b)) (p23291 a b)) (p23320 a b)) (p48427 a b)) (p48429 a b)) (p48431 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c463 a b)) (p18349 a b)) (p9392 a b)) (p9394 a b)) (p29085 a b)) (p37176 a b)) rfl
theorem p48434 : (c3169 a b) * TCGen.eval a b TCGen.b = (c9075 a b) := tc_inv a b (p48433 a b)
theorem p48435 : (c7960 a b) * TCGen.eval a b TCGen.A = (c2634 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c463 a b)) (p18186 a b)) (p8348 a b)) (p8350 a b)) (p3270 a b)) (p3121 a b)) (p3123 a b)) (p32217 a b)) (p32215 a b)) (p42590 a b)) (p39574 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c463 a b)) (p1261 a b)) (p9834 a b)) (p39508 a b)) (p39504 a b)) (p8671 a b)) rfl
theorem p48436 : (c7960 a b) = (c2635 a b) := tc_col_i a b (p48435 a b) (p8673 a b) rfl
theorem p48437 : (c2635 a b) = (c7960 a b) := tc_sym (p48436 a b)
theorem p48438 : (c7960 a b) = (c2635 a b) := tc_sym (p48437 a b)
theorem p48439 : (c2635 a b) = (c7960 a b) := tc_sym (p48438 a b)
theorem p48440 : (c7954 a b) = (c1680 a b) := tc_col a b (p48439 a b) (p39559 a b) (p39576 a b)
theorem p48441 : (c1680 a b) = (c7954 a b) := tc_sym (p48440 a b)
theorem p48442 : (c7954 a b) = (c1680 a b) := tc_sym (p48441 a b)
theorem p48443 : (c2635 a b) = (c7960 a b) := tc_sym (p48438 a b)
theorem p48444 : (c3345 a b) = (c7959 a b) := tc_col a b (p48443 a b) (p39454 a b) (p39575 a b)
theorem p48445 : (c7959 a b) = (c3345 a b) := tc_sym (p48444 a b)
theorem p48446 : (c1680 a b) = (c7954 a b) := tc_sym (p48442 a b)
theorem p48447 : (c1680 a b) * TCGen.eval a b TCGen.A = (c2635 a b) := tc_cong a b (p48446 a b) (p39560 a b) rfl
theorem p48448 : (c2635 a b) * TCGen.eval a b TCGen.a = (c1680 a b) := tc_inv a b (p48447 a b)
theorem p48449 : (c3345 a b) = (c7959 a b) := tc_sym (p48445 a b)
theorem p48450 : (c3345 a b) * TCGen.eval a b TCGen.A = (c7357 a b) := tc_cong a b (p48449 a b) (p42591 a b) rfl
theorem p48451 : (c7357 a b) * TCGen.eval a b TCGen.a = (c3345 a b) := tc_inv a b (p48450 a b)
theorem p48452 : (c7438 a b) * TCGen.eval a b TCGen.a = (c4791 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c464 a b)) (p1263 a b)) (p18349 a b)) (p18381 a b)) (p8341 a b)) (p39127 a b)) (p39129 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c464 a b)) (p18375 a b)) (p19102 a b)) (p19110 a b)) (p18252 a b)) (p19085 a b)) (p3874 a b)) (p10826 a b)) (p43508 a b)) (p43513 a b)) rfl
theorem p48453 : (c4791 a b) * TCGen.eval a b TCGen.A = (c7438 a b) := tc_inv a b (p48452 a b)
theorem p48454 : (c8789 a b) * TCGen.eval a b TCGen.B = (c710 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c467 a b)) (p17789 a b)) (p18549 a b)) (p18066 a b)) (p40964 a b)) (p46538 a b)) (p46540 a b)) (p46542 a b)) (p46544 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c467 a b)) (p17792 a b)) (p2071 a b)) (p8565 a b)) rfl
theorem p48455 : (c8789 a b) = (c711 a b) := tc_col_i a b (p48454 a b) (p2115 a b) rfl
theorem p48456 : (c711 a b) = (c8789 a b) := tc_sym (p48455 a b)
theorem p48457 : (c8789 a b) = (c711 a b) := tc_sym (p48456 a b)
theorem p48458 : (c711 a b) = (c8789 a b) := tc_sym (p48457 a b)
theorem p48459 : (c3064 a b) = (c8790 a b) := tc_col a b (p48458 a b) (p21783 a b) (p46546 a b)
theorem p48460 : (c8790 a b) = (c3064 a b) := tc_sym (p48459 a b)
theorem p48461 : (c711 a b) = (c8789 a b) := tc_sym (p48457 a b)
theorem p48462 : (c712 a b) = (c8788 a b) := tc_col a b (p48461 a b) (p2117 a b) (p46545 a b)
theorem p48463 : (c8788 a b) = (c712 a b) := tc_sym (p48462 a b)
theorem p48464 : (c3064 a b) = (c8790 a b) := tc_sym (p48460 a b)
theorem p48465 : (c3063 a b) = (c8791 a b) := tc_col a b (p48464 a b) (p10031 a b) (p46548 a b)
theorem p48466 : (c8791 a b) = (c3063 a b) := tc_sym (p48465 a b)
theorem p48467 : (c712 a b) = (c8788 a b) := tc_sym (p48463 a b)
theorem p48468 : (c5601 a b) = (c8787 a b) := tc_col a b (p48467 a b) (p21901 a b) (p46543 a b)
theorem p48469 : (c8787 a b) = (c5601 a b) := tc_sym (p48468 a b)
theorem p48470 : (c3063 a b) = (c8791 a b) := tc_sym (p48466 a b)
theorem p48471 : (c8819 a b) = (c8765 a b) := tc_col a b (p48470 a b) (p46723 a b) (p46550 a b)
theorem p48472 : (c8765 a b) = (c8819 a b) := tc_sym (p48471 a b)
theorem p48473 : (c8819 a b) = (c8765 a b) := tc_sym (p48472 a b)
theorem p48474 : (c5601 a b) = (c8787 a b) := tc_sym (p48469 a b)
theorem p48475 : (c7482 a b) = (c8786 a b) := tc_col a b (p48474 a b) (p48023 a b) (p46541 a b)
theorem p48476 : (c8786 a b) = (c7482 a b) := tc_sym (p48475 a b)
theorem p48477 : (c8765 a b) = (c8819 a b) := tc_sym (p48473 a b)
theorem p48478 : (c8363 a b) = (c8820 a b) := tc_col a b (p48477 a b) (p46461 a b) (p46725 a b)
theorem p48479 : (c8820 a b) = (c8363 a b) := tc_sym (p48478 a b)
theorem p48480 : (c8765 a b) = (c8819 a b) := tc_sym (p48473 a b)
theorem p48481 : (c8765 a b) * TCGen.eval a b TCGen.A = (c3063 a b) := tc_cong a b (p48480 a b) (p46724 a b) rfl
theorem p48482 : (c3063 a b) * TCGen.eval a b TCGen.a = (c8765 a b) := tc_inv a b (p48481 a b)
theorem p48483 : (c7482 a b) = (c8786 a b) := tc_sym (p48476 a b)
theorem p48484 : (c7482 a b) * TCGen.eval a b TCGen.A = (c8091 a b) := tc_cong a b (p48483 a b) (p46539 a b) rfl
theorem p48485 : (c8091 a b) * TCGen.eval a b TCGen.a = (c7482 a b) := tc_inv a b (p48484 a b)
theorem p48486 : (c8363 a b) = (c8820 a b) := tc_sym (p48479 a b)
theorem p48487 : (c8391 a b) = (c8821 a b) := tc_col a b (p48486 a b) (p43047 a b) (p46727 a b)
theorem p48488 : (c8821 a b) = (c8391 a b) := tc_sym (p48487 a b)
theorem p48489 : (c8391 a b) = (c8821 a b) := tc_sym (p48488 a b)
theorem p48490 : (c8812 a b) = (c8822 a b) := tc_col a b (p48489 a b) (p46625 a b) (p46729 a b)
theorem p48491 : (c8822 a b) = (c8812 a b) := tc_sym (p48490 a b)
theorem p48492 : (c8812 a b) = (c8822 a b) := tc_sym (p48491 a b)
theorem p48493 : (c8812 a b) * TCGen.eval a b TCGen.a = (c8823 a b) := tc_cong a b (p48492 a b) (p46731 a b) rfl
theorem p48495 : (c8812 a b) = (c8822 a b) := tc_sym (p48491 a b)
theorem p48496 : (c8812 a b) * TCGen.eval a b TCGen.b = (c8949 a b) := tc_cong a b (p48495 a b) (p47693 a b) rfl
theorem p48498 : (c8812 a b) = (c8822 a b) := tc_sym (p48491 a b)
theorem p48499 : (c8812 a b) * TCGen.eval a b TCGen.B = (c8889 a b) := tc_cong a b (p48498 a b) (p47079 a b) rfl
theorem p48500 : (c8889 a b) * TCGen.eval a b TCGen.b = (c8812 a b) := tc_inv a b (p48499 a b)
theorem p48501 : (c1682 a b) * TCGen.eval a b TCGen.A = (c9076 a b) := rfl
theorem p48502 : (c9076 a b) * TCGen.eval a b TCGen.a = (c1682 a b) := tc_inv a b (p48501 a b)
theorem p48504 : (c6426 a b) * TCGen.eval a b TCGen.a = (c5108 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c467 a b)) (p17789 a b)) (p5250 a b)) (p18223 a b)) (p28605 a b)) (p8894 a b)) (p28575 a b)) (p3768 a b)) (p10915 a b)) (p40386 a b)) (p40374 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c467 a b)) (p17792 a b)) (p2071 a b)) (p6173 a b)) (p17179 a b)) (p41722 a b)) rfl
theorem p48505 : (c5108 a b) * TCGen.eval a b TCGen.A = (c6426 a b) := tc_inv a b (p48504 a b)
theorem p48506 : (c8631 a b) * TCGen.eval a b TCGen.A = (c2328 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c467 a b)) (p17789 a b)) (p5250 a b)) (p18586 a b)) (p4773 a b)) (p4775 a b)) (p39028 a b)) (p41943 a b)) (p41961 a b)) (p47164 a b)) (p45122 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c467 a b)) (p17818 a b)) (p17152 a b)) (p17853 a b)) (p17848 a b)) (p7499 a b)) rfl
theorem p48507 : (c8631 a b) = (c4519 a b) := tc_col_i a b (p48506 a b) (p42087 a b) rfl
theorem p48508 : (c4519 a b) = (c8631 a b) := tc_sym (p48507 a b)
theorem p48509 : (c8631 a b) = (c4519 a b) := tc_sym (p48508 a b)
theorem p48510 : (c4519 a b) = (c8631 a b) := tc_sym (p48509 a b)
theorem p48511 : (c1148 a b) = (c8632 a b) := tc_col a b (p48510 a b) (p15404 a b) (p45078 a b)
theorem p48512 : (c8632 a b) = (c1148 a b) := tc_sym (p48511 a b)
theorem p48513 : (c4519 a b) = (c8631 a b) := tc_sym (p48509 a b)
theorem p48514 : (c8964 a b) = (c1866 a b) := tc_col a b (p48513 a b) (p47800 a b) (p45077 a b)
theorem p48515 : (c1866 a b) = (c8964 a b) := tc_sym (p48514 a b)
theorem p48516 : (c8964 a b) = (c1866 a b) := tc_sym (p48515 a b)
theorem p48517 : (c4519 a b) = (c8631 a b) := tc_sym (p48509 a b)
theorem p48518 : (c8969 a b) = (c8643 a b) := tc_col a b (p48517 a b) (p47812 a b) (p45121 a b)
theorem p48519 : (c8643 a b) = (c8969 a b) := tc_sym (p48518 a b)
theorem p48520 : (c8969 a b) = (c8643 a b) := tc_sym (p48519 a b)
theorem p48521 : (c1148 a b) = (c8632 a b) := tc_sym (p48512 a b)
theorem p48522 : (c4466 a b) = (c8633 a b) := tc_col a b (p48521 a b) (p35948 a b) (p45080 a b)
theorem p48523 : (c8633 a b) = (c4466 a b) := tc_sym (p48522 a b)
theorem p48524 : (c1866 a b) = (c8964 a b) := tc_sym (p48516 a b)
theorem p48525 : (c1867 a b) = (c8965 a b) := tc_col a b (p48524 a b) (p5789 a b) (p47802 a b)
theorem p48526 : (c8965 a b) = (c1867 a b) := tc_sym (p48525 a b)
theorem p48527 : (c1866 a b) = (c8964 a b) := tc_sym (p48516 a b)
theorem p48528 : (c1866 a b) * TCGen.eval a b TCGen.B = (c4519 a b) := tc_cong a b (p48527 a b) (p47801 a b) rfl
theorem p48529 : (c4519 a b) * TCGen.eval a b TCGen.b = (c1866 a b) := tc_inv a b (p48528 a b)
theorem p48530 : (c8643 a b) = (c8969 a b) := tc_sym (p48520 a b)
theorem p48531 : (c8643 a b) * TCGen.eval a b TCGen.b = (c4519 a b) := tc_cong a b (p48530 a b) (p47813 a b) rfl
theorem p48532 : (c4519 a b) * TCGen.eval a b TCGen.B = (c8643 a b) := tc_inv a b (p48531 a b)
theorem p48533 : (c8643 a b) = (c8969 a b) := tc_sym (p48520 a b)
theorem p48534 : (c1867 a b) = (c8970 a b) := tc_col a b (p48533 a b) (p45718 a b) (p47814 a b)
theorem p48535 : (c8970 a b) = (c1867 a b) := tc_sym (p48534 a b)
theorem p48536 : (c4466 a b) = (c8633 a b) := tc_sym (p48523 a b)
theorem p48537 : (c7663 a b) = (c8634 a b) := tc_col a b (p48536 a b) (p35941 a b) (p45082 a b)
theorem p48538 : (c8634 a b) = (c7663 a b) := tc_sym (p48537 a b)
theorem p48539 : (c1867 a b) = (c8965 a b) := tc_sym (p48526 a b)
theorem p48540 : (c8581 a b) = (c8966 a b) := tc_col a b (p48539 a b) (p44948 a b) (p47804 a b)
theorem p48541 : (c8966 a b) = (c8581 a b) := tc_sym (p48540 a b)
theorem p48542 : (c1867 a b) = (c8970 a b) := tc_sym (p48535 a b)
theorem p48543 : (c8581 a b) = (c8971 a b) := tc_col a b (p48542 a b) (p44948 a b) (p47816 a b)
theorem p48544 : (c8971 a b) = (c8581 a b) := tc_sym (p48543 a b)
theorem p48545 : (c7663 a b) = (c8634 a b) := tc_sym (p48538 a b)
theorem p48546 : (c8244 a b) = (c8635 a b) := tc_col a b (p48545 a b) (p42243 a b) (p45084 a b)
theorem p48547 : (c8635 a b) = (c8244 a b) := tc_sym (p48546 a b)
theorem p48548 : (c8581 a b) = (c8966 a b) := tc_sym (p48541 a b)
theorem p48549 : (c7964 a b) = (c8967 a b) := tc_col a b (p48548 a b) (p46230 a b) (p47806 a b)
theorem p48550 : (c8967 a b) = (c7964 a b) := tc_sym (p48549 a b)
theorem p48551 : (c8581 a b) = (c8971 a b) := tc_sym (p48544 a b)
theorem p48552 : (c7964 a b) = (c8972 a b) := tc_col a b (p48551 a b) (p46230 a b) (p47818 a b)
theorem p48553 : (c8972 a b) = (c7964 a b) := tc_sym (p48552 a b)
theorem p48554 : (c8244 a b) = (c8635 a b) := tc_sym (p48547 a b)
theorem p48555 : (c8244 a b) * TCGen.eval a b TCGen.a = (c8636 a b) := tc_cong a b (p48554 a b) (p45086 a b) rfl
theorem p48556 : (c8636 a b) * TCGen.eval a b TCGen.A = (c8244 a b) := tc_inv a b (p48555 a b)
theorem p48557 : (c7964 a b) = (c8967 a b) := tc_sym (p48550 a b)
theorem p48558 : (c7963 a b) = (c8968 a b) := tc_col a b (p48557 a b) (p39589 a b) (p47808 a b)
theorem p48559 : (c8968 a b) = (c7963 a b) := tc_sym (p48558 a b)
theorem p48560 : (c7964 a b) = (c8972 a b) := tc_sym (p48553 a b)
theorem p48561 : (c7964 a b) * TCGen.eval a b TCGen.B = (c3034 a b) := tc_cong a b (p48560 a b) (p47820 a b) rfl
theorem p48562 : (c3034 a b) * TCGen.eval a b TCGen.b = (c7964 a b) := tc_inv a b (p48561 a b)
theorem p48563 : (c7963 a b) = (c8968 a b) := tc_sym (p48559 a b)
theorem p48564 : (c7963 a b) * TCGen.eval a b TCGen.b = (c3035 a b) := tc_cong a b (p48563 a b) (p47810 a b) rfl
theorem p48565 : (c3035 a b) * TCGen.eval a b TCGen.B = (c7963 a b) := tc_inv a b (p48564 a b)
theorem p48566 : (c7343 a b) * TCGen.eval a b TCGen.b = (c4124 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c468 a b)) (p1271 a b)) (p17789 a b)) (p5250 a b)) (p5029 a b)) (p4904 a b)) (p4889 a b)) (p4891 a b)) (p3717 a b)) (p13127 a b)) (p32176 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c468 a b)) (p1272 a b)) (p1411 a b)) (p1398 a b)) (p1395 a b)) (p14047 a b)) rfl
theorem p48568 : (c9045 a b) * TCGen.eval a b TCGen.B = (c498 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c468 a b)) (p1271 a b)) (p17789 a b)) (p5493 a b)) (p4997 a b)) (p4904 a b)) (p4889 a b)) (p4998 a b)) (p11605 a b)) (p13127 a b)) (p32176 a b)) (p48240 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c468 a b)) (p8373 a b)) (p13965 a b)) (p1398 a b)) (p1395 a b)) rfl
theorem p48569 : (c9045 a b) = (c4108 a b) := tc_col_i a b (p48568 a b) (p14010 a b) rfl
theorem p48570 : (c4108 a b) = (c9045 a b) := tc_sym (p48569 a b)
theorem p48571 : (c9045 a b) = (c4108 a b) := tc_sym (p48570 a b)
theorem p48572 : (c4108 a b) = (c9045 a b) := tc_sym (p48571 a b)
theorem p48573 : (c4120 a b) = (c9013 a b) := tc_col a b (p48572 a b) (p14037 a b) (p48242 a b)
theorem p48574 : (c9013 a b) = (c4120 a b) := tc_sym (p48573 a b)
theorem p48575 : (c4108 a b) = (c9045 a b) := tc_sym (p48571 a b)
theorem p48576 : (c4108 a b) * TCGen.eval a b TCGen.b = (c7343 a b) := tc_cong a b (p48575 a b) (p48241 a b) rfl
theorem p48577 : (c7343 a b) * TCGen.eval a b TCGen.B = (c4108 a b) := tc_inv a b (p48576 a b)
theorem p48578 : (c4120 a b) = (c9013 a b) := tc_sym (p48574 a b)
theorem p48579 : (c4121 a b) = (c9014 a b) := tc_col a b (p48578 a b) (p14039 a b) (p47965 a b)
theorem p48580 : (c9014 a b) = (c4121 a b) := tc_sym (p48579 a b)
theorem p48581 : (c4120 a b) = (c9013 a b) := tc_sym (p48574 a b)
theorem p48582 : (c4120 a b) * TCGen.eval a b TCGen.B = (c2422 a b) := tc_cong a b (p48581 a b) (p47964 a b) rfl
theorem p48583 : (c2422 a b) * TCGen.eval a b TCGen.b = (c4120 a b) := tc_inv a b (p48582 a b)
theorem p48584 : (c4121 a b) = (c9014 a b) := tc_sym (p48580 a b)
theorem p48585 : (c4121 a b) * TCGen.eval a b TCGen.a = (c575 a b) := tc_cong a b (p48584 a b) (p47967 a b) rfl
theorem p48586 : (c575 a b) * TCGen.eval a b TCGen.A = (c4121 a b) := tc_inv a b (p48585 a b)
theorem p48587 : (c4121 a b) = (c9014 a b) := tc_sym (p48580 a b)
theorem p48588 : (c4122 a b) = (c7039 a b) := tc_col a b (p48587 a b) (p14041 a b) (p48138 a b)
theorem p48589 : (c7039 a b) = (c4122 a b) := tc_sym (p48588 a b)
theorem p48590 : (c4121 a b) = (c9014 a b) := tc_sym (p48580 a b)
theorem p48591 : (c4121 a b) * TCGen.eval a b TCGen.b = (c2421 a b) := tc_cong a b (p48590 a b) (p47970 a b) rfl
theorem p48592 : (c2421 a b) * TCGen.eval a b TCGen.B = (c4121 a b) := tc_inv a b (p48591 a b)
theorem p48593 : (c4122 a b) = (c7039 a b) := tc_sym (p48589 a b)
theorem p48594 : (c4122 a b) * TCGen.eval a b TCGen.A = (c9038 a b) := tc_cong a b (p48593 a b) (p48165 a b) rfl
theorem p48595 : (c9038 a b) * TCGen.eval a b TCGen.a = (c4122 a b) := tc_inv a b (p48594 a b)
theorem p48596 : (c4122 a b) = (c7039 a b) := tc_sym (p48589 a b)
theorem p48597 : (c4123 a b) = (c7034 a b) := tc_col a b (p48596 a b) (p14043 a b) (p28141 a b)
theorem p48598 : (c7034 a b) = (c4123 a b) := tc_sym (p48597 a b)
theorem p48599 : (c4122 a b) = (c7039 a b) := tc_sym (p48589 a b)
theorem p48600 : (c4122 a b) * TCGen.eval a b TCGen.B = (c7040 a b) := tc_cong a b (p48599 a b) (p28142 a b) rfl
theorem p48601 : (c7040 a b) * TCGen.eval a b TCGen.b = (c4122 a b) := tc_inv a b (p48600 a b)
theorem p48602 : (c4123 a b) = (c7034 a b) := tc_sym (p48598 a b)
theorem p48603 : (c8337 a b) = (c993 a b) := tc_col a b (p48602 a b) (p42759 a b) (p28127 a b)
theorem p48604 : (c993 a b) = (c8337 a b) := tc_sym (p48603 a b)
theorem p48605 : (c8337 a b) = (c993 a b) := tc_sym (p48604 a b)
theorem p48606 : (c4123 a b) = (c7034 a b) := tc_sym (p48598 a b)
theorem p48607 : (c4901 a b) = (c7035 a b) := tc_col a b (p48606 a b) (p44722 a b) (p28128 a b)
theorem p48608 : (c7035 a b) = (c4901 a b) := tc_sym (p48607 a b)
theorem p48609 : (c993 a b) = (c8337 a b) := tc_sym (p48605 a b)
theorem p48610 : (c993 a b) * TCGen.eval a b TCGen.a = (c4123 a b) := tc_cong a b (p48609 a b) (p42758 a b) rfl
theorem p48611 : (c4123 a b) * TCGen.eval a b TCGen.A = (c993 a b) := tc_inv a b (p48610 a b)
theorem p48612 : (c993 a b) = (c8337 a b) := tc_sym (p48605 a b)
theorem p48613 : (c992 a b) = (c8963 a b) := tc_col a b (p48612 a b) (p2974 a b) (p47799 a b)
theorem p48614 : (c8963 a b) = (c992 a b) := tc_sym (p48613 a b)
theorem p48615 : (c993 a b) = (c8337 a b) := tc_sym (p48605 a b)
theorem p48616 : (c8333 a b) = (c8336 a b) := tc_col a b (p48615 a b) (p42708 a b) (p42757 a b)
theorem p48617 : (c8336 a b) = (c8333 a b) := tc_sym (p48616 a b)
theorem p48618 : (c4901 a b) = (c7035 a b) := tc_sym (p48608 a b)
theorem p48619 : (c4900 a b) = (c4083 a b) := tc_col a b (p48618 a b) (p16768 a b) (p48152 a b)
theorem p48620 : (c4083 a b) = (c4900 a b) := tc_sym (p48619 a b)
theorem p48621 : (c4900 a b) = (c4083 a b) := tc_sym (p48620 a b)
theorem p48622 : (c4901 a b) = (c7035 a b) := tc_sym (p48608 a b)
theorem p48623 : (c4901 a b) * TCGen.eval a b TCGen.b = (c7036 a b) := tc_cong a b (p48622 a b) (p28130 a b) rfl
theorem p48624 : (c7036 a b) * TCGen.eval a b TCGen.B = (c4901 a b) := tc_inv a b (p48623 a b)
theorem p48625 : (c992 a b) = (c8963 a b) := tc_sym (p48614 a b)
theorem p48626 : (c1018 a b) = (c8962 a b) := tc_col a b (p48625 a b) (p3031 a b) (p47797 a b)
theorem p48627 : (c8962 a b) = (c1018 a b) := tc_sym (p48626 a b)
theorem p48628 : (c8333 a b) = (c8336 a b) := tc_sym (p48617 a b)
theorem p48629 : (c8333 a b) * TCGen.eval a b TCGen.A = (c8328 a b) := tc_cong a b (p48628 a b) (p42755 a b) rfl
theorem p48630 : (c8328 a b) * TCGen.eval a b TCGen.a = (c8333 a b) := tc_inv a b (p48629 a b)
theorem p48631 : (c4083 a b) = (c4900 a b) := tc_sym (p48621 a b)
theorem p48632 : (c4083 a b) * TCGen.eval a b TCGen.a = (c4901 a b) := tc_cong a b (p48631 a b) (p16767 a b) rfl
theorem p48633 : (c4901 a b) * TCGen.eval a b TCGen.A = (c4083 a b) := tc_inv a b (p48632 a b)
theorem p48634 : (c4083 a b) = (c4900 a b) := tc_sym (p48621 a b)
theorem p48635 : (c4082 a b) = (c4899 a b) := tc_col a b (p48634 a b) (p13906 a b) (p16766 a b)
theorem p48636 : (c4899 a b) = (c4082 a b) := tc_sym (p48635 a b)
theorem p48637 : (c1018 a b) = (c8962 a b) := tc_sym (p48627 a b)
theorem p48638 : (c2273 a b) = (c2323 a b) := tc_col a b (p48637 a b) (p21647 a b) (p47795 a b)
theorem p48639 : (c2323 a b) = (c2273 a b) := tc_sym (p48638 a b)
theorem p48640 : (c4082 a b) = (c4899 a b) := tc_sym (p48636 a b)
theorem p48641 : (c5270 a b) = (c4898 a b) := tc_col a b (p48640 a b) (p37645 a b) (p16764 a b)
theorem p48642 : (c4898 a b) = (c5270 a b) := tc_sym (p48641 a b)
theorem p48643 : (c5270 a b) = (c4898 a b) := tc_sym (p48642 a b)
theorem p48644 : (c2273 a b) = (c2323 a b) := tc_sym (p48639 a b)
theorem p48645 : (c6964 a b) = (c1496 a b) := tc_col a b (p48644 a b) (p27875 a b) (p7451 a b)
theorem p48646 : (c1496 a b) = (c6964 a b) := tc_sym (p48645 a b)
theorem p48647 : (c6964 a b) = (c1496 a b) := tc_sym (p48646 a b)
theorem p48648 : (c2273 a b) = (c2323 a b) := tc_sym (p48639 a b)
theorem p48649 : (c2235 a b) = (c2324 a b) := tc_col a b (p48648 a b) (p7187 a b) (p7452 a b)
theorem p48650 : (c2324 a b) = (c2235 a b) := tc_sym (p48649 a b)
theorem p48651 : (c4898 a b) = (c5270 a b) := tc_sym (p48643 a b)
theorem p48652 : (c4898 a b) * TCGen.eval a b TCGen.a = (c5271 a b) := tc_cong a b (p48651 a b) (p19840 a b) rfl
theorem p48653 : (c5271 a b) * TCGen.eval a b TCGen.A = (c4898 a b) := tc_inv a b (p48652 a b)
theorem p48654 : (c4898 a b) = (c5270 a b) := tc_sym (p48643 a b)
theorem p48655 : (c4897 a b) = (c5969 a b) := tc_col a b (p48654 a b) (p16762 a b) (p37635 a b)
theorem p48656 : (c5969 a b) = (c4897 a b) := tc_sym (p48655 a b)
theorem p48657 : (c4898 a b) = (c5270 a b) := tc_sym (p48643 a b)
theorem p48658 : (c4898 a b) * TCGen.eval a b TCGen.b = (c4082 a b) := tc_cong a b (p48657 a b) (p37646 a b) rfl
theorem p48659 : (c4082 a b) * TCGen.eval a b TCGen.B = (c4898 a b) := tc_inv a b (p48658 a b)
theorem p48660 : (c4898 a b) = (c5270 a b) := tc_sym (p48643 a b)
theorem p48661 : (c4908 a b) = (c5269 a b) := tc_col a b (p48660 a b) (p16785 a b) (p19839 a b)
theorem p48662 : (c5269 a b) = (c4908 a b) := tc_sym (p48661 a b)
theorem p48663 : (c1496 a b) = (c6964 a b) := tc_sym (p48647 a b)
theorem p48664 : (c1496 a b) * TCGen.eval a b TCGen.a = (c2273 a b) := tc_cong a b (p48663 a b) (p27874 a b) rfl
theorem p48665 : (c2273 a b) * TCGen.eval a b TCGen.A = (c1496 a b) := tc_inv a b (p48664 a b)
theorem p48666 : (c1496 a b) = (c6964 a b) := tc_sym (p48647 a b)
theorem p48667 : (c1497 a b) = (c6919 a b) := tc_col a b (p48666 a b) (p4513 a b) (p27873 a b)
theorem p48668 : (c6919 a b) = (c1497 a b) := tc_sym (p48667 a b)
theorem p48669 : (c2235 a b) = (c2324 a b) := tc_sym (p48650 a b)
theorem p48670 : (c2236 a b) = (c2210 a b) := tc_col a b (p48669 a b) (p7085 a b) (p7454 a b)
theorem p48671 : (c2210 a b) = (c2236 a b) := tc_sym (p48670 a b)
theorem p48672 : (c2236 a b) = (c2210 a b) := tc_sym (p48671 a b)
theorem p48673 : (c4897 a b) = (c5969 a b) := tc_sym (p48656 a b)
theorem p48674 : (c7325 a b) = (c7878 a b) := tc_col a b (p48673 a b) (p37411 a b) (p37713 a b)
theorem p48675 : (c7878 a b) = (c7325 a b) := tc_sym (p48674 a b)
theorem p48676 : (c4897 a b) = (c5969 a b) := tc_sym (p48656 a b)
theorem p48677 : (c7817 a b) = (c5968 a b) := tc_col a b (p48676 a b) (p37413 a b) (p23933 a b)
theorem p48678 : (c5968 a b) = (c7817 a b) := tc_sym (p48677 a b)
theorem p48679 : (c7817 a b) = (c5968 a b) := tc_sym (p48678 a b)
theorem p48680 : (c4908 a b) = (c5269 a b) := tc_sym (p48662 a b)
theorem p48681 : (c4908 a b) * TCGen.eval a b TCGen.A = (c5268 a b) := tc_cong a b (p48680 a b) (p19837 a b) rfl
theorem p48682 : (c5268 a b) * TCGen.eval a b TCGen.a = (c4908 a b) := tc_inv a b (p48681 a b)
theorem p48683 : (c4908 a b) = (c5269 a b) := tc_sym (p48662 a b)
theorem p48684 : (c4909 a b) = (c7845 a b) := tc_col a b (p48683 a b) (p16787 a b) (p37572 a b)
theorem p48685 : (c7845 a b) = (c4909 a b) := tc_sym (p48684 a b)
theorem p48686 : (c1497 a b) = (c6919 a b) := tc_sym (p48668 a b)
theorem p48687 : (c2335 a b) = (c6920 a b) := tc_col a b (p48686 a b) (p7516 a b) (p27756 a b)
theorem p48688 : (c6920 a b) = (c2335 a b) := tc_sym (p48687 a b)
theorem p48689 : (c1497 a b) = (c6919 a b) := tc_sym (p48668 a b)
theorem p48690 : (c1498 a b) = (c6918 a b) := tc_col a b (p48689 a b) (p4515 a b) (p27755 a b)
theorem p48691 : (c6918 a b) = (c1498 a b) := tc_sym (p48690 a b)
theorem p48692 : (c2210 a b) = (c2236 a b) := tc_sym (p48672 a b)
theorem p48693 : (c2210 a b) * TCGen.eval a b TCGen.A = (c2235 a b) := tc_cong a b (p48692 a b) (p7086 a b) rfl
theorem p48694 : (c2235 a b) * TCGen.eval a b TCGen.a = (c2210 a b) := tc_inv a b (p48693 a b)
theorem p48695 : (c2210 a b) = (c2236 a b) := tc_sym (p48672 a b)
theorem p48696 : (c1981 a b) = (c2237 a b) := tc_col a b (p48695 a b) (p7870 a b) (p7087 a b)
theorem p48697 : (c2237 a b) = (c1981 a b) := tc_sym (p48696 a b)
theorem p48698 : (c7325 a b) = (c7878 a b) := tc_sym (p48675 a b)
theorem p48699 : (c7325 a b) * TCGen.eval a b TCGen.A = (c7877 a b) := tc_cong a b (p48698 a b) (p37711 a b) rfl
theorem p48700 : (c7877 a b) * TCGen.eval a b TCGen.a = (c7325 a b) := tc_inv a b (p48699 a b)
theorem p48701 : (c5968 a b) = (c7817 a b) := tc_sym (p48679 a b)
theorem p48702 : (c5967 a b) = (c7913 a b) := tc_col a b (p48701 a b) (p23931 a b) (p37911 a b)
theorem p48703 : (c7913 a b) = (c5967 a b) := tc_sym (p48702 a b)
theorem p48704 : (c5968 a b) = (c7817 a b) := tc_sym (p48679 a b)
theorem p48705 : (c5968 a b) * TCGen.eval a b TCGen.A = (c7902 a b) := tc_cong a b (p48704 a b) (p37775 a b) rfl
theorem p48706 : (c7902 a b) * TCGen.eval a b TCGen.a = (c5968 a b) := tc_inv a b (p48705 a b)
theorem p48707 : (c5968 a b) = (c7817 a b) := tc_sym (p48679 a b)
theorem p48708 : (c5968 a b) * TCGen.eval a b TCGen.b = (c4897 a b) := tc_cong a b (p48707 a b) (p37414 a b) rfl
theorem p48709 : (c4897 a b) * TCGen.eval a b TCGen.B = (c5968 a b) := tc_inv a b (p48708 a b)
theorem p48710 : (c5968 a b) = (c7817 a b) := tc_sym (p48679 a b)
theorem p48711 : (c5968 a b) * TCGen.eval a b TCGen.B = (c7326 a b) := tc_cong a b (p48710 a b) (p37415 a b) rfl
theorem p48712 : (c7326 a b) * TCGen.eval a b TCGen.b = (c5968 a b) := tc_inv a b (p48711 a b)
theorem p48713 : (c4909 a b) = (c7845 a b) := tc_sym (p48685 a b)
theorem p48714 : (c4909 a b) * TCGen.eval a b TCGen.A = (c7844 a b) := tc_cong a b (p48713 a b) (p37570 a b) rfl
theorem p48716 : (c2335 a b) = (c6920 a b) := tc_sym (p48688 a b)
theorem p48717 : (c8249 a b) = (c6921 a b) := tc_col a b (p48716 a b) (p42289 a b) (p27758 a b)
theorem p48718 : (c6921 a b) = (c8249 a b) := tc_sym (p48717 a b)
theorem p48719 : (c8249 a b) = (c6921 a b) := tc_sym (p48718 a b)
theorem p48720 : (c1498 a b) = (c6918 a b) := tc_sym (p48691 a b)
theorem p48721 : (c1498 a b) * TCGen.eval a b TCGen.A = (c2396 a b) := tc_cong a b (p48720 a b) (p28021 a b) rfl
theorem p48722 : (c2396 a b) * TCGen.eval a b TCGen.a = (c1498 a b) := tc_inv a b (p48721 a b)
theorem p48723 : (c1498 a b) = (c6918 a b) := tc_sym (p48691 a b)
theorem p48724 : (c1476 a b) = (c8253 a b) := tc_col a b (p48723 a b) (p20910 a b) (p42298 a b)
theorem p48725 : (c8253 a b) = (c1476 a b) := tc_sym (p48724 a b)
theorem p48726 : (c1498 a b) = (c6918 a b) := tc_sym (p48691 a b)
theorem p48727 : (c8263 a b) = (c2992 a b) := tc_col a b (p48726 a b) (p42330 a b) (p42203 a b)
theorem p48728 : (c2992 a b) = (c8263 a b) := tc_sym (p48727 a b)
theorem p48729 : (c8263 a b) = (c2992 a b) := tc_sym (p48728 a b)
theorem p48730 : (c1981 a b) = (c2237 a b) := tc_sym (p48697 a b)
theorem p48731 : (c2437 a b) = (c2238 a b) := tc_col a b (p48730 a b) (p7973 a b) (p7089 a b)
theorem p48732 : (c2238 a b) = (c2437 a b) := tc_sym (p48731 a b)
theorem p48733 : (c2437 a b) = (c2238 a b) := tc_sym (p48732 a b)
theorem p48734 : (c5967 a b) = (c7913 a b) := tc_sym (p48703 a b)
theorem p48735 : (c5967 a b) * TCGen.eval a b TCGen.b = (c2238 a b) := tc_cong a b (p48734 a b) (p40560 a b) rfl
theorem p48736 : (c2238 a b) * TCGen.eval a b TCGen.B = (c5967 a b) := tc_inv a b (p48735 a b)
theorem p48740 : (c6921 a b) = (c8249 a b) := tc_sym (p48719 a b)
theorem p48741 : (c6921 a b) * TCGen.eval a b TCGen.A = (c6924 a b) := tc_cong a b (p48740 a b) (p42287 a b) rfl
theorem p48743 : (c6921 a b) = (c8249 a b) := tc_sym (p48719 a b)
theorem p48744 : (c6921 a b) * TCGen.eval a b TCGen.b = (c2335 a b) := tc_cong a b (p48743 a b) (p42288 a b) rfl
theorem p48745 : (c2335 a b) * TCGen.eval a b TCGen.B = (c6921 a b) := tc_inv a b (p48744 a b)
theorem p48746 : (c6921 a b) = (c8249 a b) := tc_sym (p48719 a b)
theorem p48747 : (c6921 a b) * TCGen.eval a b TCGen.B = (c8280 a b) := tc_cong a b (p48746 a b) (p42374 a b) rfl
theorem p48749 : (c1476 a b) = (c8253 a b) := tc_sym (p48725 a b)
theorem p48750 : (c1476 a b) * TCGen.eval a b TCGen.b = (c2991 a b) := tc_cong a b (p48749 a b) (p42300 a b) rfl
theorem p48751 : (c2991 a b) * TCGen.eval a b TCGen.B = (c1476 a b) := tc_inv a b (p48750 a b)
theorem p48752 : (c2992 a b) = (c8263 a b) := tc_sym (p48729 a b)
theorem p48753 : (c6989 a b) = (c8262 a b) := tc_col a b (p48752 a b) (p42199 a b) (p42328 a b)
theorem p48754 : (c8262 a b) = (c6989 a b) := tc_sym (p48753 a b)
theorem p48755 : (c2992 a b) = (c8263 a b) := tc_sym (p48729 a b)
theorem p48756 : (c2992 a b) * TCGen.eval a b TCGen.b = (c1498 a b) := tc_cong a b (p48755 a b) (p42329 a b) rfl
theorem p48757 : (c1498 a b) * TCGen.eval a b TCGen.B = (c2992 a b) := tc_inv a b (p48756 a b)
theorem p48758 : (c2238 a b) = (c2437 a b) := tc_sym (p48733 a b)
theorem p48759 : (c2238 a b) * TCGen.eval a b TCGen.A = (c1981 a b) := tc_cong a b (p48758 a b) (p7974 a b) rfl
theorem p48760 : (c1981 a b) * TCGen.eval a b TCGen.a = (c2238 a b) := tc_inv a b (p48759 a b)
theorem p48761 : (c6989 a b) = (c8262 a b) := tc_sym (p48754 a b)
theorem p48762 : (c6989 a b) * TCGen.eval a b TCGen.A = (c7002 a b) := tc_cong a b (p48761 a b) (p42326 a b) rfl
theorem p48764 : (c4786 a b) * TCGen.eval a b TCGen.b = (c8065 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c468 a b)) (p1271 a b)) (p17792 a b)) (p2071 a b)) (p17407 a b)) (p37017 a b)) (p44848 a b)) (p16442 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c468 a b)) (p1272 a b)) (p1274 a b)) (p1365 a b)) (p1355 a b)) (p8295 a b)) (p40758 a b)) (p9529 a b)) (p40745 a b)) rfl
theorem p48765 : (c8065 a b) * TCGen.eval a b TCGen.B = (c4786 a b) := tc_inv a b (p48764 a b)
theorem p48766 : (c8090 a b) * TCGen.eval a b TCGen.b = (c9077 a b) := rfl
theorem p48767 : (c9077 a b) * TCGen.eval a b TCGen.B = (c8090 a b) := tc_inv a b (p48766 a b)
theorem p48768 : (c9077 a b) * TCGen.eval a b TCGen.a = (c9078 a b) := rfl
theorem p48769 : (c9078 a b) * TCGen.eval a b TCGen.A = (c9077 a b) := tc_inv a b (p48768 a b)
theorem p48770 : (c9078 a b) * TCGen.eval a b TCGen.a = (c4124 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c469 a b)) (p1274 a b)) (p1331 a b)) (p1471 a b)) (p3466 a b)) (p40959 a b)) (p48766 a b)) (p48768 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c469 a b)) (p1411 a b)) (p1398 a b)) (p1395 a b)) (p14047 a b)) rfl
theorem p48771 : (c4124 a b) * TCGen.eval a b TCGen.A = (c9078 a b) := tc_inv a b (p48770 a b)
theorem p48772 : (c3494 a b) * TCGen.eval a b TCGen.b = (c8569 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c469 a b)) (p1274 a b)) (p1331 a b)) (p1471 a b)) (p1473 a b)) (p4801 a b)) (p39546 a b)) (p11254 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c469 a b)) (p1411 a b)) (p13966 a b)) (p15622 a b)) (p15597 a b)) (p46067 a b)) (p46208 a b)) (p44917 a b)) (p44914 a b)) rfl
theorem p48773 : (c3494 a b) = (c8641 a b) := tc_col_i a b (p48772 a b) (p45101 a b) rfl
theorem p48774 : (c8641 a b) = (c3494 a b) := tc_sym (p48773 a b)
theorem p48775 : (c3494 a b) = (c8641 a b) := tc_sym (p48774 a b)
theorem p48776 : (c3495 a b) = (c8640 a b) := tc_col a b (p48775 a b) (p11256 a b) (p45099 a b)
theorem p48777 : (c8640 a b) = (c3495 a b) := tc_sym (p48776 a b)
theorem p48778 : (c3494 a b) = (c8641 a b) := tc_sym (p48774 a b)
theorem p48779 : (c3494 a b) * TCGen.eval a b TCGen.A = (c8743 a b) := tc_cong a b (p48778 a b) (p46236 a b) rfl
theorem p48780 : (c8743 a b) * TCGen.eval a b TCGen.a = (c3494 a b) := tc_inv a b (p48779 a b)
theorem p48781 : (c3494 a b) = (c8641 a b) := tc_sym (p48774 a b)
theorem p48782 : (c3494 a b) * TCGen.eval a b TCGen.b = (c8569 a b) := tc_cong a b (p48781 a b) (p45100 a b) rfl
theorem p48783 : (c8569 a b) * TCGen.eval a b TCGen.B = (c3494 a b) := tc_inv a b (p48782 a b)
theorem p48784 : (c3495 a b) = (c8640 a b) := tc_sym (p48777 a b)
theorem p48785 : (c3496 a b) = (c8004 a b) := tc_col a b (p48784 a b) (p11258 a b) (p45097 a b)
theorem p48786 : (c8004 a b) = (c3496 a b) := tc_sym (p48785 a b)
theorem p48787 : (c3496 a b) = (c8004 a b) := tc_sym (p48786 a b)
theorem p48788 : (c3496 a b) * TCGen.eval a b TCGen.A = (c3566 a b) := tc_cong a b (p48787 a b) (p39814 a b) rfl
theorem p48789 : (c3566 a b) * TCGen.eval a b TCGen.a = (c3496 a b) := tc_inv a b (p48788 a b)
theorem p48790 : (c3496 a b) = (c8004 a b) := tc_sym (p48786 a b)
theorem p48791 : (c4740 a b) = (c8005 a b) := tc_col a b (p48790 a b) (p30659 a b) (p39815 a b)
theorem p48792 : (c8005 a b) = (c4740 a b) := tc_sym (p48791 a b)
theorem p48793 : (c4740 a b) = (c8005 a b) := tc_sym (p48792 a b)
theorem p48794 : (c4740 a b) * TCGen.eval a b TCGen.a = (c7987 a b) := tc_cong a b (p48793 a b) (p39817 a b) rfl
theorem p48795 : (c7987 a b) * TCGen.eval a b TCGen.A = (c4740 a b) := tc_inv a b (p48794 a b)
theorem p48796 : (c3493 a b) * TCGen.eval a b TCGen.B = (c8685 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c469 a b)) (p1274 a b)) (p1331 a b)) (p1333 a b)) (p1809 a b)) (p4801 a b)) (p39546 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c469 a b)) (p1273 a b)) (p8373 a b)) (p15622 a b)) (p15597 a b)) (p46064 a b)) (p44919 a b)) (p44917 a b)) (p44914 a b)) (p45560 a b)) rfl
theorem p48797 : (c8685 a b) * TCGen.eval a b TCGen.b = (c3493 a b) := tc_inv a b (p48796 a b)
theorem p48798 : (c2917 a b) * TCGen.eval a b TCGen.a = (c9079 a b) := rfl
theorem p48799 : (c9079 a b) * TCGen.eval a b TCGen.A = (c2917 a b) := tc_inv a b (p48798 a b)
theorem p48800 : (c9079 a b) * TCGen.eval a b TCGen.b = (c8149 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c470 a b)) (p7346 a b)) (p41260 a b)) (p41262 a b)) (p9589 a b)) (p48798 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c470 a b)) (p1277 a b)) (p7503 a b)) (p41384 a b)) (p36503 a b)) (p41474 a b)) (p41658 a b)) rfl
theorem p48801 : (c8149 a b) * TCGen.eval a b TCGen.B = (c9079 a b) := tc_inv a b (p48800 a b)
theorem p48802 : (c7327 a b) * TCGen.eval a b TCGen.a = (c2423 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c470 a b)) (p7346 a b)) (p41260 a b)) (p41262 a b)) (p19920 a b)) (p19921 a b)) (p9589 a b)) (p37394 a b)) (p31925 a b)) (p31924 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c470 a b)) (p7346 a b)) (p7946 a b)) (p7944 a b)) (p43031 a b)) (p43030 a b)) (p7942 a b)) rfl
theorem p48803 : (c2423 a b) * TCGen.eval a b TCGen.A = (c7327 a b) := tc_inv a b (p48802 a b)
theorem p48804 : (c4611 a b) * TCGen.eval a b TCGen.a = (c9080 a b) := rfl
theorem p48805 : (c9080 a b) * TCGen.eval a b TCGen.A = (c4611 a b) := tc_inv a b (p48804 a b)
theorem p48806 : (c9080 a b) * TCGen.eval a b TCGen.b = (c9081 a b) := rfl
theorem p48807 : (c9081 a b) * TCGen.eval a b TCGen.B = (c9080 a b) := tc_inv a b (p48806 a b)
theorem p48808 : (c9081 a b) * TCGen.eval a b TCGen.a = (c9082 a b) := rfl
theorem p48809 : (c9082 a b) * TCGen.eval a b TCGen.A = (c9081 a b) := tc_inv a b (p48808 a b)
theorem p48810 : (c9082 a b) * TCGen.eval a b TCGen.B = (c9083 a b) := rfl
theorem p48811 : (c9083 a b) * TCGen.eval a b TCGen.b = (c9082 a b) := tc_inv a b (p48810 a b)
theorem p48812 : (c9083 a b) * TCGen.eval a b TCGen.a = (c1687 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c470 a b)) (p7346 a b)) (p18407 a b)) (p45920 a b)) (p15755 a b)) (p48804 a b)) (p48806 a b)) (p48808 a b)) (p48810 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c470 a b)) (p6332 a b)) (p7822 a b)) (p7830 a b)) (p21311 a b)) (p21278 a b)) (p1880 a b)) (p5221 a b)) rfl
theorem p48813 : (c1687 a b) * TCGen.eval a b TCGen.A = (c9083 a b) := tc_inv a b (p48812 a b)
theorem p48814 : (c5614 a b) * TCGen.eval a b TCGen.b = (c5608 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c470 a b)) (p7346 a b)) (p18407 a b)) (p18358 a b)) (p10564 a b)) (p47842 a b)) (p21933 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c470 a b)) (p1277 a b)) (p959 a b)) (p1090 a b)) (p7822 a b)) (p7830 a b)) (p7547 a b)) (p21877 a b)) (p7629 a b)) (p21917 a b)) rfl
theorem p48815 : (c5614 a b) = (c5607 a b) := tc_col_i a b (p48814 a b) (p21915 a b) rfl
theorem p48816 : (c5607 a b) = (c5614 a b) := tc_sym (p48815 a b)
theorem p48817 : (c5614 a b) = (c5607 a b) := tc_sym (p48816 a b)
theorem p48818 : (c5607 a b) = (c5614 a b) := tc_sym (p48817 a b)
theorem p48819 : (c7739 a b) = (c8024 a b) := tc_col a b (p48818 a b) (p39920 a b) (p39916 a b)
theorem p48820 : (c8024 a b) = (c7739 a b) := tc_sym (p48819 a b)
theorem p48821 : (c5607 a b) = (c5614 a b) := tc_sym (p48817 a b)
theorem p48822 : (c5606 a b) = (c5613 a b) := tc_col a b (p48821 a b) (p21913 a b) (p21931 a b)
theorem p48823 : (c5613 a b) = (c5606 a b) := tc_sym (p48822 a b)
theorem p48824 : (c5607 a b) = (c5614 a b) := tc_sym (p48817 a b)
theorem p48825 : (c5607 a b) * TCGen.eval a b TCGen.B = (c5615 a b) := tc_cong a b (p48824 a b) (p21932 a b) rfl
theorem p48826 : (c5615 a b) * TCGen.eval a b TCGen.b = (c5607 a b) := tc_inv a b (p48825 a b)
theorem p48827 : (c7739 a b) = (c8024 a b) := tc_sym (p48820 a b)
theorem p48828 : (c5605 a b) = (c5612 a b) := tc_col a b (p48827 a b) (p34300 a b) (p39918 a b)
theorem p48829 : (c5612 a b) = (c5605 a b) := tc_sym (p48828 a b)
theorem p48830 : (c5606 a b) = (c5613 a b) := tc_sym (p48823 a b)
theorem p48831 : (c5606 a b) * TCGen.eval a b TCGen.b = (c8726 a b) := tc_cong a b (p48830 a b) (p47850 a b) rfl
theorem p48833 : (c5605 a b) = (c5612 a b) := tc_sym (p48829 a b)
theorem p48834 : (c5605 a b) * TCGen.eval a b TCGen.b = (c5611 a b) := tc_cong a b (p48833 a b) (p21927 a b) rfl
theorem p48836 : (c2454 a b) * TCGen.eval a b TCGen.b = (c9084 a b) := rfl
theorem p48837 : (c9084 a b) * TCGen.eval a b TCGen.B = (c2454 a b) := tc_inv a b (p48836 a b)
theorem p48838 : (c9084 a b) * TCGen.eval a b TCGen.b = (c9085 a b) := rfl
theorem p48839 : (c9085 a b) * TCGen.eval a b TCGen.B = (c9084 a b) := tc_inv a b (p48838 a b)
theorem p48840 : (c9085 a b) * TCGen.eval a b TCGen.a = (c9086 a b) := rfl
theorem p48841 : (c9086 a b) * TCGen.eval a b TCGen.A = (c9085 a b) := tc_inv a b (p48840 a b)
theorem p48842 : (c9086 a b) * TCGen.eval a b TCGen.b = (c3832 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c474 a b)) (p1369 a b)) (p7827 a b)) (p21878 a b)) (p21884 a b)) (p48836 a b)) (p48838 a b)) (p48840 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c474 a b)) (p2505 a b)) (p8007 a b)) (p7994 a b)) (p12660 a b)) rfl
theorem p48843 : (c3832 a b) * TCGen.eval a b TCGen.B = (c9086 a b) := tc_inv a b (p48842 a b)
theorem p48844 : (c2454 a b) * TCGen.eval a b TCGen.B = (c9087 a b) := rfl
theorem p48845 : (c9087 a b) * TCGen.eval a b TCGen.b = (c2454 a b) := tc_inv a b (p48844 a b)
theorem p48846 : (c9087 a b) * TCGen.eval a b TCGen.B = (c9088 a b) := rfl
theorem p48847 : (c9088 a b) * TCGen.eval a b TCGen.b = (c9087 a b) := tc_inv a b (p48846 a b)
theorem p48848 : (c9088 a b) * TCGen.eval a b TCGen.a = (c9089 a b) := rfl
theorem p48849 : (c9089 a b) * TCGen.eval a b TCGen.A = (c9088 a b) := tc_inv a b (p48848 a b)
theorem p48850 : (c9089 a b) * TCGen.eval a b TCGen.B = (c6219 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c474 a b)) (p1369 a b)) (p7830 a b)) (p7547 a b)) (p21884 a b)) (p48844 a b)) (p48846 a b)) (p48848 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c474 a b)) (p3476 a b)) (p7159 a b)) (p7994 a b)) (p24687 a b)) rfl
theorem p48851 : (c6219 a b) * TCGen.eval a b TCGen.b = (c9089 a b) := tc_inv a b (p48850 a b)
theorem p48852 : (c8766 a b) * TCGen.eval a b TCGen.a = (c9090 a b) := rfl
theorem p48853 : (c9090 a b) * TCGen.eval a b TCGen.A = (c8766 a b) := tc_inv a b (p48852 a b)
theorem p48854 : (c9090 a b) * TCGen.eval a b TCGen.B = (c9091 a b) := rfl
theorem p48855 : (c9091 a b) * TCGen.eval a b TCGen.b = (c9090 a b) := tc_inv a b (p48854 a b)
theorem p48856 : (c9091 a b) * TCGen.eval a b TCGen.a = (c2471 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c474 a b)) (p1369 a b)) (p7827 a b)) (p7980 a b)) (p18296 a b)) (p2113 a b)) (p2115 a b)) (p21783 a b)) (p10031 a b)) (p48482 a b)) (p46468 a b)) (p48852 a b)) (p48854 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c474 a b)) (p3476 a b)) (p3478 a b)) (p8110 a b)) rfl
theorem p48857 : (c2471 a b) * TCGen.eval a b TCGen.A = (c9091 a b) := tc_inv a b (p48856 a b)
theorem p48858 : (c8386 a b) * TCGen.eval a b TCGen.b = (c9092 a b) := rfl
theorem p48859 : (c9092 a b) * TCGen.eval a b TCGen.B = (c8386 a b) := tc_inv a b (p48858 a b)
theorem p48860 : (c9092 a b) * TCGen.eval a b TCGen.A = (c9093 a b) := rfl
theorem p48861 : (c9093 a b) * TCGen.eval a b TCGen.a = (c9092 a b) := tc_inv a b (p48860 a b)
theorem p48862 : (c9093 a b) * TCGen.eval a b TCGen.b = (c2414 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c474 a b)) (p1369 a b)) (p7827 a b)) (p7629 a b)) (p21935 a b)) (p43028 a b)) (p48858 a b)) (p48860 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c474 a b)) (p2505 a b)) (p7053 a b)) (p1950 a b)) (p6265 a b)) (p22222 a b)) (p4477 a b)) (p4624 a b)) (p22234 a b)) rfl
theorem p48863 : (c2414 a b) * TCGen.eval a b TCGen.B = (c9093 a b) := tc_inv a b (p48862 a b)
theorem p48864 : (c2441 a b) * TCGen.eval a b TCGen.b = (c9094 a b) := rfl
theorem p48865 : (c9094 a b) * TCGen.eval a b TCGen.B = (c2441 a b) := tc_inv a b (p48864 a b)
theorem p48866 : (c9094 a b) * TCGen.eval a b TCGen.b = (c9095 a b) := rfl
theorem p48867 : (c9095 a b) * TCGen.eval a b TCGen.B = (c9094 a b) := tc_inv a b (p48866 a b)
theorem p48868 : (c9095 a b) * TCGen.eval a b TCGen.b = (c9096 a b) := rfl
theorem p48869 : (c9096 a b) * TCGen.eval a b TCGen.B = (c9095 a b) := tc_inv a b (p48868 a b)
theorem p48870 : (c9096 a b) * TCGen.eval a b TCGen.a = (c9097 a b) := rfl
theorem p48872 : (c9097 a b) * TCGen.eval a b TCGen.b = (c9098 a b) := rfl
theorem p48873 : (c9098 a b) * TCGen.eval a b TCGen.B = (c9097 a b) := tc_inv a b (p48872 a b)
theorem p48874 : (c9098 a b) * TCGen.eval a b TCGen.b = (c2471 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c474 a b)) (p1369 a b)) (p7827 a b)) (p21878 a b)) (p7546 a b)) (p7986 a b)) (p48864 a b)) (p48866 a b)) (p48868 a b)) (p48870 a b)) (p48872 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c474 a b)) (p2505 a b)) (p8007 a b)) (p7160 a b)) (p3478 a b)) (p8110 a b)) rfl
theorem p48875 : (c2471 a b) * TCGen.eval a b TCGen.B = (c9098 a b) := tc_inv a b (p48874 a b)
theorem p48876 : (c2459 a b) * TCGen.eval a b TCGen.B = (c9099 a b) := rfl
theorem p48877 : (c9099 a b) * TCGen.eval a b TCGen.b = (c2459 a b) := tc_inv a b (p48876 a b)
theorem p48879 : (c1184 a b) * TCGen.eval a b TCGen.b = (c9100 a b) := rfl
theorem p48880 : (c9100 a b) * TCGen.eval a b TCGen.B = (c1184 a b) := tc_inv a b (p48879 a b)
theorem p48882 : (c8240 a b) * TCGen.eval a b TCGen.B = (c7077 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c477 a b)) (p20824 a b)) (p1409 a b)) (p1411 a b)) (p1680 a b)) (p20899 a b)) (p14047 a b)) (p14049 a b)) (p42228 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c477 a b)) (p1471 a b)) (p2377 a b)) (p36318 a b)) rfl
theorem p48883 : (c7077 a b) * TCGen.eval a b TCGen.b = (c8240 a b) := tc_inv a b (p48882 a b)
theorem p48884 : (c8082 a b) * TCGen.eval a b TCGen.b = (c9101 a b) := rfl
theorem p48885 : (c9101 a b) * TCGen.eval a b TCGen.B = (c8082 a b) := tc_inv a b (p48884 a b)
theorem p48886 : (c9101 a b) * TCGen.eval a b TCGen.b = (c9102 a b) := rfl
theorem p48887 : (c9102 a b) * TCGen.eval a b TCGen.B = (c9101 a b) := tc_inv a b (p48886 a b)
theorem p48888 : (c9102 a b) * TCGen.eval a b TCGen.a = (c635 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c477 a b)) (p20824 a b)) (p20854 a b)) (p21794 a b)) (p40858 a b)) (p48884 a b)) (p48886 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c477 a b)) (p1333 a b)) (p1809 a b)) (p2596 a b)) (p20758 a b)) (p1910 a b)) rfl
theorem p48889 : (c635 a b) * TCGen.eval a b TCGen.A = (c9102 a b) := tc_inv a b (p48888 a b)
theorem p48890 : (c8082 a b) * TCGen.eval a b TCGen.B = (c9103 a b) := rfl
theorem p48891 : (c9103 a b) * TCGen.eval a b TCGen.b = (c8082 a b) := tc_inv a b (p48890 a b)
theorem p48892 : (c9103 a b) * TCGen.eval a b TCGen.B = (c9102 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c477 a b)) (p20824 a b)) (p20860 a b)) (p21791 a b)) (p40858 a b)) (p48890 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c477 a b)) (p1471 a b)) (p1473 a b)) (p2596 a b)) (p2594 a b)) (p21035 a b)) (p48889 a b)) rfl
theorem p48893 : (c9102 a b) * TCGen.eval a b TCGen.b = (c9103 a b) := tc_inv a b (p48892 a b)
theorem p48894 : (c5431 a b) * TCGen.eval a b TCGen.a = (c528 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c477 a b)) (p20824 a b)) (p1409 a b)) (p1273 a b)) (p8373 a b)) (p41534 a b)) (p46062 a b)) (p46064 a b)) (p44919 a b)) (p44920 a b)) (p45408 a b)) (p45560 a b)) (p48797 a b)) (p39542 a b)) (path_step a b (path_step a b (path_nil a b (c477 a b)) (p1333 a b)) (p1809 a b)) rfl
theorem p48895 : (c5431 a b) = (c890 a b) := tc_col_i a b (p48894 a b) (p2596 a b) rfl
theorem p48896 : (c890 a b) = (c5431 a b) := tc_sym (p48895 a b)
theorem p48897 : (c5431 a b) = (c890 a b) := tc_sym (p48896 a b)
theorem p48898 : (c890 a b) = (c5431 a b) := tc_sym (p48897 a b)
theorem p48899 : (c8512 a b) = (c3493 a b) := tc_col a b (p48898 a b) (p44106 a b) (p39543 a b)
theorem p48900 : (c3493 a b) = (c8512 a b) := tc_sym (p48899 a b)
theorem p48901 : (c8512 a b) = (c3493 a b) := tc_sym (p48900 a b)
theorem p48902 : (c890 a b) = (c5431 a b) := tc_sym (p48897 a b)
theorem p48903 : (c634 a b) = (c5432 a b) := tc_col a b (p48902 a b) (p20758 a b) (p21049 a b)
theorem p48904 : (c5432 a b) = (c634 a b) := tc_sym (p48903 a b)
theorem p48905 : (c3493 a b) = (c8512 a b) := tc_sym (p48901 a b)
theorem p48906 : (c3493 a b) * TCGen.eval a b TCGen.a = (c890 a b) := tc_cong a b (p48905 a b) (p44107 a b) rfl
theorem p48907 : (c890 a b) * TCGen.eval a b TCGen.A = (c3493 a b) := tc_inv a b (p48906 a b)
theorem p48908 : (c634 a b) = (c5432 a b) := tc_sym (p48904 a b)
theorem p48909 : (c5427 a b) = (c5413 a b) := tc_col a b (p48908 a b) (p21036 a b) (p21051 a b)
theorem p48910 : (c5413 a b) = (c5427 a b) := tc_sym (p48909 a b)
theorem p48911 : (c5427 a b) = (c5413 a b) := tc_sym (p48910 a b)
theorem p48912 : (c5413 a b) = (c5427 a b) := tc_sym (p48911 a b)
theorem p48913 : (c5413 a b) * TCGen.eval a b TCGen.A = (c634 a b) := tc_cong a b (p48912 a b) (p21037 a b) rfl
theorem p48914 : (c634 a b) * TCGen.eval a b TCGen.a = (c5413 a b) := tc_inv a b (p48913 a b)
theorem p48915 : (c5413 a b) = (c5427 a b) := tc_sym (p48911 a b)
theorem p48916 : (c2467 a b) = (c8508 a b) := tc_col a b (p48915 a b) (p43973 a b) (p44092 a b)
theorem p48917 : (c8508 a b) = (c2467 a b) := tc_sym (p48916 a b)
theorem p48918 : (c2467 a b) = (c8508 a b) := tc_sym (p48917 a b)
theorem p48919 : (c2467 a b) * TCGen.eval a b TCGen.a = (c8493 a b) := tc_cong a b (p48918 a b) (p44094 a b) rfl
theorem p48920 : (c8493 a b) * TCGen.eval a b TCGen.A = (c2467 a b) := tc_inv a b (p48919 a b)
theorem p48921 : (c8992 a b) * TCGen.eval a b TCGen.B = (c1574 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c477 a b)) (p20824 a b)) (p1409 a b)) (p1411 a b)) (p1398 a b)) (p1397 a b)) (p1680 a b)) (p1678 a b)) (p1676 a b)) (p1675 a b)) (p47897 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c477 a b)) (p20824 a b)) (p20854 a b)) (p4791 a b)) (p40127 a b)) (p40126 a b)) rfl
theorem p48922 : (c8992 a b) = (c1575 a b) := tc_col_i a b (p48921 a b) (p4793 a b) rfl
theorem p48923 : (c1575 a b) = (c8992 a b) := tc_sym (p48922 a b)
theorem p48924 : (c8992 a b) = (c1575 a b) := tc_sym (p48923 a b)
theorem p48925 : (c1575 a b) = (c8992 a b) := tc_sym (p48924 a b)
theorem p48926 : (c1576 a b) = (c8993 a b) := tc_col a b (p48925 a b) (p4795 a b) (p47899 a b)
theorem p48927 : (c8993 a b) = (c1576 a b) := tc_sym (p48926 a b)
theorem p48928 : (c1575 a b) = (c8992 a b) := tc_sym (p48924 a b)
theorem p48929 : (c1575 a b) * TCGen.eval a b TCGen.A = (c577 a b) := tc_cong a b (p48928 a b) (p47898 a b) rfl
theorem p48930 : (c577 a b) * TCGen.eval a b TCGen.a = (c1575 a b) := tc_inv a b (p48929 a b)
theorem p48931 : (c1576 a b) = (c8993 a b) := tc_sym (p48927 a b)
theorem p48932 : (c1576 a b) * TCGen.eval a b TCGen.B = (c8994 a b) := tc_cong a b (p48931 a b) (p47901 a b) rfl
theorem p48933 : (c8994 a b) * TCGen.eval a b TCGen.b = (c1576 a b) := tc_inv a b (p48932 a b)
theorem p48934 : (c9002 a b) * TCGen.eval a b TCGen.B = (c9104 a b) := rfl
theorem p48936 : (c9104 a b) * TCGen.eval a b TCGen.a = (c9105 a b) := rfl
theorem p48937 : (c9105 a b) * TCGen.eval a b TCGen.A = (c9104 a b) := tc_inv a b (p48936 a b)
theorem p48938 : (c9105 a b) * TCGen.eval a b TCGen.b = (c9106 a b) := rfl
theorem p48939 : (c9106 a b) * TCGen.eval a b TCGen.B = (c9105 a b) := tc_inv a b (p48938 a b)
theorem p48940 : (c9106 a b) * TCGen.eval a b TCGen.a = (c9107 a b) := rfl
theorem p48941 : (c9107 a b) * TCGen.eval a b TCGen.A = (c9106 a b) := tc_inv a b (p48940 a b)
theorem p48942 : (c9107 a b) * TCGen.eval a b TCGen.B = (c9068 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c477 a b)) (p20824 a b)) (p20854 a b)) (p21789 a b)) (p10239 a b)) (p4125 a b)) (p4127 a b)) (p47922 a b)) (p48934 a b)) (p48936 a b)) (p48938 a b)) (p48940 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c477 a b)) (p1471 a b)) (p2377 a b)) (p2375 a b)) (p48414 a b)) rfl
theorem p48943 : (c9068 a b) * TCGen.eval a b TCGen.b = (c9107 a b) := tc_inv a b (p48942 a b)
theorem p48944 : (c5145 a b) * TCGen.eval a b TCGen.a = (c9108 a b) := rfl
theorem p48945 : (c9108 a b) * TCGen.eval a b TCGen.A = (c5145 a b) := tc_inv a b (p48944 a b)
theorem p48946 : (c9108 a b) * TCGen.eval a b TCGen.b = (c9109 a b) := rfl
theorem p48948 : (c9109 a b) * TCGen.eval a b TCGen.A = (c9110 a b) := rfl
theorem p48950 : (c9110 a b) * TCGen.eval a b TCGen.B = (c9111 a b) := rfl
theorem p48952 : (c9111 a b) * TCGen.eval a b TCGen.a = (c9112 a b) := rfl
theorem p48954 : (c9112 a b) * TCGen.eval a b TCGen.b = (c9113 a b) := rfl
theorem p48956 : (c9113 a b) * TCGen.eval a b TCGen.A = (c9114 a b) := rfl
theorem p48958 : (c9114 a b) * TCGen.eval a b TCGen.B = (c9115 a b) := rfl
theorem p48960 : (c9115 a b) * TCGen.eval a b TCGen.a = (c1179 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c477 a b)) (p20824 a b)) (p20854 a b)) (p4791 a b)) (p20884 a b)) (p48944 a b)) (p48946 a b)) (p48948 a b)) (p48950 a b)) (p48952 a b)) (p48954 a b)) (p48956 a b)) (p48958 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c477 a b)) (p1471 a b)) (p3466 a b)) (p3468 a b)) rfl
theorem p48961 : (c1179 a b) * TCGen.eval a b TCGen.A = (c9115 a b) := tc_inv a b (p48960 a b)
theorem p48962 : (c1303 a b) * TCGen.eval a b TCGen.a = (c8685 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c478 a b)) (p1335 a b)) (p1491 a b)) (p2208 a b)) (p4261 a b)) (p2546 a b)) (p3895 a b)) (p3897 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c478 a b)) (p1809 a b)) (p2596 a b)) (p48907 a b)) (p48796 a b)) rfl
theorem p48963 : (c8685 a b) * TCGen.eval a b TCGen.A = (c1303 a b) := tc_inv a b (p48962 a b)
theorem p48964 : (c2773 a b) * TCGen.eval a b TCGen.a = (c8518 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c478 a b)) (p1335 a b)) (p1491 a b)) (p1605 a b)) (p20818 a b)) (p20839 a b)) (p8776 a b)) (p2532 a b)) (p9169 a b)) (p9171 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c478 a b)) (p1809 a b)) (p2596 a b)) (p48907 a b)) (p39545 a b)) (p40854 a b)) (p44190 a b)) rfl
theorem p48965 : (c8518 a b) * TCGen.eval a b TCGen.A = (c2773 a b) := tc_inv a b (p48964 a b)
theorem p48966 : (c5428 a b) * TCGen.eval a b TCGen.a = (c9116 a b) := rfl
theorem p48967 : (c9116 a b) * TCGen.eval a b TCGen.A = (c5428 a b) := tc_inv a b (p48966 a b)
theorem p48968 : (c9116 a b) * TCGen.eval a b TCGen.B = (c9117 a b) := rfl
theorem p48969 : (c9117 a b) * TCGen.eval a b TCGen.b = (c9116 a b) := tc_inv a b (p48968 a b)
theorem p48970 : (c9117 a b) * TCGen.eval a b TCGen.a = (c8045 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c478 a b)) (p1335 a b)) (p1491 a b)) (p1605 a b)) (p20800 a b)) (p8337 a b)) (p21039 a b)) (p48966 a b)) (p48968 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c478 a b)) (p1334 a b)) (p1332 a b)) (p1275 a b)) (p1408 a b)) (p20854 a b)) (p4791 a b)) (p40127 a b)) rfl
theorem p48971 : (c8045 a b) * TCGen.eval a b TCGen.A = (c9117 a b) := tc_inv a b (p48970 a b)
theorem p48972 : (c3562 a b) * TCGen.eval a b TCGen.b = (c7077 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c478 a b)) (p1335 a b)) (p1491 a b)) (p2208 a b)) (p2210 a b)) (p4560 a b)) (p28511 a b)) (p11777 a b)) (p32075 a b)) (p11469 a b)) (p11509 a b)) (p11511 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c478 a b)) (p1809 a b)) (p1474 a b)) (p2377 a b)) (p36318 a b)) rfl
theorem p48973 : (c3562 a b) = (c7076 a b) := tc_col_i a b (p48972 a b) (p28238 a b) rfl
theorem p48974 : (c7076 a b) = (c3562 a b) := tc_sym (p48973 a b)
theorem p48975 : (c3562 a b) = (c7076 a b) := tc_sym (p48974 a b)
theorem p48976 : (c3563 a b) = (c6917 a b) := tc_col a b (p48975 a b) (p11513 a b) (p28236 a b)
theorem p48977 : (c6917 a b) = (c3563 a b) := tc_sym (p48976 a b)
theorem p48978 : (c3562 a b) = (c7076 a b) := tc_sym (p48974 a b)
theorem p48979 : (c3562 a b) * TCGen.eval a b TCGen.b = (c7077 a b) := tc_cong a b (p48978 a b) (p28237 a b) rfl
theorem p48980 : (c7077 a b) * TCGen.eval a b TCGen.B = (c3562 a b) := tc_inv a b (p48979 a b)
theorem p48981 : (c3563 a b) = (c6917 a b) := tc_sym (p48977 a b)
theorem p48982 : (c3563 a b) * TCGen.eval a b TCGen.A = (c7062 a b) := tc_cong a b (p48981 a b) (p28195 a b) rfl
theorem p48983 : (c7062 a b) * TCGen.eval a b TCGen.a = (c3563 a b) := tc_inv a b (p48982 a b)
theorem p48984 : (c3563 a b) = (c6917 a b) := tc_sym (p48977 a b)
theorem p48985 : (c3564 a b) = (c6916 a b) := tc_col a b (p48984 a b) (p11515 a b) (p27749 a b)
theorem p48986 : (c6916 a b) = (c3564 a b) := tc_sym (p48985 a b)
theorem p48987 : (c3563 a b) = (c6917 a b) := tc_sym (p48977 a b)
theorem p48988 : (c3563 a b) * TCGen.eval a b TCGen.B = (c5731 a b) := tc_cong a b (p48987 a b) (p27750 a b) rfl
theorem p48989 : (c5731 a b) * TCGen.eval a b TCGen.b = (c3563 a b) := tc_inv a b (p48988 a b)
theorem p48990 : (c3564 a b) = (c6916 a b) := tc_sym (p48986 a b)
theorem p48991 : (c3565 a b) = (c7092 a b) := tc_col a b (p48990 a b) (p11517 a b) (p28273 a b)
theorem p48992 : (c7092 a b) = (c3565 a b) := tc_sym (p48991 a b)
theorem p48993 : (c3564 a b) = (c6916 a b) := tc_sym (p48986 a b)
theorem p48994 : (c3564 a b) * TCGen.eval a b TCGen.A = (c5468 a b) := tc_cong a b (p48993 a b) (p27745 a b) rfl
theorem p48995 : (c5468 a b) * TCGen.eval a b TCGen.a = (c3564 a b) := tc_inv a b (p48994 a b)
theorem p48996 : (c3564 a b) = (c6916 a b) := tc_sym (p48986 a b)
theorem p48997 : (c7032 a b) = (c5730 a b) := tc_col a b (p48996 a b) (p30725 a b) (p27746 a b)
theorem p48998 : (c5730 a b) = (c7032 a b) := tc_sym (p48997 a b)
theorem p48999 : (c7032 a b) = (c5730 a b) := tc_sym (p48998 a b)
theorem p49000 : (c3565 a b) = (c7092 a b) := tc_sym (p48992 a b)
theorem p49001 : (c3566 a b) = (c8264 a b) := tc_col a b (p49000 a b) (p11519 a b) (p42331 a b)
theorem p49002 : (c8264 a b) = (c3566 a b) := tc_sym (p49001 a b)
theorem p49003 : (c3565 a b) = (c7092 a b) := tc_sym (p48992 a b)
theorem p49004 : (c6986 a b) = (c8268 a b) := tc_col a b (p49003 a b) (p30706 a b) (p42341 a b)
theorem p49005 : (c8268 a b) = (c6986 a b) := tc_sym (p49004 a b)
theorem p49006 : (c5730 a b) = (c7032 a b) := tc_sym (p48999 a b)
theorem p49007 : (c5730 a b) * TCGen.eval a b TCGen.A = (c7031 a b) := tc_cong a b (p49006 a b) (p28119 a b) rfl
theorem p49008 : (c7031 a b) * TCGen.eval a b TCGen.a = (c5730 a b) := tc_inv a b (p49007 a b)
theorem p49009 : (c5730 a b) = (c7032 a b) := tc_sym (p48999 a b)
theorem p49010 : (c5730 a b) * TCGen.eval a b TCGen.B = (c3564 a b) := tc_cong a b (p49009 a b) (p30726 a b) rfl
theorem p49011 : (c3564 a b) * TCGen.eval a b TCGen.b = (c5730 a b) := tc_inv a b (p49010 a b)
theorem p49012 : (c3566 a b) = (c8264 a b) := tc_sym (p49002 a b)
theorem p49013 : (c6221 a b) = (c8265 a b) := tc_col a b (p49012 a b) (p30671 a b) (p42333 a b)
theorem p49014 : (c8265 a b) = (c6221 a b) := tc_sym (p49013 a b)
theorem p49015 : (c6986 a b) = (c8268 a b) := tc_sym (p49005 a b)
theorem p49016 : (c6985 a b) = (c8269 a b) := tc_col a b (p49015 a b) (p27926 a b) (p42343 a b)
theorem p49017 : (c8269 a b) = (c6985 a b) := tc_sym (p49016 a b)
theorem p49018 : (c6221 a b) = (c8265 a b) := tc_sym (p49014 a b)
theorem p49019 : (c6221 a b) * TCGen.eval a b TCGen.a = (c3792 a b) := tc_cong a b (p49018 a b) (p44455 a b) rfl
theorem p49020 : (c3792 a b) * TCGen.eval a b TCGen.A = (c6221 a b) := tc_inv a b (p49019 a b)
theorem p49021 : (c6221 a b) = (c8265 a b) := tc_sym (p49014 a b)
theorem p49022 : (c9039 a b) = (c8677 a b) := tc_col a b (p49021 a b) (p48224 a b) (p45539 a b)
theorem p49023 : (c8677 a b) = (c9039 a b) := tc_sym (p49022 a b)
theorem p49024 : (c9039 a b) = (c8677 a b) := tc_sym (p49023 a b)
theorem p49025 : (c6985 a b) = (c8269 a b) := tc_sym (p49017 a b)
theorem p49026 : (c6985 a b) * TCGen.eval a b TCGen.a = (c6351 a b) := tc_cong a b (p49025 a b) (p42345 a b) rfl
theorem p49028 : (c8677 a b) = (c9039 a b) := tc_sym (p49024 a b)
theorem p49029 : (c5144 a b) = (c9040 a b) := tc_col a b (p49028 a b) (p45541 a b) (p48226 a b)
theorem p49030 : (c9040 a b) = (c5144 a b) := tc_sym (p49029 a b)
theorem p49031 : (c8677 a b) = (c9039 a b) := tc_sym (p49024 a b)
theorem p49032 : (c8677 a b) * TCGen.eval a b TCGen.B = (c6221 a b) := tc_cong a b (p49031 a b) (p48225 a b) rfl
theorem p49034 : (c5144 a b) = (c9040 a b) := tc_sym (p49030 a b)
theorem p49035 : (c5145 a b) = (c9041 a b) := tc_col a b (p49034 a b) (p18142 a b) (p48228 a b)
theorem p49036 : (c9041 a b) = (c5145 a b) := tc_sym (p49035 a b)
theorem p49037 : (c5145 a b) = (c9041 a b) := tc_sym (p49036 a b)
theorem p49038 : (c1574 a b) = (c9011 a b) := tc_col a b (p49037 a b) (p20885 a b) (p48230 a b)
theorem p49039 : (c9011 a b) = (c1574 a b) := tc_sym (p49038 a b)
theorem p49040 : (c1574 a b) = (c9011 a b) := tc_sym (p49039 a b)
theorem p49041 : (c8045 a b) = (c8080 a b) := tc_col a b (p49040 a b) (p40127 a b) (p47951 a b)
theorem p49042 : (c8080 a b) = (c8045 a b) := tc_sym (p49041 a b)
theorem p49043 : (c1574 a b) = (c9011 a b) := tc_sym (p49039 a b)
theorem p49044 : (c1575 a b) = (c9012 a b) := tc_col a b (p49043 a b) (p4793 a b) (p47952 a b)
theorem p49045 : (c9012 a b) = (c1575 a b) := tc_sym (p49044 a b)
theorem p49046 : (c8045 a b) = (c8080 a b) := tc_sym (p49042 a b)
theorem p49047 : (c9117 a b) = (c3103 a b) := tc_col a b (p49046 a b) (p48971 a b) (p40849 a b)
theorem p49048 : (c3103 a b) = (c9117 a b) := tc_sym (p49047 a b)
theorem p49049 : (c9117 a b) = (c3103 a b) := tc_sym (p49048 a b)
theorem p49050 : (c8045 a b) = (c8080 a b) := tc_sym (p49042 a b)
theorem p49051 : (c8044 a b) = (c8063 a b) := tc_col a b (p49050 a b) (p40125 a b) (p40850 a b)
theorem p49052 : (c8063 a b) = (c8044 a b) := tc_sym (p49051 a b)
theorem p49053 : (c1575 a b) = (c9012 a b) := tc_sym (p49045 a b)
theorem p49054 : (c1576 a b) = (c8983 a b) := tc_col a b (p49053 a b) (p4795 a b) (p47954 a b)
theorem p49055 : (c8983 a b) = (c1576 a b) := tc_sym (p49054 a b)
theorem p49056 : (c1575 a b) = (c9012 a b) := tc_sym (p49045 a b)
theorem p49057 : (c577 a b) = (c9019 a b) := tc_col a b (p49056 a b) (p48929 a b) (p47982 a b)
theorem p49058 : (c9019 a b) = (c577 a b) := tc_sym (p49057 a b)
theorem p49059 : (c1575 a b) = (c9012 a b) := tc_sym (p49045 a b)
theorem p49060 : (c1575 a b) * TCGen.eval a b TCGen.b = (c9044 a b) := tc_cong a b (p49059 a b) (p48239 a b) rfl
theorem p49061 : (c9044 a b) * TCGen.eval a b TCGen.B = (c1575 a b) := tc_inv a b (p49060 a b)
theorem p49062 : (c3103 a b) = (c9117 a b) := tc_sym (p49049 a b)
theorem p49063 : (c3103 a b) * TCGen.eval a b TCGen.a = (c8045 a b) := tc_cong a b (p49062 a b) (p48970 a b) rfl
theorem p49064 : (c8045 a b) * TCGen.eval a b TCGen.A = (c3103 a b) := tc_inv a b (p49063 a b)
theorem p49065 : (c3103 a b) = (c9117 a b) := tc_sym (p49049 a b)
theorem p49066 : (c3040 a b) = (c9116 a b) := tc_col a b (p49065 a b) (p10134 a b) (p48969 a b)
theorem p49067 : (c9116 a b) = (c3040 a b) := tc_sym (p49066 a b)
theorem p49068 : (c8044 a b) = (c8063 a b) := tc_sym (p49052 a b)
theorem p49069 : (c8044 a b) * TCGen.eval a b TCGen.a = (c3190 a b) := tc_cong a b (p49068 a b) (p45834 a b) rfl
theorem p49070 : (c3190 a b) * TCGen.eval a b TCGen.A = (c8044 a b) := tc_inv a b (p49069 a b)
theorem p49071 : (c8044 a b) = (c8063 a b) := tc_sym (p49052 a b)
theorem p49072 : (c8043 a b) = (c8071 a b) := tc_col a b (p49071 a b) (p40123 a b) (p40821 a b)
theorem p49073 : (c8071 a b) = (c8043 a b) := tc_sym (p49072 a b)
theorem p49074 : (c1576 a b) = (c8983 a b) := tc_sym (p49055 a b)
theorem p49075 : (c1576 a b) * TCGen.eval a b TCGen.a = (c576 a b) := tc_cong a b (p49074 a b) (p47868 a b) rfl
theorem p49076 : (c576 a b) * TCGen.eval a b TCGen.A = (c1576 a b) := tc_inv a b (p49075 a b)
theorem p49077 : (c1576 a b) = (c8983 a b) := tc_sym (p49055 a b)
theorem p49078 : (c1415 a b) = (c8982 a b) := tc_col a b (p49077 a b) (p7447 a b) (p47867 a b)
theorem p49079 : (c8982 a b) = (c1415 a b) := tc_sym (p49078 a b)
theorem p49080 : (c1576 a b) = (c8983 a b) := tc_sym (p49055 a b)
theorem p49081 : (c8994 a b) = (c5391 a b) := tc_col a b (p49080 a b) (p48932 a b) (p47949 a b)
theorem p49082 : (c5391 a b) = (c8994 a b) := tc_sym (p49081 a b)
theorem p49083 : (c8994 a b) = (c5391 a b) := tc_sym (p49082 a b)
theorem p49084 : (c577 a b) = (c9019 a b) := tc_sym (p49058 a b)
theorem p49085 : (c9033 a b) = (c9018 a b) := tc_col a b (p49084 a b) (p48102 a b) (p47980 a b)
theorem p49086 : (c9018 a b) = (c9033 a b) := tc_sym (p49085 a b)
theorem p49087 : (c9033 a b) = (c9018 a b) := tc_sym (p49086 a b)
theorem p49088 : (c3040 a b) = (c9116 a b) := tc_sym (p49067 a b)
theorem p49089 : (c3084 a b) = (c5428 a b) := tc_col a b (p49088 a b) (p10091 a b) (p48967 a b)
theorem p49090 : (c5428 a b) = (c3084 a b) := tc_sym (p49089 a b)
theorem p49091 : (c8043 a b) = (c8071 a b) := tc_sym (p49073 a b)
theorem p49092 : (c2679 a b) = (c8070 a b) := tc_col a b (p49091 a b) (p40187 a b) (p40819 a b)
theorem p49093 : (c8070 a b) = (c2679 a b) := tc_sym (p49092 a b)
theorem p49094 : (c1415 a b) = (c8982 a b) := tc_sym (p49079 a b)
theorem p49095 : (c1414 a b) = (c8981 a b) := tc_col a b (p49094 a b) (p4246 a b) (p47865 a b)
theorem p49096 : (c8981 a b) = (c1414 a b) := tc_sym (p49095 a b)
theorem p49097 : (c1415 a b) = (c8982 a b) := tc_sym (p49079 a b)
theorem p49098 : (c1415 a b) * TCGen.eval a b TCGen.b = (c5390 a b) := tc_cong a b (p49097 a b) (p48104 a b) rfl
theorem p49099 : (c5390 a b) * TCGen.eval a b TCGen.B = (c1415 a b) := tc_inv a b (p49098 a b)
theorem p49100 : (c5391 a b) = (c8994 a b) := tc_sym (p49083 a b)
theorem p49101 : (c7736 a b) = (c8164 a b) := tc_col a b (p49100 a b) (p34292 a b) (p48078 a b)
theorem p49102 : (c8164 a b) = (c7736 a b) := tc_sym (p49101 a b)
theorem p49103 : (c5391 a b) = (c8994 a b) := tc_sym (p49083 a b)
theorem p49104 : (c5391 a b) * TCGen.eval a b TCGen.b = (c1576 a b) := tc_cong a b (p49103 a b) (p48933 a b) rfl
theorem p49105 : (c1576 a b) * TCGen.eval a b TCGen.B = (c5391 a b) := tc_inv a b (p49104 a b)
theorem p49106 : (c9018 a b) = (c9033 a b) := tc_sym (p49087 a b)
theorem p49107 : (c9017 a b) = (c9032 a b) := tc_col a b (p49106 a b) (p47978 a b) (p48100 a b)
theorem p49108 : (c9032 a b) = (c9017 a b) := tc_sym (p49107 a b)
theorem p49109 : (c9018 a b) = (c9033 a b) := tc_sym (p49087 a b)
theorem p49110 : (c9018 a b) * TCGen.eval a b TCGen.b = (c577 a b) := tc_cong a b (p49109 a b) (p48101 a b) rfl
theorem p49111 : (c577 a b) * TCGen.eval a b TCGen.B = (c9018 a b) := tc_inv a b (p49110 a b)
theorem p49112 : (c3084 a b) = (c5428 a b) := tc_sym (p49090 a b)
theorem p49113 : (c3084 a b) * TCGen.eval a b TCGen.A = (c2539 a b) := tc_cong a b (p49112 a b) (p21040 a b) rfl
theorem p49114 : (c2539 a b) * TCGen.eval a b TCGen.a = (c3084 a b) := tc_inv a b (p49113 a b)
theorem p49115 : (c3084 a b) = (c5428 a b) := tc_sym (p49090 a b)
theorem p49116 : (c5400 a b) = (c5429 a b) := tc_col a b (p49115 a b) (p38295 a b) (p21041 a b)
theorem p49117 : (c5429 a b) = (c5400 a b) := tc_sym (p49116 a b)
theorem p49118 : (c2679 a b) = (c8070 a b) := tc_sym (p49093 a b)
theorem p49119 : (c8052 a b) = (c8069 a b) := tc_col a b (p49118 a b) (p40183 a b) (p40817 a b)
theorem p49120 : (c8069 a b) = (c8052 a b) := tc_sym (p49119 a b)
theorem p49121 : (c1414 a b) = (c8981 a b) := tc_sym (p49096 a b)
theorem p49122 : (c6846 a b) = (c8980 a b) := tc_col a b (p49121 a b) (p27506 a b) (p47863 a b)
theorem p49123 : (c8980 a b) = (c6846 a b) := tc_sym (p49122 a b)
theorem p49124 : (c7736 a b) = (c8164 a b) := tc_sym (p49102 a b)
theorem p49125 : (c7736 a b) * TCGen.eval a b TCGen.a = (c8165 a b) := tc_cong a b (p49124 a b) (p41697 a b) rfl
theorem p49126 : (c8165 a b) * TCGen.eval a b TCGen.A = (c7736 a b) := tc_inv a b (p49125 a b)
theorem p49127 : (c7736 a b) = (c8164 a b) := tc_sym (p49102 a b)
theorem p49128 : (c7737 a b) = (c8163 a b) := tc_col a b (p49127 a b) (p34294 a b) (p41696 a b)
theorem p49129 : (c8163 a b) = (c7737 a b) := tc_sym (p49128 a b)
theorem p49130 : (c9017 a b) = (c9032 a b) := tc_sym (p49108 a b)

end BurnsideFiniteness.B24
