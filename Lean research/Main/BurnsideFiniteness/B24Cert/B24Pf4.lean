import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf3

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p13070 : (c3960 a b) * TCGen.eval a b TCGen.b = (c3961 a b) := rfl
theorem p13071 : (c3961 a b) * TCGen.eval a b TCGen.B = (c3960 a b) := tc_inv a b (p13070 a b)
theorem p13072 : (c3961 a b) * TCGen.eval a b TCGen.A = (c3962 a b) := rfl
theorem p13073 : (c3962 a b) * TCGen.eval a b TCGen.a = (c3961 a b) := tc_inv a b (p13072 a b)
theorem p13074 : (c3962 a b) * TCGen.eval a b TCGen.b = (c3963 a b) := rfl
theorem p13075 : (c3963 a b) * TCGen.eval a b TCGen.B = (c3962 a b) := tc_inv a b (p13074 a b)
theorem p13076 : (c3963 a b) * TCGen.eval a b TCGen.a = (c1595 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p213 a b)) (p4933 a b)) (p2722 a b)) (p4941 a b)) (p13060 a b)) (p13062 a b)) (p13064 a b)) (p13066 a b)) (p13068 a b)) (p13070 a b)) (p13072 a b)) (p13074 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p4918 a b)) (p4946 a b)) (p4952 a b)) rfl
theorem p13077 : (c1595 a b) * TCGen.eval a b TCGen.A = (c3963 a b) := tc_inv a b (p13076 a b)
theorem p13078 : (c907 a b) * TCGen.eval a b TCGen.a = (c3964 a b) := rfl
theorem p13079 : (c3964 a b) * TCGen.eval a b TCGen.A = (c907 a b) := tc_inv a b (p13078 a b)
theorem p13080 : (c3964 a b) * TCGen.eval a b TCGen.b = (c3077 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p213 a b)) (p4933 a b)) (p2722 a b)) (p2720 a b)) (p13078 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p210 a b)) (p60 a b)) (p62 a b)) (p4859 a b)) (p1162 a b)) (p1166 a b)) (p5974 a b)) (p10683 a b)) (p10137 a b)) (p10074 a b)) rfl
theorem p13081 : (c3077 a b) * TCGen.eval a b TCGen.B = (c3964 a b) := tc_inv a b (p13080 a b)
theorem p13082 : (c3951 a b) * TCGen.eval a b TCGen.B = (c3965 a b) := rfl
theorem p13083 : (c3965 a b) * TCGen.eval a b TCGen.b = (c3951 a b) := tc_inv a b (p13082 a b)
theorem p13084 : (c3965 a b) * TCGen.eval a b TCGen.B = (c3966 a b) := rfl
theorem p13085 : (c3966 a b) * TCGen.eval a b TCGen.b = (c3965 a b) := tc_inv a b (p13084 a b)
theorem p13086 : (c3966 a b) * TCGen.eval a b TCGen.a = (c3967 a b) := rfl
theorem p13088 : (c3967 a b) * TCGen.eval a b TCGen.B = (c1647 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p213 a b)) (p228 a b)) (p289 a b)) (p593 a b)) (p4939 a b)) (p13048 a b)) (p13082 a b)) (p13084 a b)) (p13086 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c83 a b)) (p210 a b)) (p582 a b)) (p584 a b)) (p4905 a b)) (p5121 a b)) (p5119 a b)) rfl
theorem p13090 : (c1644 a b) * TCGen.eval a b TCGen.a = (c3968 a b) := rfl
theorem p13093 : (c2204 a b) * TCGen.eval a b TCGen.b = (c3969 a b) := rfl
theorem p13094 : (c3969 a b) * TCGen.eval a b TCGen.B = (c2204 a b) := tc_inv a b (p13093 a b)
theorem p13096 : (c1703 a b) * TCGen.eval a b TCGen.b = (c84 a b) := tc_ded a b [TCGen.b, TCGen.b, TCGen.b] [] [TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c84 a b)) (p4887 a b)) (p5261 a b)) (p5259 a b)) (path_nil a b (c84 a b)) rfl
theorem p13097 : (c1703 a b) = (c304 a b) := tc_col_i a b (p13096 a b) (p801 a b) rfl
theorem p13098 : (c304 a b) = (c1703 a b) := tc_sym (p13097 a b)
theorem p13099 : (c1703 a b) = (c304 a b) := tc_sym (p13098 a b)
theorem p13100 : (c304 a b) = (c1703 a b) := tc_sym (p13099 a b)
theorem p13101 : (c1603 a b) = (c1702 a b) := tc_col a b (p13100 a b) (p4977 a b) (p5257 a b)
theorem p13102 : (c1702 a b) = (c1603 a b) := tc_sym (p13101 a b)
theorem p13103 : (c304 a b) = (c1703 a b) := tc_sym (p13099 a b)
theorem p13104 : (c1706 a b) = (c1704 a b) := tc_col a b (p13103 a b) (p5265 a b) (p5258 a b)
theorem p13105 : (c1704 a b) = (c1706 a b) := tc_sym (p13104 a b)
theorem p13106 : (c1706 a b) = (c1704 a b) := tc_sym (p13105 a b)
theorem p13107 : (c1603 a b) = (c1702 a b) := tc_sym (p13102 a b)
theorem p13108 : (c1707 a b) = (c1701 a b) := tc_col a b (p13107 a b) (p5268 a b) (p5255 a b)
theorem p13109 : (c1701 a b) = (c1707 a b) := tc_sym (p13108 a b)
theorem p13110 : (c1707 a b) = (c1701 a b) := tc_sym (p13109 a b)
theorem p13111 : (c1704 a b) = (c1706 a b) := tc_sym (p13106 a b)
theorem p13112 : (c1704 a b) * TCGen.eval a b TCGen.b = (c304 a b) := tc_cong a b (p13111 a b) (p5266 a b) rfl
theorem p13113 : (c304 a b) * TCGen.eval a b TCGen.B = (c1704 a b) := tc_inv a b (p13112 a b)
theorem p13114 : (c1701 a b) = (c1707 a b) := tc_sym (p13110 a b)
theorem p13115 : (c1701 a b) * TCGen.eval a b TCGen.B = (c1603 a b) := tc_cong a b (p13114 a b) (p5269 a b) rfl
theorem p13116 : (c1603 a b) * TCGen.eval a b TCGen.b = (c1701 a b) := tc_inv a b (p13115 a b)
theorem p13117 : (c1595 a b) * TCGen.eval a b TCGen.a = (c3970 a b) := rfl
theorem p13118 : (c3970 a b) * TCGen.eval a b TCGen.A = (c1595 a b) := tc_inv a b (p13117 a b)
theorem p13119 : (c3970 a b) * TCGen.eval a b TCGen.B = (c1802 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c84 a b)) (p212 a b)) (p4918 a b)) (p4946 a b)) (p4952 a b)) (p13117 a b)) (path_step a b (path_step a b (path_nil a b (c84 a b)) (p4887 a b)) (p5582 a b)) rfl
theorem p13120 : (c1802 a b) * TCGen.eval a b TCGen.b = (c3970 a b) := tc_inv a b (p13119 a b)
theorem p13121 : (c685 a b) * TCGen.eval a b TCGen.a = (c3971 a b) := rfl
theorem p13122 : (c3971 a b) * TCGen.eval a b TCGen.A = (c685 a b) := tc_inv a b (p13121 a b)
theorem p13123 : (c3971 a b) * TCGen.eval a b TCGen.a = (c3972 a b) := rfl
theorem p13124 : (c3972 a b) * TCGen.eval a b TCGen.A = (c3971 a b) := tc_inv a b (p13123 a b)
theorem p13125 : (c3972 a b) * TCGen.eval a b TCGen.b = (c1604 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c84 a b)) (p212 a b)) (p213 a b)) (p4933 a b)) (p4939 a b)) (p2053 a b)) (p2055 a b)) (p13121 a b)) (p13123 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c84 a b)) (p801 a b)) (p4977 a b)) (p4974 a b)) rfl
theorem p13126 : (c1604 a b) * TCGen.eval a b TCGen.B = (c3972 a b) := tc_inv a b (p13125 a b)
theorem p13127 : (c1241 a b) * TCGen.eval a b TCGen.a = (c3973 a b) := rfl
theorem p13128 : (c3973 a b) * TCGen.eval a b TCGen.A = (c1241 a b) := tc_inv a b (p13127 a b)
theorem p13129 : (c3973 a b) * TCGen.eval a b TCGen.b = (c3974 a b) := rfl
theorem p13130 : (c3974 a b) * TCGen.eval a b TCGen.B = (c3973 a b) := tc_inv a b (p13129 a b)
theorem p13131 : (c3974 a b) * TCGen.eval a b TCGen.b = (c3975 a b) := rfl
theorem p13132 : (c3975 a b) * TCGen.eval a b TCGen.B = (c3974 a b) := tc_inv a b (p13131 a b)
theorem p13133 : (c3975 a b) * TCGen.eval a b TCGen.a = (c1704 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c84 a b)) (p212 a b)) (p210 a b)) (p582 a b)) (p4889 a b)) (p4891 a b)) (p3717 a b)) (p13127 a b)) (p13129 a b)) (p13131 a b)) (path_step a b (path_step a b (path_nil a b (c84 a b)) (p801 a b)) (p13113 a b)) rfl
theorem p13134 : (c1704 a b) * TCGen.eval a b TCGen.A = (c3975 a b) := tc_inv a b (p13133 a b)
theorem p13135 : (c3973 a b) * TCGen.eval a b TCGen.B = (c3976 a b) := rfl
theorem p13136 : (c3976 a b) * TCGen.eval a b TCGen.b = (c3973 a b) := tc_inv a b (p13135 a b)
theorem p13137 : (c3976 a b) * TCGen.eval a b TCGen.B = (c3975 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c84 a b)) (p212 a b)) (p4918 a b)) (p585 a b)) (p4889 a b)) (p4998 a b)) (p11605 a b)) (p13127 a b)) (p13135 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c84 a b)) (p4887 a b)) (p5261 a b)) (p13134 a b)) rfl
theorem p13138 : (c3975 a b) * TCGen.eval a b TCGen.b = (c3976 a b) := tc_inv a b (p13137 a b)
theorem p13139 : (c1704 a b) * TCGen.eval a b TCGen.a = (c3977 a b) := rfl
theorem p13140 : (c3977 a b) * TCGen.eval a b TCGen.A = (c1704 a b) := tc_inv a b (p13139 a b)
theorem p13142 : (c785 a b) * TCGen.eval a b TCGen.a = (c3978 a b) := rfl
theorem p13143 : (c3978 a b) * TCGen.eval a b TCGen.A = (c785 a b) := tc_inv a b (p13142 a b)
theorem p13144 : (c3978 a b) * TCGen.eval a b TCGen.b = (c3979 a b) := rfl
theorem p13145 : (c3979 a b) * TCGen.eval a b TCGen.B = (c3978 a b) := tc_inv a b (p13144 a b)
theorem p13146 : (c3979 a b) * TCGen.eval a b TCGen.a = (c3980 a b) := rfl
theorem p13147 : (c3980 a b) * TCGen.eval a b TCGen.A = (c3979 a b) := tc_inv a b (p13146 a b)
theorem p13148 : (c3980 a b) * TCGen.eval a b TCGen.a = (c3981 a b) := rfl
theorem p13149 : (c3981 a b) * TCGen.eval a b TCGen.A = (c3980 a b) := tc_inv a b (p13148 a b)
theorem p13150 : (c3981 a b) * TCGen.eval a b TCGen.a = (c3982 a b) := rfl
theorem p13151 : (c3982 a b) * TCGen.eval a b TCGen.A = (c3981 a b) := tc_inv a b (p13150 a b)
theorem p13152 : (c3982 a b) * TCGen.eval a b TCGen.b = (c3983 a b) := rfl
theorem p13153 : (c3983 a b) * TCGen.eval a b TCGen.B = (c3982 a b) := tc_inv a b (p13152 a b)
theorem p13154 : (c3983 a b) * TCGen.eval a b TCGen.a = (c1604 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c84 a b)) (p212 a b)) (p213 a b)) (p269 a b)) (p271 a b)) (p2035 a b)) (p2312 a b)) (p13142 a b)) (p13144 a b)) (p13146 a b)) (p13148 a b)) (p13150 a b)) (p13152 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c84 a b)) (p801 a b)) (p4977 a b)) (p4974 a b)) rfl
theorem p13155 : (c1604 a b) * TCGen.eval a b TCGen.A = (c3983 a b) := tc_inv a b (p13154 a b)
theorem p13156 : (c3911 a b) * TCGen.eval a b TCGen.a = (c3984 a b) := rfl
theorem p13158 : (c3984 a b) * TCGen.eval a b TCGen.B = (c3985 a b) := rfl
theorem p13160 : (c3985 a b) * TCGen.eval a b TCGen.a = (c3986 a b) := rfl
theorem p13162 : (c3986 a b) * TCGen.eval a b TCGen.a = (c3987 a b) := rfl
theorem p13164 : (c3987 a b) * TCGen.eval a b TCGen.a = (c3988 a b) := rfl
theorem p13166 : (c3988 a b) * TCGen.eval a b TCGen.B = (c3989 a b) := rfl
theorem p13167 : (c3989 a b) * TCGen.eval a b TCGen.b = (c3988 a b) := tc_inv a b (p13166 a b)
theorem p13168 : (c3989 a b) * TCGen.eval a b TCGen.a = (c1958 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c84 a b)) (p212 a b)) (p213 a b)) (p269 a b)) (p5064 a b)) (p12899 a b)) (p12901 a b)) (p13156 a b)) (p13158 a b)) (p13160 a b)) (p13162 a b)) (p13164 a b)) (p13166 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c84 a b)) (p4887 a b)) (p5582 a b)) (p6097 a b)) rfl
theorem p13169 : (c1958 a b) * TCGen.eval a b TCGen.A = (c3989 a b) := tc_inv a b (p13168 a b)
theorem p13170 : (c2204 a b) * TCGen.eval a b TCGen.A = (c3990 a b) := rfl
theorem p13171 : (c3990 a b) * TCGen.eval a b TCGen.a = (c2204 a b) := tc_inv a b (p13170 a b)
theorem p13173 : (c2195 a b) * TCGen.eval a b TCGen.b = (c3991 a b) := rfl
theorem p13174 : (c3991 a b) * TCGen.eval a b TCGen.B = (c2195 a b) := tc_inv a b (p13173 a b)
theorem p13175 : (c3991 a b) * TCGen.eval a b TCGen.a = (c3992 a b) := rfl
theorem p13177 : (c3992 a b) * TCGen.eval a b TCGen.a = (c3993 a b) := rfl
theorem p13179 : (c3993 a b) * TCGen.eval a b TCGen.b = (c3994 a b) := rfl
theorem p13181 : (c3994 a b) * TCGen.eval a b TCGen.b = (c3995 a b) := rfl
theorem p13183 : (c3995 a b) * TCGen.eval a b TCGen.a = (c3975 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c84 a b)) (p212 a b)) (p213 a b)) (p4933 a b)) (p592 a b)) (p291 a b)) (p1824 a b)) (p6933 a b)) (p13173 a b)) (p13175 a b)) (p13177 a b)) (p13179 a b)) (p13181 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c84 a b)) (p801 a b)) (p13113 a b)) (p13134 a b)) rfl
theorem p13185 : (c663 a b) * TCGen.eval a b TCGen.B = (c3996 a b) := rfl
theorem p13186 : (c3996 a b) * TCGen.eval a b TCGen.b = (c663 a b) := tc_inv a b (p13185 a b)
theorem p13195 : (c3970 a b) * TCGen.eval a b TCGen.b = (c4000 a b) := rfl
theorem p13197 : (c4000 a b) * TCGen.eval a b TCGen.b = (c1801 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c84 a b)) (p212 a b)) (p210 a b)) (p582 a b)) (p584 a b)) (p4946 a b)) (p4948 a b)) (p4950 a b)) (p4955 a b)) (p13117 a b)) (p13195 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c84 a b)) (p801 a b)) (p13113 a b)) (p5260 a b)) (p5582 a b)) (p5580 a b)) rfl
theorem p13198 : (c1801 a b) * TCGen.eval a b TCGen.B = (c4000 a b) := tc_inv a b (p13197 a b)
theorem p13202 : (c1722 a b) * TCGen.eval a b TCGen.B = (c4002 a b) := rfl
theorem p13204 : (c4002 a b) * TCGen.eval a b TCGen.a = (c4003 a b) := rfl
theorem p13206 : (c4003 a b) * TCGen.eval a b TCGen.a = (c1978 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p269 a b)) (p4885 a b)) (p801 a b)) (p799 a b)) (p5348 a b)) (p13202 a b)) (p13204 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p4933 a b)) (p2722 a b)) (p6133 a b)) (p6145 a b)) rfl
theorem p13207 : (c1978 a b) * TCGen.eval a b TCGen.A = (c4003 a b) := tc_inv a b (p13206 a b)
theorem p13208 : (c3935 a b) * TCGen.eval a b TCGen.A = (c4004 a b) := rfl
theorem p13209 : (c4004 a b) * TCGen.eval a b TCGen.a = (c3935 a b) := tc_inv a b (p13208 a b)
theorem p13210 : (c4004 a b) * TCGen.eval a b TCGen.a = (c3944 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p269 a b)) (p271 a b)) (p273 a b)) (p274 a b)) (p13002 a b)) (p13208 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p269 a b)) (p5064 a b)) (p5062 a b)) (p5061 a b)) (p13032 a b)) rfl
theorem p13211 : (c3935 a b) = (c3944 a b) := tc_col a b rfl (p13209 a b) (p13210 a b)
theorem p13212 : (c3944 a b) = (c3935 a b) := tc_sym (p13211 a b)
theorem p13213 : (c3935 a b) = (c3944 a b) := tc_sym (p13212 a b)
theorem p13214 : (c3936 a b) = (c3945 a b) := tc_col a b (p13213 a b) (p13004 a b) (p13034 a b)
theorem p13215 : (c3945 a b) = (c3936 a b) := tc_sym (p13214 a b)
theorem p13216 : (c3935 a b) = (c3944 a b) := tc_sym (p13212 a b)
theorem p13217 : (c3935 a b) * TCGen.eval a b TCGen.b = (c1637 a b) := tc_cong a b (p13216 a b) (p13033 a b) rfl
theorem p13218 : (c1637 a b) * TCGen.eval a b TCGen.B = (c3935 a b) := tc_inv a b (p13217 a b)
theorem p13219 : (c3936 a b) = (c3945 a b) := tc_sym (p13215 a b)
theorem p13220 : (c3937 a b) = (c3946 a b) := tc_col a b (p13219 a b) (p13006 a b) (p13036 a b)
theorem p13221 : (c3946 a b) = (c3937 a b) := tc_sym (p13220 a b)
theorem p13222 : (c3937 a b) = (c3946 a b) := tc_sym (p13221 a b)
theorem p13223 : (c3937 a b) * TCGen.eval a b TCGen.B = (c3947 a b) := tc_cong a b (p13222 a b) (p13038 a b) rfl
theorem p13224 : (c3947 a b) * TCGen.eval a b TCGen.b = (c3937 a b) := tc_inv a b (p13223 a b)
theorem p13225 : (c3936 a b) * TCGen.eval a b TCGen.b = (c2182 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p269 a b)) (p271 a b)) (p13002 a b)) (p13004 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p228 a b)) (p289 a b)) (p543 a b)) (p6811 a b)) (p6798 a b)) (p6744 a b)) (p6906 a b)) rfl
theorem p13226 : (c2182 a b) * TCGen.eval a b TCGen.B = (c3936 a b) := tc_inv a b (p13225 a b)
theorem p13227 : (c3936 a b) * TCGen.eval a b TCGen.B = (c2144 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p269 a b)) (p5064 a b)) (p13218 a b)) (p13004 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p4933 a b)) (p592 a b)) (p543 a b)) (p541 a b)) (p6195 a b)) (p6744 a b)) (p6742 a b)) rfl
theorem p13228 : (c2144 a b) * TCGen.eval a b TCGen.b = (c3936 a b) := tc_inv a b (p13227 a b)
theorem p13229 : (c3915 a b) * TCGen.eval a b TCGen.a = (c4005 a b) := rfl
theorem p13231 : (c4005 a b) * TCGen.eval a b TCGen.B = (c4006 a b) := rfl
theorem p13233 : (c4006 a b) * TCGen.eval a b TCGen.a = (c4007 a b) := rfl
theorem p13235 : (c4007 a b) * TCGen.eval a b TCGen.a = (c4008 a b) := rfl
theorem p13236 : (c4008 a b) * TCGen.eval a b TCGen.A = (c4007 a b) := tc_inv a b (p13235 a b)
theorem p13237 : (c4008 a b) * TCGen.eval a b TCGen.a = (c4009 a b) := rfl
theorem p13238 : (c4009 a b) * TCGen.eval a b TCGen.A = (c4008 a b) := tc_inv a b (p13237 a b)
theorem p13239 : (c4009 a b) * TCGen.eval a b TCGen.B = (c4010 a b) := rfl
theorem p13240 : (c4010 a b) * TCGen.eval a b TCGen.b = (c4009 a b) := tc_inv a b (p13239 a b)
theorem p13241 : (c4010 a b) * TCGen.eval a b TCGen.a = (c1973 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p269 a b)) (p4885 a b)) (p212 a b)) (p4918 a b)) (p4946 a b)) (p12913 a b)) (p13229 a b)) (p13231 a b)) (p13233 a b)) (p13235 a b)) (p13237 a b)) (p13239 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p4933 a b)) (p2722 a b)) (p6133 a b)) rfl
theorem p13242 : (c1973 a b) * TCGen.eval a b TCGen.A = (c4010 a b) := tc_inv a b (p13241 a b)
theorem p13243 : (c661 a b) * TCGen.eval a b TCGen.b = (c4011 a b) := rfl
theorem p13244 : (c4011 a b) * TCGen.eval a b TCGen.B = (c661 a b) := tc_inv a b (p13243 a b)
theorem p13245 : (c4011 a b) * TCGen.eval a b TCGen.A = (c4012 a b) := rfl
theorem p13246 : (c4012 a b) * TCGen.eval a b TCGen.a = (c4011 a b) := tc_inv a b (p13245 a b)
theorem p13247 : (c4011 a b) * TCGen.eval a b TCGen.a = (c4013 a b) := rfl
theorem p13249 : (c4013 a b) * TCGen.eval a b TCGen.b = (c1636 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p269 a b)) (p4885 a b)) (p4887 a b)) (p5582 a b)) (p5581 a b)) (p1972 a b)) (p13243 a b)) (p13245 a b)) (p13246 a b)) (p13247 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p269 a b)) (p5064 a b)) (p5062 a b)) (p5060 a b)) (p5059 a b)) rfl
theorem p13250 : (c1636 a b) * TCGen.eval a b TCGen.B = (c4013 a b) := tc_inv a b (p13249 a b)
theorem p13251 : (c3977 a b) * TCGen.eval a b TCGen.a = (c4014 a b) := rfl
theorem p13252 : (c4014 a b) * TCGen.eval a b TCGen.A = (c3977 a b) := tc_inv a b (p13251 a b)
theorem p13253 : (c4014 a b) * TCGen.eval a b TCGen.b = (c4015 a b) := rfl
theorem p13254 : (c4015 a b) * TCGen.eval a b TCGen.B = (c4014 a b) := tc_inv a b (p13253 a b)
theorem p13255 : (c4015 a b) * TCGen.eval a b TCGen.b = (c4016 a b) := rfl
theorem p13256 : (c4016 a b) * TCGen.eval a b TCGen.B = (c4015 a b) := tc_inv a b (p13255 a b)
theorem p13257 : (c4016 a b) * TCGen.eval a b TCGen.a = (c4017 a b) := rfl
theorem p13258 : (c4017 a b) * TCGen.eval a b TCGen.A = (c4016 a b) := tc_inv a b (p13257 a b)
theorem p13259 : (c4017 a b) * TCGen.eval a b TCGen.a = (c3996 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p269 a b)) (p4885 a b)) (p4887 a b)) (p5261 a b)) (p13139 a b)) (p13251 a b)) (p13253 a b)) (p13255 a b)) (p13257 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p228 a b)) (p289 a b)) (p543 a b)) (p6815 a b)) (p1978 a b)) (p13185 a b)) rfl
theorem p13260 : (c3996 a b) * TCGen.eval a b TCGen.A = (c4017 a b) := tc_inv a b (p13259 a b)
theorem p13261 : (c302 a b) * TCGen.eval a b TCGen.a = (c109 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p269 a b)) (p4885 a b)) (p801 a b)) (p4977 a b)) (p4976 a b)) (p799 a b)) (p797 a b)) (p795 a b)) (p794 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p269 a b)) (p271 a b)) (p273 a b)) (p6119 a b)) (p6118 a b)) (p275 a b)) rfl
theorem p13262 : (c302 a b) = (c2954 a b) := tc_col_i a b (p13261 a b) (p12092 a b) rfl
theorem p13263 : (c2954 a b) = (c302 a b) := tc_sym (p13262 a b)
theorem p13264 : (c302 a b) = (c2954 a b) := tc_sym (p13263 a b)
theorem p13265 : (c302 a b) * TCGen.eval a b TCGen.a = (c109 a b) := tc_cong a b (p13264 a b) (p12093 a b) rfl
theorem p13266 : (c109 a b) * TCGen.eval a b TCGen.A = (c302 a b) := tc_inv a b (p13265 a b)
theorem p13267 : (c302 a b) = (c2954 a b) := tc_sym (p13263 a b)
theorem p13268 : (c301 a b) = (c2953 a b) := tc_col a b (p13267 a b) (p795 a b) (p9685 a b)
theorem p13269 : (c2953 a b) = (c301 a b) := tc_sym (p13268 a b)
theorem p13270 : (c301 a b) = (c2953 a b) := tc_sym (p13269 a b)
theorem p13271 : (c300 a b) = (c2952 a b) := tc_col a b (p13270 a b) (p793 a b) (p9683 a b)
theorem p13272 : (c2952 a b) = (c300 a b) := tc_sym (p13271 a b)
theorem p13273 : (c300 a b) = (c2952 a b) := tc_sym (p13272 a b)
theorem p13274 : (c2799 a b) = (c2788 a b) := tc_col a b (p13273 a b) (p9243 a b) (p9681 a b)
theorem p13275 : (c2788 a b) = (c2799 a b) := tc_sym (p13274 a b)
theorem p13276 : (c2799 a b) = (c2788 a b) := tc_sym (p13275 a b)
theorem p13277 : (c2788 a b) = (c2799 a b) := tc_sym (p13276 a b)
theorem p13278 : (c2788 a b) * TCGen.eval a b TCGen.a = (c300 a b) := tc_cong a b (p13277 a b) (p9242 a b) rfl
theorem p13279 : (c300 a b) * TCGen.eval a b TCGen.A = (c2788 a b) := tc_inv a b (p13278 a b)
theorem p13280 : (c2788 a b) = (c2799 a b) := tc_sym (p13276 a b)
theorem p13281 : (c2706 a b) = (c2798 a b) := tc_col a b (p13280 a b) (p9210 a b) (p9241 a b)
theorem p13282 : (c2798 a b) = (c2706 a b) := tc_sym (p13281 a b)
theorem p13283 : (c2788 a b) = (c2799 a b) := tc_sym (p13276 a b)
theorem p13284 : (c2975 a b) = (c2885 a b) := tc_col a b (p13283 a b) (p9752 a b) (p9480 a b)
theorem p13285 : (c2885 a b) = (c2975 a b) := tc_sym (p13284 a b)
theorem p13286 : (c2975 a b) = (c2885 a b) := tc_sym (p13285 a b)
theorem p13287 : (c2706 a b) = (c2798 a b) := tc_sym (p13282 a b)
theorem p13288 : (c2670 a b) = (c2797 a b) := tc_col a b (p13287 a b) (p9002 a b) (p9239 a b)
theorem p13289 : (c2797 a b) = (c2670 a b) := tc_sym (p13288 a b)
theorem p13290 : (c2885 a b) = (c2975 a b) := tc_sym (p13286 a b)
theorem p13291 : (c2885 a b) * TCGen.eval a b TCGen.a = (c2976 a b) := tc_cong a b (p13290 a b) (p9754 a b) rfl
theorem p13292 : (c2976 a b) * TCGen.eval a b TCGen.A = (c2885 a b) := tc_inv a b (p13291 a b)
theorem p13293 : (c2885 a b) = (c2975 a b) := tc_sym (p13286 a b)
theorem p13294 : (c2885 a b) * TCGen.eval a b TCGen.B = (c2788 a b) := tc_cong a b (p13293 a b) (p9753 a b) rfl
theorem p13295 : (c2788 a b) * TCGen.eval a b TCGen.b = (c2885 a b) := tc_inv a b (p13294 a b)
theorem p13296 : (c2670 a b) = (c2797 a b) := tc_sym (p13289 a b)
theorem p13297 : (c2708 a b) = (c2651 a b) := tc_col a b (p13296 a b) (p8998 a b) (p9237 a b)
theorem p13298 : (c2651 a b) = (c2708 a b) := tc_sym (p13297 a b)
theorem p13299 : (c2708 a b) = (c2651 a b) := tc_sym (p13298 a b)
theorem p13300 : (c2651 a b) = (c2708 a b) := tc_sym (p13299 a b)
theorem p13301 : (c2651 a b) * TCGen.eval a b TCGen.a = (c2670 a b) := tc_cong a b (p13300 a b) (p8999 a b) rfl
theorem p13302 : (c2670 a b) * TCGen.eval a b TCGen.A = (c2651 a b) := tc_inv a b (p13301 a b)
theorem p13303 : (c2651 a b) = (c2708 a b) := tc_sym (p13299 a b)
theorem p13304 : (c2588 a b) = (c2764 a b) := tc_col a b (p13303 a b) (p8800 a b) (p9142 a b)
theorem p13305 : (c2764 a b) = (c2588 a b) := tc_sym (p13304 a b)
theorem p13306 : (c2651 a b) = (c2708 a b) := tc_sym (p13299 a b)
theorem p13307 : (c2652 a b) = (c2754 a b) := tc_col a b (p13306 a b) (p8801 a b) (p9116 a b)
theorem p13308 : (c2754 a b) = (c2652 a b) := tc_sym (p13307 a b)
theorem p13309 : (c2588 a b) = (c2764 a b) := tc_sym (p13305 a b)
theorem p13310 : (c2587 a b) = (c2763 a b) := tc_col a b (p13309 a b) (p8457 a b) (p9140 a b)
theorem p13311 : (c2763 a b) = (c2587 a b) := tc_sym (p13310 a b)
theorem p13312 : (c2652 a b) = (c2754 a b) := tc_sym (p13308 a b)
theorem p13313 : (c2652 a b) * TCGen.eval a b TCGen.A = (c2753 a b) := tc_cong a b (p13312 a b) (p9114 a b) rfl
theorem p13314 : (c2753 a b) * TCGen.eval a b TCGen.a = (c2652 a b) := tc_inv a b (p13313 a b)
theorem p13315 : (c2587 a b) = (c2763 a b) := tc_sym (p13311 a b)
theorem p13316 : (c2586 a b) = (c2762 a b) := tc_col a b (p13315 a b) (p8455 a b) (p9138 a b)
theorem p13317 : (c2762 a b) = (c2586 a b) := tc_sym (p13316 a b)
theorem p13318 : (c2586 a b) = (c2762 a b) := tc_sym (p13317 a b)
theorem p13319 : (c2586 a b) * TCGen.eval a b TCGen.A = (c892 a b) := tc_cong a b (p13318 a b) (p9136 a b) rfl
theorem p13320 : (c892 a b) * TCGen.eval a b TCGen.a = (c2586 a b) := tc_inv a b (p13319 a b)
theorem p13321 : (c4014 a b) * TCGen.eval a b TCGen.B = (c4018 a b) := rfl
theorem p13323 : (c4018 a b) * TCGen.eval a b TCGen.B = (c4019 a b) := rfl
theorem p13325 : (c4019 a b) * TCGen.eval a b TCGen.a = (c4020 a b) := rfl
theorem p13327 : (c4020 a b) * TCGen.eval a b TCGen.a = (c3991 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p269 a b)) (p4885 a b)) (p801 a b)) (p13113 a b)) (p13139 a b)) (p13251 a b)) (p13321 a b)) (p13323 a b)) (p13325 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p4933 a b)) (p592 a b)) (p543 a b)) (p6815 a b)) (p6933 a b)) (p13173 a b)) rfl
theorem p13328 : (c3991 a b) * TCGen.eval a b TCGen.A = (c4020 a b) := tc_inv a b (p13327 a b)
theorem p13329 : (c680 a b) * TCGen.eval a b TCGen.B = (c4021 a b) := rfl
theorem p13330 : (c4021 a b) * TCGen.eval a b TCGen.b = (c680 a b) := tc_inv a b (p13329 a b)
theorem p13331 : (c4021 a b) * TCGen.eval a b TCGen.a = (c4022 a b) := rfl
theorem p13333 : (c4022 a b) * TCGen.eval a b TCGen.b = (c4023 a b) := rfl
theorem p13335 : (c4023 a b) * TCGen.eval a b TCGen.a = (c4024 a b) := rfl
theorem p13337 : (c4024 a b) * TCGen.eval a b TCGen.B = (c4025 a b) := rfl
theorem p13338 : (c4025 a b) * TCGen.eval a b TCGen.b = (c4024 a b) := tc_inv a b (p13337 a b)
theorem p13339 : (c4025 a b) * TCGen.eval a b TCGen.a = (c4026 a b) := rfl
theorem p13340 : (c4026 a b) * TCGen.eval a b TCGen.A = (c4025 a b) := tc_inv a b (p13339 a b)
theorem p13341 : (c4026 a b) * TCGen.eval a b TCGen.b = (c4027 a b) := rfl
theorem p13342 : (c4027 a b) * TCGen.eval a b TCGen.B = (c4026 a b) := tc_inv a b (p13341 a b)
theorem p13343 : (c4027 a b) * TCGen.eval a b TCGen.a = (c4028 a b) := rfl
theorem p13344 : (c4028 a b) * TCGen.eval a b TCGen.A = (c4027 a b) := tc_inv a b (p13343 a b)
theorem p13345 : (c4028 a b) * TCGen.eval a b TCGen.B = (c1953 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p269 a b)) (p271 a b)) (p2035 a b)) (p13329 a b)) (p13331 a b)) (p13333 a b)) (p13335 a b)) (p13337 a b)) (p13339 a b)) (p13341 a b)) (p13343 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p4933 a b)) (p2722 a b)) (p2720 a b)) (p6080 a b)) rfl
theorem p13346 : (c1953 a b) * TCGen.eval a b TCGen.b = (c4028 a b) := tc_inv a b (p13345 a b)
theorem p13347 : (c108 a b) * TCGen.eval a b TCGen.B = (c4029 a b) := rfl
theorem p13348 : (c4029 a b) * TCGen.eval a b TCGen.b = (c108 a b) := tc_inv a b (p13347 a b)
theorem p13349 : (c4029 a b) * TCGen.eval a b TCGen.a = (c4030 a b) := rfl
theorem p13351 : (c4030 a b) * TCGen.eval a b TCGen.b = (c4031 a b) := rfl
theorem p13353 : (c4031 a b) * TCGen.eval a b TCGen.A = (c4032 a b) := rfl
theorem p13355 : (c4032 a b) * TCGen.eval a b TCGen.B = (c4033 a b) := rfl
theorem p13357 : (c4033 a b) * TCGen.eval a b TCGen.a = (c4034 a b) := rfl
theorem p13359 : (c4034 a b) * TCGen.eval a b TCGen.b = (c4035 a b) := rfl
theorem p13361 : (c4035 a b) * TCGen.eval a b TCGen.A = (c4036 a b) := rfl
theorem p13363 : (c4036 a b) * TCGen.eval a b TCGen.B = (c4037 a b) := rfl
theorem p13365 : (c4037 a b) * TCGen.eval a b TCGen.a = (c3951 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p269 a b)) (p271 a b)) (p273 a b)) (p13347 a b)) (p13349 a b)) (p13351 a b)) (p13353 a b)) (p13355 a b)) (p13357 a b)) (p13359 a b)) (p13361 a b)) (p13363 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p4933 a b)) (p4939 a b)) (p13048 a b)) rfl
theorem p13366 : (c3951 a b) * TCGen.eval a b TCGen.A = (c4037 a b) := tc_inv a b (p13365 a b)
theorem p13367 : (c3910 a b) * TCGen.eval a b TCGen.b = (c4038 a b) := rfl
theorem p13368 : (c4038 a b) * TCGen.eval a b TCGen.B = (c3910 a b) := tc_inv a b (p13367 a b)
theorem p13369 : (c4038 a b) * TCGen.eval a b TCGen.b = (c1081 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p269 a b)) (p271 a b)) (p13002 a b)) (p13217 a b)) (p12899 a b)) (p13367 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p228 a b)) (p289 a b)) (p593 a b)) (p2722 a b)) (p2720 a b)) (p2718 a b)) (p2723 a b)) (p3203 a b)) (p3201 a b)) rfl
theorem p13370 : (c1081 a b) * TCGen.eval a b TCGen.B = (c4038 a b) := tc_inv a b (p13369 a b)
theorem p13371 : (c4021 a b) * TCGen.eval a b TCGen.B = (c4039 a b) := rfl
theorem p13372 : (c4039 a b) * TCGen.eval a b TCGen.b = (c4021 a b) := tc_inv a b (p13371 a b)
theorem p13373 : (c4039 a b) * TCGen.eval a b TCGen.B = (c620 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p269 a b)) (p5064 a b)) (p13218 a b)) (p13003 a b)) (p2035 a b)) (p13329 a b)) (p13371 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c85 a b)) (p4933 a b)) (p592 a b)) (p290 a b)) (p224 a b)) (p372 a b)) (p1860 a b)) (p1995 a b)) (p1876 a b)) rfl
theorem p13374 : (c620 a b) * TCGen.eval a b TCGen.b = (c4039 a b) := tc_inv a b (p13373 a b)
theorem p13375 : (c3969 a b) * TCGen.eval a b TCGen.a = (c4040 a b) := rfl
theorem p13377 : (c4040 a b) * TCGen.eval a b TCGen.b = (c4041 a b) := rfl
theorem p13378 : (c4041 a b) * TCGen.eval a b TCGen.B = (c4040 a b) := tc_inv a b (p13377 a b)
theorem p13379 : (c4041 a b) * TCGen.eval a b TCGen.b = (c666 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c87 a b)) (p225 a b)) (p227 a b)) (p4933 a b)) (p4939 a b)) (p6952 a b)) (p13093 a b)) (p13375 a b)) (p13377 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c87 a b)) (p1751 a b)) (p1996 a b)) (p1986 a b)) rfl
theorem p13380 : (c666 a b) * TCGen.eval a b TCGen.B = (c4041 a b) := tc_inv a b (p13379 a b)
theorem p13381 : (c3965 a b) * TCGen.eval a b TCGen.a = (c4042 a b) := rfl
theorem p13382 : (c4042 a b) * TCGen.eval a b TCGen.A = (c3965 a b) := tc_inv a b (p13381 a b)
theorem p13383 : (c4042 a b) * TCGen.eval a b TCGen.B = (c4043 a b) := rfl
theorem p13385 : (c4043 a b) * TCGen.eval a b TCGen.B = (c666 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c87 a b)) (p225 a b)) (p289 a b)) (p593 a b)) (p4939 a b)) (p13048 a b)) (p13082 a b)) (p13381 a b)) (p13383 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c87 a b)) (p372 a b)) (p1860 a b)) (p1986 a b)) rfl
theorem p13386 : (c666 a b) * TCGen.eval a b TCGen.b = (c4043 a b) := tc_inv a b (p13385 a b)
theorem p13387 : (c657 a b) * TCGen.eval a b TCGen.a = (c4044 a b) := rfl
theorem p13388 : (c4044 a b) * TCGen.eval a b TCGen.A = (c657 a b) := tc_inv a b (p13387 a b)
theorem p13389 : (c4044 a b) * TCGen.eval a b TCGen.B = (c4045 a b) := rfl
theorem p13391 : (c4045 a b) * TCGen.eval a b TCGen.a = (c4046 a b) := rfl
theorem p13393 : (c4046 a b) * TCGen.eval a b TCGen.a = (c609 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c87 a b)) (p225 a b)) (p73 a b)) (p18 a b)) (p247 a b)) (p249 a b)) (p1962 a b)) (p13387 a b)) (p13389 a b)) (p13391 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c87 a b)) (p372 a b)) (p370 a b)) (p368 a b)) (p8524 a b)) (p1840 a b)) (p1842 a b)) rfl
theorem p13395 : (c4038 a b) * TCGen.eval a b TCGen.a = (c4047 a b) := rfl
theorem p13396 : (c4047 a b) * TCGen.eval a b TCGen.A = (c4038 a b) := tc_inv a b (p13395 a b)
theorem p13397 : (c4047 a b) * TCGen.eval a b TCGen.B = (c4048 a b) := rfl
theorem p13398 : (c4048 a b) * TCGen.eval a b TCGen.b = (c4047 a b) := tc_inv a b (p13397 a b)
theorem p13399 : (c4048 a b) * TCGen.eval a b TCGen.a = (c4049 a b) := rfl
theorem p13400 : (c4049 a b) * TCGen.eval a b TCGen.A = (c4048 a b) := tc_inv a b (p13399 a b)
theorem p13401 : (c4049 a b) * TCGen.eval a b TCGen.b = (c4050 a b) := rfl
theorem p13402 : (c4050 a b) * TCGen.eval a b TCGen.B = (c4049 a b) := tc_inv a b (p13401 a b)
theorem p13403 : (c4050 a b) * TCGen.eval a b TCGen.a = (c4051 a b) := rfl
theorem p13404 : (c4051 a b) * TCGen.eval a b TCGen.A = (c4050 a b) := tc_inv a b (p13403 a b)
theorem p13405 : (c4051 a b) * TCGen.eval a b TCGen.B = (c2624 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c87 a b)) (p225 a b)) (p227 a b)) (p269 a b)) (p5064 a b)) (p12899 a b)) (p13367 a b)) (p13395 a b)) (p13397 a b)) (p13399 a b)) (p13401 a b)) (p13403 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c87 a b)) (p372 a b)) (p370 a b)) (p2131 a b)) (p8639 a b)) rfl
theorem p13406 : (c2624 a b) * TCGen.eval a b TCGen.b = (c4051 a b) := tc_inv a b (p13405 a b)
theorem p13407 : (c1594 a b) * TCGen.eval a b TCGen.A = (c4052 a b) := rfl
theorem p13408 : (c4052 a b) * TCGen.eval a b TCGen.a = (c1594 a b) := tc_inv a b (p13407 a b)
theorem p13409 : (c4052 a b) * TCGen.eval a b TCGen.B = (c4053 a b) := rfl
theorem p13410 : (c4053 a b) * TCGen.eval a b TCGen.b = (c4052 a b) := tc_inv a b (p13409 a b)
theorem p13411 : (c4053 a b) * TCGen.eval a b TCGen.a = (c122 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c87 a b)) (p225 a b)) (p227 a b)) (p214 a b)) (p4918 a b)) (p4946 a b)) (p4948 a b)) (p13407 a b)) (p13409 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c87 a b)) (p372 a b)) (p1735 a b)) (p2093 a b)) (p9903 a b)) (p10139 a b)) (p10682 a b)) (p6038 a b)) rfl
theorem p13412 : (c122 a b) * TCGen.eval a b TCGen.A = (c4053 a b) := tc_inv a b (p13411 a b)
theorem p13413 : (c3050 a b) * TCGen.eval a b TCGen.b = (c147 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c87 a b)) (p225 a b)) (p227 a b)) (p4933 a b)) (p592 a b)) (p291 a b)) (p293 a b)) (p12967 a b)) (p12980 a b)) (p2073 a b)) (p9991 a b)) (p9993 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c87 a b)) (p1751 a b)) (p1996 a b)) (p1861 a b)) (p370 a b)) rfl
theorem p13414 : (c3050 a b) = (c718 a b) := tc_col_i a b (p13413 a b) (p2131 a b) rfl
theorem p13415 : (c718 a b) = (c3050 a b) := tc_sym (p13414 a b)
theorem p13416 : (c3050 a b) = (c718 a b) := tc_sym (p13415 a b)
theorem p13417 : (c718 a b) = (c3050 a b) := tc_sym (p13416 a b)
theorem p13418 : (c719 a b) = (c3051 a b) := tc_col a b (p13417 a b) (p2133 a b) (p9995 a b)
theorem p13419 : (c3051 a b) = (c719 a b) := tc_sym (p13418 a b)
theorem p13420 : (c718 a b) = (c3050 a b) := tc_sym (p13416 a b)
theorem p13421 : (c3057 a b) = (c3049 a b) := tc_col a b (p13420 a b) (p10011 a b) (p9994 a b)
theorem p13422 : (c3049 a b) = (c3057 a b) := tc_sym (p13421 a b)
theorem p13423 : (c3057 a b) = (c3049 a b) := tc_sym (p13422 a b)
theorem p13424 : (c719 a b) = (c3051 a b) := tc_sym (p13419 a b)
theorem p13425 : (c720 a b) = (c3052 a b) := tc_col a b (p13424 a b) (p2135 a b) (p9997 a b)
theorem p13426 : (c3052 a b) = (c720 a b) := tc_sym (p13425 a b)
theorem p13427 : (c3049 a b) = (c3057 a b) := tc_sym (p13423 a b)
theorem p13428 : (c3049 a b) * TCGen.eval a b TCGen.b = (c718 a b) := tc_cong a b (p13427 a b) (p10012 a b) rfl
theorem p13429 : (c718 a b) * TCGen.eval a b TCGen.B = (c3049 a b) := tc_inv a b (p13428 a b)
theorem p13430 : (c720 a b) = (c3052 a b) := tc_sym (p13426 a b)
theorem p13431 : (c720 a b) * TCGen.eval a b TCGen.b = (c895 a b) := tc_cong a b (p13430 a b) (p9999 a b) rfl
theorem p13432 : (c895 a b) * TCGen.eval a b TCGen.B = (c720 a b) := tc_inv a b (p13431 a b)
theorem p13433 : (c3761 a b) * TCGen.eval a b TCGen.a = (c91 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p5274 a b)) (p5276 a b)) (p12427 a b)) (path_nil a b (c91 a b)) rfl
theorem p13434 : (c3761 a b) = (c1590 a b) := tc_col_i a b (p13433 a b) (p11351 a b) rfl
theorem p13435 : (c1590 a b) = (c3761 a b) := tc_sym (p13434 a b)
theorem p13436 : (c3761 a b) = (c1590 a b) := tc_sym (p13435 a b)
theorem p13437 : (c1590 a b) = (c3761 a b) := tc_sym (p13436 a b)
theorem p13438 : (c1589 a b) = (c1710 a b) := tc_col a b (p13437 a b) (p4900 a b) (p12428 a b)
theorem p13439 : (c1710 a b) = (c1589 a b) := tc_sym (p13438 a b)
theorem p13440 : (c1590 a b) = (c3761 a b) := tc_sym (p13436 a b)
theorem p13441 : (c3636 a b) = (c3762 a b) := tc_col a b (p13440 a b) (p11798 a b) (p12429 a b)
theorem p13442 : (c3762 a b) = (c3636 a b) := tc_sym (p13441 a b)
theorem p13443 : (c1589 a b) = (c1710 a b) := tc_sym (p13439 a b)
theorem p13444 : (c3599 a b) = (c1709 a b) := tc_col a b (p13443 a b) (p11711 a b) (p5277 a b)
theorem p13445 : (c1709 a b) = (c3599 a b) := tc_sym (p13444 a b)
theorem p13446 : (c3599 a b) = (c1709 a b) := tc_sym (p13445 a b)
theorem p13447 : (c1589 a b) = (c1710 a b) := tc_sym (p13439 a b)
theorem p13448 : (c1900 a b) = (c1795 a b) := tc_col a b (p13447 a b) (p5938 a b) (p5566 a b)
theorem p13449 : (c1795 a b) = (c1900 a b) := tc_sym (p13448 a b)
theorem p13450 : (c1900 a b) = (c1795 a b) := tc_sym (p13449 a b)
theorem p13451 : (c1589 a b) = (c1710 a b) := tc_sym (p13439 a b)
theorem p13452 : (c1588 a b) = (c1668 a b) := tc_col a b (p13451 a b) (p4898 a b) (p5278 a b)
theorem p13453 : (c1668 a b) = (c1588 a b) := tc_sym (p13452 a b)
theorem p13454 : (c3636 a b) = (c3762 a b) := tc_sym (p13442 a b)
theorem p13455 : (c3752 a b) = (c3763 a b) := tc_col a b (p13454 a b) (p12402 a b) (p12431 a b)
theorem p13456 : (c3763 a b) = (c3752 a b) := tc_sym (p13455 a b)
theorem p13457 : (c1709 a b) = (c3599 a b) := tc_sym (p13446 a b)
theorem p13458 : (c1709 a b) * TCGen.eval a b TCGen.a = (c1589 a b) := tc_cong a b (p13457 a b) (p11710 a b) rfl
theorem p13459 : (c1589 a b) * TCGen.eval a b TCGen.A = (c1709 a b) := tc_inv a b (p13458 a b)
theorem p13460 : (c1709 a b) = (c3599 a b) := tc_sym (p13446 a b)
theorem p13461 : (c3577 a b) = (c3717 a b) := tc_col a b (p13460 a b) (p11545 a b) (p12311 a b)
theorem p13462 : (c3717 a b) = (c3577 a b) := tc_sym (p13461 a b)
theorem p13463 : (c1709 a b) = (c3599 a b) := tc_sym (p13446 a b)
theorem p13464 : (c3509 a b) = (c3598 a b) := tc_col a b (p13463 a b) (p11381 a b) (p11709 a b)
theorem p13465 : (c3598 a b) = (c3509 a b) := tc_sym (p13464 a b)
theorem p13466 : (c1795 a b) = (c1900 a b) := tc_sym (p13450 a b)
theorem p13467 : (c3812 a b) = (c1901 a b) := tc_col a b (p13466 a b) (p12559 a b) (p5940 a b)
theorem p13468 : (c1901 a b) = (c3812 a b) := tc_sym (p13467 a b)
theorem p13469 : (c3812 a b) = (c1901 a b) := tc_sym (p13468 a b)
theorem p13473 : (c1795 a b) = (c1900 a b) := tc_sym (p13450 a b)
theorem p13474 : (c1795 a b) * TCGen.eval a b TCGen.b = (c3675 a b) := tc_cong a b (p13473 a b) (p12207 a b) rfl
theorem p13476 : (c1795 a b) = (c1900 a b) := tc_sym (p13450 a b)
theorem p13477 : (c1795 a b) * TCGen.eval a b TCGen.B = (c1589 a b) := tc_cong a b (p13476 a b) (p5939 a b) rfl
theorem p13478 : (c1589 a b) * TCGen.eval a b TCGen.b = (c1795 a b) := tc_inv a b (p13477 a b)
theorem p13479 : (c1588 a b) = (c1668 a b) := tc_sym (p13453 a b)
theorem p13480 : (c3912 a b) = (c1602 a b) := tc_col a b (p13479 a b) (p12905 a b) (p5174 a b)
theorem p13481 : (c1602 a b) = (c3912 a b) := tc_sym (p13480 a b)
theorem p13482 : (c3912 a b) = (c1602 a b) := tc_sym (p13481 a b)
theorem p13483 : (c1588 a b) = (c1668 a b) := tc_sym (p13453 a b)
theorem p13484 : (c1587 a b) = (c1724 a b) := tc_col a b (p13483 a b) (p4896 a b) (p5355 a b)
theorem p13485 : (c1724 a b) = (c1587 a b) := tc_sym (p13484 a b)
theorem p13486 : (c1588 a b) = (c1668 a b) := tc_sym (p13453 a b)
theorem p13487 : (c1906 a b) = (c1792 a b) := tc_col a b (p13486 a b) (p5962 a b) (p5552 a b)
theorem p13488 : (c1792 a b) = (c1906 a b) := tc_sym (p13487 a b)
theorem p13489 : (c1906 a b) = (c1792 a b) := tc_sym (p13488 a b)
theorem p13490 : (c3752 a b) = (c3763 a b) := tc_sym (p13456 a b)
theorem p13491 : (c3752 a b) * TCGen.eval a b TCGen.a = (c3764 a b) := tc_cong a b (p13490 a b) (p12433 a b) rfl
theorem p13493 : (c3577 a b) = (c3717 a b) := tc_sym (p13462 a b)
theorem p13494 : (c3822 a b) = (c3716 a b) := tc_col a b (p13493 a b) (p12626 a b) (p12309 a b)
theorem p13495 : (c3716 a b) = (c3822 a b) := tc_sym (p13494 a b)
theorem p13496 : (c3822 a b) = (c3716 a b) := tc_sym (p13495 a b)
theorem p13497 : (c3509 a b) = (c3598 a b) := tc_sym (p13465 a b)
theorem p13498 : (c3510 a b) = (c3597 a b) := tc_col a b (p13497 a b) (p11383 a b) (p11707 a b)
theorem p13499 : (c3597 a b) = (c3510 a b) := tc_sym (p13498 a b)
theorem p13500 : (c1901 a b) = (c3812 a b) := tc_sym (p13469 a b)
theorem p13501 : (c1902 a b) = (c1793 a b) := tc_col a b (p13500 a b) (p5942 a b) (p12561 a b)
theorem p13502 : (c1793 a b) = (c1902 a b) := tc_sym (p13501 a b)
theorem p13503 : (c1902 a b) = (c1793 a b) := tc_sym (p13502 a b)
theorem p13504 : (c1901 a b) = (c3812 a b) := tc_sym (p13469 a b)
theorem p13505 : (c1901 a b) * TCGen.eval a b TCGen.A = (c1795 a b) := tc_cong a b (p13504 a b) (p12560 a b) rfl
theorem p13506 : (c1795 a b) * TCGen.eval a b TCGen.a = (c1901 a b) := tc_inv a b (p13505 a b)
theorem p13507 : (c1602 a b) = (c3912 a b) := tc_sym (p13482 a b)
theorem p13508 : (c1602 a b) * TCGen.eval a b TCGen.A = (c1588 a b) := tc_cong a b (p13507 a b) (p12906 a b) rfl
theorem p13509 : (c1588 a b) * TCGen.eval a b TCGen.a = (c1602 a b) := tc_inv a b (p13508 a b)
theorem p13510 : (c1602 a b) = (c3912 a b) := tc_sym (p13482 a b)
theorem p13511 : (c1666 a b) = (c3913 a b) := tc_col a b (p13510 a b) (p5176 a b) (p12907 a b)
theorem p13512 : (c3913 a b) = (c1666 a b) := tc_sym (p13511 a b)
theorem p13513 : (c1587 a b) = (c1724 a b) := tc_sym (p13485 a b)
theorem p13514 : (c1603 a b) = (c1723 a b) := tc_col a b (p13513 a b) (p4972 a b) (p5353 a b)
theorem p13515 : (c1723 a b) = (c1603 a b) := tc_sym (p13514 a b)
theorem p13516 : (c1792 a b) = (c1906 a b) := tc_sym (p13489 a b)
theorem p13517 : (c1792 a b) * TCGen.eval a b TCGen.A = (c3665 a b) := tc_cong a b (p13516 a b) (p12183 a b) rfl
theorem p13518 : (c3665 a b) * TCGen.eval a b TCGen.a = (c1792 a b) := tc_inv a b (p13517 a b)
theorem p13519 : (c1792 a b) = (c1906 a b) := tc_sym (p13489 a b)
theorem p13520 : (c1792 a b) * TCGen.eval a b TCGen.b = (c1588 a b) := tc_cong a b (p13519 a b) (p5963 a b) rfl
theorem p13521 : (c1588 a b) * TCGen.eval a b TCGen.B = (c1792 a b) := tc_inv a b (p13520 a b)
theorem p13525 : (c3716 a b) = (c3822 a b) := tc_sym (p13496 a b)
theorem p13526 : (c3716 a b) * TCGen.eval a b TCGen.a = (c3577 a b) := tc_cong a b (p13525 a b) (p12627 a b) rfl
theorem p13527 : (c3577 a b) * TCGen.eval a b TCGen.A = (c3716 a b) := tc_inv a b (p13526 a b)
theorem p13528 : (c3510 a b) = (c3597 a b) := tc_sym (p13499 a b)
theorem p13529 : (c3510 a b) * TCGen.eval a b TCGen.A = (c3596 a b) := tc_cong a b (p13528 a b) (p11705 a b) rfl
theorem p13530 : (c3596 a b) * TCGen.eval a b TCGen.a = (c3510 a b) := tc_inv a b (p13529 a b)
theorem p13531 : (c1793 a b) = (c1902 a b) := tc_sym (p13503 a b)
theorem p13532 : (c1793 a b) * TCGen.eval a b TCGen.A = (c1901 a b) := tc_cong a b (p13531 a b) (p5943 a b) rfl
theorem p13533 : (c1901 a b) * TCGen.eval a b TCGen.a = (c1793 a b) := tc_inv a b (p13532 a b)
theorem p13534 : (c1793 a b) = (c1902 a b) := tc_sym (p13503 a b)
theorem p13535 : (c409 a b) = (c480 a b) := tc_col a b (p13534 a b) (p5560 a b) (p5944 a b)
theorem p13536 : (c480 a b) = (c409 a b) := tc_sym (p13535 a b)
theorem p13537 : (c1666 a b) = (c3913 a b) := tc_sym (p13512 a b)
theorem p13538 : (c1685 a b) = (c3914 a b) := tc_col a b (p13537 a b) (p5214 a b) (p12909 a b)
theorem p13539 : (c3914 a b) = (c1685 a b) := tc_sym (p13538 a b)
theorem p13540 : (c1603 a b) = (c1723 a b) := tc_sym (p13515 a b)
theorem p13541 : (c1604 a b) = (c1722 a b) := tc_col a b (p13540 a b) (p4974 a b) (p5351 a b)
theorem p13542 : (c1722 a b) = (c1604 a b) := tc_sym (p13541 a b)
theorem p13546 : (c409 a b) = (c480 a b) := tc_sym (p13536 a b)
theorem p13547 : (c410 a b) = (c2378 a b) := tc_col a b (p13546 a b) (p1102 a b) (p7630 a b)
theorem p13548 : (c2378 a b) = (c410 a b) := tc_sym (p13547 a b)
theorem p13549 : (c409 a b) = (c480 a b) := tc_sym (p13536 a b)
theorem p13550 : (c3818 a b) = (c479 a b) := tc_col a b (p13549 a b) (p12617 a b) (p1340 a b)
theorem p13551 : (c479 a b) = (c3818 a b) := tc_sym (p13550 a b)
theorem p13552 : (c3818 a b) = (c479 a b) := tc_sym (p13551 a b)
theorem p13553 : (c409 a b) = (c480 a b) := tc_sym (p13536 a b)
theorem p13554 : (c408 a b) = (c481 a b) := tc_col a b (p13553 a b) (p1101 a b) (p1341 a b)
theorem p13555 : (c481 a b) = (c408 a b) := tc_sym (p13554 a b)
theorem p13556 : (c1685 a b) = (c3914 a b) := tc_sym (p13539 a b)
theorem p13557 : (c1685 a b) * TCGen.eval a b TCGen.a = (c643 a b) := tc_cong a b (p13556 a b) (p12911 a b) rfl
theorem p13558 : (c643 a b) * TCGen.eval a b TCGen.A = (c1685 a b) := tc_inv a b (p13557 a b)
theorem p13559 : (c1604 a b) = (c1722 a b) := tc_sym (p13542 a b)
theorem p13560 : (c3983 a b) = (c303 a b) := tc_col a b (p13559 a b) (p13155 a b) (p5349 a b)
theorem p13561 : (c303 a b) = (c3983 a b) := tc_sym (p13560 a b)
theorem p13562 : (c3983 a b) = (c303 a b) := tc_sym (p13561 a b)
theorem p13563 : (c1604 a b) = (c1722 a b) := tc_sym (p13542 a b)
theorem p13564 : (c3972 a b) = (c4002 a b) := tc_col a b (p13563 a b) (p13126 a b) (p13202 a b)
theorem p13565 : (c4002 a b) = (c3972 a b) := tc_sym (p13564 a b)
theorem p13566 : (c410 a b) = (c2378 a b) := tc_sym (p13548 a b)
theorem p13567 : (c2247 a b) = (c2379 a b) := tc_col a b (p13566 a b) (p7449 a b) (p7632 a b)
theorem p13568 : (c2379 a b) = (c2247 a b) := tc_sym (p13567 a b)
theorem p13569 : (c479 a b) = (c3818 a b) := tc_sym (p13552 a b)
theorem p13570 : (c479 a b) * TCGen.eval a b TCGen.a = (c409 a b) := tc_cong a b (p13569 a b) (p12616 a b) rfl
theorem p13571 : (c409 a b) * TCGen.eval a b TCGen.A = (c479 a b) := tc_inv a b (p13570 a b)
theorem p13572 : (c479 a b) = (c3818 a b) := tc_sym (p13552 a b)
theorem p13573 : (c497 a b) = (c3895 a b) := tc_col a b (p13572 a b) (p1393 a b) (p12862 a b)
theorem p13574 : (c3895 a b) = (c497 a b) := tc_sym (p13573 a b)
theorem p13575 : (c479 a b) = (c3818 a b) := tc_sym (p13552 a b)
theorem p13576 : (c2526 a b) = (c3817 a b) := tc_col a b (p13575 a b) (p8306 a b) (p12615 a b)
theorem p13577 : (c3817 a b) = (c2526 a b) := tc_sym (p13576 a b)
theorem p13578 : (c408 a b) = (c481 a b) := tc_sym (p13555 a b)
theorem p13579 : (c1165 a b) = (c436 a b) := tc_col a b (p13578 a b) (p3433 a b) (p1343 a b)
theorem p13580 : (c436 a b) = (c1165 a b) := tc_sym (p13579 a b)
theorem p13581 : (c1165 a b) = (c436 a b) := tc_sym (p13580 a b)
theorem p13582 : (c408 a b) = (c481 a b) := tc_sym (p13555 a b)
theorem p13583 : (c407 a b) = (c1946 a b) := tc_col a b (p13582 a b) (p1099 a b) (p6063 a b)
theorem p13584 : (c1946 a b) = (c407 a b) := tc_sym (p13583 a b)
theorem p13585 : (c408 a b) = (c481 a b) := tc_sym (p13555 a b)
theorem p13586 : (c1788 a b) = (c1910 a b) := tc_col a b (p13585 a b) (p5673 a b) (p5973 a b)
theorem p13587 : (c1910 a b) = (c1788 a b) := tc_sym (p13586 a b)
theorem p13588 : (c303 a b) = (c3983 a b) := tc_sym (p13562 a b)
theorem p13589 : (c303 a b) * TCGen.eval a b TCGen.a = (c1604 a b) := tc_cong a b (p13588 a b) (p13154 a b) rfl
theorem p13590 : (c1604 a b) * TCGen.eval a b TCGen.A = (c303 a b) := tc_inv a b (p13589 a b)
theorem p13591 : (c303 a b) = (c3983 a b) := tc_sym (p13562 a b)
theorem p13592 : (c302 a b) = (c3982 a b) := tc_col a b (p13591 a b) (p797 a b) (p13153 a b)
theorem p13593 : (c3982 a b) = (c302 a b) := tc_sym (p13592 a b)
theorem p13594 : (c3972 a b) = (c4002 a b) := tc_sym (p13565 a b)
theorem p13595 : (c3972 a b) * TCGen.eval a b TCGen.a = (c4003 a b) := tc_cong a b (p13594 a b) (p13204 a b) rfl
theorem p13596 : (c4003 a b) * TCGen.eval a b TCGen.A = (c3972 a b) := tc_inv a b (p13595 a b)
theorem p13597 : (c2247 a b) = (c2379 a b) := tc_sym (p13568 a b)
theorem p13598 : (c2373 a b) = (c2337 a b) := tc_col a b (p13597 a b) (p7614 a b) (p7634 a b)
theorem p13599 : (c2337 a b) = (c2373 a b) := tc_sym (p13598 a b)
theorem p13600 : (c2373 a b) = (c2337 a b) := tc_sym (p13599 a b)
theorem p13601 : (c497 a b) = (c3895 a b) := tc_sym (p13574 a b)
theorem p13602 : (c498 a b) = (c3894 a b) := tc_col a b (p13601 a b) (p1395 a b) (p12860 a b)
theorem p13603 : (c3894 a b) = (c498 a b) := tc_sym (p13602 a b)
theorem p13604 : (c2526 a b) = (c3817 a b) := tc_sym (p13577 a b)
theorem p13605 : (c3722 a b) = (c3816 a b) := tc_col a b (p13604 a b) (p12330 a b) (p12613 a b)
theorem p13606 : (c3816 a b) = (c3722 a b) := tc_sym (p13605 a b)
theorem p13607 : (c436 a b) = (c1165 a b) := tc_sym (p13581 a b)
theorem p13608 : (c436 a b) * TCGen.eval a b TCGen.A = (c408 a b) := tc_cong a b (p13607 a b) (p3434 a b) rfl
theorem p13609 : (c408 a b) * TCGen.eval a b TCGen.a = (c436 a b) := tc_inv a b (p13608 a b)
theorem p13610 : (c436 a b) = (c1165 a b) := tc_sym (p13581 a b)
theorem p13611 : (c1029 a b) = (c1166 a b) := tc_col a b (p13610 a b) (p3116 a b) (p3435 a b)
theorem p13612 : (c1166 a b) = (c1029 a b) := tc_sym (p13611 a b)
theorem p13613 : (c407 a b) = (c1946 a b) := tc_sym (p13584 a b)
theorem p13614 : (c437 a b) = (c1945 a b) := tc_col a b (p13613 a b) (p1200 a b) (p6061 a b)
theorem p13615 : (c1945 a b) = (c437 a b) := tc_sym (p13614 a b)
theorem p13616 : (c1788 a b) = (c1910 a b) := tc_sym (p13587 a b)
theorem p13617 : (c1789 a b) = (c1909 a b) := tc_col a b (p13616 a b) (p5543 a b) (p5971 a b)
theorem p13618 : (c1909 a b) = (c1789 a b) := tc_sym (p13617 a b)
theorem p13619 : (c302 a b) = (c3982 a b) := tc_sym (p13593 a b)
theorem p13620 : (c301 a b) = (c3981 a b) := tc_col a b (p13619 a b) (p795 a b) (p13151 a b)
theorem p13621 : (c3981 a b) = (c301 a b) := tc_sym (p13620 a b)
theorem p13622 : (c2337 a b) = (c2373 a b) := tc_sym (p13600 a b)
theorem p13623 : (c2337 a b) * TCGen.eval a b TCGen.A = (c2247 a b) := tc_cong a b (p13622 a b) (p7615 a b) rfl
theorem p13624 : (c2247 a b) * TCGen.eval a b TCGen.a = (c2337 a b) := tc_inv a b (p13623 a b)
theorem p13625 : (c2337 a b) = (c2373 a b) := tc_sym (p13600 a b)
theorem p13626 : (c2337 a b) * TCGen.eval a b TCGen.b = (c2535 a b) := tc_cong a b (p13625 a b) (p8326 a b) rfl
theorem p13627 : (c2535 a b) * TCGen.eval a b TCGen.B = (c2337 a b) := tc_inv a b (p13626 a b)
theorem p13628 : (c498 a b) = (c3894 a b) := tc_sym (p13603 a b)
theorem p13629 : (c498 a b) * TCGen.eval a b TCGen.A = (c3893 a b) := tc_cong a b (p13628 a b) (p12858 a b) rfl
theorem p13630 : (c3893 a b) * TCGen.eval a b TCGen.a = (c498 a b) := tc_inv a b (p13629 a b)
theorem p13631 : (c3722 a b) = (c3816 a b) := tc_sym (p13606 a b)
theorem p13632 : (c3722 a b) * TCGen.eval a b TCGen.A = (c3815 a b) := tc_cong a b (p13631 a b) (p12611 a b) rfl
theorem p13633 : (c3815 a b) * TCGen.eval a b TCGen.a = (c3722 a b) := tc_inv a b (p13632 a b)
theorem p13634 : (c1029 a b) = (c1166 a b) := tc_sym (p13612 a b)
theorem p13635 : (c1030 a b) = (c1124 a b) := tc_col a b (p13634 a b) (p3063 a b) (p3437 a b)
theorem p13636 : (c1124 a b) = (c1030 a b) := tc_sym (p13635 a b)
theorem p13637 : (c437 a b) = (c1945 a b) := tc_sym (p13615 a b)
theorem p13638 : (c438 a b) = (c1944 a b) := tc_col a b (p13637 a b) (p1202 a b) (p6059 a b)
theorem p13639 : (c1944 a b) = (c438 a b) := tc_sym (p13638 a b)
theorem p13640 : (c1789 a b) = (c1909 a b) := tc_sym (p13618 a b)
theorem p13641 : (c1789 a b) * TCGen.eval a b TCGen.A = (c1908 a b) := tc_cong a b (p13640 a b) (p5969 a b) rfl
theorem p13642 : (c1908 a b) * TCGen.eval a b TCGen.a = (c1789 a b) := tc_inv a b (p13641 a b)
theorem p13643 : (c301 a b) = (c3981 a b) := tc_sym (p13621 a b)
theorem p13644 : (c110 a b) = (c3980 a b) := tc_col a b (p13643 a b) (p9415 a b) (p13149 a b)
theorem p13645 : (c3980 a b) = (c110 a b) := tc_sym (p13644 a b)
theorem p13646 : (c1030 a b) = (c1124 a b) := tc_sym (p13636 a b)
theorem p13647 : (c1030 a b) * TCGen.eval a b TCGen.a = (c377 a b) := tc_cong a b (p13646 a b) (p3329 a b) rfl
theorem p13648 : (c377 a b) * TCGen.eval a b TCGen.A = (c1030 a b) := tc_inv a b (p13647 a b)
theorem p13649 : (c438 a b) = (c1944 a b) := tc_sym (p13639 a b)
theorem p13650 : (c3258 a b) = (c456 a b) := tc_col a b (p13649 a b) (p10592 a b) (p8568 a b)
theorem p13651 : (c456 a b) = (c3258 a b) := tc_sym (p13650 a b)
theorem p13652 : (c3258 a b) = (c456 a b) := tc_sym (p13651 a b)
theorem p13653 : (c438 a b) = (c1944 a b) := tc_sym (p13639 a b)
theorem p13654 : (c3245 a b) = (c3132 a b) := tc_col a b (p13653 a b) (p10558 a b) (p10213 a b)
theorem p13655 : (c3132 a b) = (c3245 a b) := tc_sym (p13654 a b)
theorem p13656 : (c3245 a b) = (c3132 a b) := tc_sym (p13655 a b)
theorem p13657 : (c110 a b) = (c3980 a b) := tc_sym (p13645 a b)
theorem p13658 : (c109 a b) = (c3979 a b) := tc_col a b (p13657 a b) (p278 a b) (p13147 a b)
theorem p13659 : (c3979 a b) = (c109 a b) := tc_sym (p13658 a b)
theorem p13660 : (c456 a b) = (c3258 a b) := tc_sym (p13652 a b)
theorem p13661 : (c456 a b) * TCGen.eval a b TCGen.a = (c438 a b) := tc_cong a b (p13660 a b) (p10591 a b) rfl
theorem p13662 : (c438 a b) * TCGen.eval a b TCGen.A = (c456 a b) := tc_inv a b (p13661 a b)
theorem p13663 : (c456 a b) = (c3258 a b) := tc_sym (p13652 a b)
theorem p13664 : (c457 a b) = (c3257 a b) := tc_col a b (p13663 a b) (p1246 a b) (p10590 a b)
theorem p13665 : (c3257 a b) = (c457 a b) := tc_sym (p13664 a b)
theorem p13666 : (c3132 a b) = (c3245 a b) := tc_sym (p13656 a b)
theorem p13667 : (c3132 a b) * TCGen.eval a b TCGen.A = (c3244 a b) := tc_cong a b (p13666 a b) (p10556 a b) rfl
theorem p13668 : (c3244 a b) * TCGen.eval a b TCGen.a = (c3132 a b) := tc_inv a b (p13667 a b)
theorem p13669 : (c3132 a b) = (c3245 a b) := tc_sym (p13656 a b)
theorem p13670 : (c3132 a b) * TCGen.eval a b TCGen.B = (c438 a b) := tc_cong a b (p13669 a b) (p10557 a b) rfl
theorem p13671 : (c438 a b) * TCGen.eval a b TCGen.b = (c3132 a b) := tc_inv a b (p13670 a b)
theorem p13672 : (c109 a b) = (c3979 a b) := tc_sym (p13659 a b)
theorem p13673 : (c108 a b) = (c3978 a b) := tc_col a b (p13672 a b) (p276 a b) (p13145 a b)
theorem p13674 : (c3978 a b) = (c108 a b) := tc_sym (p13673 a b)
theorem p13675 : (c457 a b) = (c3257 a b) := tc_sym (p13665 a b)
theorem p13676 : (c458 a b) = (c3256 a b) := tc_col a b (p13675 a b) (p1248 a b) (p10588 a b)
theorem p13677 : (c3256 a b) = (c458 a b) := tc_sym (p13676 a b)
theorem p13678 : (c108 a b) = (c3978 a b) := tc_sym (p13674 a b)
theorem p13679 : (c1967 a b) = (c785 a b) := tc_col a b (p13678 a b) (p6119 a b) (p13143 a b)
theorem p13680 : (c785 a b) = (c1967 a b) := tc_sym (p13679 a b)
theorem p13681 : (c1967 a b) = (c785 a b) := tc_sym (p13680 a b)
theorem p13682 : (c458 a b) = (c3256 a b) := tc_sym (p13677 a b)
theorem p13683 : (c1244 a b) = (c3255 a b) := tc_col a b (p13682 a b) (p11162 a b) (p10586 a b)
theorem p13684 : (c3255 a b) = (c1244 a b) := tc_sym (p13683 a b)
theorem p13685 : (c785 a b) = (c1967 a b) := tc_sym (p13681 a b)
theorem p13686 : (c785 a b) * TCGen.eval a b TCGen.a = (c108 a b) := tc_cong a b (p13685 a b) (p6118 a b) rfl
theorem p13687 : (c108 a b) * TCGen.eval a b TCGen.A = (c785 a b) := tc_inv a b (p13686 a b)
theorem p13688 : (c785 a b) = (c1967 a b) := tc_sym (p13681 a b)
theorem p13689 : (c680 a b) = (c1966 a b) := tc_col a b (p13688 a b) (p2311 a b) (p6117 a b)
theorem p13690 : (c1966 a b) = (c680 a b) := tc_sym (p13689 a b)
theorem p13691 : (c1244 a b) = (c3255 a b) := tc_sym (p13684 a b)
theorem p13692 : (c1245 a b) = (c3254 a b) := tc_col a b (p13691 a b) (p3724 a b) (p10584 a b)
theorem p13693 : (c3254 a b) = (c1245 a b) := tc_sym (p13692 a b)
theorem p13694 : (c680 a b) = (c1966 a b) := tc_sym (p13690 a b)
theorem p13695 : (c620 a b) = (c1965 a b) := tc_col a b (p13694 a b) (p2050 a b) (p6115 a b)
theorem p13696 : (c1965 a b) = (c620 a b) := tc_sym (p13695 a b)
theorem p13697 : (c1245 a b) = (c3254 a b) := tc_sym (p13693 a b)
theorem p13698 : (c1246 a b) = (c3253 a b) := tc_col a b (p13697 a b) (p3726 a b) (p10582 a b)
theorem p13699 : (c3253 a b) = (c1246 a b) := tc_sym (p13698 a b)
theorem p13700 : (c620 a b) = (c1965 a b) := tc_sym (p13696 a b)
theorem p13701 : (c682 a b) = (c593 a b) := tc_col a b (p13700 a b) (p2046 a b) (p6113 a b)
theorem p13702 : (c593 a b) = (c682 a b) := tc_sym (p13701 a b)
theorem p13703 : (c682 a b) = (c593 a b) := tc_sym (p13702 a b)
theorem p13704 : (c1246 a b) = (c3253 a b) := tc_sym (p13699 a b)
theorem p13705 : (c3111 a b) = (c1378 a b) := tc_col a b (p13704 a b) (p10161 a b) (p10580 a b)
theorem p13706 : (c1378 a b) = (c3111 a b) := tc_sym (p13705 a b)
theorem p13707 : (c3111 a b) = (c1378 a b) := tc_sym (p13706 a b)
theorem p13708 : (c593 a b) = (c682 a b) := tc_sym (p13703 a b)
theorem p13709 : (c593 a b) * TCGen.eval a b TCGen.a = (c620 a b) := tc_cong a b (p13708 a b) (p2047 a b) rfl
theorem p13710 : (c620 a b) * TCGen.eval a b TCGen.A = (c593 a b) := tc_inv a b (p13709 a b)
theorem p13711 : (c593 a b) = (c682 a b) := tc_sym (p13703 a b)
theorem p13712 : (c592 a b) = (c754 a b) := tc_col a b (p13711 a b) (p1756 a b) (p2227 a b)
theorem p13713 : (c754 a b) = (c592 a b) := tc_sym (p13712 a b)
theorem p13714 : (c593 a b) = (c682 a b) := tc_sym (p13703 a b)
theorem p13715 : (c594 a b) = (c2003 a b) := tc_col a b (p13714 a b) (p1757 a b) (p6274 a b)
theorem p13716 : (c2003 a b) = (c594 a b) := tc_sym (p13715 a b)
theorem p13717 : (c1378 a b) = (c3111 a b) := tc_sym (p13707 a b)
theorem p13718 : (c1378 a b) * TCGen.eval a b TCGen.a = (c1246 a b) := tc_cong a b (p13717 a b) (p10160 a b) rfl
theorem p13719 : (c1246 a b) * TCGen.eval a b TCGen.A = (c1378 a b) := tc_inv a b (p13718 a b)
theorem p13720 : (c1378 a b) = (c3111 a b) := tc_sym (p13707 a b)
theorem p13721 : (c1377 a b) = (c3110 a b) := tc_col a b (p13720 a b) (p4126 a b) (p10159 a b)
theorem p13722 : (c3110 a b) = (c1377 a b) := tc_sym (p13721 a b)
theorem p13723 : (c1378 a b) = (c3111 a b) := tc_sym (p13707 a b)
theorem p13724 : (c3293 a b) = (c3185 a b) := tc_col a b (p13723 a b) (p10676 a b) (p10367 a b)
theorem p13725 : (c3185 a b) = (c3293 a b) := tc_sym (p13724 a b)
theorem p13726 : (c3293 a b) = (c3185 a b) := tc_sym (p13725 a b)
theorem p13727 : (c592 a b) = (c754 a b) := tc_sym (p13713 a b)
theorem p13728 : (c621 a b) = (c753 a b) := tc_col a b (p13727 a b) (p1878 a b) (p2225 a b)
theorem p13729 : (c753 a b) = (c621 a b) := tc_sym (p13728 a b)
theorem p13730 : (c594 a b) = (c2003 a b) := tc_sym (p13716 a b)
theorem p13731 : (c595 a b) = (c2036 a b) := tc_col a b (p13730 a b) (p1759 a b) (p6452 a b)
theorem p13732 : (c2036 a b) = (c595 a b) := tc_sym (p13731 a b)
theorem p13733 : (c594 a b) = (c2003 a b) := tc_sym (p13716 a b)
theorem p13734 : (c2405 a b) = (c2002 a b) := tc_col a b (p13733 a b) (p7896 a b) (p6272 a b)
theorem p13735 : (c2002 a b) = (c2405 a b) := tc_sym (p13734 a b)
theorem p13736 : (c2405 a b) = (c2002 a b) := tc_sym (p13735 a b)
theorem p13737 : (c1377 a b) = (c3110 a b) := tc_sym (p13722 a b)
theorem p13738 : (c1376 a b) = (c3109 a b) := tc_col a b (p13737 a b) (p4124 a b) (p10157 a b)
theorem p13739 : (c3109 a b) = (c1376 a b) := tc_sym (p13738 a b)
theorem p13740 : (c3185 a b) = (c3293 a b) := tc_sym (p13726 a b)
theorem p13741 : (c3185 a b) * TCGen.eval a b TCGen.a = (c3294 a b) := tc_cong a b (p13740 a b) (p10678 a b) rfl
theorem p13742 : (c3294 a b) * TCGen.eval a b TCGen.A = (c3185 a b) := tc_inv a b (p13741 a b)
theorem p13743 : (c3185 a b) = (c3293 a b) := tc_sym (p13726 a b)
theorem p13744 : (c3185 a b) * TCGen.eval a b TCGen.b = (c1378 a b) := tc_cong a b (p13743 a b) (p10677 a b) rfl
theorem p13745 : (c1378 a b) * TCGen.eval a b TCGen.B = (c3185 a b) := tc_inv a b (p13744 a b)
theorem p13746 : (c621 a b) = (c753 a b) := tc_sym (p13729 a b)
theorem p13747 : (c622 a b) = (c752 a b) := tc_col a b (p13746 a b) (p1880 a b) (p2223 a b)
theorem p13748 : (c752 a b) = (c622 a b) := tc_sym (p13747 a b)
theorem p13749 : (c595 a b) = (c2036 a b) := tc_sym (p13732 a b)
theorem p13750 : (c2115 a b) = (c2037 a b) := tc_col a b (p13749 a b) (p6676 a b) (p6454 a b)
theorem p13751 : (c2037 a b) = (c2115 a b) := tc_sym (p13750 a b)
theorem p13752 : (c2115 a b) = (c2037 a b) := tc_sym (p13751 a b)
theorem p13753 : (c2002 a b) = (c2405 a b) := tc_sym (p13736 a b)
theorem p13754 : (c2002 a b) * TCGen.eval a b TCGen.a = (c594 a b) := tc_cong a b (p13753 a b) (p7895 a b) rfl
theorem p13755 : (c594 a b) * TCGen.eval a b TCGen.A = (c2002 a b) := tc_inv a b (p13754 a b)
theorem p13756 : (c2002 a b) = (c2405 a b) := tc_sym (p13736 a b)
theorem p13757 : (c2007 a b) = (c2404 a b) := tc_col a b (p13756 a b) (p6334 a b) (p7894 a b)
theorem p13758 : (c2404 a b) = (c2007 a b) := tc_sym (p13757 a b)
theorem p13759 : (c1376 a b) = (c3109 a b) := tc_sym (p13739 a b)
theorem p13760 : (c3025 a b) = (c2603 a b) := tc_col a b (p13759 a b) (p9931 a b) (p10155 a b)
theorem p13761 : (c2603 a b) = (c3025 a b) := tc_sym (p13760 a b)
theorem p13762 : (c3025 a b) = (c2603 a b) := tc_sym (p13761 a b)
theorem p13763 : (c622 a b) = (c752 a b) := tc_sym (p13748 a b)
theorem p13764 : (c622 a b) * TCGen.eval a b TCGen.A = (c640 a b) := tc_cong a b (p13763 a b) (p2221 a b) rfl
theorem p13765 : (c640 a b) * TCGen.eval a b TCGen.a = (c622 a b) := tc_inv a b (p13764 a b)
theorem p13766 : (c622 a b) = (c752 a b) := tc_sym (p13748 a b)
theorem p13767 : (c622 a b) * TCGen.eval a b TCGen.b = (c799 a b) := tc_cong a b (p13766 a b) (p2345 a b) rfl
theorem p13768 : (c799 a b) * TCGen.eval a b TCGen.B = (c622 a b) := tc_inv a b (p13767 a b)
theorem p13769 : (c2037 a b) = (c2115 a b) := tc_sym (p13752 a b)
theorem p13770 : (c2038 a b) = (c2130 a b) := tc_col a b (p13769 a b) (p6456 a b) (p6709 a b)
theorem p13771 : (c2130 a b) = (c2038 a b) := tc_sym (p13770 a b)
theorem p13772 : (c2037 a b) = (c2115 a b) := tc_sym (p13752 a b)
theorem p13773 : (c2037 a b) * TCGen.eval a b TCGen.A = (c2065 a b) := tc_cong a b (p13772 a b) (p6674 a b) rfl
theorem p13774 : (c2065 a b) * TCGen.eval a b TCGen.a = (c2037 a b) := tc_inv a b (p13773 a b)
theorem p13775 : (c2037 a b) = (c2115 a b) := tc_sym (p13752 a b)
theorem p13776 : (c2037 a b) * TCGen.eval a b TCGen.B = (c595 a b) := tc_cong a b (p13775 a b) (p6675 a b) rfl
theorem p13777 : (c595 a b) * TCGen.eval a b TCGen.b = (c2037 a b) := tc_inv a b (p13776 a b)
theorem p13778 : (c2007 a b) = (c2404 a b) := tc_sym (p13758 a b)
theorem p13779 : (c2008 a b) = (c2403 a b) := tc_col a b (p13778 a b) (p6336 a b) (p7892 a b)
theorem p13780 : (c2403 a b) = (c2008 a b) := tc_sym (p13779 a b)
theorem p13781 : (c2603 a b) = (c3025 a b) := tc_sym (p13762 a b)
theorem p13782 : (c2603 a b) * TCGen.eval a b TCGen.a = (c1376 a b) := tc_cong a b (p13781 a b) (p9932 a b) rfl
theorem p13783 : (c1376 a b) * TCGen.eval a b TCGen.A = (c2603 a b) := tc_inv a b (p13782 a b)
theorem p13784 : (c2603 a b) = (c3025 a b) := tc_sym (p13762 a b)
theorem p13785 : (c2602 a b) = (c3074 a b) := tc_col a b (p13784 a b) (p8578 a b) (p10059 a b)
theorem p13786 : (c3074 a b) = (c2602 a b) := tc_sym (p13785 a b)
theorem p13787 : (c2603 a b) = (c3025 a b) := tc_sym (p13762 a b)
theorem p13788 : (c2604 a b) = (c3061 a b) := tc_col a b (p13787 a b) (p8579 a b) (p10025 a b)
theorem p13789 : (c3061 a b) = (c2604 a b) := tc_sym (p13788 a b)
theorem p13790 : (c2603 a b) = (c3025 a b) := tc_sym (p13762 a b)
theorem p13791 : (c2603 a b) * TCGen.eval a b TCGen.B = (c3224 a b) := tc_cong a b (p13790 a b) (p10504 a b) rfl
theorem p13792 : (c3224 a b) * TCGen.eval a b TCGen.b = (c2603 a b) := tc_inv a b (p13791 a b)
theorem p13793 : (c2038 a b) = (c2130 a b) := tc_sym (p13771 a b)
theorem p13794 : (c2038 a b) * TCGen.eval a b TCGen.b = (c2131 a b) := tc_cong a b (p13793 a b) (p6711 a b) rfl
theorem p13795 : (c2131 a b) * TCGen.eval a b TCGen.B = (c2038 a b) := tc_inv a b (p13794 a b)
theorem p13796 : (c2008 a b) = (c2403 a b) := tc_sym (p13780 a b)
theorem p13797 : (c2008 a b) * TCGen.eval a b TCGen.A = (c937 a b) := tc_cong a b (p13796 a b) (p7890 a b) rfl
theorem p13798 : (c937 a b) * TCGen.eval a b TCGen.a = (c2008 a b) := tc_inv a b (p13797 a b)
theorem p13799 : (c2602 a b) = (c3074 a b) := tc_sym (p13786 a b)
theorem p13800 : (c2615 a b) = (c3073 a b) := tc_col a b (p13799 a b) (p8617 a b) (p10057 a b)
theorem p13801 : (c3073 a b) = (c2615 a b) := tc_sym (p13800 a b)
theorem p13802 : (c2604 a b) = (c3061 a b) := tc_sym (p13789 a b)
theorem p13803 : (c2604 a b) * TCGen.eval a b TCGen.A = (c3060 a b) := tc_cong a b (p13802 a b) (p10023 a b) rfl
theorem p13804 : (c3060 a b) * TCGen.eval a b TCGen.a = (c2604 a b) := tc_inv a b (p13803 a b)
theorem p13805 : (c2615 a b) = (c3073 a b) := tc_sym (p13801 a b)
theorem p13806 : (c2616 a b) = (c3072 a b) := tc_col a b (p13805 a b) (p8619 a b) (p10055 a b)
theorem p13807 : (c3072 a b) = (c2616 a b) := tc_sym (p13806 a b)
theorem p13808 : (c2616 a b) = (c3072 a b) := tc_sym (p13807 a b)
theorem p13809 : (c2616 a b) * TCGen.eval a b TCGen.A = (c380 a b) := tc_cong a b (p13808 a b) (p10053 a b) rfl
theorem p13810 : (c380 a b) * TCGen.eval a b TCGen.a = (c2616 a b) := tc_inv a b (p13809 a b)
theorem p13811 : (c3578 a b) * TCGen.eval a b TCGen.A = (c4054 a b) := rfl
theorem p13812 : (c4054 a b) * TCGen.eval a b TCGen.a = (c3578 a b) := tc_inv a b (p13811 a b)
theorem p13813 : (c4054 a b) * TCGen.eval a b TCGen.a = (c3586 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p5274 a b)) (p11545 a b)) (p13527 a b)) (p13526 a b)) (p11547 a b)) (p13811 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p5274 a b)) (p11381 a b)) (p11383 a b)) (p11384 a b)) (p11567 a b)) rfl
theorem p13814 : (c3578 a b) = (c3586 a b) := tc_col a b rfl (p13812 a b) (p13813 a b)
theorem p13815 : (c3586 a b) = (c3578 a b) := tc_sym (p13814 a b)
theorem p13816 : (c3578 a b) = (c3586 a b) := tc_sym (p13815 a b)
theorem p13817 : (c3579 a b) = (c3509 a b) := tc_col a b (p13816 a b) (p11549 a b) (p11568 a b)
theorem p13818 : (c3509 a b) = (c3579 a b) := tc_sym (p13817 a b)
theorem p13819 : (c3579 a b) = (c3509 a b) := tc_sym (p13818 a b)
theorem p13820 : (c3509 a b) = (c3579 a b) := tc_sym (p13819 a b)
theorem p13821 : (c3511 a b) = (c3580 a b) := tc_col a b (p13820 a b) (p11385 a b) (p11551 a b)
theorem p13822 : (c3580 a b) = (c3511 a b) := tc_sym (p13821 a b)
theorem p13823 : (c3509 a b) = (c3579 a b) := tc_sym (p13819 a b)
theorem p13824 : (c3509 a b) * TCGen.eval a b TCGen.B = (c3578 a b) := tc_cong a b (p13823 a b) (p11550 a b) rfl
theorem p13825 : (c3578 a b) * TCGen.eval a b TCGen.b = (c3509 a b) := tc_inv a b (p13824 a b)
theorem p13826 : (c3511 a b) = (c3580 a b) := tc_sym (p13822 a b)
theorem p13827 : (c3589 a b) = (c3581 a b) := tc_col a b (p13826 a b) (p11576 a b) (p11553 a b)
theorem p13828 : (c3581 a b) = (c3589 a b) := tc_sym (p13827 a b)
theorem p13829 : (c3589 a b) = (c3581 a b) := tc_sym (p13828 a b)
theorem p13830 : (c3581 a b) = (c3589 a b) := tc_sym (p13829 a b)
theorem p13831 : (c3581 a b) * TCGen.eval a b TCGen.B = (c3511 a b) := tc_cong a b (p13830 a b) (p11577 a b) rfl
theorem p13832 : (c3511 a b) * TCGen.eval a b TCGen.b = (c3581 a b) := tc_inv a b (p13831 a b)
theorem p13833 : (c3578 a b) * TCGen.eval a b TCGen.a = (c4055 a b) := rfl
theorem p13834 : (c4055 a b) * TCGen.eval a b TCGen.A = (c3578 a b) := tc_inv a b (p13833 a b)
theorem p13835 : (c4055 a b) * TCGen.eval a b TCGen.b = (c4056 a b) := rfl
theorem p13837 : (c4056 a b) * TCGen.eval a b TCGen.b = (c4057 a b) := rfl
theorem p13838 : (c4057 a b) * TCGen.eval a b TCGen.B = (c4056 a b) := tc_inv a b (p13837 a b)
theorem p13839 : (c4057 a b) * TCGen.eval a b TCGen.a = (c3631 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p5274 a b)) (p11545 a b)) (p11547 a b)) (p13833 a b)) (p13835 a b)) (p13837 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p8278 a b)) (p196 a b)) (p11345 a b)) (p11525 a b)) (p11786 a b)) rfl
theorem p13840 : (c3631 a b) * TCGen.eval a b TCGen.A = (c4057 a b) := tc_inv a b (p13839 a b)
theorem p13841 : (c4055 a b) * TCGen.eval a b TCGen.B = (c4058 a b) := rfl
theorem p13842 : (c4058 a b) * TCGen.eval a b TCGen.b = (c4055 a b) := tc_inv a b (p13841 a b)
theorem p13843 : (c4058 a b) * TCGen.eval a b TCGen.B = (c4059 a b) := rfl
theorem p13844 : (c4059 a b) * TCGen.eval a b TCGen.b = (c4058 a b) := tc_inv a b (p13843 a b)
theorem p13845 : (c4059 a b) * TCGen.eval a b TCGen.a = (c3641 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p5274 a b)) (p11381 a b)) (p13824 a b)) (p13833 a b)) (p13841 a b)) (p13843 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p389 a b)) (p193 a b)) (p11345 a b)) (p11472 a b)) (p11811 a b)) rfl
theorem p13846 : (c3641 a b) * TCGen.eval a b TCGen.A = (c4059 a b) := tc_inv a b (p13845 a b)
theorem p13847 : (c3637 a b) * TCGen.eval a b TCGen.a = (c4060 a b) := rfl
theorem p13848 : (c4060 a b) * TCGen.eval a b TCGen.A = (c3637 a b) := tc_inv a b (p13847 a b)
theorem p13849 : (c4060 a b) * TCGen.eval a b TCGen.a = (c4061 a b) := rfl
theorem p13850 : (c4061 a b) * TCGen.eval a b TCGen.A = (c4060 a b) := tc_inv a b (p13849 a b)
theorem p13851 : (c4061 a b) * TCGen.eval a b TCGen.B = (c4062 a b) := rfl
theorem p13852 : (c4062 a b) * TCGen.eval a b TCGen.b = (c4061 a b) := tc_inv a b (p13851 a b)
theorem p13853 : (c4062 a b) * TCGen.eval a b TCGen.a = (c1316 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p5274 a b)) (p13458 a b)) (p4899 a b)) (p11446 a b)) (p11799 a b)) (p13847 a b)) (p13849 a b)) (p13851 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p389 a b)) (p192 a b)) (p190 a b)) (p373 a b)) (p673 a b)) (p3556 a b)) (p3928 a b)) rfl
theorem p13854 : (c1316 a b) * TCGen.eval a b TCGen.A = (c4062 a b) := tc_inv a b (p13853 a b)
theorem p13855 : (c1901 a b) * TCGen.eval a b TCGen.b = (c4063 a b) := rfl
theorem p13856 : (c4063 a b) * TCGen.eval a b TCGen.B = (c1901 a b) := tc_inv a b (p13855 a b)
theorem p13857 : (c4063 a b) * TCGen.eval a b TCGen.A = (c4064 a b) := rfl
theorem p13858 : (c4064 a b) * TCGen.eval a b TCGen.a = (c4063 a b) := tc_inv a b (p13857 a b)
theorem p13859 : (c4063 a b) * TCGen.eval a b TCGen.a = (c3621 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p5274 a b)) (p13458 a b)) (p13478 a b)) (p5564 a b)) (p5563 a b)) (p13506 a b)) (p13855 a b)) (p13857 a b)) (p13858 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p5274 a b)) (p11381 a b)) (p11383 a b)) (p13529 a b)) (p13530 a b)) (p11762 a b)) rfl
theorem p13860 : (c3621 a b) * TCGen.eval a b TCGen.A = (c4063 a b) := tc_inv a b (p13859 a b)
theorem p13861 : (c3675 a b) * TCGen.eval a b TCGen.a = (c4065 a b) := rfl
theorem p13863 : (c4065 a b) * TCGen.eval a b TCGen.a = (c4066 a b) := rfl
theorem p13864 : (c4066 a b) * TCGen.eval a b TCGen.A = (c4065 a b) := tc_inv a b (p13863 a b)
theorem p13865 : (c4066 a b) * TCGen.eval a b TCGen.b = (c4067 a b) := rfl
theorem p13866 : (c4067 a b) * TCGen.eval a b TCGen.B = (c4066 a b) := tc_inv a b (p13865 a b)
theorem p13867 : (c4067 a b) * TCGen.eval a b TCGen.b = (c4068 a b) := rfl
theorem p13868 : (c4068 a b) * TCGen.eval a b TCGen.B = (c4067 a b) := tc_inv a b (p13867 a b)
theorem p13869 : (c4068 a b) * TCGen.eval a b TCGen.a = (c4069 a b) := rfl
theorem p13870 : (c4069 a b) * TCGen.eval a b TCGen.A = (c4068 a b) := tc_inv a b (p13869 a b)
theorem p13871 : (c4069 a b) * TCGen.eval a b TCGen.a = (c3669 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p5274 a b)) (p13458 a b)) (p13478 a b)) (p13474 a b)) (p13861 a b)) (p13863 a b)) (p13865 a b)) (p13867 a b)) (p13869 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p8278 a b)) (p196 a b)) (p11345 a b)) (p3566 a b)) (p11851 a b)) (p12192 a b)) rfl
theorem p13872 : (c3669 a b) * TCGen.eval a b TCGen.A = (c4069 a b) := tc_inv a b (p13871 a b)
theorem p13873 : (c1689 a b) * TCGen.eval a b TCGen.B = (c3716 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p5274 a b)) (p13458 a b)) (p4898 a b)) (p4896 a b)) (p4895 a b)) (p13509 a b)) (p5222 a b)) (p5389 a b)) (p5388 a b)) (p5224 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p5274 a b)) (p11545 a b)) (p13527 a b)) (p12307 a b)) (p12306 a b)) rfl
theorem p13874 : (c3716 a b) * TCGen.eval a b TCGen.b = (c1689 a b) := tc_inv a b (p13873 a b)
theorem p13875 : (c1792 a b) * TCGen.eval a b TCGen.a = (c4070 a b) := rfl
theorem p13876 : (c4070 a b) * TCGen.eval a b TCGen.A = (c1792 a b) := tc_inv a b (p13875 a b)
theorem p13877 : (c4070 a b) * TCGen.eval a b TCGen.a = (c4071 a b) := rfl
theorem p13879 : (c4071 a b) * TCGen.eval a b TCGen.B = (c4072 a b) := rfl
theorem p13881 : (c4072 a b) * TCGen.eval a b TCGen.B = (c4073 a b) := rfl
theorem p13882 : (c4073 a b) * TCGen.eval a b TCGen.b = (c4072 a b) := tc_inv a b (p13881 a b)
theorem p13883 : (c4073 a b) * TCGen.eval a b TCGen.a = (c4074 a b) := rfl
theorem p13884 : (c4074 a b) * TCGen.eval a b TCGen.A = (c4073 a b) := tc_inv a b (p13883 a b)
theorem p13885 : (c4074 a b) * TCGen.eval a b TCGen.a = (c1432 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p5274 a b)) (p13458 a b)) (p4898 a b)) (p13521 a b)) (p13875 a b)) (p13877 a b)) (p13879 a b)) (p13881 a b)) (p13883 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p389 a b)) (p193 a b)) (p11345 a b)) (p3566 a b)) (p3564 a b)) (p11869 a b)) rfl
theorem p13886 : (c1432 a b) * TCGen.eval a b TCGen.A = (c4074 a b) := tc_inv a b (p13885 a b)
theorem p13887 : (c3823 a b) * TCGen.eval a b TCGen.B = (c4075 a b) := rfl
theorem p13889 : (c4075 a b) * TCGen.eval a b TCGen.a = (c4076 a b) := rfl
theorem p13891 : (c4076 a b) * TCGen.eval a b TCGen.b = (c4077 a b) := rfl
theorem p13892 : (c4077 a b) * TCGen.eval a b TCGen.B = (c4076 a b) := tc_inv a b (p13891 a b)
theorem p13893 : (c4077 a b) * TCGen.eval a b TCGen.a = (c4078 a b) := rfl
theorem p13894 : (c4078 a b) * TCGen.eval a b TCGen.A = (c4077 a b) := tc_inv a b (p13893 a b)
theorem p13895 : (c4078 a b) * TCGen.eval a b TCGen.B = (c4079 a b) := rfl
theorem p13896 : (c4079 a b) * TCGen.eval a b TCGen.b = (c4078 a b) := tc_inv a b (p13895 a b)
theorem p13897 : (c4079 a b) * TCGen.eval a b TCGen.a = (c4080 a b) := rfl
theorem p13898 : (c4080 a b) * TCGen.eval a b TCGen.A = (c4079 a b) := tc_inv a b (p13897 a b)
theorem p13899 : (c4080 a b) * TCGen.eval a b TCGen.b = (c4081 a b) := rfl
theorem p13900 : (c4081 a b) * TCGen.eval a b TCGen.B = (c4080 a b) := tc_inv a b (p13899 a b)
theorem p13901 : (c4081 a b) * TCGen.eval a b TCGen.a = (c1253 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p5274 a b)) (p11545 a b)) (p12628 a b)) (p13887 a b)) (p13889 a b)) (p13891 a b)) (p13893 a b)) (p13895 a b)) (p13897 a b)) (p13899 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p389 a b)) (p192 a b)) (p400 a b)) (p3747 a b)) (p3745 a b)) rfl
theorem p13902 : (c1253 a b) * TCGen.eval a b TCGen.A = (c4081 a b) := tc_inv a b (p13901 a b)
theorem p13903 : (c1689 a b) * TCGen.eval a b TCGen.a = (c4082 a b) := rfl
theorem p13904 : (c4082 a b) * TCGen.eval a b TCGen.A = (c1689 a b) := tc_inv a b (p13903 a b)
theorem p13905 : (c4082 a b) * TCGen.eval a b TCGen.b = (c4083 a b) := rfl
theorem p13906 : (c4083 a b) * TCGen.eval a b TCGen.B = (c4082 a b) := tc_inv a b (p13905 a b)
theorem p13907 : (c4083 a b) * TCGen.eval a b TCGen.A = (c4084 a b) := rfl
theorem p13908 : (c4084 a b) * TCGen.eval a b TCGen.a = (c4083 a b) := tc_inv a b (p13907 a b)
theorem p13909 : (c4084 a b) * TCGen.eval a b TCGen.b = (c4085 a b) := rfl
theorem p13910 : (c4085 a b) * TCGen.eval a b TCGen.B = (c4084 a b) := tc_inv a b (p13909 a b)
theorem p13911 : (c4085 a b) * TCGen.eval a b TCGen.a = (c4086 a b) := rfl
theorem p13912 : (c4086 a b) * TCGen.eval a b TCGen.A = (c4085 a b) := tc_inv a b (p13911 a b)
theorem p13913 : (c4086 a b) * TCGen.eval a b TCGen.b = (c3810 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p5274 a b)) (p11545 a b)) (p13527 a b)) (p13874 a b)) (p13903 a b)) (p13905 a b)) (p13907 a b)) (p13909 a b)) (p13911 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p8278 a b)) (p197 a b)) (p7223 a b)) (p12257 a b)) (p12328 a b)) (p12553 a b)) rfl
theorem p13914 : (c3810 a b) * TCGen.eval a b TCGen.B = (c4086 a b) := tc_inv a b (p13913 a b)
theorem p13915 : (c3716 a b) * TCGen.eval a b TCGen.B = (c4087 a b) := rfl
theorem p13917 : (c4087 a b) * TCGen.eval a b TCGen.a = (c4088 a b) := rfl
theorem p13919 : (c4088 a b) * TCGen.eval a b TCGen.b = (c4089 a b) := rfl
theorem p13921 : (c4089 a b) * TCGen.eval a b TCGen.A = (c4090 a b) := rfl
theorem p13923 : (c4090 a b) * TCGen.eval a b TCGen.B = (c4091 a b) := rfl
theorem p13924 : (c4091 a b) * TCGen.eval a b TCGen.b = (c4090 a b) := tc_inv a b (p13923 a b)
theorem p13925 : (c4091 a b) * TCGen.eval a b TCGen.a = (c3976 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p5274 a b)) (p11545 a b)) (p13527 a b)) (p13915 a b)) (p13917 a b)) (p13919 a b)) (p13921 a b)) (p13923 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p389 a b)) (p11321 a b)) (p663 a b)) (p3719 a b)) (p3717 a b)) (p13127 a b)) (p13135 a b)) rfl
theorem p13926 : (c3976 a b) * TCGen.eval a b TCGen.A = (c4091 a b) := tc_inv a b (p13925 a b)
theorem p13927 : (c4075 a b) * TCGen.eval a b TCGen.B = (c3682 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p5274 a b)) (p11381 a b)) (p13824 a b)) (p11548 a b)) (p12628 a b)) (p13887 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c91 a b)) (p389 a b)) (p193 a b)) (p195 a b)) (p11367 a b)) (p8286 a b)) (p8288 a b)) (p12574 a b)) (p12225 a b)) (p12223 a b)) rfl
theorem p13929 : (c2557 a b) * TCGen.eval a b TCGen.A = (c4092 a b) := rfl
theorem p13930 : (c4092 a b) * TCGen.eval a b TCGen.a = (c2557 a b) := tc_inv a b (p13929 a b)
theorem p13931 : (c4092 a b) * TCGen.eval a b TCGen.a = (c2551 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p1337 a b)) (p1393 a b)) (p1395 a b)) (p1396 a b)) (p8380 a b)) (p13929 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p1337 a b)) (p8306 a b)) (p12330 a b)) (p12331 a b)) (p8364 a b)) rfl
theorem p13932 : (c2557 a b) = (c2551 a b) := tc_col a b rfl (p13930 a b) (p13931 a b)
theorem p13933 : (c2551 a b) = (c2557 a b) := tc_sym (p13932 a b)
theorem p13934 : (c2557 a b) = (c2551 a b) := tc_sym (p13933 a b)
theorem p13935 : (c2551 a b) = (c2557 a b) := tc_sym (p13934 a b)
theorem p13936 : (c2551 a b) * TCGen.eval a b TCGen.A = (c4092 a b) := tc_cong a b (p13935 a b) (p13929 a b) rfl
theorem p13937 : (c4092 a b) * TCGen.eval a b TCGen.a = (c2551 a b) := tc_inv a b (p13936 a b)
theorem p13938 : (c2551 a b) = (c2557 a b) := tc_sym (p13934 a b)
theorem p13939 : (c2526 a b) = (c3804 a b) := tc_col a b (p13938 a b) (p8365 a b) (p12537 a b)
theorem p13940 : (c3804 a b) = (c2526 a b) := tc_sym (p13939 a b)
theorem p13941 : (c2551 a b) = (c2557 a b) := tc_sym (p13934 a b)
theorem p13942 : (c2552 a b) = (c497 a b) := tc_col a b (p13941 a b) (p8366 a b) (p8381 a b)
theorem p13943 : (c497 a b) = (c2552 a b) := tc_sym (p13942 a b)
theorem p13944 : (c2552 a b) = (c497 a b) := tc_sym (p13943 a b)
theorem p13945 : (c2526 a b) = (c3804 a b) := tc_sym (p13940 a b)
theorem p13946 : (c2527 a b) = (c3805 a b) := tc_col a b (p13945 a b) (p8308 a b) (p12539 a b)
theorem p13947 : (c3805 a b) = (c2527 a b) := tc_sym (p13946 a b)
theorem p13948 : (c497 a b) = (c2552 a b) := tc_sym (p13944 a b)
theorem p13949 : (c499 a b) = (c2553 a b) := tc_col a b (p13948 a b) (p1397 a b) (p8368 a b)
theorem p13950 : (c2553 a b) = (c499 a b) := tc_sym (p13949 a b)
theorem p13951 : (c497 a b) = (c2552 a b) := tc_sym (p13944 a b)
theorem p13952 : (c497 a b) * TCGen.eval a b TCGen.b = (c2551 a b) := tc_cong a b (p13951 a b) (p8367 a b) rfl
theorem p13953 : (c2551 a b) * TCGen.eval a b TCGen.B = (c497 a b) := tc_inv a b (p13952 a b)
theorem p13954 : (c2527 a b) = (c3805 a b) := tc_sym (p13947 a b)
theorem p13955 : (c2528 a b) = (c3806 a b) := tc_col a b (p13954 a b) (p8310 a b) (p12541 a b)
theorem p13956 : (c3806 a b) = (c2528 a b) := tc_sym (p13955 a b)
theorem p13957 : (c499 a b) = (c2553 a b) := tc_sym (p13950 a b)
theorem p13958 : (c2556 a b) = (c2554 a b) := tc_col a b (p13957 a b) (p8377 a b) (p8370 a b)
theorem p13959 : (c2554 a b) = (c2556 a b) := tc_sym (p13958 a b)
theorem p13960 : (c2556 a b) = (c2554 a b) := tc_sym (p13959 a b)
theorem p13961 : (c2528 a b) = (c3806 a b) := tc_sym (p13956 a b)
theorem p13962 : (c2528 a b) * TCGen.eval a b TCGen.b = (c3736 a b) := tc_cong a b (p13961 a b) (p12543 a b) rfl
theorem p13963 : (c3736 a b) * TCGen.eval a b TCGen.B = (c2528 a b) := tc_inv a b (p13962 a b)
theorem p13964 : (c2554 a b) = (c2556 a b) := tc_sym (p13960 a b)
theorem p13965 : (c2554 a b) * TCGen.eval a b TCGen.b = (c499 a b) := tc_cong a b (p13964 a b) (p8378 a b) rfl
theorem p13966 : (c499 a b) * TCGen.eval a b TCGen.B = (c2554 a b) := tc_inv a b (p13965 a b)
theorem p13967 : (c2551 a b) * TCGen.eval a b TCGen.a = (c4093 a b) := rfl
theorem p13968 : (c4093 a b) * TCGen.eval a b TCGen.A = (c2551 a b) := tc_inv a b (p13967 a b)
theorem p13969 : (c4093 a b) * TCGen.eval a b TCGen.b = (c4094 a b) := rfl
theorem p13970 : (c4094 a b) * TCGen.eval a b TCGen.B = (c4093 a b) := tc_inv a b (p13969 a b)
theorem p13971 : (c4094 a b) * TCGen.eval a b TCGen.b = (c4095 a b) := rfl
theorem p13972 : (c4095 a b) * TCGen.eval a b TCGen.B = (c4094 a b) := tc_inv a b (p13971 a b)
theorem p13973 : (c4095 a b) * TCGen.eval a b TCGen.a = (c2466 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p1337 a b)) (p1393 a b)) (p13952 a b)) (p13967 a b)) (p13969 a b)) (p13971 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p245 a b)) (p204 a b)) (p1413 a b)) (p12020 a b)) (p12022 a b)) rfl
theorem p13974 : (c2466 a b) * TCGen.eval a b TCGen.A = (c4095 a b) := tc_inv a b (p13973 a b)
theorem p13975 : (c4093 a b) * TCGen.eval a b TCGen.B = (c4096 a b) := rfl
theorem p13976 : (c4096 a b) * TCGen.eval a b TCGen.b = (c4093 a b) := tc_inv a b (p13975 a b)
theorem p13977 : (c4096 a b) * TCGen.eval a b TCGen.B = (c4095 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p1337 a b)) (p8306 a b)) (p8364 a b)) (p13967 a b)) (p13975 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p8271 a b)) (p201 a b)) (p1413 a b)) (p7591 a b)) (p8253 a b)) (p13974 a b)) rfl
theorem p13978 : (c4095 a b) * TCGen.eval a b TCGen.b = (c4096 a b) := tc_inv a b (p13977 a b)
theorem p13979 : (c2540 a b) * TCGen.eval a b TCGen.a = (c4097 a b) := rfl
theorem p13980 : (c4097 a b) * TCGen.eval a b TCGen.A = (c2540 a b) := tc_inv a b (p13979 a b)
theorem p13981 : (c4097 a b) * TCGen.eval a b TCGen.a = (c4098 a b) := rfl
theorem p13982 : (c4098 a b) * TCGen.eval a b TCGen.A = (c4097 a b) := tc_inv a b (p13981 a b)
theorem p13983 : (c4098 a b) * TCGen.eval a b TCGen.B = (c4099 a b) := rfl
theorem p13984 : (c4099 a b) * TCGen.eval a b TCGen.b = (c4098 a b) := tc_inv a b (p13983 a b)
theorem p13985 : (c4099 a b) * TCGen.eval a b TCGen.a = (c3826 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p1337 a b)) (p13570 a b)) (p1102 a b)) (p8285 a b)) (p8338 a b)) (p13979 a b)) (p13981 a b)) (p13983 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p8271 a b)) (p200 a b)) (p198 a b)) (p11367 a b)) (p8286 a b)) (p11989 a b)) (p12644 a b)) rfl
theorem p13987 : (c1152 a b) * TCGen.eval a b TCGen.A = (c4100 a b) := rfl
theorem p13988 : (c4100 a b) * TCGen.eval a b TCGen.a = (c1152 a b) := tc_inv a b (p13987 a b)
theorem p13989 : (c1152 a b) * TCGen.eval a b TCGen.a = (c3838 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p1337 a b)) (p13570 a b)) (p1101 a b)) (p1099 a b)) (p1098 a b)) (p13609 a b)) (p5677 a b)) (p13987 a b)) (p13988 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p1337 a b)) (p8306 a b)) (p12330 a b)) (p13632 a b)) (p13633 a b)) (p12674 a b)) rfl
theorem p13990 : (c3838 a b) * TCGen.eval a b TCGen.A = (c1152 a b) := tc_inv a b (p13989 a b)
theorem p13991 : (c1788 a b) * TCGen.eval a b TCGen.a = (c4101 a b) := rfl
theorem p13992 : (c4101 a b) * TCGen.eval a b TCGen.A = (c1788 a b) := tc_inv a b (p13991 a b)
theorem p13993 : (c4101 a b) * TCGen.eval a b TCGen.a = (c4102 a b) := rfl
theorem p13994 : (c4102 a b) * TCGen.eval a b TCGen.A = (c4101 a b) := tc_inv a b (p13993 a b)
theorem p13995 : (c4102 a b) * TCGen.eval a b TCGen.b = (c4103 a b) := rfl
theorem p13996 : (c4103 a b) * TCGen.eval a b TCGen.B = (c4102 a b) := tc_inv a b (p13995 a b)
theorem p13997 : (c4103 a b) * TCGen.eval a b TCGen.b = (c4104 a b) := rfl
theorem p13999 : (c4104 a b) * TCGen.eval a b TCGen.a = (c4105 a b) := rfl
theorem p14001 : (c4105 a b) * TCGen.eval a b TCGen.a = (c1428 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p1337 a b)) (p13570 a b)) (p1101 a b)) (p5673 a b)) (p13991 a b)) (p13993 a b)) (p13995 a b)) (p13997 a b)) (p13999 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p245 a b)) (p204 a b)) (p1413 a b)) (p12004 a b)) (p1349 a b)) (p12052 a b)) rfl
theorem p14002 : (c1428 a b) * TCGen.eval a b TCGen.A = (c4105 a b) := tc_inv a b (p14001 a b)
theorem p14003 : (c1794 a b) * TCGen.eval a b TCGen.B = (c4106 a b) := rfl
theorem p14005 : (c4106 a b) * TCGen.eval a b TCGen.A = (c4107 a b) := rfl
theorem p14006 : (c4107 a b) * TCGen.eval a b TCGen.a = (c4106 a b) := tc_inv a b (p14005 a b)
theorem p14007 : (c4106 a b) * TCGen.eval a b TCGen.a = (c4108 a b) := rfl
theorem p14008 : (c4108 a b) * TCGen.eval a b TCGen.A = (c4106 a b) := tc_inv a b (p14007 a b)
theorem p14009 : (c4108 a b) * TCGen.eval a b TCGen.B = (c498 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p1337 a b)) (p13570 a b)) (p5559 a b)) (p13532 a b)) (p13533 a b)) (p5561 a b)) (p14003 a b)) (p14005 a b)) (p14006 a b)) (p14007 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p1337 a b)) (p1393 a b)) (p1395 a b)) (p13629 a b)) (p13630 a b)) rfl
theorem p14010 : (c498 a b) * TCGen.eval a b TCGen.b = (c4108 a b) := tc_inv a b (p14009 a b)
theorem p14011 : (c3867 a b) * TCGen.eval a b TCGen.a = (c4109 a b) := rfl
theorem p14013 : (c4109 a b) * TCGen.eval a b TCGen.a = (c4110 a b) := rfl
theorem p14015 : (c4110 a b) * TCGen.eval a b TCGen.B = (c4111 a b) := rfl
theorem p14017 : (c4111 a b) * TCGen.eval a b TCGen.B = (c4112 a b) := rfl
theorem p14019 : (c4112 a b) * TCGen.eval a b TCGen.a = (c4113 a b) := rfl
theorem p14021 : (c4113 a b) * TCGen.eval a b TCGen.a = (c3861 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p1337 a b)) (p13570 a b)) (p5559 a b)) (p12792 a b)) (p14011 a b)) (p14013 a b)) (p14015 a b)) (p14017 a b)) (p14019 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p8271 a b)) (p201 a b)) (p1413 a b)) (p12004 a b)) (p12029 a b)) (p12777 a b)) rfl
theorem p14022 : (c3861 a b) * TCGen.eval a b TCGen.A = (c4113 a b) := tc_inv a b (p14021 a b)
theorem p14023 : (c2554 a b) * TCGen.eval a b TCGen.a = (c4114 a b) := rfl
theorem p14024 : (c4114 a b) * TCGen.eval a b TCGen.A = (c2554 a b) := tc_inv a b (p14023 a b)
theorem p14025 : (c4114 a b) * TCGen.eval a b TCGen.b = (c4115 a b) := rfl
theorem p14027 : (c4115 a b) * TCGen.eval a b TCGen.a = (c4116 a b) := rfl
theorem p14028 : (c4116 a b) * TCGen.eval a b TCGen.A = (c4115 a b) := tc_inv a b (p14027 a b)
theorem p14029 : (c4116 a b) * TCGen.eval a b TCGen.B = (c4117 a b) := rfl
theorem p14030 : (c4117 a b) * TCGen.eval a b TCGen.b = (c4116 a b) := tc_inv a b (p14029 a b)
theorem p14031 : (c4117 a b) * TCGen.eval a b TCGen.a = (c4118 a b) := rfl
theorem p14032 : (c4118 a b) * TCGen.eval a b TCGen.A = (c4117 a b) := tc_inv a b (p14031 a b)
theorem p14033 : (c4118 a b) * TCGen.eval a b TCGen.b = (c4119 a b) := rfl
theorem p14034 : (c4119 a b) * TCGen.eval a b TCGen.B = (c4118 a b) := tc_inv a b (p14033 a b)
theorem p14035 : (c4119 a b) * TCGen.eval a b TCGen.a = (c3696 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p1337 a b)) (p1393 a b)) (p1397 a b)) (p13966 a b)) (p14023 a b)) (p14025 a b)) (p14027 a b)) (p14029 a b)) (p14031 a b)) (p14033 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p8271 a b)) (p200 a b)) (p7223 a b)) (p12257 a b)) (p12255 a b)) rfl
theorem p14036 : (c3696 a b) * TCGen.eval a b TCGen.A = (c4119 a b) := tc_inv a b (p14035 a b)
theorem p14037 : (c4108 a b) * TCGen.eval a b TCGen.a = (c4120 a b) := rfl
theorem p14038 : (c4120 a b) * TCGen.eval a b TCGen.A = (c4108 a b) := tc_inv a b (p14037 a b)
theorem p14039 : (c4120 a b) * TCGen.eval a b TCGen.b = (c4121 a b) := rfl
theorem p14040 : (c4121 a b) * TCGen.eval a b TCGen.B = (c4120 a b) := tc_inv a b (p14039 a b)
theorem p14041 : (c4121 a b) * TCGen.eval a b TCGen.A = (c4122 a b) := rfl
theorem p14042 : (c4122 a b) * TCGen.eval a b TCGen.a = (c4121 a b) := tc_inv a b (p14041 a b)
theorem p14043 : (c4122 a b) * TCGen.eval a b TCGen.b = (c4123 a b) := rfl
theorem p14044 : (c4123 a b) * TCGen.eval a b TCGen.B = (c4122 a b) := tc_inv a b (p14043 a b)
theorem p14045 : (c4123 a b) * TCGen.eval a b TCGen.a = (c2906 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p1337 a b)) (p1393 a b)) (p1395 a b)) (p14010 a b)) (p14037 a b)) (p14039 a b)) (p14041 a b)) (p14043 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p245 a b)) (p205 a b)) (p103 a b)) (p1243 a b)) (p7378 a b)) (p1385 a b)) (p9565 a b)) rfl
theorem p14046 : (c2906 a b) * TCGen.eval a b TCGen.A = (c4123 a b) := tc_inv a b (p14045 a b)
theorem p14047 : (c498 a b) * TCGen.eval a b TCGen.B = (c4124 a b) := rfl
theorem p14048 : (c4124 a b) * TCGen.eval a b TCGen.b = (c498 a b) := tc_inv a b (p14047 a b)
theorem p14049 : (c4124 a b) * TCGen.eval a b TCGen.a = (c4125 a b) := rfl
theorem p14050 : (c4125 a b) * TCGen.eval a b TCGen.A = (c4124 a b) := tc_inv a b (p14049 a b)
theorem p14051 : (c4125 a b) * TCGen.eval a b TCGen.b = (c4126 a b) := rfl
theorem p14052 : (c4126 a b) * TCGen.eval a b TCGen.B = (c4125 a b) := tc_inv a b (p14051 a b)
theorem p14053 : (c4126 a b) * TCGen.eval a b TCGen.A = (c4127 a b) := rfl
theorem p14054 : (c4127 a b) * TCGen.eval a b TCGen.a = (c4126 a b) := tc_inv a b (p14053 a b)
theorem p14055 : (c4127 a b) * TCGen.eval a b TCGen.B = (c4128 a b) := rfl
theorem p14056 : (c4128 a b) * TCGen.eval a b TCGen.b = (c4127 a b) := tc_inv a b (p14055 a b)
theorem p14057 : (c4128 a b) * TCGen.eval a b TCGen.a = (c4129 a b) := rfl
theorem p14058 : (c4129 a b) * TCGen.eval a b TCGen.A = (c4128 a b) := tc_inv a b (p14057 a b)
theorem p14059 : (c4129 a b) * TCGen.eval a b TCGen.b = (c4130 a b) := rfl
theorem p14060 : (c4130 a b) * TCGen.eval a b TCGen.B = (c4129 a b) := tc_inv a b (p14059 a b)
theorem p14061 : (c4130 a b) * TCGen.eval a b TCGen.A = (c3682 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p1337 a b)) (p1393 a b)) (p1395 a b)) (p14047 a b)) (p14049 a b)) (p14051 a b)) (p14053 a b)) (p14055 a b)) (p14057 a b)) (p14059 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c95 a b)) (p8271 a b)) (p8260 a b)) (p8296 a b)) (p12225 a b)) (p12223 a b)) rfl
theorem p14062 : (c3682 a b) * TCGen.eval a b TCGen.a = (c4130 a b) := tc_inv a b (p14061 a b)
theorem p14063 : (c4044 a b) * TCGen.eval a b TCGen.a = (c96 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p249 a b)) (p1962 a b)) (p13387 a b)) (path_nil a b (c96 a b)) rfl
theorem p14064 : (c4044 a b) = (c226 a b) := tc_col_i a b (p14063 a b) (p581 a b) rfl
theorem p14065 : (c226 a b) = (c4044 a b) := tc_sym (p14064 a b)
theorem p14066 : (c4044 a b) = (c226 a b) := tc_sym (p14065 a b)
theorem p14067 : (c226 a b) = (c4044 a b) := tc_sym (p14066 a b)
theorem p14068 : (c612 a b) = (c657 a b) := tc_col a b (p14067 a b) (p1855 a b) (p13388 a b)
theorem p14069 : (c657 a b) = (c612 a b) := tc_sym (p14068 a b)
theorem p14070 : (c226 a b) = (c4044 a b) := tc_sym (p14066 a b)
theorem p14071 : (c610 a b) = (c4045 a b) := tc_col a b (p14070 a b) (p1858 a b) (p13389 a b)
theorem p14072 : (c4045 a b) = (c610 a b) := tc_sym (p14071 a b)
theorem p14073 : (c612 a b) = (c657 a b) := tc_sym (p14069 a b)
theorem p14074 : (c679 a b) = (c97 a b) := tc_col a b (p14073 a b) (p2034 a b) (p1963 a b)
theorem p14075 : (c97 a b) = (c679 a b) := tc_sym (p14074 a b)
theorem p14076 : (c679 a b) = (c97 a b) := tc_sym (p14075 a b)
theorem p14077 : (c612 a b) = (c657 a b) := tc_sym (p14069 a b)
theorem p14078 : (c662 a b) = (c1958 a b) := tc_col a b (p14077 a b) (p1977 a b) (p6094 a b)
theorem p14079 : (c1958 a b) = (c662 a b) := tc_sym (p14078 a b)
theorem p14080 : (c610 a b) = (c4045 a b) := tc_sym (p14072 a b)
theorem p14081 : (c734 a b) = (c4046 a b) := tc_col a b (p14080 a b) (p2169 a b) (p13391 a b)
theorem p14082 : (c4046 a b) = (c734 a b) := tc_sym (p14081 a b)
theorem p14083 : (c97 a b) = (c679 a b) := tc_sym (p14076 a b)
theorem p14084 : (c97 a b) * TCGen.eval a b TCGen.a = (c612 a b) := tc_cong a b (p14083 a b) (p2033 a b) rfl
theorem p14085 : (c612 a b) * TCGen.eval a b TCGen.A = (c97 a b) := tc_inv a b (p14084 a b)
theorem p14086 : (c97 a b) = (c679 a b) := tc_sym (p14076 a b)
theorem p14087 : (c590 a b) = (c678 a b) := tc_col a b (p14086 a b) (p1747 a b) (p2032 a b)
theorem p14088 : (c678 a b) = (c590 a b) := tc_sym (p14087 a b)
theorem p14089 : (c662 a b) = (c1958 a b) := tc_sym (p14079 a b)
theorem p14090 : (c3929 a b) = (c1802 a b) := tc_col a b (p14089 a b) (p12988 a b) (p6096 a b)
theorem p14091 : (c1802 a b) = (c3929 a b) := tc_sym (p14090 a b)
theorem p14092 : (c3929 a b) = (c1802 a b) := tc_sym (p14091 a b)
theorem p14093 : (c662 a b) = (c1958 a b) := tc_sym (p14079 a b)
theorem p14094 : (c661 a b) = (c3989 a b) := tc_col a b (p14093 a b) (p1975 a b) (p13169 a b)
theorem p14095 : (c3989 a b) = (c661 a b) := tc_sym (p14094 a b)
theorem p14096 : (c734 a b) = (c4046 a b) := tc_sym (p14082 a b)
theorem p14097 : (c734 a b) * TCGen.eval a b TCGen.a = (c609 a b) := tc_cong a b (p14096 a b) (p13393 a b) rfl
theorem p14098 : (c609 a b) * TCGen.eval a b TCGen.A = (c734 a b) := tc_inv a b (p14097 a b)
theorem p14099 : (c590 a b) = (c678 a b) := tc_sym (p14088 a b)
theorem p14100 : (c717 a b) = (c677 a b) := tc_col a b (p14099 a b) (p2130 a b) (p2030 a b)
theorem p14101 : (c677 a b) = (c717 a b) := tc_sym (p14100 a b)
theorem p14102 : (c717 a b) = (c677 a b) := tc_sym (p14101 a b)
theorem p14103 : (c1802 a b) = (c3929 a b) := tc_sym (p14092 a b)
theorem p14104 : (c1802 a b) * TCGen.eval a b TCGen.A = (c662 a b) := tc_cong a b (p14103 a b) (p12989 a b) rfl
theorem p14105 : (c662 a b) * TCGen.eval a b TCGen.a = (c1802 a b) := tc_inv a b (p14104 a b)
theorem p14106 : (c1802 a b) = (c3929 a b) := tc_sym (p14092 a b)
theorem p14107 : (c3970 a b) = (c3930 a b) := tc_col a b (p14106 a b) (p13120 a b) (p12990 a b)
theorem p14108 : (c3930 a b) = (c3970 a b) := tc_sym (p14107 a b)
theorem p14109 : (c3970 a b) = (c3930 a b) := tc_sym (p14108 a b)
theorem p14110 : (c661 a b) = (c3989 a b) := tc_sym (p14095 a b)
theorem p14111 : (c4011 a b) = (c3988 a b) := tc_col a b (p14110 a b) (p13243 a b) (p13167 a b)
theorem p14112 : (c3988 a b) = (c4011 a b) := tc_sym (p14111 a b)
theorem p14113 : (c4011 a b) = (c3988 a b) := tc_sym (p14112 a b)
theorem p14114 : (c677 a b) = (c717 a b) := tc_sym (p14102 a b)
theorem p14115 : (c677 a b) * TCGen.eval a b TCGen.a = (c590 a b) := tc_cong a b (p14114 a b) (p2129 a b) rfl
theorem p14116 : (c590 a b) * TCGen.eval a b TCGen.A = (c677 a b) := tc_inv a b (p14115 a b)
theorem p14117 : (c677 a b) = (c717 a b) := tc_sym (p14102 a b)
theorem p14118 : (c658 a b) = (c2047 a b) := tc_col a b (p14117 a b) (p6248 a b) (p6479 a b)
theorem p14119 : (c2047 a b) = (c658 a b) := tc_sym (p14118 a b)
theorem p14120 : (c677 a b) = (c717 a b) := tc_sym (p14102 a b)
theorem p14121 : (c2093 a b) = (c2034 a b) := tc_col a b (p14120 a b) (p6588 a b) (p6448 a b)
theorem p14122 : (c2034 a b) = (c2093 a b) := tc_sym (p14121 a b)
theorem p14123 : (c2093 a b) = (c2034 a b) := tc_sym (p14122 a b)
theorem p14124 : (c677 a b) = (c717 a b) := tc_sym (p14102 a b)
theorem p14125 : (c677 a b) * TCGen.eval a b TCGen.B = (c716 a b) := tc_cong a b (p14124 a b) (p2128 a b) rfl
theorem p14126 : (c716 a b) * TCGen.eval a b TCGen.b = (c677 a b) := tc_inv a b (p14125 a b)
theorem p14130 : (c3930 a b) = (c3970 a b) := tc_sym (p14109 a b)
theorem p14131 : (c3930 a b) * TCGen.eval a b TCGen.A = (c1595 a b) := tc_cong a b (p14130 a b) (p13118 a b) rfl
theorem p14132 : (c1595 a b) * TCGen.eval a b TCGen.a = (c3930 a b) := tc_inv a b (p14131 a b)
theorem p14133 : (c3930 a b) = (c3970 a b) := tc_sym (p14109 a b)
theorem p14134 : (c3930 a b) * TCGen.eval a b TCGen.b = (c4000 a b) := tc_cong a b (p14133 a b) (p13195 a b) rfl
theorem p14135 : (c4000 a b) * TCGen.eval a b TCGen.B = (c3930 a b) := tc_inv a b (p14134 a b)
theorem p14136 : (c3930 a b) = (c3970 a b) := tc_sym (p14109 a b)
theorem p14137 : (c3930 a b) * TCGen.eval a b TCGen.B = (c1802 a b) := tc_cong a b (p14136 a b) (p13119 a b) rfl
theorem p14138 : (c1802 a b) * TCGen.eval a b TCGen.b = (c3930 a b) := tc_inv a b (p14137 a b)
theorem p14139 : (c3988 a b) = (c4011 a b) := tc_sym (p14113 a b)
theorem p14140 : (c3988 a b) * TCGen.eval a b TCGen.a = (c4013 a b) := tc_cong a b (p14139 a b) (p13247 a b) rfl
theorem p14141 : (c4013 a b) * TCGen.eval a b TCGen.A = (c3988 a b) := tc_inv a b (p14140 a b)
theorem p14145 : (c3988 a b) = (c4011 a b) := tc_sym (p14113 a b)
theorem p14146 : (c3988 a b) * TCGen.eval a b TCGen.B = (c661 a b) := tc_cong a b (p14145 a b) (p13244 a b) rfl
theorem p14147 : (c661 a b) * TCGen.eval a b TCGen.b = (c3988 a b) := tc_inv a b (p14146 a b)
theorem p14148 : (c658 a b) = (c2047 a b) := tc_sym (p14119 a b)
theorem p14149 : (c1985 a b) = (c2046 a b) := tc_col a b (p14148 a b) (p6160 a b) (p6477 a b)
theorem p14150 : (c2046 a b) = (c1985 a b) := tc_sym (p14149 a b)
theorem p14151 : (c2034 a b) = (c2093 a b) := tc_sym (p14123 a b)
theorem p14152 : (c2034 a b) * TCGen.eval a b TCGen.a = (c2094 a b) := tc_cong a b (p14151 a b) (p6590 a b) rfl
theorem p14153 : (c2094 a b) * TCGen.eval a b TCGen.A = (c2034 a b) := tc_inv a b (p14152 a b)
theorem p14154 : (c2034 a b) = (c2093 a b) := tc_sym (p14123 a b)
theorem p14155 : (c2034 a b) * TCGen.eval a b TCGen.B = (c677 a b) := tc_cong a b (p14154 a b) (p6589 a b) rfl
theorem p14156 : (c677 a b) * TCGen.eval a b TCGen.b = (c2034 a b) := tc_inv a b (p14155 a b)
theorem p14157 : (c1985 a b) = (c2046 a b) := tc_sym (p14150 a b)
theorem p14158 : (c1986 a b) = (c2045 a b) := tc_col a b (p14157 a b) (p6162 a b) (p6475 a b)
theorem p14159 : (c2045 a b) = (c1986 a b) := tc_sym (p14158 a b)
theorem p14160 : (c1986 a b) = (c2045 a b) := tc_sym (p14159 a b)
theorem p14161 : (c1986 a b) * TCGen.eval a b TCGen.A = (c2044 a b) := tc_cong a b (p14160 a b) (p6473 a b) rfl
theorem p14162 : (c2044 a b) * TCGen.eval a b TCGen.a = (c1986 a b) := tc_inv a b (p14161 a b)
theorem p14163 : (c99 a b) * TCGen.eval a b TCGen.b = (c510 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p249 a b)) (p251 a b)) (p253 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p323 a b)) (p1768 a b)) (p1436 a b)) (p1434 a b)) rfl
theorem p14164 : (c510 a b) * TCGen.eval a b TCGen.B = (c99 a b) := tc_inv a b (p14163 a b)
theorem p14165 : (c782 a b) * TCGen.eval a b TCGen.a = (c4131 a b) := rfl
theorem p14166 : (c4131 a b) * TCGen.eval a b TCGen.A = (c782 a b) := tc_inv a b (p14165 a b)
theorem p14167 : (c4131 a b) * TCGen.eval a b TCGen.a = (c4132 a b) := rfl
theorem p14169 : (c4132 a b) * TCGen.eval a b TCGen.b = (c4133 a b) := rfl
theorem p14170 : (c4133 a b) * TCGen.eval a b TCGen.B = (c4132 a b) := tc_inv a b (p14169 a b)
theorem p14171 : (c4133 a b) * TCGen.eval a b TCGen.a = (c4134 a b) := rfl
theorem p14172 : (c4134 a b) * TCGen.eval a b TCGen.A = (c4133 a b) := tc_inv a b (p14171 a b)
theorem p14173 : (c4134 a b) * TCGen.eval a b TCGen.a = (c689 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p249 a b)) (p14084 a b)) (p2304 a b)) (p14165 a b)) (p14167 a b)) (p14169 a b)) (p14171 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p323 a b)) (p1768 a b)) (p2068 a b)) (p2066 a b)) rfl
theorem p14174 : (c689 a b) * TCGen.eval a b TCGen.A = (c4134 a b) := tc_inv a b (p14173 a b)
theorem p14175 : (c98 a b) * TCGen.eval a b TCGen.A = (c4135 a b) := rfl
theorem p14176 : (c4135 a b) * TCGen.eval a b TCGen.a = (c98 a b) := tc_inv a b (p14175 a b)
theorem p14178 : (c654 a b) * TCGen.eval a b TCGen.a = (c4136 a b) := rfl
theorem p14179 : (c4136 a b) * TCGen.eval a b TCGen.A = (c654 a b) := tc_inv a b (p14178 a b)
theorem p14180 : (c4136 a b) * TCGen.eval a b TCGen.b = (c4137 a b) := rfl
theorem p14181 : (c4137 a b) * TCGen.eval a b TCGen.B = (c4136 a b) := tc_inv a b (p14180 a b)
theorem p14182 : (c4137 a b) * TCGen.eval a b TCGen.b = (c4138 a b) := rfl
theorem p14183 : (c4138 a b) * TCGen.eval a b TCGen.B = (c4137 a b) := tc_inv a b (p14182 a b)
theorem p14184 : (c4138 a b) * TCGen.eval a b TCGen.a = (c729 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p249 a b)) (p251 a b)) (p1954 a b)) (p14178 a b)) (p14180 a b)) (p14182 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p323 a b)) (p1779 a b)) (p1746 a b)) (p1934 a b)) (p2158 a b)) rfl
theorem p14185 : (c729 a b) * TCGen.eval a b TCGen.A = (c4138 a b) := tc_inv a b (p14184 a b)
theorem p14186 : (c4136 a b) * TCGen.eval a b TCGen.B = (c4139 a b) := rfl
theorem p14187 : (c4139 a b) * TCGen.eval a b TCGen.b = (c4136 a b) := tc_inv a b (p14186 a b)
theorem p14188 : (c4139 a b) * TCGen.eval a b TCGen.B = (c4140 a b) := rfl
theorem p14189 : (c4140 a b) * TCGen.eval a b TCGen.b = (c4139 a b) := tc_inv a b (p14188 a b)
theorem p14190 : (c4140 a b) * TCGen.eval a b TCGen.a = (c738 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p249 a b)) (p1747 a b)) (p6430 a b)) (p14178 a b)) (p14186 a b)) (p14188 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p248 a b)) (p20 a b)) (p1746 a b)) (p1885 a b)) (p2181 a b)) rfl
theorem p14191 : (c738 a b) * TCGen.eval a b TCGen.A = (c4140 a b) := tc_inv a b (p14190 a b)
theorem p14192 : (c224 a b) * TCGen.eval a b TCGen.a = (c4141 a b) := rfl
theorem p14193 : (c4141 a b) * TCGen.eval a b TCGen.A = (c224 a b) := tc_inv a b (p14192 a b)
theorem p14194 : (c4141 a b) * TCGen.eval a b TCGen.a = (c4142 a b) := rfl
theorem p14196 : (c4142 a b) * TCGen.eval a b TCGen.b = (c4143 a b) := rfl
theorem p14198 : (c4143 a b) * TCGen.eval a b TCGen.a = (c4144 a b) := rfl
theorem p14199 : (c4144 a b) * TCGen.eval a b TCGen.A = (c4143 a b) := tc_inv a b (p14198 a b)
theorem p14200 : (c4144 a b) * TCGen.eval a b TCGen.a = (c4145 a b) := rfl
theorem p14201 : (c4145 a b) * TCGen.eval a b TCGen.A = (c4144 a b) := tc_inv a b (p14200 a b)
theorem p14202 : (c4145 a b) * TCGen.eval a b TCGen.a = (c4146 a b) := rfl
theorem p14204 : (c4146 a b) * TCGen.eval a b TCGen.b = (c761 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p249 a b)) (p14084 a b)) (p1856 a b)) (p579 a b)) (p577 a b)) (p14192 a b)) (p14194 a b)) (p14196 a b)) (p14198 a b)) (p14200 a b)) (p14202 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p323 a b)) (p1768 a b)) (p2068 a b)) (p2243 a b)) rfl
theorem p14206 : (c782 a b) * TCGen.eval a b TCGen.A = (c4147 a b) := rfl
theorem p14207 : (c4147 a b) * TCGen.eval a b TCGen.a = (c782 a b) := tc_inv a b (p14206 a b)
theorem p14208 : (c4131 a b) * TCGen.eval a b TCGen.b = (c4148 a b) := rfl
theorem p14209 : (c4148 a b) * TCGen.eval a b TCGen.B = (c4131 a b) := tc_inv a b (p14208 a b)
theorem p14210 : (c4148 a b) * TCGen.eval a b TCGen.A = (c4149 a b) := rfl
theorem p14211 : (c4149 a b) * TCGen.eval a b TCGen.a = (c4148 a b) := tc_inv a b (p14210 a b)
theorem p14212 : (c4148 a b) * TCGen.eval a b TCGen.a = (c716 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p249 a b)) (p14084 a b)) (p2304 a b)) (p14206 a b)) (p14207 a b)) (p14165 a b)) (p14208 a b)) (p14210 a b)) (p14211 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p249 a b)) (p1747 a b)) (p14116 a b)) (p6248 a b)) (p6247 a b)) (p14125 a b)) rfl
theorem p14213 : (c716 a b) * TCGen.eval a b TCGen.A = (c4148 a b) := tc_inv a b (p14212 a b)
theorem p14214 : (c781 a b) * TCGen.eval a b TCGen.a = (c4150 a b) := rfl
theorem p14216 : (c4150 a b) * TCGen.eval a b TCGen.a = (c4151 a b) := rfl
theorem p14218 : (c4151 a b) * TCGen.eval a b TCGen.b = (c4152 a b) := rfl
theorem p14220 : (c4152 a b) * TCGen.eval a b TCGen.b = (c4153 a b) := rfl
theorem p14222 : (c4153 a b) * TCGen.eval a b TCGen.a = (c802 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p249 a b)) (p14084 a b)) (p2304 a b)) (p2302 a b)) (p14214 a b)) (p14216 a b)) (p14218 a b)) (p14220 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p323 a b)) (p1779 a b)) (p1746 a b)) (p1535 a b)) (p2196 a b)) (p2365 a b)) (p2355 a b)) rfl
theorem p14223 : (c802 a b) * TCGen.eval a b TCGen.A = (c4153 a b) := tc_inv a b (p14222 a b)
theorem p14224 : (c1801 a b) * TCGen.eval a b TCGen.a = (c4154 a b) := rfl
theorem p14225 : (c4154 a b) * TCGen.eval a b TCGen.A = (c1801 a b) := tc_inv a b (p14224 a b)
theorem p14226 : (c4154 a b) * TCGen.eval a b TCGen.B = (c4155 a b) := rfl
theorem p14227 : (c4155 a b) * TCGen.eval a b TCGen.b = (c4154 a b) := tc_inv a b (p14226 a b)
theorem p14228 : (c4155 a b) * TCGen.eval a b TCGen.A = (c4156 a b) := rfl
theorem p14229 : (c4156 a b) * TCGen.eval a b TCGen.a = (c4155 a b) := tc_inv a b (p14228 a b)
theorem p14230 : (c4156 a b) * TCGen.eval a b TCGen.a = (c4135 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p249 a b)) (p14084 a b)) (p1977 a b)) (p1975 a b)) (p1974 a b)) (p14105 a b)) (p5580 a b)) (p5578 a b)) (p5577 a b)) (p14224 a b)) (p14226 a b)) (p14228 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p249 a b)) (p251 a b)) (p14175 a b)) rfl
theorem p14231 : (c4155 a b) = (c4135 a b) := tc_col a b rfl (p14229 a b) (p14230 a b)
theorem p14232 : (c4135 a b) = (c4155 a b) := tc_sym (p14231 a b)
theorem p14233 : (c4155 a b) = (c4135 a b) := tc_sym (p14232 a b)
theorem p14234 : (c4135 a b) = (c4155 a b) := tc_sym (p14233 a b)
theorem p14235 : (c4135 a b) * TCGen.eval a b TCGen.A = (c4156 a b) := tc_cong a b (p14234 a b) (p14228 a b) rfl
theorem p14236 : (c4156 a b) * TCGen.eval a b TCGen.a = (c4135 a b) := tc_inv a b (p14235 a b)
theorem p14237 : (c4135 a b) = (c4155 a b) := tc_sym (p14233 a b)
theorem p14238 : (c4135 a b) * TCGen.eval a b TCGen.b = (c4154 a b) := tc_cong a b (p14237 a b) (p14227 a b) rfl
theorem p14239 : (c4154 a b) * TCGen.eval a b TCGen.B = (c4135 a b) := tc_inv a b (p14238 a b)
theorem p14240 : (c773 a b) * TCGen.eval a b TCGen.a = (c4157 a b) := rfl
theorem p14241 : (c4157 a b) * TCGen.eval a b TCGen.A = (c773 a b) := tc_inv a b (p14240 a b)
theorem p14242 : (c4157 a b) * TCGen.eval a b TCGen.a = (c4158 a b) := rfl
theorem p14244 : (c4158 a b) * TCGen.eval a b TCGen.B = (c4159 a b) := rfl
theorem p14246 : (c4159 a b) * TCGen.eval a b TCGen.B = (c4153 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p249 a b)) (p14084 a b)) (p1977 a b)) (p2282 a b)) (p14240 a b)) (p14242 a b)) (p14244 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p248 a b)) (p20 a b)) (p1746 a b)) (p1535 a b)) (p1985 a b)) (p2267 a b)) (p2355 a b)) (p14223 a b)) rfl
theorem p14248 : (c4154 a b) * TCGen.eval a b TCGen.a = (c4160 a b) := rfl
theorem p14250 : (c4160 a b) * TCGen.eval a b TCGen.b = (c4161 a b) := rfl
theorem p14252 : (c4161 a b) * TCGen.eval a b TCGen.A = (c4162 a b) := rfl
theorem p14253 : (c4162 a b) * TCGen.eval a b TCGen.a = (c4161 a b) := tc_inv a b (p14252 a b)
theorem p14254 : (c4162 a b) * TCGen.eval a b TCGen.b = (c4163 a b) := rfl
theorem p14255 : (c4163 a b) * TCGen.eval a b TCGen.B = (c4162 a b) := tc_inv a b (p14254 a b)
theorem p14256 : (c4163 a b) * TCGen.eval a b TCGen.a = (c4164 a b) := rfl
theorem p14258 : (c4164 a b) * TCGen.eval a b TCGen.b = (c4165 a b) := rfl
theorem p14260 : (c4165 a b) * TCGen.eval a b TCGen.A = (c4166 a b) := rfl
theorem p14261 : (c4166 a b) * TCGen.eval a b TCGen.a = (c4165 a b) := tc_inv a b (p14260 a b)
theorem p14262 : (c4166 a b) * TCGen.eval a b TCGen.b = (c792 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p249 a b)) (p251 a b)) (p14175 a b)) (p14238 a b)) (p14248 a b)) (p14250 a b)) (p14252 a b)) (p14254 a b)) (p14256 a b)) (p14258 a b)) (p14260 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p323 a b)) (p1810 a b)) (p1818 a b)) (p2328 a b)) rfl
theorem p14263 : (c792 a b) * TCGen.eval a b TCGen.B = (c4166 a b) := tc_inv a b (p14262 a b)
theorem p14264 : (c4135 a b) * TCGen.eval a b TCGen.B = (c4167 a b) := rfl
theorem p14265 : (c4167 a b) * TCGen.eval a b TCGen.b = (c4135 a b) := tc_inv a b (p14264 a b)
theorem p14266 : (c4167 a b) * TCGen.eval a b TCGen.a = (c4168 a b) := rfl
theorem p14267 : (c4168 a b) * TCGen.eval a b TCGen.A = (c4167 a b) := tc_inv a b (p14266 a b)
theorem p14268 : (c4168 a b) * TCGen.eval a b TCGen.b = (c4169 a b) := rfl
theorem p14269 : (c4169 a b) * TCGen.eval a b TCGen.B = (c4168 a b) := tc_inv a b (p14268 a b)
theorem p14270 : (c4169 a b) * TCGen.eval a b TCGen.A = (c4170 a b) := rfl
theorem p14271 : (c4170 a b) * TCGen.eval a b TCGen.a = (c4169 a b) := tc_inv a b (p14270 a b)
theorem p14272 : (c4170 a b) * TCGen.eval a b TCGen.B = (c4171 a b) := rfl
theorem p14273 : (c4171 a b) * TCGen.eval a b TCGen.b = (c4170 a b) := tc_inv a b (p14272 a b)
theorem p14274 : (c4171 a b) * TCGen.eval a b TCGen.a = (c4172 a b) := rfl
theorem p14275 : (c4172 a b) * TCGen.eval a b TCGen.A = (c4171 a b) := tc_inv a b (p14274 a b)
theorem p14276 : (c4172 a b) * TCGen.eval a b TCGen.b = (c4173 a b) := rfl
theorem p14277 : (c4173 a b) * TCGen.eval a b TCGen.B = (c4172 a b) := tc_inv a b (p14276 a b)
theorem p14278 : (c4173 a b) * TCGen.eval a b TCGen.A = (c4039 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p249 a b)) (p251 a b)) (p14175 a b)) (p14264 a b)) (p14266 a b)) (p14268 a b)) (p14270 a b)) (p14272 a b)) (p14274 a b)) (p14276 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p248 a b)) (p1729 a b)) (p1751 a b)) (p1876 a b)) (p13374 a b)) rfl
theorem p14279 : (c4039 a b) * TCGen.eval a b TCGen.a = (c4173 a b) := tc_inv a b (p14278 a b)
theorem p14280 : (c100 a b) * TCGen.eval a b TCGen.B = (c4174 a b) := rfl
theorem p14281 : (c4174 a b) * TCGen.eval a b TCGen.b = (c100 a b) := tc_inv a b (p14280 a b)
theorem p14282 : (c4174 a b) * TCGen.eval a b TCGen.B = (c4175 a b) := rfl
theorem p14284 : (c4175 a b) * TCGen.eval a b TCGen.a = (c4176 a b) := rfl
theorem p14286 : (c4176 a b) * TCGen.eval a b TCGen.B = (c672 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p249 a b)) (p1747 a b)) (p6430 a b)) (p1955 a b)) (p253 a b)) (p255 a b)) (p14280 a b)) (p14282 a b)) (p14284 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c96 a b)) (p248 a b)) (p20 a b)) (p1778 a b)) (p1768 a b)) (p2020 a b)) (p2018 a b)) rfl
theorem p14288 : (c99 a b) * TCGen.eval a b TCGen.a = (c4177 a b) := rfl
theorem p14289 : (c4177 a b) * TCGen.eval a b TCGen.A = (c99 a b) := tc_inv a b (p14288 a b)
theorem p14290 : (c511 a b) * TCGen.eval a b TCGen.a = (c4178 a b) := rfl
theorem p14291 : (c4178 a b) * TCGen.eval a b TCGen.A = (c511 a b) := tc_inv a b (p14290 a b)
theorem p14293 : (c4141 a b) * TCGen.eval a b TCGen.b = (c4179 a b) := rfl
theorem p14295 : (c4179 a b) * TCGen.eval a b TCGen.a = (c2070 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p1856 a b)) (p579 a b)) (p577 a b)) (p14192 a b)) (p14293 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p1747 a b)) (p14116 a b)) (p6248 a b)) (p6535 a b)) (p6533 a b)) rfl
theorem p14297 : (c3167 a b) * TCGen.eval a b TCGen.a = (c4180 a b) := rfl
theorem p14298 : (c4180 a b) * TCGen.eval a b TCGen.A = (c3167 a b) := tc_inv a b (p14297 a b)
theorem p14299 : (c4180 a b) * TCGen.eval a b TCGen.a = (c4181 a b) := rfl
theorem p14300 : (c4181 a b) * TCGen.eval a b TCGen.A = (c4180 a b) := tc_inv a b (p14299 a b)
theorem p14301 : (c4181 a b) * TCGen.eval a b TCGen.B = (c4156 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p1856 a b)) (p1858 a b)) (p2169 a b)) (p14097 a b)) (p10322 a b)) (p14297 a b)) (p14299 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p251 a b)) (p14175 a b)) (p14235 a b)) rfl
theorem p14302 : (c4156 a b) * TCGen.eval a b TCGen.b = (c4181 a b) := tc_inv a b (p14301 a b)
theorem p14303 : (c781 a b) * TCGen.eval a b TCGen.b = (c662 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p2304 a b)) (p14206 a b)) (p14207 a b)) (p2302 a b)) (p2300 a b)) (p2299 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p1977 a b)) (p1975 a b)) (p1974 a b)) rfl
theorem p14304 : (c781 a b) = (c773 a b) := tc_col_i a b (p14303 a b) (p2282 a b) rfl
theorem p14305 : (c773 a b) = (c781 a b) := tc_sym (p14304 a b)
theorem p14306 : (c781 a b) = (c773 a b) := tc_sym (p14305 a b)
theorem p14307 : (c773 a b) = (c781 a b) := tc_sym (p14306 a b)
theorem p14308 : (c4157 a b) = (c4150 a b) := tc_col a b (p14307 a b) (p14240 a b) (p14214 a b)
theorem p14309 : (c4150 a b) = (c4157 a b) := tc_sym (p14308 a b)
theorem p14310 : (c4157 a b) = (c4150 a b) := tc_sym (p14309 a b)
theorem p14311 : (c773 a b) = (c781 a b) := tc_sym (p14306 a b)
theorem p14312 : (c772 a b) = (c780 a b) := tc_col a b (p14311 a b) (p2280 a b) (p2300 a b)
theorem p14313 : (c780 a b) = (c772 a b) := tc_sym (p14312 a b)
theorem p14314 : (c773 a b) = (c781 a b) := tc_sym (p14306 a b)
theorem p14315 : (c773 a b) * TCGen.eval a b TCGen.B = (c782 a b) := tc_cong a b (p14314 a b) (p2301 a b) rfl
theorem p14316 : (c782 a b) * TCGen.eval a b TCGen.b = (c773 a b) := tc_inv a b (p14315 a b)
theorem p14317 : (c4150 a b) = (c4157 a b) := tc_sym (p14310 a b)
theorem p14318 : (c4151 a b) = (c4158 a b) := tc_col a b (p14317 a b) (p14216 a b) (p14242 a b)
theorem p14319 : (c4158 a b) = (c4151 a b) := tc_sym (p14318 a b)
theorem p14320 : (c4150 a b) = (c4157 a b) := tc_sym (p14310 a b)
theorem p14321 : (c4150 a b) * TCGen.eval a b TCGen.A = (c773 a b) := tc_cong a b (p14320 a b) (p14241 a b) rfl
theorem p14322 : (c773 a b) * TCGen.eval a b TCGen.a = (c4150 a b) := tc_inv a b (p14321 a b)
theorem p14323 : (c772 a b) = (c780 a b) := tc_sym (p14313 a b)
theorem p14324 : (c771 a b) = (c779 a b) := tc_col a b (p14323 a b) (p2278 a b) (p2298 a b)
theorem p14325 : (c779 a b) = (c771 a b) := tc_sym (p14324 a b)
theorem p14326 : (c4151 a b) = (c4158 a b) := tc_sym (p14319 a b)
theorem p14327 : (c4151 a b) * TCGen.eval a b TCGen.B = (c4159 a b) := tc_cong a b (p14326 a b) (p14244 a b) rfl
theorem p14329 : (c771 a b) = (c779 a b) := tc_sym (p14325 a b)
theorem p14330 : (c771 a b) * TCGen.eval a b TCGen.b = (c778 a b) := tc_cong a b (p14329 a b) (p2296 a b) rfl
theorem p14331 : (c778 a b) * TCGen.eval a b TCGen.B = (c771 a b) := tc_inv a b (p14330 a b)
theorem p14332 : (c4150 a b) * TCGen.eval a b TCGen.b = (c4182 a b) := rfl
theorem p14334 : (c4182 a b) * TCGen.eval a b TCGen.b = (c4183 a b) := rfl
theorem p14335 : (c4183 a b) * TCGen.eval a b TCGen.B = (c4182 a b) := tc_inv a b (p14334 a b)
theorem p14336 : (c4183 a b) * TCGen.eval a b TCGen.a = (c4184 a b) := rfl
theorem p14337 : (c4184 a b) * TCGen.eval a b TCGen.A = (c4183 a b) := tc_inv a b (p14336 a b)
theorem p14338 : (c4184 a b) * TCGen.eval a b TCGen.b = (c4185 a b) := rfl
theorem p14339 : (c4185 a b) * TCGen.eval a b TCGen.B = (c4184 a b) := tc_inv a b (p14338 a b)
theorem p14340 : (c4185 a b) * TCGen.eval a b TCGen.b = (c1074 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p2304 a b)) (p14316 a b)) (p14322 a b)) (p14332 a b)) (p14334 a b)) (p14336 a b)) (p14338 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p1747 a b)) (p6430 a b)) (p6426 a b)) rfl
theorem p14341 : (c1074 a b) * TCGen.eval a b TCGen.B = (c4185 a b) := tc_inv a b (p14340 a b)
theorem p14342 : (c4150 a b) * TCGen.eval a b TCGen.B = (c4186 a b) := rfl
theorem p14344 : (c4186 a b) * TCGen.eval a b TCGen.B = (c4187 a b) := rfl
theorem p14345 : (c4187 a b) * TCGen.eval a b TCGen.b = (c4186 a b) := tc_inv a b (p14344 a b)
theorem p14346 : (c4187 a b) * TCGen.eval a b TCGen.a = (c4188 a b) := rfl
theorem p14347 : (c4188 a b) * TCGen.eval a b TCGen.A = (c4187 a b) := tc_inv a b (p14346 a b)
theorem p14348 : (c4188 a b) * TCGen.eval a b TCGen.B = (c1073 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p1977 a b)) (p2282 a b)) (p14322 a b)) (p14342 a b)) (p14344 a b)) (p14346 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p251 a b)) (p1954 a b)) (p6426 a b)) (p3183 a b)) rfl
theorem p14349 : (c1073 a b) * TCGen.eval a b TCGen.b = (c4188 a b) := tc_inv a b (p14348 a b)
theorem p14350 : (c807 a b) * TCGen.eval a b TCGen.B = (c4189 a b) := rfl
theorem p14352 : (c4189 a b) * TCGen.eval a b TCGen.a = (c4190 a b) := rfl
theorem p14354 : (c4190 a b) * TCGen.eval a b TCGen.a = (c4191 a b) := rfl
theorem p14355 : (c4191 a b) * TCGen.eval a b TCGen.A = (c4190 a b) := tc_inv a b (p14354 a b)
theorem p14356 : (c4191 a b) * TCGen.eval a b TCGen.a = (c4192 a b) := rfl
theorem p14357 : (c4192 a b) * TCGen.eval a b TCGen.A = (c4191 a b) := tc_inv a b (p14356 a b)
theorem p14358 : (c4192 a b) * TCGen.eval a b TCGen.B = (c4193 a b) := rfl
theorem p14359 : (c4193 a b) * TCGen.eval a b TCGen.b = (c4192 a b) := tc_inv a b (p14358 a b)
theorem p14360 : (c4193 a b) * TCGen.eval a b TCGen.a = (c4156 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p1856 a b)) (p580 a b)) (p323 a b)) (p1810 a b)) (p2382 a b)) (p2384 a b)) (p14350 a b)) (p14352 a b)) (p14354 a b)) (p14356 a b)) (p14358 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p251 a b)) (p14175 a b)) (p14235 a b)) rfl
theorem p14361 : (c4156 a b) * TCGen.eval a b TCGen.A = (c4193 a b) := tc_inv a b (p14360 a b)
theorem p14362 : (c224 a b) * TCGen.eval a b TCGen.b = (c4194 a b) := rfl
theorem p14363 : (c4194 a b) * TCGen.eval a b TCGen.B = (c224 a b) := tc_inv a b (p14362 a b)
theorem p14364 : (c4194 a b) * TCGen.eval a b TCGen.A = (c4195 a b) := rfl
theorem p14365 : (c4195 a b) * TCGen.eval a b TCGen.a = (c4194 a b) := tc_inv a b (p14364 a b)
theorem p14366 : (c4195 a b) * TCGen.eval a b TCGen.a = (c3525 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p1856 a b)) (p579 a b)) (p4575 a b)) (p4576 a b)) (p577 a b)) (p14362 a b)) (p14364 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p1977 a b)) (p1975 a b)) (p1973 a b)) (p1972 a b)) (p11424 a b)) (p11422 a b)) rfl
theorem p14367 : (c4194 a b) = (c3525 a b) := tc_col a b rfl (p14365 a b) (p14366 a b)
theorem p14368 : (c3525 a b) = (c4194 a b) := tc_sym (p14367 a b)
theorem p14369 : (c4194 a b) = (c3525 a b) := tc_sym (p14368 a b)
theorem p14370 : (c3525 a b) = (c4194 a b) := tc_sym (p14369 a b)
theorem p14371 : (c3525 a b) * TCGen.eval a b TCGen.A = (c4195 a b) := tc_cong a b (p14370 a b) (p14364 a b) rfl
theorem p14373 : (c3525 a b) = (c4194 a b) := tc_sym (p14369 a b)
theorem p14374 : (c3525 a b) * TCGen.eval a b TCGen.B = (c224 a b) := tc_cong a b (p14373 a b) (p14363 a b) rfl
theorem p14375 : (c224 a b) * TCGen.eval a b TCGen.b = (c3525 a b) := tc_inv a b (p14374 a b)
theorem p14376 : (c733 a b) * TCGen.eval a b TCGen.a = (c4196 a b) := rfl
theorem p14377 : (c4196 a b) * TCGen.eval a b TCGen.A = (c733 a b) := tc_inv a b (p14376 a b)
theorem p14378 : (c4196 a b) * TCGen.eval a b TCGen.a = (c4197 a b) := rfl
theorem p14380 : (c4197 a b) * TCGen.eval a b TCGen.b = (c4198 a b) := rfl
theorem p14381 : (c4198 a b) * TCGen.eval a b TCGen.B = (c4197 a b) := tc_inv a b (p14380 a b)
theorem p14382 : (c4198 a b) * TCGen.eval a b TCGen.b = (c4199 a b) := rfl
theorem p14384 : (c4199 a b) * TCGen.eval a b TCGen.a = (c4200 a b) := rfl
theorem p14385 : (c4200 a b) * TCGen.eval a b TCGen.A = (c4199 a b) := tc_inv a b (p14384 a b)
theorem p14386 : (c4200 a b) * TCGen.eval a b TCGen.a = (c4201 a b) := rfl
theorem p14387 : (c4201 a b) * TCGen.eval a b TCGen.A = (c4200 a b) := tc_inv a b (p14386 a b)
theorem p14388 : (c4201 a b) * TCGen.eval a b TCGen.b = (c4202 a b) := rfl
theorem p14389 : (c4202 a b) * TCGen.eval a b TCGen.B = (c4201 a b) := tc_inv a b (p14388 a b)
theorem p14390 : (c4202 a b) * TCGen.eval a b TCGen.b = (c4203 a b) := rfl
theorem p14391 : (c4203 a b) * TCGen.eval a b TCGen.B = (c4202 a b) := tc_inv a b (p14390 a b)
theorem p14392 : (c4203 a b) * TCGen.eval a b TCGen.a = (c1074 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p1856 a b)) (p579 a b)) (p2168 a b)) (p14376 a b)) (p14378 a b)) (p14380 a b)) (p14382 a b)) (p14384 a b)) (p14386 a b)) (p14388 a b)) (p14390 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p1747 a b)) (p6430 a b)) (p6426 a b)) rfl
theorem p14393 : (c1074 a b) * TCGen.eval a b TCGen.A = (c4203 a b) := tc_inv a b (p14392 a b)
theorem p14394 : (c2020 a b) * TCGen.eval a b TCGen.a = (c4204 a b) := rfl
theorem p14395 : (c4204 a b) * TCGen.eval a b TCGen.A = (c2020 a b) := tc_inv a b (p14394 a b)
theorem p14396 : (c4204 a b) * TCGen.eval a b TCGen.B = (c4205 a b) := rfl
theorem p14397 : (c4205 a b) * TCGen.eval a b TCGen.b = (c4204 a b) := tc_inv a b (p14396 a b)
theorem p14398 : (c4205 a b) * TCGen.eval a b TCGen.A = (c4206 a b) := rfl
theorem p14399 : (c4206 a b) * TCGen.eval a b TCGen.a = (c4205 a b) := tc_inv a b (p14398 a b)
theorem p14400 : (c4206 a b) * TCGen.eval a b TCGen.a = (c4147 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p1856 a b)) (p1858 a b)) (p1845 a b)) (p1844 a b)) (p2169 a b)) (p6369 a b)) (p6367 a b)) (p6366 a b)) (p14394 a b)) (p14396 a b)) (p14398 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p2304 a b)) (p14206 a b)) rfl
theorem p14401 : (c4205 a b) = (c4147 a b) := tc_col a b rfl (p14399 a b) (p14400 a b)
theorem p14402 : (c4147 a b) = (c4205 a b) := tc_sym (p14401 a b)
theorem p14403 : (c4205 a b) = (c4147 a b) := tc_sym (p14402 a b)
theorem p14404 : (c4147 a b) = (c4205 a b) := tc_sym (p14403 a b)
theorem p14405 : (c4147 a b) * TCGen.eval a b TCGen.A = (c4206 a b) := tc_cong a b (p14404 a b) (p14398 a b) rfl
theorem p14406 : (c4206 a b) * TCGen.eval a b TCGen.a = (c4147 a b) := tc_inv a b (p14405 a b)
theorem p14407 : (c4147 a b) = (c4205 a b) := tc_sym (p14403 a b)
theorem p14408 : (c4147 a b) * TCGen.eval a b TCGen.b = (c4204 a b) := tc_cong a b (p14407 a b) (p14397 a b) rfl
theorem p14409 : (c4204 a b) * TCGen.eval a b TCGen.B = (c4147 a b) := tc_inv a b (p14408 a b)
theorem p14410 : (c4197 a b) * TCGen.eval a b TCGen.B = (c4207 a b) := rfl
theorem p14411 : (c4207 a b) * TCGen.eval a b TCGen.b = (c4197 a b) := tc_inv a b (p14410 a b)
theorem p14412 : (c4207 a b) * TCGen.eval a b TCGen.B = (c4208 a b) := rfl
theorem p14413 : (c4208 a b) * TCGen.eval a b TCGen.b = (c4207 a b) := tc_inv a b (p14412 a b)
theorem p14414 : (c4208 a b) * TCGen.eval a b TCGen.a = (c4209 a b) := rfl
theorem p14416 : (c4209 a b) * TCGen.eval a b TCGen.a = (c4210 a b) := rfl
theorem p14418 : (c4210 a b) * TCGen.eval a b TCGen.B = (c4211 a b) := rfl
theorem p14420 : (c4211 a b) * TCGen.eval a b TCGen.B = (c4203 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p1856 a b)) (p1858 a b)) (p4572 a b)) (p14376 a b)) (p14378 a b)) (p14410 a b)) (p14412 a b)) (p14414 a b)) (p14416 a b)) (p14418 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p251 a b)) (p1954 a b)) (p6426 a b)) (p14393 a b)) rfl
theorem p14421 : (c4203 a b) * TCGen.eval a b TCGen.b = (c4211 a b) := tc_inv a b (p14420 a b)
theorem p14422 : (c4131 a b) * TCGen.eval a b TCGen.B = (c4212 a b) := rfl
theorem p14424 : (c4212 a b) * TCGen.eval a b TCGen.a = (c4213 a b) := rfl
theorem p14426 : (c4213 a b) * TCGen.eval a b TCGen.b = (c4214 a b) := rfl
theorem p14428 : (c4214 a b) * TCGen.eval a b TCGen.a = (c4215 a b) := rfl
theorem p14430 : (c4215 a b) * TCGen.eval a b TCGen.B = (c4216 a b) := rfl
theorem p14432 : (c4216 a b) * TCGen.eval a b TCGen.a = (c4217 a b) := rfl
theorem p14433 : (c4217 a b) * TCGen.eval a b TCGen.A = (c4216 a b) := tc_inv a b (p14432 a b)
theorem p14434 : (c4217 a b) * TCGen.eval a b TCGen.b = (c4218 a b) := rfl
theorem p14435 : (c4218 a b) * TCGen.eval a b TCGen.B = (c4217 a b) := tc_inv a b (p14434 a b)
theorem p14436 : (c4218 a b) * TCGen.eval a b TCGen.a = (c4219 a b) := rfl
theorem p14437 : (c4219 a b) * TCGen.eval a b TCGen.A = (c4218 a b) := tc_inv a b (p14436 a b)
theorem p14438 : (c4219 a b) * TCGen.eval a b TCGen.B = (c4220 a b) := rfl
theorem p14439 : (c4220 a b) * TCGen.eval a b TCGen.b = (c4219 a b) := tc_inv a b (p14438 a b)
theorem p14440 : (c4220 a b) * TCGen.eval a b TCGen.a = (c4167 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p2304 a b)) (p14165 a b)) (p14422 a b)) (p14424 a b)) (p14426 a b)) (p14428 a b)) (p14430 a b)) (p14432 a b)) (p14434 a b)) (p14436 a b)) (p14438 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p251 a b)) (p14175 a b)) (p14264 a b)) rfl
theorem p14441 : (c4167 a b) * TCGen.eval a b TCGen.A = (c4220 a b) := tc_inv a b (p14440 a b)
theorem p14442 : (c4204 a b) * TCGen.eval a b TCGen.a = (c4221 a b) := rfl
theorem p14443 : (c4221 a b) * TCGen.eval a b TCGen.A = (c4204 a b) := tc_inv a b (p14442 a b)
theorem p14444 : (c4221 a b) * TCGen.eval a b TCGen.b = (c4222 a b) := rfl
theorem p14445 : (c4222 a b) * TCGen.eval a b TCGen.B = (c4221 a b) := tc_inv a b (p14444 a b)
theorem p14446 : (c4222 a b) * TCGen.eval a b TCGen.A = (c4223 a b) := rfl
theorem p14447 : (c4223 a b) * TCGen.eval a b TCGen.a = (c4222 a b) := tc_inv a b (p14446 a b)
theorem p14448 : (c4223 a b) * TCGen.eval a b TCGen.b = (c2010 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p2304 a b)) (p14206 a b)) (p14408 a b)) (p14442 a b)) (p14444 a b)) (p14446 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p1747 a b)) (p1749 a b)) (p408 a b)) (p483 a b)) (p481 a b)) (p6275 a b)) (p6340 a b)) (p6342 a b)) rfl
theorem p14449 : (c2010 a b) * TCGen.eval a b TCGen.B = (c4223 a b) := tc_inv a b (p14448 a b)
theorem p14450 : (c4147 a b) * TCGen.eval a b TCGen.B = (c4224 a b) := rfl
theorem p14451 : (c4224 a b) * TCGen.eval a b TCGen.b = (c4147 a b) := tc_inv a b (p14450 a b)
theorem p14452 : (c4224 a b) * TCGen.eval a b TCGen.a = (c4225 a b) := rfl
theorem p14453 : (c4225 a b) * TCGen.eval a b TCGen.A = (c4224 a b) := tc_inv a b (p14452 a b)
theorem p14454 : (c4225 a b) * TCGen.eval a b TCGen.b = (c4226 a b) := rfl
theorem p14455 : (c4226 a b) * TCGen.eval a b TCGen.B = (c4225 a b) := tc_inv a b (p14454 a b)
theorem p14456 : (c4226 a b) * TCGen.eval a b TCGen.A = (c4227 a b) := rfl
theorem p14457 : (c4227 a b) * TCGen.eval a b TCGen.a = (c4226 a b) := tc_inv a b (p14456 a b)
theorem p14458 : (c4227 a b) * TCGen.eval a b TCGen.B = (c4228 a b) := rfl
theorem p14459 : (c4228 a b) * TCGen.eval a b TCGen.b = (c4227 a b) := tc_inv a b (p14458 a b)
theorem p14460 : (c4228 a b) * TCGen.eval a b TCGen.a = (c4229 a b) := rfl
theorem p14461 : (c4229 a b) * TCGen.eval a b TCGen.A = (c4228 a b) := tc_inv a b (p14460 a b)
theorem p14462 : (c4229 a b) * TCGen.eval a b TCGen.b = (c4230 a b) := rfl
theorem p14463 : (c4230 a b) * TCGen.eval a b TCGen.B = (c4229 a b) := tc_inv a b (p14462 a b)
theorem p14464 : (c4230 a b) * TCGen.eval a b TCGen.A = (c4231 a b) := rfl
theorem p14465 : (c4231 a b) * TCGen.eval a b TCGen.a = (c4230 a b) := tc_inv a b (p14464 a b)
theorem p14466 : (c4231 a b) * TCGen.eval a b TCGen.B = (c4232 a b) := rfl
theorem p14467 : (c4232 a b) * TCGen.eval a b TCGen.b = (c4231 a b) := tc_inv a b (p14466 a b)
theorem p14468 : (c4232 a b) * TCGen.eval a b TCGen.a = (c100 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p2304 a b)) (p14206 a b)) (p14450 a b)) (p14452 a b)) (p14454 a b)) (p14456 a b)) (p14458 a b)) (p14460 a b)) (p14462 a b)) (p14464 a b)) (p14466 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p251 a b)) (p253 a b)) (p255 a b)) rfl
theorem p14469 : (c100 a b) * TCGen.eval a b TCGen.A = (c4232 a b) := tc_inv a b (p14468 a b)
theorem p14470 : (c4154 a b) * TCGen.eval a b TCGen.b = (c4233 a b) := rfl
theorem p14471 : (c4233 a b) * TCGen.eval a b TCGen.B = (c4154 a b) := tc_inv a b (p14470 a b)
theorem p14472 : (c4233 a b) * TCGen.eval a b TCGen.b = (c4167 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p2304 a b)) (p14316 a b)) (p2281 a b)) (p14105 a b)) (p14138 a b)) (p14134 a b)) (p13197 a b)) (p14224 a b)) (p14470 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p1747 a b)) (p6430 a b)) (p1955 a b)) (p14175 a b)) (p14264 a b)) rfl
theorem p14473 : (c4167 a b) * TCGen.eval a b TCGen.B = (c4233 a b) := tc_inv a b (p14472 a b)
theorem p14474 : (c4212 a b) * TCGen.eval a b TCGen.B = (c4234 a b) := rfl
theorem p14476 : (c4234 a b) * TCGen.eval a b TCGen.B = (c4235 a b) := rfl
theorem p14478 : (c4235 a b) * TCGen.eval a b TCGen.a = (c4236 a b) := rfl
theorem p14480 : (c4236 a b) * TCGen.eval a b TCGen.B = (c4237 a b) := rfl
theorem p14482 : (c4237 a b) * TCGen.eval a b TCGen.B = (c2034 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p14084 a b)) (p1977 a b)) (p2282 a b)) (p14315 a b)) (p14165 a b)) (p14422 a b)) (p14474 a b)) (p14476 a b)) (p14478 a b)) (p14480 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c97 a b)) (p251 a b)) (p1954 a b)) (p6429 a b)) (p14116 a b)) (p14156 a b)) rfl
theorem p14483 : (c2034 a b) * TCGen.eval a b TCGen.b = (c4237 a b) := tc_inv a b (p14482 a b)
theorem p14484 : (c716 a b) * TCGen.eval a b TCGen.B = (c4238 a b) := rfl
theorem p14485 : (c4238 a b) * TCGen.eval a b TCGen.b = (c716 a b) := tc_inv a b (p14484 a b)
theorem p14490 : (c4177 a b) * TCGen.eval a b TCGen.a = (c4135 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p14288 a b)) (path_step a b (path_nil a b (c98 a b)) (p14175 a b)) rfl
theorem p14491 : (c4177 a b) = (c4156 a b) := tc_col_i a b (p14490 a b) (p14235 a b) rfl
theorem p14492 : (c4156 a b) = (c4177 a b) := tc_sym (p14491 a b)
theorem p14493 : (c4177 a b) = (c4156 a b) := tc_sym (p14492 a b)
theorem p14494 : (c4156 a b) = (c4177 a b) := tc_sym (p14493 a b)
theorem p14495 : (c4193 a b) = (c99 a b) := tc_col a b (p14494 a b) (p14361 a b) (p14289 a b)
theorem p14496 : (c99 a b) = (c4193 a b) := tc_sym (p14495 a b)
theorem p14497 : (c4193 a b) = (c99 a b) := tc_sym (p14496 a b)
theorem p14498 : (c99 a b) = (c4193 a b) := tc_sym (p14497 a b)
theorem p14499 : (c99 a b) * TCGen.eval a b TCGen.a = (c4156 a b) := tc_cong a b (p14498 a b) (p14360 a b) rfl
theorem p14500 : (c4156 a b) * TCGen.eval a b TCGen.A = (c99 a b) := tc_inv a b (p14499 a b)
theorem p14501 : (c99 a b) = (c4193 a b) := tc_sym (p14497 a b)
theorem p14502 : (c510 a b) = (c4192 a b) := tc_col a b (p14501 a b) (p14163 a b) (p14359 a b)
theorem p14503 : (c4192 a b) = (c510 a b) := tc_sym (p14502 a b)
theorem p14504 : (c510 a b) = (c4192 a b) := tc_sym (p14503 a b)
theorem p14505 : (c510 a b) * TCGen.eval a b TCGen.A = (c4191 a b) := tc_cong a b (p14504 a b) (p14357 a b) rfl
theorem p14506 : (c4191 a b) * TCGen.eval a b TCGen.a = (c510 a b) := tc_inv a b (p14505 a b)
theorem p14507 : (c101 a b) * TCGen.eval a b TCGen.B = (c1072 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p255 a b)) (p257 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p1954 a b)) (p6426 a b)) (p3183 a b)) (p3181 a b)) rfl
theorem p14508 : (c1072 a b) * TCGen.eval a b TCGen.b = (c101 a b) := tc_inv a b (p14507 a b)
theorem p14509 : (c4181 a b) * TCGen.eval a b TCGen.a = (c3166 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p14499 a b)) (p14302 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p252 a b)) (p250 a b)) (p581 a b)) (p1858 a b)) (p1845 a b)) (p1842 a b)) (p10322 a b)) (p10320 a b)) rfl
theorem p14511 : (c4156 a b) * TCGen.eval a b TCGen.B = (c4240 a b) := rfl
theorem p14512 : (c4240 a b) * TCGen.eval a b TCGen.b = (c4156 a b) := tc_inv a b (p14511 a b)
theorem p14513 : (c4240 a b) * TCGen.eval a b TCGen.a = (c4241 a b) := rfl
theorem p14514 : (c4241 a b) * TCGen.eval a b TCGen.A = (c4240 a b) := tc_inv a b (p14513 a b)
theorem p14515 : (c4241 a b) * TCGen.eval a b TCGen.a = (c4242 a b) := rfl
theorem p14516 : (c4242 a b) * TCGen.eval a b TCGen.A = (c4241 a b) := tc_inv a b (p14515 a b)
theorem p14517 : (c4242 a b) * TCGen.eval a b TCGen.B = (c4243 a b) := rfl
theorem p14518 : (c4243 a b) * TCGen.eval a b TCGen.b = (c4242 a b) := tc_inv a b (p14517 a b)
theorem p14519 : (c4243 a b) * TCGen.eval a b TCGen.a = (c4244 a b) := rfl
theorem p14520 : (c4244 a b) * TCGen.eval a b TCGen.A = (c4243 a b) := tc_inv a b (p14519 a b)
theorem p14521 : (c4244 a b) * TCGen.eval a b TCGen.a = (c4211 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p14499 a b)) (p14511 a b)) (p14513 a b)) (p14515 a b)) (p14517 a b)) (p14519 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p1954 a b)) (p6426 a b)) (p14393 a b)) (p14421 a b)) rfl
theorem p14522 : (c4211 a b) * TCGen.eval a b TCGen.A = (c4244 a b) := tc_inv a b (p14521 a b)
theorem p14523 : (c509 a b) * TCGen.eval a b TCGen.b = (c100 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p14163 a b)) (p14505 a b)) (p14506 a b)) (p1432 a b)) (p1430 a b)) (p1429 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p255 a b)) (p14469 a b)) (p14468 a b)) rfl
theorem p14524 : (c509 a b) = (c4174 a b) := tc_col_i a b (p14523 a b) (p14280 a b) rfl
theorem p14525 : (c4174 a b) = (c509 a b) := tc_sym (p14524 a b)
theorem p14526 : (c509 a b) = (c4174 a b) := tc_sym (p14525 a b)
theorem p14527 : (c509 a b) * TCGen.eval a b TCGen.b = (c100 a b) := tc_cong a b (p14526 a b) (p14281 a b) rfl
theorem p14528 : (c100 a b) * TCGen.eval a b TCGen.B = (c509 a b) := tc_inv a b (p14527 a b)
theorem p14529 : (c509 a b) = (c4174 a b) := tc_sym (p14525 a b)
theorem p14530 : (c510 a b) = (c4175 a b) := tc_col a b (p14529 a b) (p1431 a b) (p14282 a b)
theorem p14531 : (c4175 a b) = (c510 a b) := tc_sym (p14530 a b)
theorem p14532 : (c510 a b) = (c4175 a b) := tc_sym (p14531 a b)
theorem p14533 : (c511 a b) = (c4176 a b) := tc_col a b (p14532 a b) (p1433 a b) (p14284 a b)
theorem p14534 : (c4176 a b) = (c511 a b) := tc_sym (p14533 a b)
theorem p14535 : (c511 a b) = (c4176 a b) := tc_sym (p14534 a b)
theorem p14536 : (c669 a b) = (c672 a b) := tc_col a b (p14535 a b) (p2010 a b) (p14286 a b)
theorem p14537 : (c672 a b) = (c669 a b) := tc_sym (p14536 a b)
theorem p14538 : (c669 a b) = (c672 a b) := tc_sym (p14537 a b)
theorem p14539 : (c668 a b) = (c671 a b) := tc_col a b (p14538 a b) (p2008 a b) (p2016 a b)
theorem p14540 : (c671 a b) = (c668 a b) := tc_sym (p14539 a b)
theorem p14541 : (c669 a b) = (c672 a b) := tc_sym (p14537 a b)
theorem p14542 : (c795 a b) = (c673 a b) := tc_col a b (p14541 a b) (p2336 a b) (p2017 a b)
theorem p14543 : (c673 a b) = (c795 a b) := tc_sym (p14542 a b)
theorem p14544 : (c795 a b) = (c673 a b) := tc_sym (p14543 a b)
theorem p14545 : (c668 a b) = (c671 a b) := tc_sym (p14540 a b)
theorem p14546 : (c668 a b) * TCGen.eval a b TCGen.b = (c670 a b) := tc_cong a b (p14545 a b) (p2014 a b) rfl
theorem p14547 : (c670 a b) * TCGen.eval a b TCGen.B = (c668 a b) := tc_inv a b (p14546 a b)
theorem p14548 : (c673 a b) = (c795 a b) := tc_sym (p14544 a b)
theorem p14549 : (c739 a b) = (c794 a b) := tc_col a b (p14548 a b) (p2187 a b) (p2334 a b)
theorem p14550 : (c794 a b) = (c739 a b) := tc_sym (p14549 a b)
theorem p14551 : (c673 a b) = (c795 a b) := tc_sym (p14544 a b)
theorem p14552 : (c673 a b) * TCGen.eval a b TCGen.b = (c669 a b) := tc_cong a b (p14551 a b) (p2335 a b) rfl
theorem p14553 : (c669 a b) * TCGen.eval a b TCGen.B = (c673 a b) := tc_inv a b (p14552 a b)
theorem p14554 : (c739 a b) = (c794 a b) := tc_sym (p14550 a b)
theorem p14555 : (c798 a b) = (c793 a b) := tc_col a b (p14554 a b) (p2342 a b) (p2332 a b)
theorem p14556 : (c793 a b) = (c798 a b) := tc_sym (p14555 a b)
theorem p14557 : (c798 a b) = (c793 a b) := tc_sym (p14556 a b)
theorem p14558 : (c793 a b) = (c798 a b) := tc_sym (p14557 a b)
theorem p14559 : (c1555 a b) = (c1552 a b) := tc_col a b (p14558 a b) (p4747 a b) (p4749 a b)
theorem p14560 : (c1552 a b) = (c1555 a b) := tc_sym (p14559 a b)
theorem p14561 : (c1555 a b) = (c1552 a b) := tc_sym (p14560 a b)
theorem p14562 : (c793 a b) = (c798 a b) := tc_sym (p14557 a b)
theorem p14563 : (c793 a b) * TCGen.eval a b TCGen.b = (c739 a b) := tc_cong a b (p14562 a b) (p2343 a b) rfl
theorem p14564 : (c739 a b) * TCGen.eval a b TCGen.B = (c793 a b) := tc_inv a b (p14563 a b)
theorem p14565 : (c1552 a b) = (c1555 a b) := tc_sym (p14561 a b)
theorem p14566 : (c1552 a b) * TCGen.eval a b TCGen.A = (c793 a b) := tc_cong a b (p14565 a b) (p4748 a b) rfl
theorem p14567 : (c793 a b) * TCGen.eval a b TCGen.a = (c1552 a b) := tc_inv a b (p14566 a b)
theorem p14568 : (c1552 a b) = (c1555 a b) := tc_sym (p14561 a b)
theorem p14569 : (c1551 a b) = (c1479 a b) := tc_col a b (p14568 a b) (p4733 a b) (p4742 a b)
theorem p14570 : (c1479 a b) = (c1551 a b) := tc_sym (p14569 a b)
theorem p14571 : (c1551 a b) = (c1479 a b) := tc_sym (p14570 a b)
theorem p14572 : (c1479 a b) = (c1551 a b) := tc_sym (p14571 a b)
theorem p14573 : (c1310 a b) = (c1550 a b) := tc_col a b (p14572 a b) (p4472 a b) (p4731 a b)
theorem p14574 : (c1550 a b) = (c1310 a b) := tc_sym (p14573 a b)
theorem p14575 : (c1479 a b) = (c1551 a b) := tc_sym (p14571 a b)
theorem p14576 : (c1479 a b) * TCGen.eval a b TCGen.B = (c1552 a b) := tc_cong a b (p14575 a b) (p4732 a b) rfl
theorem p14577 : (c1552 a b) * TCGen.eval a b TCGen.b = (c1479 a b) := tc_inv a b (p14576 a b)
theorem p14578 : (c1310 a b) = (c1550 a b) := tc_sym (p14574 a b)
theorem p14579 : (c1556 a b) = (c1549 a b) := tc_col a b (p14578 a b) (p4744 a b) (p4729 a b)
theorem p14580 : (c1549 a b) = (c1556 a b) := tc_sym (p14579 a b)
theorem p14581 : (c1556 a b) = (c1549 a b) := tc_sym (p14580 a b)
theorem p14582 : (c1549 a b) = (c1556 a b) := tc_sym (p14581 a b)
theorem p14583 : (c1549 a b) * TCGen.eval a b TCGen.B = (c1310 a b) := tc_cong a b (p14582 a b) (p4745 a b) rfl
theorem p14584 : (c1310 a b) * TCGen.eval a b TCGen.b = (c1549 a b) := tc_inv a b (p14583 a b)
theorem p14585 : (c509 a b) * TCGen.eval a b TCGen.a = (c4245 a b) := rfl
theorem p14586 : (c4245 a b) * TCGen.eval a b TCGen.A = (c509 a b) := tc_inv a b (p14585 a b)
theorem p14587 : (c4245 a b) * TCGen.eval a b TCGen.b = (c4246 a b) := rfl
theorem p14589 : (c4246 a b) * TCGen.eval a b TCGen.b = (c4247 a b) := rfl
theorem p14590 : (c4247 a b) * TCGen.eval a b TCGen.B = (c4246 a b) := tc_inv a b (p14589 a b)
theorem p14591 : (c4247 a b) * TCGen.eval a b TCGen.a = (c4238 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p14163 a b)) (p1432 a b)) (p14585 a b)) (p14587 a b)) (p14589 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p252 a b)) (p1747 a b)) (p14116 a b)) (p14125 a b)) (p14484 a b)) rfl
theorem p14592 : (c4238 a b) * TCGen.eval a b TCGen.A = (c4247 a b) := tc_inv a b (p14591 a b)
theorem p14593 : (c4245 a b) * TCGen.eval a b TCGen.B = (c4248 a b) := rfl
theorem p14595 : (c4248 a b) * TCGen.eval a b TCGen.B = (c4249 a b) := rfl
theorem p14596 : (c4249 a b) * TCGen.eval a b TCGen.b = (c4248 a b) := tc_inv a b (p14595 a b)
theorem p14597 : (c4249 a b) * TCGen.eval a b TCGen.a = (c4237 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p255 a b)) (p14528 a b)) (p14585 a b)) (p14593 a b)) (p14595 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p1954 a b)) (p6429 a b)) (p14116 a b)) (p14156 a b)) (p14483 a b)) rfl
theorem p14598 : (c4237 a b) * TCGen.eval a b TCGen.A = (c4249 a b) := tc_inv a b (p14597 a b)
theorem p14599 : (c4160 a b) * TCGen.eval a b TCGen.a = (c1800 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p14499 a b)) (p14236 a b)) (p14238 a b)) (p14248 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p252 a b)) (p250 a b)) (p581 a b)) (p1855 a b)) (p1977 a b)) (p1975 a b)) (p1973 a b)) (p5582 a b)) (p5580 a b)) (p5578 a b)) rfl
theorem p14601 : (c4168 a b) * TCGen.eval a b TCGen.a = (c4250 a b) := rfl
theorem p14602 : (c4250 a b) * TCGen.eval a b TCGen.A = (c4168 a b) := tc_inv a b (p14601 a b)
theorem p14603 : (c4250 a b) * TCGen.eval a b TCGen.a = (c4251 a b) := rfl
theorem p14605 : (c4251 a b) * TCGen.eval a b TCGen.B = (c4252 a b) := rfl
theorem p14606 : (c4252 a b) * TCGen.eval a b TCGen.b = (c4251 a b) := tc_inv a b (p14605 a b)
theorem p14607 : (c4252 a b) * TCGen.eval a b TCGen.a = (c4253 a b) := rfl
theorem p14608 : (c4253 a b) * TCGen.eval a b TCGen.A = (c4252 a b) := tc_inv a b (p14607 a b)
theorem p14609 : (c4253 a b) * TCGen.eval a b TCGen.a = (c4254 a b) := rfl
theorem p14611 : (c4254 a b) * TCGen.eval a b TCGen.a = (c4255 a b) := rfl
theorem p14612 : (c4255 a b) * TCGen.eval a b TCGen.A = (c4254 a b) := tc_inv a b (p14611 a b)
theorem p14613 : (c4255 a b) * TCGen.eval a b TCGen.B = (c4256 a b) := rfl
theorem p14615 : (c4256 a b) * TCGen.eval a b TCGen.a = (c4203 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p14499 a b)) (p14236 a b)) (p14264 a b)) (p14266 a b)) (p14601 a b)) (p14603 a b)) (p14605 a b)) (p14607 a b)) (p14609 a b)) (p14611 a b)) (p14613 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p1954 a b)) (p6426 a b)) (p14393 a b)) rfl
theorem p14617 : (c3165 a b) * TCGen.eval a b TCGen.a = (c4257 a b) := rfl
theorem p14618 : (c4257 a b) * TCGen.eval a b TCGen.A = (c3165 a b) := tc_inv a b (p14617 a b)
theorem p14619 : (c4257 a b) * TCGen.eval a b TCGen.b = (c4258 a b) := rfl
theorem p14620 : (c4258 a b) * TCGen.eval a b TCGen.B = (c4257 a b) := tc_inv a b (p14619 a b)
theorem p14621 : (c4258 a b) * TCGen.eval a b TCGen.A = (c4259 a b) := rfl
theorem p14622 : (c4259 a b) * TCGen.eval a b TCGen.a = (c4258 a b) := tc_inv a b (p14621 a b)
theorem p14623 : (c4259 a b) * TCGen.eval a b TCGen.a = (c4232 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p14499 a b)) (p14302 a b)) (p14300 a b)) (p14299 a b)) (p14509 a b)) (p10318 a b)) (p10316 a b)) (p10315 a b)) (p14617 a b)) (p14619 a b)) (p14621 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p255 a b)) (p14469 a b)) rfl
theorem p14624 : (c4258 a b) = (c4232 a b) := tc_col a b rfl (p14622 a b) (p14623 a b)
theorem p14625 : (c4232 a b) = (c4258 a b) := tc_sym (p14624 a b)
theorem p14626 : (c4258 a b) = (c4232 a b) := tc_sym (p14625 a b)
theorem p14627 : (c4232 a b) = (c4258 a b) := tc_sym (p14626 a b)
theorem p14628 : (c4232 a b) * TCGen.eval a b TCGen.A = (c4259 a b) := tc_cong a b (p14627 a b) (p14621 a b) rfl
theorem p14629 : (c4259 a b) * TCGen.eval a b TCGen.a = (c4232 a b) := tc_inv a b (p14628 a b)
theorem p14630 : (c4232 a b) = (c4258 a b) := tc_sym (p14626 a b)
theorem p14631 : (c4232 a b) * TCGen.eval a b TCGen.B = (c4257 a b) := tc_cong a b (p14630 a b) (p14620 a b) rfl
theorem p14633 : (c4181 a b) * TCGen.eval a b TCGen.b = (c4260 a b) := rfl
theorem p14634 : (c4260 a b) * TCGen.eval a b TCGen.B = (c4181 a b) := tc_inv a b (p14633 a b)
theorem p14635 : (c4260 a b) * TCGen.eval a b TCGen.a = (c4261 a b) := rfl
theorem p14637 : (c4261 a b) * TCGen.eval a b TCGen.a = (c4262 a b) := rfl
theorem p14639 : (c4262 a b) * TCGen.eval a b TCGen.b = (c4263 a b) := rfl
theorem p14640 : (c4263 a b) * TCGen.eval a b TCGen.B = (c4262 a b) := tc_inv a b (p14639 a b)
theorem p14641 : (c4263 a b) * TCGen.eval a b TCGen.b = (c4264 a b) := rfl
theorem p14642 : (c4264 a b) * TCGen.eval a b TCGen.B = (c4263 a b) := tc_inv a b (p14641 a b)
theorem p14643 : (c4264 a b) * TCGen.eval a b TCGen.a = (c4265 a b) := rfl
theorem p14644 : (c4265 a b) * TCGen.eval a b TCGen.A = (c4264 a b) := tc_inv a b (p14643 a b)
theorem p14645 : (c4265 a b) * TCGen.eval a b TCGen.a = (c4266 a b) := rfl
theorem p14646 : (c4266 a b) * TCGen.eval a b TCGen.A = (c4265 a b) := tc_inv a b (p14645 a b)
theorem p14647 : (c4266 a b) * TCGen.eval a b TCGen.b = (c2071 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p14499 a b)) (p14302 a b)) (p14633 a b)) (p14635 a b)) (p14637 a b)) (p14639 a b)) (p14641 a b)) (p14643 a b)) (p14645 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p252 a b)) (p1747 a b)) (p14116 a b)) (p6248 a b)) (p6535 a b)) rfl
theorem p14648 : (c2071 a b) * TCGen.eval a b TCGen.B = (c4266 a b) := tc_inv a b (p14647 a b)
theorem p14649 : (c4240 a b) * TCGen.eval a b TCGen.A = (c4267 a b) := rfl
theorem p14650 : (c4267 a b) * TCGen.eval a b TCGen.a = (c4240 a b) := tc_inv a b (p14649 a b)
theorem p14651 : (c4241 a b) * TCGen.eval a b TCGen.B = (c4268 a b) := rfl
theorem p14652 : (c4268 a b) * TCGen.eval a b TCGen.b = (c4241 a b) := tc_inv a b (p14651 a b)
theorem p14653 : (c4268 a b) * TCGen.eval a b TCGen.A = (c4269 a b) := rfl
theorem p14654 : (c4269 a b) * TCGen.eval a b TCGen.a = (c4268 a b) := tc_inv a b (p14653 a b)
theorem p14655 : (c4268 a b) * TCGen.eval a b TCGen.a = (c4270 a b) := rfl
theorem p14656 : (c4270 a b) * TCGen.eval a b TCGen.A = (c4268 a b) := tc_inv a b (p14655 a b)
theorem p14657 : (c4270 a b) * TCGen.eval a b TCGen.B = (c4191 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p14499 a b)) (p14511 a b)) (p14649 a b)) (p14650 a b)) (p14513 a b)) (p14651 a b)) (p14653 a b)) (p14654 a b)) (p14655 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p14163 a b)) (p14505 a b)) (p14355 a b)) (p14354 a b)) rfl
theorem p14658 : (c4191 a b) * TCGen.eval a b TCGen.b = (c4270 a b) := tc_inv a b (p14657 a b)
theorem p14659 : (c4240 a b) * TCGen.eval a b TCGen.B = (c4271 a b) := rfl
theorem p14660 : (c4271 a b) * TCGen.eval a b TCGen.b = (c4240 a b) := tc_inv a b (p14659 a b)
theorem p14661 : (c4271 a b) * TCGen.eval a b TCGen.a = (c4272 a b) := rfl
theorem p14663 : (c4272 a b) * TCGen.eval a b TCGen.a = (c4273 a b) := rfl
theorem p14665 : (c4273 a b) * TCGen.eval a b TCGen.B = (c4274 a b) := rfl
theorem p14667 : (c4274 a b) * TCGen.eval a b TCGen.B = (c4275 a b) := rfl
theorem p14668 : (c4275 a b) * TCGen.eval a b TCGen.b = (c4274 a b) := tc_inv a b (p14667 a b)
theorem p14669 : (c4275 a b) * TCGen.eval a b TCGen.a = (c4276 a b) := rfl
theorem p14670 : (c4276 a b) * TCGen.eval a b TCGen.A = (c4275 a b) := tc_inv a b (p14669 a b)
theorem p14671 : (c4276 a b) * TCGen.eval a b TCGen.a = (c4277 a b) := rfl
theorem p14672 : (c4277 a b) * TCGen.eval a b TCGen.A = (c4276 a b) := tc_inv a b (p14671 a b)
theorem p14673 : (c4277 a b) * TCGen.eval a b TCGen.B = (c1985 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p14499 a b)) (p14511 a b)) (p14659 a b)) (p14661 a b)) (p14663 a b)) (p14665 a b)) (p14667 a b)) (p14669 a b)) (p14671 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p1954 a b)) (p6429 a b)) (p14116 a b)) (p6248 a b)) (p6160 a b)) rfl
theorem p14674 : (c1985 a b) * TCGen.eval a b TCGen.b = (c4277 a b) := tc_inv a b (p14673 a b)
theorem p14675 : (c669 a b) * TCGen.eval a b TCGen.a = (c4278 a b) := rfl
theorem p14676 : (c4278 a b) * TCGen.eval a b TCGen.A = (c669 a b) := tc_inv a b (p14675 a b)
theorem p14677 : (c4278 a b) * TCGen.eval a b TCGen.b = (c4279 a b) := rfl
theorem p14678 : (c4279 a b) * TCGen.eval a b TCGen.B = (c4278 a b) := tc_inv a b (p14677 a b)
theorem p14679 : (c4279 a b) * TCGen.eval a b TCGen.a = (c4280 a b) := rfl
theorem p14680 : (c4280 a b) * TCGen.eval a b TCGen.A = (c4279 a b) := tc_inv a b (p14679 a b)
theorem p14681 : (c4280 a b) * TCGen.eval a b TCGen.B = (c4281 a b) := rfl
theorem p14682 : (c4281 a b) * TCGen.eval a b TCGen.b = (c4280 a b) := tc_inv a b (p14681 a b)
theorem p14683 : (c4281 a b) * TCGen.eval a b TCGen.a = (c4282 a b) := rfl
theorem p14684 : (c4282 a b) * TCGen.eval a b TCGen.A = (c4281 a b) := tc_inv a b (p14683 a b)
theorem p14685 : (c4282 a b) * TCGen.eval a b TCGen.b = (c4283 a b) := rfl
theorem p14686 : (c4283 a b) * TCGen.eval a b TCGen.B = (c4282 a b) := tc_inv a b (p14685 a b)
theorem p14687 : (c4283 a b) * TCGen.eval a b TCGen.a = (c4284 a b) := rfl
theorem p14688 : (c4284 a b) * TCGen.eval a b TCGen.A = (c4283 a b) := tc_inv a b (p14687 a b)
theorem p14689 : (c4284 a b) * TCGen.eval a b TCGen.B = (c4285 a b) := rfl
theorem p14690 : (c4285 a b) * TCGen.eval a b TCGen.b = (c4284 a b) := tc_inv a b (p14689 a b)
theorem p14691 : (c4285 a b) * TCGen.eval a b TCGen.a = (c4185 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p14163 a b)) (p1433 a b)) (p2010 a b)) (p14675 a b)) (p14677 a b)) (p14679 a b)) (p14681 a b)) (p14683 a b)) (p14685 a b)) (p14687 a b)) (p14689 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p1954 a b)) (p6426 a b)) (p14341 a b)) rfl
theorem p14692 : (c4185 a b) * TCGen.eval a b TCGen.A = (c4285 a b) := tc_inv a b (p14691 a b)
theorem p14693 : (c4270 a b) * TCGen.eval a b TCGen.a = (c4286 a b) := rfl
theorem p14695 : (c4286 a b) * TCGen.eval a b TCGen.b = (c4287 a b) := rfl
theorem p14697 : (c4287 a b) * TCGen.eval a b TCGen.A = (c4288 a b) := rfl
theorem p14699 : (c4288 a b) * TCGen.eval a b TCGen.b = (c4289 a b) := rfl
theorem p14700 : (c4289 a b) * TCGen.eval a b TCGen.B = (c4288 a b) := tc_inv a b (p14699 a b)
theorem p14701 : (c4289 a b) * TCGen.eval a b TCGen.a = (c4290 a b) := rfl
theorem p14702 : (c4290 a b) * TCGen.eval a b TCGen.A = (c4289 a b) := tc_inv a b (p14701 a b)
theorem p14703 : (c4290 a b) * TCGen.eval a b TCGen.b = (c4291 a b) := rfl
theorem p14704 : (c4291 a b) * TCGen.eval a b TCGen.B = (c4290 a b) := tc_inv a b (p14703 a b)
theorem p14705 : (c4291 a b) * TCGen.eval a b TCGen.A = (c3526 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p14163 a b)) (p14505 a b)) (p14658 a b)) (p14693 a b)) (p14695 a b)) (p14697 a b)) (p14699 a b)) (p14701 a b)) (p14703 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p252 a b)) (p14084 a b)) (p1977 a b)) (p1975 a b)) (p11424 a b)) rfl
theorem p14706 : (c3526 a b) * TCGen.eval a b TCGen.a = (c4291 a b) := tc_inv a b (p14705 a b)
theorem p14707 : (c4191 a b) * TCGen.eval a b TCGen.B = (c4292 a b) := rfl
theorem p14709 : (c4292 a b) * TCGen.eval a b TCGen.a = (c4293 a b) := rfl
theorem p14711 : (c4293 a b) * TCGen.eval a b TCGen.b = (c4294 a b) := rfl
theorem p14713 : (c4294 a b) * TCGen.eval a b TCGen.A = (c4295 a b) := rfl
theorem p14715 : (c4295 a b) * TCGen.eval a b TCGen.B = (c4296 a b) := rfl
theorem p14716 : (c4296 a b) * TCGen.eval a b TCGen.b = (c4295 a b) := tc_inv a b (p14715 a b)
theorem p14717 : (c4296 a b) * TCGen.eval a b TCGen.a = (c4297 a b) := rfl
theorem p14719 : (c4297 a b) * TCGen.eval a b TCGen.b = (c4298 a b) := rfl
theorem p14721 : (c4298 a b) * TCGen.eval a b TCGen.A = (c4299 a b) := rfl
theorem p14722 : (c4299 a b) * TCGen.eval a b TCGen.a = (c4298 a b) := tc_inv a b (p14721 a b)
theorem p14723 : (c4299 a b) * TCGen.eval a b TCGen.B = (c4300 a b) := rfl
theorem p14724 : (c4300 a b) * TCGen.eval a b TCGen.b = (c4299 a b) := tc_inv a b (p14723 a b)
theorem p14725 : (c4300 a b) * TCGen.eval a b TCGen.a = (c4139 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p14163 a b)) (p14505 a b)) (p14707 a b)) (p14709 a b)) (p14711 a b)) (p14713 a b)) (p14715 a b)) (p14717 a b)) (p14719 a b)) (p14721 a b)) (p14723 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p1954 a b)) (p14178 a b)) (p14186 a b)) rfl
theorem p14726 : (c4139 a b) * TCGen.eval a b TCGen.A = (c4300 a b) := tc_inv a b (p14725 a b)
theorem p14727 : (c102 a b) * TCGen.eval a b TCGen.b = (c4301 a b) := rfl
theorem p14728 : (c4301 a b) * TCGen.eval a b TCGen.B = (c102 a b) := tc_inv a b (p14727 a b)
theorem p14729 : (c4301 a b) * TCGen.eval a b TCGen.b = (c4302 a b) := rfl
theorem p14731 : (c4302 a b) * TCGen.eval a b TCGen.a = (c4303 a b) := rfl
theorem p14733 : (c4303 a b) * TCGen.eval a b TCGen.b = (c4184 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p253 a b)) (p14163 a b)) (p1432 a b)) (p14527 a b)) (p257 a b)) (p259 a b)) (p14727 a b)) (p14729 a b)) (p14731 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c98 a b)) (p252 a b)) (p1747 a b)) (p6430 a b)) (p6426 a b)) (p14341 a b)) (p14339 a b)) rfl
theorem p14735 : (c101 a b) * TCGen.eval a b TCGen.a = (c4304 a b) := rfl
theorem p14736 : (c4304 a b) * TCGen.eval a b TCGen.A = (c101 a b) := tc_inv a b (p14735 a b)
theorem p14737 : (c1073 a b) * TCGen.eval a b TCGen.a = (c4305 a b) := rfl
theorem p14738 : (c4305 a b) * TCGen.eval a b TCGen.A = (c1073 a b) := tc_inv a b (p14737 a b)
theorem p14740 : (c1799 a b) * TCGen.eval a b TCGen.a = (c4306 a b) := rfl
theorem p14741 : (c4306 a b) * TCGen.eval a b TCGen.A = (c1799 a b) := tc_inv a b (p14740 a b)
theorem p14742 : (c4306 a b) * TCGen.eval a b TCGen.a = (c4307 a b) := rfl
theorem p14743 : (c4307 a b) * TCGen.eval a b TCGen.A = (c4306 a b) := tc_inv a b (p14742 a b)
theorem p14744 : (c4307 a b) * TCGen.eval a b TCGen.b = (c4259 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14236 a b)) (p14238 a b)) (p14248 a b)) (p14599 a b)) (p5576 a b)) (p14740 a b)) (p14742 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p255 a b)) (p14469 a b)) (p14628 a b)) rfl
theorem p14745 : (c4259 a b) * TCGen.eval a b TCGen.B = (c4307 a b) := tc_inv a b (p14744 a b)
theorem p14746 : (c4250 a b) * TCGen.eval a b TCGen.B = (c4308 a b) := rfl
theorem p14747 : (c4308 a b) * TCGen.eval a b TCGen.b = (c4250 a b) := tc_inv a b (p14746 a b)
theorem p14748 : (c4308 a b) * TCGen.eval a b TCGen.a = (c4309 a b) := rfl
theorem p14750 : (c4309 a b) * TCGen.eval a b TCGen.a = (c4310 a b) := rfl
theorem p14752 : (c4310 a b) * TCGen.eval a b TCGen.B = (c4190 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14236 a b)) (p14264 a b)) (p14266 a b)) (p14601 a b)) (p14746 a b)) (p14748 a b)) (p14750 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14163 a b)) (p14505 a b)) (p14355 a b)) rfl
theorem p14753 : (c4190 a b) * TCGen.eval a b TCGen.b = (c4310 a b) := tc_inv a b (p14752 a b)
theorem p14754 : (c4260 a b) * TCGen.eval a b TCGen.A = (c4311 a b) := rfl
theorem p14755 : (c4311 a b) * TCGen.eval a b TCGen.a = (c4260 a b) := tc_inv a b (p14754 a b)
theorem p14756 : (c4311 a b) * TCGen.eval a b TCGen.a = (c4271 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14302 a b)) (p14300 a b)) (p14299 a b)) (p14633 a b)) (p14754 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14511 a b)) (p14649 a b)) (p14650 a b)) (p14659 a b)) rfl
theorem p14757 : (c4260 a b) = (c4271 a b) := tc_col a b rfl (p14755 a b) (p14756 a b)
theorem p14758 : (c4271 a b) = (c4260 a b) := tc_sym (p14757 a b)
theorem p14759 : (c4260 a b) = (c4271 a b) := tc_sym (p14758 a b)
theorem p14760 : (c4261 a b) = (c4272 a b) := tc_col a b (p14759 a b) (p14635 a b) (p14661 a b)
theorem p14761 : (c4272 a b) = (c4261 a b) := tc_sym (p14760 a b)
theorem p14762 : (c4260 a b) = (c4271 a b) := tc_sym (p14758 a b)
theorem p14763 : (c4260 a b) * TCGen.eval a b TCGen.b = (c4240 a b) := tc_cong a b (p14762 a b) (p14660 a b) rfl
theorem p14764 : (c4240 a b) * TCGen.eval a b TCGen.B = (c4260 a b) := tc_inv a b (p14763 a b)
theorem p14765 : (c4261 a b) = (c4272 a b) := tc_sym (p14761 a b)
theorem p14766 : (c4262 a b) = (c4273 a b) := tc_col a b (p14765 a b) (p14637 a b) (p14663 a b)
theorem p14767 : (c4273 a b) = (c4262 a b) := tc_sym (p14766 a b)
theorem p14768 : (c4262 a b) = (c4273 a b) := tc_sym (p14767 a b)
theorem p14769 : (c4262 a b) * TCGen.eval a b TCGen.B = (c4274 a b) := tc_cong a b (p14768 a b) (p14665 a b) rfl
theorem p14770 : (c4274 a b) * TCGen.eval a b TCGen.b = (c4262 a b) := tc_inv a b (p14769 a b)
theorem p14771 : (c4261 a b) * TCGen.eval a b TCGen.b = (c4312 a b) := rfl
theorem p14773 : (c4312 a b) * TCGen.eval a b TCGen.b = (c4313 a b) := rfl
theorem p14774 : (c4313 a b) * TCGen.eval a b TCGen.B = (c4312 a b) := tc_inv a b (p14773 a b)
theorem p14775 : (c4313 a b) * TCGen.eval a b TCGen.a = (c4314 a b) := rfl
theorem p14776 : (c4314 a b) * TCGen.eval a b TCGen.A = (c4313 a b) := tc_inv a b (p14775 a b)
theorem p14777 : (c4314 a b) * TCGen.eval a b TCGen.b = (c507 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14302 a b)) (p14633 a b)) (p14635 a b)) (p14771 a b)) (p14773 a b)) (p14775 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p255 a b)) (p14528 a b)) (p1430 a b)) (p1428 a b)) rfl
theorem p14778 : (c507 a b) * TCGen.eval a b TCGen.B = (c4314 a b) := tc_inv a b (p14777 a b)
theorem p14779 : (c4261 a b) * TCGen.eval a b TCGen.B = (c4315 a b) := rfl
theorem p14781 : (c4315 a b) * TCGen.eval a b TCGen.B = (c4316 a b) := rfl
theorem p14782 : (c4316 a b) * TCGen.eval a b TCGen.b = (c4315 a b) := tc_inv a b (p14781 a b)
theorem p14783 : (c4316 a b) * TCGen.eval a b TCGen.a = (c4317 a b) := rfl
theorem p14784 : (c4317 a b) * TCGen.eval a b TCGen.A = (c4316 a b) := tc_inv a b (p14783 a b)
theorem p14785 : (c4317 a b) * TCGen.eval a b TCGen.B = (c4318 a b) := rfl
theorem p14786 : (c4318 a b) * TCGen.eval a b TCGen.b = (c4317 a b) := tc_inv a b (p14785 a b)
theorem p14787 : (c4318 a b) * TCGen.eval a b TCGen.B = (c508 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14511 a b)) (p14764 a b)) (p14635 a b)) (p14779 a b)) (p14781 a b)) (p14783 a b)) (p14785 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14163 a b)) (p1432 a b)) (p1430 a b)) rfl
theorem p14788 : (c508 a b) * TCGen.eval a b TCGen.b = (c4318 a b) := tc_inv a b (p14787 a b)
theorem p14789 : (c4136 a b) * TCGen.eval a b TCGen.a = (c4319 a b) := rfl
theorem p14790 : (c4319 a b) * TCGen.eval a b TCGen.A = (c4136 a b) := tc_inv a b (p14789 a b)
theorem p14791 : (c4319 a b) * TCGen.eval a b TCGen.a = (c4320 a b) := rfl
theorem p14793 : (c4320 a b) * TCGen.eval a b TCGen.b = (c4321 a b) := rfl
theorem p14795 : (c4321 a b) * TCGen.eval a b TCGen.a = (c4322 a b) := rfl
theorem p14797 : (c4322 a b) * TCGen.eval a b TCGen.a = (c4323 a b) := rfl
theorem p14798 : (c4323 a b) * TCGen.eval a b TCGen.A = (c4322 a b) := tc_inv a b (p14797 a b)
theorem p14799 : (c4323 a b) * TCGen.eval a b TCGen.a = (c4324 a b) := rfl
theorem p14800 : (c4324 a b) * TCGen.eval a b TCGen.A = (c4323 a b) := tc_inv a b (p14799 a b)
theorem p14801 : (c4324 a b) * TCGen.eval a b TCGen.b = (c4325 a b) := rfl
theorem p14802 : (c4325 a b) * TCGen.eval a b TCGen.B = (c4324 a b) := tc_inv a b (p14801 a b)
theorem p14803 : (c4325 a b) * TCGen.eval a b TCGen.a = (c4259 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14236 a b)) (p14176 a b)) (p1954 a b)) (p14178 a b)) (p14789 a b)) (p14791 a b)) (p14793 a b)) (p14795 a b)) (p14797 a b)) (p14799 a b)) (p14801 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p255 a b)) (p14469 a b)) (p14628 a b)) rfl
theorem p14804 : (c4259 a b) * TCGen.eval a b TCGen.A = (c4325 a b) := tc_inv a b (p14803 a b)
theorem p14805 : (c4161 a b) * TCGen.eval a b TCGen.a = (c4326 a b) := rfl
theorem p14807 : (c4326 a b) * TCGen.eval a b TCGen.b = (c4327 a b) := rfl
theorem p14808 : (c4327 a b) * TCGen.eval a b TCGen.B = (c4326 a b) := tc_inv a b (p14807 a b)
theorem p14809 : (c4327 a b) * TCGen.eval a b TCGen.A = (c4328 a b) := rfl
theorem p14810 : (c4328 a b) * TCGen.eval a b TCGen.a = (c4327 a b) := tc_inv a b (p14809 a b)
theorem p14811 : (c4328 a b) * TCGen.eval a b TCGen.a = (c4267 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14236 a b)) (p14238 a b)) (p14225 a b)) (p14224 a b)) (p14248 a b)) (p14250 a b)) (p14252 a b)) (p14253 a b)) (p14805 a b)) (p14807 a b)) (p14809 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14511 a b)) (p14649 a b)) rfl
theorem p14812 : (c4327 a b) = (c4267 a b) := tc_col a b rfl (p14810 a b) (p14811 a b)
theorem p14813 : (c4267 a b) = (c4327 a b) := tc_sym (p14812 a b)
theorem p14814 : (c4327 a b) = (c4267 a b) := tc_sym (p14813 a b)
theorem p14815 : (c4267 a b) = (c4327 a b) := tc_sym (p14814 a b)
theorem p14816 : (c4267 a b) * TCGen.eval a b TCGen.A = (c4328 a b) := tc_cong a b (p14815 a b) (p14809 a b) rfl
theorem p14817 : (c4328 a b) * TCGen.eval a b TCGen.a = (c4267 a b) := tc_inv a b (p14816 a b)
theorem p14818 : (c4267 a b) = (c4327 a b) := tc_sym (p14814 a b)
theorem p14819 : (c4267 a b) * TCGen.eval a b TCGen.B = (c4326 a b) := tc_cong a b (p14818 a b) (p14808 a b) rfl
theorem p14820 : (c4326 a b) * TCGen.eval a b TCGen.b = (c4267 a b) := tc_inv a b (p14819 a b)
theorem p14821 : (c4233 a b) * TCGen.eval a b TCGen.a = (c4329 a b) := rfl
theorem p14823 : (c4329 a b) * TCGen.eval a b TCGen.a = (c4330 a b) := rfl
theorem p14824 : (c4330 a b) * TCGen.eval a b TCGen.A = (c4329 a b) := tc_inv a b (p14823 a b)
theorem p14825 : (c4330 a b) * TCGen.eval a b TCGen.b = (c4331 a b) := rfl
theorem p14827 : (c4331 a b) * TCGen.eval a b TCGen.b = (c4332 a b) := rfl
theorem p14828 : (c4332 a b) * TCGen.eval a b TCGen.B = (c4331 a b) := tc_inv a b (p14827 a b)
theorem p14829 : (c4332 a b) * TCGen.eval a b TCGen.a = (c4333 a b) := rfl
theorem p14830 : (c4333 a b) * TCGen.eval a b TCGen.A = (c4332 a b) := tc_inv a b (p14829 a b)
theorem p14831 : (c4333 a b) * TCGen.eval a b TCGen.a = (c4334 a b) := rfl
theorem p14833 : (c4334 a b) * TCGen.eval a b TCGen.b = (c4335 a b) := rfl
theorem p14834 : (c4335 a b) * TCGen.eval a b TCGen.B = (c4334 a b) := tc_inv a b (p14833 a b)
theorem p14835 : (c4335 a b) * TCGen.eval a b TCGen.b = (c4336 a b) := rfl
theorem p14836 : (c4336 a b) * TCGen.eval a b TCGen.B = (c4335 a b) := tc_inv a b (p14835 a b)
theorem p14837 : (c4336 a b) * TCGen.eval a b TCGen.a = (c508 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14236 a b)) (p14238 a b)) (p14470 a b)) (p14821 a b)) (p14823 a b)) (p14825 a b)) (p14827 a b)) (p14829 a b)) (p14831 a b)) (p14833 a b)) (p14835 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p255 a b)) (p14528 a b)) (p1430 a b)) rfl
theorem p14838 : (c508 a b) * TCGen.eval a b TCGen.A = (c4336 a b) := tc_inv a b (p14837 a b)
theorem p14839 : (c4168 a b) * TCGen.eval a b TCGen.B = (c4337 a b) := rfl
theorem p14840 : (c4337 a b) * TCGen.eval a b TCGen.b = (c4168 a b) := tc_inv a b (p14839 a b)
theorem p14841 : (c4337 a b) * TCGen.eval a b TCGen.A = (c4338 a b) := rfl
theorem p14842 : (c4338 a b) * TCGen.eval a b TCGen.a = (c4337 a b) := tc_inv a b (p14841 a b)
theorem p14843 : (c4337 a b) * TCGen.eval a b TCGen.a = (c4339 a b) := rfl
theorem p14845 : (c4339 a b) * TCGen.eval a b TCGen.B = (c4180 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14236 a b)) (p14264 a b)) (p14441 a b)) (p14440 a b)) (p14266 a b)) (p14839 a b)) (p14841 a b)) (p14842 a b)) (p14843 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14302 a b)) (p14300 a b)) (p14298 a b)) (p14297 a b)) rfl
theorem p14846 : (c4180 a b) * TCGen.eval a b TCGen.b = (c4339 a b) := tc_inv a b (p14845 a b)
theorem p14847 : (c4330 a b) * TCGen.eval a b TCGen.B = (c4340 a b) := rfl
theorem p14849 : (c4340 a b) * TCGen.eval a b TCGen.B = (c4341 a b) := rfl
theorem p14851 : (c4341 a b) * TCGen.eval a b TCGen.a = (c4342 a b) := rfl
theorem p14853 : (c4342 a b) * TCGen.eval a b TCGen.a = (c4343 a b) := rfl
theorem p14855 : (c4343 a b) * TCGen.eval a b TCGen.B = (c4344 a b) := rfl
theorem p14857 : (c4344 a b) * TCGen.eval a b TCGen.B = (c4336 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14236 a b)) (p14264 a b)) (p14473 a b)) (p14821 a b)) (p14823 a b)) (p14847 a b)) (p14849 a b)) (p14851 a b)) (p14853 a b)) (p14855 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14163 a b)) (p1432 a b)) (p1430 a b)) (p14838 a b)) rfl
theorem p14858 : (c4336 a b) * TCGen.eval a b TCGen.b = (c4344 a b) := tc_inv a b (p14857 a b)
theorem p14859 : (c3166 a b) * TCGen.eval a b TCGen.B = (c4345 a b) := rfl
theorem p14860 : (c4345 a b) * TCGen.eval a b TCGen.b = (c3166 a b) := tc_inv a b (p14859 a b)
theorem p14861 : (c4345 a b) * TCGen.eval a b TCGen.a = (c4346 a b) := rfl
theorem p14862 : (c4346 a b) * TCGen.eval a b TCGen.A = (c4345 a b) := tc_inv a b (p14861 a b)
theorem p14863 : (c4346 a b) * TCGen.eval a b TCGen.b = (c4347 a b) := rfl
theorem p14864 : (c4347 a b) * TCGen.eval a b TCGen.B = (c4346 a b) := tc_inv a b (p14863 a b)
theorem p14865 : (c4347 a b) * TCGen.eval a b TCGen.a = (c4348 a b) := rfl
theorem p14866 : (c4348 a b) * TCGen.eval a b TCGen.A = (c4347 a b) := tc_inv a b (p14865 a b)
theorem p14867 : (c4348 a b) * TCGen.eval a b TCGen.B = (c4349 a b) := rfl
theorem p14868 : (c4349 a b) * TCGen.eval a b TCGen.b = (c4348 a b) := tc_inv a b (p14867 a b)
theorem p14869 : (c4349 a b) * TCGen.eval a b TCGen.a = (c4350 a b) := rfl
theorem p14870 : (c4350 a b) * TCGen.eval a b TCGen.A = (c4349 a b) := tc_inv a b (p14869 a b)
theorem p14871 : (c4350 a b) * TCGen.eval a b TCGen.b = (c4351 a b) := rfl
theorem p14872 : (c4351 a b) * TCGen.eval a b TCGen.B = (c4350 a b) := tc_inv a b (p14871 a b)
theorem p14873 : (c4351 a b) * TCGen.eval a b TCGen.a = (c4352 a b) := rfl
theorem p14874 : (c4352 a b) * TCGen.eval a b TCGen.A = (c4351 a b) := tc_inv a b (p14873 a b)
theorem p14875 : (c4352 a b) * TCGen.eval a b TCGen.B = (c4353 a b) := rfl
theorem p14876 : (c4353 a b) * TCGen.eval a b TCGen.b = (c4352 a b) := tc_inv a b (p14875 a b)
theorem p14877 : (c4353 a b) * TCGen.eval a b TCGen.a = (c4292 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14302 a b)) (p14509 a b)) (p14859 a b)) (p14861 a b)) (p14863 a b)) (p14865 a b)) (p14867 a b)) (p14869 a b)) (p14871 a b)) (p14873 a b)) (p14875 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14163 a b)) (p14505 a b)) (p14707 a b)) rfl
theorem p14878 : (c4292 a b) * TCGen.eval a b TCGen.A = (c4353 a b) := tc_inv a b (p14877 a b)
theorem p14879 : (c4339 a b) * TCGen.eval a b TCGen.a = (c4354 a b) := rfl
theorem p14881 : (c4354 a b) * TCGen.eval a b TCGen.b = (c4355 a b) := rfl
theorem p14882 : (c4355 a b) * TCGen.eval a b TCGen.B = (c4354 a b) := tc_inv a b (p14881 a b)
theorem p14883 : (c4355 a b) * TCGen.eval a b TCGen.A = (c4356 a b) := rfl
theorem p14884 : (c4356 a b) * TCGen.eval a b TCGen.a = (c4355 a b) := tc_inv a b (p14883 a b)
theorem p14885 : (c4356 a b) * TCGen.eval a b TCGen.b = (c4357 a b) := rfl
theorem p14886 : (c4357 a b) * TCGen.eval a b TCGen.B = (c4356 a b) := tc_inv a b (p14885 a b)
theorem p14887 : (c4357 a b) * TCGen.eval a b TCGen.a = (c4358 a b) := rfl
theorem p14888 : (c4358 a b) * TCGen.eval a b TCGen.A = (c4357 a b) := tc_inv a b (p14887 a b)
theorem p14889 : (c4358 a b) * TCGen.eval a b TCGen.b = (c4359 a b) := rfl
theorem p14890 : (c4359 a b) * TCGen.eval a b TCGen.B = (c4358 a b) := tc_inv a b (p14889 a b)
theorem p14891 : (c4359 a b) * TCGen.eval a b TCGen.A = (c4360 a b) := rfl
theorem p14892 : (c4360 a b) * TCGen.eval a b TCGen.a = (c4359 a b) := tc_inv a b (p14891 a b)
theorem p14893 : (c4360 a b) * TCGen.eval a b TCGen.b = (c4361 a b) := rfl
theorem p14894 : (c4361 a b) * TCGen.eval a b TCGen.B = (c4360 a b) := tc_inv a b (p14893 a b)
theorem p14895 : (c4361 a b) * TCGen.eval a b TCGen.a = (c1072 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14302 a b)) (p14300 a b)) (p14846 a b)) (p14879 a b)) (p14881 a b)) (p14883 a b)) (p14885 a b)) (p14887 a b)) (p14889 a b)) (p14891 a b)) (p14893 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p255 a b)) (p257 a b)) (p14507 a b)) rfl
theorem p14896 : (c1072 a b) * TCGen.eval a b TCGen.A = (c4361 a b) := tc_inv a b (p14895 a b)
theorem p14897 : (c4180 a b) * TCGen.eval a b TCGen.B = (c4362 a b) := rfl
theorem p14899 : (c4362 a b) * TCGen.eval a b TCGen.a = (c4363 a b) := rfl
theorem p14900 : (c4363 a b) * TCGen.eval a b TCGen.A = (c4362 a b) := tc_inv a b (p14899 a b)
theorem p14901 : (c4363 a b) * TCGen.eval a b TCGen.b = (c4364 a b) := rfl
theorem p14902 : (c4364 a b) * TCGen.eval a b TCGen.B = (c4363 a b) := tc_inv a b (p14901 a b)
theorem p14903 : (c4364 a b) * TCGen.eval a b TCGen.A = (c4365 a b) := rfl
theorem p14904 : (c4365 a b) * TCGen.eval a b TCGen.a = (c4364 a b) := tc_inv a b (p14903 a b)
theorem p14905 : (c4365 a b) * TCGen.eval a b TCGen.B = (c4366 a b) := rfl
theorem p14906 : (c4366 a b) * TCGen.eval a b TCGen.b = (c4365 a b) := tc_inv a b (p14905 a b)
theorem p14907 : (c4366 a b) * TCGen.eval a b TCGen.a = (c4367 a b) := rfl
theorem p14908 : (c4367 a b) * TCGen.eval a b TCGen.A = (c4366 a b) := tc_inv a b (p14907 a b)
theorem p14909 : (c4367 a b) * TCGen.eval a b TCGen.b = (c4368 a b) := rfl
theorem p14910 : (c4368 a b) * TCGen.eval a b TCGen.B = (c4367 a b) := tc_inv a b (p14909 a b)
theorem p14911 : (c4368 a b) * TCGen.eval a b TCGen.A = (c670 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14302 a b)) (p14300 a b)) (p14897 a b)) (p14899 a b)) (p14901 a b)) (p14903 a b)) (p14905 a b)) (p14907 a b)) (p14909 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14163 a b)) (p1433 a b)) (p2010 a b)) (p2008 a b)) (p14546 a b)) rfl
theorem p14912 : (c670 a b) * TCGen.eval a b TCGen.a = (c4368 a b) := tc_inv a b (p14911 a b)
theorem p14913 : (c4241 a b) * TCGen.eval a b TCGen.b = (c4369 a b) := rfl
theorem p14914 : (c4369 a b) * TCGen.eval a b TCGen.B = (c4241 a b) := tc_inv a b (p14913 a b)
theorem p14915 : (c4369 a b) * TCGen.eval a b TCGen.b = (c4370 a b) := rfl
theorem p14916 : (c4370 a b) * TCGen.eval a b TCGen.B = (c4369 a b) := tc_inv a b (p14915 a b)
theorem p14917 : (c4370 a b) * TCGen.eval a b TCGen.b = (c4371 a b) := rfl
theorem p14918 : (c4371 a b) * TCGen.eval a b TCGen.B = (c4370 a b) := tc_inv a b (p14917 a b)
theorem p14919 : (c4371 a b) * TCGen.eval a b TCGen.a = (c4372 a b) := rfl
theorem p14920 : (c4372 a b) * TCGen.eval a b TCGen.A = (c4371 a b) := tc_inv a b (p14919 a b)
theorem p14921 : (c4372 a b) * TCGen.eval a b TCGen.b = (c4373 a b) := rfl
theorem p14922 : (c4373 a b) * TCGen.eval a b TCGen.B = (c4372 a b) := tc_inv a b (p14921 a b)
theorem p14923 : (c4373 a b) * TCGen.eval a b TCGen.b = (c4292 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14302 a b)) (p14633 a b)) (p14763 a b)) (p14513 a b)) (p14913 a b)) (p14915 a b)) (p14917 a b)) (p14919 a b)) (p14921 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p255 a b)) (p14528 a b)) (p1431 a b)) (p14505 a b)) (p14707 a b)) rfl
theorem p14924 : (c4292 a b) * TCGen.eval a b TCGen.B = (c4373 a b) := tc_inv a b (p14923 a b)
theorem p14925 : (c4345 a b) * TCGen.eval a b TCGen.B = (c4374 a b) := rfl
theorem p14926 : (c4374 a b) * TCGen.eval a b TCGen.b = (c4345 a b) := tc_inv a b (p14925 a b)
theorem p14927 : (c4374 a b) * TCGen.eval a b TCGen.B = (c4375 a b) := rfl
theorem p14929 : (c4375 a b) * TCGen.eval a b TCGen.a = (c4376 a b) := rfl
theorem p14931 : (c4376 a b) * TCGen.eval a b TCGen.B = (c4377 a b) := rfl
theorem p14932 : (c4377 a b) * TCGen.eval a b TCGen.b = (c4376 a b) := tc_inv a b (p14931 a b)
theorem p14933 : (c4377 a b) * TCGen.eval a b TCGen.B = (c4231 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14499 a b)) (p14511 a b)) (p14764 a b)) (p14634 a b)) (p14509 a b)) (p14859 a b)) (p14925 a b)) (p14927 a b)) (p14929 a b)) (p14931 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c99 a b)) (p14163 a b)) (p1432 a b)) (p14527 a b)) (p14469 a b)) (p14467 a b)) rfl
theorem p14934 : (c4231 a b) * TCGen.eval a b TCGen.b = (c4377 a b) := tc_inv a b (p14933 a b)
theorem p14935 : (c4257 a b) * TCGen.eval a b TCGen.a = (c4378 a b) := rfl
theorem p14936 : (c4378 a b) * TCGen.eval a b TCGen.A = (c4257 a b) := tc_inv a b (p14935 a b)
theorem p14938 : (c4268 a b) * TCGen.eval a b TCGen.B = (c4379 a b) := rfl
theorem p14939 : (c4379 a b) * TCGen.eval a b TCGen.b = (c4268 a b) := tc_inv a b (p14938 a b)
theorem p14941 : (c4257 a b) * TCGen.eval a b TCGen.B = (c4380 a b) := rfl
theorem p14942 : (c4380 a b) * TCGen.eval a b TCGen.b = (c4257 a b) := tc_inv a b (p14941 a b)
theorem p14944 : (c3165 a b) * TCGen.eval a b TCGen.b = (c4381 a b) := rfl
theorem p14947 : (c4270 a b) * TCGen.eval a b TCGen.b = (c4382 a b) := rfl
theorem p14950 : (c4304 a b) * TCGen.eval a b TCGen.a = (c4232 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c100 a b)) (p257 a b)) (p14735 a b)) (path_step a b (path_nil a b (c100 a b)) (p14469 a b)) rfl
theorem p14951 : (c4304 a b) = (c4259 a b) := tc_col_i a b (p14950 a b) (p14628 a b) rfl
theorem p14952 : (c4259 a b) = (c4304 a b) := tc_sym (p14951 a b)
theorem p14953 : (c4304 a b) = (c4259 a b) := tc_sym (p14952 a b)
theorem p14954 : (c4259 a b) = (c4304 a b) := tc_sym (p14953 a b)
theorem p14955 : (c4325 a b) = (c101 a b) := tc_col a b (p14954 a b) (p14804 a b) (p14736 a b)
theorem p14956 : (c101 a b) = (c4325 a b) := tc_sym (p14955 a b)
theorem p14957 : (c4325 a b) = (c101 a b) := tc_sym (p14956 a b)
theorem p14958 : (c101 a b) = (c4325 a b) := tc_sym (p14957 a b)
theorem p14959 : (c101 a b) * TCGen.eval a b TCGen.a = (c4259 a b) := tc_cong a b (p14958 a b) (p14803 a b) rfl
theorem p14960 : (c4259 a b) * TCGen.eval a b TCGen.A = (c101 a b) := tc_inv a b (p14959 a b)
theorem p14961 : (c101 a b) = (c4325 a b) := tc_sym (p14957 a b)
theorem p14962 : (c1072 a b) = (c4324 a b) := tc_col a b (p14961 a b) (p14507 a b) (p14802 a b)
theorem p14963 : (c4324 a b) = (c1072 a b) := tc_sym (p14962 a b)
theorem p14964 : (c1072 a b) = (c4324 a b) := tc_sym (p14963 a b)
theorem p14965 : (c4361 a b) = (c4323 a b) := tc_col a b (p14964 a b) (p14896 a b) (p14800 a b)
theorem p14966 : (c4323 a b) = (c4361 a b) := tc_sym (p14965 a b)
theorem p14967 : (c4361 a b) = (c4323 a b) := tc_sym (p14966 a b)
theorem p14968 : (c4323 a b) = (c4361 a b) := tc_sym (p14967 a b)
theorem p14969 : (c4323 a b) * TCGen.eval a b TCGen.a = (c1072 a b) := tc_cong a b (p14968 a b) (p14895 a b) rfl
theorem p14970 : (c1072 a b) * TCGen.eval a b TCGen.A = (c4323 a b) := tc_inv a b (p14969 a b)
theorem p14971 : (c4323 a b) = (c4361 a b) := tc_sym (p14967 a b)
theorem p14972 : (c4323 a b) * TCGen.eval a b TCGen.B = (c4360 a b) := tc_cong a b (p14971 a b) (p14894 a b) rfl
theorem p14974 : (c4259 a b) * TCGen.eval a b TCGen.b = (c4383 a b) := rfl
theorem p14976 : (c4383 a b) * TCGen.eval a b TCGen.a = (c4384 a b) := rfl
theorem p14978 : (c4384 a b) * TCGen.eval a b TCGen.a = (c4385 a b) := rfl
theorem p14979 : (c4385 a b) * TCGen.eval a b TCGen.A = (c4384 a b) := tc_inv a b (p14978 a b)
theorem p14980 : (c4385 a b) * TCGen.eval a b TCGen.b = (c4386 a b) := rfl
theorem p14981 : (c4386 a b) * TCGen.eval a b TCGen.B = (c4385 a b) := tc_inv a b (p14980 a b)
theorem p14982 : (c4386 a b) * TCGen.eval a b TCGen.a = (c4387 a b) := rfl
theorem p14984 : (c4387 a b) * TCGen.eval a b TCGen.a = (c4335 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p257 a b)) (p14959 a b)) (p14974 a b)) (p14976 a b)) (p14978 a b)) (p14980 a b)) (p14982 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p14528 a b)) (p1430 a b)) (p14838 a b)) (p14836 a b)) rfl
theorem p14986 : (c4307 a b) * TCGen.eval a b TCGen.a = (c1798 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p257 a b)) (p14959 a b)) (p14745 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p256 a b)) (p254 a b)) (p14175 a b)) (p14238 a b)) (p14225 a b)) (p5578 a b)) (p5576 a b)) (p5574 a b)) rfl
theorem p14988 : (c102 a b) * TCGen.eval a b TCGen.A = (c4388 a b) := rfl
theorem p14989 : (c4388 a b) * TCGen.eval a b TCGen.a = (c102 a b) := tc_inv a b (p14988 a b)
theorem p14990 : (c102 a b) * TCGen.eval a b TCGen.b = (c1071 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p257 a b)) (p259 a b)) (p14988 a b)) (p14989 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p257 a b)) (p14507 a b)) (p14970 a b)) (p14969 a b)) (p3179 a b)) (p3177 a b)) (p3176 a b)) rfl
theorem p14991 : (c4301 a b) = (c1071 a b) := tc_col a b rfl (p14727 a b) (p14990 a b)
theorem p14992 : (c1071 a b) = (c4301 a b) := tc_sym (p14991 a b)
theorem p14993 : (c4301 a b) = (c1071 a b) := tc_sym (p14992 a b)
theorem p14994 : (c1071 a b) = (c4301 a b) := tc_sym (p14993 a b)
theorem p14995 : (c1072 a b) = (c4302 a b) := tc_col a b (p14994 a b) (p3178 a b) (p14729 a b)
theorem p14996 : (c4302 a b) = (c1072 a b) := tc_sym (p14995 a b)
theorem p14997 : (c1071 a b) = (c4301 a b) := tc_sym (p14993 a b)
theorem p14998 : (c1071 a b) * TCGen.eval a b TCGen.B = (c102 a b) := tc_cong a b (p14997 a b) (p14728 a b) rfl
theorem p14999 : (c102 a b) * TCGen.eval a b TCGen.b = (c1071 a b) := tc_inv a b (p14998 a b)
theorem p15000 : (c1072 a b) = (c4302 a b) := tc_sym (p14996 a b)
theorem p15001 : (c1073 a b) = (c4303 a b) := tc_col a b (p15000 a b) (p3180 a b) (p14731 a b)
theorem p15002 : (c4303 a b) = (c1073 a b) := tc_sym (p15001 a b)
theorem p15003 : (c1073 a b) = (c4303 a b) := tc_sym (p15002 a b)
theorem p15004 : (c4188 a b) = (c4184 a b) := tc_col a b (p15003 a b) (p14349 a b) (p14733 a b)
theorem p15005 : (c4184 a b) = (c4188 a b) := tc_sym (p15004 a b)
theorem p15006 : (c4188 a b) = (c4184 a b) := tc_sym (p15005 a b)
theorem p15007 : (c4184 a b) = (c4188 a b) := tc_sym (p15006 a b)
theorem p15008 : (c4183 a b) = (c4187 a b) := tc_col a b (p15007 a b) (p14337 a b) (p14347 a b)
theorem p15009 : (c4187 a b) = (c4183 a b) := tc_sym (p15008 a b)
theorem p15010 : (c4184 a b) = (c4188 a b) := tc_sym (p15006 a b)
theorem p15011 : (c4184 a b) * TCGen.eval a b TCGen.B = (c1073 a b) := tc_cong a b (p15010 a b) (p14348 a b) rfl
theorem p15012 : (c1073 a b) * TCGen.eval a b TCGen.b = (c4184 a b) := tc_inv a b (p15011 a b)
theorem p15013 : (c4183 a b) = (c4187 a b) := tc_sym (p15009 a b)
theorem p15014 : (c4183 a b) * TCGen.eval a b TCGen.b = (c4186 a b) := tc_cong a b (p15013 a b) (p14345 a b) rfl
theorem p15015 : (c4186 a b) * TCGen.eval a b TCGen.B = (c4183 a b) := tc_inv a b (p15014 a b)
theorem p15016 : (c1071 a b) * TCGen.eval a b TCGen.a = (c4389 a b) := rfl
theorem p15017 : (c4389 a b) * TCGen.eval a b TCGen.A = (c1071 a b) := tc_inv a b (p15016 a b)
theorem p15018 : (c4389 a b) * TCGen.eval a b TCGen.b = (c4390 a b) := rfl
theorem p15020 : (c4390 a b) * TCGen.eval a b TCGen.b = (c4391 a b) := rfl
theorem p15022 : (c4391 a b) * TCGen.eval a b TCGen.a = (c4373 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p257 a b)) (p259 a b)) (p14999 a b)) (p15016 a b)) (p15018 a b)) (p15020 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p14528 a b)) (p1431 a b)) (p14505 a b)) (p14707 a b)) (p14924 a b)) rfl
theorem p15024 : (c4389 a b) * TCGen.eval a b TCGen.B = (c4392 a b) := rfl
theorem p15026 : (c4392 a b) * TCGen.eval a b TCGen.B = (c4393 a b) := rfl
theorem p15028 : (c4393 a b) * TCGen.eval a b TCGen.a = (c4382 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p257 a b)) (p14507 a b)) (p3179 a b)) (p15016 a b)) (p15024 a b)) (p15026 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p256 a b)) (p14163 a b)) (p14505 a b)) (p14658 a b)) (p14947 a b)) rfl
theorem p15030 : (c4230 a b) * TCGen.eval a b TCGen.a = (c4394 a b) := rfl
theorem p15032 : (c4394 a b) * TCGen.eval a b TCGen.a = (c4395 a b) := rfl
theorem p15033 : (c4395 a b) * TCGen.eval a b TCGen.A = (c4394 a b) := tc_inv a b (p15032 a b)
theorem p15034 : (c4395 a b) * TCGen.eval a b TCGen.b = (c4396 a b) := rfl
theorem p15035 : (c4396 a b) * TCGen.eval a b TCGen.B = (c4395 a b) := tc_inv a b (p15034 a b)
theorem p15046 : (c4378 a b) * TCGen.eval a b TCGen.a = (c3164 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p257 a b)) (p14959 a b)) (p14629 a b)) (p14631 a b)) (p14935 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p256 a b)) (p254 a b)) (p14175 a b)) (p14235 a b)) (p14302 a b)) (p14300 a b)) (p14298 a b)) (p10320 a b)) (p10318 a b)) (p10316 a b)) rfl
theorem p15047 : (c3164 a b) * TCGen.eval a b TCGen.A = (c4378 a b) := tc_inv a b (p15046 a b)
theorem p15048 : (c4383 a b) * TCGen.eval a b TCGen.A = (c4401 a b) := rfl
theorem p15049 : (c4401 a b) * TCGen.eval a b TCGen.a = (c4383 a b) := tc_inv a b (p15048 a b)
theorem p15050 : (c4384 a b) * TCGen.eval a b TCGen.b = (c4402 a b) := rfl
theorem p15051 : (c4402 a b) * TCGen.eval a b TCGen.B = (c4384 a b) := tc_inv a b (p15050 a b)
theorem p15052 : (c4402 a b) * TCGen.eval a b TCGen.A = (c4403 a b) := rfl
theorem p15053 : (c4403 a b) * TCGen.eval a b TCGen.a = (c4402 a b) := tc_inv a b (p15052 a b)
theorem p15054 : (c4402 a b) * TCGen.eval a b TCGen.a = (c4360 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p257 a b)) (p14959 a b)) (p14974 a b)) (p15048 a b)) (p15049 a b)) (p14976 a b)) (p15050 a b)) (p15052 a b)) (p15053 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p257 a b)) (p14507 a b)) (p14970 a b)) (p14798 a b)) (p14797 a b)) (p14972 a b)) rfl
theorem p15055 : (c4360 a b) * TCGen.eval a b TCGen.A = (c4402 a b) := tc_inv a b (p15054 a b)
theorem p15056 : (c4383 a b) * TCGen.eval a b TCGen.b = (c4404 a b) := rfl
theorem p15057 : (c4404 a b) * TCGen.eval a b TCGen.B = (c4383 a b) := tc_inv a b (p15056 a b)
theorem p15058 : (c4404 a b) * TCGen.eval a b TCGen.a = (c4405 a b) := rfl
theorem p15059 : (c4405 a b) * TCGen.eval a b TCGen.A = (c4404 a b) := tc_inv a b (p15058 a b)
theorem p15060 : (c4405 a b) * TCGen.eval a b TCGen.a = (c4406 a b) := rfl
theorem p15062 : (c4406 a b) * TCGen.eval a b TCGen.b = (c4407 a b) := rfl
theorem p15064 : (c4407 a b) * TCGen.eval a b TCGen.b = (c4408 a b) := rfl
theorem p15066 : (c4408 a b) * TCGen.eval a b TCGen.a = (c4409 a b) := rfl
theorem p15068 : (c4409 a b) * TCGen.eval a b TCGen.a = (c4410 a b) := rfl
theorem p15069 : (c4410 a b) * TCGen.eval a b TCGen.A = (c4409 a b) := tc_inv a b (p15068 a b)
theorem p15070 : (c4410 a b) * TCGen.eval a b TCGen.b = (c4411 a b) := rfl
theorem p15071 : (c4411 a b) * TCGen.eval a b TCGen.B = (c4410 a b) := tc_inv a b (p15070 a b)
theorem p15072 : (c4411 a b) * TCGen.eval a b TCGen.b = (c4190 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p257 a b)) (p14959 a b)) (p14974 a b)) (p15056 a b)) (p15058 a b)) (p15060 a b)) (p15062 a b)) (p15064 a b)) (p15066 a b)) (p15068 a b)) (p15070 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p14528 a b)) (p1431 a b)) (p14505 a b)) (p14355 a b)) rfl
theorem p15073 : (c4190 a b) * TCGen.eval a b TCGen.B = (c4411 a b) := tc_inv a b (p15072 a b)
theorem p15074 : (c1797 a b) * TCGen.eval a b TCGen.a = (c4412 a b) := rfl
theorem p15075 : (c4412 a b) * TCGen.eval a b TCGen.A = (c1797 a b) := tc_inv a b (p15074 a b)
theorem p15076 : (c4412 a b) * TCGen.eval a b TCGen.B = (c4413 a b) := rfl
theorem p15077 : (c4413 a b) * TCGen.eval a b TCGen.b = (c4412 a b) := tc_inv a b (p15076 a b)
theorem p15078 : (c4413 a b) * TCGen.eval a b TCGen.A = (c4414 a b) := rfl
theorem p15079 : (c4414 a b) * TCGen.eval a b TCGen.a = (c4413 a b) := tc_inv a b (p15078 a b)
theorem p15080 : (c4414 a b) * TCGen.eval a b TCGen.a = (c4388 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p257 a b)) (p14959 a b)) (p14745 a b)) (p14743 a b)) (p14742 a b)) (p14986 a b)) (p5572 a b)) (p5570 a b)) (p5569 a b)) (p15074 a b)) (p15076 a b)) (p15078 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p257 a b)) (p259 a b)) (p14988 a b)) rfl
theorem p15081 : (c4413 a b) = (c4388 a b) := tc_col a b rfl (p15079 a b) (p15080 a b)
theorem p15082 : (c4388 a b) = (c4413 a b) := tc_sym (p15081 a b)
theorem p15083 : (c4413 a b) = (c4388 a b) := tc_sym (p15082 a b)
theorem p15084 : (c4388 a b) = (c4413 a b) := tc_sym (p15083 a b)
theorem p15085 : (c4388 a b) * TCGen.eval a b TCGen.A = (c4414 a b) := tc_cong a b (p15084 a b) (p15078 a b) rfl
theorem p15086 : (c4414 a b) * TCGen.eval a b TCGen.a = (c4388 a b) := tc_inv a b (p15085 a b)
theorem p15087 : (c4388 a b) = (c4413 a b) := tc_sym (p15083 a b)
theorem p15088 : (c4388 a b) * TCGen.eval a b TCGen.b = (c4412 a b) := tc_cong a b (p15087 a b) (p15077 a b) rfl
theorem p15089 : (c4412 a b) * TCGen.eval a b TCGen.B = (c4388 a b) := tc_inv a b (p15088 a b)
theorem p15090 : (c4307 a b) * TCGen.eval a b TCGen.B = (c4415 a b) := rfl
theorem p15091 : (c4415 a b) * TCGen.eval a b TCGen.b = (c4307 a b) := tc_inv a b (p15090 a b)
theorem p15092 : (c4415 a b) * TCGen.eval a b TCGen.a = (c4416 a b) := rfl
theorem p15094 : (c4416 a b) * TCGen.eval a b TCGen.a = (c4417 a b) := rfl
theorem p15096 : (c4417 a b) * TCGen.eval a b TCGen.B = (c4418 a b) := rfl
theorem p15098 : (c4418 a b) * TCGen.eval a b TCGen.B = (c4419 a b) := rfl
theorem p15099 : (c4419 a b) * TCGen.eval a b TCGen.b = (c4418 a b) := tc_inv a b (p15098 a b)
theorem p15100 : (c4419 a b) * TCGen.eval a b TCGen.a = (c4420 a b) := rfl
theorem p15101 : (c4420 a b) * TCGen.eval a b TCGen.A = (c4419 a b) := tc_inv a b (p15100 a b)
theorem p15102 : (c4420 a b) * TCGen.eval a b TCGen.a = (c4421 a b) := rfl
theorem p15103 : (c4421 a b) * TCGen.eval a b TCGen.A = (c4420 a b) := tc_inv a b (p15102 a b)
theorem p15104 : (c4421 a b) * TCGen.eval a b TCGen.B = (c4310 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p257 a b)) (p14959 a b)) (p14745 a b)) (p15090 a b)) (p15092 a b)) (p15094 a b)) (p15096 a b)) (p15098 a b)) (p15100 a b)) (p15102 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p256 a b)) (p14163 a b)) (p14505 a b)) (p14355 a b)) (p14753 a b)) rfl
theorem p15105 : (c4310 a b) * TCGen.eval a b TCGen.b = (c4421 a b) := tc_inv a b (p15104 a b)
theorem p15106 : (c4412 a b) * TCGen.eval a b TCGen.a = (c4422 a b) := rfl
theorem p15107 : (c4422 a b) * TCGen.eval a b TCGen.A = (c4412 a b) := tc_inv a b (p15106 a b)
theorem p15108 : (c4422 a b) * TCGen.eval a b TCGen.b = (c4423 a b) := rfl
theorem p15110 : (c4423 a b) * TCGen.eval a b TCGen.A = (c4424 a b) := rfl
theorem p15112 : (c4424 a b) * TCGen.eval a b TCGen.b = (c4425 a b) := rfl
theorem p15113 : (c4425 a b) * TCGen.eval a b TCGen.B = (c4424 a b) := tc_inv a b (p15112 a b)
theorem p15114 : (c4425 a b) * TCGen.eval a b TCGen.a = (c4426 a b) := rfl
theorem p15115 : (c4426 a b) * TCGen.eval a b TCGen.A = (c4425 a b) := tc_inv a b (p15114 a b)
theorem p15116 : (c4426 a b) * TCGen.eval a b TCGen.b = (c4427 a b) := rfl
theorem p15117 : (c4427 a b) * TCGen.eval a b TCGen.B = (c4426 a b) := tc_inv a b (p15116 a b)
theorem p15118 : (c4427 a b) * TCGen.eval a b TCGen.A = (c4428 a b) := rfl
theorem p15119 : (c4428 a b) * TCGen.eval a b TCGen.a = (c4427 a b) := tc_inv a b (p15118 a b)
theorem p15120 : (c4428 a b) * TCGen.eval a b TCGen.b = (c4429 a b) := rfl
theorem p15121 : (c4429 a b) * TCGen.eval a b TCGen.B = (c4428 a b) := tc_inv a b (p15120 a b)
theorem p15122 : (c4429 a b) * TCGen.eval a b TCGen.a = (c4248 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p257 a b)) (p259 a b)) (p14988 a b)) (p15088 a b)) (p15106 a b)) (p15108 a b)) (p15110 a b)) (p15112 a b)) (p15114 a b)) (p15116 a b)) (p15118 a b)) (p15120 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p14528 a b)) (p14585 a b)) (p14593 a b)) rfl
theorem p15123 : (c4248 a b) * TCGen.eval a b TCGen.A = (c4429 a b) := tc_inv a b (p15122 a b)
theorem p15124 : (c4388 a b) * TCGen.eval a b TCGen.B = (c4430 a b) := rfl
theorem p15125 : (c4430 a b) * TCGen.eval a b TCGen.b = (c4388 a b) := tc_inv a b (p15124 a b)
theorem p15126 : (c4430 a b) * TCGen.eval a b TCGen.a = (c4431 a b) := rfl
theorem p15127 : (c4431 a b) * TCGen.eval a b TCGen.A = (c4430 a b) := tc_inv a b (p15126 a b)
theorem p15128 : (c4431 a b) * TCGen.eval a b TCGen.b = (c4432 a b) := rfl
theorem p15129 : (c4432 a b) * TCGen.eval a b TCGen.B = (c4431 a b) := tc_inv a b (p15128 a b)
theorem p15130 : (c4432 a b) * TCGen.eval a b TCGen.A = (c4433 a b) := rfl
theorem p15131 : (c4433 a b) * TCGen.eval a b TCGen.a = (c4432 a b) := tc_inv a b (p15130 a b)
theorem p15132 : (c4433 a b) * TCGen.eval a b TCGen.B = (c4434 a b) := rfl
theorem p15134 : (c4434 a b) * TCGen.eval a b TCGen.a = (c4435 a b) := rfl
theorem p15136 : (c4435 a b) * TCGen.eval a b TCGen.b = (c4436 a b) := rfl
theorem p15137 : (c4436 a b) * TCGen.eval a b TCGen.B = (c4435 a b) := tc_inv a b (p15136 a b)
theorem p15138 : (c4436 a b) * TCGen.eval a b TCGen.A = (c4437 a b) := rfl
theorem p15139 : (c4437 a b) * TCGen.eval a b TCGen.a = (c4436 a b) := tc_inv a b (p15138 a b)
theorem p15140 : (c4437 a b) * TCGen.eval a b TCGen.B = (c4267 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p257 a b)) (p259 a b)) (p14988 a b)) (p15124 a b)) (p15126 a b)) (p15128 a b)) (p15130 a b)) (p15132 a b)) (p15134 a b)) (p15136 a b)) (p15138 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p256 a b)) (p14499 a b)) (p14511 a b)) (p14649 a b)) rfl
theorem p15141 : (c4267 a b) * TCGen.eval a b TCGen.b = (c4437 a b) := tc_inv a b (p15140 a b)
theorem p15142 : (c4314 a b) * TCGen.eval a b TCGen.B = (c4318 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p257 a b)) (p14507 a b)) (p3179 a b)) (p14998 a b)) (p261 a b)) (p263 a b)) (p1330 a b)) (p1423 a b)) (p1425 a b)) (p14778 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c100 a b)) (p256 a b)) (p14163 a b)) (p1432 a b)) (p1430 a b)) (p14788 a b)) rfl
theorem p15143 : (c4314 a b) = (c4317 a b) := tc_col_i a b (p15142 a b) (p14786 a b) rfl
theorem p15144 : (c4317 a b) = (c4314 a b) := tc_sym (p15143 a b)
theorem p15145 : (c4314 a b) = (c4317 a b) := tc_sym (p15144 a b)
theorem p15146 : (c4313 a b) = (c4316 a b) := tc_col a b (p15145 a b) (p14776 a b) (p14784 a b)
theorem p15147 : (c4316 a b) = (c4313 a b) := tc_sym (p15146 a b)
theorem p15148 : (c4314 a b) = (c4317 a b) := tc_sym (p15144 a b)
theorem p15149 : (c4314 a b) * TCGen.eval a b TCGen.B = (c4318 a b) := tc_cong a b (p15148 a b) (p14785 a b) rfl
theorem p15150 : (c4318 a b) * TCGen.eval a b TCGen.b = (c4314 a b) := tc_inv a b (p15149 a b)
theorem p15151 : (c4313 a b) = (c4316 a b) := tc_sym (p15147 a b)
theorem p15152 : (c4313 a b) * TCGen.eval a b TCGen.b = (c4315 a b) := tc_cong a b (p15151 a b) (p14782 a b) rfl
theorem p15153 : (c4315 a b) * TCGen.eval a b TCGen.B = (c4313 a b) := tc_inv a b (p15152 a b)
theorem p15154 : (c103 a b) * TCGen.eval a b TCGen.a = (c4438 a b) := rfl
theorem p15155 : (c4438 a b) * TCGen.eval a b TCGen.A = (c103 a b) := tc_inv a b (p15154 a b)
theorem p15156 : (c507 a b) * TCGen.eval a b TCGen.a = (c4439 a b) := rfl
theorem p15157 : (c4439 a b) * TCGen.eval a b TCGen.A = (c507 a b) := tc_inv a b (p15156 a b)
theorem p15159 : (c4394 a b) * TCGen.eval a b TCGen.b = (c4440 a b) := rfl
theorem p15160 : (c4440 a b) * TCGen.eval a b TCGen.B = (c4394 a b) := tc_inv a b (p15159 a b)
theorem p15161 : (c4440 a b) * TCGen.eval a b TCGen.a = (c4441 a b) := rfl
theorem p15162 : (c4441 a b) * TCGen.eval a b TCGen.A = (c4440 a b) := tc_inv a b (p15161 a b)
theorem p15163 : (c4441 a b) * TCGen.eval a b TCGen.a = (c4442 a b) := rfl
theorem p15165 : (c4442 a b) * TCGen.eval a b TCGen.b = (c4322 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14629 a b)) (p14467 a b)) (p14465 a b)) (p15030 a b)) (p15159 a b)) (p15161 a b)) (p15163 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14507 a b)) (p14970 a b)) (p14798 a b)) rfl
theorem p15166 : (c4322 a b) * TCGen.eval a b TCGen.B = (c4442 a b) := tc_inv a b (p15165 a b)
theorem p15167 : (c3163 a b) * TCGen.eval a b TCGen.a = (c4443 a b) := rfl
theorem p15168 : (c4443 a b) * TCGen.eval a b TCGen.A = (c3163 a b) := tc_inv a b (p15167 a b)
theorem p15169 : (c4443 a b) * TCGen.eval a b TCGen.a = (c4444 a b) := rfl
theorem p15170 : (c4444 a b) * TCGen.eval a b TCGen.A = (c4443 a b) := tc_inv a b (p15169 a b)
theorem p15171 : (c4444 a b) * TCGen.eval a b TCGen.B = (c4414 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14629 a b)) (p14631 a b)) (p14935 a b)) (p15046 a b)) (p10314 a b)) (p15167 a b)) (p15169 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p259 a b)) (p14988 a b)) (p15085 a b)) rfl
theorem p15172 : (c4414 a b) * TCGen.eval a b TCGen.b = (c4444 a b) := tc_inv a b (p15171 a b)
theorem p15173 : (c4404 a b) * TCGen.eval a b TCGen.A = (c4445 a b) := rfl
theorem p15174 : (c4445 a b) * TCGen.eval a b TCGen.a = (c4404 a b) := tc_inv a b (p15173 a b)
theorem p15175 : (c4445 a b) * TCGen.eval a b TCGen.a = (c4415 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14974 a b)) (p15048 a b)) (p15049 a b)) (p15056 a b)) (p15173 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14745 a b)) (p14743 a b)) (p14742 a b)) (p15090 a b)) rfl
theorem p15176 : (c4404 a b) = (c4415 a b) := tc_col a b rfl (p15174 a b) (p15175 a b)
theorem p15177 : (c4415 a b) = (c4404 a b) := tc_sym (p15176 a b)
theorem p15178 : (c4404 a b) = (c4415 a b) := tc_sym (p15177 a b)
theorem p15179 : (c4405 a b) = (c4416 a b) := tc_col a b (p15178 a b) (p15058 a b) (p15092 a b)
theorem p15180 : (c4416 a b) = (c4405 a b) := tc_sym (p15179 a b)
theorem p15181 : (c4404 a b) = (c4415 a b) := tc_sym (p15177 a b)
theorem p15182 : (c4404 a b) * TCGen.eval a b TCGen.b = (c4307 a b) := tc_cong a b (p15181 a b) (p15091 a b) rfl
theorem p15183 : (c4307 a b) * TCGen.eval a b TCGen.B = (c4404 a b) := tc_inv a b (p15182 a b)
theorem p15184 : (c4405 a b) = (c4416 a b) := tc_sym (p15180 a b)
theorem p15185 : (c4406 a b) = (c4417 a b) := tc_col a b (p15184 a b) (p15060 a b) (p15094 a b)
theorem p15186 : (c4417 a b) = (c4406 a b) := tc_sym (p15185 a b)
theorem p15187 : (c4406 a b) = (c4417 a b) := tc_sym (p15186 a b)
theorem p15188 : (c4406 a b) * TCGen.eval a b TCGen.B = (c4418 a b) := tc_cong a b (p15187 a b) (p15096 a b) rfl
theorem p15189 : (c4418 a b) * TCGen.eval a b TCGen.b = (c4406 a b) := tc_inv a b (p15188 a b)
theorem p15190 : (c4405 a b) * TCGen.eval a b TCGen.b = (c4446 a b) := rfl
theorem p15192 : (c4446 a b) * TCGen.eval a b TCGen.b = (c4447 a b) := rfl
theorem p15193 : (c4447 a b) * TCGen.eval a b TCGen.B = (c4446 a b) := tc_inv a b (p15192 a b)
theorem p15194 : (c4447 a b) * TCGen.eval a b TCGen.a = (c1091 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14974 a b)) (p15056 a b)) (p15058 a b)) (p15190 a b)) (p15192 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14507 a b)) (p3179 a b)) (p3177 a b)) (p3220 a b)) (p3222 a b)) rfl
theorem p15195 : (c1091 a b) * TCGen.eval a b TCGen.A = (c4447 a b) := tc_inv a b (p15194 a b)
theorem p15196 : (c4405 a b) * TCGen.eval a b TCGen.B = (c4448 a b) := rfl
theorem p15197 : (c4448 a b) * TCGen.eval a b TCGen.b = (c4405 a b) := tc_inv a b (p15196 a b)
theorem p15198 : (c4448 a b) * TCGen.eval a b TCGen.B = (c4449 a b) := rfl
theorem p15199 : (c4449 a b) * TCGen.eval a b TCGen.b = (c4448 a b) := tc_inv a b (p15198 a b)
theorem p15200 : (c4449 a b) * TCGen.eval a b TCGen.a = (c1028 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14745 a b)) (p15183 a b)) (p15058 a b)) (p15196 a b)) (p15198 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p259 a b)) (p14999 a b)) (p3177 a b)) (p3175 a b)) (p3057 a b)) rfl
theorem p15201 : (c1028 a b) * TCGen.eval a b TCGen.A = (c4449 a b) := tc_inv a b (p15200 a b)
theorem p15202 : (c4245 a b) * TCGen.eval a b TCGen.a = (c4450 a b) := rfl
theorem p15204 : (c4450 a b) * TCGen.eval a b TCGen.a = (c4451 a b) := rfl
theorem p15206 : (c4451 a b) * TCGen.eval a b TCGen.B = (c4452 a b) := rfl
theorem p15208 : (c4452 a b) * TCGen.eval a b TCGen.a = (c4453 a b) := rfl
theorem p15210 : (c4453 a b) * TCGen.eval a b TCGen.a = (c4454 a b) := rfl
theorem p15211 : (c4454 a b) * TCGen.eval a b TCGen.A = (c4453 a b) := tc_inv a b (p15210 a b)
theorem p15212 : (c4454 a b) * TCGen.eval a b TCGen.a = (c4455 a b) := rfl
theorem p15213 : (c4455 a b) * TCGen.eval a b TCGen.A = (c4454 a b) := tc_inv a b (p15212 a b)
theorem p15214 : (c4455 a b) * TCGen.eval a b TCGen.B = (c4456 a b) := rfl
theorem p15215 : (c4456 a b) * TCGen.eval a b TCGen.b = (c4455 a b) := tc_inv a b (p15214 a b)
theorem p15216 : (c4456 a b) * TCGen.eval a b TCGen.a = (c4414 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14629 a b)) (p14468 a b)) (p14528 a b)) (p14585 a b)) (p15202 a b)) (p15204 a b)) (p15206 a b)) (p15208 a b)) (p15210 a b)) (p15212 a b)) (p15214 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p259 a b)) (p14988 a b)) (p15085 a b)) rfl
theorem p15217 : (c4414 a b) * TCGen.eval a b TCGen.A = (c4456 a b) := tc_inv a b (p15216 a b)
theorem p15218 : (c4231 a b) * TCGen.eval a b TCGen.A = (c4457 a b) := rfl
theorem p15219 : (c4457 a b) * TCGen.eval a b TCGen.a = (c4231 a b) := tc_inv a b (p15218 a b)
theorem p15220 : (c4230 a b) * TCGen.eval a b TCGen.b = (c4458 a b) := rfl
theorem p15221 : (c4458 a b) * TCGen.eval a b TCGen.B = (c4230 a b) := tc_inv a b (p15220 a b)
theorem p15222 : (c4458 a b) * TCGen.eval a b TCGen.A = (c4459 a b) := rfl
theorem p15223 : (c4459 a b) * TCGen.eval a b TCGen.a = (c4458 a b) := tc_inv a b (p15222 a b)
theorem p15224 : (c4458 a b) * TCGen.eval a b TCGen.a = (c4460 a b) := rfl
theorem p15225 : (c4460 a b) * TCGen.eval a b TCGen.A = (c4458 a b) := tc_inv a b (p15224 a b)
theorem p15226 : (c4460 a b) * TCGen.eval a b TCGen.b = (c4306 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14629 a b)) (p14467 a b)) (p15218 a b)) (p15219 a b)) (p14465 a b)) (p15220 a b)) (p15222 a b)) (p15223 a b)) (p15224 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14745 a b)) (p14743 a b)) (p14741 a b)) (p14740 a b)) rfl
theorem p15227 : (c4306 a b) * TCGen.eval a b TCGen.B = (c4460 a b) := tc_inv a b (p15226 a b)
theorem p15228 : (c4377 a b) * TCGen.eval a b TCGen.a = (c4461 a b) := rfl
theorem p15229 : (c4461 a b) * TCGen.eval a b TCGen.A = (c4377 a b) := tc_inv a b (p15228 a b)
theorem p15230 : (c4461 a b) * TCGen.eval a b TCGen.a = (c4462 a b) := rfl
theorem p15231 : (c4462 a b) * TCGen.eval a b TCGen.A = (c4461 a b) := tc_inv a b (p15230 a b)
theorem p15232 : (c4462 a b) * TCGen.eval a b TCGen.b = (c4463 a b) := rfl
theorem p15233 : (c4463 a b) * TCGen.eval a b TCGen.B = (c4462 a b) := tc_inv a b (p15232 a b)
theorem p15234 : (c4463 a b) * TCGen.eval a b TCGen.b = (c4464 a b) := rfl
theorem p15235 : (c4464 a b) * TCGen.eval a b TCGen.B = (c4463 a b) := tc_inv a b (p15234 a b)
theorem p15236 : (c4464 a b) * TCGen.eval a b TCGen.a = (c4465 a b) := rfl
theorem p15237 : (c4465 a b) * TCGen.eval a b TCGen.A = (c4464 a b) := tc_inv a b (p15236 a b)
theorem p15238 : (c4465 a b) * TCGen.eval a b TCGen.a = (c4466 a b) := rfl
theorem p15239 : (c4466 a b) * TCGen.eval a b TCGen.A = (c4465 a b) := tc_inv a b (p15238 a b)
theorem p15240 : (c4466 a b) * TCGen.eval a b TCGen.b = (c4467 a b) := rfl
theorem p15241 : (c4467 a b) * TCGen.eval a b TCGen.B = (c4466 a b) := tc_inv a b (p15240 a b)
theorem p15242 : (c4467 a b) * TCGen.eval a b TCGen.b = (c1149 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14629 a b)) (p14467 a b)) (p14934 a b)) (p15228 a b)) (p15230 a b)) (p15232 a b)) (p15234 a b)) (p15236 a b)) (p15238 a b)) (p15240 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14507 a b)) (p3179 a b)) (p3177 a b)) (p3391 a b)) rfl
theorem p15243 : (c1149 a b) * TCGen.eval a b TCGen.B = (c4467 a b) := tc_inv a b (p15242 a b)
theorem p15244 : (c4378 a b) * TCGen.eval a b TCGen.B = (c4468 a b) := rfl
theorem p15245 : (c4468 a b) * TCGen.eval a b TCGen.b = (c4378 a b) := tc_inv a b (p15244 a b)
theorem p15246 : (c4468 a b) * TCGen.eval a b TCGen.A = (c4469 a b) := rfl
theorem p15247 : (c4469 a b) * TCGen.eval a b TCGen.a = (c4468 a b) := tc_inv a b (p15246 a b)
theorem p15248 : (c4468 a b) * TCGen.eval a b TCGen.a = (c4470 a b) := rfl
theorem p15249 : (c4470 a b) * TCGen.eval a b TCGen.A = (c4468 a b) := tc_inv a b (p15248 a b)
theorem p15250 : (c4470 a b) * TCGen.eval a b TCGen.B = (c4471 a b) := rfl
theorem p15251 : (c4471 a b) * TCGen.eval a b TCGen.b = (c4470 a b) := tc_inv a b (p15250 a b)
theorem p15252 : (c4471 a b) * TCGen.eval a b TCGen.A = (c4472 a b) := rfl
theorem p15253 : (c4472 a b) * TCGen.eval a b TCGen.a = (c4471 a b) := tc_inv a b (p15252 a b)
theorem p15254 : (c4472 a b) * TCGen.eval a b TCGen.a = (c4401 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14629 a b)) (p14631 a b)) (p14618 a b)) (p14617 a b)) (p14935 a b)) (p15244 a b)) (p15246 a b)) (p15247 a b)) (p15248 a b)) (p15250 a b)) (p15252 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14974 a b)) (p15048 a b)) rfl
theorem p15255 : (c4471 a b) = (c4401 a b) := tc_col a b rfl (p15253 a b) (p15254 a b)
theorem p15256 : (c4401 a b) = (c4471 a b) := tc_sym (p15255 a b)
theorem p15257 : (c4471 a b) = (c4401 a b) := tc_sym (p15256 a b)
theorem p15261 : (c4401 a b) = (c4471 a b) := tc_sym (p15257 a b)
theorem p15262 : (c4401 a b) * TCGen.eval a b TCGen.b = (c4470 a b) := tc_cong a b (p15261 a b) (p15251 a b) rfl
theorem p15264 : (c4380 a b) * TCGen.eval a b TCGen.a = (c4473 a b) := rfl
theorem p15266 : (c4473 a b) * TCGen.eval a b TCGen.a = (c4474 a b) := rfl
theorem p15268 : (c4474 a b) * TCGen.eval a b TCGen.B = (c4475 a b) := rfl
theorem p15270 : (c4475 a b) * TCGen.eval a b TCGen.B = (c4476 a b) := rfl
theorem p15271 : (c4476 a b) * TCGen.eval a b TCGen.b = (c4475 a b) := tc_inv a b (p15270 a b)
theorem p15272 : (c4476 a b) * TCGen.eval a b TCGen.a = (c4477 a b) := rfl
theorem p15274 : (c4477 a b) * TCGen.eval a b TCGen.a = (c4478 a b) := rfl
theorem p15276 : (c4478 a b) * TCGen.eval a b TCGen.B = (c1148 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14629 a b)) (p14631 a b)) (p14941 a b)) (p15264 a b)) (p15266 a b)) (p15268 a b)) (p15270 a b)) (p15272 a b)) (p15274 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p259 a b)) (p14999 a b)) (p3177 a b)) (p3391 a b)) (p3389 a b)) rfl
theorem p15277 : (c1148 a b) * TCGen.eval a b TCGen.b = (c4478 a b) := tc_inv a b (p15276 a b)
theorem p15278 : (c4384 a b) * TCGen.eval a b TCGen.B = (c4479 a b) := rfl
theorem p15279 : (c4479 a b) * TCGen.eval a b TCGen.b = (c4384 a b) := tc_inv a b (p15278 a b)
theorem p15280 : (c4479 a b) * TCGen.eval a b TCGen.a = (c4480 a b) := rfl
theorem p15281 : (c4480 a b) * TCGen.eval a b TCGen.A = (c4479 a b) := tc_inv a b (p15280 a b)
theorem p15282 : (c4480 a b) * TCGen.eval a b TCGen.b = (c4481 a b) := rfl
theorem p15283 : (c4481 a b) * TCGen.eval a b TCGen.B = (c4480 a b) := tc_inv a b (p15282 a b)
theorem p15284 : (c4481 a b) * TCGen.eval a b TCGen.a = (c4482 a b) := rfl
theorem p15285 : (c4482 a b) * TCGen.eval a b TCGen.A = (c4481 a b) := tc_inv a b (p15284 a b)
theorem p15286 : (c4482 a b) * TCGen.eval a b TCGen.B = (c4483 a b) := rfl
theorem p15287 : (c4483 a b) * TCGen.eval a b TCGen.b = (c4482 a b) := tc_inv a b (p15286 a b)
theorem p15288 : (c4483 a b) * TCGen.eval a b TCGen.a = (c4484 a b) := rfl
theorem p15289 : (c4484 a b) * TCGen.eval a b TCGen.A = (c4483 a b) := tc_inv a b (p15288 a b)
theorem p15290 : (c4484 a b) * TCGen.eval a b TCGen.b = (c4485 a b) := rfl
theorem p15291 : (c4485 a b) * TCGen.eval a b TCGen.B = (c4484 a b) := tc_inv a b (p15290 a b)
theorem p15292 : (c4485 a b) * TCGen.eval a b TCGen.a = (c4486 a b) := rfl
theorem p15293 : (c4486 a b) * TCGen.eval a b TCGen.A = (c4485 a b) := tc_inv a b (p15292 a b)
theorem p15294 : (c4486 a b) * TCGen.eval a b TCGen.B = (c4487 a b) := rfl
theorem p15295 : (c4487 a b) * TCGen.eval a b TCGen.b = (c4486 a b) := tc_inv a b (p15294 a b)
theorem p15296 : (c4487 a b) * TCGen.eval a b TCGen.a = (c4430 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14974 a b)) (p14976 a b)) (p15278 a b)) (p15280 a b)) (p15282 a b)) (p15284 a b)) (p15286 a b)) (p15288 a b)) (p15290 a b)) (p15292 a b)) (p15294 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p259 a b)) (p14988 a b)) (p15124 a b)) rfl
theorem p15297 : (c4430 a b) * TCGen.eval a b TCGen.A = (c4487 a b) := tc_inv a b (p15296 a b)
theorem p15298 : (c4470 a b) * TCGen.eval a b TCGen.a = (c4488 a b) := rfl
theorem p15300 : (c4488 a b) * TCGen.eval a b TCGen.b = (c4489 a b) := rfl
theorem p15301 : (c4489 a b) * TCGen.eval a b TCGen.B = (c4488 a b) := tc_inv a b (p15300 a b)
theorem p15302 : (c4489 a b) * TCGen.eval a b TCGen.A = (c4490 a b) := rfl
theorem p15303 : (c4490 a b) * TCGen.eval a b TCGen.a = (c4489 a b) := tc_inv a b (p15302 a b)
theorem p15304 : (c4490 a b) * TCGen.eval a b TCGen.b = (c4491 a b) := rfl
theorem p15306 : (c4491 a b) * TCGen.eval a b TCGen.a = (c4492 a b) := rfl
theorem p15307 : (c4492 a b) * TCGen.eval a b TCGen.A = (c4491 a b) := tc_inv a b (p15306 a b)
theorem p15308 : (c4492 a b) * TCGen.eval a b TCGen.b = (c4493 a b) := rfl
theorem p15309 : (c4493 a b) * TCGen.eval a b TCGen.B = (c4492 a b) := tc_inv a b (p15308 a b)
theorem p15310 : (c4493 a b) * TCGen.eval a b TCGen.A = (c4202 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14974 a b)) (p15048 a b)) (p15262 a b)) (p15298 a b)) (p15300 a b)) (p15302 a b)) (p15304 a b)) (p15306 a b)) (p15308 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14507 a b)) (p3180 a b)) (p3182 a b)) (p14393 a b)) (p14391 a b)) rfl
theorem p15311 : (c4202 a b) * TCGen.eval a b TCGen.a = (c4493 a b) := tc_inv a b (p15310 a b)
theorem p15312 : (c4401 a b) * TCGen.eval a b TCGen.B = (c4494 a b) := rfl
theorem p15314 : (c4494 a b) * TCGen.eval a b TCGen.a = (c4495 a b) := rfl
theorem p15316 : (c4495 a b) * TCGen.eval a b TCGen.b = (c4496 a b) := rfl
theorem p15318 : (c4496 a b) * TCGen.eval a b TCGen.A = (c4497 a b) := rfl
theorem p15319 : (c4497 a b) * TCGen.eval a b TCGen.a = (c4496 a b) := tc_inv a b (p15318 a b)
theorem p15320 : (c4497 a b) * TCGen.eval a b TCGen.B = (c4498 a b) := rfl
theorem p15322 : (c4498 a b) * TCGen.eval a b TCGen.a = (c4499 a b) := rfl
theorem p15323 : (c4499 a b) * TCGen.eval a b TCGen.A = (c4498 a b) := tc_inv a b (p15322 a b)
theorem p15324 : (c4499 a b) * TCGen.eval a b TCGen.b = (c4500 a b) := rfl
theorem p15325 : (c4500 a b) * TCGen.eval a b TCGen.B = (c4499 a b) := tc_inv a b (p15324 a b)
theorem p15326 : (c4500 a b) * TCGen.eval a b TCGen.A = (c1131 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14974 a b)) (p15048 a b)) (p15312 a b)) (p15314 a b)) (p15316 a b)) (p15318 a b)) (p15320 a b)) (p15322 a b)) (p15324 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p259 a b)) (p261 a b)) (p263 a b)) (p3316 a b)) (p3351 a b)) rfl
theorem p15327 : (c1131 a b) * TCGen.eval a b TCGen.a = (c4500 a b) := tc_inv a b (p15326 a b)
theorem p15328 : (c1798 a b) * TCGen.eval a b TCGen.b = (c4501 a b) := rfl
theorem p15329 : (c4501 a b) * TCGen.eval a b TCGen.B = (c1798 a b) := tc_inv a b (p15328 a b)
theorem p15330 : (c4501 a b) * TCGen.eval a b TCGen.b = (c4502 a b) := rfl
theorem p15331 : (c4502 a b) * TCGen.eval a b TCGen.B = (c4501 a b) := tc_inv a b (p15330 a b)
theorem p15332 : (c4502 a b) * TCGen.eval a b TCGen.b = (c4503 a b) := rfl
theorem p15333 : (c4503 a b) * TCGen.eval a b TCGen.B = (c4502 a b) := tc_inv a b (p15332 a b)
theorem p15334 : (c4503 a b) * TCGen.eval a b TCGen.a = (c4504 a b) := rfl
theorem p15336 : (c4504 a b) * TCGen.eval a b TCGen.b = (c4505 a b) := rfl
theorem p15338 : (c4505 a b) * TCGen.eval a b TCGen.b = (c4430 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14974 a b)) (p15056 a b)) (p15182 a b)) (p14986 a b)) (p15328 a b)) (p15330 a b)) (p15332 a b)) (p15334 a b)) (p15336 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14507 a b)) (p3179 a b)) (p14998 a b)) (p14988 a b)) (p15124 a b)) rfl
theorem p15339 : (c4430 a b) * TCGen.eval a b TCGen.B = (c4505 a b) := tc_inv a b (p15338 a b)
theorem p15340 : (c4479 a b) * TCGen.eval a b TCGen.B = (c4506 a b) := rfl
theorem p15342 : (c4506 a b) * TCGen.eval a b TCGen.B = (c4507 a b) := rfl
theorem p15343 : (c4507 a b) * TCGen.eval a b TCGen.b = (c4506 a b) := tc_inv a b (p15342 a b)
theorem p15344 : (c4507 a b) * TCGen.eval a b TCGen.a = (c4508 a b) := rfl
theorem p15345 : (c4508 a b) * TCGen.eval a b TCGen.A = (c4507 a b) := tc_inv a b (p15344 a b)
theorem p15346 : (c4508 a b) * TCGen.eval a b TCGen.B = (c4509 a b) := rfl
theorem p15347 : (c4509 a b) * TCGen.eval a b TCGen.b = (c4508 a b) := tc_inv a b (p15346 a b)
theorem p15348 : (c4509 a b) * TCGen.eval a b TCGen.B = (c4510 a b) := rfl
theorem p15349 : (c4510 a b) * TCGen.eval a b TCGen.b = (c4509 a b) := tc_inv a b (p15348 a b)
theorem p15350 : (c4510 a b) * TCGen.eval a b TCGen.B = (c4323 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p14959 a b)) (p14745 a b)) (p15183 a b)) (p15057 a b)) (p14976 a b)) (p15278 a b)) (p15340 a b)) (p15342 a b)) (p15344 a b)) (p15346 a b)) (p15348 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c101 a b)) (p259 a b)) (p14999 a b)) (p3178 a b)) (p14970 a b)) rfl
theorem p15351 : (c4323 a b) * TCGen.eval a b TCGen.b = (c4510 a b) := tc_inv a b (p15350 a b)
theorem p15352 : (c1797 a b) * TCGen.eval a b TCGen.B = (c4511 a b) := rfl
theorem p15353 : (c4511 a b) * TCGen.eval a b TCGen.b = (c1797 a b) := tc_inv a b (p15352 a b)
theorem p15355 : (c4360 a b) * TCGen.eval a b TCGen.B = (c4512 a b) := rfl
theorem p15356 : (c4512 a b) * TCGen.eval a b TCGen.b = (c4360 a b) := tc_inv a b (p15355 a b)
theorem p15358 : (c4402 a b) * TCGen.eval a b TCGen.b = (c4513 a b) := rfl
theorem p15359 : (c4513 a b) * TCGen.eval a b TCGen.B = (c4402 a b) := tc_inv a b (p15358 a b)
theorem p15361 : (c4412 a b) * TCGen.eval a b TCGen.b = (c4514 a b) := rfl
theorem p15364 : (c4438 a b) * TCGen.eval a b TCGen.a = (c4388 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c102 a b)) (p261 a b)) (p15154 a b)) (path_step a b (path_nil a b (c102 a b)) (p14988 a b)) rfl
theorem p15365 : (c4438 a b) = (c4414 a b) := tc_col_i a b (p15364 a b) (p15085 a b) rfl
theorem p15366 : (c4414 a b) = (c4438 a b) := tc_sym (p15365 a b)
theorem p15367 : (c4438 a b) = (c4414 a b) := tc_sym (p15366 a b)
theorem p15368 : (c4414 a b) = (c4438 a b) := tc_sym (p15367 a b)
theorem p15369 : (c4456 a b) = (c103 a b) := tc_col a b (p15368 a b) (p15217 a b) (p15155 a b)
theorem p15370 : (c103 a b) = (c4456 a b) := tc_sym (p15369 a b)
theorem p15371 : (c4456 a b) = (c103 a b) := tc_sym (p15370 a b)
theorem p15372 : (c103 a b) = (c4456 a b) := tc_sym (p15371 a b)
theorem p15373 : (c103 a b) * TCGen.eval a b TCGen.a = (c4414 a b) := tc_cong a b (p15372 a b) (p15216 a b) rfl
theorem p15374 : (c4414 a b) * TCGen.eval a b TCGen.A = (c103 a b) := tc_inv a b (p15373 a b)
theorem p15375 : (c103 a b) = (c4456 a b) := tc_sym (p15371 a b)
theorem p15376 : (c506 a b) = (c4455 a b) := tc_col a b (p15375 a b) (p2713 a b) (p15215 a b)
theorem p15377 : (c4455 a b) = (c506 a b) := tc_sym (p15376 a b)
theorem p15378 : (c506 a b) = (c4455 a b) := tc_sym (p15377 a b)
theorem p15379 : (c1101 a b) = (c4454 a b) := tc_col a b (p15378 a b) (p3268 a b) (p15213 a b)
theorem p15380 : (c4454 a b) = (c1101 a b) := tc_sym (p15379 a b)
theorem p15381 : (c1101 a b) = (c4454 a b) := tc_sym (p15380 a b)
theorem p15382 : (c1101 a b) * TCGen.eval a b TCGen.A = (c4453 a b) := tc_cong a b (p15381 a b) (p15211 a b) rfl
theorem p15383 : (c4453 a b) * TCGen.eval a b TCGen.a = (c1101 a b) := tc_inv a b (p15382 a b)
theorem p15384 : (c4444 a b) * TCGen.eval a b TCGen.a = (c3162 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p261 a b)) (p15373 a b)) (p15172 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p260 a b)) (p258 a b)) (p14469 a b)) (p14631 a b)) (p14618 a b)) (p10316 a b)) (p10314 a b)) (p10312 a b)) rfl
theorem p15385 : (c4444 a b) = (c3230 a b) := tc_col_i a b (p15384 a b) (p10518 a b) rfl
theorem p15386 : (c3230 a b) = (c4444 a b) := tc_sym (p15385 a b)
theorem p15387 : (c4444 a b) = (c3230 a b) := tc_sym (p15386 a b)
theorem p15388 : (c3230 a b) = (c4444 a b) := tc_sym (p15387 a b)
theorem p15389 : (c3230 a b) * TCGen.eval a b TCGen.A = (c4443 a b) := tc_cong a b (p15388 a b) (p15170 a b) rfl
theorem p15390 : (c4443 a b) * TCGen.eval a b TCGen.a = (c3230 a b) := tc_inv a b (p15389 a b)
theorem p15391 : (c3230 a b) = (c4444 a b) := tc_sym (p15387 a b)
theorem p15392 : (c3230 a b) * TCGen.eval a b TCGen.B = (c4414 a b) := tc_cong a b (p15391 a b) (p15171 a b) rfl
theorem p15393 : (c4414 a b) * TCGen.eval a b TCGen.b = (c3230 a b) := tc_inv a b (p15392 a b)
theorem p15394 : (c4414 a b) * TCGen.eval a b TCGen.B = (c4515 a b) := rfl
theorem p15395 : (c4515 a b) * TCGen.eval a b TCGen.b = (c4414 a b) := tc_inv a b (p15394 a b)
theorem p15396 : (c4515 a b) * TCGen.eval a b TCGen.a = (c4516 a b) := rfl
theorem p15397 : (c4516 a b) * TCGen.eval a b TCGen.A = (c4515 a b) := tc_inv a b (p15396 a b)
theorem p15398 : (c4516 a b) * TCGen.eval a b TCGen.a = (c4517 a b) := rfl
theorem p15399 : (c4517 a b) * TCGen.eval a b TCGen.A = (c4516 a b) := tc_inv a b (p15398 a b)
theorem p15400 : (c4517 a b) * TCGen.eval a b TCGen.B = (c4518 a b) := rfl
theorem p15402 : (c4518 a b) * TCGen.eval a b TCGen.a = (c4519 a b) := rfl
theorem p15404 : (c4519 a b) * TCGen.eval a b TCGen.a = (c1148 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p261 a b)) (p15373 a b)) (p15394 a b)) (p15396 a b)) (p15398 a b)) (p15400 a b)) (p15402 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p14999 a b)) (p3177 a b)) (p3391 a b)) (p3389 a b)) rfl
theorem p15405 : (c1148 a b) * TCGen.eval a b TCGen.A = (c4519 a b) := tc_inv a b (p15404 a b)
theorem p15406 : (c2375 a b) * TCGen.eval a b TCGen.b = (c4520 a b) := rfl
theorem p15408 : (c4520 a b) * TCGen.eval a b TCGen.a = (c4512 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p261 a b)) (p2713 a b)) (p1424 a b)) (p1494 a b)) (p7620 a b)) (p15406 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p260 a b)) (p14507 a b)) (p14970 a b)) (p14972 a b)) (p15355 a b)) rfl
theorem p15409 : (c4512 a b) * TCGen.eval a b TCGen.A = (c4520 a b) := tc_inv a b (p15408 a b)
theorem p15410 : (c1924 a b) * TCGen.eval a b TCGen.B = (c4521 a b) := rfl
theorem p15411 : (c4521 a b) * TCGen.eval a b TCGen.b = (c1924 a b) := tc_inv a b (p15410 a b)
theorem p15412 : (c4521 a b) * TCGen.eval a b TCGen.a = (c4509 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p261 a b)) (p263 a b)) (p1330 a b)) (p1494 a b)) (p6005 a b)) (p15410 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p14999 a b)) (p3178 a b)) (p14970 a b)) (p15351 a b)) (p15349 a b)) rfl
theorem p15414 : (c4422 a b) * TCGen.eval a b TCGen.a = (c1796 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p261 a b)) (p15373 a b)) (p15086 a b)) (p15088 a b)) (p15106 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p260 a b)) (p258 a b)) (p14469 a b)) (p14628 a b)) (p14745 a b)) (p14743 a b)) (p14741 a b)) (p5574 a b)) (p5572 a b)) (p5570 a b)) rfl
theorem p15415 : (c4422 a b) = (c1881 a b) := tc_col_i a b (p15414 a b) (p5822 a b) rfl
theorem p15416 : (c1881 a b) = (c4422 a b) := tc_sym (p15415 a b)
theorem p15417 : (c4422 a b) = (c1881 a b) := tc_sym (p15416 a b)
theorem p15418 : (c1881 a b) = (c4422 a b) := tc_sym (p15417 a b)
theorem p15419 : (c1881 a b) * TCGen.eval a b TCGen.A = (c4412 a b) := tc_cong a b (p15418 a b) (p15107 a b) rfl
theorem p15420 : (c4412 a b) * TCGen.eval a b TCGen.a = (c1881 a b) := tc_inv a b (p15419 a b)
theorem p15421 : (c1881 a b) = (c4422 a b) := tc_sym (p15417 a b)
theorem p15422 : (c1880 a b) = (c4423 a b) := tc_col a b (p15421 a b) (p5820 a b) (p15108 a b)
theorem p15423 : (c4423 a b) = (c1880 a b) := tc_sym (p15422 a b)
theorem p15424 : (c1880 a b) = (c4423 a b) := tc_sym (p15423 a b)
theorem p15425 : (c1880 a b) * TCGen.eval a b TCGen.A = (c4424 a b) := tc_cong a b (p15424 a b) (p15110 a b) rfl
theorem p15426 : (c4424 a b) * TCGen.eval a b TCGen.a = (c1880 a b) := tc_inv a b (p15425 a b)
theorem p15427 : (c4431 a b) * TCGen.eval a b TCGen.a = (c4522 a b) := rfl
theorem p15428 : (c4522 a b) * TCGen.eval a b TCGen.A = (c4431 a b) := tc_inv a b (p15427 a b)
theorem p15429 : (c4522 a b) * TCGen.eval a b TCGen.a = (c4523 a b) := rfl
theorem p15430 : (c4523 a b) * TCGen.eval a b TCGen.A = (c4522 a b) := tc_inv a b (p15429 a b)
theorem p15431 : (c4523 a b) * TCGen.eval a b TCGen.B = (c4524 a b) := rfl
theorem p15432 : (c4524 a b) * TCGen.eval a b TCGen.b = (c4523 a b) := tc_inv a b (p15431 a b)
theorem p15433 : (c4524 a b) * TCGen.eval a b TCGen.a = (c4525 a b) := rfl
theorem p15434 : (c4525 a b) * TCGen.eval a b TCGen.A = (c4524 a b) := tc_inv a b (p15433 a b)
theorem p15435 : (c4525 a b) * TCGen.eval a b TCGen.a = (c4526 a b) := rfl
theorem p15436 : (c4526 a b) * TCGen.eval a b TCGen.A = (c4525 a b) := tc_inv a b (p15435 a b)
theorem p15437 : (c4526 a b) * TCGen.eval a b TCGen.a = (c4527 a b) := rfl
theorem p15438 : (c4527 a b) * TCGen.eval a b TCGen.A = (c4526 a b) := tc_inv a b (p15437 a b)
theorem p15439 : (c4527 a b) * TCGen.eval a b TCGen.B = (c4528 a b) := rfl
theorem p15440 : (c4528 a b) * TCGen.eval a b TCGen.b = (c4527 a b) := tc_inv a b (p15439 a b)
theorem p15441 : (c4528 a b) * TCGen.eval a b TCGen.a = (c1149 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p261 a b)) (p15373 a b)) (p15086 a b)) (p15124 a b)) (p15126 a b)) (p15427 a b)) (p15429 a b)) (p15431 a b)) (p15433 a b)) (p15435 a b)) (p15437 a b)) (p15439 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p14999 a b)) (p3177 a b)) (p3391 a b)) rfl
theorem p15442 : (c1149 a b) * TCGen.eval a b TCGen.A = (c4528 a b) := tc_inv a b (p15441 a b)
theorem p15443 : (c3228 a b) * TCGen.eval a b TCGen.a = (c4529 a b) := rfl
theorem p15445 : (c4529 a b) * TCGen.eval a b TCGen.b = (c4530 a b) := rfl
theorem p15447 : (c4530 a b) * TCGen.eval a b TCGen.b = (c4531 a b) := rfl
theorem p15449 : (c4531 a b) * TCGen.eval a b TCGen.a = (c4532 a b) := rfl
theorem p15450 : (c4532 a b) * TCGen.eval a b TCGen.A = (c4531 a b) := tc_inv a b (p15449 a b)
theorem p15451 : (c4532 a b) * TCGen.eval a b TCGen.a = (c4533 a b) := rfl
theorem p15452 : (c4533 a b) * TCGen.eval a b TCGen.A = (c4532 a b) := tc_inv a b (p15451 a b)
theorem p15453 : (c4533 a b) * TCGen.eval a b TCGen.b = (c4442 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p261 a b)) (p15373 a b)) (p15393 a b)) (p10516 a b)) (p10514 a b)) (p15443 a b)) (p15445 a b)) (p15447 a b)) (p15449 a b)) (p15451 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p260 a b)) (p14507 a b)) (p14970 a b)) (p14798 a b)) (p15166 a b)) rfl
theorem p15454 : (c4442 a b) * TCGen.eval a b TCGen.B = (c4533 a b) := tc_inv a b (p15453 a b)
theorem p15455 : (c4515 a b) * TCGen.eval a b TCGen.A = (c4534 a b) := rfl
theorem p15456 : (c4534 a b) * TCGen.eval a b TCGen.a = (c4515 a b) := tc_inv a b (p15455 a b)
theorem p15457 : (c4516 a b) * TCGen.eval a b TCGen.B = (c4535 a b) := rfl
theorem p15458 : (c4535 a b) * TCGen.eval a b TCGen.b = (c4516 a b) := tc_inv a b (p15457 a b)
theorem p15459 : (c4535 a b) * TCGen.eval a b TCGen.A = (c4536 a b) := rfl
theorem p15460 : (c4536 a b) * TCGen.eval a b TCGen.a = (c4535 a b) := tc_inv a b (p15459 a b)
theorem p15461 : (c4535 a b) * TCGen.eval a b TCGen.a = (c1102 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p261 a b)) (p15373 a b)) (p15394 a b)) (p15455 a b)) (p15456 a b)) (p15396 a b)) (p15457 a b)) (p15459 a b)) (p15460 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p261 a b)) (p2713 a b)) (p3268 a b)) (p15382 a b)) (p15383 a b)) (p3272 a b)) rfl
theorem p15462 : (c1102 a b) * TCGen.eval a b TCGen.A = (c4535 a b) := tc_inv a b (p15461 a b)
theorem p15463 : (c4515 a b) * TCGen.eval a b TCGen.B = (c4537 a b) := rfl
theorem p15464 : (c4537 a b) * TCGen.eval a b TCGen.b = (c4515 a b) := tc_inv a b (p15463 a b)
theorem p15465 : (c4537 a b) * TCGen.eval a b TCGen.a = (c4538 a b) := rfl
theorem p15467 : (c4538 a b) * TCGen.eval a b TCGen.a = (c4539 a b) := rfl
theorem p15469 : (c4539 a b) * TCGen.eval a b TCGen.B = (c4540 a b) := rfl
theorem p15471 : (c4540 a b) * TCGen.eval a b TCGen.B = (c4541 a b) := rfl
theorem p15473 : (c4541 a b) * TCGen.eval a b TCGen.a = (c4542 a b) := rfl
theorem p15474 : (c4542 a b) * TCGen.eval a b TCGen.A = (c4541 a b) := tc_inv a b (p15473 a b)
theorem p15475 : (c4542 a b) * TCGen.eval a b TCGen.a = (c4543 a b) := rfl
theorem p15477 : (c4543 a b) * TCGen.eval a b TCGen.B = (c4544 a b) := rfl
theorem p15479 : (c4544 a b) * TCGen.eval a b TCGen.B = (c4322 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p261 a b)) (p15373 a b)) (p15394 a b)) (p15463 a b)) (p15465 a b)) (p15467 a b)) (p15469 a b)) (p15471 a b)) (p15473 a b)) (p15475 a b)) (p15477 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p14999 a b)) (p3178 a b)) (p14970 a b)) (p14798 a b)) rfl
theorem p15480 : (c4322 a b) * TCGen.eval a b TCGen.b = (c4544 a b) := tc_inv a b (p15479 a b)
theorem p15481 : (c4314 a b) * TCGen.eval a b TCGen.a = (c4545 a b) := rfl
theorem p15482 : (c4545 a b) * TCGen.eval a b TCGen.A = (c4314 a b) := tc_inv a b (p15481 a b)
theorem p15483 : (c4545 a b) * TCGen.eval a b TCGen.b = (c4546 a b) := rfl
theorem p15485 : (c4546 a b) * TCGen.eval a b TCGen.a = (c4547 a b) := rfl
theorem p15487 : (c4547 a b) * TCGen.eval a b TCGen.B = (c4548 a b) := rfl
theorem p15489 : (c4548 a b) * TCGen.eval a b TCGen.a = (c4549 a b) := rfl
theorem p15491 : (c4549 a b) * TCGen.eval a b TCGen.b = (c4550 a b) := rfl
theorem p15492 : (c4550 a b) * TCGen.eval a b TCGen.B = (c4549 a b) := tc_inv a b (p15491 a b)
theorem p15493 : (c4550 a b) * TCGen.eval a b TCGen.a = (c4551 a b) := rfl
theorem p15494 : (c4551 a b) * TCGen.eval a b TCGen.A = (c4550 a b) := tc_inv a b (p15493 a b)
theorem p15495 : (c4551 a b) * TCGen.eval a b TCGen.B = (c4552 a b) := rfl
theorem p15496 : (c4552 a b) * TCGen.eval a b TCGen.b = (c4551 a b) := tc_inv a b (p15495 a b)
theorem p15497 : (c4552 a b) * TCGen.eval a b TCGen.a = (c1090 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p261 a b)) (p2713 a b)) (p1425 a b)) (p14778 a b)) (p15481 a b)) (p15483 a b)) (p15485 a b)) (p15487 a b)) (p15489 a b)) (p15491 a b)) (p15493 a b)) (p15495 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p14999 a b)) (p3177 a b)) (p3220 a b)) rfl
theorem p15498 : (c1090 a b) * TCGen.eval a b TCGen.A = (c4552 a b) := tc_inv a b (p15497 a b)
theorem p15499 : (c2545 a b) * TCGen.eval a b TCGen.b = (c4553 a b) := rfl
theorem p15500 : (c4553 a b) * TCGen.eval a b TCGen.B = (c2545 a b) := tc_inv a b (p15499 a b)
theorem p15501 : (c4553 a b) * TCGen.eval a b TCGen.A = (c4554 a b) := rfl
theorem p15503 : (c4554 a b) * TCGen.eval a b TCGen.b = (c4555 a b) := rfl
theorem p15505 : (c4555 a b) * TCGen.eval a b TCGen.a = (c4556 a b) := rfl
theorem p15507 : (c4556 a b) * TCGen.eval a b TCGen.b = (c4557 a b) := rfl
theorem p15508 : (c4557 a b) * TCGen.eval a b TCGen.B = (c4556 a b) := tc_inv a b (p15507 a b)
theorem p15509 : (c4557 a b) * TCGen.eval a b TCGen.A = (c4460 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p261 a b)) (p2713 a b)) (p3268 a b)) (p3272 a b)) (p8351 a b)) (p15499 a b)) (p15501 a b)) (p15503 a b)) (p15505 a b)) (p15507 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p260 a b)) (p14959 a b)) (p14745 a b)) (p14743 a b)) (p15227 a b)) rfl
theorem p15510 : (c4460 a b) * TCGen.eval a b TCGen.a = (c4557 a b) := tc_inv a b (p15509 a b)
theorem p15511 : (c1100 a b) * TCGen.eval a b TCGen.a = (c4558 a b) := rfl
theorem p15512 : (c4558 a b) * TCGen.eval a b TCGen.A = (c1100 a b) := tc_inv a b (p15511 a b)
theorem p15513 : (c4558 a b) * TCGen.eval a b TCGen.b = (c4559 a b) := rfl
theorem p15514 : (c4559 a b) * TCGen.eval a b TCGen.B = (c4558 a b) := tc_inv a b (p15513 a b)
theorem p15515 : (c4559 a b) * TCGen.eval a b TCGen.A = (c4560 a b) := rfl
theorem p15516 : (c4560 a b) * TCGen.eval a b TCGen.a = (c4559 a b) := tc_inv a b (p15515 a b)
theorem p15517 : (c4560 a b) * TCGen.eval a b TCGen.B = (c4561 a b) := rfl
theorem p15518 : (c4561 a b) * TCGen.eval a b TCGen.b = (c4560 a b) := tc_inv a b (p15517 a b)
theorem p15519 : (c4561 a b) * TCGen.eval a b TCGen.a = (c4562 a b) := rfl
theorem p15521 : (c4562 a b) * TCGen.eval a b TCGen.b = (c4563 a b) := rfl
theorem p15523 : (c4563 a b) * TCGen.eval a b TCGen.A = (c4564 a b) := rfl
theorem p15525 : (c4564 a b) * TCGen.eval a b TCGen.B = (c4565 a b) := rfl
theorem p15527 : (c4565 a b) * TCGen.eval a b TCGen.a = (c4392 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p261 a b)) (p2713 a b)) (p3268 a b)) (p3266 a b)) (p15511 a b)) (p15513 a b)) (p15515 a b)) (p15517 a b)) (p15519 a b)) (p15521 a b)) (p15523 a b)) (p15525 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p14999 a b)) (p15016 a b)) (p15024 a b)) rfl
theorem p15529 : (c1095 a b) * TCGen.eval a b TCGen.b = (c1070 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p261 a b)) (p2713 a b)) (p1424 a b)) (p1329 a b)) (p265 a b)) (p267 a b)) (p37 a b)) (p2702 a b)) (p3055 a b)) (p3057 a b)) (p3233 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c102 a b)) (p260 a b)) (p14507 a b)) (p3179 a b)) (p3177 a b)) rfl
theorem p15530 : (c1095 a b) = (c1090 a b) := tc_col_i a b (p15529 a b) (p3220 a b) rfl
theorem p15531 : (c1090 a b) = (c1095 a b) := tc_sym (p15530 a b)
theorem p15532 : (c1095 a b) = (c1090 a b) := tc_sym (p15531 a b)
theorem p15533 : (c1090 a b) = (c1095 a b) := tc_sym (p15532 a b)
theorem p15534 : (c1940 a b) = (c1938 a b) := tc_col a b (p15533 a b) (p6048 a b) (p6046 a b)
theorem p15535 : (c1938 a b) = (c1940 a b) := tc_sym (p15534 a b)
theorem p15536 : (c1940 a b) = (c1938 a b) := tc_sym (p15535 a b)
theorem p15537 : (c1090 a b) = (c1095 a b) := tc_sym (p15532 a b)
theorem p15538 : (c1091 a b) = (c1028 a b) := tc_col a b (p15537 a b) (p3222 a b) (p3234 a b)
theorem p15539 : (c1028 a b) = (c1091 a b) := tc_sym (p15538 a b)
theorem p15540 : (c1091 a b) = (c1028 a b) := tc_sym (p15539 a b)
theorem p15541 : (c1938 a b) = (c1940 a b) := tc_sym (p15536 a b)
theorem p15542 : (c1938 a b) * TCGen.eval a b TCGen.A = (c1090 a b) := tc_cong a b (p15541 a b) (p6049 a b) rfl
theorem p15543 : (c1090 a b) * TCGen.eval a b TCGen.a = (c1938 a b) := tc_inv a b (p15542 a b)
theorem p15544 : (c1938 a b) = (c1940 a b) := tc_sym (p15536 a b)
theorem p15545 : (c1937 a b) = (c1849 a b) := tc_col a b (p15544 a b) (p6035 a b) (p6044 a b)
theorem p15546 : (c1849 a b) = (c1937 a b) := tc_sym (p15545 a b)
theorem p15547 : (c1937 a b) = (c1849 a b) := tc_sym (p15546 a b)
theorem p15548 : (c1028 a b) = (c1091 a b) := tc_sym (p15540 a b)
theorem p15549 : (c960 a b) = (c1092 a b) := tc_col a b (p15548 a b) (p3059 a b) (p3224 a b)
theorem p15550 : (c1092 a b) = (c960 a b) := tc_sym (p15549 a b)
theorem p15551 : (c1028 a b) = (c1091 a b) := tc_sym (p15540 a b)
theorem p15552 : (c4449 a b) = (c4447 a b) := tc_col a b (p15551 a b) (p15201 a b) (p15195 a b)
theorem p15553 : (c4447 a b) = (c4449 a b) := tc_sym (p15552 a b)
theorem p15554 : (c4449 a b) = (c4447 a b) := tc_sym (p15553 a b)
theorem p15555 : (c1028 a b) = (c1091 a b) := tc_sym (p15540 a b)
theorem p15556 : (c1028 a b) * TCGen.eval a b TCGen.b = (c1090 a b) := tc_cong a b (p15555 a b) (p3223 a b) rfl
theorem p15557 : (c1090 a b) * TCGen.eval a b TCGen.B = (c1028 a b) := tc_inv a b (p15556 a b)
theorem p15558 : (c1849 a b) = (c1937 a b) := tc_sym (p15547 a b)
theorem p15559 : (c1847 a b) = (c1936 a b) := tc_col a b (p15558 a b) (p5748 a b) (p6033 a b)
theorem p15560 : (c1936 a b) = (c1847 a b) := tc_sym (p15559 a b)
theorem p15561 : (c1849 a b) = (c1937 a b) := tc_sym (p15547 a b)
theorem p15562 : (c1849 a b) * TCGen.eval a b TCGen.b = (c1938 a b) := tc_cong a b (p15561 a b) (p6034 a b) rfl
theorem p15563 : (c1938 a b) * TCGen.eval a b TCGen.B = (c1849 a b) := tc_inv a b (p15562 a b)
theorem p15564 : (c960 a b) = (c1092 a b) := tc_sym (p15550 a b)
theorem p15565 : (c959 a b) = (c963 a b) := tc_col a b (p15564 a b) (p2886 a b) (p3226 a b)
theorem p15566 : (c963 a b) = (c959 a b) := tc_sym (p15565 a b)
theorem p15567 : (c4447 a b) = (c4449 a b) := tc_sym (p15554 a b)
theorem p15568 : (c4447 a b) * TCGen.eval a b TCGen.a = (c1028 a b) := tc_cong a b (p15567 a b) (p15200 a b) rfl
theorem p15569 : (c1028 a b) * TCGen.eval a b TCGen.A = (c4447 a b) := tc_inv a b (p15568 a b)
theorem p15570 : (c4447 a b) = (c4449 a b) := tc_sym (p15554 a b)
theorem p15571 : (c4447 a b) * TCGen.eval a b TCGen.b = (c4448 a b) := tc_cong a b (p15570 a b) (p15199 a b) rfl
theorem p15573 : (c1847 a b) = (c1936 a b) := tc_sym (p15560 a b)
theorem p15574 : (c1939 a b) = (c1935 a b) := tc_col a b (p15573 a b) (p6040 a b) (p6031 a b)
theorem p15575 : (c1935 a b) = (c1939 a b) := tc_sym (p15574 a b)
theorem p15576 : (c1939 a b) = (c1935 a b) := tc_sym (p15575 a b)
theorem p15577 : (c959 a b) = (c963 a b) := tc_sym (p15566 a b)
theorem p15578 : (c958 a b) = (c962 a b) := tc_col a b (p15577 a b) (p2884 a b) (p2894 a b)
theorem p15579 : (c962 a b) = (c958 a b) := tc_sym (p15578 a b)
theorem p15580 : (c959 a b) = (c963 a b) := tc_sym (p15566 a b)
theorem p15581 : (c959 a b) * TCGen.eval a b TCGen.B = (c964 a b) := tc_cong a b (p15580 a b) (p2895 a b) rfl
theorem p15582 : (c964 a b) * TCGen.eval a b TCGen.b = (c959 a b) := tc_inv a b (p15581 a b)
theorem p15583 : (c1935 a b) = (c1939 a b) := tc_sym (p15576 a b)
theorem p15584 : (c1935 a b) * TCGen.eval a b TCGen.b = (c1847 a b) := tc_cong a b (p15583 a b) (p6041 a b) rfl
theorem p15585 : (c1847 a b) * TCGen.eval a b TCGen.B = (c1935 a b) := tc_inv a b (p15584 a b)
theorem p15586 : (c958 a b) = (c962 a b) := tc_sym (p15579 a b)
theorem p15587 : (c958 a b) * TCGen.eval a b TCGen.b = (c961 a b) := tc_cong a b (p15586 a b) (p2892 a b) rfl
theorem p15588 : (c961 a b) * TCGen.eval a b TCGen.B = (c958 a b) := tc_inv a b (p15587 a b)
theorem p15589 : (c4522 a b) * TCGen.eval a b TCGen.B = (c4566 a b) := rfl
theorem p15590 : (c4566 a b) * TCGen.eval a b TCGen.b = (c4522 a b) := tc_inv a b (p15589 a b)
theorem p15591 : (c4566 a b) * TCGen.eval a b TCGen.a = (c4567 a b) := rfl
theorem p15592 : (c4567 a b) * TCGen.eval a b TCGen.A = (c4566 a b) := tc_inv a b (p15591 a b)
theorem p15593 : (c4567 a b) * TCGen.eval a b TCGen.a = (c4568 a b) := rfl
theorem p15594 : (c4568 a b) * TCGen.eval a b TCGen.A = (c4567 a b) := tc_inv a b (p15593 a b)
theorem p15595 : (c4568 a b) * TCGen.eval a b TCGen.B = (c4453 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p15373 a b)) (p15086 a b)) (p15124 a b)) (p15126 a b)) (p15427 a b)) (p15589 a b)) (p15591 a b)) (p15593 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p2713 a b)) (p3268 a b)) (p15382 a b)) rfl
theorem p15596 : (c4453 a b) * TCGen.eval a b TCGen.b = (c4568 a b) := tc_inv a b (p15595 a b)
theorem p15597 : (c3229 a b) * TCGen.eval a b TCGen.A = (c4569 a b) := rfl
theorem p15598 : (c4569 a b) * TCGen.eval a b TCGen.a = (c3229 a b) := tc_inv a b (p15597 a b)
theorem p15599 : (c4569 a b) * TCGen.eval a b TCGen.a = (c4537 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p15373 a b)) (p15393 a b)) (p15389 a b)) (p15390 a b)) (p10516 a b)) (p15597 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p15373 a b)) (p15394 a b)) (p15455 a b)) (p15456 a b)) (p15463 a b)) rfl
theorem p15600 : (c3229 a b) = (c4537 a b) := tc_col a b rfl (p15598 a b) (p15599 a b)
theorem p15601 : (c4537 a b) = (c3229 a b) := tc_sym (p15600 a b)
theorem p15602 : (c3229 a b) = (c4537 a b) := tc_sym (p15601 a b)
theorem p15603 : (c3228 a b) = (c4538 a b) := tc_col a b (p15602 a b) (p10514 a b) (p15465 a b)
theorem p15604 : (c4538 a b) = (c3228 a b) := tc_sym (p15603 a b)
theorem p15605 : (c3229 a b) = (c4537 a b) := tc_sym (p15601 a b)
theorem p15606 : (c3229 a b) * TCGen.eval a b TCGen.b = (c4515 a b) := tc_cong a b (p15605 a b) (p15464 a b) rfl
theorem p15607 : (c4515 a b) * TCGen.eval a b TCGen.B = (c3229 a b) := tc_inv a b (p15606 a b)
theorem p15608 : (c3228 a b) = (c4538 a b) := tc_sym (p15604 a b)
theorem p15609 : (c4529 a b) = (c4539 a b) := tc_col a b (p15608 a b) (p15443 a b) (p15467 a b)
theorem p15610 : (c4539 a b) = (c4529 a b) := tc_sym (p15609 a b)
theorem p15611 : (c4529 a b) = (c4539 a b) := tc_sym (p15610 a b)
theorem p15612 : (c4529 a b) * TCGen.eval a b TCGen.B = (c4540 a b) := tc_cong a b (p15611 a b) (p15469 a b) rfl
theorem p15614 : (c3228 a b) * TCGen.eval a b TCGen.b = (c499 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p15373 a b)) (p15393 a b)) (p10516 a b)) (p10514 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p263 a b)) (p1330 a b)) (p1328 a b)) (p878 a b)) (p887 a b)) (p1275 a b)) (p1411 a b)) rfl
theorem p15615 : (c3228 a b) = (c2554 a b) := tc_col_i a b (p15614 a b) (p13966 a b) rfl
theorem p15616 : (c2554 a b) = (c3228 a b) := tc_sym (p15615 a b)
theorem p15617 : (c3228 a b) = (c2554 a b) := tc_sym (p15616 a b)
theorem p15618 : (c2554 a b) = (c3228 a b) := tc_sym (p15617 a b)
theorem p15619 : (c4114 a b) = (c4529 a b) := tc_col a b (p15618 a b) (p14023 a b) (p15443 a b)
theorem p15620 : (c4529 a b) = (c4114 a b) := tc_sym (p15619 a b)
theorem p15621 : (c2554 a b) = (c3228 a b) := tc_sym (p15617 a b)
theorem p15622 : (c2554 a b) * TCGen.eval a b TCGen.A = (c3229 a b) := tc_cong a b (p15621 a b) (p10513 a b) rfl
theorem p15623 : (c3229 a b) * TCGen.eval a b TCGen.a = (c2554 a b) := tc_inv a b (p15622 a b)
theorem p15624 : (c2554 a b) = (c3228 a b) := tc_sym (p15617 a b)
theorem p15625 : (c468 a b) = (c3227 a b) := tc_col a b (p15624 a b) (p8372 a b) (p10512 a b)
theorem p15626 : (c3227 a b) = (c468 a b) := tc_sym (p15625 a b)
theorem p15627 : (c4114 a b) = (c4529 a b) := tc_sym (p15620 a b)
theorem p15628 : (c4115 a b) = (c4530 a b) := tc_col a b (p15627 a b) (p14025 a b) (p15445 a b)
theorem p15629 : (c4530 a b) = (c4115 a b) := tc_sym (p15628 a b)
theorem p15630 : (c4114 a b) = (c4529 a b) := tc_sym (p15620 a b)
theorem p15631 : (c4114 a b) * TCGen.eval a b TCGen.B = (c4540 a b) := tc_cong a b (p15630 a b) (p15612 a b) rfl
theorem p15632 : (c4540 a b) * TCGen.eval a b TCGen.b = (c4114 a b) := tc_inv a b (p15631 a b)
theorem p15633 : (c468 a b) = (c3227 a b) := tc_sym (p15626 a b)
theorem p15634 : (c3877 a b) = (c3226 a b) := tc_col a b (p15633 a b) (p12818 a b) (p10510 a b)
theorem p15635 : (c3226 a b) = (c3877 a b) := tc_sym (p15634 a b)
theorem p15636 : (c3877 a b) = (c3226 a b) := tc_sym (p15635 a b)
theorem p15637 : (c4115 a b) = (c4530 a b) := tc_sym (p15629 a b)
theorem p15638 : (c4115 a b) * TCGen.eval a b TCGen.b = (c4531 a b) := tc_cong a b (p15637 a b) (p15447 a b) rfl
theorem p15639 : (c4531 a b) * TCGen.eval a b TCGen.B = (c4115 a b) := tc_inv a b (p15638 a b)
theorem p15640 : (c3226 a b) = (c3877 a b) := tc_sym (p15636 a b)
theorem p15641 : (c3226 a b) * TCGen.eval a b TCGen.a = (c468 a b) := tc_cong a b (p15640 a b) (p12817 a b) rfl
theorem p15642 : (c468 a b) * TCGen.eval a b TCGen.A = (c3226 a b) := tc_inv a b (p15641 a b)
theorem p15643 : (c3226 a b) = (c3877 a b) := tc_sym (p15636 a b)
theorem p15644 : (c3226 a b) * TCGen.eval a b TCGen.B = (c3876 a b) := tc_cong a b (p15643 a b) (p12816 a b) rfl
theorem p15646 : (c4389 a b) * TCGen.eval a b TCGen.a = (c4570 a b) := rfl
theorem p15647 : (c4570 a b) * TCGen.eval a b TCGen.A = (c4389 a b) := tc_inv a b (p15646 a b)
theorem p15648 : (c4570 a b) * TCGen.eval a b TCGen.a = (c4571 a b) := rfl
theorem p15649 : (c4571 a b) * TCGen.eval a b TCGen.A = (c4570 a b) := tc_inv a b (p15648 a b)
theorem p15650 : (c4571 a b) * TCGen.eval a b TCGen.b = (c4572 a b) := rfl
theorem p15651 : (c4572 a b) * TCGen.eval a b TCGen.B = (c4571 a b) := tc_inv a b (p15650 a b)
theorem p15652 : (c4572 a b) * TCGen.eval a b TCGen.a = (c4573 a b) := rfl
theorem p15653 : (c4573 a b) * TCGen.eval a b TCGen.A = (c4572 a b) := tc_inv a b (p15652 a b)
theorem p15654 : (c4573 a b) * TCGen.eval a b TCGen.a = (c4574 a b) := rfl
theorem p15655 : (c4574 a b) * TCGen.eval a b TCGen.A = (c4573 a b) := tc_inv a b (p15654 a b)
theorem p15656 : (c4574 a b) * TCGen.eval a b TCGen.a = (c4575 a b) := rfl
theorem p15657 : (c4575 a b) * TCGen.eval a b TCGen.A = (c4574 a b) := tc_inv a b (p15656 a b)
theorem p15658 : (c4575 a b) * TCGen.eval a b TCGen.b = (c4576 a b) := rfl
theorem p15659 : (c4576 a b) * TCGen.eval a b TCGen.B = (c4575 a b) := tc_inv a b (p15658 a b)
theorem p15660 : (c4576 a b) * TCGen.eval a b TCGen.a = (c1164 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p15373 a b)) (p15086 a b)) (p14989 a b)) (p14999 a b)) (p15016 a b)) (p15646 a b)) (p15648 a b)) (p15650 a b)) (p15652 a b)) (p15654 a b)) (p15656 a b)) (p15658 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p263 a b)) (p3316 a b)) (p3432 a b)) rfl
theorem p15661 : (c1164 a b) * TCGen.eval a b TCGen.A = (c4576 a b) := tc_inv a b (p15660 a b)
theorem p15662 : (c1879 a b) * TCGen.eval a b TCGen.b = (c4577 a b) := rfl
theorem p15663 : (c4577 a b) * TCGen.eval a b TCGen.B = (c1879 a b) := tc_inv a b (p15662 a b)
theorem p15664 : (c4577 a b) * TCGen.eval a b TCGen.A = (c4578 a b) := rfl
theorem p15665 : (c4578 a b) * TCGen.eval a b TCGen.a = (c4577 a b) := tc_inv a b (p15664 a b)
theorem p15666 : (c4578 a b) * TCGen.eval a b TCGen.a = (c4534 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p15373 a b)) (p15086 a b)) (p15088 a b)) (p15075 a b)) (p15074 a b)) (p15420 a b)) (p5820 a b)) (p15425 a b)) (p15426 a b)) (p5818 a b)) (p15662 a b)) (p15664 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p15373 a b)) (p15394 a b)) (p15455 a b)) rfl
theorem p15667 : (c4577 a b) = (c4534 a b) := tc_col a b rfl (p15665 a b) (p15666 a b)
theorem p15668 : (c4534 a b) = (c4577 a b) := tc_sym (p15667 a b)
theorem p15669 : (c4577 a b) = (c4534 a b) := tc_sym (p15668 a b)
theorem p15670 : (c4534 a b) = (c4577 a b) := tc_sym (p15669 a b)
theorem p15671 : (c4534 a b) * TCGen.eval a b TCGen.A = (c4578 a b) := tc_cong a b (p15670 a b) (p15664 a b) rfl
theorem p15672 : (c4578 a b) * TCGen.eval a b TCGen.a = (c4534 a b) := tc_inv a b (p15671 a b)
theorem p15673 : (c4534 a b) = (c4577 a b) := tc_sym (p15669 a b)
theorem p15674 : (c4534 a b) * TCGen.eval a b TCGen.B = (c1879 a b) := tc_cong a b (p15673 a b) (p15663 a b) rfl
theorem p15675 : (c1879 a b) * TCGen.eval a b TCGen.b = (c4534 a b) := tc_inv a b (p15674 a b)
theorem p15676 : (c4514 a b) * TCGen.eval a b TCGen.a = (c4579 a b) := rfl
theorem p15678 : (c4579 a b) * TCGen.eval a b TCGen.a = (c4580 a b) := rfl
theorem p15679 : (c4580 a b) * TCGen.eval a b TCGen.A = (c4579 a b) := tc_inv a b (p15678 a b)
theorem p15680 : (c4580 a b) * TCGen.eval a b TCGen.b = (c4581 a b) := rfl
theorem p15681 : (c4581 a b) * TCGen.eval a b TCGen.B = (c4580 a b) := tc_inv a b (p15680 a b)
theorem p15682 : (c4581 a b) * TCGen.eval a b TCGen.b = (c4582 a b) := rfl
theorem p15684 : (c4582 a b) * TCGen.eval a b TCGen.a = (c4583 a b) := rfl
theorem p15685 : (c4583 a b) * TCGen.eval a b TCGen.A = (c4582 a b) := tc_inv a b (p15684 a b)
theorem p15686 : (c4583 a b) * TCGen.eval a b TCGen.a = (c2550 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p15373 a b)) (p15086 a b)) (p15088 a b)) (p15361 a b)) (p15676 a b)) (p15678 a b)) (p15680 a b)) (p15682 a b)) (p15684 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p263 a b)) (p1330 a b)) (p1328 a b)) (p1319 a b)) (p1453 a b)) (p8363 a b)) rfl
theorem p15687 : (c2550 a b) * TCGen.eval a b TCGen.A = (c4583 a b) := tc_inv a b (p15686 a b)
theorem p15688 : (c4431 a b) * TCGen.eval a b TCGen.B = (c4584 a b) := rfl
theorem p15689 : (c4584 a b) * TCGen.eval a b TCGen.b = (c4431 a b) := tc_inv a b (p15688 a b)
theorem p15690 : (c4584 a b) * TCGen.eval a b TCGen.A = (c4585 a b) := rfl
theorem p15691 : (c4585 a b) * TCGen.eval a b TCGen.a = (c4584 a b) := tc_inv a b (p15690 a b)
theorem p15692 : (c4584 a b) * TCGen.eval a b TCGen.a = (c4586 a b) := rfl
theorem p15693 : (c4586 a b) * TCGen.eval a b TCGen.A = (c4584 a b) := tc_inv a b (p15692 a b)
theorem p15694 : (c4586 a b) * TCGen.eval a b TCGen.B = (c4443 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p15373 a b)) (p15086 a b)) (p15124 a b)) (p15297 a b)) (p15296 a b)) (p15126 a b)) (p15688 a b)) (p15690 a b)) (p15691 a b)) (p15692 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p15373 a b)) (p15393 a b)) (p15389 a b)) (p15168 a b)) (p15167 a b)) rfl
theorem p15695 : (c4443 a b) * TCGen.eval a b TCGen.b = (c4586 a b) := tc_inv a b (p15694 a b)
theorem p15696 : (c4505 a b) * TCGen.eval a b TCGen.a = (c4587 a b) := rfl
theorem p15698 : (c4587 a b) * TCGen.eval a b TCGen.a = (c4588 a b) := rfl
theorem p15700 : (c4588 a b) * TCGen.eval a b TCGen.B = (c4589 a b) := rfl
theorem p15702 : (c4589 a b) * TCGen.eval a b TCGen.B = (c4582 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p15373 a b)) (p15086 a b)) (p15124 a b)) (p15339 a b)) (p15696 a b)) (p15698 a b)) (p15700 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p2713 a b)) (p1424 a b)) (p1328 a b)) (p1319 a b)) (p1422 a b)) (p12733 a b)) (p15687 a b)) (p15685 a b)) rfl
theorem p15703 : (c4582 a b) * TCGen.eval a b TCGen.b = (c4589 a b) := tc_inv a b (p15702 a b)
theorem p15704 : (c3182 a b) * TCGen.eval a b TCGen.a = (c4590 a b) := rfl
theorem p15705 : (c4590 a b) * TCGen.eval a b TCGen.A = (c3182 a b) := tc_inv a b (p15704 a b)
theorem p15706 : (c4590 a b) * TCGen.eval a b TCGen.b = (c4591 a b) := rfl
theorem p15707 : (c4591 a b) * TCGen.eval a b TCGen.B = (c4590 a b) := tc_inv a b (p15706 a b)
theorem p15708 : (c4591 a b) * TCGen.eval a b TCGen.a = (c4592 a b) := rfl
theorem p15709 : (c4592 a b) * TCGen.eval a b TCGen.A = (c4591 a b) := tc_inv a b (p15708 a b)
theorem p15710 : (c4592 a b) * TCGen.eval a b TCGen.B = (c4593 a b) := rfl
theorem p15711 : (c4593 a b) * TCGen.eval a b TCGen.b = (c4592 a b) := tc_inv a b (p15710 a b)
theorem p15712 : (c4593 a b) * TCGen.eval a b TCGen.a = (c4594 a b) := rfl
theorem p15713 : (c4594 a b) * TCGen.eval a b TCGen.A = (c4593 a b) := tc_inv a b (p15712 a b)
theorem p15714 : (c4594 a b) * TCGen.eval a b TCGen.b = (c4595 a b) := rfl
theorem p15715 : (c4595 a b) * TCGen.eval a b TCGen.B = (c4594 a b) := tc_inv a b (p15714 a b)
theorem p15716 : (c4595 a b) * TCGen.eval a b TCGen.a = (c4596 a b) := rfl
theorem p15717 : (c4596 a b) * TCGen.eval a b TCGen.A = (c4595 a b) := tc_inv a b (p15716 a b)
theorem p15718 : (c4596 a b) * TCGen.eval a b TCGen.B = (c4597 a b) := rfl
theorem p15719 : (c4597 a b) * TCGen.eval a b TCGen.b = (c4596 a b) := tc_inv a b (p15718 a b)
theorem p15720 : (c4597 a b) * TCGen.eval a b TCGen.a = (c1100 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p15373 a b)) (p15393 a b)) (p10517 a b)) (p10355 a b)) (p15704 a b)) (p15706 a b)) (p15708 a b)) (p15710 a b)) (p15712 a b)) (p15714 a b)) (p15716 a b)) (p15718 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p2713 a b)) (p3268 a b)) (p3266 a b)) rfl
theorem p15721 : (c1100 a b) * TCGen.eval a b TCGen.A = (c4597 a b) := tc_inv a b (p15720 a b)
theorem p15722 : (c4586 a b) * TCGen.eval a b TCGen.a = (c4598 a b) := rfl
theorem p15723 : (c4598 a b) * TCGen.eval a b TCGen.A = (c4586 a b) := tc_inv a b (p15722 a b)
theorem p15724 : (c4598 a b) * TCGen.eval a b TCGen.b = (c4599 a b) := rfl
theorem p15725 : (c4599 a b) * TCGen.eval a b TCGen.B = (c4598 a b) := tc_inv a b (p15724 a b)
theorem p15726 : (c4599 a b) * TCGen.eval a b TCGen.A = (c4600 a b) := rfl
theorem p15727 : (c4600 a b) * TCGen.eval a b TCGen.a = (c4599 a b) := tc_inv a b (p15726 a b)
theorem p15728 : (c4600 a b) * TCGen.eval a b TCGen.b = (c4601 a b) := rfl
theorem p15729 : (c4601 a b) * TCGen.eval a b TCGen.B = (c4600 a b) := tc_inv a b (p15728 a b)
theorem p15730 : (c4601 a b) * TCGen.eval a b TCGen.a = (c4602 a b) := rfl
theorem p15731 : (c4602 a b) * TCGen.eval a b TCGen.A = (c4601 a b) := tc_inv a b (p15730 a b)
theorem p15732 : (c4602 a b) * TCGen.eval a b TCGen.b = (c1083 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p15373 a b)) (p15393 a b)) (p15389 a b)) (p15695 a b)) (p15722 a b)) (p15724 a b)) (p15726 a b)) (p15728 a b)) (p15730 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p263 a b)) (p265 a b)) (p322 a b)) (p1598 a b)) (p1596 a b)) (p3204 a b)) rfl
theorem p15733 : (c1083 a b) * TCGen.eval a b TCGen.B = (c4602 a b) := tc_inv a b (p15732 a b)
theorem p15734 : (c4443 a b) * TCGen.eval a b TCGen.B = (c4603 a b) := rfl
theorem p15735 : (c4603 a b) * TCGen.eval a b TCGen.b = (c4443 a b) := tc_inv a b (p15734 a b)
theorem p15736 : (c4603 a b) * TCGen.eval a b TCGen.a = (c4604 a b) := rfl
theorem p15737 : (c4604 a b) * TCGen.eval a b TCGen.A = (c4603 a b) := tc_inv a b (p15736 a b)
theorem p15738 : (c4604 a b) * TCGen.eval a b TCGen.b = (c4605 a b) := rfl
theorem p15739 : (c4605 a b) * TCGen.eval a b TCGen.B = (c4604 a b) := tc_inv a b (p15738 a b)
theorem p15740 : (c4605 a b) * TCGen.eval a b TCGen.A = (c4606 a b) := rfl
theorem p15741 : (c4606 a b) * TCGen.eval a b TCGen.a = (c4605 a b) := tc_inv a b (p15740 a b)
theorem p15742 : (c4606 a b) * TCGen.eval a b TCGen.B = (c4607 a b) := rfl
theorem p15743 : (c4607 a b) * TCGen.eval a b TCGen.b = (c4606 a b) := tc_inv a b (p15742 a b)
theorem p15744 : (c4607 a b) * TCGen.eval a b TCGen.a = (c4608 a b) := rfl
theorem p15745 : (c4608 a b) * TCGen.eval a b TCGen.A = (c4607 a b) := tc_inv a b (p15744 a b)
theorem p15746 : (c4608 a b) * TCGen.eval a b TCGen.b = (c4609 a b) := rfl
theorem p15747 : (c4609 a b) * TCGen.eval a b TCGen.B = (c4608 a b) := tc_inv a b (p15746 a b)
theorem p15748 : (c4609 a b) * TCGen.eval a b TCGen.A = (c4315 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p15373 a b)) (p15393 a b)) (p15389 a b)) (p15734 a b)) (p15736 a b)) (p15738 a b)) (p15740 a b)) (p15742 a b)) (p15744 a b)) (p15746 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p2713 a b)) (p1425 a b)) (p14778 a b)) (p14776 a b)) (p15152 a b)) rfl
theorem p15749 : (c4315 a b) * TCGen.eval a b TCGen.a = (c4609 a b) := tc_inv a b (p15748 a b)
theorem p15750 : (c4516 a b) * TCGen.eval a b TCGen.b = (c4610 a b) := rfl
theorem p15751 : (c4610 a b) * TCGen.eval a b TCGen.B = (c4516 a b) := tc_inv a b (p15750 a b)
theorem p15752 : (c4610 a b) * TCGen.eval a b TCGen.b = (c4611 a b) := rfl
theorem p15753 : (c4611 a b) * TCGen.eval a b TCGen.B = (c4610 a b) := tc_inv a b (p15752 a b)
theorem p15754 : (c4611 a b) * TCGen.eval a b TCGen.b = (c4535 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p15373 a b)) (p15393 a b)) (p10516 a b)) (p15606 a b)) (p15396 a b)) (p15750 a b)) (p15752 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p263 a b)) (p1330 a b)) (p1423 a b)) (p3268 a b)) (p3266 a b)) (p3264 a b)) (p3269 a b)) (p15462 a b)) rfl
theorem p15755 : (c4535 a b) * TCGen.eval a b TCGen.B = (c4611 a b) := tc_inv a b (p15754 a b)
theorem p15756 : (c1119 a b) * TCGen.eval a b TCGen.B = (c1131 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p15373 a b)) (p15394 a b)) (p15607 a b)) (p10515 a b)) (p10517 a b)) (p10355 a b)) (p10357 a b)) (p10210 a b)) (p3413 a b)) (p3312 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c103 a b)) (p2713 a b)) (p1424 a b)) (p1329 a b)) (p3316 a b)) (p3351 a b)) rfl
theorem p15757 : (c1119 a b) = (c1130 a b) := tc_col_i a b (p15756 a b) (p3349 a b) rfl
theorem p15758 : (c1130 a b) = (c1119 a b) := tc_sym (p15757 a b)
theorem p15759 : (c1119 a b) = (c1130 a b) := tc_sym (p15758 a b)
theorem p15760 : (c1118 a b) = (c1129 a b) := tc_col a b (p15759 a b) (p3310 a b) (p3347 a b)
theorem p15761 : (c1129 a b) = (c1118 a b) := tc_sym (p15760 a b)
theorem p15762 : (c1119 a b) = (c1130 a b) := tc_sym (p15758 a b)
theorem p15763 : (c1119 a b) * TCGen.eval a b TCGen.B = (c1131 a b) := tc_cong a b (p15762 a b) (p3348 a b) rfl
theorem p15764 : (c1131 a b) * TCGen.eval a b TCGen.b = (c1119 a b) := tc_inv a b (p15763 a b)
theorem p15765 : (c1118 a b) = (c1129 a b) := tc_sym (p15761 a b)
theorem p15766 : (c1117 a b) = (c1128 a b) := tc_col a b (p15765 a b) (p3308 a b) (p3345 a b)
theorem p15767 : (c1128 a b) = (c1117 a b) := tc_sym (p15766 a b)
theorem p15768 : (c1117 a b) = (c1128 a b) := tc_sym (p15767 a b)
theorem p15769 : (c1117 a b) * TCGen.eval a b TCGen.b = (c1127 a b) := tc_cong a b (p15768 a b) (p3343 a b) rfl
theorem p15770 : (c1127 a b) * TCGen.eval a b TCGen.B = (c1117 a b) := tc_inv a b (p15769 a b)
theorem p15771 : (c104 a b) = (c418 a b) := tc_rel a b [TCGen.a, TCGen.a, TCGen.a, TCGen.a] [TCGen.a] (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c104 a b)) (p265 a b)) (p988 a b)) (p1146 a b)) (p1148 a b)) rfl
theorem p15772 : (c418 a b) = (c104 a b) := tc_sym (p15771 a b)
theorem p15773 : (c104 a b) = (c418 a b) := tc_sym (p15772 a b)
theorem p15774 : (c1121 a b) = (c417 a b) := tc_col a b (p15773 a b) (p3316 a b) (p1149 a b)
theorem p15775 : (c417 a b) = (c1121 a b) := tc_sym (p15774 a b)
theorem p15776 : (c1121 a b) = (c417 a b) := tc_sym (p15775 a b)
theorem p15777 : (c104 a b) = (c418 a b) := tc_sym (p15772 a b)
theorem p15778 : (c476 a b) = (c419 a b) := tc_col a b (p15777 a b) (p1330 a b) (p1150 a b)
theorem p15779 : (c419 a b) = (c476 a b) := tc_sym (p15778 a b)
theorem p15780 : (c476 a b) = (c419 a b) := tc_sym (p15779 a b)
theorem p15781 : (c417 a b) = (c1121 a b) := tc_sym (p15776 a b)
theorem p15782 : (c417 a b) * TCGen.eval a b TCGen.a = (c104 a b) := tc_cong a b (p15781 a b) (p3315 a b) rfl
theorem p15783 : (c104 a b) * TCGen.eval a b TCGen.A = (c417 a b) := tc_inv a b (p15782 a b)
theorem p15784 : (c417 a b) = (c1121 a b) := tc_sym (p15776 a b)
theorem p15785 : (c382 a b) = (c1164 a b) := tc_col a b (p15784 a b) (p1147 a b) (p3432 a b)
theorem p15786 : (c1164 a b) = (c382 a b) := tc_sym (p15785 a b)
theorem p15787 : (c417 a b) = (c1121 a b) := tc_sym (p15776 a b)
theorem p15788 : (c1803 a b) = (c1131 a b) := tc_col a b (p15787 a b) (p5583 a b) (p3351 a b)
theorem p15789 : (c1131 a b) = (c1803 a b) := tc_sym (p15788 a b)
theorem p15790 : (c1803 a b) = (c1131 a b) := tc_sym (p15789 a b)
theorem p15791 : (c417 a b) = (c1121 a b) := tc_sym (p15776 a b)
theorem p15792 : (c2483 a b) = (c1120 a b) := tc_col a b (p15791 a b) (p8139 a b) (p3314 a b)
theorem p15793 : (c1120 a b) = (c2483 a b) := tc_sym (p15792 a b)
theorem p15794 : (c2483 a b) = (c1120 a b) := tc_sym (p15793 a b)
theorem p15795 : (c419 a b) = (c476 a b) := tc_sym (p15780 a b)
theorem p15796 : (c420 a b) = (c536 a b) := tc_col a b (p15795 a b) (p1152 a b) (p1494 a b)
theorem p15797 : (c536 a b) = (c420 a b) := tc_sym (p15796 a b)
theorem p15798 : (c419 a b) = (c476 a b) := tc_sym (p15780 a b)
theorem p15799 : (c419 a b) * TCGen.eval a b TCGen.A = (c335 a b) := tc_cong a b (p15798 a b) (p1328 a b) rfl
theorem p15800 : (c335 a b) * TCGen.eval a b TCGen.a = (c419 a b) := tc_inv a b (p15799 a b)
theorem p15801 : (c419 a b) = (c476 a b) := tc_sym (p15780 a b)
theorem p15802 : (c419 a b) * TCGen.eval a b TCGen.b = (c104 a b) := tc_cong a b (p15801 a b) (p1329 a b) rfl
theorem p15803 : (c104 a b) * TCGen.eval a b TCGen.B = (c419 a b) := tc_inv a b (p15802 a b)
theorem p15804 : (c419 a b) = (c476 a b) := tc_sym (p15780 a b)
theorem p15805 : (c419 a b) * TCGen.eval a b TCGen.B = (c506 a b) := tc_cong a b (p15804 a b) (p1423 a b) rfl
theorem p15806 : (c506 a b) * TCGen.eval a b TCGen.b = (c419 a b) := tc_inv a b (p15805 a b)
theorem p15807 : (c382 a b) = (c1164 a b) := tc_sym (p15786 a b)
theorem p15808 : (c105 a b) = (c4576 a b) := tc_col a b (p15807 a b) (p989 a b) (p15661 a b)
theorem p15809 : (c4576 a b) = (c105 a b) := tc_sym (p15808 a b)
theorem p15810 : (c382 a b) = (c1164 a b) := tc_sym (p15786 a b)
theorem p15811 : (c1037 a b) = (c1163 a b) := tc_col a b (p15810 a b) (p3083 a b) (p3430 a b)
theorem p15812 : (c1163 a b) = (c1037 a b) := tc_sym (p15811 a b)
theorem p15813 : (c1131 a b) = (c1803 a b) := tc_sym (p15790 a b)
theorem p15814 : (c1131 a b) * TCGen.eval a b TCGen.A = (c1804 a b) := tc_cong a b (p15813 a b) (p5585 a b) rfl
theorem p15815 : (c1804 a b) * TCGen.eval a b TCGen.a = (c1131 a b) := tc_inv a b (p15814 a b)
theorem p15816 : (c1131 a b) = (c1803 a b) := tc_sym (p15790 a b)
theorem p15817 : (c1131 a b) * TCGen.eval a b TCGen.B = (c417 a b) := tc_cong a b (p15816 a b) (p5584 a b) rfl
theorem p15818 : (c417 a b) * TCGen.eval a b TCGen.b = (c1131 a b) := tc_inv a b (p15817 a b)
theorem p15819 : (c1120 a b) = (c2483 a b) := tc_sym (p15794 a b)
theorem p15820 : (c3247 a b) = (c2484 a b) := tc_col a b (p15819 a b) (p10565 a b) (p8141 a b)
theorem p15821 : (c2484 a b) = (c3247 a b) := tc_sym (p15820 a b)
theorem p15822 : (c3247 a b) = (c2484 a b) := tc_sym (p15821 a b)
theorem p15823 : (c1120 a b) = (c2483 a b) := tc_sym (p15794 a b)
theorem p15824 : (c1157 a b) = (c3200 a b) := tc_col a b (p15823 a b) (p3414 a b) (p10446 a b)
theorem p15825 : (c3200 a b) = (c1157 a b) := tc_sym (p15824 a b)
theorem p15826 : (c1120 a b) = (c2483 a b) := tc_sym (p15794 a b)
theorem p15827 : (c1120 a b) * TCGen.eval a b TCGen.b = (c417 a b) := tc_cong a b (p15826 a b) (p8140 a b) rfl
theorem p15828 : (c417 a b) * TCGen.eval a b TCGen.B = (c1120 a b) := tc_inv a b (p15827 a b)
theorem p15829 : (c420 a b) = (c536 a b) := tc_sym (p15797 a b)
theorem p15830 : (c421 a b) = (c3889 a b) := tc_col a b (p15829 a b) (p1154 a b) (p12845 a b)
theorem p15831 : (c3889 a b) = (c421 a b) := tc_sym (p15830 a b)
theorem p15832 : (c420 a b) = (c536 a b) := tc_sym (p15797 a b)
theorem p15833 : (c2327 a b) = (c2375 a b) := tc_col a b (p15832 a b) (p7463 a b) (p7620 a b)
theorem p15834 : (c2375 a b) = (c2327 a b) := tc_sym (p15833 a b)
theorem p15835 : (c420 a b) = (c536 a b) := tc_sym (p15797 a b)
theorem p15836 : (c420 a b) * TCGen.eval a b TCGen.B = (c1924 a b) := tc_cong a b (p15835 a b) (p6005 a b) rfl
theorem p15837 : (c1924 a b) * TCGen.eval a b TCGen.b = (c420 a b) := tc_inv a b (p15836 a b)
theorem p15838 : (c105 a b) = (c4576 a b) := tc_sym (p15809 a b)
theorem p15839 : (c129 a b) = (c4575 a b) := tc_col a b (p15838 a b) (p322 a b) (p15659 a b)
theorem p15840 : (c4575 a b) = (c129 a b) := tc_sym (p15839 a b)
theorem p15841 : (c1037 a b) = (c1163 a b) := tc_sym (p15812 a b)
theorem p15842 : (c1188 a b) = (c1162 a b) := tc_col a b (p15841 a b) (p3491 a b) (p3428 a b)
theorem p15843 : (c1162 a b) = (c1188 a b) := tc_sym (p15842 a b)
theorem p15844 : (c1188 a b) = (c1162 a b) := tc_sym (p15843 a b)
theorem p15845 : (c2484 a b) = (c3247 a b) := tc_sym (p15822 a b)
theorem p15846 : (c2484 a b) * TCGen.eval a b TCGen.A = (c1120 a b) := tc_cong a b (p15845 a b) (p10566 a b) rfl
theorem p15847 : (c1120 a b) * TCGen.eval a b TCGen.a = (c2484 a b) := tc_inv a b (p15846 a b)
theorem p15848 : (c2484 a b) = (c3247 a b) := tc_sym (p15822 a b)
theorem p15849 : (c3155 a b) = (c3248 a b) := tc_col a b (p15848 a b) (p10294 a b) (p10567 a b)
theorem p15850 : (c3248 a b) = (c3155 a b) := tc_sym (p15849 a b)
theorem p15851 : (c1157 a b) = (c3200 a b) := tc_sym (p15825 a b)
theorem p15852 : (c3131 a b) = (c3199 a b) := tc_col a b (p15851 a b) (p10209 a b) (p10444 a b)
theorem p15853 : (c3199 a b) = (c3131 a b) := tc_sym (p15852 a b)
theorem p15854 : (c421 a b) = (c3889 a b) := tc_sym (p15831 a b)
theorem p15855 : (c505 a b) = (c3890 a b) := tc_col a b (p15854 a b) (p1422 a b) (p12847 a b)
theorem p15856 : (c3890 a b) = (c505 a b) := tc_sym (p15855 a b)
theorem p15857 : (c2327 a b) = (c2375 a b) := tc_sym (p15834 a b)
theorem p15858 : (c2327 a b) * TCGen.eval a b TCGen.a = (c2345 a b) := tc_cong a b (p15857 a b) (p7622 a b) rfl
theorem p15859 : (c2345 a b) * TCGen.eval a b TCGen.A = (c2327 a b) := tc_inv a b (p15858 a b)
theorem p15860 : (c2327 a b) = (c2375 a b) := tc_sym (p15834 a b)
theorem p15861 : (c2327 a b) * TCGen.eval a b TCGen.b = (c4520 a b) := tc_cong a b (p15860 a b) (p15406 a b) rfl
theorem p15862 : (c4520 a b) * TCGen.eval a b TCGen.B = (c2327 a b) := tc_inv a b (p15861 a b)
theorem p15863 : (c129 a b) = (c4575 a b) := tc_sym (p15840 a b)
theorem p15864 : (c545 a b) = (c4574 a b) := tc_col a b (p15863 a b) (p1598 a b) (p15657 a b)
theorem p15865 : (c4574 a b) = (c545 a b) := tc_sym (p15864 a b)
theorem p15866 : (c1162 a b) = (c1188 a b) := tc_sym (p15844 a b)
theorem p15867 : (c1162 a b) * TCGen.eval a b TCGen.a = (c1037 a b) := tc_cong a b (p15866 a b) (p3490 a b) rfl
theorem p15868 : (c1037 a b) * TCGen.eval a b TCGen.A = (c1162 a b) := tc_inv a b (p15867 a b)
theorem p15869 : (c1162 a b) = (c1188 a b) := tc_sym (p15844 a b)
theorem p15870 : (c1161 a b) = (c1838 a b) := tc_col a b (p15869 a b) (p3426 a b) (p5724 a b)
theorem p15871 : (c1838 a b) = (c1161 a b) := tc_sym (p15870 a b)
theorem p15872 : (c1162 a b) = (c1188 a b) := tc_sym (p15844 a b)
theorem p15873 : (c1162 a b) * TCGen.eval a b TCGen.b = (c1825 a b) := tc_cong a b (p15872 a b) (p5640 a b) rfl
theorem p15874 : (c1825 a b) * TCGen.eval a b TCGen.B = (c1162 a b) := tc_inv a b (p15873 a b)
theorem p15875 : (c1162 a b) = (c1188 a b) := tc_sym (p15844 a b)
theorem p15876 : (c1162 a b) * TCGen.eval a b TCGen.B = (c1187 a b) := tc_cong a b (p15875 a b) (p3489 a b) rfl
theorem p15877 : (c1187 a b) * TCGen.eval a b TCGen.b = (c1162 a b) := tc_inv a b (p15876 a b)
theorem p15878 : (c3155 a b) = (c3248 a b) := tc_sym (p15850 a b)
theorem p15879 : (c3168 a b) = (c3249 a b) := tc_col a b (p15878 a b) (p10323 a b) (p10569 a b)
theorem p15880 : (c3249 a b) = (c3168 a b) := tc_sym (p15879 a b)
theorem p15881 : (c3131 a b) = (c3199 a b) := tc_sym (p15853 a b)
theorem p15882 : (c3301 a b) = (c3198 a b) := tc_col a b (p15881 a b) (p10698 a b) (p10442 a b)
theorem p15883 : (c3198 a b) = (c3301 a b) := tc_sym (p15882 a b)
theorem p15884 : (c3301 a b) = (c3198 a b) := tc_sym (p15883 a b)
theorem p15885 : (c505 a b) = (c3890 a b) := tc_sym (p15856 a b)
theorem p15886 : (c513 a b) = (c3860 a b) := tc_col a b (p15885 a b) (p1439 a b) (p12849 a b)
theorem p15887 : (c3860 a b) = (c513 a b) := tc_sym (p15886 a b)
theorem p15888 : (c545 a b) = (c4574 a b) := tc_sym (p15865 a b)
theorem p15889 : (c1062 a b) = (c4573 a b) := tc_col a b (p15888 a b) (p3150 a b) (p15655 a b)
theorem p15890 : (c4573 a b) = (c1062 a b) := tc_sym (p15889 a b)
theorem p15891 : (c1161 a b) = (c1838 a b) := tc_sym (p15871 a b)
theorem p15892 : (c1766 a b) = (c1837 a b) := tc_col a b (p15891 a b) (p5463 a b) (p5722 a b)
theorem p15893 : (c1837 a b) = (c1766 a b) := tc_sym (p15892 a b)
theorem p15894 : (c3168 a b) = (c3249 a b) := tc_sym (p15880 a b)
theorem p15895 : (c3168 a b) * TCGen.eval a b TCGen.a = (c3250 a b) := tc_cong a b (p15894 a b) (p10571 a b) rfl
theorem p15896 : (c3250 a b) * TCGen.eval a b TCGen.A = (c3168 a b) := tc_inv a b (p15895 a b)
theorem p15897 : (c3198 a b) = (c3301 a b) := tc_sym (p15884 a b)
theorem p15898 : (c3198 a b) * TCGen.eval a b TCGen.a = (c3131 a b) := tc_cong a b (p15897 a b) (p10699 a b) rfl
theorem p15899 : (c3131 a b) * TCGen.eval a b TCGen.A = (c3198 a b) := tc_inv a b (p15898 a b)
theorem p15900 : (c513 a b) = (c3860 a b) := tc_sym (p15887 a b)
theorem p15901 : (c513 a b) * TCGen.eval a b TCGen.a = (c504 a b) := tc_cong a b (p15900 a b) (p12773 a b) rfl
theorem p15902 : (c504 a b) * TCGen.eval a b TCGen.A = (c513 a b) := tc_inv a b (p15901 a b)
theorem p15903 : (c1062 a b) = (c4573 a b) := tc_sym (p15890 a b)
theorem p15904 : (c1109 a b) = (c4572 a b) := tc_col a b (p15903 a b) (p3288 a b) (p15653 a b)
theorem p15905 : (c4572 a b) = (c1109 a b) := tc_sym (p15904 a b)
theorem p15906 : (c1766 a b) = (c1837 a b) := tc_sym (p15893 a b)
theorem p15907 : (c2507 a b) = (c1836 a b) := tc_col a b (p15906 a b) (p8199 a b) (p5720 a b)
theorem p15908 : (c1836 a b) = (c2507 a b) := tc_sym (p15907 a b)
theorem p15909 : (c2507 a b) = (c1836 a b) := tc_sym (p15908 a b)
theorem p15910 : (c1109 a b) = (c4572 a b) := tc_sym (p15905 a b)
theorem p15911 : (c1109 a b) * TCGen.eval a b TCGen.B = (c4571 a b) := tc_cong a b (p15910 a b) (p15651 a b) rfl
theorem p15913 : (c1836 a b) = (c2507 a b) := tc_sym (p15909 a b)
theorem p15914 : (c1836 a b) * TCGen.eval a b TCGen.a = (c1766 a b) := tc_cong a b (p15913 a b) (p8200 a b) rfl
theorem p15915 : (c1766 a b) * TCGen.eval a b TCGen.A = (c1836 a b) := tc_inv a b (p15914 a b)
theorem p15916 : (c1836 a b) = (c2507 a b) := tc_sym (p15909 a b)
theorem p15917 : (c1836 a b) * TCGen.eval a b TCGen.b = (c2460 a b) := tc_cong a b (p15916 a b) (p8201 a b) rfl
theorem p15918 : (c2460 a b) * TCGen.eval a b TCGen.B = (c1836 a b) := tc_inv a b (p15917 a b)
theorem p15919 : (c2738 a b) * TCGen.eval a b TCGen.a = (c4612 a b) := rfl
theorem p15920 : (c4612 a b) * TCGen.eval a b TCGen.A = (c2738 a b) := tc_inv a b (p15919 a b)
theorem p15921 : (c4612 a b) * TCGen.eval a b TCGen.b = (c4613 a b) := rfl
theorem p15923 : (c4613 a b) * TCGen.eval a b TCGen.a = (c2534 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c104 a b)) (p265 a b)) (p988 a b)) (p990 a b)) (p9071 a b)) (p15919 a b)) (p15921 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c104 a b)) (p15803 a b)) (p15799 a b)) (p1319 a b)) (p1453 a b)) (p8325 a b)) rfl
theorem p15925 : (c4500 a b) * TCGen.eval a b TCGen.a = (c4614 a b) := rfl
theorem p15926 : (c4614 a b) * TCGen.eval a b TCGen.A = (c4500 a b) := tc_inv a b (p15925 a b)
theorem p15927 : (c4614 a b) * TCGen.eval a b TCGen.a = (c4615 a b) := rfl
theorem p15928 : (c4615 a b) * TCGen.eval a b TCGen.A = (c4614 a b) := tc_inv a b (p15927 a b)
theorem p15929 : (c4615 a b) * TCGen.eval a b TCGen.b = (c4616 a b) := rfl
theorem p15931 : (c4616 a b) * TCGen.eval a b TCGen.a = (c4617 a b) := rfl
theorem p15933 : (c4617 a b) * TCGen.eval a b TCGen.a = (c1923 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c104 a b)) (p265 a b)) (p988 a b)) (p1146 a b)) (p15818 a b)) (p15327 a b)) (p15925 a b)) (p15927 a b)) (p15929 a b)) (p15931 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c104 a b)) (p15803 a b)) (p15799 a b)) (p1319 a b)) (p1155 a b)) (p15836 a b)) (p6003 a b)) rfl
theorem p15935 : (c2739 a b) * TCGen.eval a b TCGen.a = (c544 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c104 a b)) (p265 a b)) (p988 a b)) (p990 a b)) (p992 a b)) (p993 a b)) (p9071 a b)) (p9073 a b)) (p9075 a b)) (p9076 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c104 a b)) (p265 a b)) (p322 a b)) (p1598 a b)) (p3150 a b)) (p3151 a b)) (p1596 a b)) rfl
theorem p15936 : (c2739 a b) = (c1140 a b) := tc_col_i a b (p15935 a b) (p3371 a b) rfl
theorem p15937 : (c1140 a b) = (c2739 a b) := tc_sym (p15936 a b)
theorem p15938 : (c2739 a b) = (c1140 a b) := tc_sym (p15937 a b)
theorem p15939 : (c1140 a b) = (c2739 a b) := tc_sym (p15938 a b)
theorem p15940 : (c1140 a b) * TCGen.eval a b TCGen.A = (c1205 a b) := tc_cong a b (p15939 a b) (p9075 a b) rfl
theorem p15941 : (c1205 a b) * TCGen.eval a b TCGen.a = (c1140 a b) := tc_inv a b (p15940 a b)
theorem p15942 : (c1140 a b) = (c2739 a b) := tc_sym (p15938 a b)
theorem p15943 : (c1139 a b) = (c3424 a b) := tc_col a b (p15942 a b) (p3369 a b) (p11059 a b)
theorem p15944 : (c3424 a b) = (c1139 a b) := tc_sym (p15943 a b)
theorem p15945 : (c1140 a b) = (c2739 a b) := tc_sym (p15938 a b)
theorem p15946 : (c2778 a b) = (c2738 a b) := tc_col a b (p15945 a b) (p9183 a b) (p9074 a b)
theorem p15947 : (c2738 a b) = (c2778 a b) := tc_sym (p15946 a b)
theorem p15948 : (c2778 a b) = (c2738 a b) := tc_sym (p15947 a b)
theorem p15949 : (c1139 a b) = (c3424 a b) := tc_sym (p15944 a b)
theorem p15950 : (c1139 a b) * TCGen.eval a b TCGen.a = (c3425 a b) := tc_cong a b (p15949 a b) (p11061 a b) rfl
theorem p15951 : (c3425 a b) * TCGen.eval a b TCGen.A = (c1139 a b) := tc_inv a b (p15950 a b)
theorem p15952 : (c2738 a b) = (c2778 a b) := tc_sym (p15948 a b)
theorem p15953 : (c4612 a b) = (c312 a b) := tc_col a b (p15952 a b) (p15919 a b) (p10870 a b)
theorem p15954 : (c312 a b) = (c4612 a b) := tc_sym (p15953 a b)
theorem p15955 : (c4612 a b) = (c312 a b) := tc_sym (p15954 a b)
theorem p15956 : (c2738 a b) = (c2778 a b) := tc_sym (p15948 a b)
theorem p15957 : (c2738 a b) * TCGen.eval a b TCGen.b = (c1140 a b) := tc_cong a b (p15956 a b) (p9184 a b) rfl
theorem p15958 : (c1140 a b) * TCGen.eval a b TCGen.B = (c2738 a b) := tc_inv a b (p15957 a b)
theorem p15959 : (c312 a b) = (c4612 a b) := tc_sym (p15955 a b)
theorem p15960 : (c312 a b) * TCGen.eval a b TCGen.A = (c2738 a b) := tc_cong a b (p15959 a b) (p15920 a b) rfl
theorem p15961 : (c2738 a b) * TCGen.eval a b TCGen.a = (c312 a b) := tc_inv a b (p15960 a b)
theorem p15962 : (c312 a b) = (c4612 a b) := tc_sym (p15955 a b)
theorem p15963 : (c1330 a b) = (c4613 a b) := tc_col a b (p15962 a b) (p3962 a b) (p15921 a b)
theorem p15964 : (c4613 a b) = (c1330 a b) := tc_sym (p15963 a b)
theorem p15965 : (c1330 a b) = (c4613 a b) := tc_sym (p15964 a b)
theorem p15966 : (c1433 a b) = (c2534 a b) := tc_col a b (p15965 a b) (p4304 a b) (p15923 a b)
theorem p15967 : (c2534 a b) = (c1433 a b) := tc_sym (p15966 a b)
theorem p15968 : (c1433 a b) = (c2534 a b) := tc_sym (p15967 a b)
theorem p15969 : (c1433 a b) * TCGen.eval a b TCGen.a = (c519 a b) := tc_cong a b (p15968 a b) (p8324 a b) rfl
theorem p15970 : (c519 a b) * TCGen.eval a b TCGen.A = (c1433 a b) := tc_inv a b (p15969 a b)
theorem p15971 : (c1433 a b) = (c2534 a b) := tc_sym (p15967 a b)
theorem p15972 : (c1434 a b) = (c2533 a b) := tc_col a b (p15971 a b) (p4306 a b) (p8323 a b)
theorem p15973 : (c2533 a b) = (c1434 a b) := tc_sym (p15972 a b)
theorem p15974 : (c1434 a b) = (c2533 a b) := tc_sym (p15973 a b)
theorem p15975 : (c1434 a b) * TCGen.eval a b TCGen.A = (c2532 a b) := tc_cong a b (p15974 a b) (p8321 a b) rfl
theorem p15976 : (c2532 a b) * TCGen.eval a b TCGen.a = (c1434 a b) := tc_inv a b (p15975 a b)
theorem p15977 : (c1017 a b) * TCGen.eval a b TCGen.a = (c4618 a b) := rfl
theorem p15978 : (c4618 a b) * TCGen.eval a b TCGen.A = (c1017 a b) := tc_inv a b (p15977 a b)
theorem p15979 : (c4618 a b) * TCGen.eval a b TCGen.b = (c4619 a b) := rfl
theorem p15980 : (c4619 a b) * TCGen.eval a b TCGen.B = (c4618 a b) := tc_inv a b (p15979 a b)
theorem p15981 : (c4619 a b) * TCGen.eval a b TCGen.b = (c4620 a b) := rfl
theorem p15983 : (c4620 a b) * TCGen.eval a b TCGen.a = (c4621 a b) := rfl
theorem p15985 : (c4621 a b) * TCGen.eval a b TCGen.a = (c4622 a b) := rfl
theorem p15987 : (c4622 a b) * TCGen.eval a b TCGen.b = (c4623 a b) := rfl
theorem p15989 : (c4623 a b) * TCGen.eval a b TCGen.b = (c4453 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c104 a b)) (p265 a b)) (p988 a b)) (p990 a b)) (p3079 a b)) (p3081 a b)) (p15977 a b)) (p15979 a b)) (p15981 a b)) (p15983 a b)) (p15985 a b)) (p15987 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c104 a b)) (p15803 a b)) (p15805 a b)) (p3268 a b)) (p15382 a b)) rfl
theorem p15990 : (c4453 a b) * TCGen.eval a b TCGen.B = (c4623 a b) := tc_inv a b (p15989 a b)
theorem p15991 : (c4618 a b) * TCGen.eval a b TCGen.B = (c4624 a b) := rfl
theorem p15993 : (c4624 a b) * TCGen.eval a b TCGen.B = (c4625 a b) := rfl
theorem p15995 : (c4625 a b) * TCGen.eval a b TCGen.a = (c4626 a b) := rfl
theorem p15997 : (c4626 a b) * TCGen.eval a b TCGen.a = (c4627 a b) := rfl
theorem p15999 : (c4627 a b) * TCGen.eval a b TCGen.B = (c4568 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c104 a b)) (p265 a b)) (p988 a b)) (p3083 a b)) (p5834 a b)) (p3081 a b)) (p15977 a b)) (p15991 a b)) (p15993 a b)) (p15995 a b)) (p15997 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c104 a b)) (p264 a b)) (p2713 a b)) (p3268 a b)) (p15382 a b)) (p15596 a b)) rfl
theorem p16001 : (c1826 a b) * TCGen.eval a b TCGen.A = (c4628 a b) := rfl
theorem p16002 : (c4628 a b) * TCGen.eval a b TCGen.a = (c1826 a b) := tc_inv a b (p16001 a b)
theorem p16003 : (c4628 a b) * TCGen.eval a b TCGen.B = (c4629 a b) := rfl
theorem p16004 : (c4629 a b) * TCGen.eval a b TCGen.b = (c4628 a b) := tc_inv a b (p16003 a b)
theorem p16005 : (c4629 a b) * TCGen.eval a b TCGen.a = (c4630 a b) := rfl
theorem p16006 : (c4630 a b) * TCGen.eval a b TCGen.A = (c4629 a b) := tc_inv a b (p16005 a b)
theorem p16007 : (c4630 a b) * TCGen.eval a b TCGen.b = (c4631 a b) := rfl
theorem p16008 : (c4631 a b) * TCGen.eval a b TCGen.B = (c4630 a b) := tc_inv a b (p16007 a b)
theorem p16009 : (c4631 a b) * TCGen.eval a b TCGen.A = (c4632 a b) := rfl
theorem p16010 : (c4632 a b) * TCGen.eval a b TCGen.a = (c4631 a b) := tc_inv a b (p16009 a b)
theorem p16011 : (c4632 a b) * TCGen.eval a b TCGen.B = (c4534 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c104 a b)) (p265 a b)) (p267 a b)) (p71 a b)) (p1094 a b)) (p1096 a b)) (p5693 a b)) (p16001 a b)) (p16003 a b)) (p16005 a b)) (p16007 a b)) (p16009 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c104 a b)) (p264 a b)) (p15373 a b)) (p15394 a b)) (p15455 a b)) rfl
theorem p16012 : (c4534 a b) * TCGen.eval a b TCGen.b = (c4632 a b) := tc_inv a b (p16011 a b)
theorem p16013 : (c4614 a b) * TCGen.eval a b TCGen.b = (c4633 a b) := rfl
theorem p16014 : (c4633 a b) * TCGen.eval a b TCGen.B = (c4614 a b) := tc_inv a b (p16013 a b)
theorem p16015 : (c4633 a b) * TCGen.eval a b TCGen.a = (c4634 a b) := rfl
theorem p16016 : (c4634 a b) * TCGen.eval a b TCGen.A = (c4633 a b) := tc_inv a b (p16015 a b)
theorem p16017 : (c4634 a b) * TCGen.eval a b TCGen.a = (c1172 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c105 a b)) (p988 a b)) (p1146 a b)) (p15818 a b)) (p15327 a b)) (p15925 a b)) (p16013 a b)) (p16015 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c105 a b)) (p322 a b)) (p1598 a b)) (p3150 a b)) (p3452 a b)) rfl
theorem p16018 : (c1172 a b) * TCGen.eval a b TCGen.A = (c4634 a b) := tc_inv a b (p16017 a b)
theorem p16019 : (c4500 a b) * TCGen.eval a b TCGen.b = (c4635 a b) := rfl
theorem p16020 : (c4635 a b) * TCGen.eval a b TCGen.B = (c4500 a b) := tc_inv a b (p16019 a b)
theorem p16021 : (c4635 a b) * TCGen.eval a b TCGen.A = (c4636 a b) := rfl
theorem p16022 : (c4636 a b) * TCGen.eval a b TCGen.a = (c4635 a b) := tc_inv a b (p16021 a b)
theorem p16023 : (c4635 a b) * TCGen.eval a b TCGen.a = (c1187 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c105 a b)) (p988 a b)) (p1146 a b)) (p15818 a b)) (p15814 a b)) (p15815 a b)) (p15327 a b)) (p16019 a b)) (p16021 a b)) (p16022 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c105 a b)) (p988 a b)) (p3083 a b)) (p15868 a b)) (p3426 a b)) (p3425 a b)) (p15876 a b)) rfl
theorem p16024 : (c1187 a b) * TCGen.eval a b TCGen.A = (c4635 a b) := tc_inv a b (p16023 a b)
theorem p16025 : (c1119 a b) * TCGen.eval a b TCGen.a = (c4637 a b) := rfl
theorem p16026 : (c4637 a b) * TCGen.eval a b TCGen.A = (c1119 a b) := tc_inv a b (p16025 a b)
theorem p16027 : (c4637 a b) * TCGen.eval a b TCGen.a = (c4638 a b) := rfl
theorem p16028 : (c4638 a b) * TCGen.eval a b TCGen.A = (c4637 a b) := tc_inv a b (p16027 a b)
theorem p16029 : (c4638 a b) * TCGen.eval a b TCGen.b = (c4639 a b) := rfl
theorem p16031 : (c4639 a b) * TCGen.eval a b TCGen.b = (c4640 a b) := rfl
theorem p16032 : (c4640 a b) * TCGen.eval a b TCGen.B = (c4639 a b) := tc_inv a b (p16031 a b)
theorem p16033 : (c4640 a b) * TCGen.eval a b TCGen.a = (c4641 a b) := rfl
theorem p16034 : (c4641 a b) * TCGen.eval a b TCGen.A = (c4640 a b) := tc_inv a b (p16033 a b)
theorem p16035 : (c4641 a b) * TCGen.eval a b TCGen.a = (c1024 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c105 a b)) (p988 a b)) (p1146 a b)) (p15818 a b)) (p15764 a b)) (p16025 a b)) (p16027 a b)) (p16029 a b)) (p16031 a b)) (p16033 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c105 a b)) (p322 a b)) (p2701 a b)) (p35 a b)) (p2657 a b)) (p2659 a b)) (p3046 a b)) rfl
theorem p16036 : (c1024 a b) * TCGen.eval a b TCGen.A = (c4641 a b) := tc_inv a b (p16035 a b)
theorem p16037 : (c3177 a b) * TCGen.eval a b TCGen.B = (c4642 a b) := rfl
theorem p16038 : (c4642 a b) * TCGen.eval a b TCGen.b = (c3177 a b) := tc_inv a b (p16037 a b)
theorem p16039 : (c4642 a b) * TCGen.eval a b TCGen.A = (c4643 a b) := rfl
theorem p16040 : (c4643 a b) * TCGen.eval a b TCGen.a = (c4642 a b) := tc_inv a b (p16039 a b)
theorem p16041 : (c4643 a b) * TCGen.eval a b TCGen.a = (c384 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c105 a b)) (p988 a b)) (p1146 a b)) (p15828 a b)) (p3414 a b)) (p3413 a b)) (p15847 a b)) (p10341 a b)) (p10492 a b)) (p10491 a b)) (p10343 a b)) (p16037 a b)) (p16039 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c105 a b)) (p988 a b)) (p990 a b)) (p992 a b)) rfl
theorem p16042 : (c4642 a b) = (c384 a b) := tc_col a b rfl (p16040 a b) (p16041 a b)
theorem p16043 : (c384 a b) = (c4642 a b) := tc_sym (p16042 a b)
theorem p16044 : (c4642 a b) = (c384 a b) := tc_sym (p16043 a b)
theorem p16045 : (c384 a b) = (c4642 a b) := tc_sym (p16044 a b)
theorem p16046 : (c384 a b) * TCGen.eval a b TCGen.A = (c4643 a b) := tc_cong a b (p16045 a b) (p16039 a b) rfl
theorem p16047 : (c4643 a b) * TCGen.eval a b TCGen.a = (c384 a b) := tc_inv a b (p16046 a b)
theorem p16048 : (c384 a b) = (c4642 a b) := tc_sym (p16044 a b)
theorem p16049 : (c384 a b) * TCGen.eval a b TCGen.b = (c3177 a b) := tc_cong a b (p16048 a b) (p16038 a b) rfl
theorem p16050 : (c3177 a b) * TCGen.eval a b TCGen.B = (c384 a b) := tc_inv a b (p16049 a b)
theorem p16051 : (c4638 a b) * TCGen.eval a b TCGen.B = (c4644 a b) := rfl
theorem p16052 : (c4644 a b) * TCGen.eval a b TCGen.b = (c4638 a b) := tc_inv a b (p16051 a b)
theorem p16053 : (c4644 a b) * TCGen.eval a b TCGen.B = (c4645 a b) := rfl
theorem p16054 : (c4645 a b) * TCGen.eval a b TCGen.b = (c4644 a b) := tc_inv a b (p16053 a b)
theorem p16055 : (c4645 a b) * TCGen.eval a b TCGen.a = (c4646 a b) := rfl
theorem p16056 : (c4646 a b) * TCGen.eval a b TCGen.A = (c4645 a b) := tc_inv a b (p16055 a b)
theorem p16057 : (c4646 a b) * TCGen.eval a b TCGen.a = (c1021 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c105 a b)) (p988 a b)) (p1146 a b)) (p15828 a b)) (p3312 a b)) (p16025 a b)) (p16027 a b)) (p16051 a b)) (p16053 a b)) (p16055 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c105 a b)) (p267 a b)) (p37 a b)) (p35 a b)) (p2657 a b)) (p3042 a b)) (p3040 a b)) rfl
theorem p16058 : (c1021 a b) * TCGen.eval a b TCGen.A = (c4646 a b) := tc_inv a b (p16057 a b)
theorem p16059 : (c2738 a b) * TCGen.eval a b TCGen.B = (c4647 a b) := rfl
theorem p16060 : (c4647 a b) * TCGen.eval a b TCGen.b = (c2738 a b) := tc_inv a b (p16059 a b)
theorem p16061 : (c4647 a b) * TCGen.eval a b TCGen.a = (c4648 a b) := rfl
theorem p16062 : (c4648 a b) * TCGen.eval a b TCGen.A = (c4647 a b) := tc_inv a b (p16061 a b)
theorem p16063 : (c4648 a b) * TCGen.eval a b TCGen.b = (c4649 a b) := rfl
theorem p16064 : (c4649 a b) * TCGen.eval a b TCGen.B = (c4648 a b) := tc_inv a b (p16063 a b)
theorem p16065 : (c4649 a b) * TCGen.eval a b TCGen.a = (c4650 a b) := rfl
theorem p16066 : (c4650 a b) * TCGen.eval a b TCGen.A = (c4649 a b) := tc_inv a b (p16065 a b)
theorem p16067 : (c4650 a b) * TCGen.eval a b TCGen.B = (c4651 a b) := rfl
theorem p16068 : (c4651 a b) * TCGen.eval a b TCGen.b = (c4650 a b) := tc_inv a b (p16067 a b)
theorem p16069 : (c4651 a b) * TCGen.eval a b TCGen.a = (c4652 a b) := rfl
theorem p16070 : (c4652 a b) * TCGen.eval a b TCGen.A = (c4651 a b) := tc_inv a b (p16069 a b)
theorem p16071 : (c4652 a b) * TCGen.eval a b TCGen.b = (c4100 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c105 a b)) (p988 a b)) (p990 a b)) (p9071 a b)) (p16059 a b)) (p16061 a b)) (p16063 a b)) (p16065 a b)) (p16067 a b)) (p16069 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c105 a b)) (p267 a b)) (p71 a b)) (p1094 a b)) (p1198 a b)) (p5677 a b)) (p13987 a b)) rfl
theorem p16072 : (c4100 a b) * TCGen.eval a b TCGen.B = (c4652 a b) := tc_inv a b (p16071 a b)
theorem p16073 : (c3177 a b) * TCGen.eval a b TCGen.a = (c4653 a b) := rfl
theorem p16075 : (c4653 a b) * TCGen.eval a b TCGen.b = (c4654 a b) := rfl
theorem p16076 : (c4654 a b) * TCGen.eval a b TCGen.B = (c4653 a b) := tc_inv a b (p16075 a b)
theorem p16077 : (c4654 a b) * TCGen.eval a b TCGen.A = (c4655 a b) := rfl
theorem p16078 : (c4655 a b) * TCGen.eval a b TCGen.a = (c4654 a b) := tc_inv a b (p16077 a b)
theorem p16079 : (c4655 a b) * TCGen.eval a b TCGen.b = (c4656 a b) := rfl
theorem p16081 : (c4656 a b) * TCGen.eval a b TCGen.a = (c4657 a b) := rfl
theorem p16083 : (c4657 a b) * TCGen.eval a b TCGen.b = (c4658 a b) := rfl
theorem p16084 : (c4658 a b) * TCGen.eval a b TCGen.B = (c4657 a b) := tc_inv a b (p16083 a b)
theorem p16085 : (c4658 a b) * TCGen.eval a b TCGen.A = (c4467 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c105 a b)) (p988 a b)) (p990 a b)) (p992 a b)) (p16049 a b)) (p16073 a b)) (p16075 a b)) (p16077 a b)) (p16079 a b)) (p16081 a b)) (p16083 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c105 a b)) (p322 a b)) (p3055 a b)) (p3174 a b)) (p3391 a b)) (p15243 a b)) rfl
theorem p16086 : (c4467 a b) * TCGen.eval a b TCGen.a = (c4658 a b) := tc_inv a b (p16085 a b)
theorem p16087 : (c4647 a b) * TCGen.eval a b TCGen.B = (c1139 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c105 a b)) (p988 a b)) (p3083 a b)) (p5834 a b)) (p3080 a b)) (p9071 a b)) (p16059 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c105 a b)) (p267 a b)) (p37 a b)) (p2702 a b)) (p1598 a b)) (p2704 a b)) (p1600 a b)) (p1593 a b)) (p3371 a b)) (p3369 a b)) rfl
theorem p16088 : (c1139 a b) * TCGen.eval a b TCGen.b = (c4647 a b) := tc_inv a b (p16087 a b)
theorem p16089 : (c3922 a b) * TCGen.eval a b TCGen.a = (c4659 a b) := rfl
theorem p16091 : (c4659 a b) * TCGen.eval a b TCGen.a = (c3927 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p4885 a b)) (p212 a b)) (p4918 a b)) (p4946 a b)) (p12913 a b)) (p12929 a b)) (p16089 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p271 a b)) (p273 a b)) (p13687 a b)) (p12954 a b)) rfl
theorem p16092 : (c3927 a b) * TCGen.eval a b TCGen.A = (c4659 a b) := tc_inv a b (p16091 a b)
theorem p16093 : (c3977 a b) * TCGen.eval a b TCGen.b = (c4660 a b) := rfl
theorem p16095 : (c4660 a b) * TCGen.eval a b TCGen.b = (c4661 a b) := rfl
theorem p16097 : (c4661 a b) * TCGen.eval a b TCGen.a = (c4662 a b) := rfl
theorem p16098 : (c4662 a b) * TCGen.eval a b TCGen.A = (c4661 a b) := tc_inv a b (p16097 a b)
theorem p16099 : (c4662 a b) * TCGen.eval a b TCGen.b = (c4663 a b) := rfl
theorem p16100 : (c4663 a b) * TCGen.eval a b TCGen.B = (c4662 a b) := tc_inv a b (p16099 a b)
theorem p16101 : (c4663 a b) * TCGen.eval a b TCGen.b = (c4004 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p4885 a b)) (p4887 a b)) (p5261 a b)) (p13139 a b)) (p16093 a b)) (p16095 a b)) (p16097 a b)) (p16099 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p5064 a b)) (p13218 a b)) (p13208 a b)) rfl
theorem p16102 : (c4004 a b) * TCGen.eval a b TCGen.B = (c4663 a b) := tc_inv a b (p16101 a b)
theorem p16103 : (c3977 a b) * TCGen.eval a b TCGen.B = (c4664 a b) := rfl
theorem p16104 : (c4664 a b) * TCGen.eval a b TCGen.b = (c3977 a b) := tc_inv a b (p16103 a b)
theorem p16105 : (c4664 a b) * TCGen.eval a b TCGen.B = (c4665 a b) := rfl
theorem p16106 : (c4665 a b) * TCGen.eval a b TCGen.b = (c4664 a b) := tc_inv a b (p16105 a b)
theorem p16107 : (c4665 a b) * TCGen.eval a b TCGen.a = (c4666 a b) := rfl
theorem p16108 : (c4666 a b) * TCGen.eval a b TCGen.A = (c4665 a b) := tc_inv a b (p16107 a b)
theorem p16109 : (c4666 a b) * TCGen.eval a b TCGen.B = (c4667 a b) := rfl
theorem p16110 : (c4667 a b) * TCGen.eval a b TCGen.b = (c4666 a b) := tc_inv a b (p16109 a b)
theorem p16111 : (c4667 a b) * TCGen.eval a b TCGen.B = (c4004 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p4885 a b)) (p801 a b)) (p13113 a b)) (p13139 a b)) (p16103 a b)) (p16105 a b)) (p16107 a b)) (p16109 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p271 a b)) (p13002 a b)) (p13208 a b)) rfl
theorem p16112 : (c4004 a b) * TCGen.eval a b TCGen.b = (c4667 a b) := tc_inv a b (p16111 a b)
theorem p16113 : (c684 a b) * TCGen.eval a b TCGen.a = (c4668 a b) := rfl
theorem p16114 : (c4668 a b) * TCGen.eval a b TCGen.A = (c684 a b) := tc_inv a b (p16113 a b)
theorem p16115 : (c4668 a b) * TCGen.eval a b TCGen.b = (c4669 a b) := rfl
theorem p16117 : (c4669 a b) * TCGen.eval a b TCGen.a = (c4670 a b) := rfl
theorem p16119 : (c4670 a b) * TCGen.eval a b TCGen.a = (c4671 a b) := rfl
theorem p16121 : (c4671 a b) * TCGen.eval a b TCGen.a = (c4672 a b) := rfl
theorem p16122 : (c4672 a b) * TCGen.eval a b TCGen.A = (c4671 a b) := tc_inv a b (p16121 a b)
theorem p16123 : (c4672 a b) * TCGen.eval a b TCGen.b = (c4673 a b) := rfl
theorem p16124 : (c4673 a b) * TCGen.eval a b TCGen.B = (c4672 a b) := tc_inv a b (p16123 a b)
theorem p16125 : (c4673 a b) * TCGen.eval a b TCGen.a = (c1635 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p4885 a b)) (p212 a b)) (p213 a b)) (p4933 a b)) (p4939 a b)) (p2053 a b)) (p16113 a b)) (p16115 a b)) (p16117 a b)) (p16119 a b)) (p16121 a b)) (p16123 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p5064 a b)) (p5062 a b)) (p5060 a b)) rfl
theorem p16126 : (c1635 a b) * TCGen.eval a b TCGen.A = (c4673 a b) := tc_inv a b (p16125 a b)
theorem p16127 : (c3909 a b) * TCGen.eval a b TCGen.b = (c4674 a b) := rfl
theorem p16129 : (c4674 a b) * TCGen.eval a b TCGen.a = (c4675 a b) := rfl
theorem p16131 : (c4675 a b) * TCGen.eval a b TCGen.a = (c4676 a b) := rfl
theorem p16132 : (c4676 a b) * TCGen.eval a b TCGen.A = (c4675 a b) := tc_inv a b (p16131 a b)
theorem p16133 : (c4676 a b) * TCGen.eval a b TCGen.b = (c4677 a b) := rfl
theorem p16135 : (c4677 a b) * TCGen.eval a b TCGen.b = (c4678 a b) := rfl
theorem p16136 : (c4678 a b) * TCGen.eval a b TCGen.B = (c4677 a b) := tc_inv a b (p16135 a b)
theorem p16137 : (c4678 a b) * TCGen.eval a b TCGen.a = (c4004 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p4885 a b)) (p212 a b)) (p210 a b)) (p582 a b)) (p4889 a b)) (p5052 a b)) (p12895 a b)) (p16127 a b)) (p16129 a b)) (p16131 a b)) (p16133 a b)) (p16135 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p5064 a b)) (p13218 a b)) (p13208 a b)) rfl
theorem p16138 : (c4004 a b) * TCGen.eval a b TCGen.A = (c4678 a b) := tc_inv a b (p16137 a b)
theorem p16139 : (c3688 a b) * TCGen.eval a b TCGen.B = (c4679 a b) := rfl
theorem p16141 : (c4679 a b) * TCGen.eval a b TCGen.a = (c4680 a b) := rfl
theorem p16143 : (c4680 a b) * TCGen.eval a b TCGen.a = (c4681 a b) := rfl
theorem p16145 : (c4681 a b) * TCGen.eval a b TCGen.B = (c4682 a b) := rfl
theorem p16147 : (c4682 a b) * TCGen.eval a b TCGen.B = (c4678 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p4885 a b)) (p212 a b)) (p4918 a b)) (p585 a b)) (p4889 a b)) (p5052 a b)) (p12237 a b)) (p16139 a b)) (p16141 a b)) (p16143 a b)) (p16145 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p271 a b)) (p13002 a b)) (p13208 a b)) (p16138 a b)) rfl
theorem p16148 : (c4678 a b) * TCGen.eval a b TCGen.b = (c4682 a b) := tc_inv a b (p16147 a b)
theorem p16149 : (c4291 a b) * TCGen.eval a b TCGen.b = (c4683 a b) := rfl
theorem p16151 : (c4683 a b) * TCGen.eval a b TCGen.a = (c4684 a b) := rfl
theorem p16153 : (c4684 a b) * TCGen.eval a b TCGen.B = (c4685 a b) := rfl
theorem p16155 : (c4685 a b) * TCGen.eval a b TCGen.a = (c4686 a b) := rfl
theorem p16157 : (c4686 a b) * TCGen.eval a b TCGen.b = (c4687 a b) := rfl
theorem p16158 : (c4687 a b) * TCGen.eval a b TCGen.B = (c4686 a b) := tc_inv a b (p16157 a b)
theorem p16159 : (c4687 a b) * TCGen.eval a b TCGen.a = (c4688 a b) := rfl
theorem p16161 : (c4688 a b) * TCGen.eval a b TCGen.B = (c4689 a b) := rfl
theorem p16162 : (c4689 a b) * TCGen.eval a b TCGen.b = (c4688 a b) := tc_inv a b (p16161 a b)
theorem p16163 : (c4689 a b) * TCGen.eval a b TCGen.a = (c4029 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p4885 a b)) (p4887 a b)) (p1972 a b)) (p11424 a b)) (p14706 a b)) (p16149 a b)) (p16151 a b)) (p16153 a b)) (p16155 a b)) (p16157 a b)) (p16159 a b)) (p16161 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p271 a b)) (p273 a b)) (p13347 a b)) rfl
theorem p16164 : (c4029 a b) * TCGen.eval a b TCGen.A = (c4689 a b) := tc_inv a b (p16163 a b)
theorem p16165 : (c3931 a b) * TCGen.eval a b TCGen.b = (c4690 a b) := rfl
theorem p16166 : (c4690 a b) * TCGen.eval a b TCGen.B = (c3931 a b) := tc_inv a b (p16165 a b)
theorem p16167 : (c4690 a b) * TCGen.eval a b TCGen.A = (c4691 a b) := rfl
theorem p16168 : (c4691 a b) * TCGen.eval a b TCGen.a = (c4690 a b) := tc_inv a b (p16167 a b)
theorem p16169 : (c4691 a b) * TCGen.eval a b TCGen.b = (c4692 a b) := rfl
theorem p16170 : (c4692 a b) * TCGen.eval a b TCGen.B = (c4691 a b) := tc_inv a b (p16169 a b)
theorem p16171 : (c4692 a b) * TCGen.eval a b TCGen.a = (c4693 a b) := rfl
theorem p16172 : (c4693 a b) * TCGen.eval a b TCGen.A = (c4692 a b) := tc_inv a b (p16171 a b)
theorem p16173 : (c4693 a b) * TCGen.eval a b TCGen.b = (c4694 a b) := rfl
theorem p16174 : (c4694 a b) * TCGen.eval a b TCGen.B = (c4693 a b) := tc_inv a b (p16173 a b)
theorem p16175 : (c4694 a b) * TCGen.eval a b TCGen.A = (c4695 a b) := rfl
theorem p16176 : (c4695 a b) * TCGen.eval a b TCGen.a = (c4694 a b) := tc_inv a b (p16175 a b)
theorem p16177 : (c4695 a b) * TCGen.eval a b TCGen.b = (c3943 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p4885 a b)) (p4887 a b)) (p5582 a b)) (p14138 a b)) (p12992 a b)) (p16165 a b)) (p16167 a b)) (p16169 a b)) (p16171 a b)) (p16173 a b)) (p16175 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p5064 a b)) (p12899 a b)) (p13031 a b)) (p13027 a b)) rfl
theorem p16178 : (c3943 a b) * TCGen.eval a b TCGen.B = (c4695 a b) := tc_inv a b (p16177 a b)
theorem p16179 : (c4233 a b) * TCGen.eval a b TCGen.A = (c4696 a b) := rfl
theorem p16180 : (c4696 a b) * TCGen.eval a b TCGen.a = (c4233 a b) := tc_inv a b (p16179 a b)
theorem p16181 : (c4696 a b) * TCGen.eval a b TCGen.B = (c4697 a b) := rfl
theorem p16182 : (c4697 a b) * TCGen.eval a b TCGen.b = (c4696 a b) := tc_inv a b (p16181 a b)
theorem p16183 : (c4697 a b) * TCGen.eval a b TCGen.a = (c4698 a b) := rfl
theorem p16184 : (c4698 a b) * TCGen.eval a b TCGen.A = (c4697 a b) := tc_inv a b (p16183 a b)
theorem p16185 : (c4698 a b) * TCGen.eval a b TCGen.b = (c4699 a b) := rfl
theorem p16186 : (c4699 a b) * TCGen.eval a b TCGen.B = (c4698 a b) := tc_inv a b (p16185 a b)
theorem p16187 : (c4699 a b) * TCGen.eval a b TCGen.A = (c4700 a b) := rfl
theorem p16188 : (c4700 a b) * TCGen.eval a b TCGen.a = (c4699 a b) := tc_inv a b (p16187 a b)
theorem p16189 : (c4700 a b) * TCGen.eval a b TCGen.B = (c4701 a b) := rfl
theorem p16190 : (c4701 a b) * TCGen.eval a b TCGen.b = (c4700 a b) := tc_inv a b (p16189 a b)
theorem p16191 : (c4701 a b) * TCGen.eval a b TCGen.a = (c4021 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p4885 a b)) (p4887 a b)) (p5582 a b)) (p5580 a b)) (p14224 a b)) (p14470 a b)) (p16179 a b)) (p16181 a b)) (p16183 a b)) (p16185 a b)) (p16187 a b)) (p16189 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p271 a b)) (p2035 a b)) (p13329 a b)) rfl
theorem p16192 : (c4021 a b) * TCGen.eval a b TCGen.A = (c4701 a b) := tc_inv a b (p16191 a b)
theorem p16193 : (c303 a b) * TCGen.eval a b TCGen.b = (c4702 a b) := rfl
theorem p16194 : (c4702 a b) * TCGen.eval a b TCGen.B = (c303 a b) := tc_inv a b (p16193 a b)
theorem p16195 : (c4702 a b) * TCGen.eval a b TCGen.b = (c4703 a b) := rfl
theorem p16196 : (c4703 a b) * TCGen.eval a b TCGen.B = (c4702 a b) := tc_inv a b (p16195 a b)
theorem p16197 : (c4703 a b) * TCGen.eval a b TCGen.b = (c4704 a b) := rfl
theorem p16198 : (c4704 a b) * TCGen.eval a b TCGen.B = (c4703 a b) := tc_inv a b (p16197 a b)
theorem p16199 : (c4704 a b) * TCGen.eval a b TCGen.a = (c4705 a b) := rfl
theorem p16200 : (c4705 a b) * TCGen.eval a b TCGen.A = (c4704 a b) := tc_inv a b (p16199 a b)
theorem p16201 : (c4705 a b) * TCGen.eval a b TCGen.b = (c4706 a b) := rfl
theorem p16202 : (c4706 a b) * TCGen.eval a b TCGen.B = (c4705 a b) := tc_inv a b (p16201 a b)
theorem p16203 : (c4706 a b) * TCGen.eval a b TCGen.b = (c4029 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p4885 a b)) (p4887 a b)) (p5261 a b)) (p13112 a b)) (p799 a b)) (p16193 a b)) (p16195 a b)) (p16197 a b)) (p16199 a b)) (p16201 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p5064 a b)) (p13218 a b)) (p13003 a b)) (p273 a b)) (p13347 a b)) rfl
theorem p16204 : (c4029 a b) * TCGen.eval a b TCGen.B = (c4706 a b) := tc_inv a b (p16203 a b)
theorem p16205 : (c3526 a b) * TCGen.eval a b TCGen.B = (c4707 a b) := rfl
theorem p16206 : (c4707 a b) * TCGen.eval a b TCGen.b = (c3526 a b) := tc_inv a b (p16205 a b)
theorem p16207 : (c4707 a b) * TCGen.eval a b TCGen.B = (c4708 a b) := rfl
theorem p16208 : (c4708 a b) * TCGen.eval a b TCGen.b = (c4707 a b) := tc_inv a b (p16207 a b)
theorem p16209 : (c4708 a b) * TCGen.eval a b TCGen.a = (c4709 a b) := rfl
theorem p16210 : (c4709 a b) * TCGen.eval a b TCGen.A = (c4708 a b) := tc_inv a b (p16209 a b)
theorem p16211 : (c4709 a b) * TCGen.eval a b TCGen.B = (c4710 a b) := rfl
theorem p16212 : (c4710 a b) * TCGen.eval a b TCGen.b = (c4709 a b) := tc_inv a b (p16211 a b)
theorem p16213 : (c4710 a b) * TCGen.eval a b TCGen.B = (c1996 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p4885 a b)) (p801 a b)) (p13113 a b)) (p5260 a b)) (p1972 a b)) (p11424 a b)) (p16205 a b)) (p16207 a b)) (p16209 a b)) (p16211 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c106 a b)) (p271 a b)) (p13002 a b)) (p13217 a b)) (p5062 a b)) (p6187 a b)) rfl
theorem p16214 : (c1996 a b) * TCGen.eval a b TCGen.b = (c4710 a b) := tc_inv a b (p16213 a b)
theorem p16218 : (c302 a b) * TCGen.eval a b TCGen.B = (c4712 a b) := rfl
theorem p16219 : (c4712 a b) * TCGen.eval a b TCGen.b = (c302 a b) := tc_inv a b (p16218 a b)
theorem p16221 : (c4013 a b) * TCGen.eval a b TCGen.B = (c4713 a b) := rfl
theorem p16227 : (c109 a b) * TCGen.eval a b TCGen.b = (c4715 a b) := rfl
theorem p16228 : (c4715 a b) * TCGen.eval a b TCGen.B = (c109 a b) := tc_inv a b (p16227 a b)
theorem p16230 : (c4022 a b) * TCGen.eval a b TCGen.B = (c4716 a b) := rfl
theorem p16232 : (c4716 a b) * TCGen.eval a b TCGen.a = (c4667 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p2035 a b)) (p13329 a b)) (p13331 a b)) (p16230 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p13002 a b)) (p13208 a b)) (p16112 a b)) rfl
theorem p16233 : (c4667 a b) * TCGen.eval a b TCGen.A = (c4716 a b) := tc_inv a b (p16232 a b)
theorem p16234 : (c784 a b) * TCGen.eval a b TCGen.a = (c4717 a b) := rfl
theorem p16235 : (c4717 a b) * TCGen.eval a b TCGen.A = (c784 a b) := tc_inv a b (p16234 a b)
theorem p16236 : (c4717 a b) * TCGen.eval a b TCGen.a = (c4718 a b) := rfl
theorem p16237 : (c4718 a b) * TCGen.eval a b TCGen.A = (c4717 a b) := tc_inv a b (p16236 a b)
theorem p16238 : (c4718 a b) * TCGen.eval a b TCGen.B = (c4719 a b) := rfl
theorem p16239 : (c4719 a b) * TCGen.eval a b TCGen.b = (c4718 a b) := tc_inv a b (p16238 a b)
theorem p16240 : (c4719 a b) * TCGen.eval a b TCGen.a = (c4720 a b) := rfl
theorem p16241 : (c4720 a b) * TCGen.eval a b TCGen.A = (c4719 a b) := tc_inv a b (p16240 a b)
theorem p16242 : (c4720 a b) * TCGen.eval a b TCGen.a = (c4682 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p2035 a b)) (p2312 a b)) (p2310 a b)) (p16234 a b)) (p16236 a b)) (p16238 a b)) (p16240 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p13002 a b)) (p13208 a b)) (p16138 a b)) (p16148 a b)) rfl
theorem p16243 : (c4682 a b) * TCGen.eval a b TCGen.A = (c4720 a b) := tc_inv a b (p16242 a b)
theorem p16244 : (c4039 a b) * TCGen.eval a b TCGen.A = (c4721 a b) := rfl
theorem p16245 : (c4721 a b) * TCGen.eval a b TCGen.a = (c4039 a b) := tc_inv a b (p16244 a b)
theorem p16247 : (c4173 a b) * TCGen.eval a b TCGen.b = (c4722 a b) := rfl
theorem p16249 : (c4722 a b) * TCGen.eval a b TCGen.b = (c4723 a b) := rfl
theorem p16250 : (c4723 a b) * TCGen.eval a b TCGen.B = (c4722 a b) := tc_inv a b (p16249 a b)
theorem p16251 : (c4723 a b) * TCGen.eval a b TCGen.a = (c4713 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p2035 a b)) (p2050 a b)) (p13374 a b)) (p14279 a b)) (p16247 a b)) (p16249 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p272 a b)) (p5064 a b)) (p5062 a b)) (p13250 a b)) (p16221 a b)) rfl
theorem p16252 : (c4713 a b) * TCGen.eval a b TCGen.A = (c4723 a b) := tc_inv a b (p16251 a b)
theorem p16253 : (c4172 a b) * TCGen.eval a b TCGen.B = (c4724 a b) := rfl
theorem p16254 : (c4724 a b) * TCGen.eval a b TCGen.b = (c4172 a b) := tc_inv a b (p16253 a b)
theorem p16255 : (c4724 a b) * TCGen.eval a b TCGen.a = (c4710 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p2035 a b)) (p13329 a b)) (p13371 a b)) (p14279 a b)) (p14277 a b)) (p16253 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p13002 a b)) (p13217 a b)) (p5062 a b)) (p6187 a b)) (p16214 a b)) rfl
theorem p16256 : (c4710 a b) * TCGen.eval a b TCGen.A = (c4724 a b) := tc_inv a b (p16255 a b)
theorem p16257 : (c4030 a b) * TCGen.eval a b TCGen.a = (c4725 a b) := rfl
theorem p16259 : (c4725 a b) * TCGen.eval a b TCGen.a = (c4726 a b) := rfl
theorem p16261 : (c4726 a b) * TCGen.eval a b TCGen.B = (c4727 a b) := rfl
theorem p16263 : (c4727 a b) * TCGen.eval a b TCGen.a = (c4728 a b) := rfl
theorem p16265 : (c4728 a b) * TCGen.eval a b TCGen.a = (c4729 a b) := rfl
theorem p16266 : (c4729 a b) * TCGen.eval a b TCGen.A = (c4728 a b) := tc_inv a b (p16265 a b)
theorem p16267 : (c4729 a b) * TCGen.eval a b TCGen.a = (c4730 a b) := rfl
theorem p16269 : (c4730 a b) * TCGen.eval a b TCGen.B = (c4731 a b) := rfl
theorem p16271 : (c4731 a b) * TCGen.eval a b TCGen.a = (c4678 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p2035 a b)) (p2312 a b)) (p13686 a b)) (p13347 a b)) (p13349 a b)) (p16257 a b)) (p16259 a b)) (p16261 a b)) (p16263 a b)) (p16265 a b)) (p16267 a b)) (p16269 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p13002 a b)) (p13208 a b)) (p16138 a b)) rfl
theorem p16273 : (c3928 a b) * TCGen.eval a b TCGen.b = (c4732 a b) := rfl
theorem p16274 : (c4732 a b) * TCGen.eval a b TCGen.B = (c3928 a b) := tc_inv a b (p16273 a b)
theorem p16275 : (c4732 a b) * TCGen.eval a b TCGen.A = (c4733 a b) := rfl
theorem p16276 : (c4733 a b) * TCGen.eval a b TCGen.a = (c4732 a b) := tc_inv a b (p16275 a b)
theorem p16277 : (c4732 a b) * TCGen.eval a b TCGen.a = (c4734 a b) := rfl
theorem p16278 : (c4734 a b) * TCGen.eval a b TCGen.A = (c4732 a b) := tc_inv a b (p16277 a b)
theorem p16279 : (c4734 a b) * TCGen.eval a b TCGen.b = (c4735 a b) := rfl
theorem p16280 : (c4735 a b) * TCGen.eval a b TCGen.B = (c4734 a b) := tc_inv a b (p16279 a b)
theorem p16281 : (c4735 a b) * TCGen.eval a b TCGen.A = (c4736 a b) := rfl
theorem p16282 : (c4736 a b) * TCGen.eval a b TCGen.a = (c4735 a b) := tc_inv a b (p16281 a b)
theorem p16283 : (c4736 a b) * TCGen.eval a b TCGen.a = (c4701 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p2035 a b)) (p2312 a b)) (p12954 a b)) (p16092 a b)) (p16091 a b)) (p12956 a b)) (p16273 a b)) (p16275 a b)) (p16276 a b)) (p16277 a b)) (p16279 a b)) (p16281 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p2035 a b)) (p13329 a b)) (p16192 a b)) rfl
theorem p16284 : (c4735 a b) = (c4701 a b) := tc_col a b rfl (p16282 a b) (p16283 a b)
theorem p16285 : (c4701 a b) = (c4735 a b) := tc_sym (p16284 a b)
theorem p16286 : (c4735 a b) = (c4701 a b) := tc_sym (p16285 a b)
theorem p16287 : (c4701 a b) = (c4735 a b) := tc_sym (p16286 a b)
theorem p16288 : (c4701 a b) * TCGen.eval a b TCGen.A = (c4736 a b) := tc_cong a b (p16287 a b) (p16281 a b) rfl
theorem p16290 : (c4701 a b) = (c4735 a b) := tc_sym (p16286 a b)
theorem p16291 : (c4701 a b) * TCGen.eval a b TCGen.B = (c4734 a b) := tc_cong a b (p16290 a b) (p16280 a b) rfl
theorem p16293 : (c3927 a b) * TCGen.eval a b TCGen.b = (c4737 a b) := rfl
theorem p16294 : (c4737 a b) * TCGen.eval a b TCGen.B = (c3927 a b) := tc_inv a b (p16293 a b)
theorem p16295 : (c4737 a b) * TCGen.eval a b TCGen.a = (c4738 a b) := rfl
theorem p16296 : (c4738 a b) * TCGen.eval a b TCGen.A = (c4737 a b) := tc_inv a b (p16295 a b)
theorem p16297 : (c4738 a b) * TCGen.eval a b TCGen.a = (c4739 a b) := rfl
theorem p16298 : (c4739 a b) * TCGen.eval a b TCGen.A = (c4738 a b) := tc_inv a b (p16297 a b)
theorem p16299 : (c4739 a b) * TCGen.eval a b TCGen.b = (c4740 a b) := rfl
theorem p16300 : (c4740 a b) * TCGen.eval a b TCGen.B = (c4739 a b) := tc_inv a b (p16299 a b)
theorem p16301 : (c4740 a b) * TCGen.eval a b TCGen.b = (c4741 a b) := rfl
theorem p16302 : (c4741 a b) * TCGen.eval a b TCGen.B = (c4740 a b) := tc_inv a b (p16301 a b)
theorem p16303 : (c4741 a b) * TCGen.eval a b TCGen.a = (c4742 a b) := rfl
theorem p16304 : (c4742 a b) * TCGen.eval a b TCGen.A = (c4741 a b) := tc_inv a b (p16303 a b)
theorem p16305 : (c4742 a b) * TCGen.eval a b TCGen.a = (c4743 a b) := rfl
theorem p16306 : (c4743 a b) * TCGen.eval a b TCGen.A = (c4742 a b) := tc_inv a b (p16305 a b)
theorem p16307 : (c4743 a b) * TCGen.eval a b TCGen.b = (c1596 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p2035 a b)) (p2312 a b)) (p12954 a b)) (p16293 a b)) (p16295 a b)) (p16297 a b)) (p16299 a b)) (p16301 a b)) (p16303 a b)) (p16305 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p272 a b)) (p5064 a b)) (p5062 a b)) (p5060 a b)) (p5058 a b)) rfl
theorem p16308 : (c1596 a b) * TCGen.eval a b TCGen.B = (c4743 a b) := tc_inv a b (p16307 a b)
theorem p16309 : (c4717 a b) * TCGen.eval a b TCGen.B = (c4744 a b) := rfl
theorem p16310 : (c4744 a b) * TCGen.eval a b TCGen.b = (c4717 a b) := tc_inv a b (p16309 a b)
theorem p16311 : (c4744 a b) * TCGen.eval a b TCGen.A = (c4745 a b) := rfl
theorem p16312 : (c4745 a b) * TCGen.eval a b TCGen.a = (c4744 a b) := tc_inv a b (p16311 a b)
theorem p16313 : (c4744 a b) * TCGen.eval a b TCGen.a = (c4746 a b) := rfl
theorem p16314 : (c4746 a b) * TCGen.eval a b TCGen.A = (c4744 a b) := tc_inv a b (p16313 a b)
theorem p16315 : (c4746 a b) * TCGen.eval a b TCGen.B = (c593 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p2035 a b)) (p2312 a b)) (p2310 a b)) (p2308 a b)) (p2307 a b)) (p16234 a b)) (p16309 a b)) (p16311 a b)) (p16312 a b)) (p16313 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p2035 a b)) (p2050 a b)) (p13710 a b)) (p1756 a b)) (p1755 a b)) rfl
theorem p16316 : (c593 a b) * TCGen.eval a b TCGen.b = (c4746 a b) := tc_inv a b (p16315 a b)
theorem p16317 : (c784 a b) * TCGen.eval a b TCGen.B = (c4747 a b) := rfl
theorem p16318 : (c4747 a b) * TCGen.eval a b TCGen.b = (c784 a b) := tc_inv a b (p16317 a b)
theorem p16319 : (c4747 a b) * TCGen.eval a b TCGen.a = (c4748 a b) := rfl
theorem p16321 : (c4748 a b) * TCGen.eval a b TCGen.a = (c4749 a b) := rfl
theorem p16323 : (c4749 a b) * TCGen.eval a b TCGen.B = (c4750 a b) := rfl
theorem p16325 : (c4750 a b) * TCGen.eval a b TCGen.B = (c4751 a b) := rfl
theorem p16326 : (c4751 a b) * TCGen.eval a b TCGen.b = (c4750 a b) := tc_inv a b (p16325 a b)
theorem p16327 : (c4751 a b) * TCGen.eval a b TCGen.a = (c4752 a b) := rfl
theorem p16328 : (c4752 a b) * TCGen.eval a b TCGen.A = (c4751 a b) := tc_inv a b (p16327 a b)
theorem p16329 : (c4752 a b) * TCGen.eval a b TCGen.a = (c4753 a b) := rfl
theorem p16330 : (c4753 a b) * TCGen.eval a b TCGen.A = (c4752 a b) := tc_inv a b (p16329 a b)
theorem p16331 : (c4753 a b) * TCGen.eval a b TCGen.B = (c4754 a b) := rfl
theorem p16332 : (c4754 a b) * TCGen.eval a b TCGen.b = (c4753 a b) := tc_inv a b (p16331 a b)
theorem p16333 : (c4754 a b) * TCGen.eval a b TCGen.B = (c1635 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p2035 a b)) (p2312 a b)) (p2310 a b)) (p16317 a b)) (p16319 a b)) (p16321 a b)) (p16323 a b)) (p16325 a b)) (p16327 a b)) (p16329 a b)) (p16331 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p13002 a b)) (p13217 a b)) (p5062 a b)) (p5060 a b)) rfl
theorem p16334 : (c1635 a b) * TCGen.eval a b TCGen.b = (c4754 a b) := tc_inv a b (p16333 a b)
theorem p16335 : (c667 a b) * TCGen.eval a b TCGen.a = (c4755 a b) := rfl
theorem p16336 : (c4755 a b) * TCGen.eval a b TCGen.A = (c667 a b) := tc_inv a b (p16335 a b)
theorem p16337 : (c4755 a b) * TCGen.eval a b TCGen.B = (c4756 a b) := rfl
theorem p16339 : (c4756 a b) * TCGen.eval a b TCGen.a = (c4757 a b) := rfl
theorem p16340 : (c4757 a b) * TCGen.eval a b TCGen.A = (c4756 a b) := tc_inv a b (p16339 a b)
theorem p16341 : (c4757 a b) * TCGen.eval a b TCGen.b = (c4758 a b) := rfl
theorem p16342 : (c4758 a b) * TCGen.eval a b TCGen.B = (c4757 a b) := tc_inv a b (p16341 a b)
theorem p16343 : (c4758 a b) * TCGen.eval a b TCGen.a = (c4759 a b) := rfl
theorem p16344 : (c4759 a b) * TCGen.eval a b TCGen.A = (c4758 a b) := tc_inv a b (p16343 a b)
theorem p16345 : (c4759 a b) * TCGen.eval a b TCGen.B = (c4760 a b) := rfl
theorem p16346 : (c4760 a b) * TCGen.eval a b TCGen.b = (c4759 a b) := tc_inv a b (p16345 a b)
theorem p16347 : (c4760 a b) * TCGen.eval a b TCGen.a = (c4663 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p2035 a b)) (p2050 a b)) (p1877 a b)) (p1996 a b)) (p1862 a b)) (p2003 a b)) (p16335 a b)) (p16337 a b)) (p16339 a b)) (p16341 a b)) (p16343 a b)) (p16345 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p13002 a b)) (p13208 a b)) (p16102 a b)) rfl
theorem p16348 : (c4663 a b) * TCGen.eval a b TCGen.A = (c4760 a b) := tc_inv a b (p16347 a b)
theorem p16349 : (c4746 a b) * TCGen.eval a b TCGen.a = (c4761 a b) := rfl
theorem p16350 : (c4761 a b) * TCGen.eval a b TCGen.A = (c4746 a b) := tc_inv a b (p16349 a b)
theorem p16351 : (c4761 a b) * TCGen.eval a b TCGen.b = (c4762 a b) := rfl
theorem p16353 : (c4762 a b) * TCGen.eval a b TCGen.A = (c4763 a b) := rfl
theorem p16354 : (c4763 a b) * TCGen.eval a b TCGen.a = (c4762 a b) := tc_inv a b (p16353 a b)
theorem p16355 : (c4763 a b) * TCGen.eval a b TCGen.b = (c3665 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p2035 a b)) (p2050 a b)) (p13710 a b)) (p16316 a b)) (p16349 a b)) (p16351 a b)) (p16353 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p272 a b)) (p4885 a b)) (p801 a b)) (p4977 a b)) (p4973 a b)) (p4895 a b)) (p13521 a b)) (p13517 a b)) rfl
theorem p16356 : (c3665 a b) * TCGen.eval a b TCGen.B = (c4763 a b) := tc_inv a b (p16355 a b)
theorem p16357 : (c2065 a b) * TCGen.eval a b TCGen.B = (c4764 a b) := rfl
theorem p16359 : (c4764 a b) * TCGen.eval a b TCGen.a = (c4765 a b) := rfl
theorem p16361 : (c4765 a b) * TCGen.eval a b TCGen.b = (c4766 a b) := rfl
theorem p16363 : (c4766 a b) * TCGen.eval a b TCGen.A = (c4767 a b) := rfl
theorem p16365 : (c4767 a b) * TCGen.eval a b TCGen.B = (c4768 a b) := rfl
theorem p16367 : (c4768 a b) * TCGen.eval a b TCGen.a = (c2144 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p2035 a b)) (p2050 a b)) (p13710 a b)) (p1757 a b)) (p1759 a b)) (p13777 a b)) (p13773 a b)) (p16357 a b)) (p16359 a b)) (p16361 a b)) (p16363 a b)) (p16365 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p13002 a b)) (p13004 a b)) (p13227 a b)) rfl
theorem p16368 : (c2144 a b) * TCGen.eval a b TCGen.A = (c4768 a b) := tc_inv a b (p16367 a b)
theorem p16369 : (c4023 a b) * TCGen.eval a b TCGen.b = (c4769 a b) := rfl
theorem p16371 : (c4769 a b) * TCGen.eval a b TCGen.b = (c4770 a b) := rfl
theorem p16372 : (c4770 a b) * TCGen.eval a b TCGen.B = (c4769 a b) := tc_inv a b (p16371 a b)
theorem p16373 : (c4770 a b) * TCGen.eval a b TCGen.a = (c4771 a b) := rfl
theorem p16375 : (c4771 a b) * TCGen.eval a b TCGen.b = (c4662 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p2035 a b)) (p2050 a b)) (p13374 a b)) (p13372 a b)) (p13331 a b)) (p13333 a b)) (p16369 a b)) (p16371 a b)) (p16373 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c107 a b)) (p272 a b)) (p5064 a b)) (p13218 a b)) (p13208 a b)) (p16102 a b)) (p16100 a b)) rfl
theorem p16377 : (c4022 a b) * TCGen.eval a b TCGen.a = (c4772 a b) := rfl
theorem p16379 : (c4667 a b) * TCGen.eval a b TCGen.a = (c4773 a b) := rfl
theorem p16380 : (c4773 a b) * TCGen.eval a b TCGen.A = (c4667 a b) := tc_inv a b (p16379 a b)
theorem p16382 : (c4716 a b) * TCGen.eval a b TCGen.B = (c4774 a b) := rfl
theorem p16383 : (c4774 a b) * TCGen.eval a b TCGen.b = (c4716 a b) := tc_inv a b (p16382 a b)
theorem p16385 : (c4715 a b) * TCGen.eval a b TCGen.b = (c4029 a b) := tc_ded a b [TCGen.b, TCGen.b] [TCGen.B] [TCGen.b] TCGen.b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p275 a b)) (p16227 a b)) (path_step a b (path_nil a b (c108 a b)) (p13347 a b)) rfl
theorem p16386 : (c4715 a b) = (c4706 a b) := tc_col_i a b (p16385 a b) (p16204 a b) rfl
theorem p16387 : (c4706 a b) = (c4715 a b) := tc_sym (p16386 a b)
theorem p16388 : (c4715 a b) = (c4706 a b) := tc_sym (p16387 a b)
theorem p16389 : (c4706 a b) = (c4715 a b) := tc_sym (p16388 a b)
theorem p16390 : (c4705 a b) = (c109 a b) := tc_col a b (p16389 a b) (p16202 a b) (p16228 a b)
theorem p16391 : (c109 a b) = (c4705 a b) := tc_sym (p16390 a b)
theorem p16392 : (c4705 a b) = (c109 a b) := tc_sym (p16391 a b)
theorem p16393 : (c109 a b) = (c4705 a b) := tc_sym (p16392 a b)
theorem p16394 : (c302 a b) = (c4704 a b) := tc_col a b (p16393 a b) (p13266 a b) (p16200 a b)
theorem p16395 : (c4704 a b) = (c302 a b) := tc_sym (p16394 a b)
theorem p16396 : (c109 a b) = (c4705 a b) := tc_sym (p16392 a b)
theorem p16397 : (c109 a b) * TCGen.eval a b TCGen.b = (c4706 a b) := tc_cong a b (p16396 a b) (p16201 a b) rfl
theorem p16398 : (c4706 a b) * TCGen.eval a b TCGen.B = (c109 a b) := tc_inv a b (p16397 a b)
theorem p16399 : (c302 a b) = (c4704 a b) := tc_sym (p16395 a b)
theorem p16400 : (c4712 a b) = (c4703 a b) := tc_col a b (p16399 a b) (p16218 a b) (p16198 a b)
theorem p16401 : (c4703 a b) = (c4712 a b) := tc_sym (p16400 a b)
theorem p16402 : (c4712 a b) = (c4703 a b) := tc_sym (p16401 a b)
theorem p16403 : (c4703 a b) = (c4712 a b) := tc_sym (p16402 a b)
theorem p16404 : (c4703 a b) * TCGen.eval a b TCGen.b = (c302 a b) := tc_cong a b (p16403 a b) (p16219 a b) rfl
theorem p16405 : (c302 a b) * TCGen.eval a b TCGen.B = (c4703 a b) := tc_inv a b (p16404 a b)
theorem p16406 : (c2258 a b) * TCGen.eval a b TCGen.b = (c4689 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p274 a b)) (p13002 a b)) (p13004 a b)) (p13225 a b)) (p7148 a b)) (path_step a b (path_step a b (path_nil a b (c108 a b)) (p13347 a b)) (p16164 a b)) rfl
theorem p16407 : (c4689 a b) * TCGen.eval a b TCGen.B = (c2258 a b) := tc_inv a b (p16406 a b)
theorem p16408 : (c725 a b) * TCGen.eval a b TCGen.a = (c4775 a b) := rfl
theorem p16409 : (c4775 a b) * TCGen.eval a b TCGen.A = (c725 a b) := tc_inv a b (p16408 a b)
theorem p16410 : (c4775 a b) * TCGen.eval a b TCGen.a = (c4776 a b) := rfl
theorem p16411 : (c4776 a b) * TCGen.eval a b TCGen.A = (c4775 a b) := tc_inv a b (p16410 a b)
theorem p16412 : (c4776 a b) * TCGen.eval a b TCGen.b = (c4777 a b) := rfl
theorem p16413 : (c4777 a b) * TCGen.eval a b TCGen.B = (c4776 a b) := tc_inv a b (p16412 a b)
theorem p16414 : (c4777 a b) * TCGen.eval a b TCGen.a = (c4689 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p274 a b)) (p2035 a b)) (p2050 a b)) (p1877 a b)) (p1753 a b)) (p2147 a b)) (p16408 a b)) (p16410 a b)) (p16412 a b)) (path_step a b (path_step a b (path_nil a b (c108 a b)) (p13347 a b)) (p16164 a b)) rfl
theorem p16415 : (c4689 a b) * TCGen.eval a b TCGen.A = (c4777 a b) := tc_inv a b (p16414 a b)
theorem p16416 : (c4772 a b) * TCGen.eval a b TCGen.B = (c4778 a b) := rfl
theorem p16418 : (c4778 a b) * TCGen.eval a b TCGen.a = (c4779 a b) := rfl
theorem p16419 : (c4779 a b) * TCGen.eval a b TCGen.A = (c4778 a b) := tc_inv a b (p16418 a b)
theorem p16420 : (c4779 a b) * TCGen.eval a b TCGen.a = (c2948 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p274 a b)) (p2035 a b)) (p13329 a b)) (p13331 a b)) (p16377 a b)) (p16416 a b)) (p16418 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p275 a b)) (p13266 a b)) (p795 a b)) (p9665 a b)) rfl
theorem p16421 : (c2948 a b) * TCGen.eval a b TCGen.A = (c4779 a b) := tc_inv a b (p16420 a b)
theorem p16422 : (c1080 a b) * TCGen.eval a b TCGen.b = (c4780 a b) := rfl
theorem p16423 : (c4780 a b) * TCGen.eval a b TCGen.B = (c1080 a b) := tc_inv a b (p16422 a b)
theorem p16424 : (c4780 a b) * TCGen.eval a b TCGen.b = (c4781 a b) := rfl
theorem p16425 : (c4781 a b) * TCGen.eval a b TCGen.B = (c4780 a b) := tc_inv a b (p16424 a b)
theorem p16426 : (c4781 a b) * TCGen.eval a b TCGen.a = (c4706 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p274 a b)) (p13002 a b)) (p13217 a b)) (p12899 a b)) (p13367 a b)) (p13369 a b)) (p3199 a b)) (p16422 a b)) (p16424 a b)) (path_step a b (path_step a b (path_nil a b (c108 a b)) (p13347 a b)) (p16204 a b)) rfl
theorem p16427 : (c4706 a b) * TCGen.eval a b TCGen.A = (c4781 a b) := tc_inv a b (p16426 a b)
theorem p16428 : (c1079 a b) * TCGen.eval a b TCGen.B = (c4781 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p274 a b)) (p272 a b)) (p5064 a b)) (p12899 a b)) (p13031 a b)) (p3201 a b)) (p3199 a b)) (p3197 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p275 a b)) (p16397 a b)) (p16427 a b)) rfl
theorem p16429 : (c4781 a b) * TCGen.eval a b TCGen.b = (c1079 a b) := tc_inv a b (p16428 a b)
theorem p16430 : (c4706 a b) * TCGen.eval a b TCGen.a = (c4782 a b) := rfl
theorem p16433 : (c1664 a b) * TCGen.eval a b TCGen.a = (c4783 a b) := rfl
theorem p16434 : (c4783 a b) * TCGen.eval a b TCGen.A = (c1664 a b) := tc_inv a b (p16433 a b)
theorem p16435 : (c4783 a b) * TCGen.eval a b TCGen.b = (c4784 a b) := rfl
theorem p16437 : (c4784 a b) * TCGen.eval a b TCGen.a = (c4785 a b) := rfl
theorem p16438 : (c4785 a b) * TCGen.eval a b TCGen.A = (c4784 a b) := tc_inv a b (p16437 a b)
theorem p16439 : (c4785 a b) * TCGen.eval a b TCGen.a = (c4786 a b) := rfl

end BurnsideFiniteness.B24
