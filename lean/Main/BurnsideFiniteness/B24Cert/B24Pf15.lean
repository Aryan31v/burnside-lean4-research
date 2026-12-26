import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf14

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p49131 : (c9017 a b) * TCGen.eval a b TCGen.B = (c9031 a b) := tc_cong a b (p49130 a b) (p48098 a b) rfl
theorem p49133 : (c5400 a b) = (c5429 a b) := tc_sym (p49117 a b)
theorem p49134 : (c8509 a b) = (c5406 a b) := tc_col a b (p49133 a b) (p44096 a b) (p21043 a b)
theorem p49135 : (c5406 a b) = (c8509 a b) := tc_sym (p49134 a b)
theorem p49136 : (c8509 a b) = (c5406 a b) := tc_sym (p49135 a b)
theorem p49137 : (c8052 a b) = (c8069 a b) := tc_sym (p49120 a b)
theorem p49138 : (c8052 a b) * TCGen.eval a b TCGen.A = (c6274 a b) := tc_cong a b (p49137 a b) (p40815 a b) rfl
theorem p49139 : (c6274 a b) * TCGen.eval a b TCGen.a = (c8052 a b) := tc_inv a b (p49138 a b)
theorem p49140 : (c6846 a b) = (c8980 a b) := tc_sym (p49123 a b)
theorem p49141 : (c6846 a b) * TCGen.eval a b TCGen.A = (c8558 a b) := tc_cong a b (p49140 a b) (p47861 a b) rfl
theorem p49142 : (c8558 a b) * TCGen.eval a b TCGen.a = (c6846 a b) := tc_inv a b (p49141 a b)
theorem p49143 : (c7737 a b) = (c8163 a b) := tc_sym (p49129 a b)
theorem p49144 : (c7737 a b) * TCGen.eval a b TCGen.A = (c8162 a b) := tc_cong a b (p49143 a b) (p41694 a b) rfl
theorem p49145 : (c8162 a b) * TCGen.eval a b TCGen.a = (c7737 a b) := tc_inv a b (p49144 a b)
theorem p49146 : (c5406 a b) = (c8509 a b) := tc_sym (p49136 a b)
theorem p49147 : (c5406 a b) * TCGen.eval a b TCGen.A = (c5400 a b) := tc_cong a b (p49146 a b) (p44097 a b) rfl
theorem p49148 : (c5400 a b) * TCGen.eval a b TCGen.a = (c5406 a b) := tc_inv a b (p49147 a b)
theorem p49149 : (c5406 a b) = (c8509 a b) := tc_sym (p49136 a b)
theorem p49150 : (c8356 a b) = (c8510 a b) := tc_col a b (p49149 a b) (p43907 a b) (p44098 a b)
theorem p49151 : (c8510 a b) = (c8356 a b) := tc_sym (p49150 a b)
theorem p49152 : (c8356 a b) = (c8510 a b) := tc_sym (p49151 a b)
theorem p49153 : (c8506 a b) = (c8489 a b) := tc_col a b (p49152 a b) (p44086 a b) (p44100 a b)
theorem p49154 : (c8489 a b) = (c8506 a b) := tc_sym (p49153 a b)
theorem p49155 : (c8506 a b) = (c8489 a b) := tc_sym (p49154 a b)
theorem p49156 : (c8489 a b) = (c8506 a b) := tc_sym (p49155 a b)
theorem p49157 : (c8489 a b) * TCGen.eval a b TCGen.A = (c8356 a b) := tc_cong a b (p49156 a b) (p44087 a b) rfl
theorem p49158 : (c8356 a b) * TCGen.eval a b TCGen.a = (c8489 a b) := tc_inv a b (p49157 a b)
theorem p49159 : (c8489 a b) = (c8506 a b) := tc_sym (p49155 a b)
theorem p49160 : (c8489 a b) * TCGen.eval a b TCGen.b = (c9056 a b) := tc_cong a b (p49159 a b) (p48376 a b) rfl
theorem p49161 : (c9056 a b) * TCGen.eval a b TCGen.B = (c8489 a b) := tc_inv a b (p49160 a b)
theorem p49162 : (c8489 a b) = (c8506 a b) := tc_sym (p49155 a b)
theorem p49163 : (c8489 a b) * TCGen.eval a b TCGen.B = (c9058 a b) := tc_cong a b (p49162 a b) (p48382 a b) rfl
theorem p49164 : (c9058 a b) * TCGen.eval a b TCGen.b = (c8489 a b) := tc_inv a b (p49163 a b)
theorem p49165 : (c4278 a b) * TCGen.eval a b TCGen.B = (c9118 a b) := rfl
theorem p49166 : (c9118 a b) * TCGen.eval a b TCGen.b = (c4278 a b) := tc_inv a b (p49165 a b)
theorem p49167 : (c9118 a b) * TCGen.eval a b TCGen.a = (c4318 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c478 a b)) (p1335 a b)) (p332 a b)) (p1904 a b)) (p2184 a b)) (p2186 a b)) (p14552 a b)) (p14675 a b)) (p49165 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c478 a b)) (p1334 a b)) (p1332 a b)) (p1365 a b)) (p1355 a b)) (p8305 a b)) (p39967 a b)) (p15149 a b)) rfl
theorem p49168 : (c4318 a b) * TCGen.eval a b TCGen.A = (c9118 a b) := tc_inv a b (p49167 a b)
theorem p49169 : (c843 a b) * TCGen.eval a b TCGen.a = (c8445 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c479 a b)) (p13570 a b)) (p1102 a b)) (p7449 a b)) (p13624 a b)) (p7528 a b)) (p41217 a b)) (p2479 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c479 a b)) (p8306 a b)) (p12330 a b)) (p37866 a b)) (p43556 a b)) rfl
theorem p49170 : (c8445 a b) * TCGen.eval a b TCGen.A = (c843 a b) := tc_inv a b (p49169 a b)
theorem p49171 : (c4604 a b) * TCGen.eval a b TCGen.a = (c9119 a b) := rfl
theorem p49172 : (c9119 a b) * TCGen.eval a b TCGen.A = (c4604 a b) := tc_inv a b (p49171 a b)
theorem p49173 : (c9119 a b) * TCGen.eval a b TCGen.a = (c8444 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c479 a b)) (p13570 a b)) (p1102 a b)) (p8285 a b)) (p8338 a b)) (p39127 a b)) (p39132 a b)) (p49171 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c479 a b)) (p1393 a b)) (p1395 a b)) (p20900 a b)) (p43552 a b)) rfl
theorem p49174 : (c8444 a b) * TCGen.eval a b TCGen.A = (c9119 a b) := tc_inv a b (p49173 a b)
theorem p49175 : (c2249 a b) * TCGen.eval a b TCGen.a = (c9120 a b) := rfl
theorem p49176 : (c9120 a b) * TCGen.eval a b TCGen.A = (c2249 a b) := tc_inv a b (p49175 a b)
theorem p49177 : (c9120 a b) * TCGen.eval a b TCGen.b = (c9121 a b) := rfl
theorem p49179 : (c9121 a b) * TCGen.eval a b TCGen.b = (c9122 a b) := rfl
theorem p49181 : (c9122 a b) * TCGen.eval a b TCGen.a = (c9123 a b) := rfl
theorem p49183 : (c9123 a b) * TCGen.eval a b TCGen.a = (c8454 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c479 a b)) (p13570 a b)) (p1102 a b)) (p7449 a b)) (p7123 a b)) (p7125 a b)) (p49175 a b)) (p49177 a b)) (p49179 a b)) (p49181 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c479 a b)) (p8306 a b)) (p8364 a b)) (p13936 a b)) (p44009 a b)) (p43994 a b)) (p43580 a b)) rfl
theorem p49184 : (c8454 a b) * TCGen.eval a b TCGen.A = (c9123 a b) := tc_inv a b (p49183 a b)
theorem p49185 : (c9120 a b) * TCGen.eval a b TCGen.B = (c9124 a b) := rfl
theorem p49187 : (c9124 a b) * TCGen.eval a b TCGen.B = (c9125 a b) := rfl
theorem p49189 : (c9125 a b) * TCGen.eval a b TCGen.a = (c9126 a b) := rfl
theorem p49191 : (c9126 a b) * TCGen.eval a b TCGen.a = (c8448 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c479 a b)) (p13570 a b)) (p1102 a b)) (p8285 a b)) (p7607 a b)) (p7125 a b)) (p49175 a b)) (p49185 a b)) (p49187 a b)) (p49189 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c479 a b)) (p1393 a b)) (p13952 a b)) (p13936 a b)) (p44009 a b)) (p41700 a b)) (p44006 a b)) rfl
theorem p49192 : (c8448 a b) * TCGen.eval a b TCGen.A = (c9126 a b) := tc_inv a b (p49191 a b)
theorem p49193 : (c1032 a b) * TCGen.eval a b TCGen.B = (c9127 a b) := rfl
theorem p49194 : (c9127 a b) * TCGen.eval a b TCGen.b = (c1032 a b) := tc_inv a b (p49193 a b)
theorem p49195 : (c9127 a b) * TCGen.eval a b TCGen.a = (c9128 a b) := rfl
theorem p49196 : (c9128 a b) * TCGen.eval a b TCGen.A = (c9127 a b) := tc_inv a b (p49195 a b)
theorem p49197 : (c9128 a b) * TCGen.eval a b TCGen.b = (c9129 a b) := rfl
theorem p49199 : (c9129 a b) * TCGen.eval a b TCGen.a = (c9130 a b) := rfl
theorem p49200 : (c9130 a b) * TCGen.eval a b TCGen.A = (c9129 a b) := tc_inv a b (p49199 a b)
theorem p49201 : (c9130 a b) * TCGen.eval a b TCGen.B = (c9078 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c479 a b)) (p13570 a b)) (p1101 a b)) (p13609 a b)) (p3116 a b)) (p3063 a b)) (p3065 a b)) (p3067 a b)) (p49193 a b)) (p49195 a b)) (p49197 a b)) (p49199 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c479 a b)) (p1393 a b)) (p1395 a b)) (p14047 a b)) (p48771 a b)) rfl
theorem p49202 : (c9078 a b) * TCGen.eval a b TCGen.b = (c9130 a b) := tc_inv a b (p49201 a b)
theorem p49203 : (c7976 a b) * TCGen.eval a b TCGen.b = (c9131 a b) := rfl
theorem p49204 : (c9131 a b) * TCGen.eval a b TCGen.B = (c7976 a b) := tc_inv a b (p49203 a b)
theorem p49205 : (c9131 a b) * TCGen.eval a b TCGen.a = (c9132 a b) := rfl
theorem p49206 : (c9132 a b) * TCGen.eval a b TCGen.A = (c9131 a b) := tc_inv a b (p49205 a b)
theorem p49207 : (c9132 a b) * TCGen.eval a b TCGen.b = (c9133 a b) := rfl
theorem p49208 : (c9133 a b) * TCGen.eval a b TCGen.B = (c9132 a b) := tc_inv a b (p49207 a b)
theorem p49209 : (c9133 a b) * TCGen.eval a b TCGen.A = (c9134 a b) := rfl
theorem p49210 : (c9134 a b) * TCGen.eval a b TCGen.a = (c9133 a b) := tc_inv a b (p49209 a b)
theorem p49211 : (c9134 a b) * TCGen.eval a b TCGen.b = (c3655 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c479 a b)) (p13570 a b)) (p1101 a b)) (p1099 a b)) (p5693 a b)) (p19933 a b)) (p32819 a b)) (p39697 a b)) (p49203 a b)) (p49205 a b)) (p49207 a b)) (p49209 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c479 a b)) (p8306 a b)) (p8308 a b)) (p12332 a b)) (p12151 a b)) rfl
theorem p49212 : (c3655 a b) * TCGen.eval a b TCGen.B = (c9134 a b) := tc_inv a b (p49211 a b)
theorem p49213 : (c2472 a b) * TCGen.eval a b TCGen.a = (c8953 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p1347 a b)) (p12003 a b)) (p12020 a b)) (p7640 a b)) (p7865 a b)) (p8110 a b)) (p8112 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p8352 a b)) (p22431 a b)) (p22444 a b)) (p47707 a b)) rfl
theorem p49214 : (c8953 a b) * TCGen.eval a b TCGen.A = (c2472 a b) := tc_inv a b (p49213 a b)
theorem p49215 : (c3861 a b) * TCGen.eval a b TCGen.b = (c484 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p1347 a b)) (p12029 a b)) (p12025 a b)) (p12026 a b)) (p12777 a b)) (p14022 a b)) (p14021 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p1347 a b)) (p1349 a b)) (p12046 a b)) (p12045 a b)) rfl
theorem p49216 : (c3861 a b) = (c1428 a b) := tc_col_i a b (p49215 a b) (p12052 a b) rfl
theorem p49217 : (c1428 a b) = (c3861 a b) := tc_sym (p49216 a b)
theorem p49218 : (c3861 a b) = (c1428 a b) := tc_sym (p49217 a b)
theorem p49219 : (c1428 a b) = (c3861 a b) := tc_sym (p49218 a b)
theorem p49220 : (c3868 a b) = (c3862 a b) := tc_col a b (p49219 a b) (p12795 a b) (p12779 a b)
theorem p49221 : (c3862 a b) = (c3868 a b) := tc_sym (p49220 a b)
theorem p49222 : (c3868 a b) = (c3862 a b) := tc_sym (p49221 a b)
theorem p49226 : (c1428 a b) = (c3861 a b) := tc_sym (p49218 a b)
theorem p49227 : (c1429 a b) = (c1420 a b) := tc_col a b (p49226 a b) (p4294 a b) (p12778 a b)
theorem p49228 : (c1420 a b) = (c1429 a b) := tc_sym (p49227 a b)
theorem p49229 : (c1429 a b) = (c1420 a b) := tc_sym (p49228 a b)
theorem p49230 : (c3862 a b) = (c3868 a b) := tc_sym (p49222 a b)
theorem p49231 : (c3863 a b) = (c3869 a b) := tc_col a b (p49230 a b) (p12781 a b) (p12797 a b)
theorem p49232 : (c3869 a b) = (c3863 a b) := tc_sym (p49231 a b)
theorem p49233 : (c3862 a b) = (c3868 a b) := tc_sym (p49222 a b)
theorem p49234 : (c3862 a b) * TCGen.eval a b TCGen.A = (c1428 a b) := tc_cong a b (p49233 a b) (p12796 a b) rfl
theorem p49235 : (c1428 a b) * TCGen.eval a b TCGen.a = (c3862 a b) := tc_inv a b (p49234 a b)
theorem p49236 : (c3862 a b) = (c3868 a b) := tc_sym (p49222 a b)
theorem p49237 : (c3862 a b) * TCGen.eval a b TCGen.B = (c4718 a b) := tc_cong a b (p49236 a b) (p16972 a b) rfl
theorem p49238 : (c4718 a b) * TCGen.eval a b TCGen.b = (c3862 a b) := tc_inv a b (p49237 a b)
theorem p49239 : (c4105 a b) * TCGen.eval a b TCGen.A = (c3863 a b) := tc_cong a b rfl (p45377 a b) (p49232 a b)
theorem p49240 : (c3863 a b) * TCGen.eval a b TCGen.a = (c4105 a b) := tc_inv a b (p49239 a b)
theorem p49241 : (c1420 a b) = (c1429 a b) := tc_sym (p49229 a b)
theorem p49242 : (c1421 a b) = (c1430 a b) := tc_col a b (p49241 a b) (p4274 a b) (p4296 a b)
theorem p49243 : (c1430 a b) = (c1421 a b) := tc_sym (p49242 a b)
theorem p49244 : (c1420 a b) = (c1429 a b) := tc_sym (p49229 a b)
theorem p49245 : (c1534 a b) = (c1530 a b) := tc_col a b (p49244 a b) (p12025 a b) (p12063 a b)
theorem p49246 : (c1530 a b) = (c1534 a b) := tc_sym (p49245 a b)
theorem p49247 : (c1534 a b) = (c1530 a b) := tc_sym (p49246 a b)
theorem p49248 : (c1420 a b) = (c1429 a b) := tc_sym (p49229 a b)
theorem p49249 : (c1420 a b) * TCGen.eval a b TCGen.b = (c1428 a b) := tc_cong a b (p49248 a b) (p4295 a b) rfl
theorem p49250 : (c1428 a b) * TCGen.eval a b TCGen.B = (c1420 a b) := tc_inv a b (p49249 a b)
theorem p49251 : (c4105 a b) * TCGen.eval a b TCGen.A = (c3863 a b) := tc_inv a b (p49240 a b)
theorem p49252 : (c3863 a b) = (c3869 a b) := tc_sym (p49232 a b)
theorem p49253 : (c3864 a b) = (c4976 a b) := tc_col a b (p49252 a b) (p12783 a b) (p17002 a b)
theorem p49254 : (c4976 a b) = (c3864 a b) := tc_sym (p49253 a b)
theorem p49255 : (c3863 a b) = (c3869 a b) := tc_sym (p49232 a b)
theorem p49256 : (c3863 a b) * TCGen.eval a b TCGen.B = (c3870 a b) := tc_cong a b (p49255 a b) (p12799 a b) rfl
theorem p49257 : (c3870 a b) * TCGen.eval a b TCGen.b = (c3863 a b) := tc_inv a b (p49256 a b)
theorem p49258 : (c1421 a b) = (c1430 a b) := tc_sym (p49243 a b)
theorem p49259 : (c1422 a b) = (c1431 a b) := tc_col a b (p49258 a b) (p4276 a b) (p4298 a b)
theorem p49260 : (c1431 a b) = (c1422 a b) := tc_sym (p49259 a b)
theorem p49261 : (c1530 a b) = (c1534 a b) := tc_sym (p49247 a b)
theorem p49262 : (c1530 a b) * TCGen.eval a b TCGen.a = (c1420 a b) := tc_cong a b (p49261 a b) (p12026 a b) rfl
theorem p49263 : (c1420 a b) * TCGen.eval a b TCGen.A = (c1530 a b) := tc_inv a b (p49262 a b)
theorem p49264 : (c1530 a b) * TCGen.eval a b TCGen.A = (c1422 a b) := tc_cong a b rfl (p11881 a b) (p49260 a b)
theorem p49265 : (c1422 a b) * TCGen.eval a b TCGen.a = (c1530 a b) := tc_inv a b (p49264 a b)
theorem p49266 : (c1530 a b) = (c1534 a b) := tc_sym (p49247 a b)
theorem p49267 : (c1530 a b) * TCGen.eval a b TCGen.b = (c8540 a b) := tc_cong a b (p49266 a b) (p44473 a b) rfl
theorem p49268 : (c8540 a b) * TCGen.eval a b TCGen.B = (c1530 a b) := tc_inv a b (p49267 a b)
theorem p49269 : (c1530 a b) = (c1534 a b) := tc_sym (p49247 a b)
theorem p49270 : (c1530 a b) * TCGen.eval a b TCGen.B = (c3666 a b) := tc_cong a b (p49269 a b) (p12184 a b) rfl
theorem p49271 : (c3666 a b) * TCGen.eval a b TCGen.b = (c1530 a b) := tc_inv a b (p49270 a b)
theorem p49272 : (c3864 a b) = (c4976 a b) := tc_sym (p49254 a b)
theorem p49273 : (c6683 a b) = (c8745 a b) := tc_col a b (p49272 a b) (p48313 a b) (p46237 a b)
theorem p49274 : (c8745 a b) = (c6683 a b) := tc_sym (p49273 a b)
theorem p49275 : (c3864 a b) = (c4976 a b) := tc_sym (p49254 a b)
theorem p49276 : (c4483 a b) = (c4977 a b) := tc_col a b (p49275 a b) (p46296 a b) (p17004 a b)
theorem p49277 : (c4977 a b) = (c4483 a b) := tc_sym (p49276 a b)
theorem p49278 : (c1530 a b) * TCGen.eval a b TCGen.A = (c1422 a b) := tc_inv a b (p49265 a b)
theorem p49279 : (c1422 a b) = (c1431 a b) := tc_sym (p49260 a b)
theorem p49280 : (c3669 a b) = (c1432 a b) := tc_col a b (p49279 a b) (p12192 a b) (p4300 a b)
theorem p49281 : (c1432 a b) = (c3669 a b) := tc_sym (p49280 a b)
theorem p49282 : (c3669 a b) = (c1432 a b) := tc_sym (p49281 a b)
theorem p49283 : (c6683 a b) = (c8745 a b) := tc_sym (p49274 a b)
theorem p49284 : (c8750 a b) = (c8746 a b) := tc_col a b (p49283 a b) (p48309 a b) (p46239 a b)
theorem p49285 : (c8746 a b) = (c8750 a b) := tc_sym (p49284 a b)
theorem p49286 : (c8750 a b) = (c8746 a b) := tc_sym (p49285 a b)
theorem p49287 : (c4483 a b) = (c4977 a b) := tc_sym (p49277 a b)
theorem p49288 : (c8669 a b) = (c8672 a b) := tc_col a b (p49287 a b) (p46298 a b) (p45410 a b)
theorem p49289 : (c8672 a b) = (c8669 a b) := tc_sym (p49288 a b)
theorem p49290 : (c4483 a b) = (c4977 a b) := tc_sym (p49277 a b)
theorem p49291 : (c4482 a b) = (c4978 a b) := tc_col a b (p49290 a b) (p15287 a b) (p17006 a b)
theorem p49292 : (c4978 a b) = (c4482 a b) := tc_sym (p49291 a b)
theorem p49293 : (c1432 a b) = (c3669 a b) := tc_sym (p49282 a b)
theorem p49294 : (c3661 a b) = (c3670 a b) := tc_col a b (p49293 a b) (p12172 a b) (p12194 a b)
theorem p49295 : (c3670 a b) = (c3661 a b) := tc_sym (p49294 a b)
theorem p49296 : (c1432 a b) = (c3669 a b) := tc_sym (p49282 a b)
theorem p49297 : (c4074 a b) = (c4069 a b) := tc_col a b (p49296 a b) (p13886 a b) (p13872 a b)
theorem p49298 : (c4069 a b) = (c4074 a b) := tc_sym (p49297 a b)
theorem p49299 : (c4074 a b) = (c4069 a b) := tc_sym (p49298 a b)
theorem p49300 : (c1432 a b) = (c3669 a b) := tc_sym (p49282 a b)
theorem p49301 : (c1432 a b) * TCGen.eval a b TCGen.b = (c1422 a b) := tc_cong a b (p49300 a b) (p12193 a b) rfl
theorem p49302 : (c1422 a b) * TCGen.eval a b TCGen.B = (c1432 a b) := tc_inv a b (p49301 a b)
theorem p49303 : (c8746 a b) = (c8750 a b) := tc_sym (p49286 a b)
theorem p49304 : (c8746 a b) * TCGen.eval a b TCGen.A = (c6683 a b) := tc_cong a b (p49303 a b) (p48310 a b) rfl
theorem p49305 : (c6683 a b) * TCGen.eval a b TCGen.a = (c8746 a b) := tc_inv a b (p49304 a b)
theorem p49309 : (c8669 a b) = (c8672 a b) := tc_sym (p49289 a b)
theorem p49310 : (c8669 a b) * TCGen.eval a b TCGen.b = (c8671 a b) := tc_cong a b (p49309 a b) (p45240 a b) rfl
theorem p49312 : (c4482 a b) = (c4978 a b) := tc_sym (p49292 a b)
theorem p49313 : (c4482 a b) * TCGen.eval a b TCGen.a = (c4979 a b) := tc_cong a b (p49312 a b) (p17008 a b) rfl
theorem p49314 : (c4979 a b) * TCGen.eval a b TCGen.A = (c4482 a b) := tc_inv a b (p49313 a b)
theorem p49315 : (c4482 a b) = (c4978 a b) := tc_sym (p49292 a b)
theorem p49316 : (c4482 a b) * TCGen.eval a b TCGen.b = (c6339 a b) := tc_cong a b (p49315 a b) (p37230 a b) rfl
theorem p49317 : (c6339 a b) * TCGen.eval a b TCGen.B = (c4482 a b) := tc_inv a b (p49316 a b)
theorem p49318 : (c3661 a b) = (c3670 a b) := tc_sym (p49295 a b)
theorem p49319 : (c3662 a b) = (c3671 a b) := tc_col a b (p49318 a b) (p12174 a b) (p12196 a b)
theorem p49320 : (c3671 a b) = (c3662 a b) := tc_sym (p49319 a b)
theorem p49321 : (c4069 a b) = (c4074 a b) := tc_sym (p49299 a b)
theorem p49322 : (c4069 a b) * TCGen.eval a b TCGen.a = (c1432 a b) := tc_cong a b (p49321 a b) (p13885 a b) rfl
theorem p49323 : (c1432 a b) * TCGen.eval a b TCGen.A = (c4069 a b) := tc_inv a b (p49322 a b)
theorem p49324 : (c4069 a b) = (c4074 a b) := tc_sym (p49299 a b)
theorem p49325 : (c4068 a b) = (c4073 a b) := tc_col a b (p49324 a b) (p13870 a b) (p13884 a b)
theorem p49326 : (c4073 a b) = (c4068 a b) := tc_sym (p49325 a b)
theorem p49327 : (c4069 a b) = (c4074 a b) := tc_sym (p49299 a b)
theorem p49328 : (c8917 a b) = (c6816 a b) := tc_col a b (p49327 a b) (p47778 a b) (p27489 a b)
theorem p49329 : (c6816 a b) = (c8917 a b) := tc_sym (p49328 a b)
theorem p49330 : (c8917 a b) = (c6816 a b) := tc_sym (p49329 a b)
theorem p49331 : (c3662 a b) = (c3671 a b) := tc_sym (p49320 a b)
theorem p49332 : (c3662 a b) * TCGen.eval a b TCGen.B = (c3672 a b) := tc_cong a b (p49331 a b) (p12198 a b) rfl
theorem p49333 : (c3672 a b) * TCGen.eval a b TCGen.b = (c3662 a b) := tc_inv a b (p49332 a b)
theorem p49334 : (c4068 a b) = (c4073 a b) := tc_sym (p49326 a b)
theorem p49335 : (c4068 a b) * TCGen.eval a b TCGen.b = (c4072 a b) := tc_cong a b (p49334 a b) (p13882 a b) rfl
theorem p49337 : (c4068 a b) = (c4073 a b) := tc_sym (p49326 a b)
theorem p49338 : (c4067 a b) = (c8308 a b) := tc_col a b (p49337 a b) (p13868 a b) (p42484 a b)
theorem p49339 : (c8308 a b) = (c4067 a b) := tc_sym (p49338 a b)
theorem p49340 : (c6816 a b) = (c8917 a b) := tc_sym (p49330 a b)
theorem p49341 : (c3386 a b) = (c8916 a b) := tc_col a b (p49340 a b) (p27416 a b) (p47358 a b)
theorem p49342 : (c8916 a b) = (c3386 a b) := tc_sym (p49341 a b)
theorem p49343 : (c6816 a b) = (c8917 a b) := tc_sym (p49330 a b)
theorem p49344 : (c6816 a b) * TCGen.eval a b TCGen.B = (c4069 a b) := tc_cong a b (p49343 a b) (p47779 a b) rfl
theorem p49345 : (c4069 a b) * TCGen.eval a b TCGen.b = (c6816 a b) := tc_inv a b (p49344 a b)
theorem p49346 : (c4067 a b) = (c8308 a b) := tc_sym (p49339 a b)
theorem p49347 : (c4067 a b) * TCGen.eval a b TCGen.a = (c8307 a b) := tc_cong a b (p49346 a b) (p42482 a b) rfl
theorem p49348 : (c8307 a b) * TCGen.eval a b TCGen.A = (c4067 a b) := tc_inv a b (p49347 a b)
theorem p49349 : (c3386 a b) = (c8916 a b) := tc_sym (p49342 a b)
theorem p49350 : (c6833 a b) = (c8915 a b) := tc_col a b (p49349 a b) (p28089 a b) (p47356 a b)
theorem p49351 : (c8915 a b) = (c6833 a b) := tc_sym (p49350 a b)
theorem p49352 : (c6833 a b) = (c8915 a b) := tc_sym (p49351 a b)
theorem p49353 : (c6833 a b) * TCGen.eval a b TCGen.A = (c8914 a b) := tc_cong a b (p49352 a b) (p47354 a b) rfl
theorem p49354 : (c8914 a b) * TCGen.eval a b TCGen.a = (c6833 a b) := tc_inv a b (p49353 a b)
theorem p49355 : (c3862 a b) * TCGen.eval a b TCGen.b = (c9135 a b) := rfl
theorem p49356 : (c9135 a b) * TCGen.eval a b TCGen.B = (c3862 a b) := tc_inv a b (p49355 a b)
theorem p49357 : (c9135 a b) * TCGen.eval a b TCGen.b = (c4719 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p1347 a b)) (p12029 a b)) (p49249 a b)) (p49235 a b)) (p49355 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p1415 a b)) (p12715 a b)) (p12699 a b)) (p47503 a b)) (p17015 a b)) (p16241 a b)) rfl
theorem p49358 : (c4719 a b) * TCGen.eval a b TCGen.B = (c9135 a b) := tc_inv a b (p49357 a b)
theorem p49359 : (c8493 a b) * TCGen.eval a b TCGen.b = (c9136 a b) := rfl
theorem p49360 : (c9136 a b) * TCGen.eval a b TCGen.B = (c8493 a b) := tc_inv a b (p49359 a b)
theorem p49361 : (c9136 a b) * TCGen.eval a b TCGen.b = (c9137 a b) := rfl
theorem p49362 : (c9137 a b) * TCGen.eval a b TCGen.B = (c9136 a b) := tc_inv a b (p49361 a b)
theorem p49363 : (c9137 a b) * TCGen.eval a b TCGen.a = (c9138 a b) := rfl
theorem p49365 : (c9138 a b) * TCGen.eval a b TCGen.a = (c9139 a b) := rfl
theorem p49366 : (c9139 a b) * TCGen.eval a b TCGen.A = (c9138 a b) := tc_inv a b (p49365 a b)
theorem p49367 : (c9139 a b) * TCGen.eval a b TCGen.b = (c9140 a b) := rfl
theorem p49368 : (c9140 a b) * TCGen.eval a b TCGen.B = (c9139 a b) := tc_inv a b (p49367 a b)
theorem p49369 : (c9140 a b) * TCGen.eval a b TCGen.b = (c9141 a b) := rfl
theorem p49370 : (c9141 a b) * TCGen.eval a b TCGen.B = (c9140 a b) := tc_inv a b (p49369 a b)
theorem p49371 : (c9141 a b) * TCGen.eval a b TCGen.a = (c3848 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p1347 a b)) (p12003 a b)) (p7591 a b)) (p8253 a b)) (p8100 a b)) (p48919 a b)) (p49359 a b)) (p49361 a b)) (p49363 a b)) (p49365 a b)) (p49367 a b)) (p49369 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p1415 a b)) (p12715 a b)) (p12699 a b)) rfl
theorem p49372 : (c3848 a b) * TCGen.eval a b TCGen.A = (c9141 a b) := tc_inv a b (p49371 a b)
theorem p49373 : (c7106 a b) * TCGen.eval a b TCGen.a = (c8540 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p1347 a b)) (p12003 a b)) (p12020 a b)) (p12016 a b)) (p12017 a b)) (p7640 a b)) (p28401 a b)) (p34453 a b)) (p34454 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p1347 a b)) (p12029 a b)) (p49263 a b)) (p49278 a b)) (p49265 a b)) (p49267 a b)) rfl
theorem p49374 : (c8540 a b) * TCGen.eval a b TCGen.A = (c7106 a b) := tc_inv a b (p49373 a b)
theorem p49375 : (c8493 a b) * TCGen.eval a b TCGen.B = (c9142 a b) := rfl
theorem p49376 : (c9142 a b) * TCGen.eval a b TCGen.b = (c8493 a b) := tc_inv a b (p49375 a b)
theorem p49377 : (c9142 a b) * TCGen.eval a b TCGen.B = (c9143 a b) := rfl
theorem p49378 : (c9143 a b) * TCGen.eval a b TCGen.b = (c9142 a b) := tc_inv a b (p49377 a b)
theorem p49379 : (c9143 a b) * TCGen.eval a b TCGen.a = (c9144 a b) := rfl
theorem p49381 : (c9144 a b) * TCGen.eval a b TCGen.a = (c9145 a b) := rfl
theorem p49383 : (c9145 a b) * TCGen.eval a b TCGen.B = (c9146 a b) := rfl
theorem p49385 : (c9146 a b) * TCGen.eval a b TCGen.B = (c9141 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p1347 a b)) (p12003 a b)) (p12020 a b)) (p12022 a b)) (p8100 a b)) (p48919 a b)) (p49375 a b)) (p49377 a b)) (p49379 a b)) (p49381 a b)) (p49383 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p8352 a b)) (p8354 a b)) (p12699 a b)) (p49372 a b)) rfl
theorem p49386 : (c9141 a b) * TCGen.eval a b TCGen.b = (c9146 a b) := tc_inv a b (p49385 a b)
theorem p49387 : (c1421 a b) * TCGen.eval a b TCGen.B = (c9147 a b) := rfl
theorem p49388 : (c9147 a b) * TCGen.eval a b TCGen.b = (c1421 a b) := tc_inv a b (p49387 a b)
theorem p49389 : (c9147 a b) * TCGen.eval a b TCGen.a = (c9148 a b) := rfl
theorem p49390 : (c9148 a b) * TCGen.eval a b TCGen.A = (c9147 a b) := tc_inv a b (p49389 a b)
theorem p49391 : (c9148 a b) * TCGen.eval a b TCGen.b = (c9149 a b) := rfl
theorem p49392 : (c9149 a b) * TCGen.eval a b TCGen.B = (c9148 a b) := tc_inv a b (p49391 a b)
theorem p49393 : (c9149 a b) * TCGen.eval a b TCGen.a = (c9150 a b) := rfl
theorem p49394 : (c9150 a b) * TCGen.eval a b TCGen.A = (c9149 a b) := tc_inv a b (p49393 a b)
theorem p49395 : (c9150 a b) * TCGen.eval a b TCGen.B = (c9151 a b) := rfl
theorem p49396 : (c9151 a b) * TCGen.eval a b TCGen.b = (c9150 a b) := tc_inv a b (p49395 a b)
theorem p49397 : (c9151 a b) * TCGen.eval a b TCGen.a = (c9152 a b) := rfl
theorem p49398 : (c9152 a b) * TCGen.eval a b TCGen.A = (c9151 a b) := tc_inv a b (p49397 a b)
theorem p49399 : (c9152 a b) * TCGen.eval a b TCGen.b = (c8907 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p1347 a b)) (p12029 a b)) (p4274 a b)) (p49387 a b)) (p49389 a b)) (p49391 a b)) (p49393 a b)) (p49395 a b)) (p49397 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p8352 a b)) (p22431 a b)) (p11035 a b)) (p7753 a b)) (p3392 a b)) (p47323 a b)) rfl
theorem p49400 : (c8907 a b) * TCGen.eval a b TCGen.B = (c9152 a b) := tc_inv a b (p49399 a b)
theorem p49401 : (c8960 a b) * TCGen.eval a b TCGen.A = (c9153 a b) := rfl
theorem p49402 : (c9153 a b) * TCGen.eval a b TCGen.a = (c8960 a b) := tc_inv a b (p49401 a b)
theorem p49403 : (c9153 a b) * TCGen.eval a b TCGen.B = (c8826 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p1347 a b)) (p12029 a b)) (p49263 a b)) (p49270 a b)) (p12188 a b)) (p47735 a b)) (p47440 a b)) (p9676 a b)) (p47630 a b)) (p47788 a b)) (p49401 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p8352 a b)) (p22423 a b)) (p22417 a b)) (p46739 a b)) rfl
theorem p49405 : (c9147 a b) * TCGen.eval a b TCGen.B = (c9154 a b) := rfl
theorem p49406 : (c9154 a b) * TCGen.eval a b TCGen.b = (c9147 a b) := tc_inv a b (p49405 a b)
theorem p49407 : (c9154 a b) * TCGen.eval a b TCGen.B = (c3856 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p1347 a b)) (p1349 a b)) (p12052 a b)) (p49250 a b)) (p4274 a b)) (p49387 a b)) (p49405 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c482 a b)) (p8352 a b)) (p8354 a b)) (p12716 a b)) (p1417 a b)) (p12690 a b)) (p29431 a b)) (p29437 a b)) (p12762 a b)) rfl
theorem p49408 : (c3856 a b) * TCGen.eval a b TCGen.b = (c9154 a b) := tc_inv a b (p49407 a b)
theorem p49409 : (c2468 a b) * TCGen.eval a b TCGen.b = (c9155 a b) := rfl
theorem p49410 : (c9155 a b) * TCGen.eval a b TCGen.B = (c2468 a b) := tc_inv a b (p49409 a b)
theorem p49411 : (c9155 a b) * TCGen.eval a b TCGen.a = (c9156 a b) := rfl
theorem p49413 : (c9156 a b) * TCGen.eval a b TCGen.b = (c7779 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c483 a b)) (p12003 a b)) (p7591 a b)) (p8253 a b)) (p8100 a b)) (p8102 a b)) (p49409 a b)) (p49411 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c483 a b)) (p1349 a b)) (p12052 a b)) (p14002 a b)) (p37265 a b)) rfl
theorem p49414 : (c7779 a b) * TCGen.eval a b TCGen.B = (c9156 a b) := tc_inv a b (p49413 a b)
theorem p49415 : (c5413 a b) * TCGen.eval a b TCGen.B = (c9157 a b) := rfl
theorem p49416 : (c9157 a b) * TCGen.eval a b TCGen.b = (c5413 a b) := tc_inv a b (p49415 a b)
theorem p49417 : (c9157 a b) * TCGen.eval a b TCGen.a = (c9158 a b) := rfl
theorem p49419 : (c9158 a b) * TCGen.eval a b TCGen.B = (c8743 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c483 a b)) (p12003 a b)) (p12020 a b)) (p12022 a b)) (p8100 a b)) (p43972 a b)) (p49415 a b)) (p49417 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c483 a b)) (p12029 a b)) (p49249 a b)) (p14002 a b)) (p46231 a b)) rfl
theorem p49420 : (c8743 a b) * TCGen.eval a b TCGen.b = (c9158 a b) := tc_inv a b (p49419 a b)
theorem p49421 : (c3903 a b) * TCGen.eval a b TCGen.a = (c3857 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c483 a b)) (p12003 a b)) (p1414 a b)) (p1345 a b)) (p1415 a b)) (p1419 a b)) (p1439 a b)) (p15901 a b)) (p12775 a b)) (p12882 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c483 a b)) (p12029 a b)) (p49263 a b)) (p49278 a b)) (p4277 a b)) (p12757 a b)) (p12759 a b)) rfl
theorem p49422 : (c3857 a b) * TCGen.eval a b TCGen.A = (c3903 a b) := tc_inv a b (p49421 a b)
theorem p49423 : (c7490 a b) * TCGen.eval a b TCGen.a = (c9159 a b) := rfl
theorem p49424 : (c9159 a b) * TCGen.eval a b TCGen.A = (c7490 a b) := tc_inv a b (p49423 a b)
theorem p49425 : (c9159 a b) * TCGen.eval a b TCGen.B = (c3667 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c483 a b)) (p12003 a b)) (p7591 a b)) (p12503 a b)) (p40896 a b)) (p20930 a b)) (p8196 a b)) (p39464 a b)) (p40967 a b)) (p48485 a b)) (p40232 a b)) (p49423 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c483 a b)) (p12029 a b)) (p49263 a b)) (p49270 a b)) (p12186 a b)) rfl
theorem p49426 : (c3667 a b) * TCGen.eval a b TCGen.b = (c9159 a b) := tc_inv a b (p49425 a b)
theorem p49427 : (c3712 a b) * TCGen.eval a b TCGen.b = (c9160 a b) := rfl
theorem p49428 : (c9160 a b) * TCGen.eval a b TCGen.B = (c3712 a b) := tc_inv a b (p49427 a b)
theorem p49429 : (c9160 a b) * TCGen.eval a b TCGen.A = (c9161 a b) := rfl
theorem p49430 : (c9161 a b) * TCGen.eval a b TCGen.a = (c9160 a b) := tc_inv a b (p49429 a b)
theorem p49431 : (c9161 a b) * TCGen.eval a b TCGen.b = (c9162 a b) := rfl
theorem p49432 : (c9162 a b) * TCGen.eval a b TCGen.B = (c9161 a b) := tc_inv a b (p49431 a b)
theorem p49433 : (c9162 a b) * TCGen.eval a b TCGen.a = (c9163 a b) := rfl
theorem p49434 : (c9163 a b) * TCGen.eval a b TCGen.A = (c9162 a b) := tc_inv a b (p49433 a b)
theorem p49435 : (c9163 a b) * TCGen.eval a b TCGen.b = (c7207 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c483 a b)) (p12003 a b)) (p7591 a b)) (p7589 a b)) (p12473 a b)) (p12298 a b)) (p49427 a b)) (p49429 a b)) (p49431 a b)) (p49433 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c483 a b)) (p1349 a b)) (p1351 a b)) (p4438 a b)) (p4788 a b)) (p30945 a b)) (p45425 a b)) rfl
theorem p49436 : (c7207 a b) * TCGen.eval a b TCGen.B = (c9163 a b) := tc_inv a b (p49435 a b)
theorem p49437 : (c2361 a b) * TCGen.eval a b TCGen.a = (c9164 a b) := rfl
theorem p49438 : (c9164 a b) * TCGen.eval a b TCGen.A = (c2361 a b) := tc_inv a b (p49437 a b)
theorem p49439 : (c9164 a b) * TCGen.eval a b TCGen.b = (c9165 a b) := rfl
theorem p49440 : (c9165 a b) * TCGen.eval a b TCGen.B = (c9164 a b) := tc_inv a b (p49439 a b)
theorem p49441 : (c9165 a b) * TCGen.eval a b TCGen.A = (c9166 a b) := rfl
theorem p49442 : (c9166 a b) * TCGen.eval a b TCGen.a = (c9165 a b) := tc_inv a b (p49441 a b)
theorem p49443 : (c9166 a b) * TCGen.eval a b TCGen.B = (c9167 a b) := rfl
theorem p49444 : (c9167 a b) * TCGen.eval a b TCGen.b = (c9166 a b) := tc_inv a b (p49443 a b)
theorem p49445 : (c9167 a b) * TCGen.eval a b TCGen.a = (c9168 a b) := rfl
theorem p49446 : (c9168 a b) * TCGen.eval a b TCGen.A = (c9167 a b) := tc_inv a b (p49445 a b)
theorem p49447 : (c9168 a b) * TCGen.eval a b TCGen.b = (c9169 a b) := rfl
theorem p49448 : (c9169 a b) * TCGen.eval a b TCGen.B = (c9168 a b) := tc_inv a b (p49447 a b)
theorem p49449 : (c9169 a b) * TCGen.eval a b TCGen.A = (c9170 a b) := rfl
theorem p49450 : (c9170 a b) * TCGen.eval a b TCGen.a = (c9169 a b) := tc_inv a b (p49449 a b)
theorem p49451 : (c9170 a b) * TCGen.eval a b TCGen.B = (c9171 a b) := rfl
theorem p49452 : (c9171 a b) * TCGen.eval a b TCGen.b = (c9170 a b) := tc_inv a b (p49451 a b)
theorem p49453 : (c9171 a b) * TCGen.eval a b TCGen.a = (c9147 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c483 a b)) (p12003 a b)) (p7591 a b)) (p7589 a b)) (p7587 a b)) (p49437 a b)) (p49439 a b)) (p49441 a b)) (p49443 a b)) (p49445 a b)) (p49447 a b)) (p49449 a b)) (p49451 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c483 a b)) (p12029 a b)) (p4274 a b)) (p49387 a b)) rfl
theorem p49454 : (c9147 a b) * TCGen.eval a b TCGen.A = (c9171 a b) := tc_inv a b (p49453 a b)
theorem p49455 : (c8540 a b) * TCGen.eval a b TCGen.b = (c9172 a b) := rfl
theorem p49456 : (c9172 a b) * TCGen.eval a b TCGen.B = (c8540 a b) := tc_inv a b (p49455 a b)
theorem p49457 : (c9172 a b) * TCGen.eval a b TCGen.b = (c3666 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c483 a b)) (p12003 a b)) (p7591 a b)) (p8253 a b)) (p12023 a b)) (p7640 a b)) (p12521 a b)) (p35242 a b)) (p35094 a b)) (p49373 a b)) (p49455 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c483 a b)) (p1349 a b)) (p12052 a b)) (p49250 a b)) (p49263 a b)) (p49270 a b)) rfl
theorem p49458 : (c3666 a b) * TCGen.eval a b TCGen.B = (c9172 a b) := tc_inv a b (p49457 a b)
theorem p49459 : (c2584 a b) * TCGen.eval a b TCGen.a = (c7779 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c484 a b)) (p1351 a b)) (p2286 a b)) (p2200 a b)) (p8448 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c484 a b)) (p12052 a b)) (p14002 a b)) (p37265 a b)) rfl
theorem p49460 : (c7779 a b) * TCGen.eval a b TCGen.A = (c2584 a b) := tc_inv a b (p49459 a b)
theorem p49461 : (c8864 a b) * TCGen.eval a b TCGen.a = (c9172 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c484 a b)) (p1351 a b)) (p2286 a b)) (p2506 a b)) (p47461 a b)) (p7068 a b)) (p46990 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c484 a b)) (p12052 a b)) (p49250 a b)) (p49263 a b)) (p49270 a b)) (p49458 a b)) rfl
theorem p49462 : (c9172 a b) * TCGen.eval a b TCGen.A = (c8864 a b) := tc_inv a b (p49461 a b)
theorem p49463 : (c8513 a b) * TCGen.eval a b TCGen.B = (c8864 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c484 a b)) (p1351 a b)) (p4438 a b)) (p2509 a b)) (p47461 a b)) (p47477 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c484 a b)) (p1350 a b)) (p12029 a b)) (p49263 a b)) (p49267 a b)) (p49455 a b)) (p49462 a b)) rfl
theorem p49464 : (c8513 a b) = (c8865 a b) := tc_col_i a b (p49463 a b) (p46992 a b) rfl
theorem p49465 : (c8865 a b) = (c8513 a b) := tc_sym (p49464 a b)
theorem p49466 : (c8513 a b) = (c8865 a b) := tc_sym (p49465 a b)
theorem p49467 : (c8514 a b) = (c8849 a b) := tc_col a b (p49466 a b) (p44111 a b) (p46994 a b)
theorem p49468 : (c8849 a b) = (c8514 a b) := tc_sym (p49467 a b)
theorem p49469 : (c8513 a b) = (c8865 a b) := tc_sym (p49465 a b)
theorem p49470 : (c8513 a b) * TCGen.eval a b TCGen.B = (c8864 a b) := tc_cong a b (p49469 a b) (p46993 a b) rfl
theorem p49471 : (c8864 a b) * TCGen.eval a b TCGen.b = (c8513 a b) := tc_inv a b (p49470 a b)
theorem p49472 : (c8514 a b) = (c8849 a b) := tc_sym (p49468 a b)
theorem p49473 : (c8515 a b) = (c8802 a b) := tc_col a b (p49472 a b) (p44113 a b) (p46925 a b)
theorem p49474 : (c8802 a b) = (c8515 a b) := tc_sym (p49473 a b)
theorem p49475 : (c8514 a b) = (c8849 a b) := tc_sym (p49468 a b)
theorem p49476 : (c1570 a b) = (c8848 a b) := tc_col a b (p49475 a b) (p47482 a b) (p46924 a b)
theorem p49477 : (c8848 a b) = (c1570 a b) := tc_sym (p49476 a b)
theorem p49478 : (c8515 a b) = (c8802 a b) := tc_sym (p49474 a b)
theorem p49479 : (c8483 a b) = (c8803 a b) := tc_col a b (p49478 a b) (p44115 a b) (p46592 a b)
theorem p49480 : (c8803 a b) = (c8483 a b) := tc_sym (p49479 a b)
theorem p49481 : (c8515 a b) = (c8802 a b) := tc_sym (p49474 a b)
theorem p49482 : (c8515 a b) * TCGen.eval a b TCGen.A = (c8839 a b) := tc_cong a b (p49481 a b) (p46900 a b) rfl
theorem p49483 : (c8839 a b) * TCGen.eval a b TCGen.a = (c8515 a b) := tc_inv a b (p49482 a b)
theorem p49484 : (c8515 a b) = (c8802 a b) := tc_sym (p49474 a b)
theorem p49485 : (c8515 a b) * TCGen.eval a b TCGen.b = (c1569 a b) := tc_cong a b (p49484 a b) (p46591 a b) rfl
theorem p49486 : (c1569 a b) * TCGen.eval a b TCGen.B = (c8515 a b) := tc_inv a b (p49485 a b)
theorem p49487 : (c1570 a b) = (c8848 a b) := tc_sym (p49477 a b)
theorem p49488 : (c8797 a b) = (c8847 a b) := tc_col a b (p49487 a b) (p46579 a b) (p46922 a b)
theorem p49489 : (c8847 a b) = (c8797 a b) := tc_sym (p49488 a b)
theorem p49490 : (c8483 a b) = (c8803 a b) := tc_sym (p49480 a b)
theorem p49491 : (c8469 a b) = (c8804 a b) := tc_col a b (p49490 a b) (p43903 a b) (p46594 a b)
theorem p49492 : (c8804 a b) = (c8469 a b) := tc_sym (p49491 a b)
theorem p49493 : (c8797 a b) = (c8847 a b) := tc_sym (p49489 a b)
theorem p49494 : (c8855 a b) = (c8846 a b) := tc_col a b (p49493 a b) (p46940 a b) (p46920 a b)
theorem p49495 : (c8846 a b) = (c8855 a b) := tc_sym (p49494 a b)
theorem p49496 : (c8855 a b) = (c8846 a b) := tc_sym (p49495 a b)
theorem p49497 : (c8469 a b) = (c8804 a b) := tc_sym (p49492 a b)
theorem p49498 : (c8469 a b) * TCGen.eval a b TCGen.A = (c8805 a b) := tc_cong a b (p49497 a b) (p46596 a b) rfl
theorem p49499 : (c8805 a b) * TCGen.eval a b TCGen.a = (c8469 a b) := tc_inv a b (p49498 a b)
theorem p49500 : (c8846 a b) = (c8855 a b) := tc_sym (p49496 a b)
theorem p49501 : (c8846 a b) * TCGen.eval a b TCGen.b = (c8797 a b) := tc_cong a b (p49500 a b) (p46941 a b) rfl
theorem p49503 : (c6714 a b) * TCGen.eval a b TCGen.B = (c9173 a b) := rfl
theorem p49504 : (c9173 a b) * TCGen.eval a b TCGen.b = (c6714 a b) := tc_inv a b (p49503 a b)
theorem p49505 : (c9173 a b) * TCGen.eval a b TCGen.a = (c9174 a b) := rfl
theorem p49506 : (c9174 a b) * TCGen.eval a b TCGen.A = (c9173 a b) := tc_inv a b (p49505 a b)
theorem p49507 : (c9174 a b) * TCGen.eval a b TCGen.b = (c8547 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c484 a b)) (p1351 a b)) (p2286 a b)) (p2200 a b)) (p2202 a b)) (p2204 a b)) (p38111 a b)) (p26857 a b)) (p49503 a b)) (p49505 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c484 a b)) (p1350 a b)) (p1348 a b)) (p1415 a b)) (p1417 a b)) (p12690 a b)) (p44531 a b)) rfl
theorem p49508 : (c8547 a b) * TCGen.eval a b TCGen.B = (c9174 a b) := tc_inv a b (p49507 a b)
theorem p49509 : (c9068 a b) * TCGen.eval a b TCGen.B = (c8947 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c484 a b)) (p1351 a b)) (p2286 a b)) (p2199 a b)) (p2365 a b)) (p2269 a b)) (p2372 a b)) (p48414 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c484 a b)) (p1350 a b)) (p12003 a b)) (p12020 a b)) (p12016 a b)) (p7159 a b)) (p8042 a b)) (p8050 a b)) (p47689 a b)) rfl
theorem p49510 : (c9068 a b) = (c8937 a b) := tc_col_i a b (p49509 a b) (p47685 a b) rfl
theorem p49511 : (c8937 a b) = (c9068 a b) := tc_sym (p49510 a b)
theorem p49512 : (c9068 a b) = (c8937 a b) := tc_sym (p49511 a b)
theorem p49513 : (c8937 a b) = (c9068 a b) := tc_sym (p49512 a b)
theorem p49514 : (c8938 a b) = (c803 a b) := tc_col a b (p49513 a b) (p47632 a b) (p48415 a b)
theorem p49515 : (c803 a b) = (c8938 a b) := tc_sym (p49514 a b)
theorem p49516 : (c8938 a b) = (c803 a b) := tc_sym (p49515 a b)
theorem p49517 : (c8937 a b) = (c9068 a b) := tc_sym (p49512 a b)
theorem p49518 : (c8960 a b) = (c9107 a b) := tc_col a b (p49517 a b) (p47788 a b) (p48943 a b)
theorem p49519 : (c9107 a b) = (c8960 a b) := tc_sym (p49518 a b)
theorem p49520 : (c803 a b) = (c8938 a b) := tc_sym (p49516 a b)
theorem p49521 : (c803 a b) * TCGen.eval a b TCGen.A = (c8937 a b) := tc_cong a b (p49520 a b) (p47633 a b) rfl
theorem p49522 : (c8937 a b) * TCGen.eval a b TCGen.a = (c803 a b) := tc_inv a b (p49521 a b)
theorem p49523 : (c803 a b) = (c8938 a b) := tc_sym (p49516 a b)
theorem p49524 : (c768 a b) = (c8939 a b) := tc_col a b (p49523 a b) (p2373 a b) (p47634 a b)
theorem p49525 : (c8939 a b) = (c768 a b) := tc_sym (p49524 a b)
theorem p49526 : (c8960 a b) = (c9107 a b) := tc_sym (p49519 a b)
theorem p49527 : (c9153 a b) = (c9106 a b) := tc_col a b (p49526 a b) (p49401 a b) (p48941 a b)
theorem p49528 : (c9106 a b) = (c9153 a b) := tc_sym (p49527 a b)
theorem p49529 : (c9153 a b) = (c9106 a b) := tc_sym (p49528 a b)
theorem p49530 : (c768 a b) = (c8939 a b) := tc_sym (p49525 a b)
theorem p49531 : (c769 a b) = (c8940 a b) := tc_col a b (p49530 a b) (p2271 a b) (p47636 a b)
theorem p49532 : (c8940 a b) = (c769 a b) := tc_sym (p49531 a b)
theorem p49533 : (c9106 a b) = (c9153 a b) := tc_sym (p49529 a b)
theorem p49534 : (c9106 a b) * TCGen.eval a b TCGen.a = (c8960 a b) := tc_cong a b (p49533 a b) (p49402 a b) rfl
theorem p49535 : (c8960 a b) * TCGen.eval a b TCGen.A = (c9106 a b) := tc_inv a b (p49534 a b)
theorem p49536 : (c9106 a b) = (c9153 a b) := tc_sym (p49529 a b)
theorem p49537 : (c9105 a b) = (c8826 a b) := tc_col a b (p49536 a b) (p48939 a b) (p49403 a b)
theorem p49538 : (c8826 a b) = (c9105 a b) := tc_sym (p49537 a b)
theorem p49539 : (c9105 a b) = (c8826 a b) := tc_sym (p49538 a b)
theorem p49540 : (c769 a b) = (c8940 a b) := tc_sym (p49532 a b)
theorem p49541 : (c802 a b) = (c2478 a b) := tc_col a b (p49540 a b) (p37889 a b) (p47638 a b)
theorem p49542 : (c2478 a b) = (c802 a b) := tc_sym (p49541 a b)
theorem p49543 : (c8826 a b) = (c9105 a b) := tc_sym (p49539 a b)
theorem p49544 : (c8826 a b) * TCGen.eval a b TCGen.A = (c9104 a b) := tc_cong a b (p49543 a b) (p48937 a b) rfl
theorem p49546 : (c8826 a b) = (c9105 a b) := tc_sym (p49539 a b)
theorem p49547 : (c8826 a b) * TCGen.eval a b TCGen.b = (c9106 a b) := tc_cong a b (p49546 a b) (p48938 a b) rfl
theorem p49548 : (c9106 a b) * TCGen.eval a b TCGen.B = (c8826 a b) := tc_inv a b (p49547 a b)
theorem p49549 : (c802 a b) = (c2478 a b) := tc_sym (p49542 a b)
theorem p49550 : (c767 a b) = (c2477 a b) := tc_col a b (p49549 a b) (p2356 a b) (p8125 a b)
theorem p49551 : (c2477 a b) = (c767 a b) := tc_sym (p49550 a b)
theorem p49552 : (c802 a b) = (c2478 a b) := tc_sym (p49542 a b)
theorem p49553 : (c3725 a b) = (c8913 a b) := tc_col a b (p49552 a b) (p37899 a b) (p47350 a b)
theorem p49554 : (c8913 a b) = (c3725 a b) := tc_sym (p49553 a b)
theorem p49555 : (c802 a b) = (c2478 a b) := tc_sym (p49542 a b)
theorem p49556 : (c5478 a b) = (c2243 a b) := tc_col a b (p49555 a b) (p21289 a b) (p8126 a b)
theorem p49557 : (c2243 a b) = (c5478 a b) := tc_sym (p49556 a b)
theorem p49558 : (c5478 a b) = (c2243 a b) := tc_sym (p49557 a b)
theorem p49559 : (c767 a b) = (c2477 a b) := tc_sym (p49551 a b)
theorem p49560 : (c665 a b) = (c2476 a b) := tc_col a b (p49559 a b) (p2268 a b) (p8123 a b)
theorem p49561 : (c2476 a b) = (c665 a b) := tc_sym (p49560 a b)
theorem p49562 : (c3725 a b) = (c8913 a b) := tc_sym (p49554 a b)
theorem p49563 : (c3725 a b) * TCGen.eval a b TCGen.A = (c8912 a b) := tc_cong a b (p49562 a b) (p47348 a b) rfl
theorem p49564 : (c8912 a b) * TCGen.eval a b TCGen.a = (c3725 a b) := tc_inv a b (p49563 a b)
theorem p49565 : (c2243 a b) = (c5478 a b) := tc_sym (p49558 a b)
theorem p49566 : (c2228 a b) = (c8473 a b) := tc_col a b (p49565 a b) (p47449 a b) (p43879 a b)
theorem p49567 : (c8473 a b) = (c2228 a b) := tc_sym (p49566 a b)
theorem p49568 : (c2243 a b) = (c5478 a b) := tc_sym (p49558 a b)
theorem p49569 : (c2243 a b) * TCGen.eval a b TCGen.b = (c802 a b) := tc_cong a b (p49568 a b) (p21288 a b) rfl
theorem p49570 : (c802 a b) * TCGen.eval a b TCGen.B = (c2243 a b) := tc_inv a b (p49569 a b)
theorem p49571 : (c2243 a b) = (c5478 a b) := tc_sym (p49558 a b)
theorem p49572 : (c2285 a b) = (c5477 a b) := tc_col a b (p49571 a b) (p7260 a b) (p21287 a b)
theorem p49573 : (c5477 a b) = (c2285 a b) := tc_sym (p49572 a b)
theorem p49574 : (c665 a b) = (c2476 a b) := tc_sym (p49561 a b)
theorem p49575 : (c664 a b) = (c2475 a b) := tc_col a b (p49574 a b) (p1983 a b) (p8121 a b)
theorem p49576 : (c2475 a b) = (c664 a b) := tc_sym (p49575 a b)
theorem p49577 : (c2228 a b) = (c8473 a b) := tc_sym (p49567 a b)
theorem p49578 : (c8864 a b) = (c8472 a b) := tc_col a b (p49577 a b) (p46990 a b) (p43877 a b)
theorem p49579 : (c8472 a b) = (c8864 a b) := tc_sym (p49578 a b)
theorem p49580 : (c8864 a b) = (c8472 a b) := tc_sym (p49579 a b)
theorem p49581 : (c2285 a b) = (c5477 a b) := tc_sym (p49573 a b)
theorem p49582 : (c2283 a b) = (c5476 a b) := tc_col a b (p49581 a b) (p7247 a b) (p21285 a b)
theorem p49583 : (c5476 a b) = (c2283 a b) := tc_sym (p49582 a b)
theorem p49584 : (c664 a b) = (c2475 a b) := tc_sym (p49576 a b)
theorem p49585 : (c826 a b) = (c2474 a b) := tc_col a b (p49584 a b) (p2439 a b) (p8119 a b)
theorem p49586 : (c2474 a b) = (c826 a b) := tc_sym (p49585 a b)
theorem p49587 : (c8472 a b) = (c8864 a b) := tc_sym (p49580 a b)
theorem p49588 : (c8472 a b) * TCGen.eval a b TCGen.a = (c9172 a b) := tc_cong a b (p49587 a b) (p49461 a b) rfl
theorem p49589 : (c9172 a b) * TCGen.eval a b TCGen.A = (c8472 a b) := tc_inv a b (p49588 a b)
theorem p49590 : (c8472 a b) = (c8864 a b) := tc_sym (p49580 a b)
theorem p49591 : (c8471 a b) = (c8945 a b) := tc_col a b (p49590 a b) (p43875 a b) (p47679 a b)
theorem p49592 : (c8945 a b) = (c8471 a b) := tc_sym (p49591 a b)
theorem p49593 : (c8472 a b) = (c8864 a b) := tc_sym (p49580 a b)
theorem p49594 : (c8472 a b) * TCGen.eval a b TCGen.b = (c8513 a b) := tc_cong a b (p49593 a b) (p49471 a b) rfl
theorem p49595 : (c8513 a b) * TCGen.eval a b TCGen.B = (c8472 a b) := tc_inv a b (p49594 a b)
theorem p49596 : (c8472 a b) = (c8864 a b) := tc_sym (p49580 a b)
theorem p49597 : (c8472 a b) * TCGen.eval a b TCGen.B = (c2228 a b) := tc_cong a b (p49596 a b) (p46991 a b) rfl
theorem p49598 : (c2228 a b) * TCGen.eval a b TCGen.b = (c8472 a b) := tc_inv a b (p49597 a b)
theorem p49599 : (c2283 a b) = (c5476 a b) := tc_sym (p49583 a b)
theorem p49600 : (c2222 a b) = (c5475 a b) := tc_col a b (p49599 a b) (p7243 a b) (p21283 a b)
theorem p49601 : (c5475 a b) = (c2222 a b) := tc_sym (p49600 a b)
theorem p49602 : (c826 a b) = (c2474 a b) := tc_sym (p49586 a b)
theorem p49603 : (c842 a b) = (c2473 a b) := tc_col a b (p49602 a b) (p2474 a b) (p8117 a b)
theorem p49604 : (c2473 a b) = (c842 a b) := tc_sym (p49603 a b)
theorem p49605 : (c8471 a b) = (c8945 a b) := tc_sym (p49592 a b)
theorem p49606 : (c8471 a b) * TCGen.eval a b TCGen.A = (c8944 a b) := tc_cong a b (p49605 a b) (p47677 a b) rfl
theorem p49607 : (c8944 a b) * TCGen.eval a b TCGen.a = (c8471 a b) := tc_inv a b (p49606 a b)
theorem p49608 : (c2222 a b) = (c5475 a b) := tc_sym (p49601 a b)
theorem p49609 : (c2222 a b) * TCGen.eval a b TCGen.B = (c816 a b) := tc_cong a b (p49608 a b) (p21281 a b) rfl
theorem p49610 : (c816 a b) * TCGen.eval a b TCGen.b = (c2222 a b) := tc_inv a b (p49609 a b)
theorem p49611 : (c842 a b) = (c2473 a b) := tc_sym (p49604 a b)
theorem p49612 : (c5371 a b) = (c2472 a b) := tc_col a b (p49611 a b) (p20633 a b) (p8115 a b)
theorem p49613 : (c2472 a b) = (c5371 a b) := tc_sym (p49612 a b)
theorem p49614 : (c5371 a b) = (c2472 a b) := tc_sym (p49613 a b)
theorem p49615 : (c2472 a b) = (c5371 a b) := tc_sym (p49614 a b)
theorem p49616 : (c2471 a b) = (c5370 a b) := tc_col a b (p49615 a b) (p8113 a b) (p20631 a b)
theorem p49617 : (c5370 a b) = (c2471 a b) := tc_sym (p49616 a b)
theorem p49618 : (c2472 a b) = (c5371 a b) := tc_sym (p49614 a b)
theorem p49619 : (c2472 a b) * TCGen.eval a b TCGen.b = (c842 a b) := tc_cong a b (p49618 a b) (p20632 a b) rfl
theorem p49620 : (c842 a b) * TCGen.eval a b TCGen.B = (c2472 a b) := tc_inv a b (p49619 a b)
theorem p49621 : (c2471 a b) = (c5370 a b) := tc_sym (p49617 a b)
theorem p49622 : (c9098 a b) = (c5369 a b) := tc_col a b (p49621 a b) (p48875 a b) (p20629 a b)
theorem p49623 : (c5369 a b) = (c9098 a b) := tc_sym (p49622 a b)
theorem p49624 : (c9098 a b) = (c5369 a b) := tc_sym (p49623 a b)
theorem p49625 : (c5369 a b) = (c9098 a b) := tc_sym (p49624 a b)
theorem p49626 : (c5369 a b) * TCGen.eval a b TCGen.b = (c2471 a b) := tc_cong a b (p49625 a b) (p48874 a b) rfl
theorem p49627 : (c2471 a b) * TCGen.eval a b TCGen.B = (c5369 a b) := tc_inv a b (p49626 a b)
theorem p49628 : (c5369 a b) = (c9098 a b) := tc_sym (p49624 a b)
theorem p49629 : (c5369 a b) * TCGen.eval a b TCGen.B = (c9097 a b) := tc_cong a b (p49628 a b) (p48873 a b) rfl
theorem p49630 : (c9097 a b) * TCGen.eval a b TCGen.b = (c5369 a b) := tc_inv a b (p49629 a b)
theorem p49631 : (c8207 a b) * TCGen.eval a b TCGen.B = (c9175 a b) := rfl
theorem p49632 : (c9175 a b) * TCGen.eval a b TCGen.b = (c8207 a b) := tc_inv a b (p49631 a b)
theorem p49633 : (c9175 a b) * TCGen.eval a b TCGen.a = (c9176 a b) := rfl
theorem p49634 : (c9176 a b) * TCGen.eval a b TCGen.A = (c9175 a b) := tc_inv a b (p49633 a b)
theorem p49635 : (c9176 a b) * TCGen.eval a b TCGen.B = (c9158 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c484 a b)) (p1351 a b)) (p4438 a b)) (p2509 a b)) (p2507 a b)) (p2200 a b)) (p2202 a b)) (p41973 a b)) (p49631 a b)) (p49633 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c484 a b)) (p1350 a b)) (p12029 a b)) (p49249 a b)) (p14002 a b)) (p46231 a b)) (p49420 a b)) rfl
theorem p49636 : (c9158 a b) * TCGen.eval a b TCGen.b = (c9176 a b) := tc_inv a b (p49635 a b)
theorem p49637 : (c2584 a b) * TCGen.eval a b TCGen.b = (c9177 a b) := rfl
theorem p49638 : (c9177 a b) * TCGen.eval a b TCGen.B = (c2584 a b) := tc_inv a b (p49637 a b)
theorem p49640 : (c6063 a b) * TCGen.eval a b TCGen.a = (c5426 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c485 a b)) (p1353 a b)) (p1561 a b)) (p4447 a b)) (p8430 a b)) (p45520 a b)) (p45536 a b)) (p45532 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c485 a b)) (p2286 a b)) (p2199 a b)) (p2283 a b)) (p21033 a b)) rfl
theorem p49641 : (c5426 a b) * TCGen.eval a b TCGen.A = (c6063 a b) := tc_inv a b (p49640 a b)
theorem p49642 : (c7778 a b) * TCGen.eval a b TCGen.a = (c2585 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c485 a b)) (p1353 a b)) (p1561 a b)) (p12045 a b)) (p12052 a b)) (p49235 a b)) (p12781 a b)) (p49240 a b)) (p37265 a b)) (p37263 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c485 a b)) (p2286 a b)) (p2199 a b)) (p2283 a b)) (p12067 a b)) (p8448 a b)) (p8450 a b)) rfl
theorem p49643 : (c2585 a b) * TCGen.eval a b TCGen.A = (c7778 a b) := tc_inv a b (p49642 a b)
theorem p49644 : (c7888 a b) * TCGen.eval a b TCGen.a = (c9178 a b) := rfl
theorem p49645 : (c9178 a b) * TCGen.eval a b TCGen.A = (c7888 a b) := tc_inv a b (p49644 a b)
theorem p49646 : (c9178 a b) * TCGen.eval a b TCGen.a = (c9179 a b) := rfl
theorem p49647 : (c9179 a b) * TCGen.eval a b TCGen.A = (c9178 a b) := tc_inv a b (p49646 a b)
theorem p49648 : (c9179 a b) * TCGen.eval a b TCGen.b = (c7116 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c485 a b)) (p1353 a b)) (p1561 a b)) (p1613 a b)) (p4439 a b)) (p4441 a b)) (p16870 a b)) (p16872 a b)) (p37741 a b)) (p49644 a b)) (p49646 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c485 a b)) (p4438 a b)) (p2509 a b)) (p4637 a b)) (p22240 a b)) (p28447 a b)) rfl
theorem p49649 : (c7116 a b) * TCGen.eval a b TCGen.B = (c9179 a b) := tc_inv a b (p49648 a b)
theorem p49650 : (c7883 a b) * TCGen.eval a b TCGen.B = (c9180 a b) := rfl
theorem p49651 : (c9180 a b) * TCGen.eval a b TCGen.b = (c7883 a b) := tc_inv a b (p49650 a b)
theorem p49652 : (c9180 a b) * TCGen.eval a b TCGen.a = (c9181 a b) := rfl
theorem p49654 : (c9181 a b) * TCGen.eval a b TCGen.a = (c9182 a b) := rfl
theorem p49656 : (c9182 a b) * TCGen.eval a b TCGen.B = (c3497 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c485 a b)) (p1353 a b)) (p1561 a b)) (p4447 a b)) (p9513 a b)) (p4441 a b)) (p16870 a b)) (p37727 a b)) (p49650 a b)) (p49652 a b)) (p49654 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c485 a b)) (p2286 a b)) (p2506 a b)) (p4637 a b)) (p22240 a b)) (p11262 a b)) rfl
theorem p49657 : (c3497 a b) * TCGen.eval a b TCGen.b = (c9182 a b) := tc_inv a b (p49656 a b)
theorem p49658 : (c8327 a b) * TCGen.eval a b TCGen.B = (c9183 a b) := rfl
theorem p49659 : (c9183 a b) * TCGen.eval a b TCGen.b = (c8327 a b) := tc_inv a b (p49658 a b)
theorem p49660 : (c9183 a b) * TCGen.eval a b TCGen.a = (c9184 a b) := rfl
theorem p49661 : (c9184 a b) * TCGen.eval a b TCGen.A = (c9183 a b) := tc_inv a b (p49660 a b)
theorem p49662 : (c9184 a b) * TCGen.eval a b TCGen.b = (c8912 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c485 a b)) (p1353 a b)) (p4418 a b)) (p4404 a b)) (p4406 a b)) (p4284 a b)) (p39304 a b)) (p42634 a b)) (p49658 a b)) (p49660 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c485 a b)) (p2286 a b)) (p2199 a b)) (p2365 a b)) (p2355 a b)) (p37899 a b)) (p49563 a b)) rfl
theorem p49663 : (c8912 a b) * TCGen.eval a b TCGen.B = (c9184 a b) := tc_inv a b (p49662 a b)
theorem p49664 : (c8756 a b) * TCGen.eval a b TCGen.a = (c9185 a b) := rfl
theorem p49665 : (c9185 a b) * TCGen.eval a b TCGen.A = (c8756 a b) := tc_inv a b (p49664 a b)
theorem p49666 : (c9185 a b) * TCGen.eval a b TCGen.b = (c8296 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c485 a b)) (p1353 a b)) (p4418 a b)) (p1195 a b)) (p4737 a b)) (p45461 a b)) (p46381 a b)) (p9913 a b)) (p46437 a b)) (p49664 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c485 a b)) (p4438 a b)) (p22282 a b)) (p22438 a b)) (p22444 a b)) (p44452 a b)) (p47379 a b)) rfl
theorem p49667 : (c8296 a b) * TCGen.eval a b TCGen.B = (c9185 a b) := tc_inv a b (p49666 a b)
theorem p49668 : (c8066 a b) * TCGen.eval a b TCGen.a = (c9186 a b) := rfl
theorem p49669 : (c9186 a b) * TCGen.eval a b TCGen.A = (c8066 a b) := tc_inv a b (p49668 a b)
theorem p49670 : (c9186 a b) * TCGen.eval a b TCGen.a = (c9187 a b) := rfl
theorem p49671 : (c9187 a b) * TCGen.eval a b TCGen.A = (c9186 a b) := tc_inv a b (p49670 a b)
theorem p49672 : (c9187 a b) * TCGen.eval a b TCGen.b = (c9188 a b) := rfl
theorem p49673 : (c9188 a b) * TCGen.eval a b TCGen.B = (c9187 a b) := tc_inv a b (p49672 a b)
theorem p49674 : (c9188 a b) * TCGen.eval a b TCGen.a = (c4996 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c486 a b)) (p1356 a b)) (p881 a b)) (p40015 a b)) (p7287 a b)) (p40155 a b)) (p40145 a b)) (p37145 a b)) (p9534 a b)) (p40789 a b)) (p49668 a b)) (p49670 a b)) (p49672 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c486 a b)) (p8295 a b)) (p40769 a b)) (p17055 a b)) rfl
theorem p49675 : (c4996 a b) * TCGen.eval a b TCGen.A = (c9188 a b) := tc_inv a b (p49674 a b)
theorem p49676 : (c8079 a b) * TCGen.eval a b TCGen.a = (c8060 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c486 a b)) (p1356 a b)) (p881 a b)) (p40015 a b)) (p7269 a b)) (p40120 a b)) (p40122 a b)) (p49069 a b)) (p10420 a b)) (p45824 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c486 a b)) (p8305 a b)) (p39967 a b)) (p14776 a b)) (p45800 a b)) (p10415 a b)) (p45815 a b)) rfl
theorem p49677 : (c8060 a b) * TCGen.eval a b TCGen.A = (c8079 a b) := tc_inv a b (p49676 a b)
theorem p49678 : (c9119 a b) * TCGen.eval a b TCGen.B = (c2851 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c486 a b)) (p1356 a b)) (p1364 a b)) (p1275 a b)) (p1411 a b)) (p1680 a b)) (p43552 a b)) (p49174 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c486 a b)) (p8305 a b)) (p45803 a b)) (p10414 a b)) (p10389 a b)) (p8223 a b)) (p1258 a b)) (p37192 a b)) (p9394 a b)) rfl
theorem p49679 : (c9119 a b) = (c9063 a b) := tc_col_i a b (p49678 a b) (p48399 a b) rfl
theorem p49680 : (c9063 a b) = (c9119 a b) := tc_sym (p49679 a b)
theorem p49681 : (c9119 a b) = (c9063 a b) := tc_sym (p49680 a b)
theorem p49682 : (c9063 a b) = (c9119 a b) := tc_sym (p49681 a b)
theorem p49683 : (c9063 a b) * TCGen.eval a b TCGen.a = (c8444 a b) := tc_cong a b (p49682 a b) (p49173 a b) rfl
theorem p49684 : (c8444 a b) * TCGen.eval a b TCGen.A = (c9063 a b) := tc_inv a b (p49683 a b)
theorem p49685 : (c9063 a b) = (c9119 a b) := tc_sym (p49681 a b)
theorem p49686 : (c9063 a b) * TCGen.eval a b TCGen.A = (c4604 a b) := tc_cong a b (p49685 a b) (p49172 a b) rfl
theorem p49687 : (c4604 a b) * TCGen.eval a b TCGen.a = (c9063 a b) := tc_inv a b (p49686 a b)
theorem p49688 : (c1185 a b) * TCGen.eval a b TCGen.a = (c2460 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c487 a b)) (p7821 a b)) (p1092 a b)) (p1286 a b)) (p3476 a b)) (p12017 a b)) (p7640 a b)) (p7865 a b)) (p3480 a b)) (p3482 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c487 a b)) (p7830 a b)) (p21311 a b)) (p21313 a b)) (p28838 a b)) (p8080 a b)) (p8082 a b)) rfl
theorem p49689 : (c2460 a b) * TCGen.eval a b TCGen.A = (c1185 a b) := tc_inv a b (p49688 a b)
theorem p49690 : (c4694 a b) * TCGen.eval a b TCGen.b = (c9189 a b) := rfl
theorem p49691 : (c9189 a b) * TCGen.eval a b TCGen.B = (c4694 a b) := tc_inv a b (p49690 a b)
theorem p49692 : (c9189 a b) * TCGen.eval a b TCGen.a = (c9190 a b) := rfl
theorem p49693 : (c9190 a b) * TCGen.eval a b TCGen.A = (c9189 a b) := tc_inv a b (p49692 a b)
theorem p49694 : (c9190 a b) * TCGen.eval a b TCGen.B = (c8085 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c487 a b)) (p7821 a b)) (p1091 a b)) (p7804 a b)) (p3237 a b)) (p3093 a b)) (p3095 a b)) (p3097 a b)) (p20268 a b)) (p16176 a b)) (p49690 a b)) (p49692 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c487 a b)) (p7827 a b)) (p7629 a b)) (p21917 a b)) (p40866 a b)) rfl
theorem p49695 : (c8085 a b) * TCGen.eval a b TCGen.b = (c9190 a b) := tc_inv a b (p49694 a b)
theorem p49696 : (c2339 a b) * TCGen.eval a b TCGen.B = (c9191 a b) := rfl
theorem p49697 : (c9191 a b) * TCGen.eval a b TCGen.b = (c2339 a b) := tc_inv a b (p49696 a b)
theorem p49698 : (c9191 a b) * TCGen.eval a b TCGen.B = (c5359 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c490 a b)) (p1379 a b)) (p7456 a b)) (p21644 a b)) (p7534 a b)) (p49696 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c490 a b)) (p38638 a b)) (p3384 a b)) (p3386 a b)) (p35948 a b)) (p15240 a b)) (p20605 a b)) rfl
theorem p49699 : (c5359 a b) * TCGen.eval a b TCGen.b = (c9191 a b) := tc_inv a b (p49698 a b)
theorem p49700 : (c8296 a b) * TCGen.eval a b TCGen.a = (c8773 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c490 a b)) (p1379 a b)) (p7368 a b)) (p4511 a b)) (p42454 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c490 a b)) (p38638 a b)) (p38631 a b)) (p11304 a b)) (p18003 a b)) (p17895 a b)) (p17917 a b)) (p8821 a b)) (p32839 a b)) (p9906 a b)) (p42943 a b)) (p46485 a b)) rfl
theorem p49701 : (c8773 a b) * TCGen.eval a b TCGen.A = (c8296 a b) := tc_inv a b (p49700 a b)
theorem p49702 : (c9152 a b) * TCGen.eval a b TCGen.a = (c2150 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c490 a b)) (p1379 a b)) (p7368 a b)) (p21630 a b)) (p21135 a b)) (p2749 a b)) (p2660 a b)) (p1077 a b)) (p2841 a b)) (p3071 a b)) (p3392 a b)) (p47323 a b)) (p49400 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c490 a b)) (p38638 a b)) (p38628 a b)) (p6756 a b)) rfl
theorem p49703 : (c9152 a b) = (c2401 a b) := tc_col_i a b (p49702 a b) (p7884 a b) rfl
theorem p49704 : (c2401 a b) = (c9152 a b) := tc_sym (p49703 a b)
theorem p49705 : (c9152 a b) = (c2401 a b) := tc_sym (p49704 a b)
theorem p49706 : (c2401 a b) = (c9152 a b) := tc_sym (p49705 a b)
theorem p49707 : (c6736 a b) = (c9151 a b) := tc_col a b (p49706 a b) (p27209 a b) (p49398 a b)
theorem p49708 : (c9151 a b) = (c6736 a b) := tc_sym (p49707 a b)
theorem p49709 : (c2401 a b) = (c9152 a b) := tc_sym (p49705 a b)
theorem p49710 : (c2402 a b) = (c8907 a b) := tc_col a b (p49709 a b) (p7888 a b) (p49399 a b)
theorem p49711 : (c8907 a b) = (c2402 a b) := tc_sym (p49710 a b)
theorem p49712 : (c6736 a b) = (c9151 a b) := tc_sym (p49708 a b)
theorem p49713 : (c6742 a b) = (c9150 a b) := tc_col a b (p49712 a b) (p27225 a b) (p49396 a b)
theorem p49714 : (c9150 a b) = (c6742 a b) := tc_sym (p49713 a b)
theorem p49715 : (c2402 a b) = (c8907 a b) := tc_sym (p49711 a b)
theorem p49716 : (c2402 a b) * TCGen.eval a b TCGen.a = (c1150 a b) := tc_cong a b (p49715 a b) (p47324 a b) rfl
theorem p49717 : (c1150 a b) * TCGen.eval a b TCGen.A = (c2402 a b) := tc_inv a b (p49716 a b)
theorem p49718 : (c6742 a b) = (c9150 a b) := tc_sym (p49714 a b)
theorem p49719 : (c6742 a b) * TCGen.eval a b TCGen.A = (c9149 a b) := tc_cong a b (p49718 a b) (p49394 a b) rfl
theorem p49720 : (c9149 a b) * TCGen.eval a b TCGen.a = (c6742 a b) := tc_inv a b (p49719 a b)
theorem p49721 : (c9185 a b) * TCGen.eval a b TCGen.B = (c9192 a b) := rfl
theorem p49723 : (c9192 a b) * TCGen.eval a b TCGen.a = (c9193 a b) := rfl
theorem p49725 : (c9193 a b) * TCGen.eval a b TCGen.B = (c845 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c490 a b)) (p1379 a b)) (p7456 a b)) (p21644 a b)) (p7533 a b)) (p4511 a b)) (p42454 a b)) (p49667 a b)) (p49721 a b)) (p49723 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c490 a b)) (p38638 a b)) (p3384 a b)) (p38674 a b)) (p7337 a b)) (p41217 a b)) (p2480 a b)) rfl
theorem p49727 : (c2816 a b) * TCGen.eval a b TCGen.a = (c9194 a b) := rfl
theorem p49728 : (c9194 a b) * TCGen.eval a b TCGen.A = (c2816 a b) := tc_inv a b (p49727 a b)
theorem p49729 : (c9194 a b) * TCGen.eval a b TCGen.b = (c9195 a b) := rfl
theorem p49730 : (c9195 a b) * TCGen.eval a b TCGen.B = (c9194 a b) := tc_inv a b (p49729 a b)
theorem p49731 : (c9195 a b) * TCGen.eval a b TCGen.b = (c2458 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c491 a b)) (p7362 a b)) (p1241 a b)) (p6329 a b)) (p1653 a b)) (p1655 a b)) (p42749 a b)) (p49727 a b)) (p49729 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c491 a b)) (p7456 a b)) (p21644 a b)) (p21656 a b)) rfl
theorem p49733 : (c9194 a b) * TCGen.eval a b TCGen.B = (c7981 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c491 a b)) (p7362 a b)) (p7378 a b)) (p7380 a b)) (p1653 a b)) (p42672 a b)) (p9283 a b)) (p49727 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c491 a b)) (p7368 a b)) (p7532 a b)) (p21656 a b)) (p39728 a b)) rfl
theorem p49735 : (c8960 a b) * TCGen.eval a b TCGen.a = (c9196 a b) := rfl
theorem p49736 : (c9196 a b) * TCGen.eval a b TCGen.A = (c8960 a b) := tc_inv a b (p49735 a b)
theorem p49737 : (c9196 a b) * TCGen.eval a b TCGen.B = (c9197 a b) := rfl
theorem p49739 : (c9197 a b) * TCGen.eval a b TCGen.a = (c6818 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c491 a b)) (p7362 a b)) (p1241 a b)) (p7135 a b)) (p9676 a b)) (p47630 a b)) (p47788 a b)) (p49735 a b)) (p49737 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c491 a b)) (p7368 a b)) (p21630 a b)) (p21135 a b)) (p2747 a b)) (p10934 a b)) (p27613 a b)) (p27419 a b)) rfl
theorem p49741 : (c8471 a b) * TCGen.eval a b TCGen.b = (c9198 a b) := rfl
theorem p49742 : (c9198 a b) * TCGen.eval a b TCGen.B = (c8471 a b) := tc_inv a b (p49741 a b)
theorem p49743 : (c9198 a b) * TCGen.eval a b TCGen.a = (c7563 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c491 a b)) (p7362 a b)) (p1241 a b)) (p1239 a b)) (p7117 a b)) (p7065 a b)) (p49598 a b)) (p43875 a b)) (p49741 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c491 a b)) (p7456 a b)) (p7458 a b)) (p18120 a b)) (p18109 a b)) (p18114 a b)) (p34544 a b)) (p34549 a b)) rfl
theorem p49744 : (c7563 a b) * TCGen.eval a b TCGen.A = (c9198 a b) := tc_inv a b (p49743 a b)
theorem p49745 : (c7127 a b) * TCGen.eval a b TCGen.b = (c4123 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c493 a b)) (p1385 a b)) (p1387 a b)) (p1638 a b)) (p1636 a b)) (p1635 a b)) (p1667 a b)) (p1669 a b)) (p1671 a b)) (p1672 a b)) (p29660 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c493 a b)) (p1385 a b)) (p9565 a b)) (p14046 a b)) (p48611 a b)) (p48610 a b)) rfl
theorem p49746 : (c7127 a b) = (c4122 a b) := tc_col_i a b (p49745 a b) (p14044 a b) rfl
theorem p49747 : (c4122 a b) = (c7127 a b) := tc_sym (p49746 a b)
theorem p49748 : (c7127 a b) = (c4122 a b) := tc_sym (p49747 a b)
theorem p49749 : (c4122 a b) = (c7127 a b) := tc_sym (p49748 a b)
theorem p49750 : (c4121 a b) = (c9047 a b) := tc_col a b (p49749 a b) (p14042 a b) (p48336 a b)
theorem p49751 : (c9047 a b) = (c4121 a b) := tc_sym (p49750 a b)
theorem p49752 : (c4122 a b) = (c7127 a b) := tc_sym (p49748 a b)
theorem p49753 : (c9038 a b) = (c574 a b) := tc_col a b (p49752 a b) (p48594 a b) (p29661 a b)
theorem p49754 : (c574 a b) = (c9038 a b) := tc_sym (p49753 a b)
theorem p49755 : (c9038 a b) = (c574 a b) := tc_sym (p49754 a b)
theorem p49756 : (c4122 a b) = (c7127 a b) := tc_sym (p49748 a b)
theorem p49757 : (c7040 a b) = (c3881 a b) := tc_col a b (p49756 a b) (p48600 a b) (p43733 a b)
theorem p49758 : (c3881 a b) = (c7040 a b) := tc_sym (p49757 a b)
theorem p49759 : (c7040 a b) = (c3881 a b) := tc_sym (p49758 a b)
theorem p49760 : (c4121 a b) = (c9047 a b) := tc_sym (p49751 a b)
theorem p49761 : (c2421 a b) = (c9048 a b) := tc_col a b (p49760 a b) (p48591 a b) (p48338 a b)
theorem p49762 : (c9048 a b) = (c2421 a b) := tc_sym (p49761 a b)
theorem p49763 : (c574 a b) = (c9038 a b) := tc_sym (p49755 a b)
theorem p49764 : (c574 a b) * TCGen.eval a b TCGen.a = (c4122 a b) := tc_cong a b (p49763 a b) (p48595 a b) rfl
theorem p49765 : (c4122 a b) * TCGen.eval a b TCGen.A = (c574 a b) := tc_inv a b (p49764 a b)
theorem p49766 : (c574 a b) = (c9038 a b) := tc_sym (p49755 a b)
theorem p49767 : (c574 a b) * TCGen.eval a b TCGen.b = (c9037 a b) := tc_cong a b (p49766 a b) (p48163 a b) rfl
theorem p49768 : (c9037 a b) * TCGen.eval a b TCGen.B = (c574 a b) := tc_inv a b (p49767 a b)
theorem p49769 : (c3881 a b) = (c7040 a b) := tc_sym (p49759 a b)
theorem p49770 : (c3882 a b) = (c7041 a b) := tc_col a b (p49769 a b) (p12827 a b) (p28144 a b)
theorem p49771 : (c7041 a b) = (c3882 a b) := tc_sym (p49770 a b)
theorem p49772 : (c3881 a b) = (c7040 a b) := tc_sym (p49759 a b)
theorem p49773 : (c3881 a b) * TCGen.eval a b TCGen.b = (c4122 a b) := tc_cong a b (p49772 a b) (p48601 a b) rfl
theorem p49774 : (c4122 a b) * TCGen.eval a b TCGen.B = (c3881 a b) := tc_inv a b (p49773 a b)
theorem p49775 : (c3881 a b) = (c7040 a b) := tc_sym (p49759 a b)
theorem p49776 : (c3880 a b) = (c9020 a b) := tc_col a b (p49775 a b) (p12826 a b) (p48149 a b)
theorem p49777 : (c9020 a b) = (c3880 a b) := tc_sym (p49776 a b)
theorem p49778 : (c2421 a b) = (c9048 a b) := tc_sym (p49762 a b)
theorem p49779 : (c9046 a b) = (c2414 a b) := tc_col a b (p49778 a b) (p48244 a b) (p48340 a b)
theorem p49780 : (c2414 a b) = (c9046 a b) := tc_sym (p49779 a b)
theorem p49781 : (c9046 a b) = (c2414 a b) := tc_sym (p49780 a b)
theorem p49782 : (c3882 a b) = (c7041 a b) := tc_sym (p49771 a b)
theorem p49783 : (c3882 a b) * TCGen.eval a b TCGen.a = (c7042 a b) := tc_cong a b (p49782 a b) (p28146 a b) rfl
theorem p49784 : (c7042 a b) * TCGen.eval a b TCGen.A = (c3882 a b) := tc_inv a b (p49783 a b)
theorem p49785 : (c3880 a b) = (c9020 a b) := tc_sym (p49777 a b)
theorem p49786 : (c4909 a b) = (c8116 a b) := tc_col a b (p49785 a b) (p16889 a b) (p47984 a b)
theorem p49787 : (c8116 a b) = (c4909 a b) := tc_sym (p49786 a b)
theorem p49788 : (c2414 a b) = (c9046 a b) := tc_sym (p49781 a b)
theorem p49789 : (c2414 a b) * TCGen.eval a b TCGen.A = (c2421 a b) := tc_cong a b (p49788 a b) (p48245 a b) rfl
theorem p49790 : (c2421 a b) * TCGen.eval a b TCGen.a = (c2414 a b) := tc_inv a b (p49789 a b)
theorem p49791 : (c4909 a b) = (c8116 a b) := tc_sym (p49787 a b)
theorem p49792 : (c7844 a b) = (c8115 a b) := tc_col a b (p49791 a b) (p48714 a b) (p41221 a b)
theorem p49793 : (c8115 a b) = (c7844 a b) := tc_sym (p49792 a b)
theorem p49794 : (c4909 a b) = (c8116 a b) := tc_sym (p49787 a b)
theorem p49795 : (c4908 a b) = (c8117 a b) := tc_col a b (p49794 a b) (p16788 a b) (p41222 a b)
theorem p49796 : (c8117 a b) = (c4908 a b) := tc_sym (p49795 a b)
theorem p49797 : (c7844 a b) = (c8115 a b) := tc_sym (p49793 a b)
theorem p49798 : (c7844 a b) * TCGen.eval a b TCGen.B = (c3687 a b) := tc_cong a b (p49797 a b) (p41219 a b) rfl
theorem p49800 : (c4908 a b) = (c8117 a b) := tc_sym (p49796 a b)
theorem p49801 : (c5268 a b) = (c8118 a b) := tc_col a b (p49800 a b) (p48681 a b) (p41224 a b)
theorem p49802 : (c8118 a b) = (c5268 a b) := tc_sym (p49801 a b)
theorem p49803 : (c5268 a b) = (c8118 a b) := tc_sym (p49802 a b)
theorem p49804 : (c2902 a b) = (c6143 a b) := tc_col a b (p49803 a b) (p19835 a b) (p41226 a b)
theorem p49805 : (c6143 a b) = (c2902 a b) := tc_sym (p49804 a b)
theorem p49806 : (c2902 a b) = (c6143 a b) := tc_sym (p49805 a b)
theorem p49807 : (c2903 a b) = (c2985 a b) := tc_col a b (p49806 a b) (p9555 a b) (p40682 a b)
theorem p49808 : (c2985 a b) = (c2903 a b) := tc_sym (p49807 a b)
theorem p49809 : (c2903 a b) = (c2985 a b) := tc_sym (p49808 a b)
theorem p49810 : (c2903 a b) * TCGen.eval a b TCGen.a = (c2433 a b) := tc_cong a b (p49809 a b) (p40691 a b) rfl
theorem p49811 : (c2433 a b) * TCGen.eval a b TCGen.A = (c2903 a b) := tc_inv a b (p49810 a b)
theorem p49812 : (c2903 a b) = (c2985 a b) := tc_sym (p49808 a b)
theorem p49813 : (c2904 a b) = (c2987 a b) := tc_col a b (p49812 a b) (p9557 a b) (p40684 a b)
theorem p49814 : (c2987 a b) = (c2904 a b) := tc_sym (p49813 a b)
theorem p49815 : (c2903 a b) = (c2985 a b) := tc_sym (p49808 a b)
theorem p49816 : (c2910 a b) = (c2984 a b) := tc_col a b (p49815 a b) (p40709 a b) (p9794 a b)
theorem p49817 : (c2984 a b) = (c2910 a b) := tc_sym (p49816 a b)
theorem p49818 : (c2904 a b) = (c2987 a b) := tc_sym (p49814 a b)
theorem p49819 : (c6176 a b) = (c6085 a b) := tc_col a b (p49818 a b) (p40653 a b) (p40656 a b)
theorem p49820 : (c6085 a b) = (c6176 a b) := tc_sym (p49819 a b)
theorem p49821 : (c6176 a b) = (c6085 a b) := tc_sym (p49820 a b)
theorem p49822 : (c2904 a b) = (c2987 a b) := tc_sym (p49814 a b)
theorem p49823 : (c2904 a b) * TCGen.eval a b TCGen.A = (c2103 a b) := tc_cong a b (p49822 a b) (p40659 a b) rfl
theorem p49824 : (c2103 a b) * TCGen.eval a b TCGen.a = (c2904 a b) := tc_inv a b (p49823 a b)
theorem p49825 : (c2904 a b) = (c2987 a b) := tc_sym (p49814 a b)
theorem p49826 : (c2905 a b) = (c2983 a b) := tc_col a b (p49825 a b) (p9559 a b) (p9800 a b)
theorem p49827 : (c2983 a b) = (c2905 a b) := tc_sym (p49826 a b)
theorem p49828 : (c2910 a b) = (c2984 a b) := tc_sym (p49817 a b)
theorem p49829 : (c7755 a b) = (c5766 a b) := tc_col a b (p49828 a b) (p37154 a b) (p40671 a b)
theorem p49830 : (c5766 a b) = (c7755 a b) := tc_sym (p49829 a b)
theorem p49831 : (c7755 a b) = (c5766 a b) := tc_sym (p49830 a b)
theorem p49832 : (c6085 a b) = (c6176 a b) := tc_sym (p49821 a b)
theorem p49833 : (c829 a b) = (c5435 a b) := tc_col a b (p49832 a b) (p38203 a b) (p38197 a b)
theorem p49834 : (c5435 a b) = (c829 a b) := tc_sym (p49833 a b)
theorem p49835 : (c6085 a b) = (c6176 a b) := tc_sym (p49821 a b)
theorem p49836 : (c6085 a b) * TCGen.eval a b TCGen.A = (c2904 a b) := tc_cong a b (p49835 a b) (p40654 a b) rfl
theorem p49837 : (c2904 a b) * TCGen.eval a b TCGen.a = (c6085 a b) := tc_inv a b (p49836 a b)
theorem p49838 : (c6085 a b) = (c6176 a b) := tc_sym (p49821 a b)
theorem p49839 : (c6130 a b) = (c8109 a b) := tc_col a b (p49838 a b) (p24436 a b) (p41017 a b)
theorem p49840 : (c8109 a b) = (c6130 a b) := tc_sym (p49839 a b)
theorem p49841 : (c2905 a b) = (c2983 a b) := tc_sym (p49827 a b)
theorem p49842 : (c7760 a b) = (c2839 a b) := tc_col a b (p49841 a b) (p37205 a b) (p9790 a b)
theorem p49843 : (c2839 a b) = (c7760 a b) := tc_sym (p49842 a b)
theorem p49844 : (c7760 a b) = (c2839 a b) := tc_sym (p49843 a b)
theorem p49845 : (c5766 a b) = (c7755 a b) := tc_sym (p49831 a b)
theorem p49846 : (c5766 a b) * TCGen.eval a b TCGen.a = (c2910 a b) := tc_cong a b (p49845 a b) (p37153 a b) rfl
theorem p49847 : (c2910 a b) * TCGen.eval a b TCGen.A = (c5766 a b) := tc_inv a b (p49846 a b)
theorem p49848 : (c5766 a b) = (c7755 a b) := tc_sym (p49831 a b)
theorem p49849 : (c5766 a b) * TCGen.eval a b TCGen.A = (c7754 a b) := tc_cong a b (p49848 a b) (p37152 a b) rfl
theorem p49850 : (c7754 a b) * TCGen.eval a b TCGen.a = (c5766 a b) := tc_inv a b (p49849 a b)
theorem p49851 : (c5766 a b) = (c7755 a b) := tc_sym (p49831 a b)
theorem p49852 : (c5765 a b) = (c7896 a b) := tc_col a b (p49851 a b) (p23131 a b) (p37760 a b)
theorem p49853 : (c7896 a b) = (c5765 a b) := tc_sym (p49852 a b)
theorem p49854 : (c829 a b) = (c5435 a b) := tc_sym (p49834 a b)
theorem p49855 : (c829 a b) * TCGen.eval a b TCGen.a = (c2103 a b) := tc_cong a b (p49854 a b) (p38193 a b) rfl
theorem p49856 : (c2103 a b) * TCGen.eval a b TCGen.A = (c829 a b) := tc_inv a b (p49855 a b)
theorem p49857 : (c829 a b) = (c5435 a b) := tc_sym (p49834 a b)
theorem p49858 : (c817 a b) = (c5436 a b) := tc_col a b (p49857 a b) (p21269 a b) (p21059 a b)
theorem p49859 : (c5436 a b) = (c817 a b) := tc_sym (p49858 a b)
theorem p49860 : (c829 a b) = (c5435 a b) := tc_sym (p49834 a b)
theorem p49861 : (c819 a b) = (c5434 a b) := tc_col a b (p49860 a b) (p38281 a b) (p21058 a b)
theorem p49862 : (c5434 a b) = (c819 a b) := tc_sym (p49861 a b)
theorem p49863 : (c6130 a b) = (c8109 a b) := tc_sym (p49840 a b)
theorem p49864 : (c6130 a b) * TCGen.eval a b TCGen.A = (c8108 a b) := tc_cong a b (p49863 a b) (p41015 a b) rfl
theorem p49865 : (c8108 a b) * TCGen.eval a b TCGen.a = (c6130 a b) := tc_inv a b (p49864 a b)
theorem p49866 : (c2839 a b) = (c7760 a b) := tc_sym (p49844 a b)
theorem p49867 : (c2839 a b) * TCGen.eval a b TCGen.a = (c2905 a b) := tc_cong a b (p49866 a b) (p37204 a b) rfl
theorem p49868 : (c2905 a b) * TCGen.eval a b TCGen.A = (c2839 a b) := tc_inv a b (p49867 a b)
theorem p49869 : (c2839 a b) = (c7760 a b) := tc_sym (p49844 a b)
theorem p49870 : (c2840 a b) = (c7759 a b) := tc_col a b (p49869 a b) (p9366 a b) (p37203 a b)
theorem p49871 : (c7759 a b) = (c2840 a b) := tc_sym (p49870 a b)
theorem p49872 : (c5765 a b) = (c7896 a b) := tc_sym (p49853 a b)
theorem p49873 : (c5764 a b) = (c7897 a b) := tc_col a b (p49872 a b) (p23129 a b) (p37762 a b)
theorem p49874 : (c7897 a b) = (c5764 a b) := tc_sym (p49873 a b)
theorem p49875 : (c817 a b) = (c5436 a b) := tc_sym (p49859 a b)
theorem p49876 : (c817 a b) * TCGen.eval a b TCGen.a = (c4138 a b) := tc_cong a b (p49875 a b) (p21061 a b) rfl
theorem p49877 : (c4138 a b) * TCGen.eval a b TCGen.A = (c817 a b) := tc_inv a b (p49876 a b)
theorem p49878 : (c817 a b) = (c5436 a b) := tc_sym (p49859 a b)
theorem p49879 : (c816 a b) = (c6059 a b) := tc_col a b (p49878 a b) (p2417 a b) (p38211 a b)
theorem p49880 : (c6059 a b) = (c816 a b) := tc_sym (p49879 a b)
theorem p49881 : (c817 a b) = (c5436 a b) := tc_sym (p49859 a b)
theorem p49882 : (c818 a b) = (c5439 a b) := tc_col a b (p49881 a b) (p2418 a b) (p21271 a b)
theorem p49883 : (c5439 a b) = (c818 a b) := tc_sym (p49882 a b)
theorem p49884 : (c819 a b) = (c5434 a b) := tc_sym (p49862 a b)
theorem p49885 : (c820 a b) = (c6225 a b) := tc_col a b (p49884 a b) (p2422 a b) (p38178 a b)
theorem p49886 : (c6225 a b) = (c820 a b) := tc_sym (p49885 a b)
theorem p49887 : (c819 a b) = (c5434 a b) := tc_sym (p49862 a b)
theorem p49888 : (c819 a b) * TCGen.eval a b TCGen.A = (c5433 a b) := tc_cong a b (p49887 a b) (p21056 a b) rfl
theorem p49889 : (c5433 a b) * TCGen.eval a b TCGen.a = (c819 a b) := tc_inv a b (p49888 a b)
theorem p49890 : (c2840 a b) = (c7759 a b) := tc_sym (p49871 a b)
theorem p49891 : (c1494 a b) = (c7758 a b) := tc_col a b (p49890 a b) (p31757 a b) (p37201 a b)
theorem p49892 : (c7758 a b) = (c1494 a b) := tc_sym (p49891 a b)
theorem p49893 : (c5764 a b) = (c7897 a b) := tc_sym (p49874 a b)
theorem p49894 : (c5763 a b) = (c7898 a b) := tc_col a b (p49893 a b) (p23127 a b) (p37764 a b)
theorem p49895 : (c7898 a b) = (c5763 a b) := tc_sym (p49894 a b)
theorem p49896 : (c816 a b) = (c6059 a b) := tc_sym (p49880 a b)
theorem p49897 : (c5479 a b) = (c6058 a b) := tc_col a b (p49896 a b) (p21290 a b) (p24251 a b)
theorem p49898 : (c6058 a b) = (c5479 a b) := tc_sym (p49897 a b)
theorem p49899 : (c818 a b) = (c5439 a b) := tc_sym (p49883 a b)
theorem p49900 : (c818 a b) * TCGen.eval a b TCGen.a = (c6343 a b) := tc_cong a b (p49899 a b) (p38223 a b) rfl
theorem p49901 : (c6343 a b) * TCGen.eval a b TCGen.A = (c818 a b) := tc_inv a b (p49900 a b)
theorem p49902 : (c820 a b) = (c6225 a b) := tc_sym (p49886 a b)
theorem p49903 : (c7942 a b) = (c6224 a b) := tc_col a b (p49902 a b) (p39057 a b) (p24699 a b)
theorem p49904 : (c6224 a b) = (c7942 a b) := tc_sym (p49903 a b)
theorem p49905 : (c7942 a b) = (c6224 a b) := tc_sym (p49904 a b)
theorem p49906 : (c1494 a b) = (c7758 a b) := tc_sym (p49892 a b)
theorem p49907 : (c7287 a b) = (c7757 a b) := tc_col a b (p49906 a b) (p31738 a b) (p37199 a b)
theorem p49908 : (c7757 a b) = (c7287 a b) := tc_sym (p49907 a b)
theorem p49909 : (c5763 a b) = (c7898 a b) := tc_sym (p49895 a b)
theorem p49910 : (c7729 a b) = (c7899 a b) := tc_col a b (p49909 a b) (p44809 a b) (p37766 a b)
theorem p49911 : (c7899 a b) = (c7729 a b) := tc_sym (p49910 a b)
theorem p49912 : (c5479 a b) = (c6058 a b) := tc_sym (p49898 a b)
theorem p49913 : (c7992 a b) = (c6057 a b) := tc_col a b (p49912 a b) (p39789 a b) (p24249 a b)
theorem p49914 : (c6057 a b) = (c7992 a b) := tc_sym (p49913 a b)
theorem p49915 : (c7992 a b) = (c6057 a b) := tc_sym (p49914 a b)
theorem p49916 : (c6224 a b) = (c7942 a b) := tc_sym (p49905 a b)
theorem p49917 : (c6223 a b) = (c7941 a b) := tc_col a b (p49916 a b) (p24697 a b) (p39055 a b)
theorem p49918 : (c7941 a b) = (c6223 a b) := tc_sym (p49917 a b)
theorem p49919 : (c6224 a b) = (c7942 a b) := tc_sym (p49905 a b)
theorem p49920 : (c6224 a b) * TCGen.eval a b TCGen.b = (c820 a b) := tc_cong a b (p49919 a b) (p39056 a b) rfl
theorem p49921 : (c820 a b) * TCGen.eval a b TCGen.B = (c6224 a b) := tc_inv a b (p49920 a b)
theorem p49922 : (c7287 a b) = (c7757 a b) := tc_sym (p49908 a b)
theorem p49923 : (c7287 a b) * TCGen.eval a b TCGen.A = (c7328 a b) := tc_cong a b (p49922 a b) (p37295 a b) rfl
theorem p49924 : (c7328 a b) * TCGen.eval a b TCGen.a = (c7287 a b) := tc_inv a b (p49923 a b)
theorem p49925 : (c7729 a b) = (c7899 a b) := tc_sym (p49911 a b)
theorem p49926 : (c7735 a b) = (c7900 a b) := tc_col a b (p49925 a b) (p34291 a b) (p37768 a b)
theorem p49927 : (c7900 a b) = (c7735 a b) := tc_sym (p49926 a b)
theorem p49928 : (c6057 a b) = (c7992 a b) := tc_sym (p49915 a b)
theorem p49929 : (c6057 a b) * TCGen.eval a b TCGen.a = (c5479 a b) := tc_cong a b (p49928 a b) (p39788 a b) rfl
theorem p49930 : (c5479 a b) * TCGen.eval a b TCGen.A = (c6057 a b) := tc_inv a b (p49929 a b)
theorem p49931 : (c6057 a b) = (c7992 a b) := tc_sym (p49915 a b)
theorem p49932 : (c6057 a b) * TCGen.eval a b TCGen.A = (c7990 a b) := tc_cong a b (p49931 a b) (p39773 a b) rfl
theorem p49933 : (c7990 a b) * TCGen.eval a b TCGen.a = (c6057 a b) := tc_inv a b (p49932 a b)
theorem p49934 : (c6057 a b) = (c7992 a b) := tc_sym (p49915 a b)
theorem p49935 : (c6057 a b) * TCGen.eval a b TCGen.B = (c7985 a b) := tc_cong a b (p49934 a b) (p39787 a b) rfl
theorem p49936 : (c7985 a b) * TCGen.eval a b TCGen.b = (c6057 a b) := tc_inv a b (p49935 a b)
theorem p49937 : (c6223 a b) = (c7941 a b) := tc_sym (p49918 a b)
theorem p49938 : (c6223 a b) * TCGen.eval a b TCGen.b = (c7940 a b) := tc_cong a b (p49937 a b) (p39053 a b) rfl
theorem p49939 : (c7940 a b) * TCGen.eval a b TCGen.B = (c6223 a b) := tc_inv a b (p49938 a b)
theorem p49940 : (c7735 a b) = (c7900 a b) := tc_sym (p49927 a b)
theorem p49941 : (c7735 a b) * TCGen.eval a b TCGen.A = (c7901 a b) := tc_cong a b (p49940 a b) (p37770 a b) rfl
theorem p49942 : (c7901 a b) * TCGen.eval a b TCGen.a = (c7735 a b) := tc_inv a b (p49941 a b)
theorem p49943 : (c758 a b) * TCGen.eval a b TCGen.b = (c9199 a b) := rfl
theorem p49944 : (c9199 a b) * TCGen.eval a b TCGen.B = (c758 a b) := tc_inv a b (p49943 a b)
theorem p49945 : (c9199 a b) * TCGen.eval a b TCGen.a = (c9200 a b) := rfl
theorem p49946 : (c9200 a b) * TCGen.eval a b TCGen.A = (c9199 a b) := tc_inv a b (p49945 a b)
theorem p49947 : (c9200 a b) * TCGen.eval a b TCGen.B = (c9201 a b) := rfl
theorem p49948 : (c9201 a b) * TCGen.eval a b TCGen.b = (c9200 a b) := tc_inv a b (p49947 a b)
theorem p49949 : (c9201 a b) * TCGen.eval a b TCGen.a = (c9202 a b) := rfl
theorem p49950 : (c9202 a b) * TCGen.eval a b TCGen.A = (c9201 a b) := tc_inv a b (p49949 a b)
theorem p49951 : (c9202 a b) * TCGen.eval a b TCGen.b = (c8038 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c493 a b)) (p1385 a b)) (p2354 a b)) (p7412 a b)) (p7414 a b)) (p2234 a b)) (p49943 a b)) (p49945 a b)) (p49947 a b)) (p49949 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c493 a b)) (p7377 a b)) (p7363 a b)) (p7456 a b)) (p7548 a b)) (p40078 a b)) (p40071 a b)) rfl
theorem p49952 : (c8038 a b) * TCGen.eval a b TCGen.B = (c9202 a b) := tc_inv a b (p49951 a b)
theorem p49953 : (c8347 a b) * TCGen.eval a b TCGen.a = (c707 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c494 a b)) (p1387 a b)) (p1538 a b)) (p7375 a b)) (p7380 a b)) (p1653 a b)) (p47489 a b)) (p22405 a b)) (p8047 a b)) (p42789 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c494 a b)) (p2354 a b)) (p2229 a b)) (p1937 a b)) (p2112 a b)) (p2110 a b)) (p2108 a b)) rfl
theorem p49954 : (c707 a b) * TCGen.eval a b TCGen.A = (c8347 a b) := tc_inv a b (p49953 a b)
theorem p49955 : (c8078 a b) * TCGen.eval a b TCGen.B = (c9203 a b) := rfl
theorem p49956 : (c9203 a b) * TCGen.eval a b TCGen.b = (c8078 a b) := tc_inv a b (p49955 a b)
theorem p49957 : (c9203 a b) * TCGen.eval a b TCGen.a = (c9204 a b) := rfl
theorem p49958 : (c9204 a b) * TCGen.eval a b TCGen.A = (c9203 a b) := tc_inv a b (p49957 a b)
theorem p49959 : (c9204 a b) * TCGen.eval a b TCGen.b = (c9205 a b) := rfl
theorem p49960 : (c9205 a b) * TCGen.eval a b TCGen.B = (c9204 a b) := tc_inv a b (p49959 a b)
theorem p49961 : (c9205 a b) * TCGen.eval a b TCGen.a = (c9069 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c494 a b)) (p1387 a b)) (p1638 a b)) (p1667 a b)) (p4376 a b)) (p4378 a b)) (p38092 a b)) (p40840 a b)) (p49955 a b)) (p49957 a b)) (p49959 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c494 a b)) (p2354 a b)) (p2229 a b)) (p2432 a b)) (p2434 a b)) (p48417 a b)) rfl
theorem p49962 : (c9069 a b) * TCGen.eval a b TCGen.A = (c9205 a b) := tc_inv a b (p49961 a b)
theorem p49963 : (c8549 a b) * TCGen.eval a b TCGen.B = (c9206 a b) := rfl
theorem p49964 : (c9206 a b) * TCGen.eval a b TCGen.b = (c8549 a b) := tc_inv a b (p49963 a b)
theorem p49965 : (c9206 a b) * TCGen.eval a b TCGen.a = (c9207 a b) := rfl
theorem p49967 : (c9207 a b) * TCGen.eval a b TCGen.B = (c7036 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c494 a b)) (p1387 a b)) (p1681 a b)) (p4725 a b)) (p3930 a b)) (p1667 a b)) (p4376 a b)) (p44537 a b)) (p49963 a b)) (p49965 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c494 a b)) (p2354 a b)) (p40608 a b)) (p40707 a b)) (p14046 a b)) (p44722 a b)) (p48623 a b)) rfl
theorem p49969 : (c7963 a b) * TCGen.eval a b TCGen.a = (c1373 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c495 a b)) (p1538 a b)) (p7375 a b)) (p7380 a b)) (p1653 a b)) (p47489 a b)) (p48565 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c495 a b)) (p1638 a b)) (p1636 a b)) (p1633 a b)) (p4118 a b)) (p4116 a b)) rfl
theorem p49970 : (c1373 a b) * TCGen.eval a b TCGen.A = (c7963 a b) := tc_inv a b (p49969 a b)
theorem p49971 : (c1076 a b) * TCGen.eval a b TCGen.a = (c9208 a b) := rfl
theorem p49972 : (c9208 a b) * TCGen.eval a b TCGen.A = (c1076 a b) := tc_inv a b (p49971 a b)
theorem p49973 : (c9208 a b) * TCGen.eval a b TCGen.B = (c9209 a b) := rfl
theorem p49974 : (c9209 a b) * TCGen.eval a b TCGen.b = (c9208 a b) := tc_inv a b (p49973 a b)
theorem p49975 : (c9209 a b) * TCGen.eval a b TCGen.a = (c4246 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c495 a b)) (p1538 a b)) (p1008 a b)) (p1591 a b)) (p1599 a b)) (p3186 a b)) (p3188 a b)) (p49971 a b)) (p49973 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c495 a b)) (p1638 a b)) (p1636 a b)) (p4160 a b)) (p4605 a b)) (p22209 a b)) (p31389 a b)) (p14590 a b)) rfl
theorem p49976 : (c4246 a b) * TCGen.eval a b TCGen.A = (c9209 a b) := tc_inv a b (p49975 a b)
theorem p49977 : (c8533 a b) * TCGen.eval a b TCGen.A = (c4663 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c495 a b)) (p1538 a b)) (p1008 a b)) (p1569 a b)) (p8403 a b)) (p44651 a b)) (p44653 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c495 a b)) (p1681 a b)) (p1683 a b)) (p19446 a b)) (p19116 a b)) (p6186 a b)) (p5061 a b)) (p13218 a b)) (p13208 a b)) (p16102 a b)) rfl
theorem p49978 : (c8533 a b) = (c4817 a b) := tc_col_i a b (p49977 a b) (p16514 a b) rfl
theorem p49979 : (c4817 a b) = (c8533 a b) := tc_sym (p49978 a b)
theorem p49980 : (c8533 a b) = (c4817 a b) := tc_sym (p49979 a b)
theorem p49981 : (c4817 a b) = (c8533 a b) := tc_sym (p49980 a b)
theorem p49982 : (c8535 a b) = (c8534 a b) := tc_col a b (p49981 a b) (p44307 a b) (p44303 a b)
theorem p49983 : (c8534 a b) = (c8535 a b) := tc_sym (p49982 a b)
theorem p49984 : (c8535 a b) = (c8534 a b) := tc_sym (p49983 a b)
theorem p49985 : (c4817 a b) = (c8533 a b) := tc_sym (p49980 a b)
theorem p49986 : (c4817 a b) * TCGen.eval a b TCGen.B = (c4982 a b) := tc_cong a b (p49985 a b) (p44654 a b) rfl
theorem p49987 : (c4982 a b) * TCGen.eval a b TCGen.b = (c4817 a b) := tc_inv a b (p49986 a b)
theorem p49988 : (c8534 a b) = (c8535 a b) := tc_sym (p49984 a b)
theorem p49989 : (c8534 a b) * TCGen.eval a b TCGen.A = (c4817 a b) := tc_cong a b (p49988 a b) (p44308 a b) rfl
theorem p49990 : (c4817 a b) * TCGen.eval a b TCGen.a = (c8534 a b) := tc_inv a b (p49989 a b)
theorem p49991 : (c8534 a b) = (c8535 a b) := tc_sym (p49984 a b)
theorem p49992 : (c8534 a b) * TCGen.eval a b TCGen.B = (c8536 a b) := tc_cong a b (p49991 a b) (p44309 a b) rfl
theorem p49993 : (c8536 a b) * TCGen.eval a b TCGen.b = (c8534 a b) := tc_inv a b (p49992 a b)
theorem p49994 : (c8240 a b) * TCGen.eval a b TCGen.a = (c9210 a b) := rfl
theorem p49995 : (c9210 a b) * TCGen.eval a b TCGen.A = (c8240 a b) := tc_inv a b (p49994 a b)
theorem p49996 : (c9210 a b) * TCGen.eval a b TCGen.B = (c8491 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c497 a b)) (p1397 a b)) (p1680 a b)) (p20899 a b)) (p14047 a b)) (p14049 a b)) (p42228 a b)) (p49994 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c497 a b)) (p13952 a b)) (p13936 a b)) (p44009 a b)) (p43988 a b)) (p13969 a b)) (p44184 a b)) (p44182 a b)) (p43942 a b)) rfl
theorem p49997 : (c8491 a b) * TCGen.eval a b TCGen.b = (c9210 a b) := tc_inv a b (p49996 a b)
theorem p49998 : (c8444 a b) * TCGen.eval a b TCGen.b = (c9211 a b) := rfl
theorem p49999 : (c9211 a b) * TCGen.eval a b TCGen.B = (c8444 a b) := tc_inv a b (p49998 a b)
theorem p50000 : (c9211 a b) * TCGen.eval a b TCGen.a = (c9212 a b) := rfl
theorem p50002 : (c9212 a b) * TCGen.eval a b TCGen.a = (c9213 a b) := rfl
theorem p50004 : (c9213 a b) * TCGen.eval a b TCGen.b = (c9214 a b) := rfl
theorem p50006 : (c9214 a b) * TCGen.eval a b TCGen.b = (c9215 a b) := rfl
theorem p50007 : (c9215 a b) * TCGen.eval a b TCGen.B = (c9214 a b) := tc_inv a b (p50006 a b)
theorem p50008 : (c9215 a b) * TCGen.eval a b TCGen.a = (c9216 a b) := rfl
theorem p50010 : (c9216 a b) * TCGen.eval a b TCGen.a = (c9217 a b) := rfl
theorem p50011 : (c9217 a b) * TCGen.eval a b TCGen.A = (c9216 a b) := tc_inv a b (p50010 a b)
theorem p50012 : (c9217 a b) * TCGen.eval a b TCGen.b = (c8445 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c497 a b)) (p1397 a b)) (p1680 a b)) (p43552 a b)) (p49998 a b)) (p50000 a b)) (p50002 a b)) (p50004 a b)) (p50006 a b)) (p50008 a b)) (p50010 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c497 a b)) (p1394 a b)) (p8306 a b)) (p12330 a b)) (p37866 a b)) (p43556 a b)) rfl
theorem p50013 : (c8445 a b) * TCGen.eval a b TCGen.B = (c9217 a b) := tc_inv a b (p50012 a b)
theorem p50014 : (c9018 a b) * TCGen.eval a b TCGen.a = (c9218 a b) := rfl
theorem p50015 : (c9218 a b) * TCGen.eval a b TCGen.A = (c9018 a b) := tc_inv a b (p50014 a b)
theorem p50016 : (c9218 a b) * TCGen.eval a b TCGen.a = (c9219 a b) := rfl
theorem p50018 : (c9219 a b) * TCGen.eval a b TCGen.B = (c9220 a b) := rfl
theorem p50020 : (c9220 a b) * TCGen.eval a b TCGen.B = (c9221 a b) := rfl
theorem p50022 : (c9221 a b) * TCGen.eval a b TCGen.a = (c9222 a b) := rfl
theorem p50024 : (c9222 a b) * TCGen.eval a b TCGen.a = (c9223 a b) := rfl
theorem p50026 : (c9223 a b) * TCGen.eval a b TCGen.B = (c3731 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c497 a b)) (p1397 a b)) (p1680 a b)) (p1678 a b)) (p49111 a b)) (p50014 a b)) (p50016 a b)) (p50018 a b)) (p50020 a b)) (p50022 a b)) (p50024 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c497 a b)) (p13952 a b)) (p8365 a b)) (p12330 a b)) (p37866 a b)) (p12352 a b)) rfl
theorem p50027 : (c3731 a b) * TCGen.eval a b TCGen.b = (c9223 a b) := tc_inv a b (p50026 a b)
theorem p50028 : (c3083 a b) * TCGen.eval a b TCGen.a = (c9224 a b) := rfl
theorem p50029 : (c9224 a b) * TCGen.eval a b TCGen.A = (c3083 a b) := tc_inv a b (p50028 a b)
theorem p50030 : (c9224 a b) * TCGen.eval a b TCGen.b = (c8442 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c497 a b)) (p1397 a b)) (p1412 a b)) (p1408 a b)) (p20854 a b)) (p21789 a b)) (p10134 a b)) (p10091 a b)) (p10089 a b)) (p50028 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c497 a b)) (p1394 a b)) (p13570 a b)) (p43236 a b)) (p43248 a b)) (p43378 a b)) (p43546 a b)) rfl
theorem p50031 : (c8442 a b) * TCGen.eval a b TCGen.B = (c9224 a b) := tc_inv a b (p50030 a b)
theorem p50032 : (c9210 a b) * TCGen.eval a b TCGen.a = (c4124 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b, TCGen.a, TCGen.b] [TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c498 a b)) (p1396 a b)) (p13952 a b)) (p13967 a b)) (p13969 a b)) (p44003 a b)) (p49997 a b)) (path_step a b (path_nil a b (c498 a b)) (p14047 a b)) rfl
theorem p50033 : (c9210 a b) = (c9078 a b) := tc_col_i a b (p50032 a b) (p48771 a b) rfl
theorem p50034 : (c9078 a b) = (c9210 a b) := tc_sym (p50033 a b)
theorem p50035 : (c9210 a b) = (c9078 a b) := tc_sym (p50034 a b)
theorem p50036 : (c9078 a b) = (c9210 a b) := tc_sym (p50035 a b)
theorem p50037 : (c9077 a b) = (c8240 a b) := tc_col a b (p50036 a b) (p48769 a b) (p49995 a b)
theorem p50038 : (c8240 a b) = (c9077 a b) := tc_sym (p50037 a b)
theorem p50039 : (c9077 a b) = (c8240 a b) := tc_sym (p50038 a b)
theorem p50040 : (c9078 a b) = (c9210 a b) := tc_sym (p50035 a b)
theorem p50041 : (c9078 a b) * TCGen.eval a b TCGen.B = (c8491 a b) := tc_cong a b (p50040 a b) (p49996 a b) rfl
theorem p50042 : (c8491 a b) * TCGen.eval a b TCGen.b = (c9078 a b) := tc_inv a b (p50041 a b)
theorem p50043 : (c8240 a b) = (c9077 a b) := tc_sym (p50039 a b)
theorem p50044 : (c8240 a b) * TCGen.eval a b TCGen.a = (c9078 a b) := tc_cong a b (p50043 a b) (p48768 a b) rfl
theorem p50045 : (c9078 a b) * TCGen.eval a b TCGen.A = (c8240 a b) := tc_inv a b (p50044 a b)
theorem p50046 : (c8240 a b) = (c9077 a b) := tc_sym (p50039 a b)
theorem p50047 : (c7077 a b) = (c8090 a b) := tc_col a b (p50046 a b) (p48882 a b) (p48767 a b)
theorem p50048 : (c8090 a b) = (c7077 a b) := tc_sym (p50047 a b)
theorem p50049 : (c7077 a b) = (c8090 a b) := tc_sym (p50048 a b)
theorem p50050 : (c8049 a b) = (c1178 a b) := tc_col a b (p50049 a b) (p40139 a b) (p40960 a b)
theorem p50051 : (c1178 a b) = (c8049 a b) := tc_sym (p50050 a b)
theorem p50052 : (c8049 a b) = (c1178 a b) := tc_sym (p50051 a b)
theorem p50053 : (c1178 a b) = (c8049 a b) := tc_sym (p50052 a b)
theorem p50054 : (c1178 a b) * TCGen.eval a b TCGen.a = (c7077 a b) := tc_cong a b (p50053 a b) (p40138 a b) rfl
theorem p50055 : (c7077 a b) * TCGen.eval a b TCGen.A = (c1178 a b) := tc_inv a b (p50054 a b)
theorem p50056 : (c1178 a b) = (c8049 a b) := tc_sym (p50052 a b)
theorem p50057 : (c4997 a b) = (c8048 a b) := tc_col a b (p50056 a b) (p40846 a b) (p40137 a b)
theorem p50058 : (c8048 a b) = (c4997 a b) := tc_sym (p50057 a b)
theorem p50059 : (c4997 a b) = (c8048 a b) := tc_sym (p50058 a b)
theorem p50060 : (c4996 a b) = (c8047 a b) := tc_col a b (p50059 a b) (p17055 a b) (p40135 a b)
theorem p50061 : (c8047 a b) = (c4996 a b) := tc_sym (p50060 a b)
theorem p50062 : (c4996 a b) = (c8047 a b) := tc_sym (p50061 a b)
theorem p50063 : (c9188 a b) = (c2891 a b) := tc_col a b (p50062 a b) (p49675 a b) (p40752 a b)
theorem p50064 : (c2891 a b) = (c9188 a b) := tc_sym (p50063 a b)
theorem p50065 : (c9188 a b) = (c2891 a b) := tc_sym (p50064 a b)
theorem p50066 : (c4996 a b) = (c8047 a b) := tc_sym (p50061 a b)
theorem p50067 : (c4995 a b) = (c4879 a b) := tc_col a b (p50066 a b) (p17053 a b) (p40714 a b)
theorem p50068 : (c4879 a b) = (c4995 a b) := tc_sym (p50067 a b)
theorem p50069 : (c4995 a b) = (c4879 a b) := tc_sym (p50068 a b)
theorem p50070 : (c2891 a b) = (c9188 a b) := tc_sym (p50065 a b)
theorem p50071 : (c2891 a b) * TCGen.eval a b TCGen.a = (c4996 a b) := tc_cong a b (p50070 a b) (p49674 a b) rfl
theorem p50072 : (c4996 a b) * TCGen.eval a b TCGen.A = (c2891 a b) := tc_inv a b (p50071 a b)
theorem p50073 : (c2891 a b) = (c9188 a b) := tc_sym (p50065 a b)
theorem p50074 : (c2892 a b) = (c9187 a b) := tc_col a b (p50073 a b) (p9529 a b) (p49673 a b)
theorem p50075 : (c9187 a b) = (c2892 a b) := tc_sym (p50074 a b)
theorem p50076 : (c4879 a b) = (c4995 a b) := tc_sym (p50069 a b)
theorem p50077 : (c4878 a b) = (c4943 a b) := tc_col a b (p50076 a b) (p16714 a b) (p17051 a b)
theorem p50078 : (c4943 a b) = (c4878 a b) := tc_sym (p50077 a b)
theorem p50079 : (c4879 a b) = (c4995 a b) := tc_sym (p50069 a b)
theorem p50080 : (c4879 a b) * TCGen.eval a b TCGen.b = (c4996 a b) := tc_cong a b (p50079 a b) (p17052 a b) rfl
theorem p50081 : (c4996 a b) * TCGen.eval a b TCGen.B = (c4879 a b) := tc_inv a b (p50080 a b)
theorem p50082 : (c2892 a b) = (c9187 a b) := tc_sym (p50075 a b)
theorem p50083 : (c8065 a b) = (c9186 a b) := tc_col a b (p50082 a b) (p40745 a b) (p49671 a b)
theorem p50084 : (c9186 a b) = (c8065 a b) := tc_sym (p50083 a b)
theorem p50085 : (c4878 a b) = (c4943 a b) := tc_sym (p50078 a b)
theorem p50086 : (c4878 a b) * TCGen.eval a b TCGen.A = (c1467 a b) := tc_cong a b (p50085 a b) (p16871 a b) rfl
theorem p50087 : (c1467 a b) * TCGen.eval a b TCGen.a = (c4878 a b) := tc_inv a b (p50086 a b)
theorem p50088 : (c4878 a b) = (c4943 a b) := tc_sym (p50078 a b)
theorem p50089 : (c4833 a b) = (c4944 a b) := tc_col a b (p50088 a b) (p16712 a b) (p16872 a b)
theorem p50090 : (c4944 a b) = (c4833 a b) := tc_sym (p50089 a b)
theorem p50091 : (c4878 a b) = (c4943 a b) := tc_sym (p50078 a b)
theorem p50092 : (c4878 a b) * TCGen.eval a b TCGen.B = (c7883 a b) := tc_cong a b (p50091 a b) (p37727 a b) rfl
theorem p50093 : (c7883 a b) * TCGen.eval a b TCGen.b = (c4878 a b) := tc_inv a b (p50092 a b)
theorem p50094 : (c8065 a b) = (c9186 a b) := tc_sym (p50084 a b)
theorem p50095 : (c8065 a b) * TCGen.eval a b TCGen.A = (c8066 a b) := tc_cong a b (p50094 a b) (p49669 a b) rfl
theorem p50096 : (c8066 a b) * TCGen.eval a b TCGen.a = (c8065 a b) := tc_inv a b (p50095 a b)
theorem p50097 : (c4833 a b) = (c4944 a b) := tc_sym (p50090 a b)
theorem p50098 : (c4834 a b) = (c4808 a b) := tc_col a b (p50097 a b) (p16595 a b) (p16874 a b)
theorem p50099 : (c4808 a b) = (c4834 a b) := tc_sym (p50098 a b)
theorem p50100 : (c4834 a b) = (c4808 a b) := tc_sym (p50099 a b)
theorem p50101 : (c4833 a b) = (c4944 a b) := tc_sym (p50090 a b)
theorem p50102 : (c4832 a b) = (c7841 a b) := tc_col a b (p50101 a b) (p16594 a b) (p37562 a b)
theorem p50103 : (c7841 a b) = (c4832 a b) := tc_sym (p50102 a b)
theorem p50104 : (c4833 a b) = (c4944 a b) := tc_sym (p50090 a b)
theorem p50105 : (c4833 a b) * TCGen.eval a b TCGen.b = (c7888 a b) := tc_cong a b (p50104 a b) (p37741 a b) rfl
theorem p50106 : (c7888 a b) * TCGen.eval a b TCGen.B = (c4833 a b) := tc_inv a b (p50105 a b)
theorem p50107 : (c4808 a b) = (c4834 a b) := tc_sym (p50100 a b)
theorem p50108 : (c4808 a b) * TCGen.eval a b TCGen.A = (c4833 a b) := tc_cong a b (p50107 a b) (p16596 a b) rfl
theorem p50109 : (c4833 a b) * TCGen.eval a b TCGen.a = (c4808 a b) := tc_inv a b (p50108 a b)
theorem p50110 : (c4808 a b) = (c4834 a b) := tc_sym (p50100 a b)
theorem p50111 : (c3171 a b) = (c4835 a b) := tc_col a b (p50110 a b) (p44511 a b) (p16597 a b)
theorem p50112 : (c4835 a b) = (c3171 a b) := tc_sym (p50111 a b)
theorem p50113 : (c4832 a b) = (c7841 a b) := tc_sym (p50103 a b)
theorem p50114 : (c7830 a b) = (c5610 a b) := tc_col a b (p50113 a b) (p37486 a b) (p39555 a b)
theorem p50115 : (c5610 a b) = (c7830 a b) := tc_sym (p50114 a b)
theorem p50116 : (c7830 a b) = (c5610 a b) := tc_sym (p50115 a b)
theorem p50117 : (c4832 a b) = (c7841 a b) := tc_sym (p50103 a b)
theorem p50118 : (c4905 a b) = (c7840 a b) := tc_col a b (p50117 a b) (p16777 a b) (p37560 a b)
theorem p50119 : (c7840 a b) = (c4905 a b) := tc_sym (p50118 a b)
theorem p50120 : (c3171 a b) = (c4835 a b) := tc_sym (p50112 a b)
theorem p50121 : (c3172 a b) = (c4836 a b) := tc_col a b (p50120 a b) (p10331 a b) (p16599 a b)
theorem p50122 : (c4836 a b) = (c3172 a b) := tc_sym (p50121 a b)
theorem p50123 : (c5610 a b) = (c7830 a b) := tc_sym (p50116 a b)
theorem p50124 : (c5610 a b) * TCGen.eval a b TCGen.b = (c6265 a b) := tc_cong a b (p50123 a b) (p37488 a b) rfl
theorem p50125 : (c6265 a b) * TCGen.eval a b TCGen.B = (c5610 a b) := tc_inv a b (p50124 a b)
theorem p50126 : (c5610 a b) = (c7830 a b) := tc_sym (p50116 a b)
theorem p50127 : (c5610 a b) * TCGen.eval a b TCGen.B = (c4832 a b) := tc_cong a b (p50126 a b) (p37487 a b) rfl
theorem p50128 : (c4832 a b) * TCGen.eval a b TCGen.b = (c5610 a b) := tc_inv a b (p50127 a b)
theorem p50129 : (c4905 a b) = (c7840 a b) := tc_sym (p50119 a b)
theorem p50130 : (c4906 a b) = (c7839 a b) := tc_col a b (p50129 a b) (p16779 a b) (p37558 a b)
theorem p50131 : (c7839 a b) = (c4906 a b) := tc_sym (p50130 a b)
theorem p50132 : (c3172 a b) = (c4836 a b) := tc_sym (p50122 a b)
theorem p50133 : (c3172 a b) * TCGen.eval a b TCGen.a = (c3279 a b) := tc_cong a b (p50132 a b) (p44564 a b) rfl
theorem p50134 : (c3279 a b) * TCGen.eval a b TCGen.A = (c3172 a b) := tc_inv a b (p50133 a b)
theorem p50135 : (c3172 a b) = (c4836 a b) := tc_sym (p50122 a b)
theorem p50136 : (c3172 a b) * TCGen.eval a b TCGen.B = (c6719 a b) := tc_cong a b (p50135 a b) (p44567 a b) rfl
theorem p50137 : (c6719 a b) * TCGen.eval a b TCGen.b = (c3172 a b) := tc_inv a b (p50136 a b)
theorem p50138 : (c4906 a b) = (c7839 a b) := tc_sym (p50131 a b)
theorem p50139 : (c4906 a b) * TCGen.eval a b TCGen.A = (c4919 a b) := tc_cong a b (p50138 a b) (p37556 a b) rfl
theorem p50140 : (c4919 a b) * TCGen.eval a b TCGen.a = (c4906 a b) := tc_inv a b (p50139 a b)
theorem p50141 : (c8620 a b) * TCGen.eval a b TCGen.a = (c9225 a b) := rfl
theorem p50142 : (c9225 a b) * TCGen.eval a b TCGen.A = (c8620 a b) := tc_inv a b (p50141 a b)
theorem p50143 : (c9225 a b) * TCGen.eval a b TCGen.a = (c9226 a b) := rfl
theorem p50145 : (c9226 a b) * TCGen.eval a b TCGen.B = (c4107 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c498 a b)) (p1396 a b)) (p1397 a b)) (p13966 a b)) (p41534 a b)) (p46062 a b)) (p46067 a b)) (p50141 a b)) (p50143 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c498 a b)) (p14010 a b)) (p14008 a b)) (p14005 a b)) rfl
theorem p50146 : (c4107 a b) * TCGen.eval a b TCGen.b = (c9226 a b) := tc_inv a b (p50145 a b)
theorem p50147 : (c9062 a b) * TCGen.eval a b TCGen.a = (c9227 a b) := rfl
theorem p50148 : (c9227 a b) * TCGen.eval a b TCGen.A = (c9062 a b) := tc_inv a b (p50147 a b)
theorem p50149 : (c9227 a b) * TCGen.eval a b TCGen.a = (c9228 a b) := rfl
theorem p50150 : (c9228 a b) * TCGen.eval a b TCGen.A = (c9227 a b) := tc_inv a b (p50149 a b)
theorem p50151 : (c9228 a b) * TCGen.eval a b TCGen.a = (c9067 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c498 a b)) (p1396 a b)) (p1397 a b)) (p1680 a b)) (p43552 a b)) (p43554 a b)) (p15736 a b)) (p49687 a b)) (p48397 a b)) (p50147 a b)) (p50149 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c498 a b)) (p14047 a b)) (p48771 a b)) (p50045 a b)) (p42229 a b)) (p48410 a b)) rfl
theorem p50152 : (c9067 a b) * TCGen.eval a b TCGen.A = (c9228 a b) := tc_inv a b (p50151 a b)
theorem p50153 : (c6743 a b) * TCGen.eval a b TCGen.B = (c9229 a b) := rfl
theorem p50154 : (c9229 a b) * TCGen.eval a b TCGen.b = (c6743 a b) := tc_inv a b (p50153 a b)
theorem p50155 : (c9229 a b) * TCGen.eval a b TCGen.a = (c9230 a b) := rfl
theorem p50156 : (c9230 a b) * TCGen.eval a b TCGen.A = (c9229 a b) := tc_inv a b (p50155 a b)
theorem p50157 : (c9230 a b) * TCGen.eval a b TCGen.b = (c9231 a b) := rfl
theorem p50159 : (c9231 a b) * TCGen.eval a b TCGen.a = (c9232 a b) := rfl
theorem p50160 : (c9232 a b) * TCGen.eval a b TCGen.A = (c9231 a b) := tc_inv a b (p50159 a b)
theorem p50161 : (c9232 a b) * TCGen.eval a b TCGen.B = (c9233 a b) := rfl
theorem p50162 : (c9233 a b) * TCGen.eval a b TCGen.b = (c9232 a b) := tc_inv a b (p50161 a b)
theorem p50163 : (c9233 a b) * TCGen.eval a b TCGen.a = (c8397 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c498 a b)) (p1396 a b)) (p13952 a b)) (p13967 a b)) (p43985 a b)) (p2247 a b)) (p2519 a b)) (p27226 a b)) (p50153 a b)) (p50155 a b)) (p50157 a b)) (p50159 a b)) (p50161 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c498 a b)) (p14010 a b)) (p14008 a b)) (p43323 a b)) rfl
theorem p50164 : (c8397 a b) * TCGen.eval a b TCGen.A = (c9233 a b) := tc_inv a b (p50163 a b)
theorem p50165 : (c7303 a b) * TCGen.eval a b TCGen.a = (c9234 a b) := rfl
theorem p50166 : (c9234 a b) * TCGen.eval a b TCGen.A = (c7303 a b) := tc_inv a b (p50165 a b)
theorem p50167 : (c9234 a b) * TCGen.eval a b TCGen.b = (c9235 a b) := rfl
theorem p50168 : (c9235 a b) * TCGen.eval a b TCGen.B = (c9234 a b) := tc_inv a b (p50167 a b)
theorem p50169 : (c9235 a b) * TCGen.eval a b TCGen.A = (c9236 a b) := rfl
theorem p50170 : (c9236 a b) * TCGen.eval a b TCGen.a = (c9235 a b) := tc_inv a b (p50169 a b)
theorem p50171 : (c9236 a b) * TCGen.eval a b TCGen.b = (c9228 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c498 a b)) (p1396 a b)) (p13952 a b)) (p13936 a b)) (p44012 a b)) (p19909 a b)) (p10726 a b)) (p10724 a b)) (p31791 a b)) (p50165 a b)) (p50167 a b)) (p50169 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c498 a b)) (p14047 a b)) (p14049 a b)) (p48410 a b)) (p50152 a b)) rfl
theorem p50172 : (c9228 a b) * TCGen.eval a b TCGen.B = (c9236 a b) := tc_inv a b (p50171 a b)
theorem p50173 : (c8055 a b) * TCGen.eval a b TCGen.a = (c9237 a b) := rfl
theorem p50174 : (c9237 a b) * TCGen.eval a b TCGen.A = (c8055 a b) := tc_inv a b (p50173 a b)
theorem p50175 : (c9237 a b) * TCGen.eval a b TCGen.b = (c4076 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c498 a b)) (p1396 a b)) (p13952 a b)) (p13936 a b)) (p40195 a b)) (p50173 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c498 a b)) (p14010 a b)) (p14037 a b)) (p48582 a b)) (p7939 a b)) (p7941 a b)) (p7943 a b)) (p10563 a b)) (p43671 a b)) (p10275 a b)) (p43697 a b)) rfl
theorem p50177 : (c8491 a b) * TCGen.eval a b TCGen.B = (c9238 a b) := rfl
theorem p50178 : (c9238 a b) * TCGen.eval a b TCGen.b = (c8491 a b) := tc_inv a b (p50177 a b)
theorem p50179 : (c9238 a b) * TCGen.eval a b TCGen.B = (c9130 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c498 a b)) (p1396 a b)) (p1394 a b)) (p8306 a b)) (p8364 a b)) (p13967 a b)) (p43985 a b)) (p43969 a b)) (p13972 a b)) (p44003 a b)) (p50177 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c498 a b)) (p14010 a b)) (p48576 a b)) (p48566 a b)) (p48771 a b)) (p49202 a b)) rfl
theorem p50180 : (c9130 a b) * TCGen.eval a b TCGen.b = (c9238 a b) := tc_inv a b (p50179 a b)
theorem p50181 : (c9226 a b) * TCGen.eval a b TCGen.a = (c9239 a b) := rfl
theorem p50182 : (c9239 a b) * TCGen.eval a b TCGen.A = (c9226 a b) := tc_inv a b (p50181 a b)
theorem p50183 : (c9239 a b) * TCGen.eval a b TCGen.a = (c8620 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p1680 a b)) (p20899 a b)) (p14010 a b)) (p14037 a b)) (p43524 a b)) (p50146 a b)) (p50181 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p13966 a b)) (p15622 a b)) (p15597 a b)) (p46067 a b)) rfl
theorem p50184 : (c8620 a b) * TCGen.eval a b TCGen.A = (c9239 a b) := tc_inv a b (p50183 a b)
theorem p50185 : (c9211 a b) * TCGen.eval a b TCGen.A = (c9017 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p1680 a b)) (p43552 a b)) (p49684 a b)) (p49683 a b)) (p49998 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p1680 a b)) (p1678 a b)) (p1676 a b)) (p1675 a b)) (p49111 a b)) (p47978 a b)) rfl
theorem p50186 : (c9211 a b) = (c9018 a b) := tc_col_i a b (p50185 a b) (p47977 a b) rfl
theorem p50187 : (c9018 a b) = (c9211 a b) := tc_sym (p50186 a b)
theorem p50188 : (c9211 a b) = (c9018 a b) := tc_sym (p50187 a b)
theorem p50189 : (c9018 a b) = (c9211 a b) := tc_sym (p50188 a b)
theorem p50190 : (c9218 a b) = (c9212 a b) := tc_col a b (p50189 a b) (p50014 a b) (p50000 a b)
theorem p50191 : (c9212 a b) = (c9218 a b) := tc_sym (p50190 a b)
theorem p50192 : (c9218 a b) = (c9212 a b) := tc_sym (p50191 a b)
theorem p50193 : (c9018 a b) = (c9211 a b) := tc_sym (p50188 a b)
theorem p50194 : (c9018 a b) * TCGen.eval a b TCGen.B = (c8444 a b) := tc_cong a b (p50193 a b) (p49999 a b) rfl
theorem p50195 : (c8444 a b) * TCGen.eval a b TCGen.b = (c9018 a b) := tc_inv a b (p50194 a b)
theorem p50196 : (c9212 a b) = (c9218 a b) := tc_sym (p50192 a b)
theorem p50197 : (c9213 a b) = (c9219 a b) := tc_col a b (p50196 a b) (p50002 a b) (p50016 a b)
theorem p50198 : (c9219 a b) = (c9213 a b) := tc_sym (p50197 a b)
theorem p50199 : (c9212 a b) = (c9218 a b) := tc_sym (p50192 a b)
theorem p50200 : (c9212 a b) * TCGen.eval a b TCGen.A = (c9018 a b) := tc_cong a b (p50199 a b) (p50015 a b) rfl
theorem p50201 : (c9018 a b) * TCGen.eval a b TCGen.a = (c9212 a b) := tc_inv a b (p50200 a b)
theorem p50202 : (c9213 a b) = (c9219 a b) := tc_sym (p50198 a b)
theorem p50203 : (c9213 a b) * TCGen.eval a b TCGen.B = (c9220 a b) := tc_cong a b (p50202 a b) (p50018 a b) rfl
theorem p50205 : (c9212 a b) * TCGen.eval a b TCGen.b = (c8100 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p1680 a b)) (p43552 a b)) (p50195 a b)) (p50201 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p13966 a b)) (p8372 a b)) (p18061 a b)) (p18066 a b)) (p40230 a b)) (p9288 a b)) (p40994 a b)) rfl
theorem p50206 : (c9212 a b) = (c8350 a b) := tc_col_i a b (p50205 a b) (p45864 a b) rfl
theorem p50207 : (c8350 a b) = (c9212 a b) := tc_sym (p50206 a b)
theorem p50208 : (c9212 a b) = (c8350 a b) := tc_sym (p50207 a b)
theorem p50209 : (c8350 a b) = (c9212 a b) := tc_sym (p50208 a b)
theorem p50210 : (c6497 a b) = (c9213 a b) := tc_col a b (p50209 a b) (p42881 a b) (p50002 a b)
theorem p50211 : (c9213 a b) = (c6497 a b) := tc_sym (p50210 a b)
theorem p50212 : (c8350 a b) = (c9212 a b) := tc_sym (p50208 a b)
theorem p50213 : (c8350 a b) * TCGen.eval a b TCGen.A = (c9018 a b) := tc_cong a b (p50212 a b) (p50200 a b) rfl
theorem p50214 : (c9018 a b) * TCGen.eval a b TCGen.a = (c8350 a b) := tc_inv a b (p50213 a b)
theorem p50215 : (c6497 a b) = (c9213 a b) := tc_sym (p50211 a b)
theorem p50216 : (c6497 a b) * TCGen.eval a b TCGen.b = (c9214 a b) := tc_cong a b (p50215 a b) (p50004 a b) rfl
theorem p50217 : (c9214 a b) * TCGen.eval a b TCGen.B = (c6497 a b) := tc_inv a b (p50216 a b)
theorem p50218 : (c6497 a b) = (c9213 a b) := tc_sym (p50211 a b)
theorem p50219 : (c6496 a b) = (c9220 a b) := tc_col a b (p50218 a b) (p26108 a b) (p50203 a b)
theorem p50220 : (c9220 a b) = (c6496 a b) := tc_sym (p50219 a b)
theorem p50221 : (c6496 a b) = (c9220 a b) := tc_sym (p50220 a b)
theorem p50222 : (c6496 a b) * TCGen.eval a b TCGen.B = (c9221 a b) := tc_cong a b (p50221 a b) (p50020 a b) rfl
theorem p50223 : (c9221 a b) * TCGen.eval a b TCGen.b = (c6496 a b) := tc_inv a b (p50222 a b)
theorem p50224 : (c8350 a b) * TCGen.eval a b TCGen.B = (c2820 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p1680 a b)) (p1678 a b)) (p49111 a b)) (p50214 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p1412 a b)) (p1273 a b)) (p18061 a b)) (p10353 a b)) (p9286 a b)) (p9288 a b)) (p9290 a b)) rfl
theorem p50225 : (c8350 a b) = (c9015 a b) := tc_col_i a b (p50224 a b) (p47971 a b) rfl
theorem p50226 : (c9015 a b) = (c8350 a b) := tc_sym (p50225 a b)
theorem p50227 : (c8350 a b) = (c9015 a b) := tc_sym (p50226 a b)
theorem p50228 : (c6497 a b) = (c9016 a b) := tc_col a b (p50227 a b) (p42881 a b) (p47973 a b)
theorem p50229 : (c9016 a b) = (c6497 a b) := tc_sym (p50228 a b)
theorem p50230 : (c8350 a b) = (c9015 a b) := tc_sym (p50226 a b)
theorem p50231 : (c8350 a b) * TCGen.eval a b TCGen.B = (c2820 a b) := tc_cong a b (p50230 a b) (p47972 a b) rfl
theorem p50232 : (c2820 a b) * TCGen.eval a b TCGen.b = (c8350 a b) := tc_inv a b (p50231 a b)
theorem p50233 : (c6497 a b) = (c9016 a b) := tc_sym (p50229 a b)
theorem p50234 : (c6498 a b) = (c9017 a b) := tc_col a b (p50233 a b) (p26109 a b) (p47975 a b)
theorem p50235 : (c9017 a b) = (c6498 a b) := tc_sym (p50234 a b)
theorem p50236 : (c6498 a b) = (c9017 a b) := tc_sym (p50235 a b)
theorem p50237 : (c6498 a b) * TCGen.eval a b TCGen.a = (c9018 a b) := tc_cong a b (p50236 a b) (p47977 a b) rfl
theorem p50238 : (c9018 a b) * TCGen.eval a b TCGen.A = (c6498 a b) := tc_inv a b (p50237 a b)
theorem p50239 : (c6498 a b) = (c9017 a b) := tc_sym (p50235 a b)
theorem p50240 : (c5020 a b) = (c9031 a b) := tc_col a b (p50239 a b) (p40788 a b) (p49131 a b)
theorem p50241 : (c9031 a b) = (c5020 a b) := tc_sym (p50240 a b)
theorem p50242 : (c5020 a b) = (c9031 a b) := tc_sym (p50241 a b)
theorem p50243 : (c3778 a b) = (c9030 a b) := tc_col a b (p50242 a b) (p40784 a b) (p48096 a b)
theorem p50244 : (c9030 a b) = (c3778 a b) := tc_sym (p50243 a b)
theorem p50245 : (c3778 a b) = (c9030 a b) := tc_sym (p50244 a b)
theorem p50246 : (c3779 a b) = (c9029 a b) := tc_col a b (p50245 a b) (p12479 a b) (p48094 a b)
theorem p50247 : (c9029 a b) = (c3779 a b) := tc_sym (p50246 a b)
theorem p50248 : (c3779 a b) = (c9029 a b) := tc_sym (p50247 a b)
theorem p50249 : (c7405 a b) = (c9028 a b) := tc_col a b (p50248 a b) (p40062 a b) (p48092 a b)
theorem p50250 : (c9028 a b) = (c7405 a b) := tc_sym (p50249 a b)
theorem p50251 : (c7405 a b) = (c9028 a b) := tc_sym (p50250 a b)
theorem p50252 : (c7405 a b) * TCGen.eval a b TCGen.B = (c9027 a b) := tc_cong a b (p50251 a b) (p48090 a b) rfl
theorem p50253 : (c9027 a b) * TCGen.eval a b TCGen.b = (c7405 a b) := tc_inv a b (p50252 a b)
theorem p50254 : (c7344 a b) * TCGen.eval a b TCGen.a = (c1241 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p1680 a b)) (p20899 a b)) (p14010 a b)) (p48576 a b)) (p32178 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p13966 a b)) (p8372 a b)) (p18061 a b)) (p18550 a b)) (p5493 a b)) (p4997 a b)) (p4993 a b)) (p30066 a b)) (p4998 a b)) (p11605 a b)) rfl
theorem p50255 : (c7344 a b) = (c1240 a b) := tc_col_i a b (p50254 a b) (p3715 a b) rfl
theorem p50256 : (c1240 a b) = (c7344 a b) := tc_sym (p50255 a b)
theorem p50257 : (c7344 a b) = (c1240 a b) := tc_sym (p50256 a b)
theorem p50258 : (c1240 a b) = (c7344 a b) := tc_sym (p50257 a b)
theorem p50259 : (c7321 a b) = (c7343 a b) := tc_col a b (p50258 a b) (p31907 a b) (p32179 a b)
theorem p50260 : (c7343 a b) = (c7321 a b) := tc_sym (p50259 a b)
theorem p50261 : (c1240 a b) = (c7344 a b) := tc_sym (p50257 a b)
theorem p50262 : (c7308 a b) = (c7345 a b) := tc_col a b (p50261 a b) (p31910 a b) (p32180 a b)
theorem p50263 : (c7345 a b) = (c7308 a b) := tc_sym (p50262 a b)
theorem p50264 : (c7321 a b) = (c7343 a b) := tc_sym (p50260 a b)
theorem p50265 : (c7321 a b) * TCGen.eval a b TCGen.A = (c3973 a b) := tc_cong a b (p50264 a b) (p32177 a b) rfl
theorem p50266 : (c3973 a b) * TCGen.eval a b TCGen.a = (c7321 a b) := tc_inv a b (p50265 a b)
theorem p50267 : (c7321 a b) = (c7343 a b) := tc_sym (p50260 a b)
theorem p50268 : (c7321 a b) * TCGen.eval a b TCGen.b = (c4124 a b) := tc_cong a b (p50267 a b) (p48566 a b) rfl
theorem p50269 : (c4124 a b) * TCGen.eval a b TCGen.B = (c7321 a b) := tc_inv a b (p50268 a b)
theorem p50270 : (c7321 a b) = (c7343 a b) := tc_sym (p50260 a b)
theorem p50271 : (c7321 a b) * TCGen.eval a b TCGen.B = (c4108 a b) := tc_cong a b (p50270 a b) (p48577 a b) rfl
theorem p50272 : (c4108 a b) * TCGen.eval a b TCGen.b = (c7321 a b) := tc_inv a b (p50271 a b)
theorem p50273 : (c7308 a b) = (c7345 a b) := tc_sym (p50263 a b)
theorem p50274 : (c7309 a b) = (c7333 a b) := tc_col a b (p50273 a b) (p31841 a b) (p32182 a b)
theorem p50275 : (c7333 a b) = (c7309 a b) := tc_sym (p50274 a b)
theorem p50276 : (c7309 a b) = (c7333 a b) := tc_sym (p50275 a b)
theorem p50277 : (c7309 a b) * TCGen.eval a b TCGen.a = (c7319 a b) := tc_cong a b (p50276 a b) (p32130 a b) rfl
theorem p50278 : (c7319 a b) * TCGen.eval a b TCGen.A = (c7309 a b) := tc_inv a b (p50277 a b)
theorem p50279 : (c7309 a b) = (c7333 a b) := tc_sym (p50275 a b)
theorem p50280 : (c7310 a b) = (c7363 a b) := tc_col a b (p50279 a b) (p31843 a b) (p32233 a b)
theorem p50281 : (c7363 a b) = (c7310 a b) := tc_sym (p50280 a b)
theorem p50282 : (c7310 a b) = (c7363 a b) := tc_sym (p50281 a b)
theorem p50283 : (c7310 a b) * TCGen.eval a b TCGen.A = (c1756 a b) := tc_cong a b (p50282 a b) (p32231 a b) rfl
theorem p50284 : (c1756 a b) * TCGen.eval a b TCGen.a = (c7310 a b) := tc_inv a b (p50283 a b)
theorem p50285 : (c4603 a b) * TCGen.eval a b TCGen.B = (c9240 a b) := rfl
theorem p50286 : (c9240 a b) * TCGen.eval a b TCGen.b = (c4603 a b) := tc_inv a b (p50285 a b)
theorem p50287 : (c9240 a b) * TCGen.eval a b TCGen.a = (c9241 a b) := rfl
theorem p50288 : (c9241 a b) * TCGen.eval a b TCGen.A = (c9240 a b) := tc_inv a b (p50287 a b)
theorem p50289 : (c9241 a b) * TCGen.eval a b TCGen.b = (c7971 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p1680 a b)) (p43552 a b)) (p43554 a b)) (p50285 a b)) (p50287 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p1412 a b)) (p1408 a b)) (p20860 a b)) (p20856 a b)) (p18293 a b)) (p18282 a b)) (p18290 a b)) (p21814 a b)) (p2005 a b)) (p39679 a b)) rfl
theorem p50290 : (c7971 a b) * TCGen.eval a b TCGen.B = (c9241 a b) := tc_inv a b (p50289 a b)
theorem p50291 : (c9227 a b) * TCGen.eval a b TCGen.b = (c9242 a b) := rfl
theorem p50292 : (c9242 a b) * TCGen.eval a b TCGen.B = (c9227 a b) := tc_inv a b (p50291 a b)
theorem p50293 : (c9242 a b) * TCGen.eval a b TCGen.A = (c9243 a b) := rfl
theorem p50294 : (c9243 a b) * TCGen.eval a b TCGen.a = (c9242 a b) := tc_inv a b (p50293 a b)
theorem p50295 : (c9243 a b) * TCGen.eval a b TCGen.b = (c9244 a b) := rfl
theorem p50296 : (c9244 a b) * TCGen.eval a b TCGen.B = (c9243 a b) := tc_inv a b (p50295 a b)
theorem p50297 : (c9244 a b) * TCGen.eval a b TCGen.a = (c9245 a b) := rfl
theorem p50298 : (c9245 a b) * TCGen.eval a b TCGen.A = (c9244 a b) := tc_inv a b (p50297 a b)
theorem p50299 : (c9245 a b) * TCGen.eval a b TCGen.b = (c7180 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p1680 a b)) (p43552 a b)) (p49684 a b)) (p48397 a b)) (p50147 a b)) (p50291 a b)) (p50293 a b)) (p50295 a b)) (p50297 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p13966 a b)) (p41534 a b)) (p10654 a b)) (p10652 a b)) (p8150 a b)) (p36646 a b)) rfl
theorem p50300 : (c7180 a b) * TCGen.eval a b TCGen.B = (c9245 a b) := tc_inv a b (p50299 a b)
theorem p50301 : (c9043 a b) * TCGen.eval a b TCGen.b = (c1574 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p1680 a b)) (p43552 a b)) (p50195 a b)) (p49110 a b)) (p48930 a b)) (p49060 a b)) (p48237 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p13966 a b)) (p8372 a b)) (p1272 a b)) (p1408 a b)) (p20860 a b)) (p21791 a b)) (p21793 a b)) (p4791 a b)) rfl
theorem p50302 : (c9043 a b) = (c5145 a b) := tc_col_i a b (p50301 a b) (p20884 a b) rfl
theorem p50303 : (c5145 a b) = (c9043 a b) := tc_sym (p50302 a b)
theorem p50304 : (c9043 a b) = (c5145 a b) := tc_sym (p50303 a b)
theorem p50305 : (c5145 a b) = (c9043 a b) := tc_sym (p50304 a b)
theorem p50306 : (c5144 a b) = (c9042 a b) := tc_col a b (p50305 a b) (p18143 a b) (p48235 a b)
theorem p50307 : (c9042 a b) = (c5144 a b) := tc_sym (p50306 a b)
theorem p50308 : (c5145 a b) = (c9043 a b) := tc_sym (p50304 a b)
theorem p50309 : (c5145 a b) * TCGen.eval a b TCGen.B = (c9044 a b) := tc_cong a b (p50308 a b) (p48236 a b) rfl
theorem p50310 : (c9044 a b) * TCGen.eval a b TCGen.b = (c5145 a b) := tc_inv a b (p50309 a b)
theorem p50311 : (c5144 a b) = (c9042 a b) := tc_sym (p50307 a b)
theorem p50312 : (c8677 a b) = (c6986 a b) := tc_col a b (p50311 a b) (p45542 a b) (p48233 a b)
theorem p50313 : (c6986 a b) = (c8677 a b) := tc_sym (p50312 a b)
theorem p50314 : (c8677 a b) = (c6986 a b) := tc_sym (p50313 a b)
theorem p50315 : (c6986 a b) = (c8677 a b) := tc_sym (p50314 a b)
theorem p50316 : (c6986 a b) * TCGen.eval a b TCGen.a = (c5144 a b) := tc_cong a b (p50315 a b) (p45541 a b) rfl
theorem p50317 : (c5144 a b) * TCGen.eval a b TCGen.A = (c6986 a b) := tc_inv a b (p50316 a b)
theorem p50318 : (c6986 a b) = (c8677 a b) := tc_sym (p50314 a b)
theorem p50319 : (c6985 a b) = (c6221 a b) := tc_col a b (p50318 a b) (p27926 a b) (p49032 a b)
theorem p50320 : (c6221 a b) = (c6985 a b) := tc_sym (p50319 a b)
theorem p50321 : (c6985 a b) = (c6221 a b) := tc_sym (p50320 a b)
theorem p50322 : (c6221 a b) = (c6985 a b) := tc_sym (p50321 a b)
theorem p50323 : (c3792 a b) = (c6351 a b) := tc_col a b (p50322 a b) (p49019 a b) (p49026 a b)
theorem p50324 : (c6351 a b) = (c3792 a b) := tc_sym (p50323 a b)
theorem p50325 : (c6221 a b) = (c6985 a b) := tc_sym (p50321 a b)
theorem p50326 : (c6222 a b) = (c6984 a b) := tc_col a b (p50325 a b) (p24692 a b) (p27924 a b)
theorem p50327 : (c6984 a b) = (c6222 a b) := tc_sym (p50326 a b)
theorem p50328 : (c6221 a b) = (c6985 a b) := tc_sym (p50321 a b)
theorem p50329 : (c6221 a b) * TCGen.eval a b TCGen.b = (c6986 a b) := tc_cong a b (p50328 a b) (p27925 a b) rfl
theorem p50330 : (c6986 a b) * TCGen.eval a b TCGen.B = (c6221 a b) := tc_inv a b (p50329 a b)
theorem p50331 : (c3792 a b) = (c6351 a b) := tc_sym (p50324 a b)
theorem p50332 : (c3793 a b) = (c6350 a b) := tc_col a b (p50331 a b) (p12511 a b) (p25140 a b)
theorem p50333 : (c6350 a b) = (c3793 a b) := tc_sym (p50332 a b)
theorem p50334 : (c3792 a b) = (c6351 a b) := tc_sym (p50324 a b)
theorem p50335 : (c4961 a b) = (c5257 a b) := tc_col a b (p50334 a b) (p45529 a b) (p44728 a b)
theorem p50336 : (c5257 a b) = (c4961 a b) := tc_sym (p50335 a b)
theorem p50337 : (c6222 a b) = (c6984 a b) := tc_sym (p50327 a b)
theorem p50338 : (c6992 a b) = (c6983 a b) := tc_col a b (p50337 a b) (p28059 a b) (p27922 a b)
theorem p50339 : (c6983 a b) = (c6992 a b) := tc_sym (p50338 a b)
theorem p50340 : (c6992 a b) = (c6983 a b) := tc_sym (p50339 a b)
theorem p50341 : (c6222 a b) = (c6984 a b) := tc_sym (p50327 a b)
theorem p50342 : (c6222 a b) * TCGen.eval a b TCGen.B = (c5315 a b) := tc_cong a b (p50341 a b) (p43720 a b) rfl
theorem p50343 : (c5315 a b) * TCGen.eval a b TCGen.b = (c6222 a b) := tc_inv a b (p50342 a b)
theorem p50344 : (c3793 a b) = (c6350 a b) := tc_sym (p50333 a b)
theorem p50345 : (c3793 a b) * TCGen.eval a b TCGen.B = (c2539 a b) := tc_cong a b (p50344 a b) (p38284 a b) rfl
theorem p50346 : (c2539 a b) * TCGen.eval a b TCGen.b = (c3793 a b) := tc_inv a b (p50345 a b)
theorem p50347 : (c4961 a b) = (c5257 a b) := tc_sym (p50336 a b)
theorem p50348 : (c4962 a b) = (c5258 a b) := tc_col a b (p50347 a b) (p16966 a b) (p19742 a b)
theorem p50349 : (c5258 a b) = (c4962 a b) := tc_sym (p50348 a b)
theorem p50350 : (c4961 a b) = (c5257 a b) := tc_sym (p50336 a b)
theorem p50351 : (c4961 a b) * TCGen.eval a b TCGen.b = (c5256 a b) := tc_cong a b (p50350 a b) (p19741 a b) rfl
theorem p50352 : (c5256 a b) * TCGen.eval a b TCGen.B = (c4961 a b) := tc_inv a b (p50351 a b)
theorem p50353 : (c6983 a b) = (c6992 a b) := tc_sym (p50340 a b)
theorem p50354 : (c6983 a b) * TCGen.eval a b TCGen.a = (c6222 a b) := tc_cong a b (p50353 a b) (p28060 a b) rfl
theorem p50359 : (c4962 a b) = (c5258 a b) := tc_sym (p50349 a b)
theorem p50360 : (c4962 a b) * TCGen.eval a b TCGen.b = (c5259 a b) := tc_cong a b (p50359 a b) (p19744 a b) rfl
theorem p50361 : (c5259 a b) * TCGen.eval a b TCGen.B = (c4962 a b) := tc_inv a b (p50360 a b)
theorem p50362 : (c9240 a b) * TCGen.eval a b TCGen.B = (c4586 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p1680 a b)) (p1678 a b)) (p49111 a b)) (p50194 a b)) (p43554 a b)) (p50285 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c499 a b)) (p1412 a b)) (p1273 a b)) (p8373 a b)) (p15622 a b)) (p15606 a b)) (p15395 a b)) (p15393 a b)) (p15389 a b)) (p15695 a b)) rfl
theorem p50363 : (c4586 a b) * TCGen.eval a b TCGen.b = (c9240 a b) := tc_inv a b (p50362 a b)
theorem p50364 : (c4532 a b) * TCGen.eval a b TCGen.b = (c9246 a b) := rfl
theorem p50365 : (c9246 a b) * TCGen.eval a b TCGen.B = (c4532 a b) := tc_inv a b (p50364 a b)
theorem p50366 : (c9246 a b) * TCGen.eval a b TCGen.b = (c8040 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c501 a b)) (p1409 a b)) (p1273 a b)) (p8373 a b)) (p41534 a b)) (p41544 a b)) (p15638 a b)) (p15449 a b)) (p50364 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c501 a b)) (p20860 a b)) (p21791 a b)) (p40093 a b)) rfl
theorem p50367 : (c8040 a b) * TCGen.eval a b TCGen.B = (c9246 a b) := tc_inv a b (p50366 a b)
theorem p50368 : (c8087 a b) * TCGen.eval a b TCGen.a = (c8085 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c501 a b)) (p1409 a b)) (p1274 a b)) (p1331 a b)) (p1471 a b)) (p3466 a b)) (p50054 a b)) (p36319 a b)) (p2381 a b)) (p40874 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c501 a b)) (p20860 a b)) (p20856 a b)) (p7981 a b)) (p7629 a b)) (p21917 a b)) (p40866 a b)) rfl
theorem p50369 : (c8085 a b) * TCGen.eval a b TCGen.A = (c8087 a b) := tc_inv a b (p50368 a b)
theorem p50370 : (c1856 a b) * TCGen.eval a b TCGen.a = (c9247 a b) := rfl
theorem p50371 : (c9247 a b) * TCGen.eval a b TCGen.A = (c1856 a b) := tc_inv a b (p50370 a b)
theorem p50372 : (c9247 a b) * TCGen.eval a b TCGen.b = (c9248 a b) := rfl
theorem p50373 : (c9248 a b) * TCGen.eval a b TCGen.B = (c9247 a b) := tc_inv a b (p50372 a b)
theorem p50374 : (c9248 a b) * TCGen.eval a b TCGen.A = (c9249 a b) := rfl
theorem p50375 : (c9249 a b) * TCGen.eval a b TCGen.a = (c9248 a b) := tc_inv a b (p50374 a b)
theorem p50376 : (c9249 a b) * TCGen.eval a b TCGen.b = (c8085 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c501 a b)) (p1409 a b)) (p1273 a b)) (p18061 a b)) (p10353 a b)) (p18027 a b)) (p5701 a b)) (p5742 a b)) (p5766 a b)) (p50370 a b)) (p50372 a b)) (p50374 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c501 a b)) (p20860 a b)) (p7626 a b)) (p21917 a b)) (p40866 a b)) rfl
theorem p50377 : (c8085 a b) * TCGen.eval a b TCGen.B = (c9249 a b) := tc_inv a b (p50376 a b)
theorem p50378 : (c8952 a b) * TCGen.eval a b TCGen.a = (c2471 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c502 a b)) (p1414 a b)) (p1345 a b)) (p8352 a b)) (p22423 a b)) (p44427 a b)) (p47707 a b)) (p47705 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c502 a b)) (p12020 a b)) (p12016 a b)) (p3478 a b)) (p8110 a b)) rfl
theorem p50379 : (c8952 a b) = (c9091 a b) := tc_col_i a b (p50378 a b) (p48857 a b) rfl
theorem p50380 : (c9091 a b) = (c8952 a b) := tc_sym (p50379 a b)
theorem p50381 : (c8952 a b) = (c9091 a b) := tc_sym (p50380 a b)
theorem p50382 : (c8952 a b) * TCGen.eval a b TCGen.a = (c2471 a b) := tc_cong a b (p50381 a b) (p48856 a b) rfl
theorem p50383 : (c2471 a b) * TCGen.eval a b TCGen.A = (c8952 a b) := tc_inv a b (p50382 a b)
theorem p50384 : (c8952 a b) = (c9091 a b) := tc_sym (p50380 a b)
theorem p50385 : (c8952 a b) * TCGen.eval a b TCGen.b = (c9090 a b) := tc_cong a b (p50384 a b) (p48855 a b) rfl
theorem p50386 : (c9090 a b) * TCGen.eval a b TCGen.B = (c8952 a b) := tc_inv a b (p50385 a b)
theorem p50387 : (c8537 a b) * TCGen.eval a b TCGen.a = (c8499 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c502 a b)) (p1414 a b)) (p1345 a b)) (p1415 a b)) (p1419 a b)) (p1439 a b)) (p44546 a b)) (p44542 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c502 a b)) (p7591 a b)) (p7589 a b)) (p12470 a b)) (p44068 a b)) rfl
theorem p50388 : (c8537 a b) = (c8500 a b) := tc_col_i a b (p50387 a b) (p44070 a b) rfl
theorem p50389 : (c8500 a b) = (c8537 a b) := tc_sym (p50388 a b)
theorem p50390 : (c8537 a b) = (c8500 a b) := tc_sym (p50389 a b)
theorem p50391 : (c8500 a b) = (c8537 a b) := tc_sym (p50390 a b)
theorem p50392 : (c8500 a b) * TCGen.eval a b TCGen.A = (c3281 a b) := tc_cong a b (p50391 a b) (p44543 a b) rfl
theorem p50393 : (c3281 a b) * TCGen.eval a b TCGen.a = (c8500 a b) := tc_inv a b (p50392 a b)
theorem p50394 : (c8500 a b) = (c8537 a b) := tc_sym (p50390 a b)
theorem p50395 : (c8501 a b) = (c8538 a b) := tc_col a b (p50394 a b) (p44072 a b) (p44467 a b)
theorem p50396 : (c8538 a b) = (c8501 a b) := tc_sym (p50395 a b)
theorem p50397 : (c8501 a b) = (c8538 a b) := tc_sym (p50396 a b)
theorem p50398 : (c8502 a b) = (c8539 a b) := tc_col a b (p50397 a b) (p44074 a b) (p44469 a b)
theorem p50399 : (c8539 a b) = (c8502 a b) := tc_sym (p50398 a b)
theorem p50400 : (c8502 a b) = (c8539 a b) := tc_sym (p50399 a b)
theorem p50401 : (c8502 a b) * TCGen.eval a b TCGen.B = (c7989 a b) := tc_cong a b (p50400 a b) (p44471 a b) rfl
theorem p50402 : (c7989 a b) * TCGen.eval a b TCGen.b = (c8502 a b) := tc_inv a b (p50401 a b)
theorem p50403 : (c5466 a b) * TCGen.eval a b TCGen.b = (c9250 a b) := rfl
theorem p50404 : (c9250 a b) * TCGen.eval a b TCGen.B = (c5466 a b) := tc_inv a b (p50403 a b)
theorem p50411 : (c5465 a b) * TCGen.eval a b TCGen.B = (c9253 a b) := rfl
theorem p50413 : (c9253 a b) * TCGen.eval a b TCGen.a = (c9254 a b) := rfl
theorem p50415 : (c9254 a b) * TCGen.eval a b TCGen.a = (c9137 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c502 a b)) (p1414 a b)) (p1345 a b)) (p1415 a b)) (p12715 a b)) (p12737 a b)) (p47616 a b)) (p21199 a b)) (p50411 a b)) (p50413 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c502 a b)) (p7591 a b)) (p8253 a b)) (p13974 a b)) (p43955 a b)) (p49359 a b)) (p49361 a b)) rfl
theorem p50417 : (c4891 a b) * TCGen.eval a b TCGen.b = (c9141 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c503 a b)) (p1419 a b)) (p1439 a b)) (p1441 a b)) (p37404 a b)) (p5999 a b)) (p38955 a b)) (p16699 a b)) (p38981 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c503 a b)) (p12715 a b)) (p12699 a b)) (p49372 a b)) rfl
theorem p50418 : (c4891 a b) = (c9140 a b) := tc_col_i a b (p50417 a b) (p49370 a b) rfl
theorem p50419 : (c9140 a b) = (c4891 a b) := tc_sym (p50418 a b)
theorem p50420 : (c4891 a b) = (c9140 a b) := tc_sym (p50419 a b)
theorem p50421 : (c4891 a b) * TCGen.eval a b TCGen.b = (c9141 a b) := tc_cong a b (p50420 a b) (p49369 a b) rfl
theorem p50422 : (c9141 a b) * TCGen.eval a b TCGen.B = (c4891 a b) := tc_inv a b (p50421 a b)
theorem p50423 : (c4891 a b) = (c9140 a b) := tc_sym (p50419 a b)
theorem p50424 : (c4891 a b) * TCGen.eval a b TCGen.B = (c9139 a b) := tc_cong a b (p50423 a b) (p49368 a b) rfl
theorem p50425 : (c9139 a b) * TCGen.eval a b TCGen.b = (c4891 a b) := tc_inv a b (p50424 a b)
theorem p50426 : (c8547 a b) * TCGen.eval a b TCGen.b = (c9255 a b) := rfl
theorem p50427 : (c9255 a b) * TCGen.eval a b TCGen.B = (c8547 a b) := tc_inv a b (p50426 a b)
theorem p50428 : (c9255 a b) * TCGen.eval a b TCGen.a = (c9256 a b) := rfl
theorem p50429 : (c9256 a b) * TCGen.eval a b TCGen.A = (c9255 a b) := tc_inv a b (p50428 a b)
theorem p50430 : (c9256 a b) * TCGen.eval a b TCGen.a = (c9257 a b) := rfl
theorem p50431 : (c9257 a b) * TCGen.eval a b TCGen.A = (c9256 a b) := tc_inv a b (p50430 a b)
theorem p50432 : (c9257 a b) * TCGen.eval a b TCGen.a = (c9258 a b) := rfl
theorem p50433 : (c9258 a b) * TCGen.eval a b TCGen.A = (c9257 a b) := tc_inv a b (p50432 a b)
theorem p50434 : (c9258 a b) * TCGen.eval a b TCGen.b = (c9259 a b) := rfl
theorem p50435 : (c9259 a b) * TCGen.eval a b TCGen.B = (c9258 a b) := tc_inv a b (p50434 a b)
theorem p50436 : (c9259 a b) * TCGen.eval a b TCGen.a = (c9141 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c503 a b)) (p1419 a b)) (p1439 a b)) (p15901 a b)) (p12690 a b)) (p12688 a b)) (p36120 a b)) (p44528 a b)) (p50426 a b)) (p50428 a b)) (p50430 a b)) (p50432 a b)) (p50434 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c503 a b)) (p12715 a b)) (p12699 a b)) (p49372 a b)) rfl
theorem p50437 : (c9141 a b) * TCGen.eval a b TCGen.A = (c9259 a b) := tc_inv a b (p50436 a b)
theorem p50438 : (c2209 a b) * TCGen.eval a b TCGen.a = (c9260 a b) := rfl
theorem p50439 : (c9260 a b) * TCGen.eval a b TCGen.A = (c2209 a b) := tc_inv a b (p50438 a b)
theorem p50440 : (c9260 a b) * TCGen.eval a b TCGen.b = (c4086 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c503 a b)) (p1419 a b)) (p1439 a b)) (p1441 a b)) (p44558 a b)) (p44551 a b)) (p10331 a b)) (p36975 a b)) (p6960 a b)) (p6962 a b)) (p50438 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c503 a b)) (p12715 a b)) (p8355 a b)) (p22431 a b)) (p22444 a b)) (p44452 a b)) rfl
theorem p50441 : (c4086 a b) * TCGen.eval a b TCGen.B = (c9260 a b) := tc_inv a b (p50440 a b)
theorem p50442 : (c8500 a b) * TCGen.eval a b TCGen.B = (c8518 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c503 a b)) (p1419 a b)) (p1439 a b)) (p44546 a b)) (p10647 a b)) (p10648 a b)) (p50393 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c503 a b)) (p1419 a b)) (p12733 a b)) (p15687 a b)) (p15685 a b)) (p15684 a b)) (p40857 a b)) (p44190 a b)) (p48965 a b)) (p48964 a b)) rfl
theorem p50443 : (c8518 a b) * TCGen.eval a b TCGen.b = (c8500 a b) := tc_inv a b (p50442 a b)
theorem p50444 : (c6719 a b) * TCGen.eval a b TCGen.B = (c9261 a b) := rfl
theorem p50445 : (c9261 a b) * TCGen.eval a b TCGen.b = (c6719 a b) := tc_inv a b (p50444 a b)
theorem p50446 : (c9261 a b) * TCGen.eval a b TCGen.a = (c9262 a b) := rfl
theorem p50447 : (c9262 a b) * TCGen.eval a b TCGen.A = (c9261 a b) := tc_inv a b (p50446 a b)
theorem p50448 : (c9262 a b) * TCGen.eval a b TCGen.a = (c9263 a b) := rfl
theorem p50450 : (c9263 a b) * TCGen.eval a b TCGen.B = (c8953 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c503 a b)) (p1419 a b)) (p1439 a b)) (p44546 a b)) (p10646 a b)) (p44551 a b)) (p10331 a b)) (p50136 a b)) (p50444 a b)) (p50446 a b)) (p50448 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c503 a b)) (p1416 a b)) (p8352 a b)) (p22431 a b)) (p22444 a b)) (p47707 a b)) rfl
theorem p50451 : (c8953 a b) * TCGen.eval a b TCGen.b = (c9263 a b) := tc_inv a b (p50450 a b)
theorem p50452 : (c8081 a b) * TCGen.eval a b TCGen.a = (c9264 a b) := rfl
theorem p50453 : (c9264 a b) * TCGen.eval a b TCGen.A = (c8081 a b) := tc_inv a b (p50452 a b)
theorem p50454 : (c9264 a b) * TCGen.eval a b TCGen.b = (c9265 a b) := rfl
theorem p50456 : (c9265 a b) * TCGen.eval a b TCGen.A = (c9266 a b) := rfl
theorem p50458 : (c9266 a b) * TCGen.eval a b TCGen.b = (c9267 a b) := rfl
theorem p50460 : (c9267 a b) * TCGen.eval a b TCGen.a = (c9268 a b) := rfl
theorem p50461 : (c9268 a b) * TCGen.eval a b TCGen.A = (c9267 a b) := tc_inv a b (p50460 a b)
theorem p50462 : (c9268 a b) * TCGen.eval a b TCGen.b = (c9269 a b) := rfl
theorem p50463 : (c9269 a b) * TCGen.eval a b TCGen.B = (c9268 a b) := tc_inv a b (p50462 a b)
theorem p50464 : (c9269 a b) * TCGen.eval a b TCGen.A = (c9270 a b) := rfl
theorem p50465 : (c9270 a b) * TCGen.eval a b TCGen.a = (c9269 a b) := tc_inv a b (p50464 a b)
theorem p50466 : (c9270 a b) * TCGen.eval a b TCGen.b = (c9271 a b) := rfl
theorem p50467 : (c9271 a b) * TCGen.eval a b TCGen.B = (c9270 a b) := tc_inv a b (p50466 a b)
theorem p50468 : (c9271 a b) * TCGen.eval a b TCGen.a = (c3852 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c503 a b)) (p1419 a b)) (p12733 a b)) (p15687 a b)) (p40857 a b)) (p50452 a b)) (p50454 a b)) (p50456 a b)) (p50458 a b)) (p50460 a b)) (p50462 a b)) (p50464 a b)) (p50466 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c503 a b)) (p12715 a b)) (p12737 a b)) (p12745 a b)) rfl
theorem p50469 : (c3852 a b) * TCGen.eval a b TCGen.A = (c9271 a b) := tc_inv a b (p50468 a b)
theorem p50470 : (c1579 a b) * TCGen.eval a b TCGen.a = (c8947 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c503 a b)) (p1419 a b)) (p12733 a b)) (p15687 a b)) (p40853 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c503 a b)) (p1416 a b)) (p1347 a b)) (p1349 a b)) (p12046 a b)) (p1613 a b)) (p1617 a b)) (p9500 a b)) (p9481 a b)) (p9679 a b)) (p47630 a b)) (p47684 a b)) rfl
theorem p50471 : (c1579 a b) = (c8948 a b) := tc_col_i a b (p50470 a b) (p47686 a b) rfl
theorem p50472 : (c8948 a b) = (c1579 a b) := tc_sym (p50471 a b)
theorem p50473 : (c1579 a b) = (c8948 a b) := tc_sym (p50472 a b)
theorem p50474 : (c1579 a b) * TCGen.eval a b TCGen.a = (c8947 a b) := tc_cong a b (p50473 a b) (p47687 a b) rfl
theorem p50475 : (c8947 a b) * TCGen.eval a b TCGen.A = (c1579 a b) := tc_inv a b (p50474 a b)
theorem p50476 : (c3852 a b) * TCGen.eval a b TCGen.a = (c9255 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c504 a b)) (p1418 a b)) (p12715 a b)) (p12737 a b)) (p12745 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c504 a b)) (p12690 a b)) (p44531 a b)) (p50426 a b)) rfl
theorem p50477 : (c9255 a b) * TCGen.eval a b TCGen.A = (c3852 a b) := tc_inv a b (p50476 a b)
theorem p50478 : (c8752 a b) * TCGen.eval a b TCGen.a = (c9272 a b) := rfl
theorem p50479 : (c9272 a b) * TCGen.eval a b TCGen.A = (c8752 a b) := tc_inv a b (p50478 a b)
theorem p50480 : (c9272 a b) * TCGen.eval a b TCGen.b = (c3857 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c504 a b)) (p1418 a b)) (p1419 a b)) (p12733 a b)) (p12729 a b)) (p45751 a b)) (p15703 a b)) (p46319 a b)) (p50478 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c504 a b)) (p12775 a b)) (p12762 a b)) (p12759 a b)) rfl
theorem p50481 : (c3857 a b) * TCGen.eval a b TCGen.B = (c9272 a b) := tc_inv a b (p50480 a b)
theorem p50482 : (c9064 a b) * TCGen.eval a b TCGen.a = (c9273 a b) := rfl
theorem p50484 : (c9273 a b) * TCGen.eval a b TCGen.a = (c9274 a b) := rfl
theorem p50486 : (c9274 a b) * TCGen.eval a b TCGen.a = (c9066 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c504 a b)) (p1418 a b)) (p1419 a b)) (p1439 a b)) (p44546 a b)) (p50393 a b)) (p44071 a b)) (p48364 a b)) (p48400 a b)) (p50482 a b)) (p50484 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c504 a b)) (p12690 a b)) (p44531 a b)) (p44529 a b)) (p36121 a b)) (p48406 a b)) rfl
theorem p50487 : (c9066 a b) * TCGen.eval a b TCGen.A = (c9274 a b) := tc_inv a b (p50486 a b)
theorem p50488 : (c9255 a b) * TCGen.eval a b TCGen.b = (c9275 a b) := rfl
theorem p50489 : (c9275 a b) * TCGen.eval a b TCGen.B = (c9255 a b) := tc_inv a b (p50488 a b)
theorem p50490 : (c9275 a b) * TCGen.eval a b TCGen.b = (c9174 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c504 a b)) (p1418 a b)) (p1416 a b)) (p8352 a b)) (p8354 a b)) (p12737 a b)) (p47619 a b)) (p20598 a b)) (p47613 a b)) (p50476 a b)) (p50488 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c504 a b)) (p12775 a b)) (p29436 a b)) (p29430 a b)) (p44531 a b)) (p49508 a b)) rfl
theorem p50491 : (c9174 a b) * TCGen.eval a b TCGen.B = (c9275 a b) := tc_inv a b (p50490 a b)
theorem p50492 : (c9272 a b) * TCGen.eval a b TCGen.a = (c4986 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c505 a b)) (p1439 a b)) (p15901 a b)) (p12775 a b)) (p12882 a b)) (p49421 a b)) (p50481 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c505 a b)) (p12733 a b)) (p15687 a b)) (p15685 a b)) (p15703 a b)) (p45764 a b)) rfl
theorem p50493 : (c4986 a b) * TCGen.eval a b TCGen.A = (c9272 a b) := tc_inv a b (p50492 a b)
theorem p50494 : (c5466 a b) * TCGen.eval a b TCGen.a = (c3848 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c505 a b)) (p1439 a b)) (p15901 a b)) (p1418 a b)) (p12715 a b)) (p12737 a b)) (p47616 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c505 a b)) (p12733 a b)) (p15687 a b)) (p15685 a b)) (p45750 a b)) (p44681 a b)) (p44650 a b)) (p9285 a b)) (p47500 a b)) (p47502 a b)) rfl
theorem p50495 : (c5466 a b) = (c9141 a b) := tc_col_i a b (p50494 a b) (p49372 a b) rfl
theorem p50496 : (c9141 a b) = (c5466 a b) := tc_sym (p50495 a b)
theorem p50497 : (c5466 a b) = (c9141 a b) := tc_sym (p50496 a b)
theorem p50498 : (c5466 a b) * TCGen.eval a b TCGen.a = (c3848 a b) := tc_cong a b (p50497 a b) (p49371 a b) rfl
theorem p50499 : (c3848 a b) * TCGen.eval a b TCGen.A = (c5466 a b) := tc_inv a b (p50498 a b)
theorem p50500 : (c5466 a b) = (c9141 a b) := tc_sym (p50496 a b)
theorem p50501 : (c3849 a b) = (c9259 a b) := tc_col a b (p50500 a b) (p47617 a b) (p50437 a b)
theorem p50502 : (c9259 a b) = (c3849 a b) := tc_sym (p50501 a b)
theorem p50503 : (c5466 a b) = (c9141 a b) := tc_sym (p50496 a b)
theorem p50504 : (c9250 a b) = (c9146 a b) := tc_col a b (p50503 a b) (p50403 a b) (p49386 a b)
theorem p50505 : (c9146 a b) = (c9250 a b) := tc_sym (p50504 a b)
theorem p50506 : (c9250 a b) = (c9146 a b) := tc_sym (p50505 a b)
theorem p50507 : (c5466 a b) = (c9141 a b) := tc_sym (p50496 a b)
theorem p50508 : (c5465 a b) = (c4891 a b) := tc_col a b (p50507 a b) (p21199 a b) (p50422 a b)
theorem p50509 : (c4891 a b) = (c5465 a b) := tc_sym (p50508 a b)
theorem p50510 : (c5465 a b) = (c4891 a b) := tc_sym (p50509 a b)
theorem p50511 : (c3849 a b) = (c9259 a b) := tc_sym (p50502 a b)
theorem p50512 : (c3852 a b) = (c9258 a b) := tc_col a b (p50511 a b) (p12745 a b) (p50435 a b)
theorem p50513 : (c9258 a b) = (c3852 a b) := tc_sym (p50512 a b)
theorem p50517 : (c9146 a b) = (c9250 a b) := tc_sym (p50506 a b)
theorem p50518 : (c9146 a b) * TCGen.eval a b TCGen.B = (c5466 a b) := tc_cong a b (p50517 a b) (p50404 a b) rfl
theorem p50519 : (c5466 a b) * TCGen.eval a b TCGen.b = (c9146 a b) := tc_inv a b (p50518 a b)
theorem p50520 : (c4891 a b) = (c5465 a b) := tc_sym (p50510 a b)
theorem p50521 : (c4874 a b) = (c5464 a b) := tc_col a b (p50520 a b) (p38982 a b) (p21197 a b)
theorem p50522 : (c5464 a b) = (c4874 a b) := tc_sym (p50521 a b)
theorem p50523 : (c4891 a b) = (c5465 a b) := tc_sym (p50510 a b)
theorem p50524 : (c4891 a b) * TCGen.eval a b TCGen.b = (c5466 a b) := tc_cong a b (p50523 a b) (p21198 a b) rfl
theorem p50525 : (c5466 a b) * TCGen.eval a b TCGen.B = (c4891 a b) := tc_inv a b (p50524 a b)
theorem p50526 : (c4891 a b) = (c5465 a b) := tc_sym (p50510 a b)
theorem p50527 : (c9139 a b) = (c9253 a b) := tc_col a b (p50526 a b) (p50424 a b) (p50411 a b)
theorem p50528 : (c9253 a b) = (c9139 a b) := tc_sym (p50527 a b)
theorem p50529 : (c3852 a b) = (c9258 a b) := tc_sym (p50513 a b)
theorem p50530 : (c9271 a b) = (c9257 a b) := tc_col a b (p50529 a b) (p50469 a b) (p50433 a b)
theorem p50531 : (c9257 a b) = (c9271 a b) := tc_sym (p50530 a b)
theorem p50532 : (c9271 a b) = (c9257 a b) := tc_sym (p50531 a b)
theorem p50536 : (c4874 a b) = (c5464 a b) := tc_sym (p50522 a b)
theorem p50537 : (c4874 a b) * TCGen.eval a b TCGen.B = (c5463 a b) := tc_cong a b (p50536 a b) (p21195 a b) rfl
theorem p50538 : (c5463 a b) * TCGen.eval a b TCGen.b = (c4874 a b) := tc_inv a b (p50537 a b)
theorem p50539 : (c9139 a b) = (c9253 a b) := tc_sym (p50528 a b)
theorem p50540 : (c9139 a b) * TCGen.eval a b TCGen.a = (c9254 a b) := tc_cong a b (p50539 a b) (p50413 a b) rfl
theorem p50542 : (c9257 a b) = (c9271 a b) := tc_sym (p50532 a b)
theorem p50543 : (c9257 a b) * TCGen.eval a b TCGen.a = (c3852 a b) := tc_cong a b (p50542 a b) (p50468 a b) rfl
theorem p50544 : (c3852 a b) * TCGen.eval a b TCGen.A = (c9257 a b) := tc_inv a b (p50543 a b)
theorem p50545 : (c9257 a b) = (c9271 a b) := tc_sym (p50532 a b)
theorem p50546 : (c9257 a b) * TCGen.eval a b TCGen.B = (c9270 a b) := tc_cong a b (p50545 a b) (p50467 a b) rfl
theorem p50548 : (c4794 a b) * TCGen.eval a b TCGen.a = (c8395 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c505 a b)) (p1439 a b)) (p1441 a b)) (p37404 a b)) (p38909 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c505 a b)) (p12733 a b)) (p15687 a b)) (p40853 a b)) (p4805 a b)) (p39529 a b)) (p19173 a b)) (p20666 a b)) (p20656 a b)) (p45189 a b)) (p2062 a b)) (p45191 a b)) rfl
theorem p50549 : (c4794 a b) = (c8394 a b) := tc_col_i a b (p50548 a b) (p43221 a b) rfl
theorem p50550 : (c8394 a b) = (c4794 a b) := tc_sym (p50549 a b)
theorem p50551 : (c4794 a b) = (c8394 a b) := tc_sym (p50550 a b)
theorem p50552 : (c4794 a b) * TCGen.eval a b TCGen.a = (c8395 a b) := tc_cong a b (p50551 a b) (p43220 a b) rfl
theorem p50553 : (c8395 a b) * TCGen.eval a b TCGen.A = (c4794 a b) := tc_inv a b (p50552 a b)
theorem p50554 : (c4794 a b) = (c8394 a b) := tc_sym (p50550 a b)
theorem p50555 : (c4793 a b) = (c8393 a b) := tc_col a b (p50554 a b) (p16460 a b) (p43219 a b)
theorem p50556 : (c8393 a b) = (c4793 a b) := tc_sym (p50555 a b)
theorem p50557 : (c4793 a b) = (c8393 a b) := tc_sym (p50556 a b)
theorem p50558 : (c4793 a b) * TCGen.eval a b TCGen.a = (c7438 a b) := tc_cong a b (p50557 a b) (p43217 a b) rfl
theorem p50559 : (c7438 a b) * TCGen.eval a b TCGen.A = (c4793 a b) := tc_inv a b (p50558 a b)
theorem p50560 : (c8501 a b) * TCGen.eval a b TCGen.b = (c8517 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c505 a b)) (p1439 a b)) (p1441 a b)) (p44558 a b)) (p10645 a b)) (p50393 a b)) (p44072 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c505 a b)) (p1421 a b)) (p1453 a b)) (p8363 a b)) (p15687 a b)) (p40853 a b)) (p4804 a b)) (p40854 a b)) (p44190 a b)) (p44188 a b)) rfl
theorem p50561 : (c8517 a b) * TCGen.eval a b TCGen.B = (c8501 a b) := tc_inv a b (p50560 a b)
theorem p50562 : (c4568 a b) * TCGen.eval a b TCGen.a = (c9276 a b) := rfl
theorem p50563 : (c9276 a b) * TCGen.eval a b TCGen.A = (c4568 a b) := tc_inv a b (p50562 a b)
theorem p50564 : (c9276 a b) * TCGen.eval a b TCGen.a = (c4566 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c506 a b)) (p1425 a b)) (p15156 a b)) (p35996 a b)) (p50562 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c506 a b)) (p2714 a b)) (p262 a b)) (p14988 a b)) (p15124 a b)) (p15297 a b)) (p46260 a b)) (p15589 a b)) rfl
theorem p50566 : (c9276 a b) * TCGen.eval a b TCGen.b = (c8397 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c506 a b)) (p1425 a b)) (p15156 a b)) (p35996 a b)) (p15594 a b)) (p15593 a b)) (p50562 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c506 a b)) (p1425 a b)) (p14778 a b)) (p14776 a b)) (p45800 a b)) (p45799 a b)) (p14774 a b)) (p43322 a b)) (p50164 a b)) (p50163 a b)) rfl
theorem p50567 : (c9276 a b) = (c8396 a b) := tc_col_i a b (p50566 a b) (p43320 a b) rfl
theorem p50568 : (c8396 a b) = (c9276 a b) := tc_sym (p50567 a b)
theorem p50569 : (c9276 a b) = (c8396 a b) := tc_sym (p50568 a b)
theorem p50570 : (c8396 a b) = (c9276 a b) := tc_sym (p50569 a b)
theorem p50571 : (c8396 a b) * TCGen.eval a b TCGen.a = (c4566 a b) := tc_cong a b (p50570 a b) (p50564 a b) rfl
theorem p50572 : (c4566 a b) * TCGen.eval a b TCGen.A = (c8396 a b) := tc_inv a b (p50571 a b)
theorem p50573 : (c8396 a b) = (c9276 a b) := tc_sym (p50569 a b)
theorem p50574 : (c8396 a b) * TCGen.eval a b TCGen.A = (c4568 a b) := tc_cong a b (p50573 a b) (p50563 a b) rfl
theorem p50575 : (c4568 a b) * TCGen.eval a b TCGen.a = (c8396 a b) := tc_inv a b (p50574 a b)
theorem p50576 : (c9174 a b) * TCGen.eval a b TCGen.a = (c4344 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c506 a b)) (p1425 a b)) (p15156 a b)) (p36065 a b)) (p36121 a b)) (p36120 a b)) (p44528 a b)) (p49508 a b)) (p49506 a b)) (p49505 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c506 a b)) (p1425 a b)) (p1427 a b)) (p35793 a b)) (p4701 a b)) (p4700 a b)) (p35663 a b)) rfl
theorem p50577 : (c4344 a b) * TCGen.eval a b TCGen.A = (c9174 a b) := tc_inv a b (p50576 a b)
theorem p50578 : (c9202 a b) * TCGen.eval a b TCGen.a = (c9209 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c507 a b)) (p15156 a b)) (p35993 a b)) (p3266 a b)) (p15511 a b)) (p44328 a b)) (p49952 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c507 a b)) (p1427 a b)) (p35793 a b)) (p4701 a b)) (p35647 a b)) (p49976 a b)) rfl
theorem p50579 : (c9209 a b) * TCGen.eval a b TCGen.A = (c9202 a b) := tc_inv a b (p50578 a b)
theorem p50580 : (c3348 a b) * TCGen.eval a b TCGen.b = (c9277 a b) := rfl
theorem p50581 : (c9277 a b) * TCGen.eval a b TCGen.B = (c3348 a b) := tc_inv a b (p50580 a b)
theorem p50582 : (c9277 a b) * TCGen.eval a b TCGen.a = (c9278 a b) := rfl
theorem p50583 : (c9278 a b) * TCGen.eval a b TCGen.A = (c9277 a b) := tc_inv a b (p50582 a b)
theorem p50584 : (c9278 a b) * TCGen.eval a b TCGen.b = (c9279 a b) := rfl
theorem p50585 : (c9279 a b) * TCGen.eval a b TCGen.B = (c9278 a b) := tc_inv a b (p50584 a b)
theorem p50586 : (c9279 a b) * TCGen.eval a b TCGen.b = (c9118 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c507 a b)) (p15156 a b)) (p35996 a b)) (p32005 a b)) (p25533 a b)) (p10817 a b)) (p50580 a b)) (p50582 a b)) (p50584 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c507 a b)) (p14778 a b)) (p15149 a b)) (p49168 a b)) rfl
theorem p50587 : (c9118 a b) * TCGen.eval a b TCGen.B = (c9279 a b) := tc_inv a b (p50586 a b)
theorem p50588 : (c7390 a b) * TCGen.eval a b TCGen.B = (c7972 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c507 a b)) (p15156 a b)) (p36065 a b)) (p25725 a b)) (p25533 a b)) (p32661 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c507 a b)) (p1427 a b)) (p14788 a b)) (p49168 a b)) (p49166 a b)) (p14677 a b)) (p39682 a b)) rfl
theorem p50589 : (c7390 a b) = (c7973 a b) := tc_col_i a b (p50588 a b) (p39684 a b) rfl
theorem p50590 : (c7973 a b) = (c7390 a b) := tc_sym (p50589 a b)
theorem p50591 : (c7390 a b) = (c7973 a b) := tc_sym (p50590 a b)
theorem p50592 : (c7391 a b) = (c7974 a b) := tc_col a b (p50591 a b) (p32663 a b) (p39686 a b)
theorem p50593 : (c7974 a b) = (c7391 a b) := tc_sym (p50592 a b)
theorem p50594 : (c7390 a b) = (c7973 a b) := tc_sym (p50590 a b)
theorem p50595 : (c7390 a b) * TCGen.eval a b TCGen.B = (c7972 a b) := tc_cong a b (p50594 a b) (p39685 a b) rfl
theorem p50596 : (c7972 a b) * TCGen.eval a b TCGen.b = (c7390 a b) := tc_inv a b (p50595 a b)
theorem p50597 : (c7391 a b) = (c7974 a b) := tc_sym (p50593 a b)
theorem p50598 : (c7392 a b) = (c5859 a b) := tc_col a b (p50597 a b) (p32665 a b) (p39688 a b)
theorem p50599 : (c5859 a b) = (c7392 a b) := tc_sym (p50598 a b)
theorem p50600 : (c7392 a b) = (c5859 a b) := tc_sym (p50599 a b)
theorem p50601 : (c5859 a b) = (c7392 a b) := tc_sym (p50600 a b)
theorem p50602 : (c5858 a b) = (c7393 a b) := tc_col a b (p50601 a b) (p23436 a b) (p32667 a b)
theorem p50603 : (c7393 a b) = (c5858 a b) := tc_sym (p50602 a b)
theorem p50604 : (c5859 a b) = (c7392 a b) := tc_sym (p50600 a b)
theorem p50605 : (c5859 a b) * TCGen.eval a b TCGen.B = (c7391 a b) := tc_cong a b (p50604 a b) (p32666 a b) rfl
theorem p50606 : (c7391 a b) * TCGen.eval a b TCGen.b = (c5859 a b) := tc_inv a b (p50605 a b)
theorem p50607 : (c5858 a b) = (c7393 a b) := tc_sym (p50603 a b)
theorem p50608 : (c2691 a b) = (c7394 a b) := tc_col a b (p50607 a b) (p29872 a b) (p32669 a b)
theorem p50609 : (c7394 a b) = (c2691 a b) := tc_sym (p50608 a b)
theorem p50610 : (c2691 a b) = (c7394 a b) := tc_sym (p50609 a b)
theorem p50611 : (c1752 a b) = (c7395 a b) := tc_col a b (p50610 a b) (p8922 a b) (p32671 a b)
theorem p50612 : (c7395 a b) = (c1752 a b) := tc_sym (p50611 a b)
theorem p50613 : (c1752 a b) = (c7395 a b) := tc_sym (p50612 a b)
theorem p50614 : (c1753 a b) = (c7396 a b) := tc_col a b (p50613 a b) (p5428 a b) (p32673 a b)
theorem p50615 : (c7396 a b) = (c1753 a b) := tc_sym (p50614 a b)
theorem p50616 : (c1753 a b) = (c7396 a b) := tc_sym (p50615 a b)
theorem p50617 : (c3828 a b) = (c7397 a b) := tc_col a b (p50616 a b) (p39088 a b) (p32675 a b)
theorem p50618 : (c7397 a b) = (c3828 a b) := tc_sym (p50617 a b)
theorem p50619 : (c3828 a b) = (c7397 a b) := tc_sym (p50618 a b)
theorem p50620 : (c8012 a b) = (c7319 a b) := tc_col a b (p50619 a b) (p39854 a b) (p32677 a b)
theorem p50621 : (c7319 a b) = (c8012 a b) := tc_sym (p50620 a b)
theorem p50622 : (c8012 a b) = (c7319 a b) := tc_sym (p50621 a b)
theorem p50623 : (c7319 a b) = (c8012 a b) := tc_sym (p50622 a b)
theorem p50624 : (c7319 a b) * TCGen.eval a b TCGen.b = (c3828 a b) := tc_cong a b (p50623 a b) (p39853 a b) rfl
theorem p50625 : (c3828 a b) * TCGen.eval a b TCGen.B = (c7319 a b) := tc_inv a b (p50624 a b)
theorem p50626 : (c7319 a b) = (c8012 a b) := tc_sym (p50622 a b)
theorem p50627 : (c7331 a b) = (c8011 a b) := tc_col a b (p50626 a b) (p32132 a b) (p39852 a b)
theorem p50628 : (c8011 a b) = (c7331 a b) := tc_sym (p50627 a b)
theorem p50629 : (c7331 a b) = (c8011 a b) := tc_sym (p50628 a b)
theorem p50630 : (c7329 a b) = (c8010 a b) := tc_col a b (p50629 a b) (p32119 a b) (p39850 a b)
theorem p50631 : (c8010 a b) = (c7329 a b) := tc_sym (p50630 a b)
theorem p50632 : (c7329 a b) = (c8010 a b) := tc_sym (p50631 a b)
theorem p50633 : (c7305 a b) = (c8009 a b) := tc_col a b (p50632 a b) (p32115 a b) (p39848 a b)
theorem p50634 : (c8009 a b) = (c7305 a b) := tc_sym (p50633 a b)
theorem p50635 : (c7305 a b) = (c8009 a b) := tc_sym (p50634 a b)
theorem p50636 : (c7305 a b) * TCGen.eval a b TCGen.B = (c5415 a b) := tc_cong a b (p50635 a b) (p39846 a b) rfl
theorem p50637 : (c5415 a b) * TCGen.eval a b TCGen.b = (c7305 a b) := tc_inv a b (p50636 a b)
theorem p50638 : (c2304 a b) * TCGen.eval a b TCGen.a = (c9280 a b) := rfl
theorem p50639 : (c9280 a b) * TCGen.eval a b TCGen.A = (c2304 a b) := tc_inv a b (p50638 a b)
theorem p50640 : (c9280 a b) * TCGen.eval a b TCGen.b = (c9281 a b) := rfl
theorem p50642 : (c9281 a b) * TCGen.eval a b TCGen.b = (c9282 a b) := rfl
theorem p50643 : (c9282 a b) * TCGen.eval a b TCGen.B = (c9281 a b) := tc_inv a b (p50642 a b)
theorem p50644 : (c9282 a b) * TCGen.eval a b TCGen.a = (c9118 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c507 a b)) (p15156 a b)) (p35993 a b)) (p3272 a b)) (p3270 a b)) (p3121 a b)) (p44333 a b)) (p41189 a b)) (p7279 a b)) (p7302 a b)) (p50638 a b)) (p50640 a b)) (p50642 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c507 a b)) (p14778 a b)) (p15149 a b)) (p49168 a b)) rfl
theorem p50645 : (c9118 a b) * TCGen.eval a b TCGen.A = (c9282 a b) := tc_inv a b (p50644 a b)
theorem p50646 : (c8058 a b) * TCGen.eval a b TCGen.a = (c9283 a b) := rfl
theorem p50647 : (c9283 a b) * TCGen.eval a b TCGen.A = (c8058 a b) := tc_inv a b (p50646 a b)
theorem p50648 : (c9283 a b) * TCGen.eval a b TCGen.B = (c4567 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c507 a b)) (p15156 a b)) (p35993 a b)) (p3266 a b)) (p15721 a b)) (p15720 a b)) (p15511 a b)) (p40203 a b)) (p40201 a b)) (p40200 a b)) (p50646 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c507 a b)) (p15156 a b)) (p35996 a b)) (p15594 a b)) (p15592 a b)) (p15591 a b)) rfl
theorem p50649 : (c4567 a b) * TCGen.eval a b TCGen.b = (c9283 a b) := tc_inv a b (p50648 a b)
theorem p50650 : (c9280 a b) * TCGen.eval a b TCGen.B = (c9284 a b) := rfl
theorem p50651 : (c9284 a b) * TCGen.eval a b TCGen.b = (c9280 a b) := tc_inv a b (p50650 a b)
theorem p50652 : (c9284 a b) * TCGen.eval a b TCGen.B = (c9282 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c507 a b)) (p15156 a b)) (p35993 a b)) (p3266 a b)) (p3264 a b)) (p3121 a b)) (p44333 a b)) (p21173 a b)) (p47194 a b)) (p7302 a b)) (p50638 a b)) (p50650 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c507 a b)) (p1427 a b)) (p14788 a b)) (p49168 a b)) (p50645 a b)) rfl
theorem p50653 : (c9282 a b) * TCGen.eval a b TCGen.b = (c9284 a b) := tc_inv a b (p50652 a b)
theorem p50654 : (c9283 a b) * TCGen.eval a b TCGen.a = (c9285 a b) := rfl
theorem p50656 : (c9285 a b) * TCGen.eval a b TCGen.b = (c9286 a b) := rfl
theorem p50658 : (c9286 a b) * TCGen.eval a b TCGen.A = (c9287 a b) := rfl
theorem p50660 : (c9287 a b) * TCGen.eval a b TCGen.b = (c8052 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c507 a b)) (p15156 a b)) (p35996 a b)) (p15594 a b)) (p50649 a b)) (p50654 a b)) (p50656 a b)) (p50658 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c507 a b)) (p14778 a b)) (p39968 a b)) (p8304 a b)) (p7271 a b)) (p7269 a b)) (p40120 a b)) (p40187 a b)) (p40183 a b)) rfl
theorem p50662 : (c4246 a b) * TCGen.eval a b TCGen.a = (c9201 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p1429 a b)) (p35460 a b)) (p35647 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p1428 a b)) (p1426 a b)) (p3268 a b)) (p3266 a b)) (p15721 a b)) (p40071 a b)) (p49952 a b)) (p49950 a b)) rfl
theorem p50663 : (c9201 a b) * TCGen.eval a b TCGen.A = (c4246 a b) := tc_inv a b (p50662 a b)
theorem p50664 : (c2870 a b) * TCGen.eval a b TCGen.B = (c9288 a b) := rfl
theorem p50665 : (c9288 a b) * TCGen.eval a b TCGen.b = (c2870 a b) := tc_inv a b (p50664 a b)
theorem p50666 : (c9288 a b) * TCGen.eval a b TCGen.a = (c9289 a b) := rfl
theorem p50667 : (c9289 a b) * TCGen.eval a b TCGen.A = (c9288 a b) := tc_inv a b (p50666 a b)
theorem p50668 : (c9289 a b) * TCGen.eval a b TCGen.a = (c9284 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p1429 a b)) (p35460 a b)) (p4699 a b)) (p34240 a b)) (p9440 a b)) (p50664 a b)) (p50666 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p14788 a b)) (p49168 a b)) (p50645 a b)) (p50653 a b)) rfl
theorem p50669 : (c9284 a b) * TCGen.eval a b TCGen.A = (c9289 a b) := tc_inv a b (p50668 a b)
theorem p50670 : (c8753 a b) * TCGen.eval a b TCGen.a = (c9173 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p1429 a b)) (p35460 a b)) (p4700 a b)) (p35663 a b)) (p46341 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p1428 a b)) (p1426 a b)) (p3268 a b)) (p35994 a b)) (p36065 a b)) (p36121 a b)) (p12687 a b)) (p44531 a b)) (p49508 a b)) (p49506 a b)) rfl
theorem p50671 : (c9173 a b) * TCGen.eval a b TCGen.A = (c8753 a b) := tc_inv a b (p50670 a b)
theorem p50672 : (c3169 a b) * TCGen.eval a b TCGen.a = (c9290 a b) := rfl
theorem p50673 : (c9290 a b) * TCGen.eval a b TCGen.A = (c3169 a b) := tc_inv a b (p50672 a b)
theorem p50674 : (c9290 a b) * TCGen.eval a b TCGen.B = (c9291 a b) := rfl
theorem p50675 : (c9291 a b) * TCGen.eval a b TCGen.b = (c9290 a b) := tc_inv a b (p50674 a b)
theorem p50676 : (c9291 a b) * TCGen.eval a b TCGen.a = (c9282 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p1429 a b)) (p35460 a b)) (p4700 a b)) (p4702 a b)) (p4704 a b)) (p21512 a b)) (p4312 a b)) (p44527 a b)) (p44523 a b)) (p10328 a b)) (p50672 a b)) (p50674 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p14788 a b)) (p49168 a b)) (p50645 a b)) rfl
theorem p50677 : (c9282 a b) * TCGen.eval a b TCGen.A = (c9291 a b) := tc_inv a b (p50676 a b)
theorem p50678 : (c9200 a b) * TCGen.eval a b TCGen.a = (c2252 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p1429 a b)) (p35460 a b)) (p35647 a b)) (p49976 a b)) (p49975 a b)) (p50662 a b)) (p49948 a b)) (p49946 a b)) (p49945 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p1429 a b)) (p1431 a b)) (p19706 a b)) (p12868 a b)) (p12867 a b)) (p43465 a b)) rfl
theorem p50679 : (c9200 a b) = (c4353 a b) := tc_col_i a b (p50678 a b) (p43461 a b) rfl
theorem p50680 : (c4353 a b) = (c9200 a b) := tc_sym (p50679 a b)
theorem p50681 : (c9200 a b) = (c4353 a b) := tc_sym (p50680 a b)
theorem p50682 : (c4353 a b) = (c9200 a b) := tc_sym (p50681 a b)
theorem p50683 : (c4353 a b) * TCGen.eval a b TCGen.A = (c9199 a b) := tc_cong a b (p50682 a b) (p49946 a b) rfl
theorem p50684 : (c9199 a b) * TCGen.eval a b TCGen.a = (c4353 a b) := tc_inv a b (p50683 a b)
theorem p50685 : (c4353 a b) = (c9200 a b) := tc_sym (p50681 a b)
theorem p50686 : (c4353 a b) * TCGen.eval a b TCGen.B = (c9201 a b) := tc_cong a b (p50685 a b) (p49947 a b) rfl
theorem p50687 : (c9201 a b) * TCGen.eval a b TCGen.b = (c4353 a b) := tc_inv a b (p50686 a b)
theorem p50688 : (c5799 a b) * TCGen.eval a b TCGen.b = (c9292 a b) := rfl
theorem p50689 : (c9292 a b) * TCGen.eval a b TCGen.B = (c5799 a b) := tc_inv a b (p50688 a b)
theorem p50690 : (c9292 a b) * TCGen.eval a b TCGen.b = (c7210 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p1429 a b)) (p35460 a b)) (p35647 a b)) (p14589 a b)) (p31388 a b)) (p23233 a b)) (p50688 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p1428 a b)) (p14778 a b)) (p14776 a b)) (p45800 a b)) (p10414 a b)) (p10423 a b)) (p43724 a b)) (p43726 a b)) rfl
theorem p50691 : (c7210 a b) * TCGen.eval a b TCGen.B = (c9292 a b) := tc_inv a b (p50690 a b)
theorem p50692 : (c5799 a b) * TCGen.eval a b TCGen.B = (c3394 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p1429 a b)) (p35460 a b)) (p4699 a b)) (p35912 a b)) (p31388 a b)) (p23233 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p14788 a b)) (p15150 a b)) (p14776 a b)) (p45800 a b)) (p10415 a b)) (p45930 a b)) (p43724 a b)) (p43726 a b)) (p30960 a b)) rfl
theorem p50693 : (c3394 a b) * TCGen.eval a b TCGen.b = (c5799 a b) := tc_inv a b (p50692 a b)
theorem p50694 : (c5325 a b) * TCGen.eval a b TCGen.B = (c9293 a b) := rfl
theorem p50695 : (c9293 a b) * TCGen.eval a b TCGen.b = (c5325 a b) := tc_inv a b (p50694 a b)
theorem p50696 : (c9293 a b) * TCGen.eval a b TCGen.a = (c9294 a b) := rfl
theorem p50698 : (c9294 a b) * TCGen.eval a b TCGen.b = (c9295 a b) := rfl
theorem p50699 : (c9295 a b) * TCGen.eval a b TCGen.B = (c9294 a b) := tc_inv a b (p50698 a b)
theorem p50700 : (c9295 a b) * TCGen.eval a b TCGen.a = (c9296 a b) := rfl
theorem p50701 : (c9296 a b) * TCGen.eval a b TCGen.A = (c9295 a b) := tc_inv a b (p50700 a b)
theorem p50702 : (c9296 a b) * TCGen.eval a b TCGen.B = (c9297 a b) := rfl
theorem p50703 : (c9297 a b) * TCGen.eval a b TCGen.b = (c9296 a b) := tc_inv a b (p50702 a b)
theorem p50704 : (c9297 a b) * TCGen.eval a b TCGen.a = (c9279 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p1429 a b)) (p14527 a b)) (p257 a b)) (p14507 a b)) (p3180 a b)) (p15012 a b)) (p22902 a b)) (p50694 a b)) (p50696 a b)) (p50698 a b)) (p50700 a b)) (p50702 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p14788 a b)) (p49168 a b)) (p50587 a b)) rfl
theorem p50705 : (c9279 a b) * TCGen.eval a b TCGen.A = (c9297 a b) := tc_inv a b (p50704 a b)
theorem p50706 : (c4279 a b) * TCGen.eval a b TCGen.b = (c9279 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p1429 a b)) (p14527 a b)) (p256 a b)) (p14163 a b)) (p1433 a b)) (p1435 a b)) (p2020 a b)) (p14552 a b)) (p14675 a b)) (p14677 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c508 a b)) (p1428 a b)) (p14778 a b)) (p15149 a b)) (p49168 a b)) (p50587 a b)) rfl
theorem p50707 : (c4279 a b) = (c9278 a b) := tc_col_i a b (p50706 a b) (p50585 a b) rfl
theorem p50708 : (c9278 a b) = (c4279 a b) := tc_sym (p50707 a b)
theorem p50709 : (c4279 a b) = (c9278 a b) := tc_sym (p50708 a b)
theorem p50710 : (c7972 a b) = (c9277 a b) := tc_col a b (p50709 a b) (p39682 a b) (p50583 a b)
theorem p50711 : (c9277 a b) = (c7972 a b) := tc_sym (p50710 a b)
theorem p50712 : (c4279 a b) = (c9278 a b) := tc_sym (p50708 a b)
theorem p50713 : (c4279 a b) * TCGen.eval a b TCGen.b = (c9279 a b) := tc_cong a b (p50712 a b) (p50584 a b) rfl
theorem p50714 : (c9279 a b) * TCGen.eval a b TCGen.B = (c4279 a b) := tc_inv a b (p50713 a b)
theorem p50715 : (c7972 a b) = (c9277 a b) := tc_sym (p50711 a b)
theorem p50716 : (c7972 a b) * TCGen.eval a b TCGen.B = (c3348 a b) := tc_cong a b (p50715 a b) (p50581 a b) rfl
theorem p50717 : (c3348 a b) * TCGen.eval a b TCGen.b = (c7972 a b) := tc_inv a b (p50716 a b)
theorem p50718 : (c4278 a b) * TCGen.eval a b TCGen.a = (c9298 a b) := rfl
theorem p50719 : (c9298 a b) * TCGen.eval a b TCGen.A = (c4278 a b) := tc_inv a b (p50718 a b)
theorem p50721 : (c6714 a b) * TCGen.eval a b TCGen.a = (c3829 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c509 a b)) (p35460 a b)) (p4700 a b)) (p35663 a b)) (p46341 a b)) (p50670 a b)) (p49504 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c509 a b)) (p1431 a b)) (p19706 a b)) (p12868 a b)) (p39082 a b)) (p12654 a b)) rfl
theorem p50722 : (c3829 a b) * TCGen.eval a b TCGen.A = (c6714 a b) := tc_inv a b (p50721 a b)
theorem p50723 : (c8519 a b) * TCGen.eval a b TCGen.a = (c9299 a b) := rfl
theorem p50724 : (c9299 a b) * TCGen.eval a b TCGen.A = (c8519 a b) := tc_inv a b (p50723 a b)
theorem p50725 : (c9299 a b) * TCGen.eval a b TCGen.a = (c9300 a b) := rfl
theorem p50726 : (c9300 a b) * TCGen.eval a b TCGen.A = (c9299 a b) := tc_inv a b (p50725 a b)
theorem p50727 : (c9300 a b) * TCGen.eval a b TCGen.b = (c9301 a b) := rfl
theorem p50728 : (c9301 a b) * TCGen.eval a b TCGen.B = (c9300 a b) := tc_inv a b (p50727 a b)
theorem p50729 : (c9301 a b) * TCGen.eval a b TCGen.a = (c7971 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c509 a b)) (p35460 a b)) (p4700 a b)) (p35794 a b)) (p14788 a b)) (p44235 a b)) (p50723 a b)) (p50725 a b)) (p50727 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c509 a b)) (p1431 a b)) (p19706 a b)) (p12868 a b)) (p19699 a b)) (p2010 a b)) (p2008 a b)) (p39679 a b)) rfl
theorem p50730 : (c7971 a b) * TCGen.eval a b TCGen.A = (c9301 a b) := tc_inv a b (p50729 a b)
theorem p50731 : (c4334 a b) * TCGen.eval a b TCGen.a = (c7176 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c509 a b)) (p35460 a b)) (p4700 a b)) (p35663 a b)) (p27022 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c509 a b)) (p1431 a b)) (p14164 a b)) (p254 a b)) (p14175 a b)) (p14264 a b)) (p22720 a b)) (p5981 a b)) (p19651 a b)) (p11502 a b)) (p26980 a b)) (p30465 a b)) rfl
theorem p50732 : (c4334 a b) = (c7177 a b) := tc_col_i a b (p50731 a b) (p30462 a b) rfl
theorem p50733 : (c7177 a b) = (c4334 a b) := tc_sym (p50732 a b)
theorem p50734 : (c4334 a b) = (c7177 a b) := tc_sym (p50733 a b)
theorem p50735 : (c4334 a b) * TCGen.eval a b TCGen.a = (c7176 a b) := tc_cong a b (p50734 a b) (p30463 a b) rfl
theorem p50736 : (c7176 a b) * TCGen.eval a b TCGen.A = (c4334 a b) := tc_inv a b (p50735 a b)
theorem p50737 : (c9201 a b) * TCGen.eval a b TCGen.B = (c9302 a b) := rfl
theorem p50738 : (c9302 a b) * TCGen.eval a b TCGen.b = (c9201 a b) := tc_inv a b (p50737 a b)
theorem p50739 : (c9302 a b) * TCGen.eval a b TCGen.a = (c9303 a b) := rfl
theorem p50741 : (c9303 a b) * TCGen.eval a b TCGen.b = (c9304 a b) := rfl
theorem p50743 : (c9304 a b) * TCGen.eval a b TCGen.a = (c9305 a b) := rfl
theorem p50745 : (c9305 a b) * TCGen.eval a b TCGen.B = (c9306 a b) := rfl
theorem p50747 : (c9306 a b) * TCGen.eval a b TCGen.a = (c9307 a b) := rfl
theorem p50748 : (c9307 a b) * TCGen.eval a b TCGen.A = (c9306 a b) := tc_inv a b (p50747 a b)
theorem p50749 : (c9307 a b) * TCGen.eval a b TCGen.b = (c9308 a b) := rfl
theorem p50750 : (c9308 a b) * TCGen.eval a b TCGen.B = (c9307 a b) := tc_inv a b (p50749 a b)
theorem p50751 : (c9308 a b) * TCGen.eval a b TCGen.a = (c4374 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c509 a b)) (p35460 a b)) (p35647 a b)) (p50662 a b)) (p50737 a b)) (p50739 a b)) (p50741 a b)) (p50743 a b)) (p50745 a b)) (p50747 a b)) (p50749 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c509 a b)) (p14527 a b)) (p35107 a b)) (p35131 a b)) (p14618 a b)) (p35828 a b)) rfl
theorem p50752 : (c4374 a b) * TCGen.eval a b TCGen.A = (c9308 a b) := tc_inv a b (p50751 a b)
theorem p50753 : (c9208 a b) * TCGen.eval a b TCGen.a = (c9309 a b) := rfl
theorem p50754 : (c9309 a b) * TCGen.eval a b TCGen.A = (c9208 a b) := tc_inv a b (p50753 a b)
theorem p50755 : (c9309 a b) * TCGen.eval a b TCGen.b = (c9310 a b) := rfl
theorem p50756 : (c9310 a b) * TCGen.eval a b TCGen.B = (c9309 a b) := tc_inv a b (p50755 a b)
theorem p50757 : (c9310 a b) * TCGen.eval a b TCGen.A = (c9311 a b) := rfl
theorem p50759 : (c9311 a b) * TCGen.eval a b TCGen.b = (c9312 a b) := rfl
theorem p50760 : (c9312 a b) * TCGen.eval a b TCGen.B = (c9311 a b) := tc_inv a b (p50759 a b)
theorem p50761 : (c9312 a b) * TCGen.eval a b TCGen.a = (c4756 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c509 a b)) (p35460 a b)) (p35647 a b)) (p49976 a b)) (p49974 a b)) (p50753 a b)) (p50755 a b)) (p50757 a b)) (p50759 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c509 a b)) (p1431 a b)) (p1433 a b)) (p2010 a b)) (p2008 a b)) (p2006 a b)) (p21815 a b)) (p21817 a b)) rfl
theorem p50762 : (c4756 a b) * TCGen.eval a b TCGen.A = (c9312 a b) := tc_inv a b (p50761 a b)
theorem p50763 : (c9209 a b) * TCGen.eval a b TCGen.B = (c9313 a b) := rfl
theorem p50764 : (c9313 a b) * TCGen.eval a b TCGen.b = (c9209 a b) := tc_inv a b (p50763 a b)
theorem p50765 : (c9313 a b) * TCGen.eval a b TCGen.a = (c9314 a b) := rfl
theorem p50767 : (c9314 a b) * TCGen.eval a b TCGen.b = (c9315 a b) := rfl
theorem p50769 : (c9315 a b) * TCGen.eval a b TCGen.A = (c9316 a b) := rfl
theorem p50771 : (c9316 a b) * TCGen.eval a b TCGen.B = (c9317 a b) := rfl
theorem p50773 : (c9317 a b) * TCGen.eval a b TCGen.a = (c9318 a b) := rfl
theorem p50775 : (c9318 a b) * TCGen.eval a b TCGen.b = (c7229 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c509 a b)) (p35460 a b)) (p35647 a b)) (p49976 a b)) (p50763 a b)) (p50765 a b)) (p50767 a b)) (p50769 a b)) (p50771 a b)) (p50773 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c509 a b)) (p14527 a b)) (p257 a b)) (p14507 a b)) (p35339 a b)) (p35550 a b)) (p31213 a b)) rfl
theorem p50777 : (c9302 a b) * TCGen.eval a b TCGen.B = (c4352 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c509 a b)) (p35460 a b)) (p4699 a b)) (p35912 a b)) (p14590 a b)) (p50662 a b)) (p50737 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c509 a b)) (p14527 a b)) (p256 a b)) (p14163 a b)) (p19706 a b)) (p12869 a b)) (p42183 a b)) (p7131 a b)) (p43461 a b)) (p14876 a b)) rfl
theorem p50778 : (c4352 a b) * TCGen.eval a b TCGen.b = (c9302 a b) := tc_inv a b (p50777 a b)
theorem p50779 : (c3896 a b) * TCGen.eval a b TCGen.a = (c5251 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c510 a b)) (p1433 a b)) (p19700 a b)) (p12866 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c510 a b)) (p14164 a b)) (p254 a b)) (p14175 a b)) (p14264 a b)) (p14441 a b)) (p26884 a b)) (p8025 a b)) (p19675 a b)) rfl
theorem p50780 : (c5251 a b) * TCGen.eval a b TCGen.A = (c3896 a b) := tc_inv a b (p50779 a b)
theorem p50781 : (c6718 a b) * TCGen.eval a b TCGen.a = (c9174 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c510 a b)) (p1433 a b)) (p19700 a b)) (p39082 a b)) (p39075 a b)) (p27043 a b)) (p27045 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c510 a b)) (p1432 a b)) (p1430 a b)) (p35793 a b)) (p35663 a b)) (p50577 a b)) rfl
theorem p50782 : (c6718 a b) = (c9173 a b) := tc_col_i a b (p50781 a b) (p49506 a b) rfl
theorem p50783 : (c9173 a b) = (c6718 a b) := tc_sym (p50782 a b)
theorem p50784 : (c6718 a b) = (c9173 a b) := tc_sym (p50783 a b)
theorem p50785 : (c6718 a b) * TCGen.eval a b TCGen.a = (c9174 a b) := tc_cong a b (p50784 a b) (p49505 a b) rfl
theorem p50786 : (c9174 a b) * TCGen.eval a b TCGen.A = (c6718 a b) := tc_inv a b (p50785 a b)
theorem p50787 : (c6718 a b) = (c9173 a b) := tc_sym (p50783 a b)
theorem p50788 : (c6718 a b) * TCGen.eval a b TCGen.A = (c8753 a b) := tc_cong a b (p50787 a b) (p50671 a b) rfl
theorem p50789 : (c8753 a b) * TCGen.eval a b TCGen.a = (c6718 a b) := tc_inv a b (p50788 a b)
theorem p50790 : (c6718 a b) = (c9173 a b) := tc_sym (p50783 a b)
theorem p50791 : (c6717 a b) = (c6714 a b) := tc_col a b (p50790 a b) (p27046 a b) (p49504 a b)
theorem p50792 : (c6714 a b) = (c6717 a b) := tc_sym (p50791 a b)
theorem p50793 : (c6717 a b) = (c6714 a b) := tc_sym (p50792 a b)
theorem p50794 : (c6714 a b) = (c6717 a b) := tc_sym (p50793 a b)
theorem p50795 : (c6713 a b) = (c6716 a b) := tc_col a b (p50794 a b) (p26858 a b) (p27044 a b)
theorem p50796 : (c6716 a b) = (c6713 a b) := tc_sym (p50795 a b)
theorem p50797 : (c6714 a b) = (c6717 a b) := tc_sym (p50793 a b)
theorem p50798 : (c6714 a b) * TCGen.eval a b TCGen.B = (c6718 a b) := tc_cong a b (p50797 a b) (p27045 a b) rfl
theorem p50799 : (c6718 a b) * TCGen.eval a b TCGen.b = (c6714 a b) := tc_inv a b (p50798 a b)
theorem p50800 : (c6713 a b) = (c6716 a b) := tc_sym (p50796 a b)
theorem p50801 : (c6712 a b) = (c3830 a b) := tc_col a b (p50800 a b) (p26856 a b) (p39076 a b)
theorem p50802 : (c3830 a b) = (c6712 a b) := tc_sym (p50801 a b)
theorem p50803 : (c6712 a b) = (c3830 a b) := tc_sym (p50802 a b)
theorem p50804 : (c3830 a b) = (c6712 a b) := tc_sym (p50803 a b)
theorem p50805 : (c3830 a b) * TCGen.eval a b TCGen.a = (c6713 a b) := tc_cong a b (p50804 a b) (p26855 a b) rfl
theorem p50806 : (c6713 a b) * TCGen.eval a b TCGen.A = (c3830 a b) := tc_inv a b (p50805 a b)
theorem p50807 : (c3830 a b) = (c6712 a b) := tc_sym (p50803 a b)
theorem p50808 : (c3831 a b) = (c4421 a b) := tc_col a b (p50807 a b) (p12655 a b) (p26854 a b)
theorem p50809 : (c4421 a b) = (c3831 a b) := tc_sym (p50808 a b)
theorem p50810 : (c3831 a b) = (c4421 a b) := tc_sym (p50809 a b)
theorem p50811 : (c3832 a b) = (c6378 a b) := tc_col a b (p50810 a b) (p12657 a b) (p25374 a b)
theorem p50812 : (c6378 a b) = (c3832 a b) := tc_sym (p50811 a b)
theorem p50813 : (c3831 a b) = (c4421 a b) := tc_sym (p50809 a b)
theorem p50814 : (c4409 a b) = (c3728 a b) := tc_col a b (p50813 a b) (p39069 a b) (p31969 a b)
theorem p50815 : (c3728 a b) = (c4409 a b) := tc_sym (p50814 a b)
theorem p50816 : (c4409 a b) = (c3728 a b) := tc_sym (p50815 a b)
theorem p50817 : (c3831 a b) = (c4421 a b) := tc_sym (p50809 a b)
theorem p50818 : (c3831 a b) * TCGen.eval a b TCGen.B = (c3896 a b) := tc_cong a b (p50817 a b) (p19691 a b) rfl
theorem p50819 : (c3896 a b) * TCGen.eval a b TCGen.b = (c3831 a b) := tc_inv a b (p50818 a b)
theorem p50820 : (c3832 a b) = (c6378 a b) := tc_sym (p50812 a b)
theorem p50821 : (c4408 a b) = (c3727 a b) := tc_col a b (p50820 a b) (p39063 a b) (p36029 a b)
theorem p50822 : (c3727 a b) = (c4408 a b) := tc_sym (p50821 a b)
theorem p50823 : (c4408 a b) = (c3727 a b) := tc_sym (p50822 a b)
theorem p50824 : (c3832 a b) = (c6378 a b) := tc_sym (p50812 a b)
theorem p50825 : (c9086 a b) = (c5411 a b) := tc_col a b (p50824 a b) (p48843 a b) (p44725 a b)
theorem p50826 : (c5411 a b) = (c9086 a b) := tc_sym (p50825 a b)
theorem p50827 : (c9086 a b) = (c5411 a b) := tc_sym (p50826 a b)
theorem p50828 : (c3728 a b) = (c4409 a b) := tc_sym (p50816 a b)
theorem p50829 : (c3728 a b) * TCGen.eval a b TCGen.a = (c3831 a b) := tc_cong a b (p50828 a b) (p39070 a b) rfl
theorem p50830 : (c3831 a b) * TCGen.eval a b TCGen.A = (c3728 a b) := tc_inv a b (p50829 a b)
theorem p50831 : (c3728 a b) = (c4409 a b) := tc_sym (p50816 a b)
theorem p50832 : (c3728 a b) * TCGen.eval a b TCGen.B = (c6057 a b) := tc_cong a b (p50831 a b) (p36779 a b) rfl
theorem p50833 : (c6057 a b) * TCGen.eval a b TCGen.b = (c3728 a b) := tc_inv a b (p50832 a b)
theorem p50834 : (c3727 a b) = (c4408 a b) := tc_sym (p50823 a b)
theorem p50835 : (c3727 a b) * TCGen.eval a b TCGen.A = (c3832 a b) := tc_cong a b (p50834 a b) (p39064 a b) rfl
theorem p50836 : (c3832 a b) * TCGen.eval a b TCGen.a = (c3727 a b) := tc_inv a b (p50835 a b)
theorem p50837 : (c3727 a b) = (c4408 a b) := tc_sym (p50823 a b)
theorem p50838 : (c3726 a b) = (c8189 a b) := tc_col a b (p50837 a b) (p12343 a b) (p41832 a b)
theorem p50839 : (c8189 a b) = (c3726 a b) := tc_sym (p50838 a b)
theorem p50840 : (c3727 a b) = (c4408 a b) := tc_sym (p50823 a b)
theorem p50841 : (c3727 a b) * TCGen.eval a b TCGen.B = (c3610 a b) := tc_cong a b (p50840 a b) (p36701 a b) rfl
theorem p50842 : (c3610 a b) * TCGen.eval a b TCGen.b = (c3727 a b) := tc_inv a b (p50841 a b)
theorem p50843 : (c5411 a b) = (c9086 a b) := tc_sym (p50827 a b)
theorem p50844 : (c5409 a b) = (c9085 a b) := tc_col a b (p50843 a b) (p20989 a b) (p48841 a b)
theorem p50845 : (c9085 a b) = (c5409 a b) := tc_sym (p50844 a b)
theorem p50846 : (c5411 a b) = (c9086 a b) := tc_sym (p50827 a b)
theorem p50847 : (c5411 a b) * TCGen.eval a b TCGen.b = (c3832 a b) := tc_cong a b (p50846 a b) (p48842 a b) rfl
theorem p50848 : (c3832 a b) * TCGen.eval a b TCGen.B = (c5411 a b) := tc_inv a b (p50847 a b)
theorem p50849 : (c3726 a b) = (c8189 a b) := tc_sym (p50839 a b)
theorem p50850 : (c8191 a b) = (c5149 a b) := tc_col a b (p50849 a b) (p41839 a b) (p41834 a b)
theorem p50851 : (c5149 a b) = (c8191 a b) := tc_sym (p50850 a b)
theorem p50852 : (c8191 a b) = (c5149 a b) := tc_sym (p50851 a b)
theorem p50853 : (c5409 a b) = (c9085 a b) := tc_sym (p50845 a b)
theorem p50854 : (c5409 a b) * TCGen.eval a b TCGen.B = (c9084 a b) := tc_cong a b (p50853 a b) (p48839 a b) rfl
theorem p50855 : (c9084 a b) * TCGen.eval a b TCGen.b = (c5409 a b) := tc_inv a b (p50854 a b)
theorem p50856 : (c5149 a b) = (c8191 a b) := tc_sym (p50852 a b)
theorem p50857 : (c5150 a b) = (c8192 a b) := tc_col a b (p50856 a b) (p18154 a b) (p41841 a b)
theorem p50858 : (c8192 a b) = (c5150 a b) := tc_sym (p50857 a b)
theorem p50859 : (c5149 a b) = (c8191 a b) := tc_sym (p50852 a b)
theorem p50860 : (c5149 a b) * TCGen.eval a b TCGen.A = (c3726 a b) := tc_cong a b (p50859 a b) (p41840 a b) rfl
theorem p50861 : (c3726 a b) * TCGen.eval a b TCGen.a = (c5149 a b) := tc_inv a b (p50860 a b)
theorem p50862 : (c5150 a b) = (c8192 a b) := tc_sym (p50858 a b)
theorem p50863 : (c5150 a b) * TCGen.eval a b TCGen.B = (c8193 a b) := tc_cong a b (p50862 a b) (p41843 a b) rfl
theorem p50864 : (c8193 a b) * TCGen.eval a b TCGen.b = (c5150 a b) := tc_inv a b (p50863 a b)
theorem p50865 : (c3847 a b) * TCGen.eval a b TCGen.a = (c9319 a b) := rfl
theorem p50866 : (c9319 a b) * TCGen.eval a b TCGen.A = (c3847 a b) := tc_inv a b (p50865 a b)
theorem p50867 : (c9319 a b) * TCGen.eval a b TCGen.a = (c9320 a b) := rfl
theorem p50868 : (c9320 a b) * TCGen.eval a b TCGen.A = (c9319 a b) := tc_inv a b (p50867 a b)
theorem p50869 : (c9320 a b) * TCGen.eval a b TCGen.b = (c8124 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c510 a b)) (p1433 a b)) (p19700 a b)) (p12867 a b)) (p12869 a b)) (p12871 a b)) (p50865 a b)) (p50867 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c510 a b)) (p14164 a b)) (p254 a b)) (p14175 a b)) (p14235 a b)) (p14511 a b)) (p14649 a b)) (p14816 a b)) (p46308 a b)) rfl
theorem p50870 : (c8124 a b) * TCGen.eval a b TCGen.B = (c9320 a b) := tc_inv a b (p50869 a b)
theorem p50871 : (c6359 a b) * TCGen.eval a b TCGen.a = (c4353 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c510 a b)) (p1433 a b)) (p19700 a b)) (p12867 a b)) (p43465 a b)) (p8038 a b)) (p25161 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c510 a b)) (p1432 a b)) (p1430 a b)) (p35793 a b)) (p4701 a b)) (p35647 a b)) (p49976 a b)) (p50579 a b)) (p49950 a b)) (p50687 a b)) rfl
theorem p50872 : (c6359 a b) = (c9199 a b) := tc_col_i a b (p50871 a b) (p50683 a b) rfl
theorem p50873 : (c9199 a b) = (c6359 a b) := tc_sym (p50872 a b)
theorem p50874 : (c6359 a b) = (c9199 a b) := tc_sym (p50873 a b)
theorem p50875 : (c6359 a b) * TCGen.eval a b TCGen.a = (c4353 a b) := tc_cong a b (p50874 a b) (p50684 a b) rfl
theorem p50876 : (c4353 a b) * TCGen.eval a b TCGen.A = (c6359 a b) := tc_inv a b (p50875 a b)
theorem p50877 : (c6359 a b) = (c9199 a b) := tc_sym (p50873 a b)
theorem p50878 : (c6362 a b) = (c758 a b) := tc_col a b (p50877 a b) (p25169 a b) (p49944 a b)
theorem p50879 : (c758 a b) = (c6362 a b) := tc_sym (p50878 a b)
theorem p50880 : (c6362 a b) = (c758 a b) := tc_sym (p50879 a b)
theorem p50881 : (c758 a b) = (c6362 a b) := tc_sym (p50880 a b)
theorem p50882 : (c758 a b) * TCGen.eval a b TCGen.b = (c6359 a b) := tc_cong a b (p50881 a b) (p25170 a b) rfl
theorem p50883 : (c6359 a b) * TCGen.eval a b TCGen.B = (c758 a b) := tc_inv a b (p50882 a b)
theorem p50884 : (c758 a b) = (c6362 a b) := tc_sym (p50880 a b)
theorem p50885 : (c758 a b) * TCGen.eval a b TCGen.B = (c6361 a b) := tc_cong a b (p50884 a b) (p25171 a b) rfl
theorem p50886 : (c6361 a b) * TCGen.eval a b TCGen.b = (c758 a b) := tc_inv a b (p50885 a b)
theorem p50887 : (c5251 a b) * TCGen.eval a b TCGen.b = (c9321 a b) := rfl
theorem p50888 : (c9321 a b) * TCGen.eval a b TCGen.B = (c5251 a b) := tc_inv a b (p50887 a b)
theorem p50889 : (c9321 a b) * TCGen.eval a b TCGen.A = (c9322 a b) := rfl
theorem p50890 : (c9322 a b) * TCGen.eval a b TCGen.a = (c9321 a b) := tc_inv a b (p50889 a b)
theorem p50891 : (c9322 a b) * TCGen.eval a b TCGen.a = (c5581 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c510 a b)) (p1433 a b)) (p19700 a b)) (p12866 a b)) (p12864 a b)) (p12863 a b)) (p50779 a b)) (p50887 a b)) (p50889 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c510 a b)) (p1433 a b)) (p2010 a b)) (p2008 a b)) (p39679 a b)) (p39680 a b)) (p2006 a b)) (p21807 a b)) rfl
theorem p50892 : (c9321 a b) = (c5581 a b) := tc_col a b rfl (p50890 a b) (p50891 a b)
theorem p50893 : (c5581 a b) = (c9321 a b) := tc_sym (p50892 a b)
theorem p50894 : (c9321 a b) = (c5581 a b) := tc_sym (p50893 a b)
theorem p50895 : (c5581 a b) = (c9321 a b) := tc_sym (p50894 a b)
theorem p50896 : (c5581 a b) * TCGen.eval a b TCGen.A = (c9322 a b) := tc_cong a b (p50895 a b) (p50889 a b) rfl
theorem p50897 : (c9322 a b) * TCGen.eval a b TCGen.a = (c5581 a b) := tc_inv a b (p50896 a b)
theorem p50898 : (c5581 a b) = (c9321 a b) := tc_sym (p50894 a b)
theorem p50899 : (c5581 a b) * TCGen.eval a b TCGen.B = (c5251 a b) := tc_cong a b (p50898 a b) (p50888 a b) rfl
theorem p50900 : (c5251 a b) * TCGen.eval a b TCGen.b = (c5581 a b) := tc_inv a b (p50899 a b)
theorem p50901 : (c9319 a b) * TCGen.eval a b TCGen.b = (c9323 a b) := rfl
theorem p50903 : (c9323 a b) * TCGen.eval a b TCGen.a = (c9240 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c511 a b)) (p19700 a b)) (p12867 a b)) (p12869 a b)) (p12871 a b)) (p50865 a b)) (p50901 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c511 a b)) (p2010 a b)) (p2008 a b)) (p39679 a b)) (p50290 a b)) (p50288 a b)) rfl
theorem p50904 : (c9240 a b) * TCGen.eval a b TCGen.A = (c9323 a b) := tc_inv a b (p50903 a b)
theorem p50905 : (c6219 a b) * TCGen.eval a b TCGen.a = (c633 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c511 a b)) (p19700 a b)) (p12866 a b)) (p50819 a b)) (p12657 a b)) (p12659 a b)) (p24687 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c511 a b)) (p2010 a b)) (p14553 a b)) (p2187 a b)) (p14564 a b)) (p2330 a b)) rfl
theorem p50906 : (c6219 a b) = (c5404 a b) := tc_col_i a b (p50905 a b) (p20773 a b) rfl
theorem p50907 : (c5404 a b) = (c6219 a b) := tc_sym (p50906 a b)
theorem p50908 : (c6219 a b) = (c5404 a b) := tc_sym (p50907 a b)
theorem p50909 : (c5404 a b) = (c6219 a b) := tc_sym (p50908 a b)
theorem p50910 : (c5413 a b) = (c6218 a b) := tc_col a b (p50909 a b) (p20999 a b) (p24685 a b)
theorem p50911 : (c6218 a b) = (c5413 a b) := tc_sym (p50910 a b)
theorem p50912 : (c5404 a b) = (c6219 a b) := tc_sym (p50908 a b)
theorem p50913 : (c5411 a b) = (c9089 a b) := tc_col a b (p50912 a b) (p21002 a b) (p48851 a b)
theorem p50914 : (c9089 a b) = (c5411 a b) := tc_sym (p50913 a b)
theorem p50915 : (c5404 a b) = (c6219 a b) := tc_sym (p50908 a b)
theorem p50916 : (c5419 a b) = (c2444 a b) := tc_col a b (p50915 a b) (p21016 a b) (p24686 a b)
theorem p50917 : (c2444 a b) = (c5419 a b) := tc_sym (p50916 a b)
theorem p50918 : (c5419 a b) = (c2444 a b) := tc_sym (p50917 a b)
theorem p50919 : (c5413 a b) = (c6218 a b) := tc_sym (p50911 a b)
theorem p50920 : (c9157 a b) = (c6217 a b) := tc_col a b (p50919 a b) (p49415 a b) (p24683 a b)
theorem p50921 : (c6217 a b) = (c9157 a b) := tc_sym (p50920 a b)
theorem p50922 : (c9157 a b) = (c6217 a b) := tc_sym (p50921 a b)
theorem p50923 : (c5411 a b) = (c9089 a b) := tc_sym (p50914 a b)
theorem p50924 : (c5409 a b) = (c9088 a b) := tc_col a b (p50923 a b) (p20989 a b) (p48849 a b)
theorem p50925 : (c9088 a b) = (c5409 a b) := tc_sym (p50924 a b)
theorem p50926 : (c2444 a b) = (c5419 a b) := tc_sym (p50918 a b)
theorem p50927 : (c2263 a b) = (c5420 a b) := tc_col a b (p50926 a b) (p7995 a b) (p21018 a b)
theorem p50928 : (c5420 a b) = (c2263 a b) := tc_sym (p50927 a b)
theorem p50929 : (c2444 a b) = (c5419 a b) := tc_sym (p50918 a b)
theorem p50930 : (c2444 a b) * TCGen.eval a b TCGen.b = (c5404 a b) := tc_cong a b (p50929 a b) (p21017 a b) rfl
theorem p50931 : (c5404 a b) * TCGen.eval a b TCGen.B = (c2444 a b) := tc_inv a b (p50930 a b)
theorem p50932 : (c6217 a b) = (c9157 a b) := tc_sym (p50922 a b)
theorem p50933 : (c6217 a b) * TCGen.eval a b TCGen.a = (c9158 a b) := tc_cong a b (p50932 a b) (p49417 a b) rfl
theorem p50934 : (c9158 a b) * TCGen.eval a b TCGen.A = (c6217 a b) := tc_inv a b (p50933 a b)
theorem p50935 : (c6217 a b) = (c9157 a b) := tc_sym (p50922 a b)
theorem p50936 : (c6217 a b) * TCGen.eval a b TCGen.b = (c5413 a b) := tc_cong a b (p50935 a b) (p49416 a b) rfl
theorem p50937 : (c5413 a b) * TCGen.eval a b TCGen.B = (c6217 a b) := tc_inv a b (p50936 a b)
theorem p50938 : (c5409 a b) = (c9088 a b) := tc_sym (p50925 a b)
theorem p50939 : (c5403 a b) = (c9087 a b) := tc_col a b (p50938 a b) (p20985 a b) (p48847 a b)
theorem p50940 : (c9087 a b) = (c5403 a b) := tc_sym (p50939 a b)
theorem p50941 : (c2263 a b) = (c5420 a b) := tc_sym (p50928 a b)
theorem p50942 : (c855 a b) = (c5421 a b) := tc_col a b (p50941 a b) (p8008 a b) (p21020 a b)
theorem p50943 : (c5421 a b) = (c855 a b) := tc_sym (p50942 a b)
theorem p50944 : (c5403 a b) = (c9087 a b) := tc_sym (p50940 a b)
theorem p50945 : (c5403 a b) * TCGen.eval a b TCGen.b = (c2454 a b) := tc_cong a b (p50944 a b) (p48845 a b) rfl
theorem p50946 : (c2454 a b) * TCGen.eval a b TCGen.B = (c5403 a b) := tc_inv a b (p50945 a b)
theorem p50947 : (c855 a b) = (c5421 a b) := tc_sym (p50943 a b)
theorem p50948 : (c720 a b) = (c5422 a b) := tc_col a b (p50947 a b) (p18239 a b) (p21022 a b)
theorem p50949 : (c5422 a b) = (c720 a b) := tc_sym (p50948 a b)
theorem p50950 : (c720 a b) = (c5422 a b) := tc_sym (p50949 a b)
theorem p50951 : (c719 a b) = (c5423 a b) := tc_col a b (p50950 a b) (p2136 a b) (p21024 a b)
theorem p50952 : (c5423 a b) = (c719 a b) := tc_sym (p50951 a b)
theorem p50953 : (c719 a b) = (c5423 a b) := tc_sym (p50952 a b)
theorem p50954 : (c2309 a b) = (c5424 a b) := tc_col a b (p50953 a b) (p18268 a b) (p21026 a b)
theorem p50955 : (c5424 a b) = (c2309 a b) := tc_sym (p50954 a b)
theorem p50956 : (c2309 a b) = (c5424 a b) := tc_sym (p50955 a b)
theorem p50957 : (c2640 a b) = (c5425 a b) := tc_col a b (p50956 a b) (p18270 a b) (p21028 a b)
theorem p50958 : (c5425 a b) = (c2640 a b) := tc_sym (p50957 a b)
theorem p50959 : (c2640 a b) = (c5425 a b) := tc_sym (p50958 a b)
theorem p50960 : (c2641 a b) = (c5426 a b) := tc_col a b (p50959 a b) (p8687 a b) (p21030 a b)
theorem p50961 : (c5426 a b) = (c2641 a b) := tc_sym (p50960 a b)
theorem p50962 : (c2641 a b) = (c5426 a b) := tc_sym (p50961 a b)
theorem p50963 : (c2641 a b) * TCGen.eval a b TCGen.A = (c6063 a b) := tc_cong a b (p50962 a b) (p49641 a b) rfl
theorem p50964 : (c6063 a b) * TCGen.eval a b TCGen.a = (c2641 a b) := tc_inv a b (p50963 a b)
theorem p50965 : (c2641 a b) = (c5426 a b) := tc_sym (p50961 a b)
theorem p50966 : (c2642 a b) = (c5488 a b) := tc_col a b (p50965 a b) (p8689 a b) (p21437 a b)
theorem p50967 : (c5488 a b) = (c2642 a b) := tc_sym (p50966 a b)
theorem p50968 : (c2641 a b) = (c5426 a b) := tc_sym (p50961 a b)
theorem p50969 : (c2641 a b) * TCGen.eval a b TCGen.B = (c774 a b) := tc_cong a b (p50968 a b) (p21032 a b) rfl
theorem p50970 : (c774 a b) * TCGen.eval a b TCGen.b = (c2641 a b) := tc_inv a b (p50969 a b)
theorem p50971 : (c2642 a b) = (c5488 a b) := tc_sym (p50967 a b)
theorem p50972 : (c2642 a b) * TCGen.eval a b TCGen.b = (c5487 a b) := tc_cong a b (p50971 a b) (p21435 a b) rfl
theorem p50973 : (c5487 a b) * TCGen.eval a b TCGen.B = (c2642 a b) := tc_inv a b (p50972 a b)
theorem p50974 : (c2251 a b) * TCGen.eval a b TCGen.a = (c9324 a b) := rfl
theorem p50975 : (c9324 a b) * TCGen.eval a b TCGen.A = (c2251 a b) := tc_inv a b (p50974 a b)
theorem p50976 : (c9324 a b) * TCGen.eval a b TCGen.a = (c9325 a b) := rfl
theorem p50977 : (c9325 a b) * TCGen.eval a b TCGen.A = (c9324 a b) := tc_inv a b (p50976 a b)
theorem p50978 : (c9325 a b) * TCGen.eval a b TCGen.b = (c7358 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c511 a b)) (p19700 a b)) (p12867 a b)) (p12869 a b)) (p42183 a b)) (p50974 a b)) (p50976 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c511 a b)) (p2010 a b)) (p14553 a b)) (p2187 a b)) (p20753 a b)) (p20755 a b)) (p36105 a b)) (p10812 a b)) (p48450 a b)) (p32214 a b)) rfl
theorem p50979 : (c7358 a b) * TCGen.eval a b TCGen.B = (c9325 a b) := tc_inv a b (p50978 a b)
theorem p50980 : (c9325 a b) * TCGen.eval a b TCGen.B = (c9326 a b) := rfl
theorem p50981 : (c9326 a b) * TCGen.eval a b TCGen.b = (c9325 a b) := tc_inv a b (p50980 a b)
theorem p50982 : (c9326 a b) * TCGen.eval a b TCGen.B = (c7357 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c511 a b)) (p19700 a b)) (p12867 a b)) (p43465 a b)) (p7132 a b)) (p50974 a b)) (p50976 a b)) (p50980 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c511 a b)) (p1435 a b)) (p2020 a b)) (p2187 a b)) (p20753 a b)) (p36096 a b)) (p9885 a b)) (p10812 a b)) (p48450 a b)) rfl
theorem p50983 : (c7357 a b) * TCGen.eval a b TCGen.b = (c9326 a b) := tc_inv a b (p50982 a b)
theorem p50984 : (c5251 a b) * TCGen.eval a b TCGen.B = (c9327 a b) := rfl
theorem p50985 : (c9327 a b) * TCGen.eval a b TCGen.b = (c5251 a b) := tc_inv a b (p50984 a b)
theorem p50986 : (c9327 a b) * TCGen.eval a b TCGen.a = (c9328 a b) := rfl
theorem p50987 : (c9328 a b) * TCGen.eval a b TCGen.A = (c9327 a b) := tc_inv a b (p50986 a b)
theorem p50988 : (c9328 a b) * TCGen.eval a b TCGen.b = (c9329 a b) := rfl
theorem p50989 : (c9329 a b) * TCGen.eval a b TCGen.B = (c9328 a b) := tc_inv a b (p50988 a b)
theorem p50990 : (c9329 a b) * TCGen.eval a b TCGen.a = (c9330 a b) := rfl
theorem p50991 : (c9330 a b) * TCGen.eval a b TCGen.A = (c9329 a b) := tc_inv a b (p50990 a b)
theorem p50992 : (c9330 a b) * TCGen.eval a b TCGen.B = (c8749 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c511 a b)) (p19700 a b)) (p12866 a b)) (p50779 a b)) (p50984 a b)) (p50986 a b)) (p50988 a b)) (p50990 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c511 a b)) (p1435 a b)) (p2068 a b)) (p2066 a b)) (p34259 a b)) (p4031 a b)) (p43168 a b)) (p3795 a b)) (p46248 a b)) rfl
theorem p50993 : (c8749 a b) * TCGen.eval a b TCGen.b = (c9330 a b) := tc_inv a b (p50992 a b)
theorem p50994 : (c937 a b) * TCGen.eval a b TCGen.b = (c9331 a b) := rfl
theorem p50995 : (c9331 a b) * TCGen.eval a b TCGen.B = (c937 a b) := tc_inv a b (p50994 a b)
theorem p50996 : (c9331 a b) * TCGen.eval a b TCGen.A = (c9332 a b) := rfl
theorem p50997 : (c9332 a b) * TCGen.eval a b TCGen.a = (c9331 a b) := tc_inv a b (p50996 a b)
theorem p50998 : (c9332 a b) * TCGen.eval a b TCGen.b = (c9333 a b) := rfl
theorem p51000 : (c9333 a b) * TCGen.eval a b TCGen.a = (c9334 a b) := rfl
theorem p51002 : (c9334 a b) * TCGen.eval a b TCGen.b = (c9335 a b) := rfl
theorem p51004 : (c9335 a b) * TCGen.eval a b TCGen.A = (c9281 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c511 a b)) (p19700 a b)) (p12866 a b)) (p12864 a b)) (p8031 a b)) (p2802 a b)) (p50994 a b)) (p50996 a b)) (p50998 a b)) (p51000 a b)) (p51002 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c511 a b)) (p2010 a b)) (p14675 a b)) (p49165 a b)) (p50645 a b)) (p50643 a b)) rfl
theorem p51005 : (c9281 a b) * TCGen.eval a b TCGen.a = (c9335 a b) := tc_inv a b (p51004 a b)
theorem p51006 : (c6713 a b) * TCGen.eval a b TCGen.b = (c9336 a b) := rfl
theorem p51007 : (c9336 a b) * TCGen.eval a b TCGen.B = (c6713 a b) := tc_inv a b (p51006 a b)
theorem p51008 : (c9336 a b) * TCGen.eval a b TCGen.b = (c9337 a b) := rfl
theorem p51009 : (c9337 a b) * TCGen.eval a b TCGen.B = (c9336 a b) := tc_inv a b (p51008 a b)
theorem p51010 : (c9337 a b) * TCGen.eval a b TCGen.b = (c747 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c511 a b)) (p19700 a b)) (p12866 a b)) (p50819 a b)) (p12656 a b)) (p50805 a b)) (p51006 a b)) (p51008 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c511 a b)) (p2010 a b)) (p14553 a b)) (p2019 a b)) (p2068 a b)) (p2066 a b)) (p2064 a b)) (p45188 a b)) (p2207 a b)) rfl
theorem p51011 : (c747 a b) * TCGen.eval a b TCGen.B = (c9337 a b) := tc_inv a b (p51010 a b)
theorem p51012 : (c9327 a b) * TCGen.eval a b TCGen.B = (c9338 a b) := rfl
theorem p51013 : (c9338 a b) * TCGen.eval a b TCGen.b = (c9327 a b) := tc_inv a b (p51012 a b)
theorem p51014 : (c9338 a b) * TCGen.eval a b TCGen.B = (c5581 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c511 a b)) (p19700 a b)) (p39082 a b)) (p12655 a b)) (p50818 a b)) (p50779 a b)) (p50984 a b)) (p51012 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c511 a b)) (p1435 a b)) (p2020 a b)) (p14552 a b)) (p2008 a b)) (p14546 a b)) (p2012 a b)) (p2003 a b)) (p21807 a b)) rfl
theorem p51015 : (c5581 a b) * TCGen.eval a b TCGen.b = (c9338 a b) := tc_inv a b (p51014 a b)
theorem p51016 : (c1341 a b) * TCGen.eval a b TCGen.a = (c9339 a b) := rfl
theorem p51017 : (c9339 a b) * TCGen.eval a b TCGen.A = (c1341 a b) := tc_inv a b (p51016 a b)
theorem p51018 : (c9339 a b) * TCGen.eval a b TCGen.a = (c5827 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c512 a b)) (p1769 a b)) (p1810 a b)) (p19236 a b)) (p2066 a b)) (p20659 a b)) (p38496 a b)) (p4320 a b)) (p4030 a b)) (p51016 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c512 a b)) (p2020 a b)) (p2187 a b)) (p20753 a b)) (p19341 a b)) (p36047 a b)) (p36109 a b)) rfl
theorem p51019 : (c5827 a b) * TCGen.eval a b TCGen.A = (c9339 a b) := tc_inv a b (p51018 a b)
theorem p51020 : (c3483 a b) * TCGen.eval a b TCGen.a = (c9340 a b) := rfl
theorem p51021 : (c9340 a b) * TCGen.eval a b TCGen.A = (c3483 a b) := tc_inv a b (p51020 a b)
theorem p51022 : (c9340 a b) * TCGen.eval a b TCGen.b = (c9241 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c512 a b)) (p1769 a b)) (p1810 a b)) (p1812 a b)) (p1814 a b)) (p3606 a b)) (p2921 a b)) (p3704 a b)) (p10944 a b)) (p11226 a b)) (p51020 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c512 a b)) (p1436 a b)) (p2010 a b)) (p2008 a b)) (p39679 a b)) (p50290 a b)) rfl
theorem p51023 : (c9241 a b) * TCGen.eval a b TCGen.B = (c9340 a b) := tc_inv a b (p51022 a b)
theorem p51024 : (c9340 a b) * TCGen.eval a b TCGen.B = (c9341 a b) := rfl
theorem p51025 : (c9341 a b) * TCGen.eval a b TCGen.b = (c9340 a b) := tc_inv a b (p51024 a b)
theorem p51026 : (c9341 a b) * TCGen.eval a b TCGen.B = (c7971 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c512 a b)) (p1769 a b)) (p1810 a b)) (p1818 a b)) (p3610 a b)) (p3606 a b)) (p2921 a b)) (p37099 a b)) (p37101 a b)) (p11226 a b)) (p51020 a b)) (p51024 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c512 a b)) (p2020 a b)) (p14552 a b)) (p2008 a b)) (p39679 a b)) rfl
theorem p51027 : (c7971 a b) * TCGen.eval a b TCGen.b = (c9341 a b) := tc_inv a b (p51026 a b)
theorem p51028 : (c5747 a b) * TCGen.eval a b TCGen.a = (c8703 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c512 a b)) (p1769 a b)) (p324 a b)) (p249 a b)) (p1747 a b)) (p1749 a b)) (p6419 a b)) (p6449 a b)) (p22551 a b)) (p22851 a b)) (p23080 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c512 a b)) (p2020 a b)) (p2187 a b)) (p14564 a b)) (p20775 a b)) (p45612 a b)) rfl
theorem p51029 : (c8703 a b) * TCGen.eval a b TCGen.A = (c5747 a b) := tc_inv a b (p51028 a b)
theorem p51030 : (c4892 a b) * TCGen.eval a b TCGen.a = (c1079 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c513 a b)) (p15901 a b)) (p1418 a b)) (p12715 a b)) (p12737 a b)) (p47616 a b)) (p50525 a b)) (p16745 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c513 a b)) (p1441 a b)) (p1443 a b)) (p38926 a b)) (p38955 a b)) rfl
theorem p51031 : (c4892 a b) = (c1078 a b) := tc_col_i a b (p51030 a b) (p3195 a b) rfl
theorem p51032 : (c1078 a b) = (c4892 a b) := tc_sym (p51031 a b)
theorem p51033 : (c4892 a b) = (c1078 a b) := tc_sym (p51032 a b)
theorem p51034 : (c1078 a b) = (c4892 a b) := tc_sym (p51033 a b)
theorem p51035 : (c4926 a b) = (c4891 a b) := tc_col a b (p51034 a b) (p16828 a b) (p16746 a b)
theorem p51036 : (c4891 a b) = (c4926 a b) := tc_sym (p51035 a b)
theorem p51037 : (c4926 a b) = (c4891 a b) := tc_sym (p51036 a b)
theorem p51038 : (c1078 a b) = (c4892 a b) := tc_sym (p51033 a b)
theorem p51039 : (c4826 a b) = (c4893 a b) := tc_col a b (p51038 a b) (p16540 a b) (p16747 a b)
theorem p51040 : (c4893 a b) = (c4826 a b) := tc_sym (p51039 a b)
theorem p51041 : (c4891 a b) = (c4926 a b) := tc_sym (p51037 a b)
theorem p51042 : (c4891 a b) * TCGen.eval a b TCGen.a = (c1078 a b) := tc_cong a b (p51041 a b) (p16827 a b) rfl
theorem p51043 : (c1078 a b) * TCGen.eval a b TCGen.A = (c4891 a b) := tc_inv a b (p51042 a b)
theorem p51044 : (c4891 a b) = (c4926 a b) := tc_sym (p51037 a b)
theorem p51045 : (c9139 a b) = (c4925 a b) := tc_col a b (p51044 a b) (p50424 a b) (p16826 a b)
theorem p51046 : (c4925 a b) = (c9139 a b) := tc_sym (p51045 a b)
theorem p51047 : (c9139 a b) = (c4925 a b) := tc_sym (p51046 a b)
theorem p51048 : (c4826 a b) = (c4893 a b) := tc_sym (p51040 a b)
theorem p51049 : (c4873 a b) = (c4844 a b) := tc_col a b (p51048 a b) (p16697 a b) (p16749 a b)
theorem p51050 : (c4844 a b) = (c4873 a b) := tc_sym (p51049 a b)
theorem p51051 : (c4873 a b) = (c4844 a b) := tc_sym (p51050 a b)
theorem p51052 : (c4826 a b) = (c4893 a b) := tc_sym (p51040 a b)
theorem p51053 : (c4869 a b) = (c5329 a b) := tc_col a b (p51052 a b) (p16685 a b) (p31118 a b)
theorem p51054 : (c5329 a b) = (c4869 a b) := tc_sym (p51053 a b)
theorem p51055 : (c4925 a b) = (c9139 a b) := tc_sym (p51047 a b)
theorem p51056 : (c4924 a b) = (c9254 a b) := tc_col a b (p51055 a b) (p16824 a b) (p50540 a b)
theorem p51057 : (c9254 a b) = (c4924 a b) := tc_sym (p51056 a b)
theorem p51058 : (c4925 a b) = (c9139 a b) := tc_sym (p51047 a b)
theorem p51059 : (c4925 a b) * TCGen.eval a b TCGen.A = (c9138 a b) := tc_cong a b (p51058 a b) (p49366 a b) rfl
theorem p51060 : (c9138 a b) * TCGen.eval a b TCGen.a = (c4925 a b) := tc_inv a b (p51059 a b)
theorem p51061 : (c4925 a b) = (c9139 a b) := tc_sym (p51047 a b)
theorem p51062 : (c4925 a b) * TCGen.eval a b TCGen.b = (c4891 a b) := tc_cong a b (p51061 a b) (p50425 a b) rfl
theorem p51063 : (c4891 a b) * TCGen.eval a b TCGen.B = (c4925 a b) := tc_inv a b (p51062 a b)
theorem p51064 : (c4844 a b) = (c4873 a b) := tc_sym (p51051 a b)
theorem p51065 : (c2063 a b) = (c7818 a b) := tc_col a b (p51064 a b) (p31103 a b) (p37417 a b)
theorem p51066 : (c7818 a b) = (c2063 a b) := tc_sym (p51065 a b)
theorem p51067 : (c4844 a b) = (c4873 a b) := tc_sym (p51051 a b)
theorem p51068 : (c4844 a b) * TCGen.eval a b TCGen.A = (c4826 a b) := tc_cong a b (p51067 a b) (p16698 a b) rfl
theorem p51069 : (c4826 a b) * TCGen.eval a b TCGen.a = (c4844 a b) := tc_inv a b (p51068 a b)
theorem p51070 : (c4844 a b) = (c4873 a b) := tc_sym (p51051 a b)
theorem p51071 : (c4877 a b) = (c7835 a b) := tc_col a b (p51070 a b) (p16710 a b) (p37501 a b)
theorem p51072 : (c7835 a b) = (c4877 a b) := tc_sym (p51071 a b)
theorem p51073 : (c4869 a b) = (c5329 a b) := tc_sym (p51054 a b)
theorem p51074 : (c4869 a b) * TCGen.eval a b TCGen.a = (c5330 a b) := tc_cong a b (p51073 a b) (p20332 a b) rfl
theorem p51075 : (c5330 a b) * TCGen.eval a b TCGen.A = (c4869 a b) := tc_inv a b (p51074 a b)
theorem p51076 : (c4869 a b) = (c5329 a b) := tc_sym (p51054 a b)
theorem p51077 : (c4869 a b) * TCGen.eval a b TCGen.A = (c5534 a b) := tc_cong a b (p51076 a b) (p21673 a b) rfl
theorem p51078 : (c5534 a b) * TCGen.eval a b TCGen.a = (c4869 a b) := tc_inv a b (p51077 a b)
theorem p51079 : (c4924 a b) = (c9254 a b) := tc_sym (p51057 a b)
theorem p51080 : (c4924 a b) * TCGen.eval a b TCGen.a = (c9137 a b) := tc_cong a b (p51079 a b) (p50415 a b) rfl
theorem p51081 : (c9137 a b) * TCGen.eval a b TCGen.A = (c4924 a b) := tc_inv a b (p51080 a b)
theorem p51082 : (c2063 a b) = (c7818 a b) := tc_sym (p51066 a b)
theorem p51083 : (c4842 a b) = (c7819 a b) := tc_col a b (p51082 a b) (p31100 a b) (p37419 a b)
theorem p51084 : (c7819 a b) = (c4842 a b) := tc_sym (p51083 a b)
theorem p51085 : (c4877 a b) = (c7835 a b) := tc_sym (p51072 a b)
theorem p51086 : (c5748 a b) = (c5317 a b) := tc_col a b (p51085 a b) (p31121 a b) (p37503 a b)
theorem p51087 : (c5317 a b) = (c5748 a b) := tc_sym (p51086 a b)
theorem p51088 : (c5748 a b) = (c5317 a b) := tc_sym (p51087 a b)
theorem p51089 : (c4842 a b) = (c7819 a b) := tc_sym (p51084 a b)
theorem p51090 : (c4939 a b) = (c7820 a b) := tc_col a b (p51089 a b) (p16857 a b) (p37421 a b)
theorem p51091 : (c7820 a b) = (c4939 a b) := tc_sym (p51090 a b)
theorem p51092 : (c5317 a b) = (c5748 a b) := tc_sym (p51088 a b)
theorem p51093 : (c5317 a b) * TCGen.eval a b TCGen.A = (c4877 a b) := tc_cong a b (p51092 a b) (p31122 a b) rfl
theorem p51094 : (c4877 a b) * TCGen.eval a b TCGen.a = (c5317 a b) := tc_inv a b (p51093 a b)
theorem p51095 : (c5317 a b) = (c5748 a b) := tc_sym (p51088 a b)
theorem p51096 : (c5718 a b) = (c5749 a b) := tc_col a b (p51095 a b) (p22984 a b) (p23086 a b)
theorem p51097 : (c5749 a b) = (c5718 a b) := tc_sym (p51096 a b)
theorem p51098 : (c4939 a b) = (c7820 a b) := tc_sym (p51091 a b)
theorem p51099 : (c4939 a b) * TCGen.eval a b TCGen.a = (c4841 a b) := tc_cong a b (p51098 a b) (p37423 a b) rfl
theorem p51101 : (c5718 a b) = (c5749 a b) := tc_sym (p51097 a b)
theorem p51102 : (c5719 a b) = (c5702 a b) := tc_col a b (p51101 a b) (p22871 a b) (p23088 a b)
theorem p51103 : (c5702 a b) = (c5719 a b) := tc_sym (p51102 a b)
theorem p51104 : (c5719 a b) = (c5702 a b) := tc_sym (p51103 a b)
theorem p51105 : (c5702 a b) = (c5719 a b) := tc_sym (p51104 a b)
theorem p51106 : (c5702 a b) * TCGen.eval a b TCGen.A = (c5718 a b) := tc_cong a b (p51105 a b) (p22872 a b) rfl
theorem p51107 : (c5718 a b) * TCGen.eval a b TCGen.a = (c5702 a b) := tc_inv a b (p51106 a b)
theorem p51108 : (c5702 a b) = (c5719 a b) := tc_sym (p51104 a b)
theorem p51109 : (c3342 a b) = (c5720 a b) := tc_col a b (p51108 a b) (p23151 a b) (p22873 a b)
theorem p51110 : (c5720 a b) = (c3342 a b) := tc_sym (p51109 a b)
theorem p51111 : (c3342 a b) = (c5720 a b) := tc_sym (p51110 a b)
theorem p51112 : (c5795 a b) = (c5721 a b) := tc_col a b (p51111 a b) (p23216 a b) (p22875 a b)
theorem p51113 : (c5721 a b) = (c5795 a b) := tc_sym (p51112 a b)
theorem p51114 : (c5795 a b) = (c5721 a b) := tc_sym (p51113 a b)
theorem p51115 : (c5721 a b) = (c5795 a b) := tc_sym (p51114 a b)
theorem p51116 : (c5721 a b) * TCGen.eval a b TCGen.A = (c3342 a b) := tc_cong a b (p51115 a b) (p23217 a b) rfl
theorem p51117 : (c3342 a b) * TCGen.eval a b TCGen.a = (c5721 a b) := tc_inv a b (p51116 a b)
theorem p51118 : (c7152 a b) * TCGen.eval a b TCGen.B = (c9342 a b) := rfl
theorem p51119 : (c9342 a b) * TCGen.eval a b TCGen.b = (c7152 a b) := tc_inv a b (p51118 a b)
theorem p51120 : (c9342 a b) * TCGen.eval a b TCGen.B = (c3279 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c513 a b)) (p15901 a b)) (p12775 a b)) (p29436 a b)) (p29420 a b)) (p25786 a b)) (p25784 a b)) (p31888 a b)) (p51118 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c513 a b)) (p1441 a b)) (p44558 a b)) (p10644 a b)) rfl
theorem p51121 : (c3279 a b) * TCGen.eval a b TCGen.b = (c9342 a b) := tc_inv a b (p51120 a b)
theorem p51122 : (c9264 a b) * TCGen.eval a b TCGen.a = (c2773 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c513 a b)) (p15901 a b)) (p1418 a b)) (p1419 a b)) (p12733 a b)) (p12729 a b)) (p45751 a b)) (p15684 a b)) (p40857 a b)) (p50452 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c513 a b)) (p44546 a b)) (p10647 a b)) (p48365 a b)) (p44070 a b)) (p50442 a b)) (p48965 a b)) rfl
theorem p51123 : (c9264 a b) = (c2772 a b) := tc_col_i a b (p51122 a b) (p9172 a b) rfl
theorem p51124 : (c2772 a b) = (c9264 a b) := tc_sym (p51123 a b)
theorem p51125 : (c9264 a b) = (c2772 a b) := tc_sym (p51124 a b)
theorem p51126 : (c2772 a b) = (c9264 a b) := tc_sym (p51125 a b)
theorem p51127 : (c2772 a b) * TCGen.eval a b TCGen.A = (c8081 a b) := tc_cong a b (p51126 a b) (p50453 a b) rfl
theorem p51128 : (c8081 a b) * TCGen.eval a b TCGen.a = (c2772 a b) := tc_inv a b (p51127 a b)
theorem p51129 : (c2772 a b) = (c9264 a b) := tc_sym (p51125 a b)
theorem p51130 : (c2882 a b) = (c9265 a b) := tc_col a b (p51129 a b) (p9468 a b) (p50454 a b)
theorem p51131 : (c9265 a b) = (c2882 a b) := tc_sym (p51130 a b)
theorem p51132 : (c2882 a b) = (c9265 a b) := tc_sym (p51131 a b)
theorem p51133 : (c7961 a b) = (c9266 a b) := tc_col a b (p51132 a b) (p39583 a b) (p50456 a b)
theorem p51134 : (c9266 a b) = (c7961 a b) := tc_sym (p51133 a b)
theorem p51135 : (c7961 a b) = (c9266 a b) := tc_sym (p51134 a b)
theorem p51136 : (c7961 a b) * TCGen.eval a b TCGen.b = (c9267 a b) := tc_cong a b (p51135 a b) (p50458 a b) rfl
theorem p51137 : (c9267 a b) * TCGen.eval a b TCGen.B = (c7961 a b) := tc_inv a b (p51136 a b)
theorem p51138 : (c9263 a b) * TCGen.eval a b TCGen.a = (c9343 a b) := rfl
theorem p51140 : (c9343 a b) * TCGen.eval a b TCGen.a = (c9261 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c513 a b)) (p15901 a b)) (p1418 a b)) (p1416 a b)) (p8352 a b)) (p22423 a b)) (p44427 a b)) (p47707 a b)) (p50451 a b)) (p51138 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c513 a b)) (p44546 a b)) (p10646 a b)) (p10644 a b)) (p50134 a b)) (p50136 a b)) (p50444 a b)) rfl
theorem p51142 : (c9260 a b) * TCGen.eval a b TCGen.a = (c9344 a b) := rfl
theorem p51143 : (c9344 a b) * TCGen.eval a b TCGen.A = (c9260 a b) := tc_inv a b (p51142 a b)
theorem p51144 : (c9344 a b) * TCGen.eval a b TCGen.a = (c2208 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c513 a b)) (p15901 a b)) (p1418 a b)) (p12715 a b)) (p8355 a b)) (p22423 a b)) (p44427 a b)) (p44452 a b)) (p50441 a b)) (p51142 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c513 a b)) (p1441 a b)) (p44558 a b)) (p10644 a b)) (p50134 a b)) (p36975 a b)) (p6960 a b)) rfl
theorem p51145 : (c2208 a b) * TCGen.eval a b TCGen.A = (c9344 a b) := tc_inv a b (p51144 a b)
theorem p51146 : (c9256 a b) * TCGen.eval a b TCGen.b = (c9345 a b) := rfl
theorem p51147 : (c9345 a b) * TCGen.eval a b TCGen.B = (c9256 a b) := tc_inv a b (p51146 a b)
theorem p51148 : (c9345 a b) * TCGen.eval a b TCGen.A = (c9346 a b) := rfl
theorem p51149 : (c9346 a b) * TCGen.eval a b TCGen.a = (c9345 a b) := tc_inv a b (p51148 a b)
theorem p51150 : (c9346 a b) * TCGen.eval a b TCGen.b = (c9347 a b) := rfl
theorem p51151 : (c9347 a b) * TCGen.eval a b TCGen.B = (c9346 a b) := tc_inv a b (p51150 a b)
theorem p51152 : (c9347 a b) * TCGen.eval a b TCGen.a = (c9348 a b) := rfl
theorem p51153 : (c9348 a b) * TCGen.eval a b TCGen.A = (c9347 a b) := tc_inv a b (p51152 a b)
theorem p51154 : (c9348 a b) * TCGen.eval a b TCGen.b = (c2775 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c513 a b)) (p15901 a b)) (p12690 a b)) (p44531 a b)) (p50426 a b)) (p50428 a b)) (p51146 a b)) (p51148 a b)) (p51150 a b)) (p51152 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c513 a b)) (p44546 a b)) (p50393 a b)) (p50442 a b)) (p48965 a b)) (p9173 a b)) (p9175 a b)) rfl
theorem p51155 : (c2775 a b) * TCGen.eval a b TCGen.B = (c9348 a b) := tc_inv a b (p51154 a b)
theorem p51156 : (c8427 a b) * TCGen.eval a b TCGen.a = (c4794 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c513 a b)) (p15901 a b)) (p12690 a b)) (p44531 a b)) (p49508 a b)) (p50576 a b)) (p27022 a b)) (p26998 a b)) (p9518 a b)) (p9402 a b)) (p9404 a b)) (p29887 a b)) (p43406 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c513 a b)) (p1441 a b)) (p37404 a b)) (p38909 a b)) rfl
theorem p51157 : (c4794 a b) * TCGen.eval a b TCGen.A = (c8427 a b) := tc_inv a b (p51156 a b)
theorem p51161 : (c9066 a b) * TCGen.eval a b TCGen.b = (c9350 a b) := rfl
theorem p51162 : (c9350 a b) * TCGen.eval a b TCGen.B = (c9066 a b) := tc_inv a b (p51161 a b)
theorem p51164 : (c8395 a b) * TCGen.eval a b TCGen.B = (c9351 a b) := rfl
theorem p51165 : (c9351 a b) * TCGen.eval a b TCGen.b = (c8395 a b) := tc_inv a b (p51164 a b)
theorem p51166 : (c9351 a b) * TCGen.eval a b TCGen.a = (c9342 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c514 a b)) (p37404 a b)) (p38909 a b)) (p50552 a b)) (p51164 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c514 a b)) (p44558 a b)) (p10644 a b)) (p51121 a b)) rfl
theorem p51167 : (c9342 a b) * TCGen.eval a b TCGen.A = (c9351 a b) := tc_inv a b (p51166 a b)
theorem p51168 : (c9061 a b) * TCGen.eval a b TCGen.a = (c3281 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c514 a b)) (p37404 a b)) (p6000 a b)) (p39672 a b)) (p50558 a b)) (p32938 a b)) (p33487 a b)) (p49687 a b)) (p48397 a b)) (p48395 a b)) (path_step a b (path_step a b (path_nil a b (c514 a b)) (p1442 a b)) (p44546 a b)) rfl
theorem p51169 : (c9061 a b) = (c3282 a b) := tc_col_i a b (p51168 a b) (p10647 a b) rfl
theorem p51170 : (c3282 a b) = (c9061 a b) := tc_sym (p51169 a b)
theorem p51171 : (c9061 a b) = (c3282 a b) := tc_sym (p51170 a b)
theorem p51172 : (c3282 a b) = (c9061 a b) := tc_sym (p51171 a b)
theorem p51173 : (c8499 a b) = (c9060 a b) := tc_col a b (p51172 a b) (p48365 a b) (p48393 a b)
theorem p51174 : (c9060 a b) = (c8499 a b) := tc_sym (p51173 a b)
theorem p51175 : (c3282 a b) = (c9061 a b) := tc_sym (p51171 a b)
theorem p51176 : (c9064 a b) = (c9062 a b) := tc_col a b (p51175 a b) (p48400 a b) (p48394 a b)
theorem p51177 : (c9062 a b) = (c9064 a b) := tc_sym (p51176 a b)
theorem p51178 : (c9064 a b) = (c9062 a b) := tc_sym (p51177 a b)
theorem p51179 : (c8499 a b) = (c9060 a b) := tc_sym (p51174 a b)
theorem p51180 : (c9065 a b) = (c9059 a b) := tc_col a b (p51179 a b) (p48403 a b) (p48391 a b)
theorem p51181 : (c9059 a b) = (c9065 a b) := tc_sym (p51180 a b)
theorem p51182 : (c9065 a b) = (c9059 a b) := tc_sym (p51181 a b)
theorem p51183 : (c9062 a b) = (c9064 a b) := tc_sym (p51178 a b)
theorem p51184 : (c9227 a b) = (c9273 a b) := tc_col a b (p51183 a b) (p50147 a b) (p50482 a b)
theorem p51185 : (c9273 a b) = (c9227 a b) := tc_sym (p51184 a b)
theorem p51186 : (c9062 a b) = (c9064 a b) := tc_sym (p51178 a b)
theorem p51187 : (c9067 a b) = (c9066 a b) := tc_col a b (p51186 a b) (p48413 a b) (p48409 a b)
theorem p51188 : (c9066 a b) = (c9067 a b) := tc_sym (p51187 a b)
theorem p51189 : (c9067 a b) = (c9066 a b) := tc_sym (p51188 a b)
theorem p51190 : (c9062 a b) = (c9064 a b) := tc_sym (p51178 a b)
theorem p51191 : (c9062 a b) * TCGen.eval a b TCGen.b = (c3282 a b) := tc_cong a b (p51190 a b) (p48401 a b) rfl
theorem p51192 : (c3282 a b) * TCGen.eval a b TCGen.B = (c9062 a b) := tc_inv a b (p51191 a b)
theorem p51196 : (c9059 a b) = (c9065 a b) := tc_sym (p51182 a b)
theorem p51197 : (c9059 a b) * TCGen.eval a b TCGen.B = (c8499 a b) := tc_cong a b (p51196 a b) (p48404 a b) rfl
theorem p51198 : (c8499 a b) * TCGen.eval a b TCGen.b = (c9059 a b) := tc_inv a b (p51197 a b)
theorem p51199 : (c9227 a b) = (c9273 a b) := tc_sym (p51185 a b)
theorem p51200 : (c9228 a b) = (c9274 a b) := tc_col a b (p51199 a b) (p50149 a b) (p50484 a b)
theorem p51201 : (c9274 a b) = (c9228 a b) := tc_sym (p51200 a b)
theorem p51202 : (c9066 a b) = (c9067 a b) := tc_sym (p51189 a b)
theorem p51203 : (c9066 a b) * TCGen.eval a b TCGen.a = (c9062 a b) := tc_cong a b (p51202 a b) (p48412 a b) rfl
theorem p51204 : (c9062 a b) * TCGen.eval a b TCGen.A = (c9066 a b) := tc_inv a b (p51203 a b)
theorem p51205 : (c9066 a b) * TCGen.eval a b TCGen.A = (c9228 a b) := tc_cong a b rfl (p50487 a b) (p51201 a b)
theorem p51206 : (c9228 a b) * TCGen.eval a b TCGen.a = (c9066 a b) := tc_inv a b (p51205 a b)
theorem p51207 : (c9066 a b) = (c9067 a b) := tc_sym (p51189 a b)
theorem p51208 : (c9350 a b) = (c4125 a b) := tc_col a b (p51207 a b) (p51161 a b) (p48411 a b)
theorem p51209 : (c4125 a b) = (c9350 a b) := tc_sym (p51208 a b)
theorem p51210 : (c9350 a b) = (c4125 a b) := tc_sym (p51209 a b)
theorem p51211 : (c9066 a b) * TCGen.eval a b TCGen.A = (c9228 a b) := tc_inv a b (p51206 a b)
theorem p51212 : (c4125 a b) = (c9350 a b) := tc_sym (p51210 a b)
theorem p51213 : (c4125 a b) * TCGen.eval a b TCGen.B = (c9066 a b) := tc_cong a b (p51212 a b) (p51162 a b) rfl
theorem p51214 : (c9066 a b) * TCGen.eval a b TCGen.b = (c4125 a b) := tc_inv a b (p51213 a b)
theorem p51215 : (c7851 a b) * TCGen.eval a b TCGen.a = (c9352 a b) := rfl
theorem p51216 : (c9352 a b) * TCGen.eval a b TCGen.A = (c7851 a b) := tc_inv a b (p51215 a b)
theorem p51217 : (c9352 a b) * TCGen.eval a b TCGen.b = (c8427 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c514 a b)) (p37404 a b)) (p5999 a b)) (p38955 a b)) (p3195 a b)) (p3194 a b)) (p16699 a b)) (p37585 a b)) (p37587 a b)) (p37588 a b)) (p51215 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c514 a b)) (p37404 a b)) (p38909 a b)) (p51157 a b)) (p43404 a b)) (p43403 a b)) rfl
theorem p51218 : (c8427 a b) * TCGen.eval a b TCGen.B = (c9352 a b) := tc_inv a b (p51217 a b)
theorem p51219 : (c1080 a b) * TCGen.eval a b TCGen.a = (c9353 a b) := rfl
theorem p51220 : (c9353 a b) * TCGen.eval a b TCGen.A = (c1080 a b) := tc_inv a b (p51219 a b)
theorem p51221 : (c9353 a b) * TCGen.eval a b TCGen.a = (c9354 a b) := rfl
theorem p51222 : (c9354 a b) * TCGen.eval a b TCGen.A = (c9353 a b) := tc_inv a b (p51221 a b)
theorem p51223 : (c9354 a b) * TCGen.eval a b TCGen.b = (c9355 a b) := rfl
theorem p51225 : (c9355 a b) * TCGen.eval a b TCGen.b = (c9356 a b) := rfl
theorem p51226 : (c9356 a b) * TCGen.eval a b TCGen.B = (c9355 a b) := tc_inv a b (p51225 a b)
theorem p51227 : (c9356 a b) * TCGen.eval a b TCGen.a = (c8708 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c514 a b)) (p37404 a b)) (p5999 a b)) (p38955 a b)) (p3196 a b)) (p51219 a b)) (p51221 a b)) (p51223 a b)) (p51225 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c514 a b)) (p1442 a b)) (p44546 a b)) (p10647 a b)) (p48365 a b)) (p44069 a b)) (p32727 a b)) (p45780 a b)) rfl
theorem p51228 : (c8708 a b) * TCGen.eval a b TCGen.A = (c9356 a b) := tc_inv a b (p51227 a b)
theorem p51229 : (c9354 a b) * TCGen.eval a b TCGen.B = (c9357 a b) := rfl
theorem p51230 : (c9357 a b) * TCGen.eval a b TCGen.b = (c9354 a b) := tc_inv a b (p51229 a b)
theorem p51231 : (c9357 a b) * TCGen.eval a b TCGen.B = (c9356 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c514 a b)) (p37404 a b)) (p5999 a b)) (p7862 a b)) (p38963 a b)) (p51219 a b)) (p51221 a b)) (p51229 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c514 a b)) (p44558 a b)) (p10645 a b)) (p10647 a b)) (p48365 a b)) (p51198 a b)) (p48389 a b)) (p45780 a b)) (p51228 a b)) rfl
theorem p51232 : (c9356 a b) * TCGen.eval a b TCGen.b = (c9357 a b) := tc_inv a b (p51231 a b)
theorem p51233 : (c8923 a b) * TCGen.eval a b TCGen.a = (c9358 a b) := rfl
theorem p51234 : (c9358 a b) * TCGen.eval a b TCGen.A = (c8923 a b) := tc_inv a b (p51233 a b)
theorem p51235 : (c9358 a b) * TCGen.eval a b TCGen.B = (c8459 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c514 a b)) (p37404 a b)) (p6000 a b)) (p6002 a b)) (p21474 a b)) (p21480 a b)) (p35358 a b)) (p11195 a b)) (p35562 a b)) (p35558 a b)) (p47371 a b)) (p51233 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c514 a b)) (p44558 a b)) (p10644 a b)) (p10642 a b)) (p43745 a b)) rfl
theorem p51236 : (c8459 a b) * TCGen.eval a b TCGen.b = (c9358 a b) := tc_inv a b (p51235 a b)
theorem p51237 : (c7679 a b) * TCGen.eval a b TCGen.a = (c1432 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c514 a b)) (p37404 a b)) (p6000 a b)) (p38882 a b)) (p5591 a b)) (p34760 a b)) (p36057 a b)) (p33741 a b)) (p33739 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c514 a b)) (p1442 a b)) (p15901 a b)) (p12775 a b)) (p12762 a b)) (p12758 a b)) (p4276 a b)) (p49302 a b)) rfl
theorem p51238 : (c7679 a b) = (c4069 a b) := tc_col_i a b (p51237 a b) (p49323 a b) rfl
theorem p51239 : (c4069 a b) = (c7679 a b) := tc_sym (p51238 a b)
theorem p51240 : (c7679 a b) = (c4069 a b) := tc_sym (p51239 a b)
theorem p51241 : (c4069 a b) = (c7679 a b) := tc_sym (p51240 a b)
theorem p51242 : (c4068 a b) = (c7678 a b) := tc_col a b (p51241 a b) (p13870 a b) (p33737 a b)
theorem p51243 : (c7678 a b) = (c4068 a b) := tc_sym (p51242 a b)
theorem p51244 : (c4069 a b) = (c7679 a b) := tc_sym (p51240 a b)
theorem p51245 : (c4069 a b) * TCGen.eval a b TCGen.B = (c7680 a b) := tc_cong a b (p51244 a b) (p33738 a b) rfl
theorem p51246 : (c7680 a b) * TCGen.eval a b TCGen.b = (c4069 a b) := tc_inv a b (p51245 a b)
theorem p51247 : (c4068 a b) = (c7678 a b) := tc_sym (p51243 a b)
theorem p51248 : (c4067 a b) = (c7677 a b) := tc_col a b (p51247 a b) (p13868 a b) (p33735 a b)
theorem p51249 : (c7677 a b) = (c4067 a b) := tc_sym (p51248 a b)
theorem p51250 : (c4067 a b) = (c7677 a b) := tc_sym (p51249 a b)
theorem p51251 : (c7895 a b) = (c7676 a b) := tc_col a b (p51250 a b) (p43315 a b) (p33733 a b)
theorem p51252 : (c7676 a b) = (c7895 a b) := tc_sym (p51251 a b)
theorem p51253 : (c7895 a b) = (c7676 a b) := tc_sym (p51252 a b)
theorem p51254 : (c7676 a b) = (c7895 a b) := tc_sym (p51253 a b)
theorem p51255 : (c7676 a b) * TCGen.eval a b TCGen.a = (c4067 a b) := tc_cong a b (p51254 a b) (p43316 a b) rfl
theorem p51257 : (c7676 a b) = (c7895 a b) := tc_sym (p51253 a b)
theorem p51258 : (c7675 a b) = (c4745 a b) := tc_col a b (p51257 a b) (p33731 a b) (p37758 a b)
theorem p51259 : (c4745 a b) = (c7675 a b) := tc_sym (p51258 a b)
theorem p51260 : (c7675 a b) = (c4745 a b) := tc_sym (p51259 a b)
theorem p51261 : (c4745 a b) = (c7675 a b) := tc_sym (p51260 a b)
theorem p51262 : (c4745 a b) * TCGen.eval a b TCGen.A = (c4369 a b) := tc_cong a b (p51261 a b) (p35885 a b) rfl
theorem p51263 : (c4369 a b) * TCGen.eval a b TCGen.a = (c4745 a b) := tc_inv a b (p51262 a b)
theorem p51264 : (c4745 a b) = (c7675 a b) := tc_sym (p51260 a b)
theorem p51265 : (c4745 a b) * TCGen.eval a b TCGen.B = (c7676 a b) := tc_cong a b (p51264 a b) (p33730 a b) rfl
theorem p51266 : (c7676 a b) * TCGen.eval a b TCGen.b = (c4745 a b) := tc_inv a b (p51265 a b)
theorem p51267 : (c2892 a b) * TCGen.eval a b TCGen.B = (c2887 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c514 a b)) (p37404 a b)) (p6000 a b)) (p38882 a b)) (p37143 a b)) (p37145 a b)) (p9534 a b)) (p9532 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c514 a b)) (p44558 a b)) (p44551 a b)) (p10330 a b)) (p44524 a b)) (p44526 a b)) (p33098 a b)) (p35555 a b)) (p26998 a b)) rfl
theorem p51268 : (c2892 a b) = (c2888 a b) := tc_col_i a b (p51267 a b) (p9519 a b) rfl
theorem p51269 : (c2888 a b) = (c2892 a b) := tc_sym (p51268 a b)
theorem p51270 : (c2892 a b) = (c2888 a b) := tc_sym (p51269 a b)
theorem p51271 : (c2888 a b) = (c2892 a b) := tc_sym (p51270 a b)
theorem p51272 : (c2889 a b) = (c2893 a b) := tc_col a b (p51271 a b) (p9521 a b) (p9531 a b)
theorem p51273 : (c2893 a b) = (c2889 a b) := tc_sym (p51272 a b)
theorem p51274 : (c2888 a b) = (c2892 a b) := tc_sym (p51270 a b)
theorem p51275 : (c2888 a b) * TCGen.eval a b TCGen.A = (c8065 a b) := tc_cong a b (p51274 a b) (p40745 a b) rfl
theorem p51276 : (c8065 a b) * TCGen.eval a b TCGen.a = (c2888 a b) := tc_inv a b (p51275 a b)
theorem p51277 : (c2888 a b) = (c2892 a b) := tc_sym (p51270 a b)
theorem p51278 : (c2888 a b) * TCGen.eval a b TCGen.b = (c2891 a b) := tc_cong a b (p51277 a b) (p9530 a b) rfl
theorem p51279 : (c2891 a b) * TCGen.eval a b TCGen.B = (c2888 a b) := tc_inv a b (p51278 a b)
theorem p51280 : (c2889 a b) = (c2893 a b) := tc_sym (p51273 a b)
theorem p51281 : (c8946 a b) = (c8066 a b) := tc_col a b (p51280 a b) (p47680 a b) (p40789 a b)
theorem p51282 : (c8066 a b) = (c8946 a b) := tc_sym (p51281 a b)
theorem p51283 : (c8946 a b) = (c8066 a b) := tc_sym (p51282 a b)
theorem p51284 : (c2889 a b) = (c2893 a b) := tc_sym (p51273 a b)
theorem p51285 : (c7786 a b) = (c2894 a b) := tc_col a b (p51284 a b) (p37283 a b) (p9533 a b)
theorem p51286 : (c2894 a b) = (c7786 a b) := tc_sym (p51285 a b)
theorem p51287 : (c7786 a b) = (c2894 a b) := tc_sym (p51286 a b)
theorem p51288 : (c8066 a b) = (c8946 a b) := tc_sym (p51283 a b)
theorem p51289 : (c8066 a b) * TCGen.eval a b TCGen.A = (c2889 a b) := tc_cong a b (p51288 a b) (p47681 a b) rfl
theorem p51290 : (c2889 a b) * TCGen.eval a b TCGen.a = (c8066 a b) := tc_inv a b (p51289 a b)
theorem p51291 : (c8066 a b) = (c8946 a b) := tc_sym (p51283 a b)
theorem p51292 : (c7906 a b) = (c8889 a b) := tc_col a b (p51291 a b) (p44868 a b) (p47682 a b)
theorem p51293 : (c8889 a b) = (c7906 a b) := tc_sym (p51292 a b)
theorem p51294 : (c2894 a b) = (c7786 a b) := tc_sym (p51287 a b)
theorem p51295 : (c7752 a b) = (c7785 a b) := tc_col a b (p51294 a b) (p37146 a b) (p37281 a b)
theorem p51296 : (c7785 a b) = (c7752 a b) := tc_sym (p51295 a b)
theorem p51297 : (c2894 a b) = (c7786 a b) := tc_sym (p51287 a b)
theorem p51298 : (c2894 a b) * TCGen.eval a b TCGen.b = (c2889 a b) := tc_cong a b (p51297 a b) (p37282 a b) rfl
theorem p51299 : (c2889 a b) * TCGen.eval a b TCGen.B = (c2894 a b) := tc_inv a b (p51298 a b)
theorem p51300 : (c7906 a b) = (c8889 a b) := tc_sym (p51293 a b)
theorem p51301 : (c7838 a b) = (c8888 a b) := tc_col a b (p51300 a b) (p37785 a b) (p47077 a b)
theorem p51302 : (c8888 a b) = (c7838 a b) := tc_sym (p51301 a b)
theorem p51303 : (c7906 a b) = (c8889 a b) := tc_sym (p51293 a b)
theorem p51304 : (c7917 a b) = (c8812 a b) := tc_col a b (p51303 a b) (p37921 a b) (p48500 a b)
theorem p51305 : (c8812 a b) = (c7917 a b) := tc_sym (p51304 a b)
theorem p51306 : (c7752 a b) = (c7785 a b) := tc_sym (p51296 a b)
theorem p51307 : (c7788 a b) = (c7784 a b) := tc_col a b (p51306 a b) (p37287 a b) (p37279 a b)
theorem p51308 : (c7784 a b) = (c7788 a b) := tc_sym (p51307 a b)
theorem p51309 : (c7788 a b) = (c7784 a b) := tc_sym (p51308 a b)
theorem p51310 : (c7838 a b) = (c8888 a b) := tc_sym (p51302 a b)
theorem p51311 : (c7867 a b) = (c8887 a b) := tc_col a b (p51310 a b) (p37629 a b) (p47075 a b)
theorem p51312 : (c8887 a b) = (c7867 a b) := tc_sym (p51311 a b)
theorem p51313 : (c7917 a b) = (c8812 a b) := tc_sym (p51305 a b)
theorem p51314 : (c8566 a b) = (c8823 a b) := tc_col a b (p51313 a b) (p44897 a b) (p48493 a b)
theorem p51315 : (c8823 a b) = (c8566 a b) := tc_sym (p51314 a b)
theorem p51316 : (c7917 a b) = (c8812 a b) := tc_sym (p51305 a b)
theorem p51317 : (c7918 a b) = (c8391 a b) := tc_col a b (p51316 a b) (p37923 a b) (p46626 a b)
theorem p51318 : (c8391 a b) = (c7918 a b) := tc_sym (p51317 a b)
theorem p51319 : (c7917 a b) = (c8812 a b) := tc_sym (p51305 a b)
theorem p51320 : (c7917 a b) * TCGen.eval a b TCGen.b = (c8949 a b) := tc_cong a b (p51319 a b) (p48496 a b) rfl
theorem p51321 : (c8949 a b) * TCGen.eval a b TCGen.B = (c7917 a b) := tc_inv a b (p51320 a b)
theorem p51322 : (c7784 a b) = (c7788 a b) := tc_sym (p51309 a b)
theorem p51323 : (c7784 a b) * TCGen.eval a b TCGen.b = (c7752 a b) := tc_cong a b (p51322 a b) (p37288 a b) rfl
theorem p51324 : (c7752 a b) * TCGen.eval a b TCGen.B = (c7784 a b) := tc_inv a b (p51323 a b)
theorem p51325 : (c7867 a b) = (c8887 a b) := tc_sym (p51312 a b)
theorem p51326 : (c5343 a b) = (c8867 a b) := tc_col a b (p51325 a b) (p44875 a b) (p47073 a b)
theorem p51327 : (c8867 a b) = (c5343 a b) := tc_sym (p51326 a b)
theorem p51328 : (c8566 a b) = (c8823 a b) := tc_sym (p51315 a b)
theorem p51329 : (c8566 a b) * TCGen.eval a b TCGen.a = (c2320 a b) := tc_cong a b (p51328 a b) (p46971 a b) rfl
theorem p51330 : (c2320 a b) * TCGen.eval a b TCGen.A = (c8566 a b) := tc_inv a b (p51329 a b)
theorem p51331 : (c8566 a b) = (c8823 a b) := tc_sym (p51315 a b)
theorem p51332 : (c8566 a b) * TCGen.eval a b TCGen.b = (c5268 a b) := tc_cong a b (p51331 a b) (p47654 a b) rfl
theorem p51333 : (c5268 a b) * TCGen.eval a b TCGen.B = (c8566 a b) := tc_inv a b (p51332 a b)
theorem p51334 : (c8566 a b) = (c8823 a b) := tc_sym (p51315 a b)
theorem p51335 : (c8567 a b) = (c8843 a b) := tc_col a b (p51334 a b) (p44899 a b) (p46974 a b)
theorem p51336 : (c8843 a b) = (c8567 a b) := tc_sym (p51335 a b)
theorem p51337 : (c7918 a b) = (c8391 a b) := tc_sym (p51318 a b)
theorem p51338 : (c7918 a b) * TCGen.eval a b TCGen.A = (c2320 a b) := tc_cong a b (p51337 a b) (p43045 a b) rfl
theorem p51339 : (c2320 a b) * TCGen.eval a b TCGen.a = (c7918 a b) := tc_inv a b (p51338 a b)
theorem p51340 : (c7918 a b) = (c8391 a b) := tc_sym (p51318 a b)
theorem p51341 : (c7919 a b) = (c8758 a b) := tc_col a b (p51340 a b) (p37925 a b) (p46619 a b)
theorem p51342 : (c8758 a b) = (c7919 a b) := tc_sym (p51341 a b)
theorem p51343 : (c7918 a b) = (c8391 a b) := tc_sym (p51318 a b)
theorem p51344 : (c7918 a b) * TCGen.eval a b TCGen.B = (c8363 a b) := tc_cong a b (p51343 a b) (p43046 a b) rfl
theorem p51345 : (c8363 a b) * TCGen.eval a b TCGen.b = (c7918 a b) := tc_inv a b (p51344 a b)
theorem p51346 : (c5343 a b) = (c8867 a b) := tc_sym (p51327 a b)
theorem p51347 : (c5344 a b) = (c8868 a b) := tc_col a b (p51346 a b) (p20484 a b) (p47002 a b)
theorem p51348 : (c8868 a b) = (c5344 a b) := tc_sym (p51347 a b)
theorem p51349 : (c5343 a b) = (c8867 a b) := tc_sym (p51327 a b)
theorem p51350 : (c5343 a b) * TCGen.eval a b TCGen.A = (c1886 a b) := tc_cong a b (p51349 a b) (p47248 a b) rfl
theorem p51351 : (c1886 a b) * TCGen.eval a b TCGen.a = (c5343 a b) := tc_inv a b (p51350 a b)
theorem p51352 : (c8567 a b) = (c8843 a b) := tc_sym (p51336 a b)
theorem p51353 : (c5831 a b) = (c8842 a b) := tc_col a b (p51352 a b) (p44901 a b) (p46908 a b)
theorem p51354 : (c8842 a b) = (c5831 a b) := tc_sym (p51353 a b)
theorem p51355 : (c8567 a b) = (c8843 a b) := tc_sym (p51336 a b)
theorem p51356 : (c8567 a b) * TCGen.eval a b TCGen.A = (c8870 a b) := tc_cong a b (p51355 a b) (p47015 a b) rfl
theorem p51357 : (c8870 a b) * TCGen.eval a b TCGen.a = (c8567 a b) := tc_inv a b (p51356 a b)
theorem p51358 : (c8567 a b) = (c8843 a b) := tc_sym (p51336 a b)
theorem p51359 : (c8567 a b) * TCGen.eval a b TCGen.B = (c2902 a b) := tc_cong a b (p51358 a b) (p47645 a b) rfl
theorem p51360 : (c2902 a b) * TCGen.eval a b TCGen.b = (c8567 a b) := tc_inv a b (p51359 a b)
theorem p51361 : (c7919 a b) = (c8758 a b) := tc_sym (p51342 a b)
theorem p51362 : (c7919 a b) * TCGen.eval a b TCGen.A = (c8757 a b) := tc_cong a b (p51361 a b) (p46442 a b) rfl
theorem p51363 : (c8757 a b) * TCGen.eval a b TCGen.a = (c7919 a b) := tc_inv a b (p51362 a b)
theorem p51364 : (c7919 a b) = (c8758 a b) := tc_sym (p51342 a b)
theorem p51365 : (c8137 a b) = (c8759 a b) := tc_col a b (p51364 a b) (p41491 a b) (p46443 a b)
theorem p51366 : (c8759 a b) = (c8137 a b) := tc_sym (p51365 a b)
theorem p51367 : (c5344 a b) = (c8868 a b) := tc_sym (p51348 a b)
theorem p51368 : (c5344 a b) * TCGen.eval a b TCGen.b = (c996 a b) := tc_cong a b (p51367 a b) (p47004 a b) rfl
theorem p51369 : (c996 a b) * TCGen.eval a b TCGen.B = (c5344 a b) := tc_inv a b (p51368 a b)
theorem p51370 : (c5831 a b) = (c8842 a b) := tc_sym (p51354 a b)
theorem p51371 : (c9073 a b) = (c8841 a b) := tc_col a b (p51370 a b) (p48427 a b) (p46906 a b)
theorem p51372 : (c8841 a b) = (c9073 a b) := tc_sym (p51371 a b)
theorem p51373 : (c9073 a b) = (c8841 a b) := tc_sym (p51372 a b)
theorem p51374 : (c8137 a b) = (c8759 a b) := tc_sym (p51366 a b)
theorem p51375 : (c7181 a b) = (c8801 a b) := tc_col a b (p51374 a b) (p41489 a b) (p46589 a b)
theorem p51376 : (c8801 a b) = (c7181 a b) := tc_sym (p51375 a b)
theorem p51377 : (c8137 a b) = (c8759 a b) := tc_sym (p51366 a b)
theorem p51378 : (c8137 a b) * TCGen.eval a b TCGen.b = (c8363 a b) := tc_cong a b (p51377 a b) (p46445 a b) rfl
theorem p51379 : (c8363 a b) * TCGen.eval a b TCGen.B = (c8137 a b) := tc_inv a b (p51378 a b)
theorem p51380 : (c8841 a b) = (c9073 a b) := tc_sym (p51373 a b)
theorem p51381 : (c8841 a b) * TCGen.eval a b TCGen.a = (c9074 a b) := tc_cong a b (p51380 a b) (p48429 a b) rfl
theorem p51382 : (c9074 a b) * TCGen.eval a b TCGen.A = (c8841 a b) := tc_inv a b (p51381 a b)
theorem p51383 : (c8841 a b) = (c9073 a b) := tc_sym (p51373 a b)
theorem p51384 : (c8841 a b) * TCGen.eval a b TCGen.b = (c5831 a b) := tc_cong a b (p51383 a b) (p48428 a b) rfl
theorem p51385 : (c5831 a b) * TCGen.eval a b TCGen.B = (c8841 a b) := tc_inv a b (p51384 a b)
theorem p51386 : (c7181 a b) = (c8801 a b) := tc_sym (p51376 a b)
theorem p51387 : (c7181 a b) * TCGen.eval a b TCGen.b = (c4812 a b) := tc_cong a b (p51386 a b) (p46587 a b) rfl
theorem p51388 : (c4812 a b) * TCGen.eval a b TCGen.B = (c7181 a b) := tc_inv a b (p51387 a b)
theorem p51389 : (c687 a b) * TCGen.eval a b TCGen.b = (c9359 a b) := rfl
theorem p51390 : (c9359 a b) * TCGen.eval a b TCGen.B = (c687 a b) := tc_inv a b (p51389 a b)
theorem p51391 : (c9359 a b) * TCGen.eval a b TCGen.b = (c9351 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c514 a b)) (p37404 a b)) (p6000 a b)) (p39672 a b)) (p16459 a b)) (p50552 a b)) (p45192 a b)) (p51389 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c514 a b)) (p1442 a b)) (p44546 a b)) (p10646 a b)) (p10644 a b)) (p10642 a b)) (p36950 a b)) (p51118 a b)) (p51167 a b)) rfl
theorem p51392 : (c9351 a b) * TCGen.eval a b TCGen.B = (c9359 a b) := tc_inv a b (p51391 a b)
theorem p51393 : (c8395 a b) * TCGen.eval a b TCGen.a = (c9360 a b) := rfl
theorem p51394 : (c9360 a b) * TCGen.eval a b TCGen.A = (c8395 a b) := tc_inv a b (p51393 a b)
theorem p51395 : (c9342 a b) * TCGen.eval a b TCGen.a = (c9361 a b) := rfl
theorem p51396 : (c9361 a b) * TCGen.eval a b TCGen.A = (c9342 a b) := tc_inv a b (p51395 a b)
theorem p51398 : (c9360 a b) * TCGen.eval a b TCGen.B = (c9362 a b) := rfl
theorem p51399 : (c9362 a b) * TCGen.eval a b TCGen.b = (c9360 a b) := tc_inv a b (p51398 a b)
theorem p51400 : (c9362 a b) * TCGen.eval a b TCGen.a = (c9363 a b) := rfl
theorem p51401 : (c9363 a b) * TCGen.eval a b TCGen.A = (c9362 a b) := tc_inv a b (p51400 a b)
theorem p51402 : (c9363 a b) * TCGen.eval a b TCGen.a = (c3834 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c515 a b)) (p1444 a b)) (p37404 a b)) (p38909 a b)) (p50552 a b)) (p51393 a b)) (p51398 a b)) (p51400 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c515 a b)) (p1445 a b)) (p29446 a b)) (p12878 a b)) (p37056 a b)) rfl
theorem p51403 : (c3834 a b) * TCGen.eval a b TCGen.A = (c9363 a b) := tc_inv a b (p51402 a b)
theorem p51404 : (c9351 a b) * TCGen.eval a b TCGen.A = (c9364 a b) := rfl
theorem p51405 : (c9364 a b) * TCGen.eval a b TCGen.a = (c9351 a b) := tc_inv a b (p51404 a b)
theorem p51407 : (c9075 a b) * TCGen.eval a b TCGen.a = (c8840 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c515 a b)) (p1444 a b)) (p44558 a b)) (p44551 a b)) (p10330 a b)) (p10328 a b)) (p48434 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c515 a b)) (p1445 a b)) (p29446 a b)) (p29451 a b)) (p7147 a b)) (p6907 a b)) (p6903 a b)) (p28939 a b)) (p41228 a b)) (p46901 a b)) rfl
theorem p51409 : (c9361 a b) * TCGen.eval a b TCGen.b = (c9365 a b) := rfl
theorem p51411 : (c9365 a b) * TCGen.eval a b TCGen.A = (c9366 a b) := rfl
theorem p51413 : (c9366 a b) * TCGen.eval a b TCGen.b = (c9367 a b) := rfl
theorem p51415 : (c9367 a b) * TCGen.eval a b TCGen.a = (c9368 a b) := rfl
theorem p51416 : (c9368 a b) * TCGen.eval a b TCGen.A = (c9367 a b) := tc_inv a b (p51415 a b)
theorem p51417 : (c9368 a b) * TCGen.eval a b TCGen.b = (c4939 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c515 a b)) (p1444 a b)) (p44558 a b)) (p10644 a b)) (p51121 a b)) (p51395 a b)) (p51409 a b)) (p51411 a b)) (p51413 a b)) (p51415 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c515 a b)) (p21368 a b)) (p277 a b)) (p31088 a b)) (p6514 a b)) (p31100 a b)) (p16857 a b)) rfl
theorem p51419 : (c3833 a b) * TCGen.eval a b TCGen.a = (c8425 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c516 a b)) (p1447 a b)) (p37448 a b)) (p37056 a b)) (p12664 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c516 a b)) (p1446 a b)) (p38926 a b)) (p5998 a b)) (p38909 a b)) (p51157 a b)) (p43404 a b)) (p43402 a b)) rfl
theorem p51420 : (c8425 a b) * TCGen.eval a b TCGen.A = (c3833 a b) := tc_inv a b (p51419 a b)
theorem p51421 : (c3833 a b) * TCGen.eval a b TCGen.b = (c9369 a b) := rfl
theorem p51422 : (c9369 a b) * TCGen.eval a b TCGen.B = (c3833 a b) := tc_inv a b (p51421 a b)
theorem p51423 : (c9369 a b) * TCGen.eval a b TCGen.A = (c9370 a b) := rfl
theorem p51424 : (c9370 a b) * TCGen.eval a b TCGen.a = (c9369 a b) := tc_inv a b (p51423 a b)
theorem p51425 : (c9369 a b) * TCGen.eval a b TCGen.a = (c4814 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c516 a b)) (p1447 a b)) (p37448 a b)) (p37056 a b)) (p51403 a b)) (p51402 a b)) (p12664 a b)) (p51421 a b)) (p51423 a b)) (p51424 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c516 a b)) (p1447 a b)) (p37463 a b)) (p16442 a b)) (p16440 a b)) (p16439 a b)) (p37468 a b)) rfl
theorem p51426 : (c4814 a b) * TCGen.eval a b TCGen.A = (c9369 a b) := tc_inv a b (p51425 a b)
theorem p51427 : (c8730 a b) * TCGen.eval a b TCGen.a = (c4162 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c516 a b)) (p1447 a b)) (p1449 a b)) (p7834 a b)) (p6006 a b)) (p6008 a b)) (p6010 a b)) (p45270 a b)) (p45272 a b)) (p46327 a b)) (p46082 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c516 a b)) (p21347 a b)) (p13687 a b)) (p2310 a b)) (p2308 a b)) (p34405 a b)) rfl
theorem p51428 : (c8730 a b) = (c4945 a b) := tc_col_i a b (p51427 a b) (p34397 a b) rfl
theorem p51429 : (c4945 a b) = (c8730 a b) := tc_sym (p51428 a b)
theorem p51430 : (c8730 a b) = (c4945 a b) := tc_sym (p51429 a b)
theorem p51431 : (c4945 a b) = (c8730 a b) := tc_sym (p51430 a b)
theorem p51432 : (c4945 a b) * TCGen.eval a b TCGen.A = (c1918 a b) := tc_cong a b (p51431 a b) (p45986 a b) rfl
theorem p51433 : (c1918 a b) * TCGen.eval a b TCGen.a = (c4945 a b) := tc_inv a b (p51432 a b)
theorem p51434 : (c4945 a b) = (c8730 a b) := tc_sym (p51430 a b)
theorem p51435 : (c4945 a b) * TCGen.eval a b TCGen.b = (c8731 a b) := tc_cong a b (p51434 a b) (p45987 a b) rfl
theorem p51436 : (c8731 a b) * TCGen.eval a b TCGen.B = (c4945 a b) := tc_inv a b (p51435 a b)
theorem p51437 : (c4945 a b) = (c8730 a b) := tc_sym (p51430 a b)
theorem p51438 : (c4945 a b) * TCGen.eval a b TCGen.B = (c8680 a b) := tc_cong a b (p51437 a b) (p46083 a b) rfl
theorem p51439 : (c8680 a b) * TCGen.eval a b TCGen.b = (c4945 a b) := tc_inv a b (p51438 a b)
theorem p51440 : (c9154 a b) * TCGen.eval a b TCGen.a = (c9371 a b) := rfl
theorem p51441 : (c9371 a b) * TCGen.eval a b TCGen.A = (c9154 a b) := tc_inv a b (p51440 a b)
theorem p51442 : (c9371 a b) * TCGen.eval a b TCGen.a = (c8557 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c517 a b)) (p37448 a b)) (p12877 a b)) (p12879 a b)) (p49421 a b)) (p12760 a b)) (p49408 a b)) (p51440 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c517 a b)) (p37463 a b)) (p16442 a b)) (p16440 a b)) (p44895 a b)) rfl
theorem p51443 : (c8557 a b) * TCGen.eval a b TCGen.A = (c9371 a b) := tc_inv a b (p51442 a b)
theorem p51444 : (c6466 a b) * TCGen.eval a b TCGen.a = (c6487 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c517 a b)) (p37448 a b)) (p12877 a b)) (p12879 a b)) (p12881 a b)) (p12882 a b)) (p49421 a b)) (p25965 a b)) (p25963 a b)) (p25962 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c517 a b)) (p37448 a b)) (p12876 a b)) (p29478 a b)) (p16409 a b)) (p16408 a b)) (p29905 a b)) rfl
theorem p51445 : (c6466 a b) = (c6536 a b) := tc_col_i a b (p51444 a b) (p26226 a b) rfl
theorem p51446 : (c6536 a b) = (c6466 a b) := tc_sym (p51445 a b)
theorem p51447 : (c6466 a b) = (c6536 a b) := tc_sym (p51446 a b)
theorem p51448 : (c6466 a b) * TCGen.eval a b TCGen.a = (c6487 a b) := tc_cong a b (p51447 a b) (p26227 a b) rfl
theorem p51449 : (c6487 a b) * TCGen.eval a b TCGen.A = (c6466 a b) := tc_inv a b (p51448 a b)
theorem p51450 : (c2257 a b) * TCGen.eval a b TCGen.a = (c8956 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c517 a b)) (p37448 a b)) (p12877 a b)) (p12879 a b)) (p29439 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c517 a b)) (p37463 a b)) (p44849 a b)) (p37018 a b)) (p37043 a b)) (p47896 a b)) (p47894 a b)) (p5016 a b)) (p48371 a b)) (p12229 a b)) (p47747 a b)) (p47714 a b)) rfl
theorem p51451 : (c8956 a b) * TCGen.eval a b TCGen.A = (c2257 a b) := tc_inv a b (p51450 a b)
theorem p51452 : (c2181 a b) * TCGen.eval a b TCGen.B = (c9372 a b) := rfl
theorem p51453 : (c9372 a b) * TCGen.eval a b TCGen.b = (c2181 a b) := tc_inv a b (p51452 a b)
theorem p51454 : (c9372 a b) * TCGen.eval a b TCGen.A = (c9373 a b) := rfl
theorem p51455 : (c9373 a b) * TCGen.eval a b TCGen.a = (c9372 a b) := tc_inv a b (p51454 a b)
theorem p51456 : (c9372 a b) * TCGen.eval a b TCGen.a = (c9374 a b) := rfl
theorem p51457 : (c9374 a b) * TCGen.eval a b TCGen.A = (c9372 a b) := tc_inv a b (p51456 a b)
theorem p51458 : (c9374 a b) * TCGen.eval a b TCGen.B = (c9363 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c517 a b)) (p37448 a b)) (p12877 a b)) (p29451 a b)) (p7147 a b)) (p7148 a b)) (p44584 a b)) (p51452 a b)) (p51454 a b)) (p51455 a b)) (p51456 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c517 a b)) (p37448 a b)) (p37056 a b)) (p51403 a b)) (p51401 a b)) (p51400 a b)) rfl
theorem p51459 : (c9363 a b) * TCGen.eval a b TCGen.b = (c9374 a b) := tc_inv a b (p51458 a b)
theorem p51460 : (c8955 a b) * TCGen.eval a b TCGen.B = (c7371 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c517 a b)) (p37448 a b)) (p12877 a b)) (p29451 a b)) (p7146 a b)) (p51450 a b)) (p47715 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c517 a b)) (p1449 a b)) (p5625 a b)) (p37018 a b)) (p37043 a b)) (p30092 a b)) (p5014 a b)) (p5016 a b)) (p48371 a b)) (p46913 a b)) rfl
theorem p51461 : (c8955 a b) = (c7372 a b) := tc_col_i a b (p51460 a b) (p32507 a b) rfl
theorem p51462 : (c7372 a b) = (c8955 a b) := tc_sym (p51461 a b)
theorem p51463 : (c8955 a b) = (c7372 a b) := tc_sym (p51462 a b)
theorem p51464 : (c7372 a b) = (c8955 a b) := tc_sym (p51463 a b)
theorem p51465 : (c7372 a b) * TCGen.eval a b TCGen.a = (c2256 a b) := tc_cong a b (p51464 a b) (p47716 a b) rfl
theorem p51466 : (c2256 a b) * TCGen.eval a b TCGen.A = (c7372 a b) := tc_inv a b (p51465 a b)
theorem p51467 : (c7372 a b) = (c8955 a b) := tc_sym (p51463 a b)
theorem p51468 : (c7373 a b) = (c8956 a b) := tc_col a b (p51467 a b) (p32509 a b) (p47714 a b)
theorem p51469 : (c8956 a b) = (c7373 a b) := tc_sym (p51468 a b)
theorem p51470 : (c7372 a b) = (c8955 a b) := tc_sym (p51463 a b)
theorem p51471 : (c7372 a b) * TCGen.eval a b TCGen.b = (c3684 a b) := tc_cong a b (p51470 a b) (p47748 a b) rfl
theorem p51472 : (c3684 a b) * TCGen.eval a b TCGen.B = (c7372 a b) := tc_inv a b (p51471 a b)
theorem p51473 : (c7373 a b) = (c8956 a b) := tc_sym (p51469 a b)
theorem p51474 : (c7373 a b) * TCGen.eval a b TCGen.A = (c2257 a b) := tc_cong a b (p51473 a b) (p51451 a b) rfl
theorem p51475 : (c2257 a b) * TCGen.eval a b TCGen.a = (c7373 a b) := tc_inv a b (p51474 a b)
theorem p51476 : (c9374 a b) * TCGen.eval a b TCGen.a = (c9375 a b) := rfl
theorem p51477 : (c9375 a b) * TCGen.eval a b TCGen.A = (c9374 a b) := tc_inv a b (p51476 a b)
theorem p51478 : (c9375 a b) * TCGen.eval a b TCGen.b = (c9376 a b) := rfl
theorem p51479 : (c9376 a b) * TCGen.eval a b TCGen.B = (c9375 a b) := tc_inv a b (p51478 a b)
theorem p51480 : (c9376 a b) * TCGen.eval a b TCGen.A = (c9377 a b) := rfl
theorem p51481 : (c9377 a b) * TCGen.eval a b TCGen.a = (c9376 a b) := tc_inv a b (p51480 a b)
theorem p51482 : (c9377 a b) * TCGen.eval a b TCGen.b = (c9378 a b) := rfl
theorem p51483 : (c9378 a b) * TCGen.eval a b TCGen.B = (c9377 a b) := tc_inv a b (p51482 a b)
theorem p51484 : (c9378 a b) * TCGen.eval a b TCGen.a = (c9379 a b) := rfl
theorem p51485 : (c9379 a b) * TCGen.eval a b TCGen.A = (c9378 a b) := tc_inv a b (p51484 a b)
theorem p51486 : (c9379 a b) * TCGen.eval a b TCGen.b = (c3924 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c517 a b)) (p37448 a b)) (p37056 a b)) (p51403 a b)) (p51459 a b)) (p51476 a b)) (p51478 a b)) (p51480 a b)) (p51482 a b)) (p51484 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c517 a b)) (p37463 a b)) (p44887 a b)) (p30347 a b)) (p30343 a b)) (p5157 a b)) (p30349 a b)) rfl
theorem p51487 : (c3924 a b) * TCGen.eval a b TCGen.B = (c9379 a b) := tc_inv a b (p51486 a b)
theorem p51488 : (c9363 a b) * TCGen.eval a b TCGen.B = (c5035 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c517 a b)) (p37448 a b)) (p37056 a b)) (p51403 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c517 a b)) (p1449 a b)) (p7834 a b)) (p6006 a b)) (p19886 a b)) (p23709 a b)) (p36707 a b)) (p13053 a b)) (p13051 a b)) (p13049 a b)) (p2053 a b)) (p4944 a b)) (p18701 a b)) rfl
theorem p51489 : (c9363 a b) = (c8424 a b) := tc_col_i a b (p51488 a b) (p43397 a b) rfl
theorem p51490 : (c8424 a b) = (c9363 a b) := tc_sym (p51489 a b)
theorem p51491 : (c9363 a b) = (c8424 a b) := tc_sym (p51490 a b)
theorem p51492 : (c8424 a b) = (c9363 a b) := tc_sym (p51491 a b)
theorem p51493 : (c8424 a b) * TCGen.eval a b TCGen.a = (c3834 a b) := tc_cong a b (p51492 a b) (p51402 a b) rfl
theorem p51494 : (c3834 a b) * TCGen.eval a b TCGen.A = (c8424 a b) := tc_inv a b (p51493 a b)
theorem p51495 : (c8424 a b) = (c9363 a b) := tc_sym (p51491 a b)
theorem p51496 : (c8425 a b) = (c9362 a b) := tc_col a b (p51495 a b) (p43399 a b) (p51401 a b)
theorem p51497 : (c9362 a b) = (c8425 a b) := tc_sym (p51496 a b)
theorem p51498 : (c8424 a b) = (c9363 a b) := tc_sym (p51491 a b)
theorem p51499 : (c8424 a b) * TCGen.eval a b TCGen.b = (c9374 a b) := tc_cong a b (p51498 a b) (p51459 a b) rfl
theorem p51500 : (c9374 a b) * TCGen.eval a b TCGen.B = (c8424 a b) := tc_inv a b (p51499 a b)
theorem p51501 : (c8425 a b) = (c9362 a b) := tc_sym (p51497 a b)
theorem p51502 : (c8426 a b) = (c9360 a b) := tc_col a b (p51501 a b) (p43401 a b) (p51399 a b)
theorem p51503 : (c9360 a b) = (c8426 a b) := tc_sym (p51502 a b)
theorem p51504 : (c8426 a b) = (c9360 a b) := tc_sym (p51503 a b)
theorem p51505 : (c8426 a b) * TCGen.eval a b TCGen.A = (c8395 a b) := tc_cong a b (p51504 a b) (p51394 a b) rfl
theorem p51506 : (c8395 a b) * TCGen.eval a b TCGen.a = (c8426 a b) := tc_inv a b (p51505 a b)
theorem p51507 : (c2857 a b) * TCGen.eval a b TCGen.B = (c9380 a b) := rfl
theorem p51508 : (c9380 a b) * TCGen.eval a b TCGen.b = (c2857 a b) := tc_inv a b (p51507 a b)
theorem p51509 : (c9380 a b) * TCGen.eval a b TCGen.B = (c9381 a b) := rfl
theorem p51510 : (c9381 a b) * TCGen.eval a b TCGen.b = (c9380 a b) := tc_inv a b (p51509 a b)
theorem p51511 : (c9381 a b) * TCGen.eval a b TCGen.a = (c9382 a b) := rfl
theorem p51512 : (c9382 a b) * TCGen.eval a b TCGen.A = (c9381 a b) := tc_inv a b (p51511 a b)
theorem p51513 : (c9382 a b) * TCGen.eval a b TCGen.B = (c9383 a b) := rfl
theorem p51514 : (c9383 a b) * TCGen.eval a b TCGen.b = (c9382 a b) := tc_inv a b (p51513 a b)
theorem p51515 : (c9383 a b) * TCGen.eval a b TCGen.B = (c8065 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c517 a b)) (p37448 a b)) (p12876 a b)) (p36756 a b)) (p12666 a b)) (p12664 a b)) (p39152 a b)) (p51507 a b)) (p51509 a b)) (p51511 a b)) (p51513 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c517 a b)) (p1449 a b)) (p5625 a b)) (p44848 a b)) (p16442 a b)) (p48764 a b)) rfl
theorem p51516 : (c8065 a b) * TCGen.eval a b TCGen.b = (c9383 a b) := tc_inv a b (p51515 a b)
theorem p51517 : (c4814 a b) * TCGen.eval a b TCGen.B = (c9384 a b) := rfl
theorem p51518 : (c9384 a b) * TCGen.eval a b TCGen.b = (c4814 a b) := tc_inv a b (p51517 a b)
theorem p51520 : (c9369 a b) * TCGen.eval a b TCGen.b = (c9385 a b) := rfl
theorem p51521 : (c9385 a b) * TCGen.eval a b TCGen.B = (c9369 a b) := tc_inv a b (p51520 a b)
theorem p51523 : (c7113 a b) * TCGen.eval a b TCGen.b = (c9386 a b) := rfl
theorem p51524 : (c9386 a b) * TCGen.eval a b TCGen.B = (c7113 a b) := tc_inv a b (p51523 a b)
theorem p51525 : (c9386 a b) * TCGen.eval a b TCGen.b = (c9387 a b) := rfl
theorem p51526 : (c9387 a b) * TCGen.eval a b TCGen.B = (c9386 a b) := tc_inv a b (p51525 a b)
theorem p51527 : (c9387 a b) * TCGen.eval a b TCGen.a = (c9384 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c518 a b)) (p7834 a b)) (p7853 a b)) (p39005 a b)) (p38994 a b)) (p51523 a b)) (p51525 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c518 a b)) (p1450 a b)) (p37463 a b)) (p16442 a b)) (p37468 a b)) (p51517 a b)) rfl
theorem p51528 : (c9384 a b) * TCGen.eval a b TCGen.A = (c9387 a b) := tc_inv a b (p51527 a b)
theorem p51529 : (c8753 a b) * TCGen.eval a b TCGen.B = (c9388 a b) := rfl
theorem p51530 : (c9388 a b) * TCGen.eval a b TCGen.b = (c8753 a b) := tc_inv a b (p51529 a b)
theorem p51531 : (c9388 a b) * TCGen.eval a b TCGen.a = (c9383 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c518 a b)) (p7834 a b)) (p6006 a b)) (p39002 a b)) (p38994 a b)) (p46344 a b)) (p51529 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c518 a b)) (p5625 a b)) (p44848 a b)) (p16442 a b)) (p48764 a b)) (p51516 a b)) rfl
theorem p51533 : (c7066 a b) * TCGen.eval a b TCGen.a = (c7074 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c518 a b)) (p7834 a b)) (p1165 a b)) (p5447 a b)) (p5903 a b)) (p5448 a b)) (p20432 a b)) (p22069 a b)) (p38690 a b)) (p28204 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c518 a b)) (p1450 a b)) (p37463 a b)) (p16442 a b)) (p16440 a b)) (p44895 a b)) (p44765 a b)) rfl
theorem p51534 : (c7074 a b) * TCGen.eval a b TCGen.A = (c7066 a b) := tc_inv a b (p51533 a b)
theorem p51537 : (c9353 a b) * TCGen.eval a b TCGen.b = (c9389 a b) := rfl
theorem p51539 : (c9389 a b) * TCGen.eval a b TCGen.a = (c9056 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c518 a b)) (p7834 a b)) (p7853 a b)) (p5513 a b)) (p38963 a b)) (p51219 a b)) (p51537 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c518 a b)) (p5625 a b)) (p37018 a b)) (p17406 a b)) (p8565 a b)) (p2115 a b)) (p2117 a b)) (p48017 a b)) (p43929 a b)) (p49160 a b)) rfl
theorem p51540 : (c9056 a b) * TCGen.eval a b TCGen.A = (c9389 a b) := tc_inv a b (p51539 a b)
theorem p51541 : (c9330 a b) * TCGen.eval a b TCGen.a = (c5824 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c518 a b)) (p7834 a b)) (p7853 a b)) (p7849 a b)) (p5113 a b)) (p43162 a b)) (p5100 a b)) (p46248 a b)) (p50993 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c518 a b)) (p1450 a b)) (p37448 a b)) (p12876 a b)) (p29478 a b)) (p29905 a b)) (p26084 a b)) (p28790 a b)) rfl
theorem p51542 : (c9330 a b) = (c6525 a b) := tc_col_i a b (p51541 a b) (p28786 a b) rfl
theorem p51543 : (c6525 a b) = (c9330 a b) := tc_sym (p51542 a b)
theorem p51544 : (c9330 a b) = (c6525 a b) := tc_sym (p51543 a b)
theorem p51545 : (c6525 a b) = (c9330 a b) := tc_sym (p51544 a b)
theorem p51546 : (c6525 a b) * TCGen.eval a b TCGen.A = (c9329 a b) := tc_cong a b (p51545 a b) (p50991 a b) rfl
theorem p51547 : (c9329 a b) * TCGen.eval a b TCGen.a = (c6525 a b) := tc_inv a b (p51546 a b)
theorem p51548 : (c6525 a b) = (c9330 a b) := tc_sym (p51544 a b)
theorem p51549 : (c6525 a b) * TCGen.eval a b TCGen.B = (c8749 a b) := tc_cong a b (p51548 a b) (p50992 a b) rfl
theorem p51550 : (c8749 a b) * TCGen.eval a b TCGen.b = (c6525 a b) := tc_inv a b (p51549 a b)
theorem p51551 : (c7531 a b) * TCGen.eval a b TCGen.b = (c5534 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c520 a b)) (p19499 a b)) (p4304 a b)) (p4306 a b)) (p4308 a b)) (p33288 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c520 a b)) (p19502 a b)) (p2915 a b)) (p7763 a b)) (p20335 a b)) (p51075 a b)) (p51077 a b)) rfl
theorem p51552 : (c5534 a b) * TCGen.eval a b TCGen.B = (c7531 a b) := tc_inv a b (p51551 a b)
theorem p51553 : (c4805 a b) * TCGen.eval a b TCGen.B = (c2238 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c520 a b)) (p19499 a b)) (p4304 a b)) (p19628 a b)) (p23886 a b)) (p23890 a b)) (p37540 a b)) (p16489 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c520 a b)) (p1457 a b)) (p19465 a b)) (p1695 a b)) (p7730 a b)) (p2733 a b)) (p7727 a b)) (p7723 a b)) (p7092 a b)) rfl
theorem p51554 : (c2238 a b) * TCGen.eval a b TCGen.b = (c4805 a b) := tc_inv a b (p51553 a b)
theorem p51555 : (c6828 a b) * TCGen.eval a b TCGen.b = (c9390 a b) := rfl
theorem p51556 : (c9390 a b) * TCGen.eval a b TCGen.B = (c6828 a b) := tc_inv a b (p51555 a b)
theorem p51557 : (c9390 a b) * TCGen.eval a b TCGen.a = (c9191 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c520 a b)) (p19499 a b)) (p4217 a b)) (p3645 a b)) (p4210 a b)) (p4219 a b)) (p4221 a b)) (p27472 a b)) (p51555 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c520 a b)) (p19502 a b)) (p2917 a b)) (p18118 a b)) (p7459 a b)) (p21644 a b)) (p7534 a b)) (p49696 a b)) rfl
theorem p51558 : (c9191 a b) * TCGen.eval a b TCGen.A = (c9390 a b) := tc_inv a b (p51557 a b)
theorem p51559 : (c1465 a b) * TCGen.eval a b TCGen.b = (c9391 a b) := rfl
theorem p51560 : (c9391 a b) * TCGen.eval a b TCGen.B = (c1465 a b) := tc_inv a b (p51559 a b)
theorem p51562 : (c4757 a b) * TCGen.eval a b TCGen.a = (c5520 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c521 a b)) (p19132 a b)) (p2324 a b)) (p19107 a b)) (p8653 a b)) (p18268 a b)) (p20971 a b)) (p18287 a b)) (p21971 a b)) (p16339 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c521 a b)) (p1458 a b)) (p19502 a b)) (p2915 a b)) (p7763 a b)) (p20335 a b)) (p39354 a b)) rfl
theorem p51563 : (c5520 a b) * TCGen.eval a b TCGen.A = (c4757 a b) := tc_inv a b (p51562 a b)
theorem p51564 : (c8136 a b) * TCGen.eval a b TCGen.A = (c9392 a b) := rfl
theorem p51565 : (c9392 a b) * TCGen.eval a b TCGen.a = (c8136 a b) := tc_inv a b (p51564 a b)
theorem p51566 : (c9392 a b) * TCGen.eval a b TCGen.b = (c7938 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c521 a b)) (p19132 a b)) (p39533 a b)) (p39526 a b)) (p8051 a b)) (p45709 a b)) (p41487 a b)) (p51564 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c521 a b)) (p1458 a b)) (p19499 a b)) (p3961 a b)) (p15960 a b)) (p16059 a b)) (p16061 a b)) (p36862 a b)) (p39043 a b)) rfl
theorem p51567 : (c7938 a b) * TCGen.eval a b TCGen.B = (c9392 a b) := tc_inv a b (p51566 a b)
theorem p51568 : (c9310 a b) * TCGen.eval a b TCGen.b = (c8489 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c525 a b)) (p18381 a b)) (p29041 a b)) (p9564 a b)) (p3188 a b)) (p49971 a b)) (p50753 a b)) (p50755 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c525 a b)) (p18348 a b)) (p1261 a b)) (p1259 a b)) (p8198 a b)) (p10448 a b)) (p10669 a b)) (p20698 a b)) (p43929 a b)) rfl
theorem p51569 : (c9310 a b) = (c9058 a b) := tc_col_i a b (p51568 a b) (p49163 a b) rfl
theorem p51570 : (c9058 a b) = (c9310 a b) := tc_sym (p51569 a b)
theorem p51571 : (c9310 a b) = (c9058 a b) := tc_sym (p51570 a b)
theorem p51572 : (c9058 a b) = (c9310 a b) := tc_sym (p51571 a b)
theorem p51573 : (c9058 a b) * TCGen.eval a b TCGen.A = (c9311 a b) := tc_cong a b (p51572 a b) (p50757 a b) rfl
theorem p51574 : (c9311 a b) * TCGen.eval a b TCGen.a = (c9058 a b) := tc_inv a b (p51573 a b)
theorem p51575 : (c9058 a b) = (c9310 a b) := tc_sym (p51571 a b)
theorem p51576 : (c9057 a b) = (c9309 a b) := tc_col a b (p51575 a b) (p48384 a b) (p50756 a b)
theorem p51577 : (c9309 a b) = (c9057 a b) := tc_sym (p51576 a b)
theorem p51578 : (c9057 a b) = (c9309 a b) := tc_sym (p51577 a b)
theorem p51579 : (c9057 a b) * TCGen.eval a b TCGen.A = (c9208 a b) := tc_cong a b (p51578 a b) (p50754 a b) rfl
theorem p51580 : (c9208 a b) * TCGen.eval a b TCGen.a = (c9057 a b) := tc_inv a b (p51579 a b)
theorem p51581 : (c7337 a b) * TCGen.eval a b TCGen.b = (c9393 a b) := rfl
theorem p51583 : (c9393 a b) * TCGen.eval a b TCGen.a = (c9059 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c525 a b)) (p18381 a b)) (p18383 a b)) (p8849 a b)) (p8851 a b)) (p38562 a b)) (p38572 a b)) (p35580 a b)) (p38653 a b)) (p38649 a b)) (p51581 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c525 a b)) (p9392 a b)) (p9394 a b)) (p37189 a b)) (p48365 a b)) (p51198 a b)) rfl
theorem p51585 : (c6498 a b) * TCGen.eval a b TCGen.b = (c7206 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c526 a b)) (p1468 a b)) (p9392 a b)) (p9394 a b)) (p48399 a b)) (p49683 a b)) (p50195 a b)) (p50238 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c526 a b)) (p1553 a b)) (p141 a b)) (p1582 a b)) (p1569 a b)) (p7301 a b)) (p29203 a b)) (p37101 a b)) (p30948 a b)) rfl
theorem p51586 : (c7206 a b) * TCGen.eval a b TCGen.B = (c6498 a b) := tc_inv a b (p51585 a b)
theorem p51587 : (c3562 a b) * TCGen.eval a b TCGen.a = (c9394 a b) := rfl
theorem p51588 : (c9394 a b) * TCGen.eval a b TCGen.A = (c3562 a b) := tc_inv a b (p51587 a b)
theorem p51589 : (c9394 a b) * TCGen.eval a b TCGen.a = (c9395 a b) := rfl
theorem p51591 : (c9395 a b) * TCGen.eval a b TCGen.B = (c8744 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c527 a b)) (p3466 a b)) (p50054 a b)) (p48980 a b)) (p51587 a b)) (p51589 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c527 a b)) (p1473 a b)) (p2596 a b)) (p48907 a b)) (p11254 a b)) (p48779 a b)) (p46233 a b)) rfl
theorem p51593 : (c5365 a b) * TCGen.eval a b TCGen.a = (c9396 a b) := rfl
theorem p51594 : (c9396 a b) * TCGen.eval a b TCGen.A = (c5365 a b) := tc_inv a b (p51593 a b)
theorem p51595 : (c9396 a b) * TCGen.eval a b TCGen.b = (c6224 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c527 a b)) (p3466 a b)) (p40846 a b)) (p40771 a b)) (p51593 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c527 a b)) (p1472 a b)) (p1333 a b)) (p20791 a b)) (p20800 a b)) (p2427 a b)) (p2425 a b)) (p49921 a b)) rfl
theorem p51596 : (c6224 a b) * TCGen.eval a b TCGen.B = (c9396 a b) := tc_inv a b (p51595 a b)
theorem p51597 : (c9396 a b) * TCGen.eval a b TCGen.B = (c9397 a b) := rfl
theorem p51598 : (c9397 a b) * TCGen.eval a b TCGen.b = (c9396 a b) := tc_inv a b (p51597 a b)
theorem p51599 : (c9397 a b) * TCGen.eval a b TCGen.B = (c820 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c527 a b)) (p3466 a b)) (p3468 a b)) (p40957 a b)) (p51593 a b)) (p51597 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c527 a b)) (p1473 a b)) (p1808 a b)) (p20791 a b)) (p20818 a b)) (p38259 a b)) (p2425 a b)) rfl
theorem p51600 : (c820 a b) * TCGen.eval a b TCGen.b = (c9397 a b) := tc_inv a b (p51599 a b)
theorem p51601 : (c9130 a b) * TCGen.eval a b TCGen.a = (c9398 a b) := rfl
theorem p51602 : (c9398 a b) * TCGen.eval a b TCGen.A = (c9130 a b) := tc_inv a b (p51601 a b)
theorem p51603 : (c9398 a b) * TCGen.eval a b TCGen.b = (c9399 a b) := rfl
theorem p51604 : (c9399 a b) * TCGen.eval a b TCGen.B = (c9398 a b) := tc_inv a b (p51603 a b)
theorem p51605 : (c9399 a b) * TCGen.eval a b TCGen.A = (c9400 a b) := rfl
theorem p51606 : (c9400 a b) * TCGen.eval a b TCGen.a = (c9399 a b) := tc_inv a b (p51605 a b)
theorem p51607 : (c9400 a b) * TCGen.eval a b TCGen.a = (c9115 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c527 a b)) (p3466 a b)) (p50054 a b)) (p48883 a b)) (p42229 a b)) (p42228 a b)) (p50044 a b)) (p49202 a b)) (p49200 a b)) (p49199 a b)) (p51601 a b)) (p51603 a b)) (p51605 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c527 a b)) (p3466 a b)) (p3468 a b)) (p48961 a b)) rfl
theorem p51608 : (c9399 a b) = (c9115 a b) := tc_col a b rfl (p51606 a b) (p51607 a b)
theorem p51609 : (c9115 a b) = (c9399 a b) := tc_sym (p51608 a b)
theorem p51610 : (c9399 a b) = (c9115 a b) := tc_sym (p51609 a b)
theorem p51611 : (c9115 a b) = (c9399 a b) := tc_sym (p51610 a b)
theorem p51612 : (c9115 a b) * TCGen.eval a b TCGen.A = (c9400 a b) := tc_cong a b (p51611 a b) (p51605 a b) rfl
theorem p51614 : (c9115 a b) = (c9399 a b) := tc_sym (p51610 a b)
theorem p51615 : (c9115 a b) * TCGen.eval a b TCGen.B = (c9398 a b) := tc_cong a b (p51614 a b) (p51604 a b) rfl
theorem p51616 : (c9398 a b) * TCGen.eval a b TCGen.b = (c9115 a b) := tc_inv a b (p51615 a b)
theorem p51617 : (c9394 a b) * TCGen.eval a b TCGen.B = (c9401 a b) := rfl
theorem p51618 : (c9401 a b) * TCGen.eval a b TCGen.b = (c9394 a b) := tc_inv a b (p51617 a b)
theorem p51619 : (c9401 a b) * TCGen.eval a b TCGen.A = (c9402 a b) := rfl
theorem p51620 : (c9402 a b) * TCGen.eval a b TCGen.a = (c9401 a b) := tc_inv a b (p51619 a b)
theorem p51621 : (c9401 a b) * TCGen.eval a b TCGen.a = (c9403 a b) := rfl
theorem p51622 : (c9403 a b) * TCGen.eval a b TCGen.A = (c9401 a b) := tc_inv a b (p51621 a b)
theorem p51623 : (c9403 a b) * TCGen.eval a b TCGen.B = (c4996 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c527 a b)) (p3466 a b)) (p50054 a b)) (p48980 a b)) (p11513 a b)) (p11514 a b)) (p51587 a b)) (p51617 a b)) (p51619 a b)) (p51620 a b)) (p51621 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c527 a b)) (p3466 a b)) (p40846 a b)) (p17055 a b)) (p50072 a b)) (p50071 a b)) rfl
theorem p51624 : (c4996 a b) * TCGen.eval a b TCGen.b = (c9403 a b) := tc_inv a b (p51623 a b)
theorem p51625 : (c6898 a b) * TCGen.eval a b TCGen.B = (c9404 a b) := rfl
theorem p51626 : (c9404 a b) * TCGen.eval a b TCGen.b = (c6898 a b) := tc_inv a b (p51625 a b)
theorem p51627 : (c9404 a b) * TCGen.eval a b TCGen.a = (c8699 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c527 a b)) (p3466 a b)) (p40846 a b)) (p40768 a b)) (p8293 a b)) (p12447 a b)) (p12449 a b)) (p40047 a b)) (p51625 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c527 a b)) (p1473 a b)) (p2596 a b)) (p20758 a b)) (p1909 a b)) (p2329 a b)) (p20775 a b)) (p45602 a b)) rfl
theorem p51629 : (c9403 a b) * TCGen.eval a b TCGen.a = (c8557 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c527 a b)) (p3466 a b)) (p40846 a b)) (p17055 a b)) (p51624 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c527 a b)) (p1472 a b)) (p20824 a b)) (p20860 a b)) (p20856 a b)) (p18296 a b)) (p2113 a b)) (p17235 a b)) (p17233 a b)) (p44890 a b)) (p16437 a b)) (p44895 a b)) rfl
theorem p51630 : (c9403 a b) = (c9371 a b) := tc_col_i a b (p51629 a b) (p51443 a b) rfl
theorem p51631 : (c9371 a b) = (c9403 a b) := tc_sym (p51630 a b)
theorem p51632 : (c9403 a b) = (c9371 a b) := tc_sym (p51631 a b)
theorem p51633 : (c9371 a b) = (c9403 a b) := tc_sym (p51632 a b)
theorem p51634 : (c9154 a b) = (c9401 a b) := tc_col a b (p51633 a b) (p51441 a b) (p51622 a b)
theorem p51635 : (c9401 a b) = (c9154 a b) := tc_sym (p51634 a b)
theorem p51636 : (c9371 a b) = (c9403 a b) := tc_sym (p51632 a b)
theorem p51637 : (c9371 a b) * TCGen.eval a b TCGen.B = (c4996 a b) := tc_cong a b (p51636 a b) (p51623 a b) rfl
theorem p51638 : (c4996 a b) * TCGen.eval a b TCGen.b = (c9371 a b) := tc_inv a b (p51637 a b)
theorem p51639 : (c9154 a b) = (c9401 a b) := tc_sym (p51635 a b)
theorem p51640 : (c9154 a b) * TCGen.eval a b TCGen.A = (c9402 a b) := tc_cong a b (p51639 a b) (p51619 a b) rfl
theorem p51641 : (c9402 a b) * TCGen.eval a b TCGen.a = (c9154 a b) := tc_inv a b (p51640 a b)
theorem p51642 : (c9154 a b) = (c9401 a b) := tc_sym (p51635 a b)
theorem p51643 : (c9147 a b) = (c9394 a b) := tc_col a b (p51642 a b) (p49406 a b) (p51618 a b)
theorem p51644 : (c9394 a b) = (c9147 a b) := tc_sym (p51643 a b)
theorem p51645 : (c9147 a b) = (c9394 a b) := tc_sym (p51644 a b)
theorem p51646 : (c9148 a b) = (c9395 a b) := tc_col a b (p51645 a b) (p49389 a b) (p51589 a b)
theorem p51647 : (c9395 a b) = (c9148 a b) := tc_sym (p51646 a b)
theorem p51648 : (c9147 a b) = (c9394 a b) := tc_sym (p51644 a b)
theorem p51649 : (c9171 a b) = (c3562 a b) := tc_col a b (p51648 a b) (p49454 a b) (p51588 a b)
theorem p51650 : (c3562 a b) = (c9171 a b) := tc_sym (p51649 a b)
theorem p51651 : (c9171 a b) = (c3562 a b) := tc_sym (p51650 a b)
theorem p51652 : (c9148 a b) = (c9395 a b) := tc_sym (p51647 a b)
theorem p51653 : (c9148 a b) * TCGen.eval a b TCGen.B = (c8744 a b) := tc_cong a b (p51652 a b) (p51591 a b) rfl
theorem p51655 : (c3562 a b) = (c9171 a b) := tc_sym (p51651 a b)
theorem p51656 : (c3562 a b) * TCGen.eval a b TCGen.a = (c9147 a b) := tc_cong a b (p51655 a b) (p49453 a b) rfl
theorem p51657 : (c9147 a b) * TCGen.eval a b TCGen.A = (c3562 a b) := tc_inv a b (p51656 a b)
theorem p51658 : (c3562 a b) = (c9171 a b) := tc_sym (p51651 a b)
theorem p51659 : (c7077 a b) = (c9170 a b) := tc_col a b (p51658 a b) (p48979 a b) (p49452 a b)
theorem p51660 : (c9170 a b) = (c7077 a b) := tc_sym (p51659 a b)
theorem p51661 : (c7077 a b) = (c9170 a b) := tc_sym (p51660 a b)
theorem p51662 : (c804 a b) = (c9169 a b) := tc_col a b (p51661 a b) (p36319 a b) (p49450 a b)
theorem p51663 : (c9169 a b) = (c804 a b) := tc_sym (p51662 a b)
theorem p51664 : (c804 a b) = (c9169 a b) := tc_sym (p51663 a b)
theorem p51665 : (c803 a b) = (c9168 a b) := tc_col a b (p51664 a b) (p2375 a b) (p49448 a b)
theorem p51666 : (c9168 a b) = (c803 a b) := tc_sym (p51665 a b)
theorem p51667 : (c803 a b) = (c9168 a b) := tc_sym (p51666 a b)
theorem p51668 : (c8937 a b) = (c9167 a b) := tc_col a b (p51667 a b) (p49521 a b) (p49446 a b)
theorem p51669 : (c9167 a b) = (c8937 a b) := tc_sym (p51668 a b)
theorem p51670 : (c8937 a b) = (c9167 a b) := tc_sym (p51669 a b)
theorem p51671 : (c8960 a b) = (c9166 a b) := tc_col a b (p51670 a b) (p47788 a b) (p49444 a b)
theorem p51672 : (c9166 a b) = (c8960 a b) := tc_sym (p51671 a b)
theorem p51673 : (c8960 a b) = (c9166 a b) := tc_sym (p51672 a b)
theorem p51674 : (c9196 a b) = (c9165 a b) := tc_col a b (p51673 a b) (p49735 a b) (p49442 a b)
theorem p51675 : (c9165 a b) = (c9196 a b) := tc_sym (p51674 a b)
theorem p51676 : (c9196 a b) = (c9165 a b) := tc_sym (p51675 a b)
theorem p51677 : (c9165 a b) = (c9196 a b) := tc_sym (p51676 a b)
theorem p51678 : (c9165 a b) * TCGen.eval a b TCGen.A = (c8960 a b) := tc_cong a b (p51677 a b) (p49736 a b) rfl
theorem p51679 : (c8960 a b) * TCGen.eval a b TCGen.a = (c9165 a b) := tc_inv a b (p51678 a b)
theorem p51680 : (c9165 a b) = (c9196 a b) := tc_sym (p51676 a b)
theorem p51681 : (c9164 a b) = (c9197 a b) := tc_col a b (p51680 a b) (p49440 a b) (p49737 a b)
theorem p51682 : (c9197 a b) = (c9164 a b) := tc_sym (p51681 a b)
theorem p51683 : (c9164 a b) = (c9197 a b) := tc_sym (p51682 a b)
theorem p51684 : (c9164 a b) * TCGen.eval a b TCGen.a = (c6818 a b) := tc_cong a b (p51683 a b) (p49739 a b) rfl
theorem p51685 : (c6818 a b) * TCGen.eval a b TCGen.A = (c9164 a b) := tc_inv a b (p51684 a b)
theorem p51686 : (c1180 a b) * TCGen.eval a b TCGen.a = (c9405 a b) := rfl
theorem p51687 : (c9405 a b) * TCGen.eval a b TCGen.A = (c1180 a b) := tc_inv a b (p51686 a b)
theorem p51688 : (c889 a b) * TCGen.eval a b TCGen.a = (c9406 a b) := rfl
theorem p51689 : (c9406 a b) * TCGen.eval a b TCGen.A = (c889 a b) := tc_inv a b (p51688 a b)
theorem p51691 : (c3495 a b) * TCGen.eval a b TCGen.a = (c9407 a b) := rfl
theorem p51692 : (c9407 a b) * TCGen.eval a b TCGen.A = (c3495 a b) := tc_inv a b (p51691 a b)
theorem p51693 : (c9407 a b) * TCGen.eval a b TCGen.b = (c7062 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c528 a b)) (p4801 a b)) (p39546 a b)) (p11254 a b)) (p11256 a b)) (p51691 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c528 a b)) (p1474 a b)) (p2377 a b)) (p36318 a b)) (p48980 a b)) (p11513 a b)) (p48982 a b)) rfl
theorem p51694 : (c7062 a b) * TCGen.eval a b TCGen.B = (c9407 a b) := tc_inv a b (p51693 a b)
theorem p51695 : (c9406 a b) * TCGen.eval a b TCGen.a = (c9408 a b) := rfl
theorem p51697 : (c9408 a b) * TCGen.eval a b TCGen.a = (c9409 a b) := rfl
theorem p51699 : (c9409 a b) * TCGen.eval a b TCGen.b = (c9410 a b) := rfl
theorem p51701 : (c9410 a b) * TCGen.eval a b TCGen.a = (c9400 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c528 a b)) (p4801 a b)) (p39546 a b)) (p48906 a b)) (p2594 a b)) (p51688 a b)) (p51695 a b)) (p51697 a b)) (p51699 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c528 a b)) (p1474 a b)) (p2377 a b)) (p36318 a b)) (p50055 a b)) (p3468 a b)) (p48961 a b)) (p51612 a b)) rfl
theorem p51702 : (c9400 a b) * TCGen.eval a b TCGen.A = (c9410 a b) := tc_inv a b (p51701 a b)
theorem p51703 : (c4739 a b) * TCGen.eval a b TCGen.a = (c8517 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c528 a b)) (p4801 a b)) (p39546 a b)) (p11254 a b)) (p48779 a b)) (p48780 a b)) (p11256 a b)) (p30882 a b)) (p16298 a b)) (p16297 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c528 a b)) (p4801 a b)) (p40854 a b)) (p44190 a b)) (p48965 a b)) (p48964 a b)) (p44188 a b)) rfl
theorem p51704 : (c8517 a b) * TCGen.eval a b TCGen.A = (c4739 a b) := tc_inv a b (p51703 a b)
theorem p51705 : (c8961 a b) * TCGen.eval a b TCGen.a = (c9411 a b) := rfl
theorem p51706 : (c9411 a b) * TCGen.eval a b TCGen.A = (c8961 a b) := tc_inv a b (p51705 a b)
theorem p51707 : (c9411 a b) * TCGen.eval a b TCGen.b = (c9412 a b) := rfl
theorem p51708 : (c9412 a b) * TCGen.eval a b TCGen.B = (c9411 a b) := tc_inv a b (p51707 a b)
theorem p51709 : (c9412 a b) * TCGen.eval a b TCGen.a = (c9413 a b) := rfl
theorem p51710 : (c9413 a b) * TCGen.eval a b TCGen.A = (c9412 a b) := tc_inv a b (p51709 a b)
theorem p51711 : (c9413 a b) * TCGen.eval a b TCGen.B = (c6043 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c528 a b)) (p4801 a b)) (p4803 a b)) (p50474 a b)) (p47793 a b)) (p51705 a b)) (p51707 a b)) (p51709 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c528 a b)) (p1808 a b)) (p20791 a b)) (p20800 a b)) (p38287 a b)) (p9972 a b)) (p13783 a b)) (p13791 a b)) (p24215 a b)) rfl
theorem p51712 : (c6043 a b) * TCGen.eval a b TCGen.b = (c9413 a b) := tc_inv a b (p51711 a b)
theorem p51713 : (c6848 a b) * TCGen.eval a b TCGen.A = (c9398 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c528 a b)) (p4801 a b)) (p4803 a b)) (p4805 a b)) (p39529 a b)) (p14261 a b)) (p34423 a b)) (p45781 a b)) (p31593 a b)) (p27508 a b)) (p27510 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c528 a b)) (p1474 a b)) (p3466 a b)) (p3468 a b)) (p48961 a b)) (p51615 a b)) rfl
theorem p51714 : (c9398 a b) * TCGen.eval a b TCGen.a = (c6848 a b) := tc_inv a b (p51713 a b)
theorem p51715 : (c9284 a b) * TCGen.eval a b TCGen.a = (c9414 a b) := rfl
theorem p51716 : (c9414 a b) * TCGen.eval a b TCGen.A = (c9284 a b) := tc_inv a b (p51715 a b)
theorem p51717 : (c9414 a b) * TCGen.eval a b TCGen.B = (c1461 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c535 a b)) (p1605 a b)) (p20818 a b)) (p20839 a b)) (p9399 a b)) (p9653 a b)) (p37176 a b)) (p50672 a b)) (p50674 a b)) (p50676 a b)) (p50653 a b)) (p51715 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c535 a b)) (p2208 a b)) (p20863 a b)) (p20871 a b)) (p4373 a b)) rfl
theorem p51718 : (c1461 a b) * TCGen.eval a b TCGen.b = (c9414 a b) := tc_inv a b (p51717 a b)
theorem p51719 : (c2773 a b) * TCGen.eval a b TCGen.b = (c9415 a b) := rfl
theorem p51720 : (c9415 a b) * TCGen.eval a b TCGen.B = (c2773 a b) := tc_inv a b (p51719 a b)
theorem p51721 : (c9415 a b) * TCGen.eval a b TCGen.A = (c9416 a b) := rfl
theorem p51722 : (c9416 a b) * TCGen.eval a b TCGen.a = (c9415 a b) := tc_inv a b (p51721 a b)
theorem p51723 : (c9416 a b) * TCGen.eval a b TCGen.b = (c3928 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c535 a b)) (p1605 a b)) (p20818 a b)) (p2535 a b)) (p9169 a b)) (p9171 a b)) (p51719 a b)) (p51721 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c535 a b)) (p2214 a b)) (p4771 a b)) (p18591 a b)) (p19412 a b)) (p4949 a b)) (p30304 a b)) (p5159 a b)) (p12959 a b)) rfl
theorem p51724 : (c3928 a b) * TCGen.eval a b TCGen.B = (c9416 a b) := tc_inv a b (p51723 a b)
theorem p51725 : (c8260 a b) * TCGen.eval a b TCGen.b = (c871 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c535 a b)) (p1605 a b)) (p20818 a b)) (p38259 a b)) (p2426 a b)) (p8337 a b)) (p50346 a b)) (p12513 a b)) (p44413 a b)) (p21063 a b)) (p42324 a b)) (p42322 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c535 a b)) (p2214 a b)) (p4557 a b)) (p2211 a b)) (p20863 a b)) rfl
theorem p51726 : (c8260 a b) = (c1462 a b) := tc_col_i a b (p51725 a b) (p20871 a b) rfl
theorem p51727 : (c1462 a b) = (c8260 a b) := tc_sym (p51726 a b)
theorem p51728 : (c8260 a b) = (c1462 a b) := tc_sym (p51727 a b)
theorem p51729 : (c1462 a b) = (c8260 a b) := tc_sym (p51728 a b)
theorem p51730 : (c1461 a b) = (c8259 a b) := tc_col a b (p51729 a b) (p4373 a b) (p42320 a b)
theorem p51731 : (c8259 a b) = (c1461 a b) := tc_sym (p51730 a b)
theorem p51732 : (c1462 a b) = (c8260 a b) := tc_sym (p51728 a b)
theorem p51733 : (c2306 a b) = (c8261 a b) := tc_col a b (p51732 a b) (p36377 a b) (p42321 a b)
theorem p51734 : (c8261 a b) = (c2306 a b) := tc_sym (p51733 a b)
theorem p51735 : (c1461 a b) = (c8259 a b) := tc_sym (p51731 a b)
theorem p51736 : (c9414 a b) = (c6875 a b) := tc_col a b (p51735 a b) (p51718 a b) (p42318 a b)
theorem p51737 : (c6875 a b) = (c9414 a b) := tc_sym (p51736 a b)
theorem p51738 : (c9414 a b) = (c6875 a b) := tc_sym (p51737 a b)
theorem p51739 : (c2306 a b) = (c8261 a b) := tc_sym (p51734 a b)
theorem p51740 : (c2305 a b) = (c8318 a b) := tc_col a b (p51739 a b) (p7307 a b) (p42507 a b)
theorem p51741 : (c8318 a b) = (c2305 a b) := tc_sym (p51740 a b)
theorem p51742 : (c2306 a b) = (c8261 a b) := tc_sym (p51734 a b)
theorem p51743 : (c8317 a b) = (c8282 a b) := tc_col a b (p51742 a b) (p42506 a b) (p42383 a b)
theorem p51744 : (c8282 a b) = (c8317 a b) := tc_sym (p51743 a b)
theorem p51745 : (c8317 a b) = (c8282 a b) := tc_sym (p51744 a b)
theorem p51746 : (c2306 a b) = (c8261 a b) := tc_sym (p51734 a b)
theorem p51747 : (c2306 a b) * TCGen.eval a b TCGen.B = (c2394 a b) := tc_cong a b (p51746 a b) (p42323 a b) rfl
theorem p51748 : (c2394 a b) * TCGen.eval a b TCGen.b = (c2306 a b) := tc_inv a b (p51747 a b)
theorem p51749 : (c6875 a b) = (c9414 a b) := tc_sym (p51738 a b)
theorem p51750 : (c6874 a b) = (c9284 a b) := tc_col a b (p51749 a b) (p27607 a b) (p51716 a b)
theorem p51751 : (c9284 a b) = (c6874 a b) := tc_sym (p51750 a b)
theorem p51752 : (c6875 a b) = (c9414 a b) := tc_sym (p51738 a b)
theorem p51753 : (c6875 a b) * TCGen.eval a b TCGen.B = (c1461 a b) := tc_cong a b (p51752 a b) (p51717 a b) rfl
theorem p51754 : (c1461 a b) * TCGen.eval a b TCGen.b = (c6875 a b) := tc_inv a b (p51753 a b)
theorem p51755 : (c2305 a b) = (c8318 a b) := tc_sym (p51741 a b)
theorem p51756 : (c2305 a b) * TCGen.eval a b TCGen.b = (c8322 a b) := tc_cong a b (p51755 a b) (p42574 a b) rfl
theorem p51757 : (c8322 a b) * TCGen.eval a b TCGen.B = (c2305 a b) := tc_inv a b (p51756 a b)
theorem p51758 : (c8282 a b) = (c8317 a b) := tc_sym (p51745 a b)
theorem p51759 : (c8282 a b) * TCGen.eval a b TCGen.a = (c2306 a b) := tc_cong a b (p51758 a b) (p42505 a b) rfl
theorem p51760 : (c2306 a b) * TCGen.eval a b TCGen.A = (c8282 a b) := tc_inv a b (p51759 a b)
theorem p51761 : (c8282 a b) = (c8317 a b) := tc_sym (p51745 a b)
theorem p51762 : (c8319 a b) = (c7165 a b) := tc_col a b (p51761 a b) (p42510 a b) (p42566 a b)
theorem p51763 : (c7165 a b) = (c8319 a b) := tc_sym (p51762 a b)
theorem p51764 : (c8319 a b) = (c7165 a b) := tc_sym (p51763 a b)
theorem p51765 : (c6874 a b) = (c9284 a b) := tc_sym (p51751 a b)
theorem p51766 : (c6873 a b) = (c9289 a b) := tc_col a b (p51765 a b) (p27605 a b) (p50669 a b)
theorem p51767 : (c9289 a b) = (c6873 a b) := tc_sym (p51766 a b)
theorem p51768 : (c6874 a b) = (c9284 a b) := tc_sym (p51751 a b)
theorem p51769 : (c6874 a b) * TCGen.eval a b TCGen.b = (c9280 a b) := tc_cong a b (p51768 a b) (p50651 a b) rfl
theorem p51770 : (c9280 a b) * TCGen.eval a b TCGen.B = (c6874 a b) := tc_inv a b (p51769 a b)
theorem p51771 : (c6874 a b) = (c9284 a b) := tc_sym (p51751 a b)
theorem p51772 : (c6900 a b) = (c9282 a b) := tc_col a b (p51771 a b) (p38489 a b) (p50652 a b)
theorem p51773 : (c9282 a b) = (c6900 a b) := tc_sym (p51772 a b)
theorem p51774 : (c7165 a b) = (c8319 a b) := tc_sym (p51764 a b)
theorem p51775 : (c7165 a b) * TCGen.eval a b TCGen.b = (c8282 a b) := tc_cong a b (p51774 a b) (p42511 a b) rfl
theorem p51776 : (c8282 a b) * TCGen.eval a b TCGen.B = (c7165 a b) := tc_inv a b (p51775 a b)
theorem p51777 : (c6873 a b) = (c9289 a b) := tc_sym (p51767 a b)
theorem p51778 : (c6872 a b) = (c9288 a b) := tc_col a b (p51777 a b) (p27603 a b) (p50667 a b)
theorem p51779 : (c9288 a b) = (c6872 a b) := tc_sym (p51778 a b)
theorem p51780 : (c6900 a b) = (c9282 a b) := tc_sym (p51773 a b)
theorem p51781 : (c6899 a b) = (c9118 a b) := tc_col a b (p51780 a b) (p27668 a b) (p50644 a b)
theorem p51782 : (c9118 a b) = (c6899 a b) := tc_sym (p51781 a b)
theorem p51783 : (c6900 a b) = (c9282 a b) := tc_sym (p51773 a b)
theorem p51784 : (c6900 a b) * TCGen.eval a b TCGen.A = (c9291 a b) := tc_cong a b (p51783 a b) (p50677 a b) rfl
theorem p51785 : (c9291 a b) * TCGen.eval a b TCGen.a = (c6900 a b) := tc_inv a b (p51784 a b)
theorem p51786 : (c6900 a b) = (c9282 a b) := tc_sym (p51773 a b)
theorem p51787 : (c6900 a b) * TCGen.eval a b TCGen.B = (c9281 a b) := tc_cong a b (p51786 a b) (p50643 a b) rfl
theorem p51788 : (c9281 a b) * TCGen.eval a b TCGen.b = (c6900 a b) := tc_inv a b (p51787 a b)
theorem p51789 : (c6872 a b) = (c9288 a b) := tc_sym (p51779 a b)
theorem p51790 : (c6872 a b) * TCGen.eval a b TCGen.b = (c2870 a b) := tc_cong a b (p51789 a b) (p50665 a b) rfl
theorem p51791 : (c2870 a b) * TCGen.eval a b TCGen.B = (c6872 a b) := tc_inv a b (p51790 a b)
theorem p51792 : (c6899 a b) = (c9118 a b) := tc_sym (p51782 a b)
theorem p51793 : (c6899 a b) * TCGen.eval a b TCGen.a = (c4318 a b) := tc_cong a b (p51792 a b) (p49167 a b) rfl
theorem p51794 : (c4318 a b) * TCGen.eval a b TCGen.A = (c6899 a b) := tc_inv a b (p51793 a b)
theorem p51795 : (c6899 a b) = (c9118 a b) := tc_sym (p51782 a b)
theorem p51796 : (c6899 a b) * TCGen.eval a b TCGen.b = (c4278 a b) := tc_cong a b (p51795 a b) (p49166 a b) rfl
theorem p51797 : (c4278 a b) * TCGen.eval a b TCGen.B = (c6899 a b) := tc_inv a b (p51796 a b)
theorem p51798 : (c6899 a b) = (c9118 a b) := tc_sym (p51782 a b)
theorem p51799 : (c6898 a b) = (c9279 a b) := tc_col a b (p51798 a b) (p27666 a b) (p50587 a b)
theorem p51800 : (c9279 a b) = (c6898 a b) := tc_sym (p51799 a b)
theorem p51801 : (c6898 a b) = (c9279 a b) := tc_sym (p51800 a b)
theorem p51802 : (c3770 a b) = (c9297 a b) := tc_col a b (p51801 a b) (p40048 a b) (p50705 a b)
theorem p51803 : (c9297 a b) = (c3770 a b) := tc_sym (p51802 a b)
theorem p51804 : (c6898 a b) = (c9279 a b) := tc_sym (p51800 a b)
theorem p51805 : (c9404 a b) = (c4279 a b) := tc_col a b (p51804 a b) (p51625 a b) (p50714 a b)
theorem p51806 : (c4279 a b) = (c9404 a b) := tc_sym (p51805 a b)
theorem p51807 : (c9404 a b) = (c4279 a b) := tc_sym (p51806 a b)
theorem p51808 : (c3770 a b) = (c9297 a b) := tc_sym (p51803 a b)
theorem p51809 : (c3771 a b) = (c9296 a b) := tc_col a b (p51808 a b) (p12451 a b) (p50703 a b)
theorem p51810 : (c9296 a b) = (c3771 a b) := tc_sym (p51809 a b)
theorem p51811 : (c4279 a b) = (c9404 a b) := tc_sym (p51807 a b)
theorem p51812 : (c4280 a b) = (c8699 a b) := tc_col a b (p51811 a b) (p14679 a b) (p51627 a b)
theorem p51813 : (c8699 a b) = (c4280 a b) := tc_sym (p51812 a b)
theorem p51814 : (c4279 a b) = (c9404 a b) := tc_sym (p51807 a b)
theorem p51815 : (c4279 a b) * TCGen.eval a b TCGen.b = (c6898 a b) := tc_cong a b (p51814 a b) (p51626 a b) rfl
theorem p51816 : (c6898 a b) * TCGen.eval a b TCGen.B = (c4279 a b) := tc_inv a b (p51815 a b)
theorem p51817 : (c3771 a b) = (c9296 a b) := tc_sym (p51810 a b)
theorem p51818 : (c7407 a b) = (c9295 a b) := tc_col a b (p51817 a b) (p40059 a b) (p50701 a b)
theorem p51819 : (c9295 a b) = (c7407 a b) := tc_sym (p51818 a b)
theorem p51820 : (c4280 a b) = (c8699 a b) := tc_sym (p51813 a b)
theorem p51821 : (c4280 a b) * TCGen.eval a b TCGen.b = (c5405 a b) := tc_cong a b (p51820 a b) (p45601 a b) rfl
theorem p51822 : (c5405 a b) * TCGen.eval a b TCGen.B = (c4280 a b) := tc_inv a b (p51821 a b)
theorem p51823 : (c4280 a b) = (c8699 a b) := tc_sym (p51813 a b)
theorem p51824 : (c4281 a b) = (c8698 a b) := tc_col a b (p51823 a b) (p14681 a b) (p45600 a b)
theorem p51825 : (c8698 a b) = (c4281 a b) := tc_sym (p51824 a b)
theorem p51826 : (c7407 a b) = (c9295 a b) := tc_sym (p51819 a b)
theorem p51827 : (c7407 a b) * TCGen.eval a b TCGen.B = (c9294 a b) := tc_cong a b (p51826 a b) (p50699 a b) rfl
theorem p51829 : (c4281 a b) = (c8698 a b) := tc_sym (p51825 a b)
theorem p51830 : (c4281 a b) * TCGen.eval a b TCGen.A = (c8697 a b) := tc_cong a b (p51829 a b) (p45598 a b) rfl
theorem p51831 : (c8697 a b) * TCGen.eval a b TCGen.a = (c4281 a b) := tc_inv a b (p51830 a b)
theorem p51832 : (c5256 a b) * TCGen.eval a b TCGen.b = (c3791 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c539 a b)) (p12045 a b)) (p1351 a b)) (p2286 a b)) (p2200 a b)) (p12066 a b)) (p50970 a b)) (p8688 a b)) (p19738 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c539 a b)) (p4447 a b)) (p4818 a b)) (p40950 a b)) rfl
theorem p51833 : (c5256 a b) = (c4964 a b) := tc_col_i a b (p51832 a b) (p45536 a b) rfl
theorem p51834 : (c4964 a b) = (c5256 a b) := tc_sym (p51833 a b)
theorem p51835 : (c5256 a b) = (c4964 a b) := tc_sym (p51834 a b)
theorem p51836 : (c4964 a b) = (c5256 a b) := tc_sym (p51835 a b)
theorem p51837 : (c4964 a b) * TCGen.eval a b TCGen.A = (c2640 a b) := tc_cong a b (p51836 a b) (p19739 a b) rfl
theorem p51838 : (c2640 a b) * TCGen.eval a b TCGen.a = (c4964 a b) := tc_inv a b (p51837 a b)
theorem p51839 : (c4964 a b) = (c5256 a b) := tc_sym (p51835 a b)
theorem p51840 : (c4965 a b) = (c4961 a b) := tc_col a b (p51839 a b) (p16976 a b) (p50352 a b)
theorem p51841 : (c4961 a b) = (c4965 a b) := tc_sym (p51840 a b)
theorem p51842 : (c4965 a b) = (c4961 a b) := tc_sym (p51841 a b)
theorem p51843 : (c4961 a b) = (c4965 a b) := tc_sym (p51842 a b)
theorem p51844 : (c4962 a b) = (c4966 a b) := tc_col a b (p51843 a b) (p16966 a b) (p16978 a b)
theorem p51845 : (c4966 a b) = (c4962 a b) := tc_sym (p51844 a b)
theorem p51846 : (c4961 a b) = (c4965 a b) := tc_sym (p51842 a b)
theorem p51847 : (c4961 a b) * TCGen.eval a b TCGen.b = (c4964 a b) := tc_cong a b (p51846 a b) (p16977 a b) rfl
theorem p51848 : (c4964 a b) * TCGen.eval a b TCGen.B = (c4961 a b) := tc_inv a b (p51847 a b)
theorem p51849 : (c4962 a b) = (c4966 a b) := tc_sym (p51845 a b)
theorem p51850 : (c4963 a b) = (c4967 a b) := tc_col a b (p51849 a b) (p16968 a b) (p16980 a b)
theorem p51851 : (c4967 a b) = (c4963 a b) := tc_sym (p51850 a b)
theorem p51852 : (c4963 a b) = (c4967 a b) := tc_sym (p51851 a b)
theorem p51853 : (c4963 a b) * TCGen.eval a b TCGen.B = (c4968 a b) := tc_cong a b (p51852 a b) (p16982 a b) rfl
theorem p51854 : (c4968 a b) * TCGen.eval a b TCGen.b = (c4963 a b) := tc_inv a b (p51853 a b)
theorem p51855 : (c9371 a b) * TCGen.eval a b TCGen.b = (c5618 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c539 a b)) (p12045 a b)) (p1350 a b)) (p12029 a b)) (p4274 a b)) (p12757 a b)) (p49408 a b)) (p51440 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c539 a b)) (p4447 a b)) (p9513 a b)) (p16716 a b)) (p39479 a b)) rfl
theorem p51856 : (c5618 a b) * TCGen.eval a b TCGen.B = (c9371 a b) := tc_inv a b (p51855 a b)
theorem p51857 : (c9182 a b) * TCGen.eval a b TCGen.a = (c9417 a b) := rfl
theorem p51858 : (c9417 a b) * TCGen.eval a b TCGen.A = (c9182 a b) := tc_inv a b (p51857 a b)
theorem p51859 : (c9417 a b) * TCGen.eval a b TCGen.a = (c9180 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c539 a b)) (p12045 a b)) (p1351 a b)) (p2286 a b)) (p2506 a b)) (p47461 a b)) (p7069 a b)) (p11262 a b)) (p49657 a b)) (p51857 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c539 a b)) (p4447 a b)) (p9513 a b)) (p16716 a b)) (p16714 a b)) (p50092 a b)) (p49650 a b)) rfl
theorem p51860 : (c9180 a b) * TCGen.eval a b TCGen.A = (c9417 a b) := tc_inv a b (p51859 a b)
theorem p51861 : (c9179 a b) * TCGen.eval a b TCGen.a = (c9418 a b) := rfl
theorem p51863 : (c9418 a b) * TCGen.eval a b TCGen.a = (c7888 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c539 a b)) (p12045 a b)) (p1351 a b)) (p4438 a b)) (p2509 a b)) (p47461 a b)) (p7069 a b)) (p28447 a b)) (p49649 a b)) (p51861 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c539 a b)) (p1613 a b)) (p4439 a b)) (p16716 a b)) (p16714 a b)) (p16712 a b)) (p50105 a b)) rfl
theorem p51864 : (c7888 a b) * TCGen.eval a b TCGen.A = (c9418 a b) := tc_inv a b (p51863 a b)
theorem p51865 : (c8385 a b) * TCGen.eval a b TCGen.B = (c9419 a b) := rfl
theorem p51866 : (c9419 a b) * TCGen.eval a b TCGen.b = (c8385 a b) := tc_inv a b (p51865 a b)
theorem p51867 : (c9419 a b) * TCGen.eval a b TCGen.a = (c9420 a b) := rfl
theorem p51868 : (c9420 a b) * TCGen.eval a b TCGen.A = (c9419 a b) := tc_inv a b (p51867 a b)
theorem p51869 : (c9420 a b) * TCGen.eval a b TCGen.b = (c8348 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c539 a b)) (p12045 a b)) (p1350 a b)) (p12003 a b)) (p12020 a b)) (p7640 a b)) (p12521 a b)) (p43024 a b)) (p51865 a b)) (p51867 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c539 a b)) (p1613 a b)) (p1615 a b)) (p12087 a b)) (p12083 a b)) (p16846 a b)) (p42856 a b)) rfl
theorem p51870 : (c8348 a b) * TCGen.eval a b TCGen.B = (c9420 a b) := tc_inv a b (p51869 a b)
theorem p51871 : (c3721 a b) * TCGen.eval a b TCGen.b = (c9421 a b) := rfl
theorem p51872 : (c9421 a b) * TCGen.eval a b TCGen.B = (c3721 a b) := tc_inv a b (p51871 a b)
theorem p51873 : (c9421 a b) * TCGen.eval a b TCGen.a = (c9422 a b) := rfl
theorem p51874 : (c9422 a b) * TCGen.eval a b TCGen.A = (c9421 a b) := tc_inv a b (p51873 a b)
theorem p51875 : (c9422 a b) * TCGen.eval a b TCGen.b = (c7933 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c539 a b)) (p12045 a b)) (p1350 a b)) (p1348 a b)) (p8352 a b)) (p22423 a b)) (p11040 a b)) (p22398 a b)) (p51871 a b)) (p51873 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c539 a b)) (p4447 a b)) (p8430 a b)) (p39488 a b)) (p45509 a b)) (p38105 a b)) (p38107 a b)) rfl
theorem p51876 : (c7933 a b) * TCGen.eval a b TCGen.B = (c9422 a b) := tc_inv a b (p51875 a b)
theorem p51877 : (c8334 a b) * TCGen.eval a b TCGen.b = (c9423 a b) := rfl
theorem p51879 : (c9423 a b) * TCGen.eval a b TCGen.a = (c9424 a b) := rfl
theorem p51881 : (c9424 a b) * TCGen.eval a b TCGen.a = (c7206 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c542 a b)) (p1570 a b)) (p1591 a b)) (p2559 a b)) (p2561 a b)) (p42638 a b)) (p48630 a b)) (p42678 a b)) (p51877 a b)) (p51879 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c542 a b)) (p7301 a b)) (p7299 a b)) (p37115 a b)) (p37117 a b)) (p37101 a b)) (p30948 a b)) rfl
theorem p51883 : (c8534 a b) * TCGen.eval a b TCGen.a = (c4760 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c542 a b)) (p1570 a b)) (p1591 a b)) (p2559 a b)) (p2571 a b)) (p9475 a b)) (p9477 a b)) (p13291 a b)) (p44306 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c542 a b)) (p8403 a b)) (p9285 a b)) (p47500 a b)) (p17016 a b)) (p49987 a b)) (p16515 a b)) (p16348 a b)) rfl
theorem p51884 : (c4760 a b) * TCGen.eval a b TCGen.A = (c8534 a b) := tc_inv a b (p51883 a b)
theorem p51885 : (c3478 a b) * TCGen.eval a b TCGen.a = (c9425 a b) := rfl
theorem p51886 : (c9425 a b) * TCGen.eval a b TCGen.A = (c3478 a b) := tc_inv a b (p51885 a b)
theorem p51887 : (c9425 a b) * TCGen.eval a b TCGen.b = (c9426 a b) := rfl
theorem p51889 : (c9426 a b) * TCGen.eval a b TCGen.b = (c9427 a b) := rfl
theorem p51891 : (c9427 a b) * TCGen.eval a b TCGen.a = (c4552 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c543 a b)) (p2559 a b)) (p29169 a b)) (p8403 a b)) (p39319 a b)) (p37124 a b)) (p51885 a b)) (p51887 a b)) (p51889 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c543 a b)) (p1599 a b)) (p2705 a b)) (p3150 a b)) (p20530 a b)) (p3174 a b)) (p3220 a b)) (p15498 a b)) rfl
theorem p51893 : (c3486 a b) * TCGen.eval a b TCGen.A = (c8333 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c543 a b)) (p2559 a b)) (p29169 a b)) (p7301 a b)) (p7299 a b)) (p7298 a b)) (p29203 a b)) (p37101 a b)) (p30948 a b)) (p30949 a b)) (p11226 a b)) (p26011 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c543 a b)) (p2559 a b)) (p2561 a b)) (p42681 a b)) (p42679 a b)) rfl
theorem p51894 : (c3486 a b) = (c8334 a b) := tc_col_i a b (p51893 a b) (p42678 a b) rfl
theorem p51895 : (c8334 a b) = (c3486 a b) := tc_sym (p51894 a b)
theorem p51896 : (c3486 a b) = (c8334 a b) := tc_sym (p51895 a b)
theorem p51897 : (c3486 a b) * TCGen.eval a b TCGen.a = (c876 a b) := tc_cong a b (p51896 a b) (p42680 a b) rfl
theorem p51898 : (c876 a b) * TCGen.eval a b TCGen.A = (c3486 a b) := tc_inv a b (p51897 a b)
theorem p51899 : (c3486 a b) = (c8334 a b) := tc_sym (p51895 a b)
theorem p51900 : (c3486 a b) * TCGen.eval a b TCGen.A = (c8333 a b) := tc_cong a b (p51899 a b) (p42679 a b) rfl
theorem p51901 : (c8333 a b) * TCGen.eval a b TCGen.a = (c3486 a b) := tc_inv a b (p51900 a b)
theorem p51902 : (c3486 a b) = (c8334 a b) := tc_sym (p51895 a b)
theorem p51903 : (c3483 a b) = (c9423 a b) := tc_col a b (p51902 a b) (p26012 a b) (p51877 a b)
theorem p51904 : (c9423 a b) = (c3483 a b) := tc_sym (p51903 a b)
theorem p51905 : (c3483 a b) = (c9423 a b) := tc_sym (p51904 a b)
theorem p51906 : (c9340 a b) = (c9424 a b) := tc_col a b (p51905 a b) (p51020 a b) (p51879 a b)
theorem p51907 : (c9424 a b) = (c9340 a b) := tc_sym (p51906 a b)
theorem p51908 : (c9340 a b) = (c9424 a b) := tc_sym (p51907 a b)
theorem p51909 : (c9340 a b) * TCGen.eval a b TCGen.a = (c7206 a b) := tc_cong a b (p51908 a b) (p51881 a b) rfl
theorem p51910 : (c7206 a b) * TCGen.eval a b TCGen.A = (c9340 a b) := tc_inv a b (p51909 a b)
theorem p51915 : (c4972 a b) * TCGen.eval a b TCGen.a = (c4602 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c543 a b)) (p2559 a b)) (p2561 a b)) (p51898 a b)) (p11236 a b)) (p1872 a b)) (p1874 a b)) (p362 a b)) (p2920 a b)) (p8787 a b)) (p9037 a b)) (p31063 a b)) (p16995 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c543 a b)) (p1593 a b)) (p3204 a b)) (p15733 a b)) rfl
theorem p51916 : (c4972 a b) = (c4601 a b) := tc_col_i a b (p51915 a b) (p15731 a b) rfl
theorem p51917 : (c4601 a b) = (c4972 a b) := tc_sym (p51916 a b)
theorem p51918 : (c4972 a b) = (c4601 a b) := tc_sym (p51917 a b)
theorem p51919 : (c4601 a b) = (c4972 a b) := tc_sym (p51918 a b)
theorem p51920 : (c5250 a b) = (c4971 a b) := tc_col a b (p51919 a b) (p19664 a b) (p16993 a b)
theorem p51921 : (c4971 a b) = (c5250 a b) := tc_sym (p51920 a b)
theorem p51922 : (c5250 a b) = (c4971 a b) := tc_sym (p51921 a b)
theorem p51923 : (c4601 a b) = (c4972 a b) := tc_sym (p51918 a b)
theorem p51924 : (c4601 a b) * TCGen.eval a b TCGen.b = (c4973 a b) := tc_cong a b (p51923 a b) (p16994 a b) rfl
theorem p51925 : (c4973 a b) * TCGen.eval a b TCGen.B = (c4601 a b) := tc_inv a b (p51924 a b)
theorem p51926 : (c4971 a b) = (c5250 a b) := tc_sym (p51922 a b)
theorem p51927 : (c4971 a b) * TCGen.eval a b TCGen.a = (c4601 a b) := tc_cong a b (p51926 a b) (p19663 a b) rfl
theorem p51928 : (c4601 a b) * TCGen.eval a b TCGen.A = (c4971 a b) := tc_inv a b (p51927 a b)
theorem p51929 : (c4971 a b) = (c5250 a b) := tc_sym (p51922 a b)
theorem p51930 : (c4971 a b) * TCGen.eval a b TCGen.A = (c6414 a b) := tc_cong a b (p51929 a b) (p44160 a b) rfl
theorem p51931 : (c6414 a b) * TCGen.eval a b TCGen.a = (c4971 a b) := tc_inv a b (p51930 a b)
theorem p51932 : (c4971 a b) = (c5250 a b) := tc_sym (p51922 a b)
theorem p51933 : (c4970 a b) = (c5252 a b) := tc_col a b (p51932 a b) (p16991 a b) (p39843 a b)
theorem p51934 : (c5252 a b) = (c4970 a b) := tc_sym (p51933 a b)
theorem p51935 : (c4971 a b) = (c5250 a b) := tc_sym (p51922 a b)
theorem p51936 : (c4971 a b) * TCGen.eval a b TCGen.B = (c4355 a b) := tc_cong a b (p51935 a b) (p19971 a b) rfl
theorem p51937 : (c4355 a b) * TCGen.eval a b TCGen.b = (c4971 a b) := tc_inv a b (p51936 a b)
theorem p51938 : (c4970 a b) = (c5252 a b) := tc_sym (p51934 a b)
theorem p51939 : (c4970 a b) * TCGen.eval a b TCGen.b = (c4354 a b) := tc_cong a b (p51938 a b) (p19729 a b) rfl
theorem p51940 : (c4354 a b) * TCGen.eval a b TCGen.B = (c4970 a b) := tc_inv a b (p51939 a b)
theorem p51941 : (c7789 a b) * TCGen.eval a b TCGen.b = (c1137 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c543 a b)) (p2559 a b)) (p2561 a b)) (p2563 a b)) (p44233 a b)) (p9475 a b)) (p37316 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c543 a b)) (p1599 a b)) (p2705 a b)) (p1596 a b)) (p3371 a b)) (p15958 a b)) (p16059 a b)) (p16087 a b)) (p3367 a b)) (p3365 a b)) rfl
theorem p51942 : (c1137 a b) * TCGen.eval a b TCGen.B = (c7789 a b) := tc_inv a b (p51941 a b)
theorem p51943 : (c8329 a b) * TCGen.eval a b TCGen.B = (c8854 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c543 a b)) (p2559 a b)) (p2571 a b)) (p44234 a b)) (p2564 a b)) (p42638 a b)) (p42640 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c543 a b)) (p1593 a b)) (p1595 a b)) (p2704 a b)) (p3156 a b)) (p3136 a b)) (p3392 a b)) (p3394 a b)) (p42771 a b)) (p47335 a b)) rfl
theorem p51944 : (c8854 a b) * TCGen.eval a b TCGen.b = (c8329 a b) := tc_inv a b (p51943 a b)
theorem p51945 : (c3364 a b) * TCGen.eval a b TCGen.b = (c9429 a b) := rfl
theorem p51946 : (c9429 a b) * TCGen.eval a b TCGen.B = (c3364 a b) := tc_inv a b (p51945 a b)
theorem p51949 : (c3364 a b) * TCGen.eval a b TCGen.B = (c9345 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c544 a b)) (p3204 a b)) (p19508 a b)) (p5316 a b)) (p3619 a b)) (p20141 a b)) (p10884 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c544 a b)) (p1595 a b)) (p2704 a b)) (p3156 a b)) (p3137 a b)) (p20598 a b)) (p47613 a b)) (p50544 a b)) (p50431 a b)) (p51146 a b)) rfl
theorem p51950 : (c9345 a b) * TCGen.eval a b TCGen.b = (c3364 a b) := tc_inv a b (p51949 a b)
theorem p51951 : (c8715 a b) * TCGen.eval a b TCGen.B = (c4634 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c544 a b)) (p3204 a b)) (p30757 a b)) (p30747 a b)) (p4725 a b)) (p19483 a b)) (p6534 a b)) (p6247 a b)) (p14125 a b)) (p2126 a b)) (p48075 a b)) (p45880 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c544 a b)) (p1595 a b)) (p3150 a b)) (p3452 a b)) (p16018 a b)) rfl
theorem p51952 : (c4634 a b) * TCGen.eval a b TCGen.b = (c8715 a b) := tc_inv a b (p51951 a b)
theorem p51953 : (c4047 a b) * TCGen.eval a b TCGen.b = (c4760 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c544 a b)) (p3204 a b)) (p30757 a b)) (p30750 a b)) (p2817 a b)) (p30709 a b)) (p30684 a b)) (p20363 a b)) (p13367 a b)) (p13395 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c544 a b)) (p1594 a b)) (p2559 a b)) (p2571 a b)) (p29177 a b)) (p44306 a b)) (p51883 a b)) rfl
theorem p51954 : (c4760 a b) * TCGen.eval a b TCGen.B = (c4047 a b) := tc_inv a b (p51953 a b)
theorem p51955 : (c7064 a b) * TCGen.eval a b TCGen.b = (c1097 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c544 a b)) (p3204 a b)) (p30757 a b)) (p3011 a b)) (p39838 a b)) (p25662 a b)) (p29983 a b)) (p28198 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c544 a b)) (p1594 a b)) (p1599 a b)) (p2705 a b)) (p3150 a b)) (p3452 a b)) (p3450 a b)) (p43781 a b)) (p3243 a b)) rfl
theorem p51956 : (c7064 a b) = (c7021 a b) := tc_col_i a b (p51955 a b) (p28012 a b) rfl
theorem p51957 : (c7021 a b) = (c7064 a b) := tc_sym (p51956 a b)
theorem p51958 : (c7064 a b) = (c7021 a b) := tc_sym (p51957 a b)
theorem p51959 : (c7021 a b) = (c7064 a b) := tc_sym (p51958 a b)
theorem p51960 : (c6971 a b) = (c7065 a b) := tc_col a b (p51959 a b) (p28014 a b) (p28200 a b)
theorem p51961 : (c7065 a b) = (c6971 a b) := tc_sym (p51960 a b)
theorem p51962 : (c7021 a b) = (c7064 a b) := tc_sym (p51958 a b)
theorem p51963 : (c7074 a b) = (c8554 a b) := tc_col a b (p51962 a b) (p28228 a b) (p44758 a b)
theorem p51964 : (c8554 a b) = (c7074 a b) := tc_sym (p51963 a b)
theorem p51965 : (c7021 a b) = (c7064 a b) := tc_sym (p51958 a b)
theorem p51966 : (c7067 a b) = (c7063 a b) := tc_col a b (p51965 a b) (p28207 a b) (p28199 a b)
theorem p51967 : (c7063 a b) = (c7067 a b) := tc_sym (p51966 a b)
theorem p51968 : (c7067 a b) = (c7063 a b) := tc_sym (p51967 a b)
theorem p51969 : (c6971 a b) = (c7065 a b) := tc_sym (p51961 a b)
theorem p51970 : (c7066 a b) = (c7337 a b) := tc_col a b (p51969 a b) (p28204 a b) (p38649 a b)
theorem p51971 : (c7337 a b) = (c7066 a b) := tc_sym (p51970 a b)
theorem p51972 : (c6971 a b) = (c7065 a b) := tc_sym (p51961 a b)
theorem p51973 : (c6970 a b) = (c1823 a b) := tc_col a b (p51972 a b) (p27891 a b) (p38652 a b)
theorem p51974 : (c1823 a b) = (c6970 a b) := tc_sym (p51973 a b)
theorem p51975 : (c6970 a b) = (c1823 a b) := tc_sym (p51974 a b)
theorem p51976 : (c7074 a b) = (c8554 a b) := tc_sym (p51964 a b)
theorem p51977 : (c7074 a b) * TCGen.eval a b TCGen.B = (c8553 a b) := tc_cong a b (p51976 a b) (p44756 a b) rfl
theorem p51978 : (c8553 a b) * TCGen.eval a b TCGen.b = (c7074 a b) := tc_inv a b (p51977 a b)
theorem p51979 : (c7063 a b) = (c7067 a b) := tc_sym (p51968 a b)
theorem p51980 : (c7063 a b) * TCGen.eval a b TCGen.b = (c7021 a b) := tc_cong a b (p51979 a b) (p28208 a b) rfl
theorem p51981 : (c7021 a b) * TCGen.eval a b TCGen.B = (c7063 a b) := tc_inv a b (p51980 a b)
theorem p51982 : (c7066 a b) = (c7337 a b) := tc_sym (p51971 a b)
theorem p51983 : (c7080 a b) = (c9393 a b) := tc_col a b (p51982 a b) (p28245 a b) (p51581 a b)
theorem p51984 : (c9393 a b) = (c7080 a b) := tc_sym (p51983 a b)
theorem p51985 : (c7066 a b) = (c7337 a b) := tc_sym (p51971 a b)
theorem p51986 : (c7066 a b) * TCGen.eval a b TCGen.B = (c7336 a b) := tc_cong a b (p51985 a b) (p32157 a b) rfl
theorem p51987 : (c7336 a b) * TCGen.eval a b TCGen.b = (c7066 a b) := tc_inv a b (p51986 a b)
theorem p51988 : (c1823 a b) = (c6970 a b) := tc_sym (p51975 a b)
theorem p51989 : (c2365 a b) = (c6969 a b) := tc_col a b (p51988 a b) (p35581 a b) (p27889 a b)
theorem p51990 : (c6969 a b) = (c2365 a b) := tc_sym (p51989 a b)
theorem p51991 : (c1823 a b) = (c6970 a b) := tc_sym (p51975 a b)
theorem p51992 : (c1823 a b) * TCGen.eval a b TCGen.B = (c6971 a b) := tc_cong a b (p51991 a b) (p27890 a b) rfl
theorem p51993 : (c6971 a b) * TCGen.eval a b TCGen.b = (c1823 a b) := tc_inv a b (p51992 a b)
theorem p51994 : (c7080 a b) = (c9393 a b) := tc_sym (p51984 a b)
theorem p51995 : (c7080 a b) * TCGen.eval a b TCGen.a = (c9059 a b) := tc_cong a b (p51994 a b) (p51583 a b) rfl
theorem p51996 : (c9059 a b) * TCGen.eval a b TCGen.A = (c7080 a b) := tc_inv a b (p51995 a b)
theorem p51997 : (c2365 a b) = (c6969 a b) := tc_sym (p51990 a b)
theorem p51998 : (c2365 a b) * TCGen.eval a b TCGen.b = (c6968 a b) := tc_cong a b (p51997 a b) (p27887 a b) rfl
theorem p51999 : (c6968 a b) * TCGen.eval a b TCGen.B = (c2365 a b) := tc_inv a b (p51998 a b)
theorem p52000 : (c9120 a b) * TCGen.eval a b TCGen.a = (c2920 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c545 a b)) (p1597 a b)) (p3055 a b)) (p3174 a b)) (p3176 a b)) (p38769 a b)) (p42174 a b)) (p49175 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c545 a b)) (p2704 a b)) (p3156 a b)) (p3137 a b)) (p20598 a b)) rfl
theorem p52001 : (c9120 a b) = (c2921 a b) := tc_col_i a b (p52000 a b) (p9599 a b) rfl
theorem p52002 : (c2921 a b) = (c9120 a b) := tc_sym (p52001 a b)
theorem p52003 : (c9120 a b) = (c2921 a b) := tc_sym (p52002 a b)
theorem p52004 : (c2921 a b) = (c9120 a b) := tc_sym (p52003 a b)
theorem p52005 : (c2921 a b) * TCGen.eval a b TCGen.A = (c2249 a b) := tc_cong a b (p52004 a b) (p49176 a b) rfl
theorem p52006 : (c2249 a b) * TCGen.eval a b TCGen.a = (c2921 a b) := tc_inv a b (p52005 a b)
theorem p52007 : (c2921 a b) = (c9120 a b) := tc_sym (p52003 a b)
theorem p52008 : (c2922 a b) = (c9121 a b) := tc_col a b (p52007 a b) (p9601 a b) (p49177 a b)
theorem p52009 : (c9121 a b) = (c2922 a b) := tc_sym (p52008 a b)
theorem p52013 : (c2922 a b) = (c9121 a b) := tc_sym (p52009 a b)
theorem p52014 : (c8456 a b) = (c9122 a b) := tc_col a b (p52013 a b) (p47628 a b) (p49179 a b)
theorem p52015 : (c9122 a b) = (c8456 a b) := tc_sym (p52014 a b)
theorem p52019 : (c8456 a b) = (c9122 a b) := tc_sym (p52015 a b)
theorem p52020 : (c8456 a b) * TCGen.eval a b TCGen.a = (c9123 a b) := tc_cong a b (p52019 a b) (p49181 a b) rfl
theorem p52021 : (c9123 a b) * TCGen.eval a b TCGen.A = (c8456 a b) := tc_inv a b (p52020 a b)
theorem p52025 : (c4634 a b) * TCGen.eval a b TCGen.B = (c9208 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c545 a b)) (p1597 a b)) (p3055 a b)) (p20529 a b)) (p3452 a b)) (p34630 a b)) (p38800 a b)) (p16015 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c545 a b)) (p2704 a b)) (p3156 a b)) (p3137 a b)) (p20595 a b)) (p3188 a b)) (p3190 a b)) (p48381 a b)) (p51579 a b)) rfl
theorem p52026 : (c9208 a b) * TCGen.eval a b TCGen.b = (c4634 a b) := tc_inv a b (p52025 a b)
theorem p52027 : (c7366 a b) * TCGen.eval a b TCGen.b = (c8792 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c545 a b)) (p1597 a b)) (p321 a b)) (p988 a b)) (p3083 a b)) (p5557 a b)) (p5242 a b)) (p5495 a b)) (p5503 a b)) (p32489 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c545 a b)) (p2704 a b)) (p3156 a b)) (p3397 a b)) (p42771 a b)) (p47335 a b)) (p46938 a b)) rfl
theorem p52028 : (c7366 a b) = (c8856 a b) := tc_col_i a b (p52027 a b) (p46943 a b) rfl
theorem p52029 : (c8856 a b) = (c7366 a b) := tc_sym (p52028 a b)
theorem p52030 : (c7366 a b) = (c8856 a b) := tc_sym (p52029 a b)
theorem p52031 : (c7367 a b) = (c8908 a b) := tc_col a b (p52030 a b) (p32491 a b) (p47337 a b)
theorem p52032 : (c8908 a b) = (c7367 a b) := tc_sym (p52031 a b)
theorem p52033 : (c7366 a b) = (c8856 a b) := tc_sym (p52029 a b)
theorem p52034 : (c7366 a b) * TCGen.eval a b TCGen.b = (c8792 a b) := tc_cong a b (p52033 a b) (p46944 a b) rfl
theorem p52035 : (c8792 a b) * TCGen.eval a b TCGen.B = (c7366 a b) := tc_inv a b (p52034 a b)
theorem p52036 : (c7367 a b) = (c8908 a b) := tc_sym (p52032 a b)
theorem p52037 : (c7367 a b) * TCGen.eval a b TCGen.a = (c8909 a b) := tc_cong a b (p52036 a b) (p47339 a b) rfl
theorem p52038 : (c8909 a b) * TCGen.eval a b TCGen.A = (c7367 a b) := tc_inv a b (p52037 a b)
theorem p52039 : (c2994 a b) * TCGen.eval a b TCGen.a = (c8341 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c546 a b)) (p3186 a b)) (p20596 a b)) (p3138 a b)) (p3397 a b)) (p9818 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c546 a b)) (p1600 a b)) (p1592 a b)) (p1569 a b)) (p29168 a b)) (p2561 a b)) (p51898 a b)) (p51900 a b)) (p48629 a b)) (p42766 a b)) (p42768 a b)) rfl
theorem p52040 : (c8341 a b) * TCGen.eval a b TCGen.A = (c2994 a b) := tc_inv a b (p52039 a b)
theorem p52041 : (c9313 a b) * TCGen.eval a b TCGen.B = (c4634 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c546 a b)) (p3186 a b)) (p9563 a b)) (p4707 a b)) (p9751 a b)) (p49971 a b)) (p49973 a b)) (p50763 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c546 a b)) (p1600 a b)) (p1593 a b)) (p1595 a b)) (p3150 a b)) (p3245 a b)) (p43782 a b)) (p3449 a b)) (p16018 a b)) rfl
theorem p52042 : (c9313 a b) = (c8715 a b) := tc_col_i a b (p52041 a b) (p51952 a b) rfl
theorem p52043 : (c8715 a b) = (c9313 a b) := tc_sym (p52042 a b)
theorem p52044 : (c9313 a b) = (c8715 a b) := tc_sym (p52043 a b)
theorem p52045 : (c8715 a b) = (c9313 a b) := tc_sym (p52044 a b)
theorem p52046 : (c6104 a b) = (c9314 a b) := tc_col a b (p52045 a b) (p45882 a b) (p50765 a b)
theorem p52047 : (c9314 a b) = (c6104 a b) := tc_sym (p52046 a b)
theorem p52048 : (c8715 a b) = (c9313 a b) := tc_sym (p52044 a b)
theorem p52049 : (c8715 a b) * TCGen.eval a b TCGen.b = (c9209 a b) := tc_cong a b (p52048 a b) (p50764 a b) rfl
theorem p52050 : (c9209 a b) * TCGen.eval a b TCGen.B = (c8715 a b) := tc_inv a b (p52049 a b)
theorem p52051 : (c6104 a b) = (c9314 a b) := tc_sym (p52047 a b)
theorem p52052 : (c4435 a b) = (c9315 a b) := tc_col a b (p52051 a b) (p35735 a b) (p50767 a b)
theorem p52053 : (c9315 a b) = (c4435 a b) := tc_sym (p52052 a b)
theorem p52054 : (c4435 a b) = (c9315 a b) := tc_sym (p52053 a b)
theorem p52055 : (c4225 a b) = (c9316 a b) := tc_col a b (p52054 a b) (p35954 a b) (p50769 a b)
theorem p52056 : (c9316 a b) = (c4225 a b) := tc_sym (p52055 a b)
theorem p52057 : (c4225 a b) = (c9316 a b) := tc_sym (p52056 a b)
theorem p52058 : (c4791 a b) = (c9317 a b) := tc_col a b (p52057 a b) (p39654 a b) (p50771 a b)
theorem p52059 : (c9317 a b) = (c4791 a b) := tc_sym (p52058 a b)
theorem p52060 : (c4791 a b) = (c9317 a b) := tc_sym (p52059 a b)
theorem p52061 : (c4792 a b) = (c9318 a b) := tc_col a b (p52060 a b) (p16455 a b) (p50773 a b)
theorem p52062 : (c9318 a b) = (c4792 a b) := tc_sym (p52061 a b)
theorem p52063 : (c4792 a b) = (c9318 a b) := tc_sym (p52062 a b)
theorem p52064 : (c4792 a b) * TCGen.eval a b TCGen.b = (c7229 a b) := tc_cong a b (p52063 a b) (p50775 a b) rfl
theorem p52065 : (c7229 a b) * TCGen.eval a b TCGen.B = (c4792 a b) := tc_inv a b (p52064 a b)
theorem p52066 : (c6982 a b) * TCGen.eval a b TCGen.a = (c3084 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c548 a b)) (p20790 a b)) (p1335 a b)) (p1491 a b)) (p2208 a b)) (p4261 a b)) (p2546 a b)) (p2548 a b)) (p20868 a b)) (p7674 a b)) (p28035 a b)) (p27915 a b)) (p27917 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c548 a b)) (p20800 a b)) (p38287 a b)) (p10091 a b)) rfl
theorem p52067 : (c6982 a b) = (c2539 a b) := tc_col_i a b (p52066 a b) (p49113 a b) rfl
theorem p52068 : (c2539 a b) = (c6982 a b) := tc_sym (p52067 a b)
theorem p52069 : (c6982 a b) = (c2539 a b) := tc_sym (p52068 a b)
theorem p52070 : (c2539 a b) = (c6982 a b) := tc_sym (p52069 a b)
theorem p52071 : (c3793 a b) = (c6983 a b) := tc_col a b (p52070 a b) (p50346 a b) (p27919 a b)
theorem p52072 : (c6983 a b) = (c3793 a b) := tc_sym (p52071 a b)
theorem p52073 : (c2539 a b) = (c6982 a b) := tc_sym (p52069 a b)
theorem p52074 : (c2538 a b) = (c6981 a b) := tc_col a b (p52073 a b) (p8335 a b) (p27918 a b)
theorem p52075 : (c6981 a b) = (c2538 a b) := tc_sym (p52074 a b)
theorem p52076 : (c3793 a b) = (c6983 a b) := tc_sym (p52072 a b)
theorem p52077 : (c3793 a b) * TCGen.eval a b TCGen.a = (c6222 a b) := tc_cong a b (p52076 a b) (p50354 a b) rfl
theorem p52078 : (c6222 a b) * TCGen.eval a b TCGen.A = (c3793 a b) := tc_inv a b (p52077 a b)
theorem p52082 : (c2538 a b) = (c6981 a b) := tc_sym (p52075 a b)
theorem p52083 : (c2537 a b) = (c6980 a b) := tc_col a b (p52082 a b) (p8333 a b) (p27916 a b)
theorem p52084 : (c6980 a b) = (c2537 a b) := tc_sym (p52083 a b)
theorem p52085 : (c2537 a b) = (c6980 a b) := tc_sym (p52084 a b)
theorem p52086 : (c2537 a b) * TCGen.eval a b TCGen.A = (c2395 a b) := tc_cong a b (p52085 a b) (p28036 a b) rfl
theorem p52087 : (c2395 a b) * TCGen.eval a b TCGen.a = (c2537 a b) := tc_inv a b (p52086 a b)
theorem p52088 : (c2537 a b) = (c6980 a b) := tc_sym (p52084 a b)
theorem p52089 : (c8291 a b) = (c8056 a b) := tc_col a b (p52088 a b) (p42440 a b) (p42272 a b)
theorem p52090 : (c8056 a b) = (c8291 a b) := tc_sym (p52089 a b)
theorem p52091 : (c8291 a b) = (c8056 a b) := tc_sym (p52090 a b)
theorem p52092 : (c2537 a b) = (c6980 a b) := tc_sym (p52084 a b)
theorem p52093 : (c2536 a b) = (c8245 a b) := tc_col a b (p52092 a b) (p8331 a b) (p42274 a b)
theorem p52094 : (c8245 a b) = (c2536 a b) := tc_sym (p52093 a b)
theorem p52095 : (c8056 a b) = (c8291 a b) := tc_sym (p52091 a b)
theorem p52096 : (c8056 a b) * TCGen.eval a b TCGen.A = (c8290 a b) := tc_cong a b (p52095 a b) (p42438 a b) rfl
theorem p52097 : (c8290 a b) * TCGen.eval a b TCGen.a = (c8056 a b) := tc_inv a b (p52096 a b)
theorem p52098 : (c8056 a b) = (c8291 a b) := tc_sym (p52091 a b)
theorem p52099 : (c8056 a b) * TCGen.eval a b TCGen.B = (c2537 a b) := tc_cong a b (p52098 a b) (p42439 a b) rfl
theorem p52100 : (c2537 a b) * TCGen.eval a b TCGen.b = (c8056 a b) := tc_inv a b (p52099 a b)
theorem p52101 : (c2536 a b) = (c8245 a b) := tc_sym (p52094 a b)
theorem p52102 : (c2535 a b) = (c8321 a b) := tc_col a b (p52101 a b) (p8329 a b) (p42570 a b)
theorem p52103 : (c8321 a b) = (c2535 a b) := tc_sym (p52102 a b)
theorem p52104 : (c2536 a b) = (c8245 a b) := tc_sym (p52094 a b)
theorem p52105 : (c8442 a b) = (c8315 a b) := tc_col a b (p52104 a b) (p43561 a b) (p42500 a b)
theorem p52106 : (c8315 a b) = (c8442 a b) := tc_sym (p52105 a b)
theorem p52107 : (c8442 a b) = (c8315 a b) := tc_sym (p52106 a b)
theorem p52108 : (c2536 a b) = (c8245 a b) := tc_sym (p52094 a b)
theorem p52109 : (c2536 a b) * TCGen.eval a b TCGen.B = (c8057 a b) := tc_cong a b (p52108 a b) (p42276 a b) rfl
theorem p52110 : (c8057 a b) * TCGen.eval a b TCGen.b = (c2536 a b) := tc_inv a b (p52109 a b)
theorem p52111 : (c2535 a b) = (c8321 a b) := tc_sym (p52103 a b)
theorem p52112 : (c8439 a b) = (c5721 a b) := tc_col a b (p52111 a b) (p47219 a b) (p42572 a b)
theorem p52113 : (c5721 a b) = (c8439 a b) := tc_sym (p52112 a b)
theorem p52114 : (c8439 a b) = (c5721 a b) := tc_sym (p52113 a b)
theorem p52115 : (c8315 a b) = (c8442 a b) := tc_sym (p52107 a b)
theorem p52116 : (c8315 a b) * TCGen.eval a b TCGen.a = (c2536 a b) := tc_cong a b (p52115 a b) (p43560 a b) rfl
theorem p52117 : (c2536 a b) * TCGen.eval a b TCGen.A = (c8315 a b) := tc_inv a b (p52116 a b)
theorem p52118 : (c8315 a b) = (c8442 a b) := tc_sym (p52107 a b)
theorem p52119 : (c8315 a b) * TCGen.eval a b TCGen.A = (c8417 a b) := tc_cong a b (p52118 a b) (p43547 a b) rfl
theorem p52120 : (c8417 a b) * TCGen.eval a b TCGen.a = (c8315 a b) := tc_inv a b (p52119 a b)
theorem p52121 : (c8315 a b) = (c8442 a b) := tc_sym (p52107 a b)
theorem p52122 : (c8315 a b) * TCGen.eval a b TCGen.B = (c9224 a b) := tc_cong a b (p52121 a b) (p50031 a b) rfl
theorem p52123 : (c9224 a b) * TCGen.eval a b TCGen.b = (c8315 a b) := tc_inv a b (p52122 a b)
theorem p52124 : (c5721 a b) = (c8439 a b) := tc_sym (p52114 a b)
theorem p52125 : (c5721 a b) * TCGen.eval a b TCGen.b = (c6891 a b) := tc_cong a b (p52124 a b) (p43539 a b) rfl
theorem p52126 : (c6891 a b) * TCGen.eval a b TCGen.B = (c5721 a b) := tc_inv a b (p52125 a b)
theorem p52127 : (c5721 a b) = (c8439 a b) := tc_sym (p52114 a b)
theorem p52128 : (c5721 a b) * TCGen.eval a b TCGen.B = (c2535 a b) := tc_cong a b (p52127 a b) (p47218 a b) rfl
theorem p52129 : (c2535 a b) * TCGen.eval a b TCGen.b = (c5721 a b) := tc_inv a b (p52128 a b)
theorem p52130 : (c8987 a b) * TCGen.eval a b TCGen.b = (c6793 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c548 a b)) (p20790 a b)) (p1334 a b)) (p20824 a b)) (p20860 a b)) (p7626 a b)) (p21935 a b)) (p43028 a b)) (p47881 a b)) (p47879 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c548 a b)) (p20818 a b)) (p2535 a b)) (p9328 a b)) (p20894 a b)) (p36312 a b)) (p27354 a b)) rfl
theorem p52131 : (c6793 a b) * TCGen.eval a b TCGen.B = (c8987 a b) := tc_inv a b (p52130 a b)
theorem p52132 : (c4963 a b) * TCGen.eval a b TCGen.a = (c9430 a b) := rfl
theorem p52133 : (c9430 a b) * TCGen.eval a b TCGen.A = (c4963 a b) := tc_inv a b (p52132 a b)
theorem p52134 : (c9430 a b) * TCGen.eval a b TCGen.a = (c4961 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c551 a b)) (p1617 a b)) (p282 a b)) (p31073 a b)) (p6512 a b)) (p31081 a b)) (p51069 a b)) (p16985 a b)) (p51854 a b)) (p52132 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c551 a b)) (p1614 a b)) (p4447 a b)) (p4818 a b)) (p40950 a b)) (p45536 a b)) (p51848 a b)) rfl
theorem p52135 : (c4961 a b) * TCGen.eval a b TCGen.A = (c9430 a b) := tc_inv a b (p52134 a b)
theorem p52136 : (c3555 a b) * TCGen.eval a b TCGen.a = (c4993 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c552 a b)) (p1616 a b)) (p1617 a b)) (p9500 a b)) (p9400 a b)) (p9402 a b)) (p9503 a b)) (p39154 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c552 a b)) (p2305 a b)) (p16448 a b)) (p16237 a b)) (p17044 a b)) rfl
theorem p52137 : (c4993 a b) * TCGen.eval a b TCGen.A = (c3555 a b) := tc_inv a b (p52136 a b)
theorem p52138 : (c4991 a b) * TCGen.eval a b TCGen.a = (c5007 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c552 a b)) (p1616 a b)) (p1617 a b)) (p282 a b)) (p31073 a b)) (p47544 a b)) (p6717 a b)) (p31049 a b)) (p31051 a b)) (p17038 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c552 a b)) (p12087 a b)) (p12083 a b)) (p9669 a b)) (p36533 a b)) (p16866 a b)) (p17078 a b)) rfl
theorem p52139 : (c5007 a b) * TCGen.eval a b TCGen.A = (c4991 a b) := tc_inv a b (p52138 a b)
theorem p52140 : (c6110 a b) * TCGen.eval a b TCGen.a = (c9431 a b) := rfl
theorem p52141 : (c9431 a b) * TCGen.eval a b TCGen.A = (c6110 a b) := tc_inv a b (p52140 a b)
theorem p52142 : (c9431 a b) * TCGen.eval a b TCGen.b = (c9432 a b) := rfl
theorem p52143 : (c9432 a b) * TCGen.eval a b TCGen.B = (c9431 a b) := tc_inv a b (p52142 a b)
theorem p52144 : (c9432 a b) * TCGen.eval a b TCGen.a = (c9433 a b) := rfl
theorem p52145 : (c9433 a b) * TCGen.eval a b TCGen.A = (c9432 a b) := tc_inv a b (p52144 a b)
theorem p52146 : (c9433 a b) * TCGen.eval a b TCGen.B = (c9434 a b) := rfl
theorem p52147 : (c9434 a b) * TCGen.eval a b TCGen.b = (c9433 a b) := tc_inv a b (p52146 a b)
theorem p52148 : (c9434 a b) * TCGen.eval a b TCGen.a = (c4719 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c552 a b)) (p1616 a b)) (p4439 a b)) (p4441 a b)) (p9515 a b)) (p30036 a b)) (p8704 a b)) (p24867 a b)) (p25264 a b)) (p52140 a b)) (p52142 a b)) (p52144 a b)) (p52146 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c552 a b)) (p2305 a b)) (p16448 a b)) (p16238 a b)) rfl
theorem p52149 : (c4719 a b) * TCGen.eval a b TCGen.A = (c9434 a b) := tc_inv a b (p52148 a b)
theorem p52150 : (c5364 a b) * TCGen.eval a b TCGen.b = (c9435 a b) := rfl
theorem p52151 : (c9435 a b) * TCGen.eval a b TCGen.B = (c5364 a b) := tc_inv a b (p52150 a b)
theorem p52152 : (c9435 a b) * TCGen.eval a b TCGen.a = (c9436 a b) := rfl
theorem p52153 : (c9436 a b) * TCGen.eval a b TCGen.A = (c9435 a b) := tc_inv a b (p52152 a b)
theorem p52154 : (c9436 a b) * TCGen.eval a b TCGen.b = (c9437 a b) := rfl
theorem p52155 : (c9437 a b) * TCGen.eval a b TCGen.B = (c9436 a b) := tc_inv a b (p52154 a b)
theorem p52156 : (c9437 a b) * TCGen.eval a b TCGen.A = (c9438 a b) := rfl
theorem p52157 : (c9438 a b) * TCGen.eval a b TCGen.a = (c9437 a b) := tc_inv a b (p52156 a b)
theorem p52158 : (c9438 a b) * TCGen.eval a b TCGen.b = (c5007 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c552 a b)) (p1616 a b)) (p4439 a b)) (p16716 a b)) (p50080 a b)) (p17054 a b)) (p40771 a b)) (p20617 a b)) (p52150 a b)) (p52152 a b)) (p52154 a b)) (p52156 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c552 a b)) (p12087 a b)) (p9334 a b)) (p16866 a b)) (p17078 a b)) rfl
theorem p52159 : (c5007 a b) * TCGen.eval a b TCGen.B = (c9438 a b) := tc_inv a b (p52158 a b)
theorem p52160 : (c5617 a b) * TCGen.eval a b TCGen.b = (c8752 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c552 a b)) (p1616 a b)) (p4439 a b)) (p16716 a b)) (p39479 a b)) (p21943 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c552 a b)) (p2305 a b)) (p2307 a b)) (p16919 a b)) (p44185 a b)) (p44187 a b)) (p44189 a b)) (p40856 a b)) (p15685 a b)) (p15703 a b)) (p46319 a b)) rfl
theorem p52161 : (c8752 a b) * TCGen.eval a b TCGen.B = (c5617 a b) := tc_inv a b (p52160 a b)
theorem p52162 : (c4958 a b) * TCGen.eval a b TCGen.B = (c9439 a b) := rfl
theorem p52163 : (c9439 a b) * TCGen.eval a b TCGen.b = (c4958 a b) := tc_inv a b (p52162 a b)
theorem p52164 : (c9439 a b) * TCGen.eval a b TCGen.B = (c4934 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c552 a b)) (p1616 a b)) (p1614 a b)) (p4447 a b)) (p9513 a b)) (p4441 a b)) (p9515 a b)) (p4455 a b)) (p4446 a b)) (p16956 a b)) (p52162 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c552 a b)) (p2305 a b)) (p34405 a b)) (p34414 a b)) (p12083 a b)) (p16846 a b)) rfl
theorem p52165 : (c4934 a b) * TCGen.eval a b TCGen.b = (c9439 a b) := tc_inv a b (p52164 a b)
theorem p52166 : (c8694 a b) * TCGen.eval a b TCGen.a = (c9440 a b) := rfl
theorem p52167 : (c9440 a b) * TCGen.eval a b TCGen.A = (c8694 a b) := tc_inv a b (p52166 a b)
theorem p52168 : (c9440 a b) * TCGen.eval a b TCGen.a = (c8692 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c553 a b)) (p43130 a b)) (p1192 a b)) (p4474 a b)) (p4738 a b)) (p43177 a b)) (p45586 a b)) (p52166 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c553 a b)) (p4535 a b)) (p37141 a b)) (p30951 a b)) (p45579 a b)) rfl
theorem p52169 : (c8692 a b) * TCGen.eval a b TCGen.A = (c9440 a b) := tc_inv a b (p52168 a b)
theorem p52170 : (c8460 a b) * TCGen.eval a b TCGen.a = (c9441 a b) := rfl
theorem p52171 : (c9441 a b) * TCGen.eval a b TCGen.A = (c8460 a b) := tc_inv a b (p52170 a b)
theorem p52172 : (c9441 a b) * TCGen.eval a b TCGen.b = (c9442 a b) := rfl
theorem p52174 : (c9442 a b) * TCGen.eval a b TCGen.b = (c9443 a b) := rfl
theorem p52176 : (c9443 a b) * TCGen.eval a b TCGen.a = (c9444 a b) := rfl
theorem p52178 : (c9444 a b) * TCGen.eval a b TCGen.a = (c9445 a b) := rfl
theorem p52180 : (c9445 a b) * TCGen.eval a b TCGen.b = (c9446 a b) := rfl
theorem p52182 : (c9446 a b) * TCGen.eval a b TCGen.b = (c9447 a b) := rfl
theorem p52184 : (c9447 a b) * TCGen.eval a b TCGen.a = (c7209 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c553 a b)) (p43130 a b)) (p1192 a b)) (p4737 a b)) (p4735 a b)) (p43746 a b)) (p52170 a b)) (p52172 a b)) (p52174 a b)) (p52176 a b)) (p52178 a b)) (p52180 a b)) (p52182 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c553 a b)) (p4406 a b)) (p39310 a b)) (p37129 a b)) rfl
theorem p52185 : (c7209 a b) * TCGen.eval a b TCGen.A = (c9447 a b) := tc_inv a b (p52184 a b)
theorem p52186 : (c9441 a b) * TCGen.eval a b TCGen.B = (c9448 a b) := rfl
theorem p52188 : (c9448 a b) * TCGen.eval a b TCGen.B = (c9449 a b) := rfl
theorem p52190 : (c9449 a b) * TCGen.eval a b TCGen.a = (c9450 a b) := rfl
theorem p52192 : (c9450 a b) * TCGen.eval a b TCGen.a = (c9451 a b) := rfl
theorem p52194 : (c9451 a b) * TCGen.eval a b TCGen.B = (c9452 a b) := rfl
theorem p52196 : (c9452 a b) * TCGen.eval a b TCGen.B = (c9447 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c553 a b)) (p43130 a b)) (p1192 a b)) (p4474 a b)) (p14576 a b)) (p43746 a b)) (p52170 a b)) (p52186 a b)) (p52188 a b)) (p52190 a b)) (p52192 a b)) (p52194 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c553 a b)) (p4535 a b)) (p4537 a b)) (p37129 a b)) (p52185 a b)) rfl
theorem p52197 : (c9447 a b) * TCGen.eval a b TCGen.b = (c9452 a b) := tc_inv a b (p52196 a b)
theorem p52198 : (c9225 a b) * TCGen.eval a b TCGen.B = (c4264 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c553 a b)) (p43130 a b)) (p4424 a b)) (p43369 a b)) (p44912 a b)) (p44916 a b)) (p46209 a b)) (p50141 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c553 a b)) (p4535 a b)) (p37141 a b)) (p2926 a b)) (p2924 a b)) (p3704 a b)) (p46825 a b)) (p13895 a b)) (p22840 a b)) rfl
theorem p52199 : (c9225 a b) = (c4274 a b) := tc_col_i a b (p52198 a b) (p22960 a b) rfl
theorem p52200 : (c4274 a b) = (c9225 a b) := tc_sym (p52199 a b)
theorem p52201 : (c9225 a b) = (c4274 a b) := tc_sym (p52200 a b)
theorem p52202 : (c4274 a b) = (c9225 a b) := tc_sym (p52201 a b)
theorem p52203 : (c4274 a b) * TCGen.eval a b TCGen.a = (c9226 a b) := tc_cong a b (p52202 a b) (p50143 a b) rfl
theorem p52204 : (c9226 a b) * TCGen.eval a b TCGen.A = (c4274 a b) := tc_inv a b (p52203 a b)
theorem p52205 : (c4274 a b) = (c9225 a b) := tc_sym (p52201 a b)
theorem p52206 : (c4274 a b) * TCGen.eval a b TCGen.A = (c8620 a b) := tc_cong a b (p52205 a b) (p50142 a b) rfl
theorem p52207 : (c8620 a b) * TCGen.eval a b TCGen.a = (c4274 a b) := tc_inv a b (p52206 a b)
theorem p52208 : (c4590 a b) * TCGen.eval a b TCGen.a = (c7978 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c557 a b)) (p5682 a b)) (p1184 a b)) (p5531 a b)) (p5535 a b)) (p5403 a b)) (p44947 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c557 a b)) (p5803 a b)) (p5993 a b)) (p39697 a b)) (p39715 a b)) (p39717 a b)) rfl
theorem p52209 : (c7978 a b) * TCGen.eval a b TCGen.A = (c4590 a b) := tc_inv a b (p52208 a b)
theorem p52210 : (c8580 a b) * TCGen.eval a b TCGen.a = (c9453 a b) := rfl
theorem p52211 : (c9453 a b) * TCGen.eval a b TCGen.A = (c8580 a b) := tc_inv a b (p52210 a b)
theorem p52212 : (c9453 a b) * TCGen.eval a b TCGen.a = (c8578 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c557 a b)) (p5682 a b)) (p1184 a b)) (p5767 a b)) (p5769 a b)) (p41330 a b)) (p44945 a b)) (p52210 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c557 a b)) (p5750 a b)) (p5748 a b)) (p5745 a b)) (p44938 a b)) rfl
theorem p52213 : (c8578 a b) * TCGen.eval a b TCGen.A = (c9453 a b) := tc_inv a b (p52212 a b)
theorem p52214 : (c4812 a b) * TCGen.eval a b TCGen.a = (c9454 a b) := rfl
theorem p52215 : (c9454 a b) * TCGen.eval a b TCGen.A = (c4812 a b) := tc_inv a b (p52214 a b)
theorem p52216 : (c9454 a b) * TCGen.eval a b TCGen.a = (c9293 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c557 a b)) (p5682 a b)) (p1184 a b)) (p5531 a b)) (p29242 a b)) (p29229 a b)) (p36646 a b)) (p30474 a b)) (p51387 a b)) (p52214 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c557 a b)) (p5803 a b)) (p6037 a b)) (p15542 a b)) (p15498 a b)) (p20323 a b)) (p50694 a b)) rfl
theorem p52217 : (c9293 a b) * TCGen.eval a b TCGen.A = (c9454 a b) := tc_inv a b (p52216 a b)
theorem p52218 : (c9245 a b) * TCGen.eval a b TCGen.B = (c9455 a b) := rfl
theorem p52220 : (c9455 a b) * TCGen.eval a b TCGen.a = (c9456 a b) := rfl
theorem p52222 : (c9456 a b) * TCGen.eval a b TCGen.a = (c9457 a b) := rfl
theorem p52223 : (c9457 a b) * TCGen.eval a b TCGen.A = (c9456 a b) := tc_inv a b (p52222 a b)
theorem p52224 : (c9457 a b) * TCGen.eval a b TCGen.B = (c4551 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c557 a b)) (p5682 a b)) (p1184 a b)) (p5767 a b)) (p5861 a b)) (p29229 a b)) (p36646 a b)) (p50300 a b)) (p52218 a b)) (p52220 a b)) (p52222 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c557 a b)) (p5750 a b)) (p15562 a b)) (p15542 a b)) (p15498 a b)) (p15496 a b)) rfl
theorem p52225 : (c4551 a b) * TCGen.eval a b TCGen.b = (c9457 a b) := tc_inv a b (p52224 a b)
theorem p52226 : (c3731 a b) * TCGen.eval a b TCGen.a = (c9458 a b) := rfl
theorem p52227 : (c9458 a b) * TCGen.eval a b TCGen.A = (c3731 a b) := tc_inv a b (p52226 a b)
theorem p52228 : (c9458 a b) * TCGen.eval a b TCGen.b = (c9459 a b) := rfl
theorem p52230 : (c9459 a b) * TCGen.eval a b TCGen.A = (c9460 a b) := rfl
theorem p52232 : (c9460 a b) * TCGen.eval a b TCGen.b = (c2712 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c557 a b)) (p5682 a b)) (p5670 a b)) (p1198 a b)) (p5677 a b)) (p17558 a b)) (p17591 a b)) (p37866 a b)) (p12352 a b)) (p52226 a b)) (p52228 a b)) (p52230 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c557 a b)) (p5803 a b)) (p5805 a b)) (p32813 a b)) (p9012 a b)) rfl
theorem p52233 : (c2712 a b) * TCGen.eval a b TCGen.B = (c9460 a b) := tc_inv a b (p52232 a b)
theorem p52234 : (c1373 a b) * TCGen.eval a b TCGen.b = (c2408 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c558 a b)) (p1635 a b)) (p1667 a b)) (p7428 a b)) (p4118 a b)) (p45782 a b)) (p39586 a b)) (p49969 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c558 a b)) (p4160 a b)) (p4605 a b)) (p22206 a b)) (p4478 a b)) (p4638 a b)) (p22228 a b)) (p6919 a b)) (p44745 a b)) rfl
theorem p52235 : (c2408 a b) * TCGen.eval a b TCGen.B = (c1373 a b) := tc_inv a b (p52234 a b)
theorem p52236 : (c9037 a b) * TCGen.eval a b TCGen.a = (c8530 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c558 a b)) (p1635 a b)) (p1667 a b)) (p1669 a b)) (p49767 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c558 a b)) (p4160 a b)) (p4622 a b)) (p2315 a b)) (p3874 a b)) (p10826 a b)) (p39663 a b)) (p14900 a b)) (p44136 a b)) (p44063 a b)) (p45821 a b)) (p44270 a b)) rfl
theorem p52238 : (c8549 a b) * TCGen.eval a b TCGen.a = (c9461 a b) := rfl
theorem p52239 : (c9461 a b) * TCGen.eval a b TCGen.A = (c8549 a b) := tc_inv a b (p52238 a b)
theorem p52240 : (c9461 a b) * TCGen.eval a b TCGen.a = (c9462 a b) := rfl
theorem p52242 : (c9462 a b) * TCGen.eval a b TCGen.B = (c9463 a b) := rfl
theorem p52244 : (c9463 a b) * TCGen.eval a b TCGen.B = (c8497 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c558 a b)) (p1635 a b)) (p1667 a b)) (p4376 a b)) (p44537 a b)) (p52238 a b)) (p52240 a b)) (p52242 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c558 a b)) (p1632 a b)) (p2313 a b)) (p2315 a b)) (p3874 a b)) (p22175 a b)) (p28429 a b)) (p14900 a b)) (p44136 a b)) rfl
theorem p52245 : (c8497 a b) * TCGen.eval a b TCGen.b = (c9463 a b) := tc_inv a b (p52244 a b)
theorem p52246 : (c7378 a b) * TCGen.eval a b TCGen.b = (c9464 a b) := rfl
theorem p52247 : (c9464 a b) * TCGen.eval a b TCGen.B = (c7378 a b) := tc_inv a b (p52246 a b)
theorem p52248 : (c9464 a b) * TCGen.eval a b TCGen.A = (c9465 a b) := rfl
theorem p52249 : (c9465 a b) * TCGen.eval a b TCGen.a = (c9464 a b) := tc_inv a b (p52248 a b)
theorem p52250 : (c9465 a b) * TCGen.eval a b TCGen.b = (c2190 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c558 a b)) (p1635 a b)) (p3929 a b)) (p19515 a b)) (p19536 a b)) (p9023 a b)) (p3021 a b)) (p30562 a b)) (p25930 a b)) (p32629 a b)) (p52246 a b)) (p52248 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c558 a b)) (p4160 a b)) (p4616 a b)) (p4638 a b)) (p22228 a b)) rfl
theorem p52251 : (c2190 a b) * TCGen.eval a b TCGen.B = (c9465 a b) := tc_inv a b (p52250 a b)
theorem p52252 : (c3440 a b) * TCGen.eval a b TCGen.a = (c9466 a b) := rfl
theorem p52253 : (c9466 a b) * TCGen.eval a b TCGen.A = (c3440 a b) := tc_inv a b (p52252 a b)
theorem p52254 : (c9466 a b) * TCGen.eval a b TCGen.b = (c1416 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c559 a b)) (p1634 a b)) (p1635 a b)) (p3929 a b)) (p19483 a b)) (p22827 a b)) (p29596 a b)) (p11098 a b)) (p52252 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c559 a b)) (p7444 a b)) (p7440 a b)) (p43213 a b)) rfl
theorem p52255 : (c1416 a b) * TCGen.eval a b TCGen.B = (c9466 a b) := tc_inv a b (p52254 a b)
theorem p52260 : (c2408 a b) * TCGen.eval a b TCGen.b = (c9468 a b) := rfl
theorem p52261 : (c9468 a b) * TCGen.eval a b TCGen.B = (c2408 a b) := tc_inv a b (p52260 a b)
theorem p52262 : (c9468 a b) * TCGen.eval a b TCGen.b = (c1372 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c559 a b)) (p1634 a b)) (p1632 a b)) (p2313 a b)) (p4621 a b)) (p4616 a b)) (p22223 a b)) (p22247 a b)) (p4641 a b)) (p22273 a b)) (p52260 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c559 a b)) (p7444 a b)) (p27506 a b)) (p31592 a b)) (p4116 a b)) (p4114 a b)) rfl
theorem p52263 : (c1372 a b) * TCGen.eval a b TCGen.B = (c9468 a b) := tc_inv a b (p52262 a b)
theorem p52264 : (c9466 a b) * TCGen.eval a b TCGen.a = (c5679 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c560 a b)) (p1667 a b)) (p7428 a b)) (p7444 a b)) (p4245 a b)) (p4247 a b)) (p52255 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c560 a b)) (p3929 a b)) (p19515 a b)) (p3742 a b)) (p29596 a b)) (p29570 a b)) rfl
theorem p52265 : (c9466 a b) = (c7125 a b) := tc_col_i a b (p52264 a b) (p29561 a b) rfl
theorem p52266 : (c7125 a b) = (c9466 a b) := tc_sym (p52265 a b)
theorem p52267 : (c9466 a b) = (c7125 a b) := tc_sym (p52266 a b)
theorem p52268 : (c7125 a b) = (c9466 a b) := tc_sym (p52267 a b)
theorem p52269 : (c7125 a b) * TCGen.eval a b TCGen.A = (c3440 a b) := tc_cong a b (p52268 a b) (p52253 a b) rfl
theorem p52270 : (c3440 a b) * TCGen.eval a b TCGen.a = (c7125 a b) := tc_inv a b (p52269 a b)
theorem p52271 : (c7125 a b) = (c9466 a b) := tc_sym (p52267 a b)
theorem p52272 : (c7125 a b) * TCGen.eval a b TCGen.b = (c1416 a b) := tc_cong a b (p52271 a b) (p52254 a b) rfl
theorem p52273 : (c1416 a b) * TCGen.eval a b TCGen.B = (c7125 a b) := tc_inv a b (p52272 a b)
theorem p52274 : (c9037 a b) * TCGen.eval a b TCGen.b = (c1463 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c560 a b)) (p1667 a b)) (p1669 a b)) (p1671 a b)) (p1672 a b)) (p49767 a b)) (p48161 a b)) (p48160 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c560 a b)) (p1667 a b)) (p4376 a b)) (p36926 a b)) (p36927 a b)) rfl
theorem p52275 : (c9037 a b) = (c8549 a b) := tc_col_i a b (p52274 a b) (p44537 a b) rfl
theorem p52276 : (c8549 a b) = (c9037 a b) := tc_sym (p52275 a b)
theorem p52277 : (c9037 a b) = (c8549 a b) := tc_sym (p52276 a b)
theorem p52278 : (c8549 a b) = (c9037 a b) := tc_sym (p52277 a b)
theorem p52279 : (c9461 a b) = (c8530 a b) := tc_col a b (p52278 a b) (p52238 a b) (p52236 a b)
theorem p52280 : (c8530 a b) = (c9461 a b) := tc_sym (p52279 a b)
theorem p52281 : (c9461 a b) = (c8530 a b) := tc_sym (p52280 a b)
theorem p52282 : (c8549 a b) = (c9037 a b) := tc_sym (p52277 a b)
theorem p52283 : (c8548 a b) = (c9036 a b) := tc_col a b (p52282 a b) (p44535 a b) (p48161 a b)
theorem p52284 : (c9036 a b) = (c8548 a b) := tc_sym (p52283 a b)
theorem p52285 : (c8549 a b) = (c9037 a b) := tc_sym (p52277 a b)
theorem p52286 : (c9206 a b) = (c574 a b) := tc_col a b (p52285 a b) (p49963 a b) (p49768 a b)
theorem p52287 : (c574 a b) = (c9206 a b) := tc_sym (p52286 a b)
theorem p52288 : (c9206 a b) = (c574 a b) := tc_sym (p52287 a b)
theorem p52289 : (c8530 a b) = (c9461 a b) := tc_sym (p52281 a b)
theorem p52290 : (c8531 a b) = (c9462 a b) := tc_col a b (p52289 a b) (p44269 a b) (p52240 a b)
theorem p52291 : (c9462 a b) = (c8531 a b) := tc_sym (p52290 a b)
theorem p52292 : (c8530 a b) = (c9461 a b) := tc_sym (p52281 a b)
theorem p52293 : (c8530 a b) * TCGen.eval a b TCGen.A = (c8549 a b) := tc_cong a b (p52292 a b) (p52239 a b) rfl
theorem p52294 : (c8549 a b) * TCGen.eval a b TCGen.a = (c8530 a b) := tc_inv a b (p52293 a b)
theorem p52295 : (c8548 a b) = (c9036 a b) := tc_sym (p52284 a b)
theorem p52296 : (c8548 a b) * TCGen.eval a b TCGen.A = (c9035 a b) := tc_cong a b (p52295 a b) (p48159 a b) rfl
theorem p52297 : (c9035 a b) * TCGen.eval a b TCGen.a = (c8548 a b) := tc_inv a b (p52296 a b)
theorem p52298 : (c574 a b) = (c9206 a b) := tc_sym (p52288 a b)
theorem p52299 : (c4122 a b) = (c9207 a b) := tc_col a b (p52298 a b) (p49764 a b) (p49965 a b)
theorem p52300 : (c9207 a b) = (c4122 a b) := tc_sym (p52299 a b)
theorem p52301 : (c574 a b) = (c9206 a b) := tc_sym (p52288 a b)
theorem p52302 : (c574 a b) * TCGen.eval a b TCGen.b = (c8549 a b) := tc_cong a b (p52301 a b) (p49964 a b) rfl
theorem p52303 : (c8549 a b) * TCGen.eval a b TCGen.B = (c574 a b) := tc_inv a b (p52302 a b)
theorem p52304 : (c8531 a b) = (c9462 a b) := tc_sym (p52291 a b)
theorem p52305 : (c8531 a b) * TCGen.eval a b TCGen.B = (c9463 a b) := tc_cong a b (p52304 a b) (p52242 a b) rfl
theorem p52306 : (c9463 a b) * TCGen.eval a b TCGen.b = (c8531 a b) := tc_inv a b (p52305 a b)
theorem p52307 : (c4122 a b) = (c9207 a b) := tc_sym (p52300 a b)
theorem p52308 : (c3881 a b) = (c7036 a b) := tc_col a b (p52307 a b) (p49774 a b) (p49967 a b)
theorem p52309 : (c7036 a b) = (c3881 a b) := tc_sym (p52308 a b)
theorem p52310 : (c3881 a b) = (c7036 a b) := tc_sym (p52309 a b)
theorem p52311 : (c3882 a b) = (c7037 a b) := tc_col a b (p52310 a b) (p12827 a b) (p28132 a b)
theorem p52312 : (c7037 a b) = (c3882 a b) := tc_sym (p52311 a b)
theorem p52313 : (c3881 a b) = (c7036 a b) := tc_sym (p52309 a b)
theorem p52314 : (c3880 a b) = (c4901 a b) := tc_col a b (p52313 a b) (p12826 a b) (p48624 a b)
theorem p52315 : (c4901 a b) = (c3880 a b) := tc_sym (p52314 a b)
theorem p52316 : (c3882 a b) = (c7037 a b) := tc_sym (p52312 a b)

end BurnsideFiniteness.B24
