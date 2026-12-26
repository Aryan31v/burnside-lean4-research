import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf0

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p3208 : (c1084 a b) * TCGen.eval a b TCGen.A = (c1085 a b) := rfl
theorem p3209 : (c1085 a b) * TCGen.eval a b TCGen.a = (c1084 a b) := tc_inv a b (p3208 a b)
theorem p3210 : (c1085 a b) * TCGen.eval a b TCGen.B = (c1086 a b) := rfl
theorem p3211 : (c1086 a b) * TCGen.eval a b TCGen.b = (c1085 a b) := tc_inv a b (p3210 a b)
theorem p3212 : (c1086 a b) * TCGen.eval a b TCGen.a = (c1087 a b) := rfl
theorem p3213 : (c1087 a b) * TCGen.eval a b TCGen.A = (c1086 a b) := tc_inv a b (p3212 a b)
theorem p3214 : (c1087 a b) * TCGen.eval a b TCGen.b = (c1088 a b) := rfl
theorem p3215 : (c1088 a b) * TCGen.eval a b TCGen.B = (c1087 a b) := tc_inv a b (p3214 a b)
theorem p3216 : (c1088 a b) * TCGen.eval a b TCGen.A = (c1089 a b) := rfl
theorem p3217 : (c1089 a b) * TCGen.eval a b TCGen.a = (c1088 a b) := tc_inv a b (p3216 a b)
theorem p3218 : (c1089 a b) * TCGen.eval a b TCGen.B = (c144 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p34 a b)) (p2702 a b)) (p1598 a b)) (p1596 a b)) (p3204 a b)) (p3206 a b)) (p3208 a b)) (p3210 a b)) (p3212 a b)) (p3214 a b)) (p3216 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p33 a b)) (p2640 a b)) (p364 a b)) (p362 a b)) rfl
theorem p3219 : (c144 a b) * TCGen.eval a b TCGen.b = (c1089 a b) := tc_inv a b (p3218 a b)
theorem p3220 : (c1070 a b) * TCGen.eval a b TCGen.B = (c1090 a b) := rfl
theorem p3221 : (c1090 a b) * TCGen.eval a b TCGen.b = (c1070 a b) := tc_inv a b (p3220 a b)
theorem p3222 : (c1090 a b) * TCGen.eval a b TCGen.B = (c1091 a b) := rfl
theorem p3223 : (c1091 a b) * TCGen.eval a b TCGen.b = (c1090 a b) := tc_inv a b (p3222 a b)
theorem p3224 : (c1091 a b) * TCGen.eval a b TCGen.a = (c1092 a b) := rfl
theorem p3226 : (c1092 a b) * TCGen.eval a b TCGen.B = (c963 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p34 a b)) (p36 a b)) (p268 a b)) (p322 a b)) (p3055 a b)) (p3174 a b)) (p3220 a b)) (p3222 a b)) (p3224 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c14 a b)) (p33 a b)) (p311 a b)) (p313 a b)) (p2675 a b)) (p2898 a b)) (p2896 a b)) rfl
theorem p3228 : (c1027 a b) * TCGen.eval a b TCGen.a = (c1093 a b) := rfl
theorem p3229 : (c1093 a b) * TCGen.eval a b TCGen.A = (c1027 a b) := tc_inv a b (p3228 a b)
theorem p3230 : (c960 a b) * TCGen.eval a b TCGen.a = (c1094 a b) := rfl
theorem p3231 : (c1094 a b) * TCGen.eval a b TCGen.A = (c960 a b) := tc_inv a b (p3230 a b)
theorem p3233 : (c1028 a b) * TCGen.eval a b TCGen.b = (c1095 a b) := rfl
theorem p3234 : (c1095 a b) * TCGen.eval a b TCGen.B = (c1028 a b) := tc_inv a b (p3233 a b)
theorem p3236 : (c1040 a b) * TCGen.eval a b TCGen.b = (c428 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p337 a b)) (p1076 a b)) (p3042 a b)) (p3089 a b)) (p3091 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p36 a b)) (p71 a b)) (p1067 a b)) (p310 a b)) (p308 a b)) (p1177 a b)) rfl
theorem p3237 : (c428 a b) * TCGen.eval a b TCGen.B = (c1040 a b) := tc_inv a b (p3236 a b)
theorem p3238 : (c1047 a b) * TCGen.eval a b TCGen.B = (c1096 a b) := rfl
theorem p3240 : (c1096 a b) * TCGen.eval a b TCGen.a = (c1097 a b) := rfl
theorem p3241 : (c1097 a b) * TCGen.eval a b TCGen.A = (c1096 a b) := tc_inv a b (p3240 a b)
theorem p3242 : (c1097 a b) * TCGen.eval a b TCGen.a = (c1098 a b) := rfl
theorem p3243 : (c1098 a b) * TCGen.eval a b TCGen.A = (c1097 a b) := tc_inv a b (p3242 a b)
theorem p3244 : (c1098 a b) * TCGen.eval a b TCGen.B = (c1062 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p337 a b)) (p1076 a b)) (p2659 a b)) (p557 a b)) (p3107 a b)) (p3238 a b)) (p3240 a b)) (p3242 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p2702 a b)) (p1598 a b)) (p3150 a b)) rfl
theorem p3245 : (c1062 a b) * TCGen.eval a b TCGen.b = (c1098 a b) := tc_inv a b (p3244 a b)
theorem p3246 : (c1050 a b) * TCGen.eval a b TCGen.A = (c1099 a b) := rfl
theorem p3247 : (c1099 a b) * TCGen.eval a b TCGen.a = (c1050 a b) := tc_inv a b (p3246 a b)
theorem p3248 : (c1099 a b) * TCGen.eval a b TCGen.a = (c1063 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p337 a b)) (p974 a b)) (p976 a b)) (p977 a b)) (p3117 a b)) (p3246 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p337 a b)) (p2841 a b)) (p2839 a b)) (p2838 a b)) (p3158 a b)) rfl
theorem p3249 : (c1050 a b) = (c1063 a b) := tc_col a b rfl (p3247 a b) (p3248 a b)
theorem p3250 : (c1063 a b) = (c1050 a b) := tc_sym (p3249 a b)
theorem p3251 : (c1050 a b) = (c1063 a b) := tc_sym (p3250 a b)
theorem p3252 : (c1051 a b) = (c1064 a b) := tc_col a b (p3251 a b) (p3119 a b) (p3160 a b)
theorem p3253 : (c1064 a b) = (c1051 a b) := tc_sym (p3252 a b)
theorem p3254 : (c1050 a b) = (c1063 a b) := tc_sym (p3250 a b)
theorem p3255 : (c1050 a b) * TCGen.eval a b TCGen.b = (c953 a b) := tc_cong a b (p3254 a b) (p3159 a b) rfl
theorem p3256 : (c953 a b) * TCGen.eval a b TCGen.B = (c1050 a b) := tc_inv a b (p3255 a b)
theorem p3257 : (c1051 a b) = (c1064 a b) := tc_sym (p3253 a b)
theorem p3258 : (c1052 a b) = (c1065 a b) := tc_col a b (p3257 a b) (p3121 a b) (p3162 a b)
theorem p3259 : (c1065 a b) = (c1052 a b) := tc_sym (p3258 a b)
theorem p3260 : (c1052 a b) = (c1065 a b) := tc_sym (p3259 a b)
theorem p3261 : (c1052 a b) * TCGen.eval a b TCGen.B = (c1066 a b) := tc_cong a b (p3260 a b) (p3164 a b) rfl
theorem p3262 : (c1066 a b) * TCGen.eval a b TCGen.b = (c1052 a b) := tc_inv a b (p3261 a b)
theorem p3263 : (c1051 a b) * TCGen.eval a b TCGen.b = (c1100 a b) := rfl
theorem p3264 : (c1100 a b) * TCGen.eval a b TCGen.B = (c1051 a b) := tc_inv a b (p3263 a b)
theorem p3265 : (c1100 a b) * TCGen.eval a b TCGen.b = (c1101 a b) := rfl
theorem p3266 : (c1101 a b) * TCGen.eval a b TCGen.B = (c1100 a b) := tc_inv a b (p3265 a b)
theorem p3267 : (c1101 a b) * TCGen.eval a b TCGen.a = (c506 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p337 a b)) (p974 a b)) (p3117 a b)) (p3119 a b)) (p3263 a b)) (p3265 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p36 a b)) (p268 a b)) (p266 a b)) (p1330 a b)) (p1423 a b)) rfl
theorem p3268 : (c506 a b) * TCGen.eval a b TCGen.A = (c1101 a b) := tc_inv a b (p3267 a b)
theorem p3269 : (c1051 a b) * TCGen.eval a b TCGen.B = (c1102 a b) := rfl
theorem p3270 : (c1102 a b) * TCGen.eval a b TCGen.b = (c1051 a b) := tc_inv a b (p3269 a b)
theorem p3271 : (c1102 a b) * TCGen.eval a b TCGen.B = (c1101 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p337 a b)) (p2841 a b)) (p3256 a b)) (p3119 a b)) (p3269 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p2702 a b)) (p321 a b)) (p266 a b)) (p264 a b)) (p2713 a b)) (p3268 a b)) rfl
theorem p3272 : (c1101 a b) * TCGen.eval a b TCGen.b = (c1102 a b) := tc_inv a b (p3271 a b)
theorem p3273 : (c906 a b) * TCGen.eval a b TCGen.a = (c1103 a b) := rfl
theorem p3274 : (c1103 a b) * TCGen.eval a b TCGen.A = (c906 a b) := tc_inv a b (p3273 a b)
theorem p3275 : (c1103 a b) * TCGen.eval a b TCGen.a = (c1104 a b) := rfl
theorem p3276 : (c1104 a b) * TCGen.eval a b TCGen.A = (c1103 a b) := tc_inv a b (p3275 a b)
theorem p3277 : (c1104 a b) * TCGen.eval a b TCGen.B = (c1105 a b) := rfl
theorem p3279 : (c1105 a b) * TCGen.eval a b TCGen.a = (c1106 a b) := rfl
theorem p3281 : (c1106 a b) * TCGen.eval a b TCGen.a = (c1107 a b) := rfl
theorem p3283 : (c1107 a b) * TCGen.eval a b TCGen.a = (c1108 a b) := rfl
theorem p3284 : (c1108 a b) * TCGen.eval a b TCGen.A = (c1107 a b) := tc_inv a b (p3283 a b)
theorem p3285 : (c1108 a b) * TCGen.eval a b TCGen.B = (c1109 a b) := rfl
theorem p3286 : (c1109 a b) * TCGen.eval a b TCGen.b = (c1108 a b) := tc_inv a b (p3285 a b)
theorem p3287 : (c1109 a b) * TCGen.eval a b TCGen.a = (c1062 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p337 a b)) (p1076 a b)) (p2656 a b)) (p2688 a b)) (p2715 a b)) (p3273 a b)) (p3275 a b)) (p3277 a b)) (p3279 a b)) (p3281 a b)) (p3283 a b)) (p3285 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p2702 a b)) (p1598 a b)) (p3150 a b)) rfl
theorem p3288 : (c1062 a b) * TCGen.eval a b TCGen.A = (c1109 a b) := tc_inv a b (p3287 a b)
theorem p3289 : (c1022 a b) * TCGen.eval a b TCGen.A = (c1110 a b) := rfl
theorem p3290 : (c1110 a b) * TCGen.eval a b TCGen.a = (c1022 a b) := tc_inv a b (p3289 a b)
theorem p3291 : (c1039 a b) * TCGen.eval a b TCGen.b = (c1111 a b) := rfl
theorem p3292 : (c1111 a b) * TCGen.eval a b TCGen.B = (c1039 a b) := tc_inv a b (p3291 a b)
theorem p3293 : (c1111 a b) * TCGen.eval a b TCGen.A = (c1112 a b) := rfl
theorem p3294 : (c1112 a b) * TCGen.eval a b TCGen.a = (c1111 a b) := tc_inv a b (p3293 a b)
theorem p3295 : (c1111 a b) * TCGen.eval a b TCGen.a = (c1113 a b) := rfl
theorem p3296 : (c1113 a b) * TCGen.eval a b TCGen.A = (c1111 a b) := tc_inv a b (p3295 a b)
theorem p3297 : (c1113 a b) * TCGen.eval a b TCGen.b = (c952 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p337 a b)) (p1076 a b)) (p3042 a b)) (p3289 a b)) (p3290 a b)) (p3089 a b)) (p3291 a b)) (p3293 a b)) (p3294 a b)) (p3295 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p337 a b)) (p2841 a b)) (p2839 a b)) (p2837 a b)) (p2836 a b)) rfl
theorem p3298 : (c952 a b) * TCGen.eval a b TCGen.B = (c1113 a b) := tc_inv a b (p3297 a b)
theorem p3299 : (c1021 a b) * TCGen.eval a b TCGen.a = (c1114 a b) := rfl
theorem p3300 : (c1114 a b) * TCGen.eval a b TCGen.A = (c1021 a b) := tc_inv a b (p3299 a b)
theorem p3301 : (c1114 a b) * TCGen.eval a b TCGen.a = (c1115 a b) := rfl
theorem p3302 : (c1115 a b) * TCGen.eval a b TCGen.A = (c1114 a b) := tc_inv a b (p3301 a b)
theorem p3303 : (c1115 a b) * TCGen.eval a b TCGen.b = (c1116 a b) := rfl
theorem p3304 : (c1116 a b) * TCGen.eval a b TCGen.B = (c1115 a b) := tc_inv a b (p3303 a b)
theorem p3305 : (c1116 a b) * TCGen.eval a b TCGen.b = (c1117 a b) := rfl
theorem p3306 : (c1117 a b) * TCGen.eval a b TCGen.B = (c1116 a b) := tc_inv a b (p3305 a b)
theorem p3307 : (c1117 a b) * TCGen.eval a b TCGen.a = (c1118 a b) := rfl
theorem p3308 : (c1118 a b) * TCGen.eval a b TCGen.A = (c1117 a b) := tc_inv a b (p3307 a b)
theorem p3309 : (c1118 a b) * TCGen.eval a b TCGen.a = (c1119 a b) := rfl
theorem p3310 : (c1119 a b) * TCGen.eval a b TCGen.A = (c1118 a b) := tc_inv a b (p3309 a b)
theorem p3311 : (c1119 a b) * TCGen.eval a b TCGen.b = (c1120 a b) := rfl
theorem p3312 : (c1120 a b) * TCGen.eval a b TCGen.B = (c1119 a b) := tc_inv a b (p3311 a b)
theorem p3313 : (c1120 a b) * TCGen.eval a b TCGen.b = (c1121 a b) := rfl
theorem p3314 : (c1121 a b) * TCGen.eval a b TCGen.B = (c1120 a b) := tc_inv a b (p3313 a b)
theorem p3315 : (c1121 a b) * TCGen.eval a b TCGen.a = (c104 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p337 a b)) (p1076 a b)) (p3042 a b)) (p3040 a b)) (p3299 a b)) (p3301 a b)) (p3303 a b)) (p3305 a b)) (p3307 a b)) (p3309 a b)) (p3311 a b)) (p3313 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p36 a b)) (p268 a b)) (p266 a b)) rfl
theorem p3316 : (c104 a b) * TCGen.eval a b TCGen.A = (c1121 a b) := tc_inv a b (p3315 a b)
theorem p3317 : (c214 a b) * TCGen.eval a b TCGen.a = (c1122 a b) := rfl
theorem p3318 : (c1122 a b) * TCGen.eval a b TCGen.A = (c214 a b) := tc_inv a b (p3317 a b)
theorem p3319 : (c1122 a b) * TCGen.eval a b TCGen.B = (c1123 a b) := rfl
theorem p3320 : (c1123 a b) * TCGen.eval a b TCGen.b = (c1122 a b) := tc_inv a b (p3319 a b)
theorem p3321 : (c1123 a b) * TCGen.eval a b TCGen.A = (c1124 a b) := rfl
theorem p3322 : (c1124 a b) * TCGen.eval a b TCGen.a = (c1123 a b) := tc_inv a b (p3321 a b)
theorem p3323 : (c1124 a b) * TCGen.eval a b TCGen.a = (c377 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p337 a b)) (p1076 a b)) (p2659 a b)) (p2750 a b)) (p2749 a b)) (p557 a b)) (p555 a b)) (p553 a b)) (p552 a b)) (p3317 a b)) (p3319 a b)) (p3321 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p337 a b)) (p974 a b)) (p976 a b)) rfl
theorem p3324 : (c1123 a b) = (c377 a b) := tc_col a b rfl (p3322 a b) (p3323 a b)
theorem p3325 : (c377 a b) = (c1123 a b) := tc_sym (p3324 a b)
theorem p3326 : (c1123 a b) = (c377 a b) := tc_sym (p3325 a b)
theorem p3327 : (c377 a b) = (c1123 a b) := tc_sym (p3326 a b)
theorem p3328 : (c377 a b) * TCGen.eval a b TCGen.A = (c1124 a b) := tc_cong a b (p3327 a b) (p3321 a b) rfl
theorem p3329 : (c1124 a b) * TCGen.eval a b TCGen.a = (c377 a b) := tc_inv a b (p3328 a b)
theorem p3330 : (c377 a b) = (c1123 a b) := tc_sym (p3326 a b)
theorem p3331 : (c378 a b) = (c1122 a b) := tc_col a b (p3330 a b) (p978 a b) (p3320 a b)
theorem p3332 : (c1122 a b) = (c378 a b) := tc_sym (p3331 a b)
theorem p3333 : (c378 a b) = (c1122 a b) := tc_sym (p3332 a b)
theorem p3334 : (c378 a b) * TCGen.eval a b TCGen.A = (c214 a b) := tc_cong a b (p3333 a b) (p3318 a b) rfl
theorem p3335 : (c214 a b) * TCGen.eval a b TCGen.a = (c378 a b) := tc_inv a b (p3334 a b)
theorem p3336 : (c1024 a b) * TCGen.eval a b TCGen.a = (c1125 a b) := rfl
theorem p3338 : (c1125 a b) * TCGen.eval a b TCGen.a = (c1126 a b) := rfl
theorem p3340 : (c1126 a b) * TCGen.eval a b TCGen.B = (c1127 a b) := rfl
theorem p3342 : (c1127 a b) * TCGen.eval a b TCGen.B = (c1128 a b) := rfl
theorem p3343 : (c1128 a b) * TCGen.eval a b TCGen.b = (c1127 a b) := tc_inv a b (p3342 a b)
theorem p3344 : (c1128 a b) * TCGen.eval a b TCGen.a = (c1129 a b) := rfl
theorem p3345 : (c1129 a b) * TCGen.eval a b TCGen.A = (c1128 a b) := tc_inv a b (p3344 a b)
theorem p3346 : (c1129 a b) * TCGen.eval a b TCGen.a = (c1130 a b) := rfl
theorem p3347 : (c1130 a b) * TCGen.eval a b TCGen.A = (c1129 a b) := tc_inv a b (p3346 a b)
theorem p3348 : (c1130 a b) * TCGen.eval a b TCGen.B = (c1131 a b) := rfl
theorem p3349 : (c1131 a b) * TCGen.eval a b TCGen.b = (c1130 a b) := tc_inv a b (p3348 a b)
theorem p3350 : (c1131 a b) * TCGen.eval a b TCGen.B = (c1121 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p337 a b)) (p1076 a b)) (p2659 a b)) (p3046 a b)) (p3336 a b)) (p3338 a b)) (p3340 a b)) (p3342 a b)) (p3344 a b)) (p3346 a b)) (p3348 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p2702 a b)) (p321 a b)) (p266 a b)) (p3316 a b)) rfl
theorem p3351 : (c1121 a b) * TCGen.eval a b TCGen.b = (c1131 a b) := tc_inv a b (p3350 a b)
theorem p3352 : (c1029 a b) * TCGen.eval a b TCGen.B = (c1132 a b) := rfl
theorem p3353 : (c1132 a b) * TCGen.eval a b TCGen.b = (c1029 a b) := tc_inv a b (p3352 a b)
theorem p3354 : (c1132 a b) * TCGen.eval a b TCGen.a = (c1133 a b) := rfl
theorem p3355 : (c1133 a b) * TCGen.eval a b TCGen.A = (c1132 a b) := tc_inv a b (p3354 a b)
theorem p3356 : (c1133 a b) * TCGen.eval a b TCGen.b = (c1134 a b) := rfl
theorem p3357 : (c1134 a b) * TCGen.eval a b TCGen.B = (c1133 a b) := tc_inv a b (p3356 a b)
theorem p3358 : (c1134 a b) * TCGen.eval a b TCGen.a = (c1135 a b) := rfl
theorem p3359 : (c1135 a b) * TCGen.eval a b TCGen.A = (c1134 a b) := tc_inv a b (p3358 a b)
theorem p3360 : (c1135 a b) * TCGen.eval a b TCGen.B = (c1136 a b) := rfl
theorem p3361 : (c1136 a b) * TCGen.eval a b TCGen.b = (c1135 a b) := tc_inv a b (p3360 a b)
theorem p3362 : (c1136 a b) * TCGen.eval a b TCGen.a = (c1137 a b) := rfl
theorem p3363 : (c1137 a b) * TCGen.eval a b TCGen.A = (c1136 a b) := tc_inv a b (p3362 a b)
theorem p3364 : (c1137 a b) * TCGen.eval a b TCGen.b = (c1138 a b) := rfl
theorem p3365 : (c1138 a b) * TCGen.eval a b TCGen.B = (c1137 a b) := tc_inv a b (p3364 a b)
theorem p3366 : (c1138 a b) * TCGen.eval a b TCGen.a = (c1139 a b) := rfl
theorem p3367 : (c1139 a b) * TCGen.eval a b TCGen.A = (c1138 a b) := tc_inv a b (p3366 a b)
theorem p3368 : (c1139 a b) * TCGen.eval a b TCGen.B = (c1140 a b) := rfl
theorem p3369 : (c1140 a b) * TCGen.eval a b TCGen.b = (c1139 a b) := tc_inv a b (p3368 a b)
theorem p3370 : (c1140 a b) * TCGen.eval a b TCGen.a = (c544 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p337 a b)) (p974 a b)) (p3061 a b)) (p3352 a b)) (p3354 a b)) (p3356 a b)) (p3358 a b)) (p3360 a b)) (p3362 a b)) (p3364 a b)) (p3366 a b)) (p3368 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p2702 a b)) (p1598 a b)) (p1596 a b)) rfl
theorem p3371 : (c544 a b) * TCGen.eval a b TCGen.A = (c1140 a b) := tc_inv a b (p3370 a b)
theorem p3372 : (c377 a b) * TCGen.eval a b TCGen.B = (c1141 a b) := rfl
theorem p3373 : (c1141 a b) * TCGen.eval a b TCGen.b = (c377 a b) := tc_inv a b (p3372 a b)
theorem p3374 : (c1141 a b) * TCGen.eval a b TCGen.a = (c1142 a b) := rfl
theorem p3375 : (c1142 a b) * TCGen.eval a b TCGen.A = (c1141 a b) := tc_inv a b (p3374 a b)
theorem p3376 : (c1142 a b) * TCGen.eval a b TCGen.b = (c1143 a b) := rfl
theorem p3377 : (c1143 a b) * TCGen.eval a b TCGen.B = (c1142 a b) := tc_inv a b (p3376 a b)
theorem p3378 : (c1143 a b) * TCGen.eval a b TCGen.A = (c1144 a b) := rfl
theorem p3379 : (c1144 a b) * TCGen.eval a b TCGen.a = (c1143 a b) := tc_inv a b (p3378 a b)
theorem p3380 : (c1144 a b) * TCGen.eval a b TCGen.B = (c1145 a b) := rfl
theorem p3382 : (c1145 a b) * TCGen.eval a b TCGen.a = (c1146 a b) := rfl
theorem p3384 : (c1146 a b) * TCGen.eval a b TCGen.b = (c1147 a b) := rfl
theorem p3385 : (c1147 a b) * TCGen.eval a b TCGen.B = (c1146 a b) := tc_inv a b (p3384 a b)
theorem p3386 : (c1147 a b) * TCGen.eval a b TCGen.A = (c1148 a b) := rfl
theorem p3387 : (c1148 a b) * TCGen.eval a b TCGen.a = (c1147 a b) := tc_inv a b (p3386 a b)
theorem p3388 : (c1148 a b) * TCGen.eval a b TCGen.B = (c1149 a b) := rfl
theorem p3389 : (c1149 a b) * TCGen.eval a b TCGen.b = (c1148 a b) := tc_inv a b (p3388 a b)
theorem p3390 : (c1149 a b) * TCGen.eval a b TCGen.a = (c1070 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p337 a b)) (p974 a b)) (p976 a b)) (p3372 a b)) (p3374 a b)) (p3376 a b)) (p3378 a b)) (p3380 a b)) (p3382 a b)) (p3384 a b)) (p3386 a b)) (p3388 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p2702 a b)) (p3055 a b)) (p3174 a b)) rfl
theorem p3391 : (c1070 a b) * TCGen.eval a b TCGen.A = (c1149 a b) := tc_inv a b (p3390 a b)
theorem p3392 : (c1033 a b) * TCGen.eval a b TCGen.b = (c1150 a b) := rfl
theorem p3393 : (c1150 a b) * TCGen.eval a b TCGen.B = (c1033 a b) := tc_inv a b (p3392 a b)
theorem p3394 : (c1150 a b) * TCGen.eval a b TCGen.b = (c1151 a b) := rfl
theorem p3395 : (c1151 a b) * TCGen.eval a b TCGen.B = (c1150 a b) := tc_inv a b (p3394 a b)
theorem p3396 : (c1151 a b) * TCGen.eval a b TCGen.b = (c1058 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p337 a b)) (p974 a b)) (p3117 a b)) (p3255 a b)) (p3071 a b)) (p3392 a b)) (p3394 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p36 a b)) (p268 a b)) (p322 a b)) (p1598 a b)) (p1596 a b)) (p1594 a b)) (p1599 a b)) (p3156 a b)) rfl
theorem p3397 : (c1058 a b) * TCGen.eval a b TCGen.B = (c1151 a b) := tc_inv a b (p3396 a b)
theorem p3398 : (c1132 a b) * TCGen.eval a b TCGen.B = (c1152 a b) := rfl
theorem p3399 : (c1152 a b) * TCGen.eval a b TCGen.b = (c1132 a b) := tc_inv a b (p3398 a b)
theorem p3400 : (c1152 a b) * TCGen.eval a b TCGen.B = (c1153 a b) := rfl
theorem p3401 : (c1153 a b) * TCGen.eval a b TCGen.b = (c1152 a b) := tc_inv a b (p3400 a b)
theorem p3402 : (c1153 a b) * TCGen.eval a b TCGen.a = (c1154 a b) := rfl
theorem p3403 : (c1154 a b) * TCGen.eval a b TCGen.A = (c1153 a b) := tc_inv a b (p3402 a b)
theorem p3404 : (c1154 a b) * TCGen.eval a b TCGen.B = (c429 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p337 a b)) (p2841 a b)) (p3256 a b)) (p3118 a b)) (p3061 a b)) (p3352 a b)) (p3398 a b)) (p3400 a b)) (p3402 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c15 a b)) (p2702 a b)) (p321 a b)) (p267 a b)) (p71 a b)) (p69 a b)) (p1182 a b)) rfl
theorem p3405 : (c429 a b) * TCGen.eval a b TCGen.b = (c1154 a b) := tc_inv a b (p3404 a b)
theorem p3406 : (c436 a b) * TCGen.eval a b TCGen.b = (c1155 a b) := rfl
theorem p3407 : (c1155 a b) * TCGen.eval a b TCGen.B = (c436 a b) := tc_inv a b (p3406 a b)
theorem p3409 : (c400 a b) * TCGen.eval a b TCGen.b = (c1156 a b) := rfl
theorem p3411 : (c1156 a b) * TCGen.eval a b TCGen.a = (c1157 a b) := rfl
theorem p3412 : (c1157 a b) * TCGen.eval a b TCGen.A = (c1156 a b) := tc_inv a b (p3411 a b)
theorem p3413 : (c1157 a b) * TCGen.eval a b TCGen.a = (c1120 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p38 a b)) (p116 a b)) (p1089 a b)) (p1079 a b)) (p1030 a b)) (p3409 a b)) (p3411 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p268 a b)) (p266 a b)) (p3316 a b)) (p3314 a b)) rfl
theorem p3414 : (c1120 a b) * TCGen.eval a b TCGen.A = (c1157 a b) := tc_inv a b (p3413 a b)
theorem p3415 : (c473 a b) * TCGen.eval a b TCGen.B = (c1158 a b) := rfl
theorem p3416 : (c1158 a b) * TCGen.eval a b TCGen.b = (c473 a b) := tc_inv a b (p3415 a b)
theorem p3417 : (c1158 a b) * TCGen.eval a b TCGen.a = (c1110 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p38 a b)) (p116 a b)) (p310 a b)) (p956 a b)) (p1284 a b)) (p3415 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p37 a b)) (p35 a b)) (p2657 a b)) (p3042 a b)) (p3289 a b)) rfl
theorem p3419 : (c244 a b) * TCGen.eval a b TCGen.a = (c1159 a b) := rfl
theorem p3421 : (c1159 a b) * TCGen.eval a b TCGen.b = (c1160 a b) := rfl
theorem p3423 : (c1160 a b) * TCGen.eval a b TCGen.a = (c1161 a b) := rfl
theorem p3424 : (c1161 a b) * TCGen.eval a b TCGen.A = (c1160 a b) := tc_inv a b (p3423 a b)
theorem p3425 : (c1161 a b) * TCGen.eval a b TCGen.a = (c1162 a b) := rfl
theorem p3426 : (c1162 a b) * TCGen.eval a b TCGen.A = (c1161 a b) := tc_inv a b (p3425 a b)
theorem p3427 : (c1162 a b) * TCGen.eval a b TCGen.a = (c1163 a b) := rfl
theorem p3428 : (c1163 a b) * TCGen.eval a b TCGen.A = (c1162 a b) := tc_inv a b (p3427 a b)
theorem p3429 : (c1163 a b) * TCGen.eval a b TCGen.b = (c1164 a b) := rfl
theorem p3430 : (c1164 a b) * TCGen.eval a b TCGen.B = (c1163 a b) := tc_inv a b (p3429 a b)
theorem p3431 : (c1164 a b) * TCGen.eval a b TCGen.a = (c1121 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p38 a b)) (p116 a b)) (p1066 a b)) (p69 a b)) (p1073 a b)) (p625 a b)) (p3419 a b)) (p3421 a b)) (p3423 a b)) (p3425 a b)) (p3427 a b)) (p3429 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p268 a b)) (p266 a b)) (p3316 a b)) rfl
theorem p3432 : (c1121 a b) * TCGen.eval a b TCGen.A = (c1164 a b) := tc_inv a b (p3431 a b)
theorem p3433 : (c408 a b) * TCGen.eval a b TCGen.a = (c1165 a b) := rfl
theorem p3434 : (c1165 a b) * TCGen.eval a b TCGen.A = (c408 a b) := tc_inv a b (p3433 a b)
theorem p3435 : (c1165 a b) * TCGen.eval a b TCGen.B = (c1166 a b) := rfl
theorem p3437 : (c1166 a b) * TCGen.eval a b TCGen.a = (c1124 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p38 a b)) (p116 a b)) (p1066 a b)) (p1094 a b)) (p1096 a b)) (p1098 a b)) (p3433 a b)) (p3435 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p37 a b)) (p35 a b)) (p2657 a b)) (p1077 a b)) (p974 a b)) (p976 a b)) (p3328 a b)) rfl
theorem p3439 : (c412 a b) * TCGen.eval a b TCGen.a = (c1167 a b) := rfl
theorem p3440 : (c1167 a b) * TCGen.eval a b TCGen.A = (c412 a b) := tc_inv a b (p3439 a b)
theorem p3441 : (c1167 a b) * TCGen.eval a b TCGen.b = (c1168 a b) := rfl
theorem p3442 : (c1168 a b) * TCGen.eval a b TCGen.B = (c1167 a b) := tc_inv a b (p3441 a b)
theorem p3443 : (c1168 a b) * TCGen.eval a b TCGen.b = (c1169 a b) := rfl
theorem p3444 : (c1169 a b) * TCGen.eval a b TCGen.B = (c1168 a b) := tc_inv a b (p3443 a b)
theorem p3445 : (c1169 a b) * TCGen.eval a b TCGen.a = (c1170 a b) := rfl
theorem p3446 : (c1170 a b) * TCGen.eval a b TCGen.A = (c1169 a b) := tc_inv a b (p3445 a b)
theorem p3447 : (c1170 a b) * TCGen.eval a b TCGen.a = (c1171 a b) := rfl
theorem p3448 : (c1171 a b) * TCGen.eval a b TCGen.A = (c1170 a b) := tc_inv a b (p3447 a b)
theorem p3449 : (c1171 a b) * TCGen.eval a b TCGen.b = (c1172 a b) := rfl
theorem p3450 : (c1172 a b) * TCGen.eval a b TCGen.B = (c1171 a b) := tc_inv a b (p3449 a b)
theorem p3451 : (c1172 a b) * TCGen.eval a b TCGen.b = (c1062 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p38 a b)) (p116 a b)) (p1089 a b)) (p1123 a b)) (p1132 a b)) (p3439 a b)) (p3441 a b)) (p3443 a b)) (p3445 a b)) (p3447 a b)) (p3449 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p268 a b)) (p322 a b)) (p1598 a b)) (p3150 a b)) rfl
theorem p3452 : (c1062 a b) * TCGen.eval a b TCGen.B = (c1172 a b) := tc_inv a b (p3451 a b)
theorem p3453 : (c405 a b) * TCGen.eval a b TCGen.A = (c1173 a b) := rfl
theorem p3454 : (c1173 a b) * TCGen.eval a b TCGen.a = (c405 a b) := tc_inv a b (p3453 a b)
theorem p3456 : (c1167 a b) * TCGen.eval a b TCGen.B = (c1174 a b) := rfl
theorem p3457 : (c1174 a b) * TCGen.eval a b TCGen.b = (c1167 a b) := tc_inv a b (p3456 a b)
theorem p3458 : (c1174 a b) * TCGen.eval a b TCGen.B = (c1175 a b) := rfl
theorem p3459 : (c1175 a b) * TCGen.eval a b TCGen.b = (c1174 a b) := tc_inv a b (p3458 a b)
theorem p3460 : (c1175 a b) * TCGen.eval a b TCGen.a = (c1176 a b) := rfl
theorem p3462 : (c1176 a b) * TCGen.eval a b TCGen.a = (c1177 a b) := rfl
theorem p3464 : (c1177 a b) * TCGen.eval a b TCGen.B = (c1098 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p38 a b)) (p116 a b)) (p310 a b)) (p1018 a b)) (p1132 a b)) (p3439 a b)) (p3456 a b)) (p3458 a b)) (p3460 a b)) (p3462 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p37 a b)) (p2702 a b)) (p1598 a b)) (p3150 a b)) (p3245 a b)) rfl
theorem p3465 : (c1098 a b) * TCGen.eval a b TCGen.b = (c1177 a b) := tc_inv a b (p3464 a b)
theorem p3466 : (c527 a b) * TCGen.eval a b TCGen.a = (c1178 a b) := rfl
theorem p3467 : (c1178 a b) * TCGen.eval a b TCGen.A = (c527 a b) := tc_inv a b (p3466 a b)
theorem p3468 : (c1178 a b) * TCGen.eval a b TCGen.B = (c1179 a b) := rfl
theorem p3469 : (c1179 a b) * TCGen.eval a b TCGen.b = (c1178 a b) := tc_inv a b (p3468 a b)
theorem p3470 : (c1179 a b) * TCGen.eval a b TCGen.a = (c1180 a b) := rfl
theorem p3471 : (c1180 a b) * TCGen.eval a b TCGen.A = (c1179 a b) := tc_inv a b (p3470 a b)
theorem p3472 : (c1180 a b) * TCGen.eval a b TCGen.b = (c1181 a b) := rfl
theorem p3473 : (c1181 a b) * TCGen.eval a b TCGen.B = (c1180 a b) := tc_inv a b (p3472 a b)
theorem p3474 : (c1181 a b) * TCGen.eval a b TCGen.a = (c964 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p38 a b)) (p10 a b)) (p118 a b)) (p887 a b)) (p1331 a b)) (p1471 a b)) (p3466 a b)) (p3468 a b)) (p3470 a b)) (p3472 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p37 a b)) (p35 a b)) (p2688 a b)) (p2675 a b)) (p2898 a b)) rfl
theorem p3475 : (c964 a b) * TCGen.eval a b TCGen.A = (c1181 a b) := tc_inv a b (p3474 a b)
theorem p3476 : (c474 a b) * TCGen.eval a b TCGen.b = (c1182 a b) := rfl
theorem p3477 : (c1182 a b) * TCGen.eval a b TCGen.B = (c474 a b) := tc_inv a b (p3476 a b)
theorem p3478 : (c1182 a b) * TCGen.eval a b TCGen.A = (c1183 a b) := rfl
theorem p3479 : (c1183 a b) * TCGen.eval a b TCGen.a = (c1182 a b) := tc_inv a b (p3478 a b)
theorem p3480 : (c1183 a b) * TCGen.eval a b TCGen.b = (c1184 a b) := rfl
theorem p3481 : (c1184 a b) * TCGen.eval a b TCGen.B = (c1183 a b) := tc_inv a b (p3480 a b)
theorem p3482 : (c1184 a b) * TCGen.eval a b TCGen.a = (c1185 a b) := rfl
theorem p3483 : (c1185 a b) * TCGen.eval a b TCGen.A = (c1184 a b) := tc_inv a b (p3482 a b)
theorem p3484 : (c1185 a b) * TCGen.eval a b TCGen.b = (c1186 a b) := rfl
theorem p3485 : (c1186 a b) * TCGen.eval a b TCGen.B = (c1185 a b) := tc_inv a b (p3484 a b)
theorem p3486 : (c1186 a b) * TCGen.eval a b TCGen.A = (c1187 a b) := rfl
theorem p3487 : (c1187 a b) * TCGen.eval a b TCGen.a = (c1186 a b) := tc_inv a b (p3486 a b)
theorem p3488 : (c1187 a b) * TCGen.eval a b TCGen.b = (c1188 a b) := rfl
theorem p3489 : (c1188 a b) * TCGen.eval a b TCGen.B = (c1187 a b) := tc_inv a b (p3488 a b)
theorem p3490 : (c1188 a b) * TCGen.eval a b TCGen.a = (c1037 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p38 a b)) (p10 a b)) (p105 a b)) (p115 a b)) (p1286 a b)) (p3476 a b)) (p3478 a b)) (p3480 a b)) (p3482 a b)) (p3484 a b)) (p3486 a b)) (p3488 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p268 a b)) (p988 a b)) (p3083 a b)) rfl
theorem p3491 : (c1037 a b) * TCGen.eval a b TCGen.A = (c1188 a b) := tc_inv a b (p3490 a b)
theorem p3492 : (c490 a b) * TCGen.eval a b TCGen.b = (c1189 a b) := rfl
theorem p3493 : (c1189 a b) * TCGen.eval a b TCGen.B = (c490 a b) := tc_inv a b (p3492 a b)
theorem p3494 : (c1189 a b) * TCGen.eval a b TCGen.A = (c1190 a b) := rfl
theorem p3495 : (c1190 a b) * TCGen.eval a b TCGen.a = (c1189 a b) := tc_inv a b (p3494 a b)
theorem p3496 : (c1190 a b) * TCGen.eval a b TCGen.B = (c1191 a b) := rfl
theorem p3497 : (c1191 a b) * TCGen.eval a b TCGen.b = (c1190 a b) := tc_inv a b (p3496 a b)
theorem p3498 : (c1191 a b) * TCGen.eval a b TCGen.a = (c1192 a b) := rfl
theorem p3499 : (c1192 a b) * TCGen.eval a b TCGen.A = (c1191 a b) := tc_inv a b (p3498 a b)
theorem p3500 : (c1192 a b) * TCGen.eval a b TCGen.b = (c1193 a b) := rfl
theorem p3502 : (c1193 a b) * TCGen.eval a b TCGen.A = (c1194 a b) := rfl
theorem p3504 : (c1194 a b) * TCGen.eval a b TCGen.B = (c952 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p38 a b)) (p10 a b)) (p105 a b)) (p103 a b)) (p1377 a b)) (p3492 a b)) (p3494 a b)) (p3496 a b)) (p3498 a b)) (p3500 a b)) (p3502 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c16 a b)) (p37 a b)) (p337 a b)) (p2841 a b)) (p2839 a b)) rfl
theorem p3506 : (c343 a b) * TCGen.eval a b TCGen.a = (c17 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p44 a b)) (p897 a b)) (path_nil a b (c17 a b)) rfl
theorem p3507 : (c343 a b) = (c67 a b) := tc_col_i a b (p3506 a b) (p165 a b) rfl
theorem p3508 : (c67 a b) = (c343 a b) := tc_sym (p3507 a b)
theorem p3509 : (c343 a b) = (c67 a b) := tc_sym (p3508 a b)
theorem p3510 : (c67 a b) = (c343 a b) := tc_sym (p3509 a b)
theorem p3511 : (c192 a b) = (c19 a b) := tc_col a b (p3510 a b) (p501 a b) (p898 a b)
theorem p3512 : (c19 a b) = (c192 a b) := tc_sym (p3511 a b)
theorem p3513 : (c192 a b) = (c19 a b) := tc_sym (p3512 a b)
theorem p3514 : (c67 a b) = (c343 a b) := tc_sym (p3509 a b)
theorem p3515 : (c190 a b) = (c344 a b) := tc_col a b (p3514 a b) (p504 a b) (p899 a b)
theorem p3516 : (c344 a b) = (c190 a b) := tc_sym (p3515 a b)
theorem p3517 : (c19 a b) = (c192 a b) := tc_sym (p3513 a b)
theorem p3518 : (c19 a b) * TCGen.eval a b TCGen.a = (c67 a b) := tc_cong a b (p3517 a b) (p502 a b) rfl
theorem p3519 : (c67 a b) * TCGen.eval a b TCGen.A = (c19 a b) := tc_inv a b (p3518 a b)
theorem p3520 : (c19 a b) = (c192 a b) := tc_sym (p3513 a b)
theorem p3521 : (c18 a b) = (c268 a b) := tc_col a b (p3520 a b) (p45 a b) (p701 a b)
theorem p3522 : (c268 a b) = (c18 a b) := tc_sym (p3521 a b)
theorem p3523 : (c19 a b) = (c192 a b) := tc_sym (p3513 a b)
theorem p3524 : (c20 a b) = (c247 a b) := tc_col a b (p3523 a b) (p46 a b) (p636 a b)
theorem p3525 : (c247 a b) = (c20 a b) := tc_sym (p3524 a b)
theorem p3526 : (c190 a b) = (c344 a b) := tc_sym (p3516 a b)
theorem p3527 : (c210 a b) = (c345 a b) := tc_col a b (p3526 a b) (p544 a b) (p901 a b)
theorem p3528 : (c345 a b) = (c210 a b) := tc_sym (p3527 a b)
theorem p3529 : (c18 a b) = (c268 a b) := tc_sym (p3522 a b)
theorem p3530 : (c68 a b) = (c267 a b) := tc_col a b (p3529 a b) (p167 a b) (p699 a b)
theorem p3531 : (c267 a b) = (c68 a b) := tc_sym (p3530 a b)
theorem p3532 : (c20 a b) = (c247 a b) := tc_sym (p3525 a b)
theorem p3533 : (c21 a b) = (c868 a b) := tc_col a b (p3532 a b) (p48 a b) (p2542 a b)
theorem p3534 : (c868 a b) = (c21 a b) := tc_sym (p3533 a b)
theorem p3535 : (c20 a b) = (c247 a b) := tc_sym (p3525 a b)
theorem p3536 : (c20 a b) * TCGen.eval a b TCGen.A = (c246 a b) := tc_cong a b (p3535 a b) (p634 a b) rfl
theorem p3537 : (c246 a b) * TCGen.eval a b TCGen.a = (c20 a b) := tc_inv a b (p3536 a b)
theorem p3538 : (c210 a b) = (c345 a b) := tc_sym (p3528 a b)
theorem p3539 : (c210 a b) * TCGen.eval a b TCGen.a = (c346 a b) := tc_cong a b (p3538 a b) (p903 a b) rfl
theorem p3540 : (c346 a b) * TCGen.eval a b TCGen.A = (c210 a b) := tc_inv a b (p3539 a b)
theorem p3541 : (c68 a b) = (c267 a b) := tc_sym (p3531 a b)
theorem p3542 : (c69 a b) = (c266 a b) := tc_col a b (p3541 a b) (p169 a b) (p697 a b)
theorem p3543 : (c266 a b) = (c69 a b) := tc_sym (p3542 a b)
theorem p3544 : (c21 a b) = (c868 a b) := tc_sym (p3534 a b)
theorem p3545 : (c21 a b) * TCGen.eval a b TCGen.B = (c869 a b) := tc_cong a b (p3544 a b) (p2544 a b) rfl
theorem p3546 : (c869 a b) * TCGen.eval a b TCGen.b = (c21 a b) := tc_inv a b (p3545 a b)
theorem p3547 : (c69 a b) = (c266 a b) := tc_sym (p3543 a b)
theorem p3548 : (c69 a b) * TCGen.eval a b TCGen.A = (c237 a b) := tc_cong a b (p3547 a b) (p2650 a b) rfl
theorem p3549 : (c237 a b) * TCGen.eval a b TCGen.a = (c69 a b) := tc_inv a b (p3548 a b)
theorem p3550 : (c69 a b) = (c266 a b) := tc_sym (p3543 a b)
theorem p3551 : (c69 a b) * TCGen.eval a b TCGen.B = (c954 a b) := tc_cong a b (p3550 a b) (p2842 a b) rfl
theorem p3552 : (c954 a b) * TCGen.eval a b TCGen.b = (c69 a b) := tc_inv a b (p3551 a b)
theorem p3553 : (c202 a b) * TCGen.eval a b TCGen.B = (c1195 a b) := rfl
theorem p3554 : (c1195 a b) * TCGen.eval a b TCGen.b = (c202 a b) := tc_inv a b (p3553 a b)
theorem p3555 : (c1195 a b) * TCGen.eval a b TCGen.a = (c256 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p524 a b)) (p526 a b)) (p3553 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p187 a b)) (p373 a b)) (p673 a b)) rfl
theorem p3556 : (c256 a b) * TCGen.eval a b TCGen.A = (c1195 a b) := tc_inv a b (p3555 a b)
theorem p3557 : (c19 a b) * TCGen.eval a b TCGen.B = (c1196 a b) := rfl
theorem p3558 : (c1196 a b) * TCGen.eval a b TCGen.b = (c19 a b) := tc_inv a b (p3557 a b)
theorem p3559 : (c1196 a b) * TCGen.eval a b TCGen.a = (c1197 a b) := rfl
theorem p3560 : (c1197 a b) * TCGen.eval a b TCGen.A = (c1196 a b) := tc_inv a b (p3559 a b)
theorem p3561 : (c1197 a b) * TCGen.eval a b TCGen.a = (c1198 a b) := rfl
theorem p3562 : (c1198 a b) * TCGen.eval a b TCGen.A = (c1197 a b) := tc_inv a b (p3561 a b)
theorem p3563 : (c1198 a b) * TCGen.eval a b TCGen.B = (c1199 a b) := rfl
theorem p3564 : (c1199 a b) * TCGen.eval a b TCGen.b = (c1198 a b) := tc_inv a b (p3563 a b)
theorem p3565 : (c1199 a b) * TCGen.eval a b TCGen.a = (c1200 a b) := rfl
theorem p3566 : (c1200 a b) * TCGen.eval a b TCGen.A = (c1199 a b) := tc_inv a b (p3565 a b)
theorem p3567 : (c1200 a b) * TCGen.eval a b TCGen.a = (c288 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p44 a b)) (p3557 a b)) (p3559 a b)) (p3561 a b)) (p3563 a b)) (p3565 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p187 a b)) (p373 a b)) (p737 a b)) (p765 a b)) rfl
theorem p3568 : (c288 a b) * TCGen.eval a b TCGen.A = (c1200 a b) := tc_inv a b (p3567 a b)
theorem p3569 : (c240 a b) * TCGen.eval a b TCGen.A = (c1201 a b) := rfl
theorem p3570 : (c1201 a b) * TCGen.eval a b TCGen.a = (c240 a b) := tc_inv a b (p3569 a b)
theorem p3571 : (c1201 a b) * TCGen.eval a b TCGen.a = (c232 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p167 a b)) (p169 a b)) (p170 a b)) (p615 a b)) (p3569 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p524 a b)) (p821 a b)) (p820 a b)) (p594 a b)) rfl
theorem p3572 : (c240 a b) = (c232 a b) := tc_col a b rfl (p3570 a b) (p3571 a b)
theorem p3573 : (c232 a b) = (c240 a b) := tc_sym (p3572 a b)
theorem p3574 : (c240 a b) = (c232 a b) := tc_sym (p3573 a b)
theorem p3575 : (c232 a b) = (c240 a b) := tc_sym (p3574 a b)
theorem p3576 : (c232 a b) * TCGen.eval a b TCGen.A = (c1201 a b) := tc_cong a b (p3575 a b) (p3569 a b) rfl
theorem p3577 : (c1201 a b) * TCGen.eval a b TCGen.a = (c232 a b) := tc_inv a b (p3576 a b)
theorem p3578 : (c232 a b) = (c240 a b) := tc_sym (p3574 a b)
theorem p3579 : (c233 a b) = (c68 a b) := tc_col a b (p3578 a b) (p596 a b) (p616 a b)
theorem p3580 : (c68 a b) = (c233 a b) := tc_sym (p3579 a b)
theorem p3581 : (c233 a b) = (c68 a b) := tc_sym (p3580 a b)
theorem p3582 : (c68 a b) = (c233 a b) := tc_sym (p3581 a b)
theorem p3583 : (c70 a b) = (c234 a b) := tc_col a b (p3582 a b) (p171 a b) (p598 a b)
theorem p3584 : (c234 a b) = (c70 a b) := tc_sym (p3583 a b)
theorem p3585 : (c68 a b) = (c233 a b) := tc_sym (p3581 a b)
theorem p3586 : (c68 a b) * TCGen.eval a b TCGen.b = (c232 a b) := tc_cong a b (p3585 a b) (p597 a b) rfl
theorem p3587 : (c232 a b) * TCGen.eval a b TCGen.B = (c68 a b) := tc_inv a b (p3586 a b)
theorem p3588 : (c70 a b) = (c234 a b) := tc_sym (p3584 a b)
theorem p3589 : (c239 a b) = (c235 a b) := tc_col a b (p3588 a b) (p612 a b) (p600 a b)
theorem p3590 : (c235 a b) = (c239 a b) := tc_sym (p3589 a b)
theorem p3591 : (c239 a b) = (c235 a b) := tc_sym (p3590 a b)
theorem p3592 : (c235 a b) = (c239 a b) := tc_sym (p3591 a b)
theorem p3593 : (c974 a b) = (c985 a b) := tc_col a b (p3592 a b) (p2921 a b) (p2955 a b)
theorem p3594 : (c985 a b) = (c974 a b) := tc_sym (p3593 a b)
theorem p3595 : (c235 a b) = (c239 a b) := tc_sym (p3591 a b)
theorem p3596 : (c600 a b) = (c598 a b) := tc_col a b (p3595 a b) (p1823 a b) (p1817 a b)
theorem p3597 : (c598 a b) = (c600 a b) := tc_sym (p3596 a b)
theorem p3598 : (c600 a b) = (c598 a b) := tc_sym (p3597 a b)
theorem p3599 : (c235 a b) = (c239 a b) := tc_sym (p3591 a b)
theorem p3600 : (c235 a b) * TCGen.eval a b TCGen.b = (c70 a b) := tc_cong a b (p3599 a b) (p613 a b) rfl
theorem p3601 : (c70 a b) * TCGen.eval a b TCGen.B = (c235 a b) := tc_inv a b (p3600 a b)
theorem p3602 : (c974 a b) = (c985 a b) := tc_sym (p3594 a b)
theorem p3603 : (c975 a b) = (c986 a b) := tc_col a b (p3602 a b) (p2923 a b) (p2957 a b)
theorem p3604 : (c986 a b) = (c975 a b) := tc_sym (p3603 a b)
theorem p3605 : (c598 a b) = (c600 a b) := tc_sym (p3598 a b)
theorem p3606 : (c598 a b) * TCGen.eval a b TCGen.a = (c235 a b) := tc_cong a b (p3605 a b) (p1822 a b) rfl
theorem p3607 : (c235 a b) * TCGen.eval a b TCGen.A = (c598 a b) := tc_inv a b (p3606 a b)
theorem p3608 : (c598 a b) = (c600 a b) := tc_sym (p3598 a b)
theorem p3609 : (c598 a b) * TCGen.eval a b TCGen.b = (c599 a b) := tc_cong a b (p3608 a b) (p1821 a b) rfl
theorem p3610 : (c599 a b) * TCGen.eval a b TCGen.B = (c598 a b) := tc_inv a b (p3609 a b)
theorem p3611 : (c975 a b) = (c986 a b) := tc_sym (p3604 a b)
theorem p3612 : (c975 a b) * TCGen.eval a b TCGen.B = (c987 a b) := tc_cong a b (p3611 a b) (p2959 a b) rfl
theorem p3613 : (c987 a b) * TCGen.eval a b TCGen.b = (c975 a b) := tc_inv a b (p3612 a b)
theorem p3614 : (c232 a b) * TCGen.eval a b TCGen.a = (c1202 a b) := rfl
theorem p3615 : (c1202 a b) * TCGen.eval a b TCGen.A = (c232 a b) := tc_inv a b (p3614 a b)
theorem p3616 : (c1202 a b) * TCGen.eval a b TCGen.b = (c1203 a b) := rfl
theorem p3617 : (c1203 a b) * TCGen.eval a b TCGen.B = (c1202 a b) := tc_inv a b (p3616 a b)
theorem p3618 : (c1203 a b) * TCGen.eval a b TCGen.b = (c1204 a b) := rfl
theorem p3619 : (c1204 a b) * TCGen.eval a b TCGen.B = (c1203 a b) := tc_inv a b (p3618 a b)
theorem p3620 : (c1204 a b) * TCGen.eval a b TCGen.a = (c326 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p167 a b)) (p3586 a b)) (p3614 a b)) (p3616 a b)) (p3618 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p41 a b)) (p56 a b)) (p207 a b)) (p462 a b)) (p852 a b)) rfl
theorem p3621 : (c326 a b) * TCGen.eval a b TCGen.A = (c1204 a b) := tc_inv a b (p3620 a b)
theorem p3622 : (c1202 a b) * TCGen.eval a b TCGen.B = (c1205 a b) := rfl
theorem p3623 : (c1205 a b) * TCGen.eval a b TCGen.b = (c1202 a b) := tc_inv a b (p3622 a b)
theorem p3624 : (c1205 a b) * TCGen.eval a b TCGen.B = (c1206 a b) := rfl
theorem p3625 : (c1206 a b) * TCGen.eval a b TCGen.b = (c1205 a b) := tc_inv a b (p3624 a b)
theorem p3626 : (c1206 a b) * TCGen.eval a b TCGen.a = (c322 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p524 a b)) (p594 a b)) (p3614 a b)) (p3622 a b)) (p3624 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p187 a b)) (p382 a b)) (p207 a b)) (p845 a b)) (p843 a b)) rfl
theorem p3627 : (c322 a b) * TCGen.eval a b TCGen.A = (c1206 a b) := tc_inv a b (p3626 a b)
theorem p3628 : (c219 a b) * TCGen.eval a b TCGen.a = (c1207 a b) := rfl
theorem p3629 : (c1207 a b) * TCGen.eval a b TCGen.A = (c219 a b) := tc_inv a b (p3628 a b)
theorem p3630 : (c1207 a b) * TCGen.eval a b TCGen.a = (c1208 a b) := rfl
theorem p3631 : (c1208 a b) * TCGen.eval a b TCGen.A = (c1207 a b) := tc_inv a b (p3630 a b)
theorem p3632 : (c1208 a b) * TCGen.eval a b TCGen.B = (c1209 a b) := rfl
theorem p3633 : (c1209 a b) * TCGen.eval a b TCGen.b = (c1208 a b) := tc_inv a b (p3632 a b)
theorem p3634 : (c1209 a b) * TCGen.eval a b TCGen.a = (c1210 a b) := rfl
theorem p3635 : (c1210 a b) * TCGen.eval a b TCGen.A = (c1209 a b) := tc_inv a b (p3634 a b)
theorem p3636 : (c1210 a b) * TCGen.eval a b TCGen.a = (c1211 a b) := rfl
theorem p3637 : (c1211 a b) * TCGen.eval a b TCGen.A = (c1210 a b) := tc_inv a b (p3636 a b)
theorem p3638 : (c1211 a b) * TCGen.eval a b TCGen.a = (c1212 a b) := rfl
theorem p3639 : (c1212 a b) * TCGen.eval a b TCGen.A = (c1211 a b) := tc_inv a b (p3638 a b)
theorem p3640 : (c1212 a b) * TCGen.eval a b TCGen.B = (c1213 a b) := rfl
theorem p3641 : (c1213 a b) * TCGen.eval a b TCGen.b = (c1212 a b) := tc_inv a b (p3640 a b)
theorem p3642 : (c1213 a b) * TCGen.eval a b TCGen.a = (c280 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p44 a b)) (p3518 a b)) (p562 a b)) (p564 a b)) (p3628 a b)) (p3630 a b)) (p3632 a b)) (p3634 a b)) (p3636 a b)) (p3638 a b)) (p3640 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p187 a b)) (p373 a b)) (p737 a b)) rfl
theorem p3643 : (c280 a b) * TCGen.eval a b TCGen.A = (c1213 a b) := tc_inv a b (p3642 a b)
theorem p3644 : (c841 a b) * TCGen.eval a b TCGen.a = (c1214 a b) := rfl
theorem p3645 : (c1214 a b) * TCGen.eval a b TCGen.A = (c841 a b) := tc_inv a b (p3644 a b)
theorem p3646 : (c1214 a b) * TCGen.eval a b TCGen.b = (c1215 a b) := rfl
theorem p3647 : (c1215 a b) * TCGen.eval a b TCGen.B = (c1214 a b) := tc_inv a b (p3646 a b)
theorem p3648 : (c1215 a b) * TCGen.eval a b TCGen.A = (c1216 a b) := rfl
theorem p3649 : (c1216 a b) * TCGen.eval a b TCGen.a = (c1215 a b) := tc_inv a b (p3648 a b)
theorem p3650 : (c1216 a b) * TCGen.eval a b TCGen.a = (c313 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p44 a b)) (p46 a b)) (p3536 a b)) (p3537 a b)) (p48 a b)) (p2473 a b)) (p2471 a b)) (p2470 a b)) (p3644 a b)) (p3646 a b)) (p3648 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p524 a b)) (p821 a b)) rfl
theorem p3651 : (c1215 a b) = (c313 a b) := tc_col a b rfl (p3649 a b) (p3650 a b)
theorem p3652 : (c313 a b) = (c1215 a b) := tc_sym (p3651 a b)
theorem p3653 : (c1215 a b) = (c313 a b) := tc_sym (p3652 a b)
theorem p3654 : (c313 a b) = (c1215 a b) := tc_sym (p3653 a b)
theorem p3655 : (c313 a b) * TCGen.eval a b TCGen.A = (c1216 a b) := tc_cong a b (p3654 a b) (p3648 a b) rfl
theorem p3656 : (c1216 a b) * TCGen.eval a b TCGen.a = (c313 a b) := tc_inv a b (p3655 a b)
theorem p3657 : (c313 a b) = (c1215 a b) := tc_sym (p3653 a b)
theorem p3658 : (c313 a b) * TCGen.eval a b TCGen.B = (c1214 a b) := tc_cong a b (p3657 a b) (p3647 a b) rfl
theorem p3659 : (c1214 a b) * TCGen.eval a b TCGen.b = (c313 a b) := tc_inv a b (p3658 a b)
theorem p3660 : (c20 a b) * TCGen.eval a b TCGen.b = (c1217 a b) := rfl
theorem p3661 : (c1217 a b) * TCGen.eval a b TCGen.B = (c20 a b) := tc_inv a b (p3660 a b)
theorem p3662 : (c1217 a b) * TCGen.eval a b TCGen.a = (c1218 a b) := rfl
theorem p3663 : (c1218 a b) * TCGen.eval a b TCGen.A = (c1217 a b) := tc_inv a b (p3662 a b)
theorem p3664 : (c1218 a b) * TCGen.eval a b TCGen.a = (c1219 a b) := rfl
theorem p3665 : (c1219 a b) * TCGen.eval a b TCGen.A = (c1218 a b) := tc_inv a b (p3664 a b)
theorem p3666 : (c1219 a b) * TCGen.eval a b TCGen.b = (c1220 a b) := rfl
theorem p3667 : (c1220 a b) * TCGen.eval a b TCGen.B = (c1219 a b) := tc_inv a b (p3666 a b)
theorem p3668 : (c1220 a b) * TCGen.eval a b TCGen.b = (c1221 a b) := rfl
theorem p3669 : (c1221 a b) * TCGen.eval a b TCGen.B = (c1220 a b) := tc_inv a b (p3668 a b)
theorem p3670 : (c1221 a b) * TCGen.eval a b TCGen.a = (c1222 a b) := rfl
theorem p3671 : (c1222 a b) * TCGen.eval a b TCGen.A = (c1221 a b) := tc_inv a b (p3670 a b)
theorem p3672 : (c1222 a b) * TCGen.eval a b TCGen.a = (c1223 a b) := rfl
theorem p3673 : (c1223 a b) * TCGen.eval a b TCGen.A = (c1222 a b) := tc_inv a b (p3672 a b)
theorem p3674 : (c1223 a b) * TCGen.eval a b TCGen.b = (c244 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p44 a b)) (p46 a b)) (p3660 a b)) (p3662 a b)) (p3664 a b)) (p3666 a b)) (p3668 a b)) (p3670 a b)) (p3672 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p41 a b)) (p56 a b)) (p207 a b)) (p459 a b)) (p628 a b)) rfl
theorem p3675 : (c244 a b) * TCGen.eval a b TCGen.B = (c1223 a b) := tc_inv a b (p3674 a b)
theorem p3676 : (c1196 a b) * TCGen.eval a b TCGen.A = (c1224 a b) := rfl
theorem p3677 : (c1224 a b) * TCGen.eval a b TCGen.a = (c1196 a b) := tc_inv a b (p3676 a b)
theorem p3678 : (c1197 a b) * TCGen.eval a b TCGen.B = (c1225 a b) := rfl
theorem p3679 : (c1225 a b) * TCGen.eval a b TCGen.b = (c1197 a b) := tc_inv a b (p3678 a b)
theorem p3680 : (c1225 a b) * TCGen.eval a b TCGen.A = (c1226 a b) := rfl
theorem p3681 : (c1226 a b) * TCGen.eval a b TCGen.a = (c1225 a b) := tc_inv a b (p3680 a b)
theorem p3682 : (c1225 a b) * TCGen.eval a b TCGen.a = (c1227 a b) := rfl
theorem p3683 : (c1227 a b) * TCGen.eval a b TCGen.A = (c1225 a b) := tc_inv a b (p3682 a b)
theorem p3684 : (c1227 a b) * TCGen.eval a b TCGen.B = (c69 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p44 a b)) (p3557 a b)) (p3676 a b)) (p3677 a b)) (p3559 a b)) (p3678 a b)) (p3680 a b)) (p3681 a b)) (p3682 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p167 a b)) (p169 a b)) (p3548 a b)) (p3549 a b)) rfl
theorem p3685 : (c69 a b) * TCGen.eval a b TCGen.b = (c1227 a b) := tc_inv a b (p3684 a b)
theorem p3686 : (c1196 a b) * TCGen.eval a b TCGen.B = (c1228 a b) := rfl
theorem p3687 : (c1228 a b) * TCGen.eval a b TCGen.b = (c1196 a b) := tc_inv a b (p3686 a b)
theorem p3688 : (c1228 a b) * TCGen.eval a b TCGen.a = (c1229 a b) := rfl
theorem p3690 : (c1229 a b) * TCGen.eval a b TCGen.a = (c1230 a b) := rfl
theorem p3692 : (c1230 a b) * TCGen.eval a b TCGen.B = (c1231 a b) := rfl
theorem p3694 : (c1231 a b) * TCGen.eval a b TCGen.B = (c1232 a b) := rfl
theorem p3695 : (c1232 a b) * TCGen.eval a b TCGen.b = (c1231 a b) := tc_inv a b (p3694 a b)
theorem p3696 : (c1232 a b) * TCGen.eval a b TCGen.a = (c1233 a b) := rfl
theorem p3697 : (c1233 a b) * TCGen.eval a b TCGen.A = (c1232 a b) := tc_inv a b (p3696 a b)
theorem p3698 : (c1233 a b) * TCGen.eval a b TCGen.a = (c1234 a b) := rfl
theorem p3699 : (c1234 a b) * TCGen.eval a b TCGen.A = (c1233 a b) := tc_inv a b (p3698 a b)
theorem p3700 : (c1234 a b) * TCGen.eval a b TCGen.B = (c1235 a b) := rfl
theorem p3701 : (c1235 a b) * TCGen.eval a b TCGen.b = (c1234 a b) := tc_inv a b (p3700 a b)
theorem p3702 : (c1235 a b) * TCGen.eval a b TCGen.B = (c177 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p44 a b)) (p3557 a b)) (p3686 a b)) (p3688 a b)) (p3690 a b)) (p3692 a b)) (p3694 a b)) (p3696 a b)) (p3698 a b)) (p3700 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p187 a b)) (p382 a b)) (p207 a b)) (p459 a b)) rfl
theorem p3703 : (c177 a b) * TCGen.eval a b TCGen.b = (c1235 a b) := tc_inv a b (p3702 a b)
theorem p3704 : (c974 a b) * TCGen.eval a b TCGen.b = (c1236 a b) := rfl
theorem p3705 : (c1236 a b) * TCGen.eval a b TCGen.B = (c974 a b) := tc_inv a b (p3704 a b)
theorem p3706 : (c1236 a b) * TCGen.eval a b TCGen.a = (c1237 a b) := rfl
theorem p3707 : (c1237 a b) * TCGen.eval a b TCGen.A = (c1236 a b) := tc_inv a b (p3706 a b)
theorem p3708 : (c1237 a b) * TCGen.eval a b TCGen.B = (c1238 a b) := rfl
theorem p3709 : (c1238 a b) * TCGen.eval a b TCGen.b = (c1237 a b) := tc_inv a b (p3708 a b)
theorem p3710 : (c1238 a b) * TCGen.eval a b TCGen.a = (c1239 a b) := rfl
theorem p3711 : (c1239 a b) * TCGen.eval a b TCGen.A = (c1238 a b) := tc_inv a b (p3710 a b)
theorem p3712 : (c1239 a b) * TCGen.eval a b TCGen.b = (c1240 a b) := rfl
theorem p3713 : (c1240 a b) * TCGen.eval a b TCGen.B = (c1239 a b) := tc_inv a b (p3712 a b)
theorem p3714 : (c1240 a b) * TCGen.eval a b TCGen.a = (c1241 a b) := rfl
theorem p3715 : (c1241 a b) * TCGen.eval a b TCGen.A = (c1240 a b) := tc_inv a b (p3714 a b)
theorem p3716 : (c1241 a b) * TCGen.eval a b TCGen.B = (c1242 a b) := rfl
theorem p3717 : (c1242 a b) * TCGen.eval a b TCGen.b = (c1241 a b) := tc_inv a b (p3716 a b)
theorem p3718 : (c1242 a b) * TCGen.eval a b TCGen.a = (c252 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p167 a b)) (p171 a b)) (p3601 a b)) (p2921 a b)) (p3704 a b)) (p3706 a b)) (p3708 a b)) (p3710 a b)) (p3712 a b)) (p3714 a b)) (p3716 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p187 a b)) (p373 a b)) (p663 a b)) rfl
theorem p3719 : (c252 a b) * TCGen.eval a b TCGen.A = (c1242 a b) := tc_inv a b (p3718 a b)
theorem p3720 : (c1227 a b) * TCGen.eval a b TCGen.a = (c1243 a b) := rfl
theorem p3721 : (c1243 a b) * TCGen.eval a b TCGen.A = (c1227 a b) := tc_inv a b (p3720 a b)
theorem p3722 : (c1243 a b) * TCGen.eval a b TCGen.b = (c1244 a b) := rfl
theorem p3723 : (c1244 a b) * TCGen.eval a b TCGen.B = (c1243 a b) := tc_inv a b (p3722 a b)
theorem p3724 : (c1244 a b) * TCGen.eval a b TCGen.A = (c1245 a b) := rfl
theorem p3725 : (c1245 a b) * TCGen.eval a b TCGen.a = (c1244 a b) := tc_inv a b (p3724 a b)
theorem p3726 : (c1245 a b) * TCGen.eval a b TCGen.b = (c1246 a b) := rfl
theorem p3727 : (c1246 a b) * TCGen.eval a b TCGen.B = (c1245 a b) := tc_inv a b (p3726 a b)
theorem p3728 : (c1246 a b) * TCGen.eval a b TCGen.a = (c1247 a b) := rfl
theorem p3729 : (c1247 a b) * TCGen.eval a b TCGen.A = (c1246 a b) := tc_inv a b (p3728 a b)
theorem p3730 : (c1247 a b) * TCGen.eval a b TCGen.b = (c400 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p167 a b)) (p169 a b)) (p3685 a b)) (p3720 a b)) (p3722 a b)) (p3724 a b)) (p3726 a b)) (p3728 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p41 a b)) (p4 a b)) (p123 a b)) (p484 a b)) (p720 a b)) (p1030 a b)) rfl
theorem p3731 : (c400 a b) * TCGen.eval a b TCGen.B = (c1247 a b) := tc_inv a b (p3730 a b)
theorem p3732 : (c955 a b) * TCGen.eval a b TCGen.b = (c1248 a b) := rfl
theorem p3733 : (c1248 a b) * TCGen.eval a b TCGen.B = (c955 a b) := tc_inv a b (p3732 a b)
theorem p3734 : (c1248 a b) * TCGen.eval a b TCGen.A = (c1249 a b) := rfl
theorem p3735 : (c1249 a b) * TCGen.eval a b TCGen.a = (c1248 a b) := tc_inv a b (p3734 a b)
theorem p3736 : (c1249 a b) * TCGen.eval a b TCGen.B = (c1250 a b) := rfl
theorem p3737 : (c1250 a b) * TCGen.eval a b TCGen.b = (c1249 a b) := tc_inv a b (p3736 a b)
theorem p3738 : (c1250 a b) * TCGen.eval a b TCGen.a = (c1251 a b) := rfl
theorem p3740 : (c1251 a b) * TCGen.eval a b TCGen.b = (c1252 a b) := rfl
theorem p3741 : (c1252 a b) * TCGen.eval a b TCGen.B = (c1251 a b) := tc_inv a b (p3740 a b)
theorem p3742 : (c1252 a b) * TCGen.eval a b TCGen.A = (c1253 a b) := rfl
theorem p3743 : (c1253 a b) * TCGen.eval a b TCGen.a = (c1252 a b) := tc_inv a b (p3742 a b)
theorem p3744 : (c1253 a b) * TCGen.eval a b TCGen.B = (c1254 a b) := rfl
theorem p3745 : (c1254 a b) * TCGen.eval a b TCGen.b = (c1253 a b) := tc_inv a b (p3744 a b)
theorem p3746 : (c1254 a b) * TCGen.eval a b TCGen.a = (c154 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p167 a b)) (p169 a b)) (p3551 a b)) (p2844 a b)) (p3732 a b)) (p3734 a b)) (p3736 a b)) (p3738 a b)) (p3740 a b)) (p3742 a b)) (p3744 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p187 a b)) (p189 a b)) (p400 a b)) rfl
theorem p3747 : (c154 a b) * TCGen.eval a b TCGen.A = (c1254 a b) := tc_inv a b (p3746 a b)
theorem p3748 : (c203 a b) * TCGen.eval a b TCGen.b = (c1255 a b) := rfl
theorem p3749 : (c1255 a b) * TCGen.eval a b TCGen.B = (c203 a b) := tc_inv a b (p3748 a b)
theorem p3750 : (c1255 a b) * TCGen.eval a b TCGen.b = (c1256 a b) := rfl
theorem p3751 : (c1256 a b) * TCGen.eval a b TCGen.B = (c1255 a b) := tc_inv a b (p3750 a b)
theorem p3752 : (c1256 a b) * TCGen.eval a b TCGen.a = (c1257 a b) := rfl
theorem p3753 : (c1257 a b) * TCGen.eval a b TCGen.A = (c1256 a b) := tc_inv a b (p3752 a b)
theorem p3754 : (c1257 a b) * TCGen.eval a b TCGen.b = (c251 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p42 a b)) (p167 a b)) (p3586 a b)) (p595 a b)) (p526 a b)) (p528 a b)) (p3748 a b)) (p3750 a b)) (p3752 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c17 a b)) (p41 a b)) (p56 a b)) (p383 a b)) (p373 a b)) (p663 a b)) (p661 a b)) rfl
theorem p3755 : (c251 a b) * TCGen.eval a b TCGen.B = (c1257 a b) := tc_inv a b (p3754 a b)
theorem p3756 : (c202 a b) * TCGen.eval a b TCGen.a = (c1258 a b) := rfl
theorem p3757 : (c1258 a b) * TCGen.eval a b TCGen.A = (c202 a b) := tc_inv a b (p3756 a b)
theorem p3758 : (c256 a b) * TCGen.eval a b TCGen.a = (c1259 a b) := rfl
theorem p3759 : (c1259 a b) * TCGen.eval a b TCGen.A = (c256 a b) := tc_inv a b (p3758 a b)
theorem p3761 : (c1195 a b) * TCGen.eval a b TCGen.B = (c1260 a b) := rfl
theorem p3762 : (c1260 a b) * TCGen.eval a b TCGen.b = (c1195 a b) := tc_inv a b (p3761 a b)
theorem p3764 : (c346 a b) * TCGen.eval a b TCGen.b = (c1261 a b) := rfl
theorem p3766 : (c1261 a b) * TCGen.eval a b TCGen.a = (c1262 a b) := rfl
theorem p3767 : (c1262 a b) * TCGen.eval a b TCGen.A = (c1261 a b) := tc_inv a b (p3766 a b)
theorem p3768 : (c1262 a b) * TCGen.eval a b TCGen.a = (c1263 a b) := rfl
theorem p3769 : (c1263 a b) * TCGen.eval a b TCGen.A = (c1262 a b) := tc_inv a b (p3768 a b)
theorem p3770 : (c1263 a b) * TCGen.eval a b TCGen.b = (c1216 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p3518 a b)) (p504 a b)) (p544 a b)) (p3539 a b)) (p3764 a b)) (p3766 a b)) (p3768 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p524 a b)) (p821 a b)) (p3655 a b)) rfl
theorem p3771 : (c1216 a b) * TCGen.eval a b TCGen.B = (c1263 a b) := tc_inv a b (p3770 a b)
theorem p3772 : (c1207 a b) * TCGen.eval a b TCGen.B = (c1264 a b) := rfl
theorem p3773 : (c1264 a b) * TCGen.eval a b TCGen.b = (c1207 a b) := tc_inv a b (p3772 a b)
theorem p3774 : (c1264 a b) * TCGen.eval a b TCGen.a = (c1265 a b) := rfl
theorem p3775 : (c1265 a b) * TCGen.eval a b TCGen.A = (c1264 a b) := tc_inv a b (p3774 a b)
theorem p3776 : (c1265 a b) * TCGen.eval a b TCGen.a = (c1266 a b) := rfl
theorem p3777 : (c1266 a b) * TCGen.eval a b TCGen.A = (c1265 a b) := tc_inv a b (p3776 a b)
theorem p3778 : (c1266 a b) * TCGen.eval a b TCGen.B = (c237 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p3518 a b)) (p562 a b)) (p564 a b)) (p3628 a b)) (p3772 a b)) (p3774 a b)) (p3776 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p167 a b)) (p169 a b)) (p3548 a b)) rfl
theorem p3779 : (c237 a b) * TCGen.eval a b TCGen.b = (c1266 a b) := tc_inv a b (p3778 a b)
theorem p3780 : (c1217 a b) * TCGen.eval a b TCGen.A = (c1267 a b) := rfl
theorem p3781 : (c1267 a b) * TCGen.eval a b TCGen.a = (c1217 a b) := tc_inv a b (p3780 a b)
theorem p3782 : (c1267 a b) * TCGen.eval a b TCGen.a = (c1228 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p46 a b)) (p3536 a b)) (p3537 a b)) (p3660 a b)) (p3780 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p3557 a b)) (p3676 a b)) (p3677 a b)) (p3686 a b)) rfl
theorem p3783 : (c1217 a b) = (c1228 a b) := tc_col a b rfl (p3781 a b) (p3782 a b)
theorem p3784 : (c1228 a b) = (c1217 a b) := tc_sym (p3783 a b)
theorem p3785 : (c1217 a b) = (c1228 a b) := tc_sym (p3784 a b)
theorem p3786 : (c1218 a b) = (c1229 a b) := tc_col a b (p3785 a b) (p3662 a b) (p3688 a b)
theorem p3787 : (c1229 a b) = (c1218 a b) := tc_sym (p3786 a b)
theorem p3788 : (c1217 a b) = (c1228 a b) := tc_sym (p3784 a b)
theorem p3789 : (c1217 a b) * TCGen.eval a b TCGen.b = (c1196 a b) := tc_cong a b (p3788 a b) (p3687 a b) rfl
theorem p3790 : (c1196 a b) * TCGen.eval a b TCGen.B = (c1217 a b) := tc_inv a b (p3789 a b)
theorem p3791 : (c1218 a b) = (c1229 a b) := tc_sym (p3787 a b)
theorem p3792 : (c1219 a b) = (c1230 a b) := tc_col a b (p3791 a b) (p3664 a b) (p3690 a b)
theorem p3793 : (c1230 a b) = (c1219 a b) := tc_sym (p3792 a b)
theorem p3794 : (c1219 a b) = (c1230 a b) := tc_sym (p3793 a b)
theorem p3795 : (c1219 a b) * TCGen.eval a b TCGen.B = (c1231 a b) := tc_cong a b (p3794 a b) (p3692 a b) rfl
theorem p3796 : (c1231 a b) * TCGen.eval a b TCGen.b = (c1219 a b) := tc_inv a b (p3795 a b)
theorem p3797 : (c1218 a b) * TCGen.eval a b TCGen.b = (c1268 a b) := rfl
theorem p3798 : (c1268 a b) * TCGen.eval a b TCGen.B = (c1218 a b) := tc_inv a b (p3797 a b)
theorem p3799 : (c1268 a b) * TCGen.eval a b TCGen.b = (c1269 a b) := rfl
theorem p3800 : (c1269 a b) * TCGen.eval a b TCGen.B = (c1268 a b) := tc_inv a b (p3799 a b)
theorem p3801 : (c1269 a b) * TCGen.eval a b TCGen.a = (c1270 a b) := rfl
theorem p3802 : (c1270 a b) * TCGen.eval a b TCGen.A = (c1269 a b) := tc_inv a b (p3801 a b)
theorem p3803 : (c1270 a b) * TCGen.eval a b TCGen.b = (c1271 a b) := rfl
theorem p3804 : (c1271 a b) * TCGen.eval a b TCGen.B = (c1270 a b) := tc_inv a b (p3803 a b)
theorem p3805 : (c1271 a b) * TCGen.eval a b TCGen.b = (c1201 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p46 a b)) (p3660 a b)) (p3662 a b)) (p3797 a b)) (p3799 a b)) (p3801 a b)) (p3803 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p524 a b)) (p594 a b)) (p3576 a b)) rfl
theorem p3806 : (c1201 a b) * TCGen.eval a b TCGen.B = (c1271 a b) := tc_inv a b (p3805 a b)
theorem p3807 : (c1218 a b) * TCGen.eval a b TCGen.B = (c1272 a b) := rfl
theorem p3808 : (c1272 a b) * TCGen.eval a b TCGen.b = (c1218 a b) := tc_inv a b (p3807 a b)
theorem p3809 : (c1272 a b) * TCGen.eval a b TCGen.B = (c1273 a b) := rfl
theorem p3810 : (c1273 a b) * TCGen.eval a b TCGen.b = (c1272 a b) := tc_inv a b (p3809 a b)
theorem p3811 : (c1273 a b) * TCGen.eval a b TCGen.a = (c1274 a b) := rfl
theorem p3812 : (c1274 a b) * TCGen.eval a b TCGen.A = (c1273 a b) := tc_inv a b (p3811 a b)
theorem p3813 : (c1274 a b) * TCGen.eval a b TCGen.B = (c1275 a b) := rfl
theorem p3814 : (c1275 a b) * TCGen.eval a b TCGen.b = (c1274 a b) := tc_inv a b (p3813 a b)
theorem p3815 : (c1275 a b) * TCGen.eval a b TCGen.B = (c1201 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p3557 a b)) (p3790 a b)) (p3662 a b)) (p3807 a b)) (p3809 a b)) (p3811 a b)) (p3813 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p167 a b)) (p3586 a b)) (p3576 a b)) rfl
theorem p3816 : (c1201 a b) * TCGen.eval a b TCGen.b = (c1275 a b) := tc_inv a b (p3815 a b)
theorem p3817 : (c75 a b) * TCGen.eval a b TCGen.a = (c1276 a b) := rfl
theorem p3818 : (c1276 a b) * TCGen.eval a b TCGen.A = (c75 a b) := tc_inv a b (p3817 a b)
theorem p3819 : (c1276 a b) * TCGen.eval a b TCGen.b = (c1277 a b) := rfl
theorem p3821 : (c1277 a b) * TCGen.eval a b TCGen.a = (c1278 a b) := rfl
theorem p3823 : (c1278 a b) * TCGen.eval a b TCGen.a = (c1279 a b) := rfl
theorem p3825 : (c1279 a b) * TCGen.eval a b TCGen.a = (c1280 a b) := rfl
theorem p3826 : (c1280 a b) * TCGen.eval a b TCGen.A = (c1279 a b) := tc_inv a b (p3825 a b)
theorem p3827 : (c1280 a b) * TCGen.eval a b TCGen.b = (c1281 a b) := rfl
theorem p3828 : (c1281 a b) * TCGen.eval a b TCGen.B = (c1280 a b) := tc_inv a b (p3827 a b)
theorem p3829 : (c1281 a b) * TCGen.eval a b TCGen.a = (c1216 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p3518 a b)) (p166 a b)) (p187 a b)) (p189 a b)) (p191 a b)) (p3817 a b)) (p3819 a b)) (p3821 a b)) (p3823 a b)) (p3825 a b)) (p3827 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p524 a b)) (p821 a b)) (p3655 a b)) rfl
theorem p3830 : (c1216 a b) * TCGen.eval a b TCGen.A = (c1281 a b) := tc_inv a b (p3829 a b)
theorem p3831 : (c211 a b) * TCGen.eval a b TCGen.a = (c1282 a b) := rfl
theorem p3832 : (c1282 a b) * TCGen.eval a b TCGen.A = (c211 a b) := tc_inv a b (p3831 a b)
theorem p3833 : (c1282 a b) * TCGen.eval a b TCGen.b = (c1283 a b) := rfl
theorem p3834 : (c1283 a b) * TCGen.eval a b TCGen.B = (c1282 a b) := tc_inv a b (p3833 a b)
theorem p3835 : (c1283 a b) * TCGen.eval a b TCGen.A = (c1284 a b) := rfl
theorem p3836 : (c1284 a b) * TCGen.eval a b TCGen.a = (c1283 a b) := tc_inv a b (p3835 a b)
theorem p3837 : (c1284 a b) * TCGen.eval a b TCGen.a = (c1224 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p3518 a b)) (p504 a b)) (p491 a b)) (p490 a b)) (p544 a b)) (p546 a b)) (p548 a b)) (p549 a b)) (p3831 a b)) (p3833 a b)) (p3835 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p3557 a b)) (p3676 a b)) rfl
theorem p3838 : (c1283 a b) = (c1224 a b) := tc_col a b rfl (p3836 a b) (p3837 a b)
theorem p3839 : (c1224 a b) = (c1283 a b) := tc_sym (p3838 a b)
theorem p3840 : (c1283 a b) = (c1224 a b) := tc_sym (p3839 a b)
theorem p3841 : (c1224 a b) = (c1283 a b) := tc_sym (p3840 a b)
theorem p3842 : (c1224 a b) * TCGen.eval a b TCGen.A = (c1284 a b) := tc_cong a b (p3841 a b) (p3835 a b) rfl
theorem p3843 : (c1284 a b) * TCGen.eval a b TCGen.a = (c1224 a b) := tc_inv a b (p3842 a b)
theorem p3844 : (c1224 a b) = (c1283 a b) := tc_sym (p3840 a b)
theorem p3845 : (c1224 a b) * TCGen.eval a b TCGen.B = (c1282 a b) := tc_cong a b (p3844 a b) (p3834 a b) rfl
theorem p3846 : (c1282 a b) * TCGen.eval a b TCGen.b = (c1224 a b) := tc_inv a b (p3845 a b)
theorem p3847 : (c328 a b) * TCGen.eval a b TCGen.a = (c1285 a b) := rfl
theorem p3849 : (c1285 a b) * TCGen.eval a b TCGen.a = (c1286 a b) := rfl
theorem p3850 : (c1286 a b) * TCGen.eval a b TCGen.A = (c1285 a b) := tc_inv a b (p3849 a b)
theorem p3851 : (c1286 a b) * TCGen.eval a b TCGen.b = (c1287 a b) := rfl
theorem p3852 : (c1287 a b) * TCGen.eval a b TCGen.B = (c1286 a b) := tc_inv a b (p3851 a b)
theorem p3853 : (c1287 a b) * TCGen.eval a b TCGen.b = (c1288 a b) := rfl
theorem p3854 : (c1288 a b) * TCGen.eval a b TCGen.B = (c1287 a b) := tc_inv a b (p3853 a b)
theorem p3855 : (c1288 a b) * TCGen.eval a b TCGen.a = (c1289 a b) := rfl
theorem p3856 : (c1289 a b) * TCGen.eval a b TCGen.A = (c1288 a b) := tc_inv a b (p3855 a b)
theorem p3857 : (c1289 a b) * TCGen.eval a b TCGen.a = (c1290 a b) := rfl
theorem p3858 : (c1290 a b) * TCGen.eval a b TCGen.A = (c1289 a b) := tc_inv a b (p3857 a b)
theorem p3859 : (c1290 a b) * TCGen.eval a b TCGen.b = (c1291 a b) := rfl
theorem p3860 : (c1291 a b) * TCGen.eval a b TCGen.B = (c1290 a b) := tc_inv a b (p3859 a b)
theorem p3861 : (c1291 a b) * TCGen.eval a b TCGen.b = (c1292 a b) := rfl
theorem p3862 : (c1292 a b) * TCGen.eval a b TCGen.B = (c1291 a b) := tc_inv a b (p3861 a b)
theorem p3863 : (c1292 a b) * TCGen.eval a b TCGen.a = (c1201 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p3518 a b)) (p504 a b)) (p858 a b)) (p3847 a b)) (p3849 a b)) (p3851 a b)) (p3853 a b)) (p3855 a b)) (p3857 a b)) (p3859 a b)) (p3861 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p524 a b)) (p594 a b)) (p3576 a b)) rfl
theorem p3864 : (c1201 a b) * TCGen.eval a b TCGen.A = (c1292 a b) := tc_inv a b (p3863 a b)
theorem p3865 : (c219 a b) * TCGen.eval a b TCGen.B = (c1293 a b) := rfl
theorem p3866 : (c1293 a b) * TCGen.eval a b TCGen.b = (c219 a b) := tc_inv a b (p3865 a b)
theorem p3867 : (c1293 a b) * TCGen.eval a b TCGen.A = (c1294 a b) := rfl
theorem p3868 : (c1294 a b) * TCGen.eval a b TCGen.a = (c1293 a b) := tc_inv a b (p3867 a b)
theorem p3869 : (c1294 a b) * TCGen.eval a b TCGen.a = (c787 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p3518 a b)) (p562 a b)) (p785 a b)) (p784 a b)) (p564 a b)) (p3865 a b)) (p3867 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p46 a b)) (p3536 a b)) (p1532 a b)) (p1531 a b)) (p2313 a b)) (p2315 a b)) rfl
theorem p3870 : (c1293 a b) = (c787 a b) := tc_col a b rfl (p3868 a b) (p3869 a b)
theorem p3871 : (c787 a b) = (c1293 a b) := tc_sym (p3870 a b)
theorem p3872 : (c1293 a b) = (c787 a b) := tc_sym (p3871 a b)
theorem p3873 : (c787 a b) = (c1293 a b) := tc_sym (p3872 a b)
theorem p3874 : (c787 a b) * TCGen.eval a b TCGen.A = (c1294 a b) := tc_cong a b (p3873 a b) (p3867 a b) rfl
theorem p3875 : (c1294 a b) * TCGen.eval a b TCGen.a = (c787 a b) := tc_inv a b (p3874 a b)
theorem p3876 : (c787 a b) = (c1293 a b) := tc_sym (p3872 a b)
theorem p3877 : (c787 a b) * TCGen.eval a b TCGen.b = (c219 a b) := tc_cong a b (p3876 a b) (p3866 a b) rfl
theorem p3878 : (c219 a b) * TCGen.eval a b TCGen.B = (c787 a b) := tc_inv a b (p3877 a b)
theorem p3879 : (c318 a b) * TCGen.eval a b TCGen.a = (c1295 a b) := rfl
theorem p3880 : (c1295 a b) * TCGen.eval a b TCGen.A = (c318 a b) := tc_inv a b (p3879 a b)
theorem p3881 : (c1295 a b) * TCGen.eval a b TCGen.a = (c1296 a b) := rfl
theorem p3883 : (c1296 a b) * TCGen.eval a b TCGen.B = (c1297 a b) := rfl
theorem p3885 : (c1297 a b) * TCGen.eval a b TCGen.B = (c1298 a b) := rfl
theorem p3886 : (c1298 a b) * TCGen.eval a b TCGen.b = (c1297 a b) := tc_inv a b (p3885 a b)
theorem p3887 : (c1298 a b) * TCGen.eval a b TCGen.a = (c1299 a b) := rfl
theorem p3889 : (c1299 a b) * TCGen.eval a b TCGen.a = (c1300 a b) := rfl
theorem p3891 : (c1300 a b) * TCGen.eval a b TCGen.B = (c1301 a b) := rfl
theorem p3892 : (c1301 a b) * TCGen.eval a b TCGen.b = (c1300 a b) := tc_inv a b (p3891 a b)
theorem p3893 : (c1301 a b) * TCGen.eval a b TCGen.B = (c1292 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p3518 a b)) (p562 a b)) (p833 a b)) (p3879 a b)) (p3881 a b)) (p3883 a b)) (p3885 a b)) (p3887 a b)) (p3889 a b)) (p3891 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p167 a b)) (p3586 a b)) (p3576 a b)) (p3864 a b)) rfl
theorem p3894 : (c1292 a b) * TCGen.eval a b TCGen.b = (c1301 a b) := tc_inv a b (p3893 a b)
theorem p3895 : (c870 a b) * TCGen.eval a b TCGen.b = (c1302 a b) := rfl
theorem p3896 : (c1302 a b) * TCGen.eval a b TCGen.B = (c870 a b) := tc_inv a b (p3895 a b)
theorem p3897 : (c1302 a b) * TCGen.eval a b TCGen.a = (c1303 a b) := rfl
theorem p3898 : (c1303 a b) * TCGen.eval a b TCGen.A = (c1302 a b) := tc_inv a b (p3897 a b)
theorem p3899 : (c1303 a b) * TCGen.eval a b TCGen.B = (c1304 a b) := rfl
theorem p3900 : (c1304 a b) * TCGen.eval a b TCGen.b = (c1303 a b) := tc_inv a b (p3899 a b)
theorem p3901 : (c1304 a b) * TCGen.eval a b TCGen.a = (c1305 a b) := rfl
theorem p3902 : (c1305 a b) * TCGen.eval a b TCGen.A = (c1304 a b) := tc_inv a b (p3901 a b)
theorem p3903 : (c1305 a b) * TCGen.eval a b TCGen.b = (c1306 a b) := rfl
theorem p3904 : (c1306 a b) * TCGen.eval a b TCGen.B = (c1305 a b) := tc_inv a b (p3903 a b)
theorem p3905 : (c1306 a b) * TCGen.eval a b TCGen.a = (c1307 a b) := rfl
theorem p3906 : (c1307 a b) * TCGen.eval a b TCGen.A = (c1306 a b) := tc_inv a b (p3905 a b)
theorem p3907 : (c1307 a b) * TCGen.eval a b TCGen.B = (c1308 a b) := rfl
theorem p3908 : (c1308 a b) * TCGen.eval a b TCGen.b = (c1307 a b) := tc_inv a b (p3907 a b)
theorem p3909 : (c1308 a b) * TCGen.eval a b TCGen.a = (c954 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p46 a b)) (p48 a b)) (p3545 a b)) (p2546 a b)) (p3895 a b)) (p3897 a b)) (p3899 a b)) (p3901 a b)) (p3903 a b)) (p3905 a b)) (p3907 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p167 a b)) (p169 a b)) (p3551 a b)) rfl
theorem p3910 : (c954 a b) * TCGen.eval a b TCGen.A = (c1308 a b) := tc_inv a b (p3909 a b)
theorem p3911 : (c786 a b) * TCGen.eval a b TCGen.a = (c1309 a b) := rfl
theorem p3912 : (c1309 a b) * TCGen.eval a b TCGen.A = (c786 a b) := tc_inv a b (p3911 a b)
theorem p3913 : (c1309 a b) * TCGen.eval a b TCGen.b = (c1310 a b) := rfl
theorem p3914 : (c1310 a b) * TCGen.eval a b TCGen.B = (c1309 a b) := tc_inv a b (p3913 a b)
theorem p3915 : (c1310 a b) * TCGen.eval a b TCGen.A = (c1311 a b) := rfl
theorem p3916 : (c1311 a b) * TCGen.eval a b TCGen.a = (c1310 a b) := tc_inv a b (p3915 a b)
theorem p3917 : (c1311 a b) * TCGen.eval a b TCGen.b = (c1312 a b) := rfl
theorem p3918 : (c1312 a b) * TCGen.eval a b TCGen.B = (c1311 a b) := tc_inv a b (p3917 a b)
theorem p3919 : (c1312 a b) * TCGen.eval a b TCGen.a = (c1313 a b) := rfl
theorem p3920 : (c1313 a b) * TCGen.eval a b TCGen.A = (c1312 a b) := tc_inv a b (p3919 a b)
theorem p3921 : (c1313 a b) * TCGen.eval a b TCGen.b = (c1314 a b) := rfl
theorem p3922 : (c1314 a b) * TCGen.eval a b TCGen.B = (c1313 a b) := tc_inv a b (p3921 a b)
theorem p3923 : (c1314 a b) * TCGen.eval a b TCGen.A = (c1315 a b) := rfl
theorem p3924 : (c1315 a b) * TCGen.eval a b TCGen.a = (c1314 a b) := tc_inv a b (p3923 a b)
theorem p3925 : (c1315 a b) * TCGen.eval a b TCGen.b = (c1316 a b) := rfl
theorem p3926 : (c1316 a b) * TCGen.eval a b TCGen.B = (c1315 a b) := tc_inv a b (p3925 a b)
theorem p3927 : (c1316 a b) * TCGen.eval a b TCGen.a = (c1195 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p46 a b)) (p3536 a b)) (p2313 a b)) (p3911 a b)) (p3913 a b)) (p3915 a b)) (p3917 a b)) (p3919 a b)) (p3921 a b)) (p3923 a b)) (p3925 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p524 a b)) (p526 a b)) (p3553 a b)) rfl
theorem p3928 : (c1195 a b) * TCGen.eval a b TCGen.A = (c1316 a b) := tc_inv a b (p3927 a b)
theorem p3929 : (c560 a b) * TCGen.eval a b TCGen.b = (c1317 a b) := rfl
theorem p3930 : (c1317 a b) * TCGen.eval a b TCGen.B = (c560 a b) := tc_inv a b (p3929 a b)
theorem p3931 : (c1317 a b) * TCGen.eval a b TCGen.A = (c1318 a b) := rfl
theorem p3932 : (c1318 a b) * TCGen.eval a b TCGen.a = (c1317 a b) := tc_inv a b (p3931 a b)
theorem p3933 : (c1318 a b) * TCGen.eval a b TCGen.B = (c1319 a b) := rfl
theorem p3934 : (c1319 a b) * TCGen.eval a b TCGen.b = (c1318 a b) := tc_inv a b (p3933 a b)
theorem p3935 : (c1319 a b) * TCGen.eval a b TCGen.a = (c1320 a b) := rfl
theorem p3937 : (c1320 a b) * TCGen.eval a b TCGen.b = (c1321 a b) := rfl
theorem p3938 : (c1321 a b) * TCGen.eval a b TCGen.B = (c1320 a b) := tc_inv a b (p3937 a b)
theorem p3939 : (c1321 a b) * TCGen.eval a b TCGen.A = (c599 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p46 a b)) (p3536 a b)) (p1631 a b)) (p1635 a b)) (p3929 a b)) (p3931 a b)) (p3933 a b)) (p3935 a b)) (p3937 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p167 a b)) (p171 a b)) (p3601 a b)) (p3607 a b)) (p3609 a b)) rfl
theorem p3940 : (c599 a b) * TCGen.eval a b TCGen.a = (c1321 a b) := tc_inv a b (p3939 a b)
theorem p3941 : (c1197 a b) * TCGen.eval a b TCGen.b = (c1322 a b) := rfl
theorem p3942 : (c1322 a b) * TCGen.eval a b TCGen.B = (c1197 a b) := tc_inv a b (p3941 a b)
theorem p3943 : (c1322 a b) * TCGen.eval a b TCGen.b = (c1323 a b) := rfl
theorem p3944 : (c1323 a b) * TCGen.eval a b TCGen.B = (c1322 a b) := tc_inv a b (p3943 a b)
theorem p3945 : (c1323 a b) * TCGen.eval a b TCGen.b = (c1324 a b) := rfl
theorem p3946 : (c1324 a b) * TCGen.eval a b TCGen.B = (c1323 a b) := tc_inv a b (p3945 a b)
theorem p3947 : (c1324 a b) * TCGen.eval a b TCGen.a = (c1325 a b) := rfl
theorem p3948 : (c1325 a b) * TCGen.eval a b TCGen.A = (c1324 a b) := tc_inv a b (p3947 a b)
theorem p3949 : (c1325 a b) * TCGen.eval a b TCGen.b = (c1326 a b) := rfl
theorem p3950 : (c1326 a b) * TCGen.eval a b TCGen.B = (c1325 a b) := tc_inv a b (p3949 a b)
theorem p3951 : (c1326 a b) * TCGen.eval a b TCGen.b = (c954 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p46 a b)) (p3660 a b)) (p3789 a b)) (p3559 a b)) (p3941 a b)) (p3943 a b)) (p3945 a b)) (p3947 a b)) (p3949 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p524 a b)) (p594 a b)) (p3587 a b)) (p169 a b)) (p3551 a b)) rfl
theorem p3952 : (c954 a b) * TCGen.eval a b TCGen.B = (c1326 a b) := tc_inv a b (p3951 a b)
theorem p3953 : (c869 a b) * TCGen.eval a b TCGen.B = (c1327 a b) := rfl
theorem p3954 : (c1327 a b) * TCGen.eval a b TCGen.b = (c869 a b) := tc_inv a b (p3953 a b)
theorem p3955 : (c1327 a b) * TCGen.eval a b TCGen.B = (c1328 a b) := rfl
theorem p3956 : (c1328 a b) * TCGen.eval a b TCGen.b = (c1327 a b) := tc_inv a b (p3955 a b)
theorem p3957 : (c1328 a b) * TCGen.eval a b TCGen.a = (c1329 a b) := rfl
theorem p3959 : (c1329 a b) * TCGen.eval a b TCGen.B = (c1330 a b) := rfl
theorem p3961 : (c1330 a b) * TCGen.eval a b TCGen.B = (c312 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p44 a b)) (p3557 a b)) (p3790 a b)) (p3661 a b)) (p48 a b)) (p3545 a b)) (p3953 a b)) (p3955 a b)) (p3957 a b)) (p3959 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c18 a b)) (p167 a b)) (p3586 a b)) (p595 a b)) (p821 a b)) (p819 a b)) rfl
theorem p3962 : (c312 a b) * TCGen.eval a b TCGen.b = (c1330 a b) := tc_inv a b (p3961 a b)
theorem p3963 : (c1214 a b) * TCGen.eval a b TCGen.a = (c1331 a b) := rfl
theorem p3964 : (c1331 a b) * TCGen.eval a b TCGen.A = (c1214 a b) := tc_inv a b (p3963 a b)
theorem p3966 : (c1225 a b) * TCGen.eval a b TCGen.B = (c1332 a b) := rfl
theorem p3967 : (c1332 a b) * TCGen.eval a b TCGen.b = (c1225 a b) := tc_inv a b (p3966 a b)
theorem p3969 : (c1214 a b) * TCGen.eval a b TCGen.B = (c1333 a b) := rfl
theorem p3970 : (c1333 a b) * TCGen.eval a b TCGen.b = (c1214 a b) := tc_inv a b (p3969 a b)
theorem p3972 : (c841 a b) * TCGen.eval a b TCGen.b = (c1334 a b) := rfl
theorem p3973 : (c1334 a b) * TCGen.eval a b TCGen.B = (c841 a b) := tc_inv a b (p3972 a b)
theorem p3975 : (c1227 a b) * TCGen.eval a b TCGen.b = (c1335 a b) := rfl
theorem p3976 : (c1335 a b) * TCGen.eval a b TCGen.B = (c1227 a b) := tc_inv a b (p3975 a b)
theorem p3978 : (c76 a b) * TCGen.eval a b TCGen.a = (c1336 a b) := rfl
theorem p3979 : (c1336 a b) * TCGen.eval a b TCGen.A = (c76 a b) := tc_inv a b (p3978 a b)
theorem p3980 : (c1336 a b) * TCGen.eval a b TCGen.a = (c1337 a b) := rfl
theorem p3981 : (c1337 a b) * TCGen.eval a b TCGen.A = (c1336 a b) := tc_inv a b (p3980 a b)
theorem p3982 : (c1337 a b) * TCGen.eval a b TCGen.b = (c1284 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3518 a b)) (p166 a b)) (p187 a b)) (p189 a b)) (p191 a b)) (p193 a b)) (p3978 a b)) (p3980 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3557 a b)) (p3676 a b)) (p3842 a b)) rfl
theorem p3983 : (c1284 a b) * TCGen.eval a b TCGen.B = (c1337 a b) := tc_inv a b (p3982 a b)
theorem p3984 : (c328 a b) * TCGen.eval a b TCGen.A = (c1338 a b) := rfl
theorem p3985 : (c1338 a b) * TCGen.eval a b TCGen.a = (c328 a b) := tc_inv a b (p3984 a b)
theorem p3986 : (c1338 a b) * TCGen.eval a b TCGen.a = (c318 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3518 a b)) (p504 a b)) (p491 a b)) (p490 a b)) (p858 a b)) (p3984 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3518 a b)) (p562 a b)) (p785 a b)) (p784 a b)) (p833 a b)) rfl
theorem p3987 : (c328 a b) = (c318 a b) := tc_col a b rfl (p3985 a b) (p3986 a b)
theorem p3988 : (c318 a b) = (c328 a b) := tc_sym (p3987 a b)
theorem p3989 : (c328 a b) = (c318 a b) := tc_sym (p3988 a b)
theorem p3990 : (c318 a b) = (c328 a b) := tc_sym (p3989 a b)
theorem p3991 : (c1295 a b) = (c1285 a b) := tc_col a b (p3990 a b) (p3879 a b) (p3847 a b)
theorem p3992 : (c1285 a b) = (c1295 a b) := tc_sym (p3991 a b)
theorem p3993 : (c1295 a b) = (c1285 a b) := tc_sym (p3992 a b)
theorem p3994 : (c318 a b) = (c328 a b) := tc_sym (p3989 a b)
theorem p3995 : (c318 a b) * TCGen.eval a b TCGen.A = (c1338 a b) := tc_cong a b (p3994 a b) (p3984 a b) rfl
theorem p3996 : (c1338 a b) * TCGen.eval a b TCGen.a = (c318 a b) := tc_inv a b (p3995 a b)
theorem p3997 : (c318 a b) = (c328 a b) := tc_sym (p3989 a b)
theorem p3998 : (c317 a b) = (c190 a b) := tc_col a b (p3997 a b) (p831 a b) (p859 a b)
theorem p3999 : (c190 a b) = (c317 a b) := tc_sym (p3998 a b)
theorem p4000 : (c317 a b) = (c190 a b) := tc_sym (p3999 a b)
theorem p4001 : (c1285 a b) = (c1295 a b) := tc_sym (p3993 a b)
theorem p4002 : (c1286 a b) = (c1296 a b) := tc_col a b (p4001 a b) (p3849 a b) (p3881 a b)
theorem p4003 : (c1296 a b) = (c1286 a b) := tc_sym (p4002 a b)
theorem p4004 : (c1285 a b) = (c1295 a b) := tc_sym (p3993 a b)
theorem p4005 : (c1285 a b) * TCGen.eval a b TCGen.A = (c318 a b) := tc_cong a b (p4004 a b) (p3880 a b) rfl
theorem p4006 : (c318 a b) * TCGen.eval a b TCGen.a = (c1285 a b) := tc_inv a b (p4005 a b)
theorem p4007 : (c190 a b) = (c317 a b) := tc_sym (p4000 a b)
theorem p4008 : (c188 a b) = (c316 a b) := tc_col a b (p4007 a b) (p491 a b) (p829 a b)
theorem p4009 : (c316 a b) = (c188 a b) := tc_sym (p4008 a b)
theorem p4010 : (c190 a b) = (c317 a b) := tc_sym (p4000 a b)
theorem p4011 : (c190 a b) * TCGen.eval a b TCGen.b = (c318 a b) := tc_cong a b (p4010 a b) (p830 a b) rfl
theorem p4012 : (c318 a b) * TCGen.eval a b TCGen.B = (c190 a b) := tc_inv a b (p4011 a b)
theorem p4013 : (c1286 a b) = (c1296 a b) := tc_sym (p4003 a b)
theorem p4014 : (c1286 a b) * TCGen.eval a b TCGen.B = (c1297 a b) := tc_cong a b (p4013 a b) (p3883 a b) rfl
theorem p4015 : (c1297 a b) * TCGen.eval a b TCGen.b = (c1286 a b) := tc_inv a b (p4014 a b)
theorem p4016 : (c188 a b) = (c316 a b) := tc_sym (p4009 a b)
theorem p4017 : (c325 a b) = (c315 a b) := tc_col a b (p4016 a b) (p849 a b) (p827 a b)
theorem p4018 : (c315 a b) = (c325 a b) := tc_sym (p4017 a b)
theorem p4019 : (c325 a b) = (c315 a b) := tc_sym (p4018 a b)
theorem p4020 : (c315 a b) = (c325 a b) := tc_sym (p4019 a b)
theorem p4021 : (c315 a b) * TCGen.eval a b TCGen.b = (c188 a b) := tc_cong a b (p4020 a b) (p850 a b) rfl
theorem p4022 : (c188 a b) * TCGen.eval a b TCGen.B = (c315 a b) := tc_inv a b (p4021 a b)
theorem p4023 : (c1285 a b) * TCGen.eval a b TCGen.b = (c1339 a b) := rfl
theorem p4024 : (c1339 a b) * TCGen.eval a b TCGen.B = (c1285 a b) := tc_inv a b (p4023 a b)
theorem p4025 : (c1339 a b) * TCGen.eval a b TCGen.b = (c1340 a b) := rfl
theorem p4026 : (c1340 a b) * TCGen.eval a b TCGen.B = (c1339 a b) := tc_inv a b (p4025 a b)
theorem p4027 : (c1340 a b) * TCGen.eval a b TCGen.a = (c1341 a b) := rfl
theorem p4028 : (c1341 a b) * TCGen.eval a b TCGen.A = (c1340 a b) := tc_inv a b (p4027 a b)
theorem p4029 : (c1341 a b) * TCGen.eval a b TCGen.b = (c1342 a b) := rfl
theorem p4030 : (c1342 a b) * TCGen.eval a b TCGen.B = (c1341 a b) := tc_inv a b (p4029 a b)
theorem p4031 : (c1342 a b) * TCGen.eval a b TCGen.b = (c1267 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3518 a b)) (p504 a b)) (p4011 a b)) (p4006 a b)) (p4023 a b)) (p4025 a b)) (p4027 a b)) (p4029 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3557 a b)) (p3790 a b)) (p3780 a b)) rfl
theorem p4032 : (c1267 a b) * TCGen.eval a b TCGen.B = (c1342 a b) := tc_inv a b (p4031 a b)
theorem p4033 : (c1285 a b) * TCGen.eval a b TCGen.B = (c1343 a b) := rfl
theorem p4034 : (c1343 a b) * TCGen.eval a b TCGen.b = (c1285 a b) := tc_inv a b (p4033 a b)
theorem p4035 : (c1343 a b) * TCGen.eval a b TCGen.B = (c1344 a b) := rfl
theorem p4036 : (c1344 a b) * TCGen.eval a b TCGen.b = (c1343 a b) := tc_inv a b (p4035 a b)
theorem p4037 : (c1344 a b) * TCGen.eval a b TCGen.a = (c1345 a b) := rfl
theorem p4039 : (c1345 a b) * TCGen.eval a b TCGen.B = (c1346 a b) := rfl
theorem p4041 : (c1346 a b) * TCGen.eval a b TCGen.B = (c1267 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3518 a b)) (p562 a b)) (p833 a b)) (p4006 a b)) (p4033 a b)) (p4035 a b)) (p4037 a b)) (p4039 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p46 a b)) (p3660 a b)) (p3780 a b)) rfl
theorem p4042 : (c1267 a b) * TCGen.eval a b TCGen.b = (c1346 a b) := tc_inv a b (p4041 a b)
theorem p4043 : (c1243 a b) * TCGen.eval a b TCGen.a = (c1347 a b) := rfl
theorem p4044 : (c1347 a b) * TCGen.eval a b TCGen.A = (c1243 a b) := tc_inv a b (p4043 a b)
theorem p4045 : (c1347 a b) * TCGen.eval a b TCGen.a = (c1348 a b) := rfl
theorem p4046 : (c1348 a b) * TCGen.eval a b TCGen.A = (c1347 a b) := tc_inv a b (p4045 a b)
theorem p4047 : (c1348 a b) * TCGen.eval a b TCGen.b = (c1349 a b) := rfl
theorem p4048 : (c1349 a b) * TCGen.eval a b TCGen.B = (c1348 a b) := tc_inv a b (p4047 a b)
theorem p4049 : (c1349 a b) * TCGen.eval a b TCGen.a = (c1284 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3518 a b)) (p166 a b)) (p42 a b)) (p167 a b)) (p171 a b)) (p606 a b)) (p3549 a b)) (p3685 a b)) (p3720 a b)) (p4043 a b)) (p4045 a b)) (p4047 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3557 a b)) (p3676 a b)) (p3842 a b)) rfl
theorem p4050 : (c1284 a b) * TCGen.eval a b TCGen.A = (c1349 a b) := tc_inv a b (p4049 a b)
theorem p4051 : (c1258 a b) * TCGen.eval a b TCGen.a = (c1350 a b) := rfl
theorem p4052 : (c1350 a b) * TCGen.eval a b TCGen.A = (c1258 a b) := tc_inv a b (p4051 a b)
theorem p4053 : (c1350 a b) * TCGen.eval a b TCGen.B = (c1351 a b) := rfl
theorem p4055 : (c1351 a b) * TCGen.eval a b TCGen.a = (c1352 a b) := rfl
theorem p4057 : (c1352 a b) * TCGen.eval a b TCGen.a = (c840 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3518 a b)) (p166 a b)) (p42 a b)) (p524 a b)) (p526 a b)) (p3756 a b)) (p4051 a b)) (p4053 a b)) (p4055 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p46 a b)) (p3536 a b)) (p1532 a b)) (p51 a b)) (p2473 a b)) (p2471 a b)) rfl
theorem p4058 : (c840 a b) * TCGen.eval a b TCGen.A = (c1352 a b) := tc_inv a b (p4057 a b)
theorem p4059 : (c150 a b) * TCGen.eval a b TCGen.A = (c1353 a b) := rfl
theorem p4060 : (c1353 a b) * TCGen.eval a b TCGen.a = (c150 a b) := tc_inv a b (p4059 a b)
theorem p4061 : (c150 a b) * TCGen.eval a b TCGen.a = (c1354 a b) := rfl
theorem p4062 : (c1354 a b) * TCGen.eval a b TCGen.A = (c150 a b) := tc_inv a b (p4061 a b)
theorem p4063 : (c1354 a b) * TCGen.eval a b TCGen.b = (c1355 a b) := rfl
theorem p4064 : (c1355 a b) * TCGen.eval a b TCGen.B = (c1354 a b) := tc_inv a b (p4063 a b)
theorem p4065 : (c1355 a b) * TCGen.eval a b TCGen.A = (c1356 a b) := rfl
theorem p4066 : (c1356 a b) * TCGen.eval a b TCGen.a = (c1355 a b) := tc_inv a b (p4065 a b)
theorem p4067 : (c1356 a b) * TCGen.eval a b TCGen.a = (c297 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3518 a b)) (p166 a b)) (p187 a b)) (p373 a b)) (p374 a b)) (p189 a b)) (p390 a b)) (p4059 a b)) (p4060 a b)) (p4061 a b)) (p4063 a b)) (p4065 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3518 a b)) (p562 a b)) (p785 a b)) rfl
theorem p4068 : (c1355 a b) = (c297 a b) := tc_col a b rfl (p4066 a b) (p4067 a b)
theorem p4069 : (c297 a b) = (c1355 a b) := tc_sym (p4068 a b)
theorem p4070 : (c1355 a b) = (c297 a b) := tc_sym (p4069 a b)
theorem p4071 : (c297 a b) = (c1355 a b) := tc_sym (p4070 a b)
theorem p4072 : (c297 a b) * TCGen.eval a b TCGen.A = (c1356 a b) := tc_cong a b (p4071 a b) (p4065 a b) rfl
theorem p4073 : (c1356 a b) * TCGen.eval a b TCGen.a = (c297 a b) := tc_inv a b (p4072 a b)
theorem p4074 : (c297 a b) = (c1355 a b) := tc_sym (p4070 a b)
theorem p4075 : (c297 a b) * TCGen.eval a b TCGen.B = (c1354 a b) := tc_cong a b (p4074 a b) (p4064 a b) rfl
theorem p4076 : (c1354 a b) * TCGen.eval a b TCGen.b = (c297 a b) := tc_inv a b (p4075 a b)
theorem p4077 : (c26 a b) * TCGen.eval a b TCGen.b = (c1357 a b) := rfl
theorem p4078 : (c1357 a b) * TCGen.eval a b TCGen.B = (c26 a b) := tc_inv a b (p4077 a b)
theorem p4079 : (c1357 a b) * TCGen.eval a b TCGen.b = (c1358 a b) := rfl
theorem p4081 : (c1358 a b) * TCGen.eval a b TCGen.a = (c1359 a b) := rfl
theorem p4083 : (c1359 a b) * TCGen.eval a b TCGen.a = (c1360 a b) := rfl
theorem p4084 : (c1360 a b) * TCGen.eval a b TCGen.A = (c1359 a b) := tc_inv a b (p4083 a b)
theorem p4085 : (c1360 a b) * TCGen.eval a b TCGen.b = (c1361 a b) := rfl
theorem p4087 : (c1361 a b) * TCGen.eval a b TCGen.b = (c1362 a b) := rfl
theorem p4089 : (c1362 a b) * TCGen.eval a b TCGen.a = (c1267 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3518 a b)) (p166 a b)) (p187 a b)) (p382 a b)) (p58 a b)) (p60 a b)) (p4077 a b)) (p4079 a b)) (p4081 a b)) (p4083 a b)) (p4085 a b)) (p4087 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3557 a b)) (p3790 a b)) (p3780 a b)) rfl
theorem p4090 : (c1267 a b) * TCGen.eval a b TCGen.A = (c1362 a b) := tc_inv a b (p4089 a b)
theorem p4091 : (c27 a b) * TCGen.eval a b TCGen.B = (c1363 a b) := rfl
theorem p4092 : (c1363 a b) * TCGen.eval a b TCGen.b = (c27 a b) := tc_inv a b (p4091 a b)
theorem p4093 : (c1363 a b) * TCGen.eval a b TCGen.a = (c1364 a b) := rfl
theorem p4095 : (c1364 a b) * TCGen.eval a b TCGen.a = (c1365 a b) := rfl
theorem p4097 : (c1365 a b) * TCGen.eval a b TCGen.B = (c1366 a b) := rfl
theorem p4099 : (c1366 a b) * TCGen.eval a b TCGen.B = (c1362 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3518 a b)) (p166 a b)) (p41 a b)) (p56 a b)) (p58 a b)) (p60 a b)) (p62 a b)) (p4091 a b)) (p4093 a b)) (p4095 a b)) (p4097 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p46 a b)) (p3660 a b)) (p3780 a b)) (p4090 a b)) rfl
theorem p4100 : (c1362 a b) * TCGen.eval a b TCGen.b = (c1366 a b) := tc_inv a b (p4099 a b)
theorem p4101 : (c210 a b) * TCGen.eval a b TCGen.B = (c1367 a b) := rfl
theorem p4102 : (c1367 a b) * TCGen.eval a b TCGen.b = (c210 a b) := tc_inv a b (p4101 a b)
theorem p4103 : (c1367 a b) * TCGen.eval a b TCGen.a = (c1368 a b) := rfl
theorem p4104 : (c1368 a b) * TCGen.eval a b TCGen.A = (c1367 a b) := tc_inv a b (p4103 a b)
theorem p4105 : (c1368 a b) * TCGen.eval a b TCGen.b = (c1369 a b) := rfl
theorem p4106 : (c1369 a b) * TCGen.eval a b TCGen.B = (c1368 a b) := tc_inv a b (p4105 a b)
theorem p4107 : (c1369 a b) * TCGen.eval a b TCGen.a = (c1370 a b) := rfl
theorem p4108 : (c1370 a b) * TCGen.eval a b TCGen.A = (c1369 a b) := tc_inv a b (p4107 a b)
theorem p4109 : (c1370 a b) * TCGen.eval a b TCGen.B = (c1371 a b) := rfl
theorem p4110 : (c1371 a b) * TCGen.eval a b TCGen.b = (c1370 a b) := tc_inv a b (p4109 a b)
theorem p4111 : (c1371 a b) * TCGen.eval a b TCGen.a = (c1372 a b) := rfl
theorem p4112 : (c1372 a b) * TCGen.eval a b TCGen.A = (c1371 a b) := tc_inv a b (p4111 a b)
theorem p4113 : (c1372 a b) * TCGen.eval a b TCGen.b = (c1373 a b) := rfl
theorem p4114 : (c1373 a b) * TCGen.eval a b TCGen.B = (c1372 a b) := tc_inv a b (p4113 a b)
theorem p4115 : (c1373 a b) * TCGen.eval a b TCGen.a = (c1374 a b) := rfl
theorem p4116 : (c1374 a b) * TCGen.eval a b TCGen.A = (c1373 a b) := tc_inv a b (p4115 a b)
theorem p4117 : (c1374 a b) * TCGen.eval a b TCGen.B = (c559 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3518 a b)) (p504 a b)) (p544 a b)) (p4101 a b)) (p4103 a b)) (p4105 a b)) (p4107 a b)) (p4109 a b)) (p4111 a b)) (p4113 a b)) (p4115 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p46 a b)) (p3536 a b)) (p1631 a b)) (p1633 a b)) rfl
theorem p4118 : (c559 a b) * TCGen.eval a b TCGen.b = (c1374 a b) := tc_inv a b (p4117 a b)
theorem p4119 : (c60 a b) * TCGen.eval a b TCGen.b = (c1375 a b) := rfl
theorem p4120 : (c1375 a b) * TCGen.eval a b TCGen.B = (c60 a b) := tc_inv a b (p4119 a b)
theorem p4121 : (c1375 a b) * TCGen.eval a b TCGen.A = (c1376 a b) := rfl
theorem p4122 : (c1376 a b) * TCGen.eval a b TCGen.a = (c1375 a b) := tc_inv a b (p4121 a b)
theorem p4123 : (c1376 a b) * TCGen.eval a b TCGen.b = (c1377 a b) := rfl
theorem p4124 : (c1377 a b) * TCGen.eval a b TCGen.B = (c1376 a b) := tc_inv a b (p4123 a b)
theorem p4125 : (c1377 a b) * TCGen.eval a b TCGen.a = (c1378 a b) := rfl
theorem p4126 : (c1378 a b) * TCGen.eval a b TCGen.A = (c1377 a b) := tc_inv a b (p4125 a b)
theorem p4127 : (c1378 a b) * TCGen.eval a b TCGen.b = (c1379 a b) := rfl
theorem p4128 : (c1379 a b) * TCGen.eval a b TCGen.B = (c1378 a b) := tc_inv a b (p4127 a b)
theorem p4129 : (c1379 a b) * TCGen.eval a b TCGen.A = (c1380 a b) := rfl
theorem p4130 : (c1380 a b) * TCGen.eval a b TCGen.a = (c1379 a b) := tc_inv a b (p4129 a b)
theorem p4131 : (c1380 a b) * TCGen.eval a b TCGen.b = (c1226 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3518 a b)) (p504 a b)) (p491 a b)) (p487 a b)) (p149 a b)) (p4119 a b)) (p4121 a b)) (p4123 a b)) (p4125 a b)) (p4127 a b)) (p4129 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3557 a b)) (p3559 a b)) (p3678 a b)) (p3680 a b)) rfl
theorem p4132 : (c1226 a b) * TCGen.eval a b TCGen.B = (c1380 a b) := tc_inv a b (p4131 a b)
theorem p4133 : (c315 a b) * TCGen.eval a b TCGen.a = (c1381 a b) := rfl
theorem p4134 : (c1381 a b) * TCGen.eval a b TCGen.A = (c315 a b) := tc_inv a b (p4133 a b)
theorem p4135 : (c1381 a b) * TCGen.eval a b TCGen.b = (c1382 a b) := rfl
theorem p4136 : (c1382 a b) * TCGen.eval a b TCGen.B = (c1381 a b) := tc_inv a b (p4135 a b)
theorem p4137 : (c1382 a b) * TCGen.eval a b TCGen.A = (c1383 a b) := rfl
theorem p4138 : (c1383 a b) * TCGen.eval a b TCGen.a = (c1382 a b) := tc_inv a b (p4137 a b)
theorem p4139 : (c1383 a b) * TCGen.eval a b TCGen.B = (c1384 a b) := rfl
theorem p4141 : (c1384 a b) * TCGen.eval a b TCGen.a = (c1385 a b) := rfl
theorem p4142 : (c1385 a b) * TCGen.eval a b TCGen.A = (c1384 a b) := tc_inv a b (p4141 a b)
theorem p4143 : (c1385 a b) * TCGen.eval a b TCGen.b = (c1386 a b) := rfl
theorem p4144 : (c1386 a b) * TCGen.eval a b TCGen.B = (c1385 a b) := tc_inv a b (p4143 a b)
theorem p4145 : (c1386 a b) * TCGen.eval a b TCGen.A = (c1387 a b) := rfl
theorem p4146 : (c1387 a b) * TCGen.eval a b TCGen.a = (c1386 a b) := tc_inv a b (p4145 a b)
theorem p4147 : (c1387 a b) * TCGen.eval a b TCGen.B = (c1388 a b) := rfl
theorem p4148 : (c1388 a b) * TCGen.eval a b TCGen.b = (c1387 a b) := tc_inv a b (p4147 a b)
theorem p4149 : (c1388 a b) * TCGen.eval a b TCGen.a = (c869 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3518 a b)) (p504 a b)) (p491 a b)) (p4022 a b)) (p4133 a b)) (p4135 a b)) (p4137 a b)) (p4139 a b)) (p4141 a b)) (p4143 a b)) (p4145 a b)) (p4147 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p46 a b)) (p48 a b)) (p3545 a b)) rfl
theorem p4150 : (c869 a b) * TCGen.eval a b TCGen.A = (c1388 a b) := tc_inv a b (p4149 a b)
theorem p4151 : (c220 a b) * TCGen.eval a b TCGen.b = (c1389 a b) := rfl
theorem p4152 : (c1389 a b) * TCGen.eval a b TCGen.B = (c220 a b) := tc_inv a b (p4151 a b)
theorem p4153 : (c1389 a b) * TCGen.eval a b TCGen.b = (c1390 a b) := rfl
theorem p4154 : (c1390 a b) * TCGen.eval a b TCGen.B = (c1389 a b) := tc_inv a b (p4153 a b)
theorem p4155 : (c1390 a b) * TCGen.eval a b TCGen.a = (c1391 a b) := rfl
theorem p4156 : (c1391 a b) * TCGen.eval a b TCGen.A = (c1390 a b) := tc_inv a b (p4155 a b)
theorem p4157 : (c1391 a b) * TCGen.eval a b TCGen.b = (c1392 a b) := rfl
theorem p4158 : (c1392 a b) * TCGen.eval a b TCGen.B = (c1391 a b) := tc_inv a b (p4157 a b)
theorem p4159 : (c1392 a b) * TCGen.eval a b TCGen.b = (c558 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3518 a b)) (p504 a b)) (p4011 a b)) (p832 a b)) (p564 a b)) (p566 a b)) (p4151 a b)) (p4153 a b)) (p4155 a b)) (p4157 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3557 a b)) (p3790 a b)) (p3661 a b)) (p3536 a b)) (p1631 a b)) rfl
theorem p4160 : (c558 a b) * TCGen.eval a b TCGen.B = (c1392 a b) := tc_inv a b (p4159 a b)
theorem p4161 : (c1367 a b) * TCGen.eval a b TCGen.B = (c1393 a b) := rfl
theorem p4162 : (c1393 a b) * TCGen.eval a b TCGen.b = (c1367 a b) := tc_inv a b (p4161 a b)
theorem p4163 : (c1393 a b) * TCGen.eval a b TCGen.B = (c1394 a b) := rfl
theorem p4164 : (c1394 a b) * TCGen.eval a b TCGen.b = (c1393 a b) := tc_inv a b (p4163 a b)
theorem p4165 : (c1394 a b) * TCGen.eval a b TCGen.a = (c1395 a b) := rfl
theorem p4167 : (c1395 a b) * TCGen.eval a b TCGen.B = (c1396 a b) := rfl
theorem p4169 : (c1396 a b) * TCGen.eval a b TCGen.B = (c1397 a b) := rfl
theorem p4170 : (c1397 a b) * TCGen.eval a b TCGen.b = (c1396 a b) := tc_inv a b (p4169 a b)
theorem p4171 : (c1397 a b) * TCGen.eval a b TCGen.B = (c1224 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p3518 a b)) (p562 a b)) (p833 a b)) (p4012 a b)) (p544 a b)) (p4101 a b)) (p4161 a b)) (p4163 a b)) (p4165 a b)) (p4167 a b)) (p4169 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c19 a b)) (p46 a b)) (p3660 a b)) (p3789 a b)) (p3676 a b)) rfl
theorem p4172 : (c1224 a b) * TCGen.eval a b TCGen.b = (c1397 a b) := tc_inv a b (p4171 a b)
theorem p4173 : (c1282 a b) * TCGen.eval a b TCGen.a = (c1398 a b) := rfl
theorem p4174 : (c1398 a b) * TCGen.eval a b TCGen.A = (c1282 a b) := tc_inv a b (p4173 a b)
theorem p4176 : (c1282 a b) * TCGen.eval a b TCGen.B = (c1399 a b) := rfl
theorem p4177 : (c1399 a b) * TCGen.eval a b TCGen.b = (c1282 a b) := tc_inv a b (p4176 a b)
theorem p4179 : (c211 a b) * TCGen.eval a b TCGen.b = (c1400 a b) := rfl
theorem p4180 : (c1400 a b) * TCGen.eval a b TCGen.B = (c211 a b) := tc_inv a b (p4179 a b)
theorem p4182 : (c786 a b) * TCGen.eval a b TCGen.b = (c1401 a b) := rfl
theorem p4183 : (c1401 a b) * TCGen.eval a b TCGen.B = (c786 a b) := tc_inv a b (p4182 a b)
theorem p4185 : (c870 a b) * TCGen.eval a b TCGen.B = (c1402 a b) := rfl
theorem p4186 : (c1402 a b) * TCGen.eval a b TCGen.b = (c870 a b) := tc_inv a b (p4185 a b)
theorem p4187 : (c1402 a b) * TCGen.eval a b TCGen.a = (c1346 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p3545 a b)) (p2546 a b)) (p4185 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p3660 a b)) (p3780 a b)) (p4042 a b)) rfl
theorem p4188 : (c1346 a b) * TCGen.eval a b TCGen.A = (c1402 a b) := tc_inv a b (p4187 a b)
theorem p4189 : (c563 a b) * TCGen.eval a b TCGen.a = (c1403 a b) := rfl
theorem p4191 : (c1403 a b) * TCGen.eval a b TCGen.a = (c1366 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p50 a b)) (p1197 a b)) (p1639 a b)) (p1641 a b)) (p1643 a b)) (p4189 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p3660 a b)) (p3780 a b)) (p4090 a b)) (p4100 a b)) rfl
theorem p4192 : (c1366 a b) * TCGen.eval a b TCGen.A = (c1403 a b) := tc_inv a b (p4191 a b)
theorem p4193 : (c1334 a b) * TCGen.eval a b TCGen.A = (c1404 a b) := rfl
theorem p4194 : (c1404 a b) * TCGen.eval a b TCGen.a = (c1334 a b) := tc_inv a b (p4193 a b)
theorem p4195 : (c1404 a b) * TCGen.eval a b TCGen.a = (c1327 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p2473 a b)) (p2471 a b)) (p2470 a b)) (p3972 a b)) (p4193 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p3545 a b)) (p4150 a b)) (p4149 a b)) (p3953 a b)) rfl
theorem p4196 : (c1334 a b) = (c1327 a b) := tc_col a b rfl (p4194 a b) (p4195 a b)
theorem p4197 : (c1327 a b) = (c1334 a b) := tc_sym (p4196 a b)
theorem p4198 : (c1334 a b) = (c1327 a b) := tc_sym (p4197 a b)
theorem p4199 : (c1327 a b) = (c1334 a b) := tc_sym (p4198 a b)
theorem p4200 : (c1327 a b) * TCGen.eval a b TCGen.A = (c1404 a b) := tc_cong a b (p4199 a b) (p4193 a b) rfl
theorem p4201 : (c1404 a b) * TCGen.eval a b TCGen.a = (c1327 a b) := tc_inv a b (p4200 a b)
theorem p4202 : (c1327 a b) = (c1334 a b) := tc_sym (p4198 a b)
theorem p4203 : (c1328 a b) = (c841 a b) := tc_col a b (p4202 a b) (p3955 a b) (p3973 a b)
theorem p4204 : (c841 a b) = (c1328 a b) := tc_sym (p4203 a b)
theorem p4205 : (c1328 a b) = (c841 a b) := tc_sym (p4204 a b)
theorem p4206 : (c841 a b) = (c1328 a b) := tc_sym (p4205 a b)
theorem p4207 : (c1214 a b) = (c1329 a b) := tc_col a b (p4206 a b) (p3644 a b) (p3957 a b)
theorem p4208 : (c1329 a b) = (c1214 a b) := tc_sym (p4207 a b)
theorem p4209 : (c841 a b) = (c1328 a b) := tc_sym (p4205 a b)
theorem p4210 : (c841 a b) * TCGen.eval a b TCGen.b = (c1327 a b) := tc_cong a b (p4209 a b) (p3956 a b) rfl
theorem p4211 : (c1327 a b) * TCGen.eval a b TCGen.B = (c841 a b) := tc_inv a b (p4210 a b)
theorem p4212 : (c1214 a b) = (c1329 a b) := tc_sym (p4208 a b)
theorem p4213 : (c1333 a b) = (c1330 a b) := tc_col a b (p4212 a b) (p3969 a b) (p3959 a b)
theorem p4214 : (c1330 a b) = (c1333 a b) := tc_sym (p4213 a b)
theorem p4215 : (c1333 a b) = (c1330 a b) := tc_sym (p4214 a b)
theorem p4216 : (c1330 a b) = (c1333 a b) := tc_sym (p4215 a b)
theorem p4217 : (c1330 a b) * TCGen.eval a b TCGen.b = (c1214 a b) := tc_cong a b (p4216 a b) (p3970 a b) rfl
theorem p4218 : (c1214 a b) * TCGen.eval a b TCGen.B = (c1330 a b) := tc_inv a b (p4217 a b)
theorem p4219 : (c1327 a b) * TCGen.eval a b TCGen.a = (c1405 a b) := rfl
theorem p4220 : (c1405 a b) * TCGen.eval a b TCGen.A = (c1327 a b) := tc_inv a b (p4219 a b)
theorem p4221 : (c1405 a b) * TCGen.eval a b TCGen.b = (c1406 a b) := rfl
theorem p4222 : (c1406 a b) * TCGen.eval a b TCGen.B = (c1405 a b) := tc_inv a b (p4221 a b)
theorem p4223 : (c1406 a b) * TCGen.eval a b TCGen.b = (c1407 a b) := rfl
theorem p4224 : (c1407 a b) * TCGen.eval a b TCGen.B = (c1406 a b) := tc_inv a b (p4223 a b)
theorem p4225 : (c1407 a b) * TCGen.eval a b TCGen.a = (c1399 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p2473 a b)) (p4210 a b)) (p4219 a b)) (p4221 a b)) (p4223 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p47 a b)) (p3557 a b)) (p3676 a b)) (p3845 a b)) (p4176 a b)) rfl
theorem p4226 : (c1399 a b) * TCGen.eval a b TCGen.A = (c1407 a b) := tc_inv a b (p4225 a b)
theorem p4227 : (c1405 a b) * TCGen.eval a b TCGen.B = (c1408 a b) := rfl
theorem p4228 : (c1408 a b) * TCGen.eval a b TCGen.b = (c1405 a b) := tc_inv a b (p4227 a b)
theorem p4229 : (c1408 a b) * TCGen.eval a b TCGen.B = (c1409 a b) := rfl
theorem p4230 : (c1409 a b) * TCGen.eval a b TCGen.b = (c1408 a b) := tc_inv a b (p4229 a b)
theorem p4231 : (c1409 a b) * TCGen.eval a b TCGen.a = (c1396 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p3545 a b)) (p3953 a b)) (p4219 a b)) (p4227 a b)) (p4229 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p3660 a b)) (p3789 a b)) (p3676 a b)) (p4172 a b)) (p4170 a b)) rfl
theorem p4232 : (c1396 a b) * TCGen.eval a b TCGen.A = (c1409 a b) := tc_inv a b (p4231 a b)
theorem p4233 : (c1309 a b) * TCGen.eval a b TCGen.a = (c1410 a b) := rfl
theorem p4234 : (c1410 a b) * TCGen.eval a b TCGen.A = (c1309 a b) := tc_inv a b (p4233 a b)
theorem p4235 : (c1410 a b) * TCGen.eval a b TCGen.a = (c1411 a b) := rfl
theorem p4236 : (c1411 a b) * TCGen.eval a b TCGen.A = (c1410 a b) := tc_inv a b (p4235 a b)
theorem p4237 : (c1411 a b) * TCGen.eval a b TCGen.b = (c1412 a b) := rfl
theorem p4238 : (c1412 a b) * TCGen.eval a b TCGen.B = (c1411 a b) := tc_inv a b (p4237 a b)
theorem p4239 : (c1412 a b) * TCGen.eval a b TCGen.a = (c1356 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p50 a b)) (p1531 a b)) (p2313 a b)) (p3911 a b)) (p4233 a b)) (p4235 a b)) (p4237 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p47 a b)) (p45 a b)) (p43 a b)) (p165 a b)) (p562 a b)) (p785 a b)) (p4072 a b)) rfl
theorem p4240 : (c1356 a b) * TCGen.eval a b TCGen.A = (c1412 a b) := tc_inv a b (p4239 a b)
theorem p4241 : (c573 a b) * TCGen.eval a b TCGen.a = (c1413 a b) := rfl
theorem p4242 : (c1413 a b) * TCGen.eval a b TCGen.A = (c573 a b) := tc_inv a b (p4241 a b)
theorem p4243 : (c1413 a b) * TCGen.eval a b TCGen.B = (c1414 a b) := rfl
theorem p4245 : (c1414 a b) * TCGen.eval a b TCGen.a = (c1415 a b) := rfl
theorem p4246 : (c1415 a b) * TCGen.eval a b TCGen.A = (c1414 a b) := tc_inv a b (p4245 a b)
theorem p4247 : (c1415 a b) * TCGen.eval a b TCGen.a = (c1416 a b) := rfl
theorem p4248 : (c1416 a b) * TCGen.eval a b TCGen.A = (c1415 a b) := tc_inv a b (p4247 a b)
theorem p4249 : (c1416 a b) * TCGen.eval a b TCGen.a = (c1417 a b) := rfl
theorem p4250 : (c1417 a b) * TCGen.eval a b TCGen.A = (c1416 a b) := tc_inv a b (p4249 a b)
theorem p4251 : (c1417 a b) * TCGen.eval a b TCGen.B = (c1418 a b) := rfl
theorem p4252 : (c1418 a b) * TCGen.eval a b TCGen.b = (c1417 a b) := tc_inv a b (p4251 a b)
theorem p4253 : (c1418 a b) * TCGen.eval a b TCGen.a = (c1362 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p50 a b)) (p1531 a b)) (p1631 a b)) (p1635 a b)) (p1667 a b)) (p4241 a b)) (p4243 a b)) (p4245 a b)) (p4247 a b)) (p4249 a b)) (p4251 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p3660 a b)) (p3780 a b)) (p4090 a b)) rfl
theorem p4254 : (c1362 a b) * TCGen.eval a b TCGen.A = (c1418 a b) := tc_inv a b (p4253 a b)
theorem p4255 : (c748 a b) * TCGen.eval a b TCGen.A = (c1419 a b) := rfl
theorem p4256 : (c1419 a b) * TCGen.eval a b TCGen.a = (c748 a b) := tc_inv a b (p4255 a b)
theorem p4257 : (c1419 a b) * TCGen.eval a b TCGen.a = (c1388 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p50 a b)) (p52 a b)) (p1522 a b)) (p1521 a b)) (p54 a b)) (p334 a b)) (p1336 a b)) (p1335 a b)) (p1491 a b)) (p2208 a b)) (p4255 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p3545 a b)) (p4150 a b)) rfl
theorem p4258 : (c748 a b) = (c1388 a b) := tc_col a b rfl (p4256 a b) (p4257 a b)
theorem p4259 : (c1388 a b) = (c748 a b) := tc_sym (p4258 a b)
theorem p4260 : (c748 a b) = (c1388 a b) := tc_sym (p4259 a b)
theorem p4261 : (c748 a b) * TCGen.eval a b TCGen.a = (c869 a b) := tc_cong a b (p4260 a b) (p4149 a b) rfl
theorem p4262 : (c869 a b) * TCGen.eval a b TCGen.A = (c748 a b) := tc_inv a b (p4261 a b)
theorem p4263 : (c748 a b) = (c1388 a b) := tc_sym (p4259 a b)
theorem p4264 : (c749 a b) = (c1387 a b) := tc_col a b (p4263 a b) (p2210 a b) (p4148 a b)
theorem p4265 : (c1387 a b) = (c749 a b) := tc_sym (p4264 a b)
theorem p4266 : (c749 a b) = (c1387 a b) := tc_sym (p4265 a b)
theorem p4267 : (c736 a b) = (c1386 a b) := tc_col a b (p4266 a b) (p2212 a b) (p4146 a b)
theorem p4268 : (c1386 a b) = (c736 a b) := tc_sym (p4267 a b)
theorem p4269 : (c736 a b) = (c1386 a b) := tc_sym (p4268 a b)
theorem p4270 : (c736 a b) * TCGen.eval a b TCGen.B = (c1385 a b) := tc_cong a b (p4269 a b) (p4144 a b) rfl
theorem p4272 : (c541 a b) * TCGen.eval a b TCGen.b = (c1420 a b) := rfl
theorem p4274 : (c1420 a b) * TCGen.eval a b TCGen.a = (c1421 a b) := rfl
theorem p4275 : (c1421 a b) * TCGen.eval a b TCGen.A = (c1420 a b) := tc_inv a b (p4274 a b)
theorem p4276 : (c1421 a b) * TCGen.eval a b TCGen.a = (c1422 a b) := rfl
theorem p4277 : (c1422 a b) * TCGen.eval a b TCGen.A = (c1421 a b) := tc_inv a b (p4276 a b)
theorem p4278 : (c1422 a b) * TCGen.eval a b TCGen.b = (c1337 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p50 a b)) (p52 a b)) (p1225 a b)) (p1561 a b)) (p1563 a b)) (p1565 a b)) (p4272 a b)) (p4274 a b)) (p4276 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p47 a b)) (p3557 a b)) (p3676 a b)) (p3842 a b)) (p3983 a b)) rfl
theorem p4279 : (c1337 a b) * TCGen.eval a b TCGen.B = (c1422 a b) := tc_inv a b (p4278 a b)
theorem p4280 : (c561 a b) * TCGen.eval a b TCGen.B = (c1423 a b) := rfl
theorem p4282 : (c1423 a b) * TCGen.eval a b TCGen.A = (c1424 a b) := rfl
theorem p4283 : (c1424 a b) * TCGen.eval a b TCGen.a = (c1423 a b) := tc_inv a b (p4282 a b)
theorem p4284 : (c1423 a b) * TCGen.eval a b TCGen.a = (c1425 a b) := rfl
theorem p4285 : (c1425 a b) * TCGen.eval a b TCGen.A = (c1423 a b) := tc_inv a b (p4284 a b)
theorem p4286 : (c1425 a b) * TCGen.eval a b TCGen.B = (c840 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p50 a b)) (p1197 a b)) (p1195 a b)) (p1194 a b)) (p1639 a b)) (p4280 a b)) (p4282 a b)) (p4283 a b)) (p4284 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p2473 a b)) (p2471 a b)) (p4058 a b)) (p4057 a b)) rfl
theorem p4287 : (c840 a b) * TCGen.eval a b TCGen.b = (c1425 a b) := tc_inv a b (p4286 a b)
theorem p4288 : (c859 a b) * TCGen.eval a b TCGen.a = (c1426 a b) := rfl
theorem p4290 : (c1426 a b) * TCGen.eval a b TCGen.a = (c1427 a b) := rfl
theorem p4292 : (c1427 a b) * TCGen.eval a b TCGen.B = (c1428 a b) := rfl
theorem p4294 : (c1428 a b) * TCGen.eval a b TCGen.B = (c1429 a b) := rfl
theorem p4295 : (c1429 a b) * TCGen.eval a b TCGen.b = (c1428 a b) := tc_inv a b (p4294 a b)
theorem p4296 : (c1429 a b) * TCGen.eval a b TCGen.a = (c1430 a b) := rfl
theorem p4298 : (c1430 a b) * TCGen.eval a b TCGen.a = (c1431 a b) := rfl
theorem p4300 : (c1431 a b) * TCGen.eval a b TCGen.B = (c1432 a b) := rfl
theorem p4301 : (c1432 a b) * TCGen.eval a b TCGen.b = (c1431 a b) := tc_inv a b (p4300 a b)
theorem p4302 : (c1432 a b) * TCGen.eval a b TCGen.B = (c1284 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p50 a b)) (p1197 a b)) (p2515 a b)) (p4288 a b)) (p4290 a b)) (p4292 a b)) (p4294 a b)) (p4296 a b)) (p4298 a b)) (p4300 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p3660 a b)) (p3789 a b)) (p3676 a b)) (p3842 a b)) rfl
theorem p4303 : (c1284 a b) * TCGen.eval a b TCGen.b = (c1432 a b) := tc_inv a b (p4302 a b)
theorem p4304 : (c1330 a b) * TCGen.eval a b TCGen.a = (c1433 a b) := rfl
theorem p4305 : (c1433 a b) * TCGen.eval a b TCGen.A = (c1330 a b) := tc_inv a b (p4304 a b)
theorem p4306 : (c1433 a b) * TCGen.eval a b TCGen.b = (c1434 a b) := rfl
theorem p4307 : (c1434 a b) * TCGen.eval a b TCGen.B = (c1433 a b) := tc_inv a b (p4306 a b)
theorem p4308 : (c1434 a b) * TCGen.eval a b TCGen.a = (c1435 a b) := rfl
theorem p4309 : (c1435 a b) * TCGen.eval a b TCGen.A = (c1434 a b) := tc_inv a b (p4308 a b)
theorem p4310 : (c1435 a b) * TCGen.eval a b TCGen.B = (c1436 a b) := rfl
theorem p4311 : (c1436 a b) * TCGen.eval a b TCGen.b = (c1435 a b) := tc_inv a b (p4310 a b)
theorem p4312 : (c1436 a b) * TCGen.eval a b TCGen.a = (c1437 a b) := rfl
theorem p4313 : (c1437 a b) * TCGen.eval a b TCGen.A = (c1436 a b) := tc_inv a b (p4312 a b)
theorem p4314 : (c1437 a b) * TCGen.eval a b TCGen.b = (c1438 a b) := rfl
theorem p4315 : (c1438 a b) * TCGen.eval a b TCGen.B = (c1437 a b) := tc_inv a b (p4314 a b)
theorem p4316 : (c1438 a b) * TCGen.eval a b TCGen.a = (c1439 a b) := rfl
theorem p4317 : (c1439 a b) * TCGen.eval a b TCGen.A = (c1438 a b) := tc_inv a b (p4316 a b)
theorem p4318 : (c1439 a b) * TCGen.eval a b TCGen.B = (c1440 a b) := rfl
theorem p4319 : (c1440 a b) * TCGen.eval a b TCGen.b = (c1439 a b) := tc_inv a b (p4318 a b)
theorem p4320 : (c1440 a b) * TCGen.eval a b TCGen.a = (c1342 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p2473 a b)) (p3644 a b)) (p4218 a b)) (p4304 a b)) (p4306 a b)) (p4308 a b)) (p4310 a b)) (p4312 a b)) (p4314 a b)) (p4316 a b)) (p4318 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p3660 a b)) (p3780 a b)) (p4032 a b)) rfl
theorem p4321 : (c1342 a b) * TCGen.eval a b TCGen.A = (c1440 a b) := tc_inv a b (p4320 a b)
theorem p4322 : (c1425 a b) * TCGen.eval a b TCGen.a = (c1441 a b) := rfl
theorem p4323 : (c1441 a b) * TCGen.eval a b TCGen.A = (c1425 a b) := tc_inv a b (p4322 a b)
theorem p4324 : (c1441 a b) * TCGen.eval a b TCGen.b = (c1442 a b) := rfl
theorem p4325 : (c1442 a b) * TCGen.eval a b TCGen.B = (c1441 a b) := tc_inv a b (p4324 a b)
theorem p4326 : (c1442 a b) * TCGen.eval a b TCGen.A = (c1443 a b) := rfl
theorem p4327 : (c1443 a b) * TCGen.eval a b TCGen.a = (c1442 a b) := tc_inv a b (p4326 a b)
theorem p4328 : (c1443 a b) * TCGen.eval a b TCGen.b = (c1444 a b) := rfl
theorem p4329 : (c1444 a b) * TCGen.eval a b TCGen.B = (c1443 a b) := tc_inv a b (p4328 a b)
theorem p4330 : (c1444 a b) * TCGen.eval a b TCGen.a = (c1445 a b) := rfl
theorem p4331 : (c1445 a b) * TCGen.eval a b TCGen.A = (c1444 a b) := tc_inv a b (p4330 a b)
theorem p4332 : (c1445 a b) * TCGen.eval a b TCGen.b = (c1446 a b) := rfl
theorem p4333 : (c1446 a b) * TCGen.eval a b TCGen.B = (c1445 a b) := tc_inv a b (p4332 a b)
theorem p4334 : (c1446 a b) * TCGen.eval a b TCGen.A = (c1354 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p2473 a b)) (p2471 a b)) (p4287 a b)) (p4322 a b)) (p4324 a b)) (p4326 a b)) (p4328 a b)) (p4330 a b)) (p4332 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p47 a b)) (p3518 a b)) (p562 a b)) (p785 a b)) (p4075 a b)) rfl
theorem p4335 : (c1354 a b) * TCGen.eval a b TCGen.a = (c1446 a b) := tc_inv a b (p4334 a b)
theorem p4336 : (c839 a b) * TCGen.eval a b TCGen.a = (c1447 a b) := rfl
theorem p4337 : (c1447 a b) * TCGen.eval a b TCGen.A = (c839 a b) := tc_inv a b (p4336 a b)
theorem p4338 : (c1447 a b) * TCGen.eval a b TCGen.b = (c1448 a b) := rfl
theorem p4339 : (c1448 a b) * TCGen.eval a b TCGen.B = (c1447 a b) := tc_inv a b (p4338 a b)
theorem p4340 : (c1448 a b) * TCGen.eval a b TCGen.A = (c1449 a b) := rfl
theorem p4341 : (c1449 a b) * TCGen.eval a b TCGen.a = (c1448 a b) := tc_inv a b (p4340 a b)
theorem p4342 : (c1449 a b) * TCGen.eval a b TCGen.B = (c1450 a b) := rfl
theorem p4343 : (c1450 a b) * TCGen.eval a b TCGen.b = (c1449 a b) := tc_inv a b (p4342 a b)
theorem p4344 : (c1450 a b) * TCGen.eval a b TCGen.a = (c1451 a b) := rfl
theorem p4346 : (c1451 a b) * TCGen.eval a b TCGen.b = (c1452 a b) := rfl
theorem p4348 : (c1452 a b) * TCGen.eval a b TCGen.A = (c1453 a b) := rfl
theorem p4349 : (c1453 a b) * TCGen.eval a b TCGen.a = (c1452 a b) := tc_inv a b (p4348 a b)
theorem p4350 : (c1453 a b) * TCGen.eval a b TCGen.B = (c1454 a b) := rfl
theorem p4351 : (c1454 a b) * TCGen.eval a b TCGen.b = (c1453 a b) := tc_inv a b (p4350 a b)
theorem p4352 : (c1454 a b) * TCGen.eval a b TCGen.a = (c1272 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p2473 a b)) (p2471 a b)) (p2469 a b)) (p4336 a b)) (p4338 a b)) (p4340 a b)) (p4342 a b)) (p4344 a b)) (p4346 a b)) (p4348 a b)) (p4350 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p3660 a b)) (p3662 a b)) (p3807 a b)) rfl
theorem p4353 : (c1272 a b) * TCGen.eval a b TCGen.A = (c1454 a b) := tc_inv a b (p4352 a b)
theorem p4354 : (c1302 a b) * TCGen.eval a b TCGen.b = (c1455 a b) := rfl
theorem p4355 : (c1455 a b) * TCGen.eval a b TCGen.B = (c1302 a b) := tc_inv a b (p4354 a b)
theorem p4356 : (c1455 a b) * TCGen.eval a b TCGen.b = (c1456 a b) := rfl
theorem p4357 : (c1456 a b) * TCGen.eval a b TCGen.B = (c1455 a b) := tc_inv a b (p4356 a b)
theorem p4358 : (c1456 a b) * TCGen.eval a b TCGen.a = (c1457 a b) := rfl
theorem p4359 : (c1457 a b) * TCGen.eval a b TCGen.A = (c1456 a b) := tc_inv a b (p4358 a b)
theorem p4360 : (c1457 a b) * TCGen.eval a b TCGen.b = (c1341 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p48 a b)) (p2473 a b)) (p4210 a b)) (p3954 a b)) (p2546 a b)) (p3895 a b)) (p4354 a b)) (p4356 a b)) (p4358 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c20 a b)) (p47 a b)) (p3557 a b)) (p3790 a b)) (p3780 a b)) (p4032 a b)) (p4030 a b)) rfl
theorem p4361 : (c1341 a b) * TCGen.eval a b TCGen.B = (c1457 a b) := tc_inv a b (p4360 a b)
theorem p4362 : (c1346 a b) * TCGen.eval a b TCGen.a = (c1458 a b) := rfl
theorem p4363 : (c1458 a b) * TCGen.eval a b TCGen.A = (c1346 a b) := tc_inv a b (p4362 a b)
theorem p4365 : (c1402 a b) * TCGen.eval a b TCGen.B = (c1459 a b) := rfl
theorem p4366 : (c1459 a b) * TCGen.eval a b TCGen.b = (c1402 a b) := tc_inv a b (p4365 a b)
theorem p4368 : (c1410 a b) * TCGen.eval a b TCGen.b = (c1460 a b) := rfl
theorem p4370 : (c1460 a b) * TCGen.eval a b TCGen.a = (c1461 a b) := rfl
theorem p4371 : (c1461 a b) * TCGen.eval a b TCGen.A = (c1460 a b) := tc_inv a b (p4370 a b)
theorem p4372 : (c1461 a b) * TCGen.eval a b TCGen.a = (c1462 a b) := rfl
theorem p4373 : (c1462 a b) * TCGen.eval a b TCGen.A = (c1461 a b) := tc_inv a b (p4372 a b)
theorem p4374 : (c1462 a b) * TCGen.eval a b TCGen.b = (c1419 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p50 a b)) (p1531 a b)) (p2313 a b)) (p3911 a b)) (p4233 a b)) (p4368 a b)) (p4370 a b)) (p4372 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p3545 a b)) (p4262 a b)) (p4255 a b)) rfl
theorem p4375 : (c1419 a b) * TCGen.eval a b TCGen.B = (c1462 a b) := tc_inv a b (p4374 a b)
theorem p4376 : (c573 a b) * TCGen.eval a b TCGen.B = (c1463 a b) := rfl
theorem p4377 : (c1463 a b) * TCGen.eval a b TCGen.b = (c573 a b) := tc_inv a b (p4376 a b)
theorem p4378 : (c1463 a b) * TCGen.eval a b TCGen.a = (c1464 a b) := rfl
theorem p4379 : (c1464 a b) * TCGen.eval a b TCGen.A = (c1463 a b) := tc_inv a b (p4378 a b)
theorem p4380 : (c1464 a b) * TCGen.eval a b TCGen.a = (c1465 a b) := rfl
theorem p4381 : (c1465 a b) * TCGen.eval a b TCGen.A = (c1464 a b) := tc_inv a b (p4380 a b)
theorem p4382 : (c1465 a b) * TCGen.eval a b TCGen.B = (c1352 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p50 a b)) (p1531 a b)) (p1631 a b)) (p1635 a b)) (p1667 a b)) (p4376 a b)) (p4378 a b)) (p4380 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p2473 a b)) (p2471 a b)) (p4058 a b)) rfl
theorem p4383 : (c1352 a b) * TCGen.eval a b TCGen.b = (c1465 a b) := tc_inv a b (p4382 a b)
theorem p4384 : (c446 a b) * TCGen.eval a b TCGen.b = (c22 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p50 a b)) (p52 a b)) (p1522 a b)) (p1521 a b)) (p1225 a b)) (p1354 a b)) (p1353 a b)) (p1223 a b)) (p1221 a b)) (p1220 a b)) (path_step a b (path_nil a b (c21 a b)) (p50 a b)) rfl
theorem p4385 : (c446 a b) = (c435 a b) := tc_col_i a b (p4384 a b) (p1197 a b) rfl
theorem p4386 : (c435 a b) = (c446 a b) := tc_sym (p4385 a b)
theorem p4387 : (c446 a b) = (c435 a b) := tc_sym (p4386 a b)
theorem p4388 : (c435 a b) = (c446 a b) := tc_sym (p4387 a b)
theorem p4389 : (c561 a b) = (c553 a b) := tc_col a b (p4388 a b) (p1639 a b) (p1619 a b)
theorem p4390 : (c553 a b) = (c561 a b) := tc_sym (p4389 a b)
theorem p4391 : (c561 a b) = (c553 a b) := tc_sym (p4390 a b)
theorem p4392 : (c435 a b) = (c446 a b) := tc_sym (p4387 a b)
theorem p4393 : (c434 a b) = (c445 a b) := tc_col a b (p4392 a b) (p1195 a b) (p1221 a b)
theorem p4394 : (c445 a b) = (c434 a b) := tc_sym (p4393 a b)
theorem p4395 : (c435 a b) = (c446 a b) := tc_sym (p4387 a b)
theorem p4396 : (c859 a b) = (c447 a b) := tc_col a b (p4395 a b) (p2515 a b) (p1222 a b)
theorem p4397 : (c447 a b) = (c859 a b) := tc_sym (p4396 a b)
theorem p4398 : (c859 a b) = (c447 a b) := tc_sym (p4397 a b)
theorem p4399 : (c553 a b) = (c561 a b) := tc_sym (p4391 a b)
theorem p4400 : (c554 a b) = (c562 a b) := tc_col a b (p4399 a b) (p1621 a b) (p1641 a b)
theorem p4401 : (c562 a b) = (c554 a b) := tc_sym (p4400 a b)
theorem p4402 : (c553 a b) = (c561 a b) := tc_sym (p4391 a b)
theorem p4403 : (c553 a b) * TCGen.eval a b TCGen.A = (c435 a b) := tc_cong a b (p4402 a b) (p1640 a b) rfl
theorem p4404 : (c435 a b) * TCGen.eval a b TCGen.a = (c553 a b) := tc_inv a b (p4403 a b)
theorem p4405 : (c553 a b) = (c561 a b) := tc_sym (p4391 a b)
theorem p4406 : (c553 a b) * TCGen.eval a b TCGen.B = (c1423 a b) := tc_cong a b (p4405 a b) (p4280 a b) rfl
theorem p4407 : (c1423 a b) * TCGen.eval a b TCGen.b = (c553 a b) := tc_inv a b (p4406 a b)
theorem p4408 : (c434 a b) = (c445 a b) := tc_sym (p4394 a b)
theorem p4409 : (c433 a b) = (c444 a b) := tc_col a b (p4408 a b) (p1193 a b) (p1219 a b)
theorem p4410 : (c444 a b) = (c433 a b) := tc_sym (p4409 a b)
theorem p4411 : (c447 a b) = (c859 a b) := tc_sym (p4398 a b)
theorem p4412 : (c539 a b) = (c1426 a b) := tc_col a b (p4411 a b) (p1561 a b) (p4288 a b)
theorem p4413 : (c1426 a b) = (c539 a b) := tc_sym (p4412 a b)
theorem p4414 : (c447 a b) = (c859 a b) := tc_sym (p4398 a b)
theorem p4415 : (c485 a b) = (c858 a b) := tc_col a b (p4414 a b) (p1354 a b) (p2513 a b)
theorem p4416 : (c858 a b) = (c485 a b) := tc_sym (p4415 a b)
theorem p4417 : (c447 a b) = (c859 a b) := tc_sym (p4398 a b)
theorem p4418 : (c447 a b) * TCGen.eval a b TCGen.b = (c435 a b) := tc_cong a b (p4417 a b) (p2514 a b) rfl
theorem p4419 : (c435 a b) * TCGen.eval a b TCGen.B = (c447 a b) := tc_inv a b (p4418 a b)
theorem p4420 : (c554 a b) = (c562 a b) := tc_sym (p4401 a b)
theorem p4421 : (c554 a b) * TCGen.eval a b TCGen.B = (c563 a b) := tc_cong a b (p4420 a b) (p1643 a b) rfl
theorem p4422 : (c563 a b) * TCGen.eval a b TCGen.b = (c554 a b) := tc_inv a b (p4421 a b)
theorem p4423 : (c433 a b) = (c444 a b) := tc_sym (p4410 a b)
theorem p4424 : (c433 a b) * TCGen.eval a b TCGen.b = (c443 a b) := tc_cong a b (p4423 a b) (p1217 a b) rfl
theorem p4425 : (c443 a b) * TCGen.eval a b TCGen.B = (c433 a b) := tc_inv a b (p4424 a b)
theorem p4426 : (c539 a b) = (c1426 a b) := tc_sym (p4413 a b)
theorem p4427 : (c540 a b) = (c1427 a b) := tc_col a b (p4426 a b) (p1563 a b) (p4290 a b)
theorem p4428 : (c1427 a b) = (c540 a b) := tc_sym (p4427 a b)
theorem p4429 : (c485 a b) = (c858 a b) := tc_sym (p4416 a b)
theorem p4430 : (c862 a b) = (c857 a b) := tc_col a b (p4429 a b) (p2523 a b) (p2511 a b)
theorem p4431 : (c857 a b) = (c862 a b) := tc_sym (p4430 a b)
theorem p4432 : (c862 a b) = (c857 a b) := tc_sym (p4431 a b)
theorem p4433 : (c540 a b) = (c1427 a b) := tc_sym (p4428 a b)
theorem p4434 : (c540 a b) * TCGen.eval a b TCGen.B = (c1428 a b) := tc_cong a b (p4433 a b) (p4292 a b) rfl
theorem p4436 : (c857 a b) = (c862 a b) := tc_sym (p4432 a b)
theorem p4437 : (c857 a b) * TCGen.eval a b TCGen.b = (c485 a b) := tc_cong a b (p4436 a b) (p2524 a b) rfl
theorem p4438 : (c485 a b) * TCGen.eval a b TCGen.B = (c857 a b) := tc_inv a b (p4437 a b)
theorem p4439 : (c551 a b) * TCGen.eval a b TCGen.b = (c1466 a b) := rfl
theorem p4440 : (c1466 a b) * TCGen.eval a b TCGen.B = (c551 a b) := tc_inv a b (p4439 a b)
theorem p4441 : (c1466 a b) * TCGen.eval a b TCGen.a = (c1467 a b) := rfl
theorem p4442 : (c1467 a b) * TCGen.eval a b TCGen.A = (c1466 a b) := tc_inv a b (p4441 a b)
theorem p4443 : (c1467 a b) * TCGen.eval a b TCGen.b = (c1468 a b) := rfl
theorem p4444 : (c1468 a b) * TCGen.eval a b TCGen.B = (c1467 a b) := tc_inv a b (p4443 a b)
theorem p4445 : (c1468 a b) * TCGen.eval a b TCGen.b = (c1404 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p50 a b)) (p52 a b)) (p1225 a b)) (p1561 a b)) (p1613 a b)) (p4439 a b)) (p4441 a b)) (p4443 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p3545 a b)) (p3953 a b)) (p4200 a b)) rfl
theorem p4446 : (c1404 a b) * TCGen.eval a b TCGen.B = (c1468 a b) := tc_inv a b (p4445 a b)
theorem p4447 : (c539 a b) * TCGen.eval a b TCGen.B = (c1469 a b) := rfl
theorem p4448 : (c1469 a b) * TCGen.eval a b TCGen.b = (c539 a b) := tc_inv a b (p4447 a b)
theorem p4449 : (c1469 a b) * TCGen.eval a b TCGen.B = (c1470 a b) := rfl
theorem p4450 : (c1470 a b) * TCGen.eval a b TCGen.b = (c1469 a b) := tc_inv a b (p4449 a b)
theorem p4451 : (c1470 a b) * TCGen.eval a b TCGen.a = (c1471 a b) := rfl
theorem p4453 : (c1471 a b) * TCGen.eval a b TCGen.B = (c1472 a b) := rfl
theorem p4455 : (c1472 a b) * TCGen.eval a b TCGen.B = (c1404 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p50 a b)) (p1197 a b)) (p4419 a b)) (p1561 a b)) (p4447 a b)) (p4449 a b)) (p4451 a b)) (p4453 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p2473 a b)) (p4210 a b)) (p4200 a b)) rfl
theorem p4456 : (c1404 a b) * TCGen.eval a b TCGen.b = (c1472 a b) := tc_inv a b (p4455 a b)
theorem p4457 : (c1219 a b) * TCGen.eval a b TCGen.a = (c1473 a b) := rfl
theorem p4458 : (c1473 a b) * TCGen.eval a b TCGen.A = (c1219 a b) := tc_inv a b (p4457 a b)
theorem p4459 : (c1473 a b) * TCGen.eval a b TCGen.b = (c1474 a b) := rfl
theorem p4461 : (c1474 a b) * TCGen.eval a b TCGen.a = (c1475 a b) := rfl
theorem p4463 : (c1475 a b) * TCGen.eval a b TCGen.a = (c1476 a b) := rfl
theorem p4465 : (c1476 a b) * TCGen.eval a b TCGen.a = (c1477 a b) := rfl
theorem p4466 : (c1477 a b) * TCGen.eval a b TCGen.A = (c1476 a b) := tc_inv a b (p4465 a b)
theorem p4467 : (c1477 a b) * TCGen.eval a b TCGen.b = (c1478 a b) := rfl
theorem p4468 : (c1478 a b) * TCGen.eval a b TCGen.B = (c1477 a b) := tc_inv a b (p4467 a b)
theorem p4469 : (c1478 a b) * TCGen.eval a b TCGen.a = (c1419 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p50 a b)) (p1531 a b)) (p3537 a b)) (p3660 a b)) (p3662 a b)) (p3664 a b)) (p4457 a b)) (p4459 a b)) (p4461 a b)) (p4463 a b)) (p4465 a b)) (p4467 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p3545 a b)) (p4262 a b)) (p4255 a b)) rfl
theorem p4470 : (c1419 a b) * TCGen.eval a b TCGen.A = (c1478 a b) := tc_inv a b (p4469 a b)
theorem p4471 : (c1310 a b) * TCGen.eval a b TCGen.a = (c1479 a b) := rfl
theorem p4472 : (c1479 a b) * TCGen.eval a b TCGen.A = (c1310 a b) := tc_inv a b (p4471 a b)
theorem p4473 : (c1479 a b) * TCGen.eval a b TCGen.b = (c434 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p50 a b)) (p1531 a b)) (p2313 a b)) (p2315 a b)) (p2316 a b)) (p3911 a b)) (p3913 a b)) (p3915 a b)) (p3916 a b)) (p4471 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p50 a b)) (p1197 a b)) (p1195 a b)) (p1193 a b)) (p1192 a b)) rfl
theorem p4474 : (c434 a b) * TCGen.eval a b TCGen.B = (c1479 a b) := tc_inv a b (p4473 a b)
theorem p4475 : (c1401 a b) * TCGen.eval a b TCGen.a = (c1480 a b) := rfl
theorem p4477 : (c1480 a b) * TCGen.eval a b TCGen.a = (c1481 a b) := rfl
theorem p4478 : (c1481 a b) * TCGen.eval a b TCGen.A = (c1480 a b) := tc_inv a b (p4477 a b)
theorem p4479 : (c1481 a b) * TCGen.eval a b TCGen.b = (c1482 a b) := rfl
theorem p4480 : (c1482 a b) * TCGen.eval a b TCGen.B = (c1481 a b) := tc_inv a b (p4479 a b)
theorem p4481 : (c1482 a b) * TCGen.eval a b TCGen.b = (c1483 a b) := rfl
theorem p4482 : (c1483 a b) * TCGen.eval a b TCGen.B = (c1482 a b) := tc_inv a b (p4481 a b)
theorem p4483 : (c1483 a b) * TCGen.eval a b TCGen.a = (c1484 a b) := rfl
theorem p4484 : (c1484 a b) * TCGen.eval a b TCGen.A = (c1483 a b) := tc_inv a b (p4483 a b)
theorem p4485 : (c1484 a b) * TCGen.eval a b TCGen.a = (c1485 a b) := rfl
theorem p4486 : (c1485 a b) * TCGen.eval a b TCGen.A = (c1484 a b) := tc_inv a b (p4485 a b)
theorem p4487 : (c1485 a b) * TCGen.eval a b TCGen.b = (c1486 a b) := rfl
theorem p4488 : (c1486 a b) * TCGen.eval a b TCGen.B = (c1485 a b) := tc_inv a b (p4487 a b)
theorem p4489 : (c1486 a b) * TCGen.eval a b TCGen.b = (c1487 a b) := rfl
theorem p4490 : (c1487 a b) * TCGen.eval a b TCGen.B = (c1486 a b) := tc_inv a b (p4489 a b)
theorem p4491 : (c1487 a b) * TCGen.eval a b TCGen.a = (c1404 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p50 a b)) (p1531 a b)) (p2313 a b)) (p4182 a b)) (p4475 a b)) (p4477 a b)) (p4479 a b)) (p4481 a b)) (p4483 a b)) (p4485 a b)) (p4487 a b)) (p4489 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p3545 a b)) (p3953 a b)) (p4200 a b)) rfl
theorem p4492 : (c1404 a b) * TCGen.eval a b TCGen.A = (c1487 a b) := tc_inv a b (p4491 a b)
theorem p4493 : (c1392 a b) * TCGen.eval a b TCGen.a = (c1488 a b) := rfl
theorem p4494 : (c1488 a b) * TCGen.eval a b TCGen.A = (c1392 a b) := tc_inv a b (p4493 a b)
theorem p4495 : (c1488 a b) * TCGen.eval a b TCGen.a = (c1489 a b) := rfl
theorem p4497 : (c1489 a b) * TCGen.eval a b TCGen.B = (c1490 a b) := rfl
theorem p4499 : (c1490 a b) * TCGen.eval a b TCGen.B = (c1491 a b) := rfl
theorem p4500 : (c1491 a b) * TCGen.eval a b TCGen.b = (c1490 a b) := tc_inv a b (p4499 a b)
theorem p4501 : (c1491 a b) * TCGen.eval a b TCGen.a = (c1492 a b) := rfl
theorem p4503 : (c1492 a b) * TCGen.eval a b TCGen.a = (c1493 a b) := rfl
theorem p4504 : (c1493 a b) * TCGen.eval a b TCGen.A = (c1492 a b) := tc_inv a b (p4503 a b)
theorem p4505 : (c1493 a b) * TCGen.eval a b TCGen.B = (c1494 a b) := rfl
theorem p4506 : (c1494 a b) * TCGen.eval a b TCGen.b = (c1493 a b) := tc_inv a b (p4505 a b)
theorem p4507 : (c1494 a b) * TCGen.eval a b TCGen.B = (c1487 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p50 a b)) (p1531 a b)) (p1631 a b)) (p4160 a b)) (p4493 a b)) (p4495 a b)) (p4497 a b)) (p4499 a b)) (p4501 a b)) (p4503 a b)) (p4505 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p2473 a b)) (p4210 a b)) (p4200 a b)) (p4492 a b)) rfl
theorem p4508 : (c1487 a b) * TCGen.eval a b TCGen.b = (c1494 a b) := tc_inv a b (p4507 a b)
theorem p4509 : (c874 a b) * TCGen.eval a b TCGen.b = (c1495 a b) := rfl
theorem p4511 : (c1495 a b) * TCGen.eval a b TCGen.a = (c1496 a b) := rfl
theorem p4512 : (c1496 a b) * TCGen.eval a b TCGen.A = (c1495 a b) := tc_inv a b (p4511 a b)
theorem p4513 : (c1496 a b) * TCGen.eval a b TCGen.b = (c1497 a b) := rfl
theorem p4514 : (c1497 a b) * TCGen.eval a b TCGen.B = (c1496 a b) := tc_inv a b (p4513 a b)
theorem p4515 : (c1497 a b) * TCGen.eval a b TCGen.A = (c1498 a b) := rfl
theorem p4516 : (c1498 a b) * TCGen.eval a b TCGen.a = (c1497 a b) := tc_inv a b (p4515 a b)
theorem p4517 : (c1498 a b) * TCGen.eval a b TCGen.b = (c1499 a b) := rfl
theorem p4518 : (c1499 a b) * TCGen.eval a b TCGen.B = (c1498 a b) := tc_inv a b (p4517 a b)
theorem p4519 : (c1499 a b) * TCGen.eval a b TCGen.a = (c1402 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p50 a b)) (p52 a b)) (p1522 a b)) (p1006 a b)) (p1557 a b)) (p1559 a b)) (p2556 a b)) (p4509 a b)) (p4511 a b)) (p4513 a b)) (p4515 a b)) (p4517 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p3545 a b)) (p2546 a b)) (p4185 a b)) rfl
theorem p4520 : (c1402 a b) * TCGen.eval a b TCGen.A = (c1499 a b) := tc_inv a b (p4519 a b)
theorem p4521 : (c394 a b) * TCGen.eval a b TCGen.A = (c1500 a b) := rfl
theorem p4522 : (c1500 a b) * TCGen.eval a b TCGen.a = (c394 a b) := tc_inv a b (p4521 a b)
theorem p4523 : (c1500 a b) * TCGen.eval a b TCGen.B = (c1501 a b) := rfl
theorem p4524 : (c1501 a b) * TCGen.eval a b TCGen.b = (c1500 a b) := tc_inv a b (p4523 a b)
theorem p4525 : (c1501 a b) * TCGen.eval a b TCGen.a = (c1502 a b) := rfl
theorem p4527 : (c1502 a b) * TCGen.eval a b TCGen.b = (c1503 a b) := rfl
theorem p4528 : (c1503 a b) * TCGen.eval a b TCGen.B = (c1502 a b) := tc_inv a b (p4527 a b)
theorem p4529 : (c1503 a b) * TCGen.eval a b TCGen.A = (c1504 a b) := rfl
theorem p4530 : (c1504 a b) * TCGen.eval a b TCGen.a = (c1503 a b) := tc_inv a b (p4529 a b)
theorem p4531 : (c1504 a b) * TCGen.eval a b TCGen.B = (c1505 a b) := rfl
theorem p4532 : (c1505 a b) * TCGen.eval a b TCGen.b = (c1504 a b) := tc_inv a b (p4531 a b)
theorem p4533 : (c1505 a b) * TCGen.eval a b TCGen.a = (c1330 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p50 a b)) (p52 a b)) (p1522 a b)) (p1547 a b)) (p1540 a b)) (p1590 a b)) (p4521 a b)) (p4523 a b)) (p4525 a b)) (p4527 a b)) (p4529 a b)) (p4531 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p2473 a b)) (p3644 a b)) (p4218 a b)) rfl
theorem p4534 : (c1330 a b) * TCGen.eval a b TCGen.A = (c1505 a b) := tc_inv a b (p4533 a b)
theorem p4535 : (c553 a b) * TCGen.eval a b TCGen.b = (c1506 a b) := rfl
theorem p4536 : (c1506 a b) * TCGen.eval a b TCGen.B = (c553 a b) := tc_inv a b (p4535 a b)
theorem p4537 : (c1506 a b) * TCGen.eval a b TCGen.b = (c1507 a b) := rfl
theorem p4538 : (c1507 a b) * TCGen.eval a b TCGen.B = (c1506 a b) := tc_inv a b (p4537 a b)
theorem p4539 : (c1507 a b) * TCGen.eval a b TCGen.b = (c1508 a b) := rfl
theorem p4540 : (c1508 a b) * TCGen.eval a b TCGen.B = (c1507 a b) := tc_inv a b (p4539 a b)
theorem p4541 : (c1508 a b) * TCGen.eval a b TCGen.a = (c1509 a b) := rfl
theorem p4542 : (c1509 a b) * TCGen.eval a b TCGen.A = (c1508 a b) := tc_inv a b (p4541 a b)
theorem p4543 : (c1509 a b) * TCGen.eval a b TCGen.b = (c1510 a b) := rfl
theorem p4544 : (c1510 a b) * TCGen.eval a b TCGen.B = (c1509 a b) := tc_inv a b (p4543 a b)
theorem p4545 : (c1510 a b) * TCGen.eval a b TCGen.b = (c839 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p50 a b)) (p52 a b)) (p1225 a b)) (p4418 a b)) (p4404 a b)) (p4535 a b)) (p4537 a b)) (p4539 a b)) (p4541 a b)) (p4543 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p3545 a b)) (p3953 a b)) (p4211 a b)) (p2471 a b)) (p2469 a b)) rfl
theorem p4546 : (c839 a b) * TCGen.eval a b TCGen.B = (c1510 a b) := tc_inv a b (p4545 a b)
theorem p4547 : (c751 a b) * TCGen.eval a b TCGen.B = (c748 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p50 a b)) (p1197 a b)) (p4419 a b)) (p1224 a b)) (p54 a b)) (p25 a b)) (p1790 a b)) (p331 a b)) (p1491 a b)) (p2214 a b)) (p2216 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c21 a b)) (p2473 a b)) (p4210 a b)) (p3954 a b)) (p4262 a b)) rfl
theorem p4548 : (c751 a b) = (c749 a b) := tc_col_i a b (p4547 a b) (p2210 a b) rfl
theorem p4549 : (c749 a b) = (c751 a b) := tc_sym (p4548 a b)
theorem p4550 : (c751 a b) = (c749 a b) := tc_sym (p4549 a b)
theorem p4551 : (c749 a b) = (c751 a b) := tc_sym (p4550 a b)
theorem p4552 : (c736 a b) = (c733 a b) := tc_col a b (p4551 a b) (p2212 a b) (p2218 a b)
theorem p4553 : (c733 a b) = (c736 a b) := tc_sym (p4552 a b)
theorem p4554 : (c736 a b) = (c733 a b) := tc_sym (p4553 a b)
theorem p4555 : (c749 a b) = (c751 a b) := tc_sym (p4550 a b)
theorem p4556 : (c749 a b) * TCGen.eval a b TCGen.b = (c750 a b) := tc_cong a b (p4555 a b) (p2217 a b) rfl
theorem p4557 : (c750 a b) * TCGen.eval a b TCGen.B = (c749 a b) := tc_inv a b (p4556 a b)
theorem p4558 : (c733 a b) = (c736 a b) := tc_sym (p4554 a b)
theorem p4559 : (c733 a b) * TCGen.eval a b TCGen.A = (c749 a b) := tc_cong a b (p4558 a b) (p2213 a b) rfl
theorem p4560 : (c749 a b) * TCGen.eval a b TCGen.a = (c733 a b) := tc_inv a b (p4559 a b)
theorem p4561 : (c733 a b) = (c736 a b) := tc_sym (p4554 a b)
theorem p4562 : (c732 a b) = (c610 a b) := tc_col a b (p4561 a b) (p2166 a b) (p2176 a b)
theorem p4563 : (c610 a b) = (c732 a b) := tc_sym (p4562 a b)
theorem p4564 : (c732 a b) = (c610 a b) := tc_sym (p4563 a b)
theorem p4565 : (c733 a b) = (c736 a b) := tc_sym (p4554 a b)
theorem p4566 : (c225 a b) = (c1385 a b) := tc_col a b (p4565 a b) (p2167 a b) (p4270 a b)
theorem p4567 : (c1385 a b) = (c225 a b) := tc_sym (p4566 a b)
theorem p4568 : (c610 a b) = (c732 a b) := tc_sym (p4564 a b)
theorem p4569 : (c608 a b) = (c731 a b) := tc_col a b (p4568 a b) (p1845 a b) (p2164 a b)
theorem p4570 : (c731 a b) = (c608 a b) := tc_sym (p4569 a b)
theorem p4571 : (c610 a b) = (c732 a b) := tc_sym (p4564 a b)
theorem p4572 : (c610 a b) * TCGen.eval a b TCGen.B = (c733 a b) := tc_cong a b (p4571 a b) (p2165 a b) rfl
theorem p4573 : (c733 a b) * TCGen.eval a b TCGen.b = (c610 a b) := tc_inv a b (p4572 a b)
theorem p4574 : (c225 a b) = (c1385 a b) := tc_sym (p4567 a b)
theorem p4575 : (c225 a b) * TCGen.eval a b TCGen.A = (c1384 a b) := tc_cong a b (p4574 a b) (p4142 a b) rfl
theorem p4576 : (c1384 a b) * TCGen.eval a b TCGen.a = (c225 a b) := tc_inv a b (p4575 a b)
theorem p4577 : (c608 a b) = (c731 a b) := tc_sym (p4570 a b)
theorem p4578 : (c737 a b) = (c730 a b) := tc_col a b (p4577 a b) (p2178 a b) (p2162 a b)
theorem p4579 : (c730 a b) = (c737 a b) := tc_sym (p4578 a b)
theorem p4580 : (c737 a b) = (c730 a b) := tc_sym (p4579 a b)
theorem p4581 : (c730 a b) = (c737 a b) := tc_sym (p4580 a b)
theorem p4582 : (c730 a b) * TCGen.eval a b TCGen.B = (c608 a b) := tc_cong a b (p4581 a b) (p2179 a b) rfl
theorem p4583 : (c608 a b) * TCGen.eval a b TCGen.b = (c730 a b) := tc_inv a b (p4582 a b)
theorem p4584 : (c1423 a b) * TCGen.eval a b TCGen.B = (c1511 a b) := rfl
theorem p4585 : (c1511 a b) * TCGen.eval a b TCGen.b = (c1423 a b) := tc_inv a b (p4584 a b)
theorem p4587 : (c1425 a b) * TCGen.eval a b TCGen.b = (c1512 a b) := rfl
theorem p4588 : (c1512 a b) * TCGen.eval a b TCGen.B = (c1425 a b) := tc_inv a b (p4587 a b)
theorem p4590 : (c1220 a b) * TCGen.eval a b TCGen.a = (c1513 a b) := rfl
theorem p4591 : (c1513 a b) * TCGen.eval a b TCGen.A = (c1220 a b) := tc_inv a b (p4590 a b)
theorem p4592 : (c1513 a b) * TCGen.eval a b TCGen.a = (c432 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1531 a b)) (p3537 a b)) (p3660 a b)) (p3662 a b)) (p3664 a b)) (p3666 a b)) (p4590 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1197 a b)) (p1195 a b)) (p1193 a b)) (p1191 a b)) rfl
theorem p4593 : (c432 a b) * TCGen.eval a b TCGen.A = (c1513 a b) := tc_inv a b (p4592 a b)
theorem p4594 : (c1401 a b) * TCGen.eval a b TCGen.A = (c1514 a b) := rfl
theorem p4595 : (c1514 a b) * TCGen.eval a b TCGen.a = (c1401 a b) := tc_inv a b (p4594 a b)
theorem p4596 : (c1514 a b) * TCGen.eval a b TCGen.a = (c1392 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1531 a b)) (p2313 a b)) (p2315 a b)) (p2316 a b)) (p4182 a b)) (p4594 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1531 a b)) (p1631 a b)) (p1633 a b)) (p1634 a b)) (p4160 a b)) rfl
theorem p4597 : (c1401 a b) = (c1392 a b) := tc_col a b rfl (p4595 a b) (p4596 a b)
theorem p4598 : (c1392 a b) = (c1401 a b) := tc_sym (p4597 a b)
theorem p4599 : (c1401 a b) = (c1392 a b) := tc_sym (p4598 a b)
theorem p4600 : (c1392 a b) = (c1401 a b) := tc_sym (p4599 a b)
theorem p4601 : (c1488 a b) = (c1480 a b) := tc_col a b (p4600 a b) (p4493 a b) (p4475 a b)
theorem p4602 : (c1480 a b) = (c1488 a b) := tc_sym (p4601 a b)
theorem p4603 : (c1488 a b) = (c1480 a b) := tc_sym (p4602 a b)
theorem p4604 : (c1392 a b) = (c1401 a b) := tc_sym (p4599 a b)
theorem p4605 : (c1392 a b) * TCGen.eval a b TCGen.A = (c1514 a b) := tc_cong a b (p4604 a b) (p4594 a b) rfl
theorem p4606 : (c1514 a b) * TCGen.eval a b TCGen.a = (c1392 a b) := tc_inv a b (p4605 a b)
theorem p4607 : (c1392 a b) = (c1401 a b) := tc_sym (p4599 a b)
theorem p4608 : (c1391 a b) = (c786 a b) := tc_col a b (p4607 a b) (p4158 a b) (p4183 a b)
theorem p4609 : (c786 a b) = (c1391 a b) := tc_sym (p4608 a b)
theorem p4610 : (c1391 a b) = (c786 a b) := tc_sym (p4609 a b)
theorem p4611 : (c1480 a b) = (c1488 a b) := tc_sym (p4603 a b)
theorem p4612 : (c1481 a b) = (c1489 a b) := tc_col a b (p4611 a b) (p4477 a b) (p4495 a b)
theorem p4613 : (c1489 a b) = (c1481 a b) := tc_sym (p4612 a b)
theorem p4614 : (c1480 a b) = (c1488 a b) := tc_sym (p4603 a b)
theorem p4615 : (c1480 a b) * TCGen.eval a b TCGen.A = (c1392 a b) := tc_cong a b (p4614 a b) (p4494 a b) rfl
theorem p4616 : (c1392 a b) * TCGen.eval a b TCGen.a = (c1480 a b) := tc_inv a b (p4615 a b)
theorem p4617 : (c786 a b) = (c1391 a b) := tc_sym (p4610 a b)
theorem p4618 : (c787 a b) = (c1390 a b) := tc_col a b (p4617 a b) (p2315 a b) (p4156 a b)
theorem p4619 : (c1390 a b) = (c787 a b) := tc_sym (p4618 a b)
theorem p4620 : (c786 a b) = (c1391 a b) := tc_sym (p4610 a b)
theorem p4621 : (c786 a b) * TCGen.eval a b TCGen.b = (c1392 a b) := tc_cong a b (p4620 a b) (p4157 a b) rfl
theorem p4622 : (c1392 a b) * TCGen.eval a b TCGen.B = (c786 a b) := tc_inv a b (p4621 a b)
theorem p4623 : (c1481 a b) = (c1489 a b) := tc_sym (p4613 a b)
theorem p4624 : (c1481 a b) * TCGen.eval a b TCGen.B = (c1490 a b) := tc_cong a b (p4623 a b) (p4497 a b) rfl
theorem p4625 : (c1490 a b) * TCGen.eval a b TCGen.b = (c1481 a b) := tc_inv a b (p4624 a b)
theorem p4626 : (c787 a b) = (c1390 a b) := tc_sym (p4619 a b)
theorem p4627 : (c788 a b) = (c1389 a b) := tc_col a b (p4626 a b) (p2317 a b) (p4154 a b)
theorem p4628 : (c1389 a b) = (c788 a b) := tc_sym (p4627 a b)
theorem p4629 : (c788 a b) = (c1389 a b) := tc_sym (p4628 a b)
theorem p4630 : (c788 a b) * TCGen.eval a b TCGen.B = (c220 a b) := tc_cong a b (p4629 a b) (p4152 a b) rfl
theorem p4631 : (c220 a b) * TCGen.eval a b TCGen.b = (c788 a b) := tc_inv a b (p4630 a b)
theorem p4632 : (c1480 a b) * TCGen.eval a b TCGen.b = (c1515 a b) := rfl
theorem p4633 : (c1515 a b) * TCGen.eval a b TCGen.B = (c1480 a b) := tc_inv a b (p4632 a b)
theorem p4634 : (c1515 a b) * TCGen.eval a b TCGen.b = (c1516 a b) := rfl
theorem p4636 : (c1516 a b) * TCGen.eval a b TCGen.a = (c856 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1531 a b)) (p2313 a b)) (p4621 a b)) (p4616 a b)) (p4632 a b)) (p4634 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1197 a b)) (p4419 a b)) (p1354 a b)) (p4438 a b)) (p2509 a b)) rfl
theorem p4637 : (c856 a b) * TCGen.eval a b TCGen.A = (c1516 a b) := tc_inv a b (p4636 a b)
theorem p4638 : (c1480 a b) * TCGen.eval a b TCGen.B = (c1517 a b) := rfl
theorem p4639 : (c1517 a b) * TCGen.eval a b TCGen.b = (c1480 a b) := tc_inv a b (p4638 a b)
theorem p4640 : (c1517 a b) * TCGen.eval a b TCGen.B = (c1516 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1531 a b)) (p1631 a b)) (p4160 a b)) (p4616 a b)) (p4638 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p52 a b)) (p1225 a b)) (p1354 a b)) (p2286 a b)) (p2506 a b)) (p4637 a b)) rfl
theorem p4641 : (c1516 a b) * TCGen.eval a b TCGen.b = (c1517 a b) := tc_inv a b (p4640 a b)
theorem p4642 : (c1331 a b) * TCGen.eval a b TCGen.a = (c1518 a b) := rfl
theorem p4643 : (c1518 a b) * TCGen.eval a b TCGen.A = (c1331 a b) := tc_inv a b (p4642 a b)
theorem p4644 : (c1518 a b) * TCGen.eval a b TCGen.b = (c1519 a b) := rfl
theorem p4646 : (c1519 a b) * TCGen.eval a b TCGen.a = (c1520 a b) := rfl
theorem p4648 : (c1520 a b) * TCGen.eval a b TCGen.a = (c1521 a b) := rfl
theorem p4650 : (c1521 a b) * TCGen.eval a b TCGen.a = (c1522 a b) := rfl
theorem p4651 : (c1522 a b) * TCGen.eval a b TCGen.A = (c1521 a b) := tc_inv a b (p4650 a b)
theorem p4652 : (c1522 a b) * TCGen.eval a b TCGen.b = (c1523 a b) := rfl
theorem p4653 : (c1523 a b) * TCGen.eval a b TCGen.B = (c1522 a b) := tc_inv a b (p4652 a b)
theorem p4654 : (c1523 a b) * TCGen.eval a b TCGen.a = (c433 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1531 a b)) (p3537 a b)) (p48 a b)) (p2473 a b)) (p3644 a b)) (p3963 a b)) (p4642 a b)) (p4644 a b)) (p4646 a b)) (p4648 a b)) (p4650 a b)) (p4652 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1197 a b)) (p1195 a b)) (p1193 a b)) rfl
theorem p4655 : (c433 a b) * TCGen.eval a b TCGen.A = (c1523 a b) := tc_inv a b (p4654 a b)
theorem p4656 : (c1268 a b) * TCGen.eval a b TCGen.A = (c1524 a b) := rfl
theorem p4657 : (c1524 a b) * TCGen.eval a b TCGen.a = (c1268 a b) := tc_inv a b (p4656 a b)
theorem p4658 : (c1268 a b) * TCGen.eval a b TCGen.a = (c1525 a b) := rfl
theorem p4659 : (c1525 a b) * TCGen.eval a b TCGen.A = (c1268 a b) := tc_inv a b (p4658 a b)
theorem p4660 : (c1525 a b) * TCGen.eval a b TCGen.b = (c1526 a b) := rfl
theorem p4661 : (c1526 a b) * TCGen.eval a b TCGen.B = (c1525 a b) := tc_inv a b (p4660 a b)
theorem p4662 : (c1526 a b) * TCGen.eval a b TCGen.A = (c1527 a b) := rfl
theorem p4663 : (c1527 a b) * TCGen.eval a b TCGen.a = (c1526 a b) := tc_inv a b (p4662 a b)
theorem p4664 : (c1527 a b) * TCGen.eval a b TCGen.a = (c559 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1531 a b)) (p3537 a b)) (p3660 a b)) (p3780 a b)) (p3781 a b)) (p3662 a b)) (p3797 a b)) (p4656 a b)) (p4657 a b)) (p4658 a b)) (p4660 a b)) (p4662 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1531 a b)) (p1631 a b)) (p1633 a b)) rfl
theorem p4665 : (c1526 a b) = (c559 a b) := tc_col a b rfl (p4663 a b) (p4664 a b)
theorem p4666 : (c559 a b) = (c1526 a b) := tc_sym (p4665 a b)
theorem p4667 : (c1526 a b) = (c559 a b) := tc_sym (p4666 a b)
theorem p4668 : (c559 a b) = (c1526 a b) := tc_sym (p4667 a b)
theorem p4669 : (c559 a b) * TCGen.eval a b TCGen.A = (c1527 a b) := tc_cong a b (p4668 a b) (p4662 a b) rfl
theorem p4670 : (c1527 a b) * TCGen.eval a b TCGen.a = (c559 a b) := tc_inv a b (p4669 a b)
theorem p4671 : (c559 a b) = (c1526 a b) := tc_sym (p4667 a b)
theorem p4672 : (c559 a b) * TCGen.eval a b TCGen.B = (c1525 a b) := tc_cong a b (p4671 a b) (p4661 a b) rfl
theorem p4673 : (c1525 a b) * TCGen.eval a b TCGen.b = (c559 a b) := tc_inv a b (p4672 a b)
theorem p4674 : (c1198 a b) * TCGen.eval a b TCGen.b = (c1528 a b) := rfl
theorem p4675 : (c1528 a b) * TCGen.eval a b TCGen.B = (c1198 a b) := tc_inv a b (p4674 a b)
theorem p4676 : (c1528 a b) * TCGen.eval a b TCGen.b = (c1529 a b) := rfl
theorem p4678 : (c1529 a b) * TCGen.eval a b TCGen.a = (c1530 a b) := rfl
theorem p4680 : (c1530 a b) * TCGen.eval a b TCGen.a = (c1531 a b) := rfl
theorem p4681 : (c1531 a b) * TCGen.eval a b TCGen.A = (c1530 a b) := tc_inv a b (p4680 a b)
theorem p4682 : (c1531 a b) * TCGen.eval a b TCGen.b = (c1532 a b) := rfl
theorem p4683 : (c1532 a b) * TCGen.eval a b TCGen.B = (c1531 a b) := tc_inv a b (p4682 a b)
theorem p4684 : (c1532 a b) * TCGen.eval a b TCGen.b = (c484 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1531 a b)) (p3537 a b)) (p3660 a b)) (p3789 a b)) (p3559 a b)) (p3561 a b)) (p4674 a b)) (p4676 a b)) (p4678 a b)) (p4680 a b)) (p4682 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1197 a b)) (p4419 a b)) (p1354 a b)) (p1352 a b)) rfl
theorem p4685 : (c484 a b) * TCGen.eval a b TCGen.B = (c1532 a b) := tc_inv a b (p4684 a b)
theorem p4686 : (c1199 a b) * TCGen.eval a b TCGen.B = (c1533 a b) := rfl
theorem p4687 : (c1533 a b) * TCGen.eval a b TCGen.b = (c1199 a b) := tc_inv a b (p4686 a b)
theorem p4688 : (c1533 a b) * TCGen.eval a b TCGen.a = (c1534 a b) := rfl
theorem p4690 : (c1534 a b) * TCGen.eval a b TCGen.a = (c1535 a b) := rfl
theorem p4691 : (c1535 a b) * TCGen.eval a b TCGen.A = (c1534 a b) := tc_inv a b (p4690 a b)
theorem p4692 : (c1535 a b) * TCGen.eval a b TCGen.B = (c483 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1531 a b)) (p3537 a b)) (p47 a b)) (p3557 a b)) (p3559 a b)) (p3561 a b)) (p3563 a b)) (p4686 a b)) (p4688 a b)) (p4690 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p52 a b)) (p1225 a b)) (p1354 a b)) (p1352 a b)) (p1350 a b)) rfl
theorem p4693 : (c483 a b) * TCGen.eval a b TCGen.b = (c1535 a b) := tc_inv a b (p4692 a b)
theorem p4694 : (c1309 a b) * TCGen.eval a b TCGen.B = (c1536 a b) := rfl
theorem p4695 : (c1536 a b) * TCGen.eval a b TCGen.b = (c1309 a b) := tc_inv a b (p4694 a b)
theorem p4696 : (c1536 a b) * TCGen.eval a b TCGen.a = (c1537 a b) := rfl
theorem p4697 : (c1537 a b) * TCGen.eval a b TCGen.A = (c1536 a b) := tc_inv a b (p4696 a b)
theorem p4698 : (c1537 a b) * TCGen.eval a b TCGen.b = (c1538 a b) := rfl
theorem p4699 : (c1538 a b) * TCGen.eval a b TCGen.B = (c1537 a b) := tc_inv a b (p4698 a b)
theorem p4700 : (c1538 a b) * TCGen.eval a b TCGen.a = (c1539 a b) := rfl
theorem p4701 : (c1539 a b) * TCGen.eval a b TCGen.A = (c1538 a b) := tc_inv a b (p4700 a b)
theorem p4702 : (c1539 a b) * TCGen.eval a b TCGen.B = (c1540 a b) := rfl
theorem p4703 : (c1540 a b) * TCGen.eval a b TCGen.b = (c1539 a b) := tc_inv a b (p4702 a b)
theorem p4704 : (c1540 a b) * TCGen.eval a b TCGen.a = (c1541 a b) := rfl
theorem p4705 : (c1541 a b) * TCGen.eval a b TCGen.A = (c1540 a b) := tc_inv a b (p4704 a b)
theorem p4706 : (c1541 a b) * TCGen.eval a b TCGen.b = (c1542 a b) := rfl
theorem p4707 : (c1542 a b) * TCGen.eval a b TCGen.B = (c1541 a b) := tc_inv a b (p4706 a b)
theorem p4708 : (c1542 a b) * TCGen.eval a b TCGen.a = (c526 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1531 a b)) (p2313 a b)) (p3911 a b)) (p4694 a b)) (p4696 a b)) (p4698 a b)) (p4700 a b)) (p4702 a b)) (p4704 a b)) (p4706 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p52 a b)) (p1522 a b)) (p1547 a b)) (p142 a b)) (p1552 a b)) rfl
theorem p4709 : (c526 a b) * TCGen.eval a b TCGen.A = (c1542 a b) := tc_inv a b (p4708 a b)
theorem p4710 : (c1207 a b) * TCGen.eval a b TCGen.b = (c1543 a b) := rfl
theorem p4711 : (c1543 a b) * TCGen.eval a b TCGen.B = (c1207 a b) := tc_inv a b (p4710 a b)
theorem p4712 : (c1543 a b) * TCGen.eval a b TCGen.A = (c1544 a b) := rfl
theorem p4713 : (c1544 a b) * TCGen.eval a b TCGen.a = (c1543 a b) := tc_inv a b (p4712 a b)
theorem p4714 : (c1544 a b) * TCGen.eval a b TCGen.b = (c1545 a b) := rfl
theorem p4715 : (c1545 a b) * TCGen.eval a b TCGen.B = (c1544 a b) := tc_inv a b (p4714 a b)
theorem p4716 : (c1545 a b) * TCGen.eval a b TCGen.a = (c1546 a b) := rfl
theorem p4717 : (c1546 a b) * TCGen.eval a b TCGen.A = (c1545 a b) := tc_inv a b (p4716 a b)
theorem p4718 : (c1546 a b) * TCGen.eval a b TCGen.b = (c1547 a b) := rfl
theorem p4719 : (c1547 a b) * TCGen.eval a b TCGen.B = (c1546 a b) := tc_inv a b (p4718 a b)
theorem p4720 : (c1547 a b) * TCGen.eval a b TCGen.A = (c1548 a b) := rfl
theorem p4721 : (c1548 a b) * TCGen.eval a b TCGen.a = (c1547 a b) := tc_inv a b (p4720 a b)
theorem p4722 : (c1548 a b) * TCGen.eval a b TCGen.b = (c1424 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1531 a b)) (p2313 a b)) (p2315 a b)) (p3877 a b)) (p3628 a b)) (p4710 a b)) (p4712 a b)) (p4714 a b)) (p4716 a b)) (p4718 a b)) (p4720 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1197 a b)) (p4404 a b)) (p4406 a b)) (p4282 a b)) rfl
theorem p4723 : (c1424 a b) * TCGen.eval a b TCGen.B = (c1548 a b) := tc_inv a b (p4722 a b)
theorem p4724 : (c1317 a b) * TCGen.eval a b TCGen.b = (c579 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1531 a b)) (p2313 a b)) (p4621 a b)) (p4159 a b)) (p1635 a b)) (p3929 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1197 a b)) (p4419 a b)) (p1224 a b)) (p1522 a b)) (p1547 a b)) (p1582 a b)) (p1009 a b)) (p1537 a b)) (p1681 a b)) rfl
theorem p4725 : (c579 a b) * TCGen.eval a b TCGen.B = (c1317 a b) := tc_inv a b (p4724 a b)
theorem p4726 : (c1536 a b) * TCGen.eval a b TCGen.B = (c1549 a b) := rfl
theorem p4727 : (c1549 a b) * TCGen.eval a b TCGen.b = (c1536 a b) := tc_inv a b (p4726 a b)
theorem p4728 : (c1549 a b) * TCGen.eval a b TCGen.B = (c1550 a b) := rfl
theorem p4729 : (c1550 a b) * TCGen.eval a b TCGen.b = (c1549 a b) := tc_inv a b (p4728 a b)
theorem p4730 : (c1550 a b) * TCGen.eval a b TCGen.a = (c1551 a b) := rfl
theorem p4731 : (c1551 a b) * TCGen.eval a b TCGen.A = (c1550 a b) := tc_inv a b (p4730 a b)
theorem p4732 : (c1551 a b) * TCGen.eval a b TCGen.B = (c1552 a b) := rfl
theorem p4733 : (c1552 a b) * TCGen.eval a b TCGen.b = (c1551 a b) := tc_inv a b (p4732 a b)
theorem p4734 : (c1552 a b) * TCGen.eval a b TCGen.B = (c1553 a b) := rfl
theorem p4735 : (c1553 a b) * TCGen.eval a b TCGen.b = (c1552 a b) := tc_inv a b (p4734 a b)
theorem p4736 : (c1553 a b) * TCGen.eval a b TCGen.B = (c434 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p1531 a b)) (p1631 a b)) (p4160 a b)) (p4622 a b)) (p3911 a b)) (p4694 a b)) (p4726 a b)) (p4728 a b)) (p4730 a b)) (p4732 a b)) (p4734 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c22 a b)) (p52 a b)) (p1225 a b)) (p4418 a b)) (p1195 a b)) rfl
theorem p4737 : (c434 a b) * TCGen.eval a b TCGen.b = (c1553 a b) := tc_inv a b (p4736 a b)
theorem p4738 : (c1479 a b) * TCGen.eval a b TCGen.a = (c1554 a b) := rfl
theorem p4739 : (c1554 a b) * TCGen.eval a b TCGen.A = (c1479 a b) := tc_inv a b (p4738 a b)
theorem p4741 : (c1479 a b) * TCGen.eval a b TCGen.B = (c1555 a b) := rfl
theorem p4742 : (c1555 a b) * TCGen.eval a b TCGen.b = (c1479 a b) := tc_inv a b (p4741 a b)
theorem p4744 : (c1310 a b) * TCGen.eval a b TCGen.b = (c1556 a b) := rfl
theorem p4745 : (c1556 a b) * TCGen.eval a b TCGen.B = (c1310 a b) := tc_inv a b (p4744 a b)
theorem p4747 : (c793 a b) * TCGen.eval a b TCGen.a = (c1555 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c23 a b)) (p54 a b)) (p334 a b)) (p332 a b)) (p1904 a b)) (p1906 a b)) (p2329 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c23 a b)) (p53 a b)) (p1197 a b)) (p1195 a b)) (p4474 a b)) (p4741 a b)) rfl
theorem p4748 : (c1555 a b) * TCGen.eval a b TCGen.A = (c793 a b) := tc_inv a b (p4747 a b)
theorem p4749 : (c798 a b) * TCGen.eval a b TCGen.a = (c1552 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c23 a b)) (p54 a b)) (p25 a b)) (p1790 a b)) (p1904 a b)) (p2184 a b)) (p2342 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c23 a b)) (p1225 a b)) (p4418 a b)) (p1195 a b)) (p4737 a b)) (p4735 a b)) rfl
theorem p4751 : (c589 a b) * TCGen.eval a b TCGen.a = (c1557 a b) := rfl
theorem p4753 : (c1557 a b) * TCGen.eval a b TCGen.b = (c1558 a b) := rfl
theorem p4755 : (c1558 a b) * TCGen.eval a b TCGen.a = (c1527 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c23 a b)) (p54 a b)) (p26 a b)) (p120 a b)) (p1006 a b)) (p1557 a b)) (p1705 a b)) (p4751 a b)) (p4753 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c23 a b)) (p53 a b)) (p51 a b)) (p49 a b)) (p3536 a b)) (p1631 a b)) (p1633 a b)) (p4669 a b)) rfl
theorem p4757 : (c298 a b) * TCGen.eval a b TCGen.a = (c1559 a b) := rfl
theorem p4759 : (c1559 a b) * TCGen.eval a b TCGen.B = (c1560 a b) := rfl
theorem p4761 : (c1560 a b) * TCGen.eval a b TCGen.a = (c1561 a b) := rfl
theorem p4763 : (c1561 a b) * TCGen.eval a b TCGen.a = (c1562 a b) := rfl
theorem p4765 : (c1562 a b) * TCGen.eval a b TCGen.a = (c1563 a b) := rfl
theorem p4766 : (c1563 a b) * TCGen.eval a b TCGen.A = (c1562 a b) := tc_inv a b (p4765 a b)
theorem p4767 : (c1563 a b) * TCGen.eval a b TCGen.B = (c1564 a b) := rfl
theorem p4768 : (c1564 a b) * TCGen.eval a b TCGen.b = (c1563 a b) := tc_inv a b (p4767 a b)
theorem p4769 : (c1564 a b) * TCGen.eval a b TCGen.a = (c484 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c23 a b)) (p54 a b)) (p26 a b)) (p120 a b)) (p1547 a b)) (p1540 a b)) (p786 a b)) (p4757 a b)) (p4759 a b)) (p4761 a b)) (p4763 a b)) (p4765 a b)) (p4767 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c23 a b)) (p1225 a b)) (p1354 a b)) (p1352 a b)) rfl
theorem p4770 : (c484 a b) * TCGen.eval a b TCGen.A = (c1564 a b) := tc_inv a b (p4769 a b)
theorem p4771 : (c750 a b) * TCGen.eval a b TCGen.a = (c1565 a b) := rfl
theorem p4772 : (c1565 a b) * TCGen.eval a b TCGen.A = (c750 a b) := tc_inv a b (p4771 a b)
theorem p4773 : (c1565 a b) * TCGen.eval a b TCGen.b = (c1566 a b) := rfl
theorem p4774 : (c1566 a b) * TCGen.eval a b TCGen.B = (c1565 a b) := tc_inv a b (p4773 a b)
theorem p4775 : (c1566 a b) * TCGen.eval a b TCGen.a = (c1567 a b) := rfl
theorem p4776 : (c1567 a b) * TCGen.eval a b TCGen.A = (c1566 a b) := tc_inv a b (p4775 a b)
theorem p4777 : (c1567 a b) * TCGen.eval a b TCGen.B = (c1568 a b) := rfl
theorem p4778 : (c1568 a b) * TCGen.eval a b TCGen.b = (c1567 a b) := tc_inv a b (p4777 a b)
theorem p4779 : (c1568 a b) * TCGen.eval a b TCGen.a = (c1569 a b) := rfl
theorem p4780 : (c1569 a b) * TCGen.eval a b TCGen.A = (c1568 a b) := tc_inv a b (p4779 a b)
theorem p4781 : (c1569 a b) * TCGen.eval a b TCGen.b = (c1570 a b) := rfl
theorem p4782 : (c1570 a b) * TCGen.eval a b TCGen.B = (c1569 a b) := tc_inv a b (p4781 a b)
theorem p4783 : (c1570 a b) * TCGen.eval a b TCGen.a = (c1571 a b) := rfl
theorem p4784 : (c1571 a b) * TCGen.eval a b TCGen.A = (c1570 a b) := tc_inv a b (p4783 a b)
theorem p4785 : (c1571 a b) * TCGen.eval a b TCGen.B = (c1572 a b) := rfl
theorem p4786 : (c1572 a b) * TCGen.eval a b TCGen.b = (c1571 a b) := tc_inv a b (p4785 a b)
theorem p4787 : (c1572 a b) * TCGen.eval a b TCGen.a = (c857 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c23 a b)) (p54 a b)) (p334 a b)) (p1491 a b)) (p2214 a b)) (p4771 a b)) (p4773 a b)) (p4775 a b)) (p4777 a b)) (p4779 a b)) (p4781 a b)) (p4783 a b)) (p4785 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c23 a b)) (p1225 a b)) (p1354 a b)) (p4438 a b)) rfl
theorem p4788 : (c857 a b) * TCGen.eval a b TCGen.A = (c1572 a b) := tc_inv a b (p4787 a b)
theorem p4789 : (c534 a b) * TCGen.eval a b TCGen.b = (c1573 a b) := rfl
theorem p4791 : (c1573 a b) * TCGen.eval a b TCGen.A = (c1574 a b) := rfl
theorem p4792 : (c1574 a b) * TCGen.eval a b TCGen.a = (c1573 a b) := tc_inv a b (p4791 a b)
theorem p4793 : (c1574 a b) * TCGen.eval a b TCGen.b = (c1575 a b) := rfl
theorem p4794 : (c1575 a b) * TCGen.eval a b TCGen.B = (c1574 a b) := tc_inv a b (p4793 a b)
theorem p4795 : (c1575 a b) * TCGen.eval a b TCGen.a = (c1576 a b) := rfl
theorem p4796 : (c1576 a b) * TCGen.eval a b TCGen.A = (c1575 a b) := tc_inv a b (p4795 a b)
theorem p4797 : (c1576 a b) * TCGen.eval a b TCGen.b = (c1577 a b) := rfl
theorem p4798 : (c1577 a b) * TCGen.eval a b TCGen.B = (c1576 a b) := tc_inv a b (p4797 a b)
theorem p4799 : (c1577 a b) * TCGen.eval a b TCGen.A = (c1525 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c23 a b)) (p54 a b)) (p334 a b)) (p1336 a b)) (p1334 a b)) (p1489 a b)) (p4789 a b)) (p4791 a b)) (p4793 a b)) (p4795 a b)) (p4797 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c23 a b)) (p53 a b)) (p1531 a b)) (p1631 a b)) (p1633 a b)) (p4672 a b)) rfl
theorem p4800 : (c1525 a b) * TCGen.eval a b TCGen.a = (c1577 a b) := tc_inv a b (p4799 a b)
theorem p4801 : (c528 a b) * TCGen.eval a b TCGen.a = (c1578 a b) := rfl
theorem p4802 : (c1578 a b) * TCGen.eval a b TCGen.A = (c528 a b) := tc_inv a b (p4801 a b)
theorem p4803 : (c1578 a b) * TCGen.eval a b TCGen.b = (c1579 a b) := rfl
theorem p4804 : (c1579 a b) * TCGen.eval a b TCGen.B = (c1578 a b) := tc_inv a b (p4803 a b)
theorem p4805 : (c1579 a b) * TCGen.eval a b TCGen.A = (c1580 a b) := rfl
theorem p4806 : (c1580 a b) * TCGen.eval a b TCGen.a = (c1579 a b) := tc_inv a b (p4805 a b)
theorem p4807 : (c1580 a b) * TCGen.eval a b TCGen.B = (c1581 a b) := rfl
theorem p4808 : (c1581 a b) * TCGen.eval a b TCGen.b = (c1580 a b) := tc_inv a b (p4807 a b)
theorem p4809 : (c1581 a b) * TCGen.eval a b TCGen.a = (c1582 a b) := rfl
theorem p4810 : (c1582 a b) * TCGen.eval a b TCGen.A = (c1581 a b) := tc_inv a b (p4809 a b)
theorem p4811 : (c1582 a b) * TCGen.eval a b TCGen.b = (c1583 a b) := rfl
theorem p4812 : (c1583 a b) * TCGen.eval a b TCGen.B = (c1582 a b) := tc_inv a b (p4811 a b)
theorem p4813 : (c1583 a b) * TCGen.eval a b TCGen.A = (c1584 a b) := rfl
theorem p4814 : (c1584 a b) * TCGen.eval a b TCGen.a = (c1583 a b) := tc_inv a b (p4813 a b)
theorem p4815 : (c1584 a b) * TCGen.eval a b TCGen.B = (c1585 a b) := rfl
theorem p4816 : (c1585 a b) * TCGen.eval a b TCGen.b = (c1584 a b) := tc_inv a b (p4815 a b)
theorem p4817 : (c1585 a b) * TCGen.eval a b TCGen.a = (c1469 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c23 a b)) (p54 a b)) (p334 a b)) (p1336 a b)) (p1809 a b)) (p4801 a b)) (p4803 a b)) (p4805 a b)) (p4807 a b)) (p4809 a b)) (p4811 a b)) (p4813 a b)) (p4815 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c23 a b)) (p1225 a b)) (p1561 a b)) (p4447 a b)) rfl
theorem p4818 : (c1469 a b) * TCGen.eval a b TCGen.A = (c1585 a b) := tc_inv a b (p4817 a b)
theorem p4819 : (c349 a b) * TCGen.eval a b TCGen.a = (c24 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p58 a b)) (p60 a b)) (p911 a b)) (path_nil a b (c24 a b)) rfl
theorem p4820 : (c349 a b) = (c82 a b) := tc_col_i a b (p4819 a b) (p207 a b) rfl
theorem p4821 : (c82 a b) = (c349 a b) := tc_sym (p4820 a b)
theorem p4822 : (c349 a b) = (c82 a b) := tc_sym (p4821 a b)
theorem p4823 : (c82 a b) = (c349 a b) := tc_sym (p4822 a b)
theorem p4824 : (c177 a b) = (c26 a b) := tc_col a b (p4823 a b) (p459 a b) (p912 a b)
theorem p4825 : (c26 a b) = (c177 a b) := tc_sym (p4824 a b)
theorem p4826 : (c177 a b) = (c26 a b) := tc_sym (p4825 a b)
theorem p4827 : (c82 a b) = (c349 a b) := tc_sym (p4822 a b)
theorem p4828 : (c175 a b) = (c350 a b) := tc_col a b (p4827 a b) (p462 a b) (p913 a b)
theorem p4829 : (c350 a b) = (c175 a b) := tc_sym (p4828 a b)
theorem p4830 : (c26 a b) = (c177 a b) := tc_sym (p4826 a b)
theorem p4831 : (c26 a b) * TCGen.eval a b TCGen.a = (c82 a b) := tc_cong a b (p4830 a b) (p460 a b) rfl
theorem p4832 : (c82 a b) * TCGen.eval a b TCGen.A = (c26 a b) := tc_inv a b (p4831 a b)
theorem p4833 : (c26 a b) = (c177 a b) := tc_sym (p4826 a b)
theorem p4834 : (c25 a b) = (c262 a b) := tc_col a b (p4833 a b) (p61 a b) (p687 a b)
theorem p4835 : (c262 a b) = (c25 a b) := tc_sym (p4834 a b)
theorem p4836 : (c26 a b) = (c177 a b) := tc_sym (p4826 a b)
theorem p4837 : (c1357 a b) = (c1235 a b) := tc_col a b (p4836 a b) (p4077 a b) (p3703 a b)
theorem p4838 : (c1235 a b) = (c1357 a b) := tc_sym (p4837 a b)
theorem p4839 : (c1357 a b) = (c1235 a b) := tc_sym (p4838 a b)
theorem p4840 : (c26 a b) = (c177 a b) := tc_sym (p4826 a b)
theorem p4841 : (c27 a b) = (c244 a b) := tc_col a b (p4840 a b) (p62 a b) (p628 a b)
theorem p4842 : (c244 a b) = (c27 a b) := tc_sym (p4841 a b)
theorem p4843 : (c175 a b) = (c350 a b) := tc_sym (p4829 a b)
theorem p4844 : (c324 a b) = (c351 a b) := tc_col a b (p4843 a b) (p846 a b) (p915 a b)
theorem p4845 : (c351 a b) = (c324 a b) := tc_sym (p4844 a b)
theorem p4846 : (c25 a b) = (c262 a b) := tc_sym (p4835 a b)
theorem p4847 : (c83 a b) = (c261 a b) := tc_col a b (p4846 a b) (p209 a b) (p685 a b)
theorem p4848 : (c261 a b) = (c83 a b) := tc_sym (p4847 a b)
theorem p4849 : (c1235 a b) = (c1357 a b) := tc_sym (p4839 a b)
theorem p4850 : (c1234 a b) = (c1358 a b) := tc_col a b (p4849 a b) (p3701 a b) (p4079 a b)
theorem p4851 : (c1358 a b) = (c1234 a b) := tc_sym (p4850 a b)
theorem p4852 : (c1235 a b) = (c1357 a b) := tc_sym (p4839 a b)
theorem p4853 : (c1235 a b) * TCGen.eval a b TCGen.B = (c26 a b) := tc_cong a b (p4852 a b) (p4078 a b) rfl
theorem p4854 : (c26 a b) * TCGen.eval a b TCGen.b = (c1235 a b) := tc_inv a b (p4853 a b)
theorem p4855 : (c27 a b) = (c244 a b) := tc_sym (p4842 a b)
theorem p4856 : (c28 a b) = (c1159 a b) := tc_col a b (p4855 a b) (p64 a b) (p3419 a b)
theorem p4857 : (c1159 a b) = (c28 a b) := tc_sym (p4856 a b)
theorem p4858 : (c27 a b) = (c244 a b) := tc_sym (p4842 a b)
theorem p4859 : (c27 a b) * TCGen.eval a b TCGen.A = (c243 a b) := tc_cong a b (p4858 a b) (p626 a b) rfl
theorem p4860 : (c243 a b) * TCGen.eval a b TCGen.a = (c27 a b) := tc_inv a b (p4859 a b)
theorem p4861 : (c27 a b) = (c244 a b) := tc_sym (p4842 a b)
theorem p4862 : (c1363 a b) = (c1223 a b) := tc_col a b (p4861 a b) (p4091 a b) (p3675 a b)
theorem p4863 : (c1223 a b) = (c1363 a b) := tc_sym (p4862 a b)
theorem p4864 : (c1363 a b) = (c1223 a b) := tc_sym (p4863 a b)
theorem p4865 : (c324 a b) = (c351 a b) := tc_sym (p4845 a b)
theorem p4866 : (c324 a b) * TCGen.eval a b TCGen.a = (c352 a b) := tc_cong a b (p4865 a b) (p917 a b) rfl
theorem p4867 : (c352 a b) * TCGen.eval a b TCGen.A = (c324 a b) := tc_inv a b (p4866 a b)
theorem p4868 : (c83 a b) = (c261 a b) := tc_sym (p4848 a b)
theorem p4869 : (c84 a b) = (c260 a b) := tc_col a b (p4868 a b) (p211 a b) (p683 a b)
theorem p4870 : (c260 a b) = (c84 a b) := tc_sym (p4869 a b)
theorem p4871 : (c1234 a b) = (c1358 a b) := tc_sym (p4851 a b)
theorem p4872 : (c1234 a b) * TCGen.eval a b TCGen.a = (c1359 a b) := tc_cong a b (p4871 a b) (p4081 a b) rfl
theorem p4874 : (c28 a b) = (c1159 a b) := tc_sym (p4857 a b)
theorem p4875 : (c28 a b) * TCGen.eval a b TCGen.b = (c1160 a b) := tc_cong a b (p4874 a b) (p3421 a b) rfl
theorem p4876 : (c1160 a b) * TCGen.eval a b TCGen.B = (c28 a b) := tc_inv a b (p4875 a b)
theorem p4877 : (c1223 a b) = (c1363 a b) := tc_sym (p4864 a b)
theorem p4878 : (c1223 a b) * TCGen.eval a b TCGen.a = (c1364 a b) := tc_cong a b (p4877 a b) (p4093 a b) rfl
theorem p4879 : (c1364 a b) * TCGen.eval a b TCGen.A = (c1223 a b) := tc_inv a b (p4878 a b)
theorem p4880 : (c1223 a b) = (c1363 a b) := tc_sym (p4864 a b)
theorem p4881 : (c1223 a b) * TCGen.eval a b TCGen.b = (c27 a b) := tc_cong a b (p4880 a b) (p4092 a b) rfl
theorem p4882 : (c27 a b) * TCGen.eval a b TCGen.B = (c1223 a b) := tc_inv a b (p4881 a b)
theorem p4883 : (c84 a b) = (c260 a b) := tc_sym (p4870 a b)
theorem p4884 : (c84 a b) * TCGen.eval a b TCGen.A = (c106 a b) := tc_cong a b (p4883 a b) (p1739 a b) rfl
theorem p4885 : (c106 a b) * TCGen.eval a b TCGen.a = (c84 a b) := tc_inv a b (p4884 a b)
theorem p4886 : (c84 a b) = (c260 a b) := tc_sym (p4870 a b)
theorem p4887 : (c84 a b) * TCGen.eval a b TCGen.b = (c660 a b) := tc_cong a b (p4886 a b) (p1970 a b) rfl
theorem p4888 : (c660 a b) * TCGen.eval a b TCGen.B = (c84 a b) := tc_inv a b (p4887 a b)
theorem p4889 : (c227 a b) * TCGen.eval a b TCGen.a = (c1586 a b) := rfl
theorem p4890 : (c1586 a b) * TCGen.eval a b TCGen.A = (c227 a b) := tc_inv a b (p4889 a b)
theorem p4891 : (c1586 a b) * TCGen.eval a b TCGen.b = (c1242 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p58 a b)) (p582 a b)) (p4889 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p383 a b)) (p373 a b)) (p663 a b)) (p3719 a b)) rfl
theorem p4892 : (c1242 a b) * TCGen.eval a b TCGen.B = (c1586 a b) := tc_inv a b (p4891 a b)
theorem p4893 : (c1235 a b) * TCGen.eval a b TCGen.a = (c1587 a b) := rfl
theorem p4894 : (c1587 a b) * TCGen.eval a b TCGen.A = (c1235 a b) := tc_inv a b (p4893 a b)
theorem p4895 : (c1587 a b) * TCGen.eval a b TCGen.a = (c1588 a b) := rfl
theorem p4896 : (c1588 a b) * TCGen.eval a b TCGen.A = (c1587 a b) := tc_inv a b (p4895 a b)
theorem p4897 : (c1588 a b) * TCGen.eval a b TCGen.b = (c1589 a b) := rfl
theorem p4898 : (c1589 a b) * TCGen.eval a b TCGen.B = (c1588 a b) := tc_inv a b (p4897 a b)
theorem p4899 : (c1589 a b) * TCGen.eval a b TCGen.a = (c1590 a b) := rfl
theorem p4900 : (c1590 a b) * TCGen.eval a b TCGen.A = (c1589 a b) := tc_inv a b (p4899 a b)
theorem p4901 : (c1590 a b) * TCGen.eval a b TCGen.a = (c279 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p58 a b)) (p60 a b)) (p4854 a b)) (p4893 a b)) (p4895 a b)) (p4897 a b)) (p4899 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p383 a b)) (p373 a b)) (p737 a b)) (p735 a b)) rfl
theorem p4902 : (c279 a b) * TCGen.eval a b TCGen.A = (c1590 a b) := tc_inv a b (p4901 a b)
theorem p4903 : (c227 a b) * TCGen.eval a b TCGen.A = (c1591 a b) := rfl
theorem p4904 : (c1591 a b) * TCGen.eval a b TCGen.a = (c227 a b) := tc_inv a b (p4903 a b)
theorem p4905 : (c228 a b) * TCGen.eval a b TCGen.A = (c1592 a b) := rfl
theorem p4906 : (c1592 a b) * TCGen.eval a b TCGen.a = (c228 a b) := tc_inv a b (p4905 a b)
theorem p4907 : (c1592 a b) * TCGen.eval a b TCGen.a = (c238 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p58 a b)) (p582 a b)) (p4903 a b)) (p4904 a b)) (p584 a b)) (p4905 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p58 a b)) (p209 a b)) (p211 a b)) (p212 a b)) (p609 a b)) rfl
theorem p4908 : (c228 a b) = (c238 a b) := tc_col a b rfl (p4906 a b) (p4907 a b)
theorem p4909 : (c238 a b) = (c228 a b) := tc_sym (p4908 a b)
theorem p4910 : (c228 a b) = (c238 a b) := tc_sym (p4909 a b)
theorem p4911 : (c229 a b) = (c83 a b) := tc_col a b (p4910 a b) (p586 a b) (p610 a b)
theorem p4912 : (c83 a b) = (c229 a b) := tc_sym (p4911 a b)
theorem p4913 : (c229 a b) = (c83 a b) := tc_sym (p4912 a b)
theorem p4914 : (c83 a b) = (c229 a b) := tc_sym (p4913 a b)
theorem p4915 : (c85 a b) = (c230 a b) := tc_col a b (p4914 a b) (p213 a b) (p588 a b)
theorem p4916 : (c230 a b) = (c85 a b) := tc_sym (p4915 a b)
theorem p4917 : (c83 a b) = (c229 a b) := tc_sym (p4913 a b)
theorem p4918 : (c83 a b) * TCGen.eval a b TCGen.B = (c228 a b) := tc_cong a b (p4917 a b) (p587 a b) rfl
theorem p4919 : (c228 a b) * TCGen.eval a b TCGen.b = (c83 a b) := tc_inv a b (p4918 a b)
theorem p4920 : (c85 a b) = (c230 a b) := tc_sym (p4916 a b)
theorem p4921 : (c241 a b) = (c231 a b) := tc_col a b (p4920 a b) (p618 a b) (p590 a b)
theorem p4922 : (c231 a b) = (c241 a b) := tc_sym (p4921 a b)
theorem p4923 : (c241 a b) = (c231 a b) := tc_sym (p4922 a b)
theorem p4924 : (c231 a b) = (c241 a b) := tc_sym (p4923 a b)
theorem p4925 : (c694 a b) = (c683 a b) := tc_col a b (p4924 a b) (p2077 a b) (p2051 a b)
theorem p4926 : (c683 a b) = (c694 a b) := tc_sym (p4925 a b)
theorem p4927 : (c694 a b) = (c683 a b) := tc_sym (p4926 a b)
theorem p4928 : (c231 a b) = (c241 a b) := tc_sym (p4923 a b)
theorem p4929 : (c908 a b) = (c910 a b) := tc_col a b (p4928 a b) (p2722 a b) (p2728 a b)
theorem p4930 : (c910 a b) = (c908 a b) := tc_sym (p4929 a b)
theorem p4931 : (c231 a b) = (c241 a b) := tc_sym (p4923 a b)
theorem p4932 : (c231 a b) * TCGen.eval a b TCGen.B = (c85 a b) := tc_cong a b (p4931 a b) (p619 a b) rfl
theorem p4933 : (c85 a b) * TCGen.eval a b TCGen.b = (c231 a b) := tc_inv a b (p4932 a b)
theorem p4934 : (c683 a b) = (c694 a b) := tc_sym (p4927 a b)
theorem p4935 : (c684 a b) = (c695 a b) := tc_col a b (p4934 a b) (p2053 a b) (p2079 a b)
theorem p4936 : (c695 a b) = (c684 a b) := tc_sym (p4935 a b)
theorem p4937 : (c683 a b) = (c694 a b) := tc_sym (p4927 a b)
theorem p4938 : (c683 a b) * TCGen.eval a b TCGen.A = (c231 a b) := tc_cong a b (p4937 a b) (p2078 a b) rfl
theorem p4939 : (c231 a b) * TCGen.eval a b TCGen.a = (c683 a b) := tc_inv a b (p4938 a b)
theorem p4940 : (c908 a b) = (c910 a b) := tc_sym (p4930 a b)
theorem p4941 : (c908 a b) * TCGen.eval a b TCGen.b = (c909 a b) := tc_cong a b (p4940 a b) (p2726 a b) rfl
theorem p4942 : (c909 a b) * TCGen.eval a b TCGen.B = (c908 a b) := tc_inv a b (p4941 a b)
theorem p4943 : (c684 a b) = (c695 a b) := tc_sym (p4936 a b)
theorem p4944 : (c684 a b) * TCGen.eval a b TCGen.B = (c696 a b) := tc_cong a b (p4943 a b) (p2081 a b) rfl
theorem p4945 : (c696 a b) * TCGen.eval a b TCGen.b = (c684 a b) := tc_inv a b (p4944 a b)
theorem p4946 : (c228 a b) * TCGen.eval a b TCGen.a = (c1593 a b) := rfl
theorem p4947 : (c1593 a b) * TCGen.eval a b TCGen.A = (c228 a b) := tc_inv a b (p4946 a b)
theorem p4948 : (c1593 a b) * TCGen.eval a b TCGen.b = (c1594 a b) := rfl
theorem p4949 : (c1594 a b) * TCGen.eval a b TCGen.B = (c1593 a b) := tc_inv a b (p4948 a b)
theorem p4950 : (c1594 a b) * TCGen.eval a b TCGen.b = (c1338 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p58 a b)) (p582 a b)) (p584 a b)) (p4946 a b)) (p4948 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p383 a b)) (p188 a b)) (p165 a b)) (p562 a b)) (p833 a b)) (p3995 a b)) rfl
theorem p4951 : (c1338 a b) * TCGen.eval a b TCGen.B = (c1594 a b) := tc_inv a b (p4950 a b)
theorem p4952 : (c1593 a b) * TCGen.eval a b TCGen.B = (c1595 a b) := rfl
theorem p4953 : (c1595 a b) * TCGen.eval a b TCGen.b = (c1593 a b) := tc_inv a b (p4952 a b)
theorem p4954 : (c1595 a b) * TCGen.eval a b TCGen.B = (c1338 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p58 a b)) (p209 a b)) (p4918 a b)) (p4946 a b)) (p4952 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p57 a b)) (p40 a b)) (p165 a b)) (p504 a b)) (p4011 a b)) (p3995 a b)) rfl
theorem p4955 : (c1338 a b) * TCGen.eval a b TCGen.b = (c1595 a b) := tc_inv a b (p4954 a b)
theorem p4956 : (c945 a b) * TCGen.eval a b TCGen.a = (c1596 a b) := rfl
theorem p4957 : (c1596 a b) * TCGen.eval a b TCGen.A = (c945 a b) := tc_inv a b (p4956 a b)
theorem p4958 : (c1596 a b) * TCGen.eval a b TCGen.a = (c1597 a b) := rfl
theorem p4959 : (c1597 a b) * TCGen.eval a b TCGen.A = (c1596 a b) := tc_inv a b (p4958 a b)
theorem p4960 : (c1597 a b) * TCGen.eval a b TCGen.b = (c1598 a b) := rfl
theorem p4961 : (c1598 a b) * TCGen.eval a b TCGen.B = (c1597 a b) := tc_inv a b (p4960 a b)
theorem p4962 : (c1598 a b) * TCGen.eval a b TCGen.a = (c1599 a b) := rfl
theorem p4963 : (c1599 a b) * TCGen.eval a b TCGen.A = (c1598 a b) := tc_inv a b (p4962 a b)
theorem p4964 : (c1599 a b) * TCGen.eval a b TCGen.a = (c1600 a b) := rfl
theorem p4965 : (c1600 a b) * TCGen.eval a b TCGen.A = (c1599 a b) := tc_inv a b (p4964 a b)
theorem p4966 : (c1600 a b) * TCGen.eval a b TCGen.a = (c1601 a b) := rfl
theorem p4967 : (c1601 a b) * TCGen.eval a b TCGen.A = (c1600 a b) := tc_inv a b (p4966 a b)
theorem p4968 : (c1601 a b) * TCGen.eval a b TCGen.b = (c1213 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p58 a b)) (p60 a b)) (p4831 a b)) (p845 a b)) (p2820 a b)) (p4956 a b)) (p4958 a b)) (p4960 a b)) (p4962 a b)) (p4964 a b)) (p4966 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p383 a b)) (p373 a b)) (p737 a b)) (p3643 a b)) rfl
theorem p4969 : (c1213 a b) * TCGen.eval a b TCGen.B = (c1601 a b) := tc_inv a b (p4968 a b)
theorem p4970 : (c1235 a b) * TCGen.eval a b TCGen.A = (c1602 a b) := rfl
theorem p4971 : (c1602 a b) * TCGen.eval a b TCGen.a = (c1235 a b) := tc_inv a b (p4970 a b)
theorem p4972 : (c1587 a b) * TCGen.eval a b TCGen.b = (c1603 a b) := rfl
theorem p4973 : (c1603 a b) * TCGen.eval a b TCGen.B = (c1587 a b) := tc_inv a b (p4972 a b)
theorem p4974 : (c1603 a b) * TCGen.eval a b TCGen.A = (c1604 a b) := rfl
theorem p4975 : (c1604 a b) * TCGen.eval a b TCGen.a = (c1603 a b) := tc_inv a b (p4974 a b)
theorem p4976 : (c1603 a b) * TCGen.eval a b TCGen.a = (c304 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p58 a b)) (p60 a b)) (p4854 a b)) (p4970 a b)) (p4971 a b)) (p4893 a b)) (p4972 a b)) (p4974 a b)) (p4975 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p58 a b)) (p209 a b)) (p211 a b)) (p4884 a b)) (p4885 a b)) (p801 a b)) rfl
theorem p4977 : (c304 a b) * TCGen.eval a b TCGen.A = (c1603 a b) := tc_inv a b (p4976 a b)
theorem p4978 : (c28 a b) * TCGen.eval a b TCGen.B = (c1605 a b) := rfl
theorem p4979 : (c1605 a b) * TCGen.eval a b TCGen.b = (c28 a b) := tc_inv a b (p4978 a b)
theorem p4980 : (c1605 a b) * TCGen.eval a b TCGen.A = (c1606 a b) := rfl
theorem p4981 : (c1606 a b) * TCGen.eval a b TCGen.a = (c1605 a b) := tc_inv a b (p4980 a b)
theorem p4982 : (c1605 a b) * TCGen.eval a b TCGen.a = (c1607 a b) := rfl
theorem p4983 : (c1607 a b) * TCGen.eval a b TCGen.A = (c1605 a b) := tc_inv a b (p4982 a b)
theorem p4984 : (c1607 a b) * TCGen.eval a b TCGen.B = (c1608 a b) := rfl
theorem p4985 : (c1608 a b) * TCGen.eval a b TCGen.b = (c1607 a b) := tc_inv a b (p4984 a b)
theorem p4986 : (c1608 a b) * TCGen.eval a b TCGen.A = (c1609 a b) := rfl
theorem p4987 : (c1609 a b) * TCGen.eval a b TCGen.a = (c1608 a b) := tc_inv a b (p4986 a b)
theorem p4988 : (c1609 a b) * TCGen.eval a b TCGen.a = (c1591 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p58 a b)) (p60 a b)) (p62 a b)) (p4859 a b)) (p4860 a b)) (p64 a b)) (p4978 a b)) (p4980 a b)) (p4981 a b)) (p4982 a b)) (p4984 a b)) (p4986 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p58 a b)) (p582 a b)) (p4903 a b)) rfl
theorem p4989 : (c1608 a b) = (c1591 a b) := tc_col a b rfl (p4987 a b) (p4988 a b)
theorem p4990 : (c1591 a b) = (c1608 a b) := tc_sym (p4989 a b)
theorem p4991 : (c1608 a b) = (c1591 a b) := tc_sym (p4990 a b)
theorem p4992 : (c1591 a b) = (c1608 a b) := tc_sym (p4991 a b)
theorem p4993 : (c1591 a b) * TCGen.eval a b TCGen.A = (c1609 a b) := tc_cong a b (p4992 a b) (p4986 a b) rfl
theorem p4994 : (c1609 a b) * TCGen.eval a b TCGen.a = (c1591 a b) := tc_inv a b (p4993 a b)
theorem p4995 : (c1591 a b) = (c1608 a b) := tc_sym (p4991 a b)
theorem p4996 : (c1591 a b) * TCGen.eval a b TCGen.b = (c1607 a b) := tc_cong a b (p4995 a b) (p4985 a b) rfl
theorem p4997 : (c1607 a b) * TCGen.eval a b TCGen.B = (c1591 a b) := tc_inv a b (p4996 a b)
theorem p4998 : (c1586 a b) * TCGen.eval a b TCGen.B = (c1610 a b) := rfl
theorem p4999 : (c1610 a b) * TCGen.eval a b TCGen.b = (c1586 a b) := tc_inv a b (p4998 a b)
theorem p5000 : (c1610 a b) * TCGen.eval a b TCGen.a = (c1611 a b) := rfl
theorem p5001 : (c1611 a b) * TCGen.eval a b TCGen.A = (c1610 a b) := tc_inv a b (p5000 a b)
theorem p5002 : (c1611 a b) * TCGen.eval a b TCGen.b = (c1612 a b) := rfl
theorem p5003 : (c1612 a b) * TCGen.eval a b TCGen.B = (c1611 a b) := tc_inv a b (p5002 a b)
theorem p5004 : (c1612 a b) * TCGen.eval a b TCGen.a = (c1613 a b) := rfl
theorem p5005 : (c1613 a b) * TCGen.eval a b TCGen.A = (c1612 a b) := tc_inv a b (p5004 a b)
theorem p5006 : (c1613 a b) * TCGen.eval a b TCGen.B = (c1614 a b) := rfl
theorem p5007 : (c1614 a b) * TCGen.eval a b TCGen.b = (c1613 a b) := tc_inv a b (p5006 a b)
theorem p5008 : (c1614 a b) * TCGen.eval a b TCGen.a = (c1615 a b) := rfl
theorem p5009 : (c1615 a b) * TCGen.eval a b TCGen.A = (c1614 a b) := tc_inv a b (p5008 a b)
theorem p5010 : (c1615 a b) * TCGen.eval a b TCGen.b = (c970 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p58 a b)) (p582 a b)) (p4889 a b)) (p4998 a b)) (p5000 a b)) (p5002 a b)) (p5004 a b)) (p5006 a b)) (p5008 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p57 a b)) (p3 a b)) (p28 a b)) (p87 a b)) (p605 a b)) (p2911 a b)) rfl
theorem p5011 : (c970 a b) * TCGen.eval a b TCGen.B = (c1615 a b) := tc_inv a b (p5010 a b)
theorem p5012 : (c1607 a b) * TCGen.eval a b TCGen.a = (c1616 a b) := rfl
theorem p5013 : (c1616 a b) * TCGen.eval a b TCGen.A = (c1607 a b) := tc_inv a b (p5012 a b)
theorem p5014 : (c1616 a b) * TCGen.eval a b TCGen.b = (c1617 a b) := rfl
theorem p5015 : (c1617 a b) * TCGen.eval a b TCGen.B = (c1616 a b) := tc_inv a b (p5014 a b)
theorem p5016 : (c1617 a b) * TCGen.eval a b TCGen.A = (c1618 a b) := rfl
theorem p5017 : (c1618 a b) * TCGen.eval a b TCGen.a = (c1617 a b) := tc_inv a b (p5016 a b)
theorem p5018 : (c1618 a b) * TCGen.eval a b TCGen.b = (c1619 a b) := rfl
theorem p5019 : (c1619 a b) * TCGen.eval a b TCGen.B = (c1618 a b) := tc_inv a b (p5018 a b)
theorem p5020 : (c1619 a b) * TCGen.eval a b TCGen.a = (c1620 a b) := rfl
theorem p5021 : (c1620 a b) * TCGen.eval a b TCGen.A = (c1619 a b) := tc_inv a b (p5020 a b)
theorem p5022 : (c1620 a b) * TCGen.eval a b TCGen.b = (c1621 a b) := rfl
theorem p5023 : (c1621 a b) * TCGen.eval a b TCGen.B = (c1620 a b) := tc_inv a b (p5022 a b)
theorem p5024 : (c1621 a b) * TCGen.eval a b TCGen.A = (c1622 a b) := rfl
theorem p5025 : (c1622 a b) * TCGen.eval a b TCGen.a = (c1621 a b) := tc_inv a b (p5024 a b)
theorem p5026 : (c1622 a b) * TCGen.eval a b TCGen.b = (c1254 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p58 a b)) (p582 a b)) (p4903 a b)) (p4996 a b)) (p5012 a b)) (p5014 a b)) (p5016 a b)) (p5018 a b)) (p5020 a b)) (p5022 a b)) (p5024 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p383 a b)) (p189 a b)) (p400 a b)) (p3747 a b)) rfl
theorem p5027 : (c1254 a b) * TCGen.eval a b TCGen.B = (c1622 a b) := tc_inv a b (p5026 a b)
theorem p5028 : (c1591 a b) * TCGen.eval a b TCGen.B = (c1623 a b) := rfl
theorem p5029 : (c1623 a b) * TCGen.eval a b TCGen.b = (c1591 a b) := tc_inv a b (p5028 a b)
theorem p5030 : (c1623 a b) * TCGen.eval a b TCGen.a = (c1624 a b) := rfl
theorem p5031 : (c1624 a b) * TCGen.eval a b TCGen.A = (c1623 a b) := tc_inv a b (p5030 a b)
theorem p5032 : (c1624 a b) * TCGen.eval a b TCGen.b = (c1625 a b) := rfl
theorem p5033 : (c1625 a b) * TCGen.eval a b TCGen.B = (c1624 a b) := tc_inv a b (p5032 a b)
theorem p5034 : (c1625 a b) * TCGen.eval a b TCGen.A = (c1626 a b) := rfl
theorem p5036 : (c1626 a b) * TCGen.eval a b TCGen.B = (c1627 a b) := rfl
theorem p5038 : (c1627 a b) * TCGen.eval a b TCGen.a = (c1628 a b) := rfl
theorem p5040 : (c1628 a b) * TCGen.eval a b TCGen.b = (c1629 a b) := rfl
theorem p5041 : (c1629 a b) * TCGen.eval a b TCGen.B = (c1628 a b) := tc_inv a b (p5040 a b)
theorem p5042 : (c1629 a b) * TCGen.eval a b TCGen.A = (c399 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p58 a b)) (p582 a b)) (p4903 a b)) (p5028 a b)) (p5030 a b)) (p5032 a b)) (p5034 a b)) (p5036 a b)) (p5038 a b)) (p5040 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p57 a b)) (p4 a b)) (p123 a b)) (p484 a b)) (p1029 a b)) rfl
theorem p5043 : (c399 a b) * TCGen.eval a b TCGen.a = (c1629 a b) := tc_inv a b (p5042 a b)
theorem p5044 : (c1610 a b) * TCGen.eval a b TCGen.B = (c1630 a b) := rfl
theorem p5045 : (c1630 a b) * TCGen.eval a b TCGen.b = (c1610 a b) := tc_inv a b (p5044 a b)
theorem p5046 : (c1630 a b) * TCGen.eval a b TCGen.B = (c1631 a b) := rfl
theorem p5047 : (c1631 a b) * TCGen.eval a b TCGen.b = (c1630 a b) := tc_inv a b (p5046 a b)
theorem p5048 : (c1631 a b) * TCGen.eval a b TCGen.a = (c1632 a b) := rfl
theorem p5049 : (c1632 a b) * TCGen.eval a b TCGen.A = (c1631 a b) := tc_inv a b (p5048 a b)
theorem p5050 : (c1632 a b) * TCGen.eval a b TCGen.B = (c255 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p58 a b)) (p209 a b)) (p4918 a b)) (p585 a b)) (p4889 a b)) (p4998 a b)) (p5044 a b)) (p5046 a b)) (p5048 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c24 a b)) (p57 a b)) (p40 a b)) (p187 a b)) (p373 a b)) (p673 a b)) (p671 a b)) rfl
theorem p5051 : (c255 a b) * TCGen.eval a b TCGen.b = (c1632 a b) := tc_inv a b (p5050 a b)
theorem p5052 : (c1586 a b) * TCGen.eval a b TCGen.a = (c1633 a b) := rfl
theorem p5053 : (c1633 a b) * TCGen.eval a b TCGen.A = (c1586 a b) := tc_inv a b (p5052 a b)
theorem p5054 : (c252 a b) * TCGen.eval a b TCGen.a = (c1634 a b) := rfl
theorem p5055 : (c1634 a b) * TCGen.eval a b TCGen.A = (c252 a b) := tc_inv a b (p5054 a b)
theorem p5057 : (c1596 a b) * TCGen.eval a b TCGen.b = (c1635 a b) := rfl
theorem p5058 : (c1635 a b) * TCGen.eval a b TCGen.B = (c1596 a b) := tc_inv a b (p5057 a b)
theorem p5059 : (c1635 a b) * TCGen.eval a b TCGen.a = (c1636 a b) := rfl
theorem p5060 : (c1636 a b) * TCGen.eval a b TCGen.A = (c1635 a b) := tc_inv a b (p5059 a b)
theorem p5061 : (c1636 a b) * TCGen.eval a b TCGen.a = (c1637 a b) := rfl
theorem p5062 : (c1637 a b) * TCGen.eval a b TCGen.A = (c1636 a b) := tc_inv a b (p5061 a b)
theorem p5063 : (c1637 a b) * TCGen.eval a b TCGen.b = (c106 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p4831 a b)) (p845 a b)) (p2820 a b)) (p4956 a b)) (p5057 a b)) (p5059 a b)) (p5061 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p209 a b)) (p211 a b)) (p4884 a b)) rfl
theorem p5064 : (c106 a b) * TCGen.eval a b TCGen.B = (c1637 a b) := tc_inv a b (p5063 a b)
theorem p5065 : (c352 a b) * TCGen.eval a b TCGen.B = (c1638 a b) := rfl
theorem p5067 : (c1638 a b) * TCGen.eval a b TCGen.a = (c1639 a b) := rfl
theorem p5068 : (c1639 a b) * TCGen.eval a b TCGen.A = (c1638 a b) := tc_inv a b (p5067 a b)
theorem p5069 : (c1639 a b) * TCGen.eval a b TCGen.a = (c1640 a b) := rfl
theorem p5070 : (c1640 a b) * TCGen.eval a b TCGen.A = (c1639 a b) := tc_inv a b (p5069 a b)
theorem p5071 : (c1640 a b) * TCGen.eval a b TCGen.B = (c1609 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p4831 a b)) (p462 a b)) (p846 a b)) (p4866 a b)) (p5065 a b)) (p5067 a b)) (p5069 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p582 a b)) (p4903 a b)) (p4993 a b)) rfl
theorem p5072 : (c1609 a b) * TCGen.eval a b TCGen.b = (c1640 a b) := tc_inv a b (p5071 a b)
theorem p5073 : (c1234 a b) * TCGen.eval a b TCGen.b = (c27 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p4854 a b)) (p4970 a b)) (p4971 a b)) (p3701 a b)) (p3699 a b)) (p3698 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p62 a b)) (p4859 a b)) (p4860 a b)) rfl
theorem p5074 : (c1234 a b) = (c1223 a b) := tc_col_i a b (p5073 a b) (p4882 a b) rfl
theorem p5075 : (c1223 a b) = (c1234 a b) := tc_sym (p5074 a b)
theorem p5076 : (c1234 a b) = (c1223 a b) := tc_sym (p5075 a b)
theorem p5077 : (c1223 a b) = (c1234 a b) := tc_sym (p5076 a b)
theorem p5078 : (c1364 a b) = (c1359 a b) := tc_col a b (p5077 a b) (p4878 a b) (p4872 a b)
theorem p5079 : (c1359 a b) = (c1364 a b) := tc_sym (p5078 a b)
theorem p5080 : (c1364 a b) = (c1359 a b) := tc_sym (p5079 a b)
theorem p5081 : (c1223 a b) = (c1234 a b) := tc_sym (p5076 a b)
theorem p5082 : (c1222 a b) = (c1233 a b) := tc_col a b (p5081 a b) (p3673 a b) (p3699 a b)
theorem p5083 : (c1233 a b) = (c1222 a b) := tc_sym (p5082 a b)
theorem p5084 : (c1223 a b) = (c1234 a b) := tc_sym (p5076 a b)
theorem p5085 : (c1223 a b) * TCGen.eval a b TCGen.B = (c1235 a b) := tc_cong a b (p5084 a b) (p3700 a b) rfl
theorem p5086 : (c1235 a b) * TCGen.eval a b TCGen.b = (c1223 a b) := tc_inv a b (p5085 a b)
theorem p5087 : (c1359 a b) = (c1364 a b) := tc_sym (p5080 a b)
theorem p5088 : (c1360 a b) = (c1365 a b) := tc_col a b (p5087 a b) (p4083 a b) (p4095 a b)
theorem p5089 : (c1365 a b) = (c1360 a b) := tc_sym (p5088 a b)
theorem p5090 : (c1359 a b) = (c1364 a b) := tc_sym (p5080 a b)
theorem p5091 : (c1359 a b) * TCGen.eval a b TCGen.A = (c1223 a b) := tc_cong a b (p5090 a b) (p4879 a b) rfl
theorem p5092 : (c1223 a b) * TCGen.eval a b TCGen.a = (c1359 a b) := tc_inv a b (p5091 a b)
theorem p5093 : (c1222 a b) = (c1233 a b) := tc_sym (p5083 a b)
theorem p5094 : (c1221 a b) = (c1232 a b) := tc_col a b (p5093 a b) (p3671 a b) (p3697 a b)
theorem p5095 : (c1232 a b) = (c1221 a b) := tc_sym (p5094 a b)
theorem p5096 : (c1360 a b) = (c1365 a b) := tc_sym (p5089 a b)
theorem p5097 : (c1360 a b) * TCGen.eval a b TCGen.B = (c1366 a b) := tc_cong a b (p5096 a b) (p4097 a b) rfl
theorem p5098 : (c1366 a b) * TCGen.eval a b TCGen.b = (c1360 a b) := tc_inv a b (p5097 a b)
theorem p5099 : (c1221 a b) = (c1232 a b) := tc_sym (p5095 a b)
theorem p5100 : (c1221 a b) * TCGen.eval a b TCGen.b = (c1231 a b) := tc_cong a b (p5099 a b) (p3695 a b) rfl
theorem p5101 : (c1231 a b) * TCGen.eval a b TCGen.B = (c1221 a b) := tc_inv a b (p5100 a b)
theorem p5102 : (c1359 a b) * TCGen.eval a b TCGen.b = (c1641 a b) := rfl
theorem p5103 : (c1641 a b) * TCGen.eval a b TCGen.B = (c1359 a b) := tc_inv a b (p5102 a b)
theorem p5104 : (c1641 a b) * TCGen.eval a b TCGen.b = (c1642 a b) := rfl
theorem p5105 : (c1642 a b) * TCGen.eval a b TCGen.B = (c1641 a b) := tc_inv a b (p5104 a b)
theorem p5106 : (c1642 a b) * TCGen.eval a b TCGen.a = (c1643 a b) := rfl
theorem p5107 : (c1643 a b) * TCGen.eval a b TCGen.A = (c1642 a b) := tc_inv a b (p5106 a b)
theorem p5108 : (c1643 a b) * TCGen.eval a b TCGen.b = (c1644 a b) := rfl
theorem p5109 : (c1644 a b) * TCGen.eval a b TCGen.B = (c1643 a b) := tc_inv a b (p5108 a b)
theorem p5110 : (c1644 a b) * TCGen.eval a b TCGen.b = (c1592 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p4854 a b)) (p5086 a b)) (p5092 a b)) (p5102 a b)) (p5104 a b)) (p5106 a b)) (p5108 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p209 a b)) (p4918 a b)) (p4905 a b)) rfl
theorem p5111 : (c1592 a b) * TCGen.eval a b TCGen.B = (c1644 a b) := tc_inv a b (p5110 a b)
theorem p5112 : (c1359 a b) * TCGen.eval a b TCGen.B = (c1645 a b) := rfl
theorem p5113 : (c1645 a b) * TCGen.eval a b TCGen.b = (c1359 a b) := tc_inv a b (p5112 a b)
theorem p5114 : (c1645 a b) * TCGen.eval a b TCGen.B = (c1646 a b) := rfl
theorem p5115 : (c1646 a b) * TCGen.eval a b TCGen.b = (c1645 a b) := tc_inv a b (p5114 a b)
theorem p5116 : (c1646 a b) * TCGen.eval a b TCGen.a = (c1647 a b) := rfl
theorem p5117 : (c1647 a b) * TCGen.eval a b TCGen.A = (c1646 a b) := tc_inv a b (p5116 a b)
theorem p5118 : (c1647 a b) * TCGen.eval a b TCGen.B = (c1648 a b) := rfl
theorem p5119 : (c1648 a b) * TCGen.eval a b TCGen.b = (c1647 a b) := tc_inv a b (p5118 a b)
theorem p5120 : (c1648 a b) * TCGen.eval a b TCGen.B = (c1592 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p62 a b)) (p4882 a b)) (p5092 a b)) (p5112 a b)) (p5114 a b)) (p5116 a b)) (p5118 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p582 a b)) (p584 a b)) (p4905 a b)) rfl
theorem p5121 : (c1592 a b) * TCGen.eval a b TCGen.b = (c1648 a b) := tc_inv a b (p5120 a b)
theorem p5122 : (c1276 a b) * TCGen.eval a b TCGen.B = (c1649 a b) := rfl
theorem p5124 : (c1649 a b) * TCGen.eval a b TCGen.a = (c1650 a b) := rfl
theorem p5126 : (c1650 a b) * TCGen.eval a b TCGen.a = (c1651 a b) := rfl
theorem p5128 : (c1651 a b) * TCGen.eval a b TCGen.a = (c1652 a b) := rfl
theorem p5129 : (c1652 a b) * TCGen.eval a b TCGen.A = (c1651 a b) := tc_inv a b (p5128 a b)
theorem p5130 : (c1652 a b) * TCGen.eval a b TCGen.B = (c1653 a b) := rfl
theorem p5131 : (c1653 a b) * TCGen.eval a b TCGen.b = (c1652 a b) := tc_inv a b (p5130 a b)
theorem p5132 : (c1653 a b) * TCGen.eval a b TCGen.a = (c1609 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p4831 a b)) (p208 a b)) (p383 a b)) (p189 a b)) (p191 a b)) (p3817 a b)) (p5122 a b)) (p5124 a b)) (p5126 a b)) (p5128 a b)) (p5130 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p582 a b)) (p4903 a b)) (p4993 a b)) rfl
theorem p5133 : (c1609 a b) * TCGen.eval a b TCGen.A = (c1653 a b) := tc_inv a b (p5132 a b)
theorem p5134 : (c323 a b) * TCGen.eval a b TCGen.A = (c1654 a b) := rfl
theorem p5135 : (c1654 a b) * TCGen.eval a b TCGen.a = (c323 a b) := tc_inv a b (p5134 a b)
theorem p5136 : (c945 a b) * TCGen.eval a b TCGen.b = (c1655 a b) := rfl
theorem p5137 : (c1655 a b) * TCGen.eval a b TCGen.B = (c945 a b) := tc_inv a b (p5136 a b)
theorem p5138 : (c1655 a b) * TCGen.eval a b TCGen.A = (c1656 a b) := rfl
theorem p5139 : (c1656 a b) * TCGen.eval a b TCGen.a = (c1655 a b) := tc_inv a b (p5138 a b)
theorem p5140 : (c1655 a b) * TCGen.eval a b TCGen.a = (c1657 a b) := rfl
theorem p5141 : (c1657 a b) * TCGen.eval a b TCGen.A = (c1655 a b) := tc_inv a b (p5140 a b)
theorem p5142 : (c1657 a b) * TCGen.eval a b TCGen.b = (c243 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p4831 a b)) (p845 a b)) (p5134 a b)) (p5135 a b)) (p2820 a b)) (p5136 a b)) (p5138 a b)) (p5139 a b)) (p5140 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p62 a b)) (p4859 a b)) (p1074 a b)) (p1073 a b)) rfl
theorem p5143 : (c243 a b) * TCGen.eval a b TCGen.B = (c1657 a b) := tc_inv a b (p5142 a b)
theorem p5144 : (c322 a b) * TCGen.eval a b TCGen.a = (c1658 a b) := rfl
theorem p5145 : (c1658 a b) * TCGen.eval a b TCGen.A = (c322 a b) := tc_inv a b (p5144 a b)
theorem p5146 : (c1658 a b) * TCGen.eval a b TCGen.a = (c1659 a b) := rfl
theorem p5147 : (c1659 a b) * TCGen.eval a b TCGen.A = (c1658 a b) := tc_inv a b (p5146 a b)
theorem p5148 : (c1659 a b) * TCGen.eval a b TCGen.b = (c1660 a b) := rfl
theorem p5149 : (c1660 a b) * TCGen.eval a b TCGen.B = (c1659 a b) := tc_inv a b (p5148 a b)
theorem p5150 : (c1660 a b) * TCGen.eval a b TCGen.b = (c1661 a b) := rfl
theorem p5151 : (c1661 a b) * TCGen.eval a b TCGen.B = (c1660 a b) := tc_inv a b (p5150 a b)
theorem p5152 : (c1661 a b) * TCGen.eval a b TCGen.a = (c1662 a b) := rfl
theorem p5153 : (c1662 a b) * TCGen.eval a b TCGen.A = (c1661 a b) := tc_inv a b (p5152 a b)
theorem p5154 : (c1662 a b) * TCGen.eval a b TCGen.a = (c1663 a b) := rfl
theorem p5155 : (c1663 a b) * TCGen.eval a b TCGen.A = (c1662 a b) := tc_inv a b (p5154 a b)
theorem p5156 : (c1663 a b) * TCGen.eval a b TCGen.b = (c1664 a b) := rfl
theorem p5157 : (c1664 a b) * TCGen.eval a b TCGen.B = (c1663 a b) := tc_inv a b (p5156 a b)
theorem p5158 : (c1664 a b) * TCGen.eval a b TCGen.b = (c1665 a b) := rfl
theorem p5159 : (c1665 a b) * TCGen.eval a b TCGen.B = (c1664 a b) := tc_inv a b (p5158 a b)
theorem p5160 : (c1665 a b) * TCGen.eval a b TCGen.a = (c1592 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p4831 a b)) (p845 a b)) (p843 a b)) (p5144 a b)) (p5146 a b)) (p5148 a b)) (p5150 a b)) (p5152 a b)) (p5154 a b)) (p5156 a b)) (p5158 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p209 a b)) (p4918 a b)) (p4905 a b)) rfl
theorem p5161 : (c1592 a b) * TCGen.eval a b TCGen.A = (c1665 a b) := tc_inv a b (p5160 a b)
theorem p5162 : (c644 a b) * TCGen.eval a b TCGen.a = (c1666 a b) := rfl
theorem p5163 : (c1666 a b) * TCGen.eval a b TCGen.A = (c644 a b) := tc_inv a b (p5162 a b)
theorem p5164 : (c1666 a b) * TCGen.eval a b TCGen.B = (c1667 a b) := rfl
theorem p5165 : (c1667 a b) * TCGen.eval a b TCGen.b = (c1666 a b) := tc_inv a b (p5164 a b)
theorem p5166 : (c1667 a b) * TCGen.eval a b TCGen.A = (c1668 a b) := rfl
theorem p5167 : (c1668 a b) * TCGen.eval a b TCGen.a = (c1667 a b) := tc_inv a b (p5166 a b)
theorem p5168 : (c1668 a b) * TCGen.eval a b TCGen.a = (c1602 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p4831 a b)) (p462 a b)) (p449 a b)) (p448 a b)) (p846 a b)) (p1933 a b)) (p1931 a b)) (p1930 a b)) (p5162 a b)) (p5164 a b)) (p5166 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p4854 a b)) (p4970 a b)) rfl
theorem p5169 : (c1667 a b) = (c1602 a b) := tc_col a b rfl (p5167 a b) (p5168 a b)
theorem p5170 : (c1602 a b) = (c1667 a b) := tc_sym (p5169 a b)
theorem p5171 : (c1667 a b) = (c1602 a b) := tc_sym (p5170 a b)
theorem p5172 : (c1602 a b) = (c1667 a b) := tc_sym (p5171 a b)
theorem p5173 : (c1602 a b) * TCGen.eval a b TCGen.A = (c1668 a b) := tc_cong a b (p5172 a b) (p5166 a b) rfl
theorem p5174 : (c1668 a b) * TCGen.eval a b TCGen.a = (c1602 a b) := tc_inv a b (p5173 a b)
theorem p5175 : (c1602 a b) = (c1667 a b) := tc_sym (p5171 a b)
theorem p5176 : (c1602 a b) * TCGen.eval a b TCGen.b = (c1666 a b) := tc_cong a b (p5175 a b) (p5165 a b) rfl
theorem p5177 : (c1666 a b) * TCGen.eval a b TCGen.B = (c1602 a b) := tc_inv a b (p5176 a b)
theorem p5178 : (c326 a b) * TCGen.eval a b TCGen.a = (c1669 a b) := rfl
theorem p5180 : (c1669 a b) * TCGen.eval a b TCGen.a = (c1670 a b) := rfl
theorem p5182 : (c1670 a b) * TCGen.eval a b TCGen.B = (c1671 a b) := rfl
theorem p5184 : (c1671 a b) * TCGen.eval a b TCGen.B = (c1672 a b) := rfl
theorem p5185 : (c1672 a b) * TCGen.eval a b TCGen.b = (c1671 a b) := tc_inv a b (p5184 a b)
theorem p5186 : (c1672 a b) * TCGen.eval a b TCGen.a = (c1673 a b) := rfl
theorem p5188 : (c1673 a b) * TCGen.eval a b TCGen.a = (c1674 a b) := rfl
theorem p5190 : (c1674 a b) * TCGen.eval a b TCGen.B = (c1675 a b) := rfl
theorem p5191 : (c1675 a b) * TCGen.eval a b TCGen.b = (c1674 a b) := tc_inv a b (p5190 a b)
theorem p5192 : (c1675 a b) * TCGen.eval a b TCGen.B = (c1665 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p4831 a b)) (p462 a b)) (p852 a b)) (p5178 a b)) (p5180 a b)) (p5182 a b)) (p5184 a b)) (p5186 a b)) (p5188 a b)) (p5190 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p582 a b)) (p584 a b)) (p4905 a b)) (p5161 a b)) rfl
theorem p5193 : (c1665 a b) * TCGen.eval a b TCGen.b = (c1675 a b) := tc_inv a b (p5192 a b)
theorem p5194 : (c1587 a b) * TCGen.eval a b TCGen.B = (c1676 a b) := rfl
theorem p5195 : (c1676 a b) * TCGen.eval a b TCGen.b = (c1587 a b) := tc_inv a b (p5194 a b)
theorem p5196 : (c1676 a b) * TCGen.eval a b TCGen.a = (c1677 a b) := rfl
theorem p5197 : (c1677 a b) * TCGen.eval a b TCGen.A = (c1676 a b) := tc_inv a b (p5196 a b)
theorem p5198 : (c1677 a b) * TCGen.eval a b TCGen.b = (c1678 a b) := rfl
theorem p5199 : (c1678 a b) * TCGen.eval a b TCGen.B = (c1677 a b) := tc_inv a b (p5198 a b)
theorem p5200 : (c1678 a b) * TCGen.eval a b TCGen.a = (c1679 a b) := rfl
theorem p5201 : (c1679 a b) * TCGen.eval a b TCGen.A = (c1678 a b) := tc_inv a b (p5200 a b)
theorem p5202 : (c1679 a b) * TCGen.eval a b TCGen.B = (c1680 a b) := rfl
theorem p5203 : (c1680 a b) * TCGen.eval a b TCGen.b = (c1679 a b) := tc_inv a b (p5202 a b)
theorem p5204 : (c1680 a b) * TCGen.eval a b TCGen.a = (c1681 a b) := rfl
theorem p5205 : (c1681 a b) * TCGen.eval a b TCGen.A = (c1680 a b) := tc_inv a b (p5204 a b)
theorem p5206 : (c1681 a b) * TCGen.eval a b TCGen.b = (c1682 a b) := rfl
theorem p5207 : (c1682 a b) * TCGen.eval a b TCGen.B = (c1681 a b) := tc_inv a b (p5206 a b)
theorem p5208 : (c1682 a b) * TCGen.eval a b TCGen.a = (c1683 a b) := rfl
theorem p5209 : (c1683 a b) * TCGen.eval a b TCGen.A = (c1682 a b) := tc_inv a b (p5208 a b)
theorem p5210 : (c1683 a b) * TCGen.eval a b TCGen.B = (c1684 a b) := rfl
theorem p5211 : (c1684 a b) * TCGen.eval a b TCGen.b = (c1683 a b) := tc_inv a b (p5210 a b)
theorem p5212 : (c1684 a b) * TCGen.eval a b TCGen.a = (c1623 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p4854 a b)) (p4893 a b)) (p5194 a b)) (p5196 a b)) (p5198 a b)) (p5200 a b)) (p5202 a b)) (p5204 a b)) (p5206 a b)) (p5208 a b)) (p5210 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p582 a b)) (p4903 a b)) (p5028 a b)) rfl
theorem p5213 : (c1623 a b) * TCGen.eval a b TCGen.A = (c1684 a b) := tc_inv a b (p5212 a b)
theorem p5214 : (c1666 a b) * TCGen.eval a b TCGen.a = (c1685 a b) := rfl
theorem p5215 : (c1685 a b) * TCGen.eval a b TCGen.A = (c1666 a b) := tc_inv a b (p5214 a b)
theorem p5216 : (c1685 a b) * TCGen.eval a b TCGen.b = (c1686 a b) := rfl
theorem p5217 : (c1686 a b) * TCGen.eval a b TCGen.B = (c1685 a b) := tc_inv a b (p5216 a b)
theorem p5218 : (c1686 a b) * TCGen.eval a b TCGen.A = (c1687 a b) := rfl
theorem p5219 : (c1687 a b) * TCGen.eval a b TCGen.a = (c1686 a b) := tc_inv a b (p5218 a b)
theorem p5220 : (c1687 a b) * TCGen.eval a b TCGen.b = (c622 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p4854 a b)) (p4970 a b)) (p5176 a b)) (p5214 a b)) (p5216 a b)) (p5218 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p209 a b)) (p213 a b)) (p228 a b)) (p224 a b)) (p1751 a b)) (p1753 a b)) (p1878 a b)) (p1880 a b)) rfl
theorem p5221 : (c622 a b) * TCGen.eval a b TCGen.B = (c1687 a b) := tc_inv a b (p5220 a b)
theorem p5222 : (c1602 a b) * TCGen.eval a b TCGen.B = (c1688 a b) := rfl
theorem p5223 : (c1688 a b) * TCGen.eval a b TCGen.b = (c1602 a b) := tc_inv a b (p5222 a b)
theorem p5224 : (c1688 a b) * TCGen.eval a b TCGen.a = (c1689 a b) := rfl
theorem p5225 : (c1689 a b) * TCGen.eval a b TCGen.A = (c1688 a b) := tc_inv a b (p5224 a b)
theorem p5226 : (c1689 a b) * TCGen.eval a b TCGen.b = (c1690 a b) := rfl
theorem p5227 : (c1690 a b) * TCGen.eval a b TCGen.B = (c1689 a b) := tc_inv a b (p5226 a b)
theorem p5228 : (c1690 a b) * TCGen.eval a b TCGen.A = (c1691 a b) := rfl
theorem p5229 : (c1691 a b) * TCGen.eval a b TCGen.a = (c1690 a b) := tc_inv a b (p5228 a b)
theorem p5230 : (c1691 a b) * TCGen.eval a b TCGen.B = (c1692 a b) := rfl
theorem p5232 : (c1692 a b) * TCGen.eval a b TCGen.a = (c1693 a b) := rfl
theorem p5234 : (c1693 a b) * TCGen.eval a b TCGen.b = (c1694 a b) := rfl
theorem p5236 : (c1694 a b) * TCGen.eval a b TCGen.A = (c1695 a b) := rfl
theorem p5238 : (c1695 a b) * TCGen.eval a b TCGen.B = (c1696 a b) := rfl
theorem p5240 : (c1696 a b) * TCGen.eval a b TCGen.a = (c1610 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p4854 a b)) (p4970 a b)) (p5222 a b)) (p5224 a b)) (p5226 a b)) (p5228 a b)) (p5230 a b)) (p5232 a b)) (p5234 a b)) (p5236 a b)) (p5238 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p582 a b)) (p4889 a b)) (p4998 a b)) rfl
theorem p5241 : (c1610 a b) * TCGen.eval a b TCGen.A = (c1696 a b) := tc_inv a b (p5240 a b)
theorem p5242 : (c1160 a b) * TCGen.eval a b TCGen.b = (c1697 a b) := rfl
theorem p5243 : (c1697 a b) * TCGen.eval a b TCGen.B = (c1160 a b) := tc_inv a b (p5242 a b)
theorem p5244 : (c1697 a b) * TCGen.eval a b TCGen.b = (c1698 a b) := rfl
theorem p5245 : (c1698 a b) * TCGen.eval a b TCGen.B = (c1697 a b) := tc_inv a b (p5244 a b)
theorem p5246 : (c1698 a b) * TCGen.eval a b TCGen.a = (c1699 a b) := rfl
theorem p5248 : (c1699 a b) * TCGen.eval a b TCGen.b = (c1700 a b) := rfl
theorem p5250 : (c1700 a b) * TCGen.eval a b TCGen.b = (c1623 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p4854 a b)) (p5086 a b)) (p4881 a b)) (p64 a b)) (p4875 a b)) (p5242 a b)) (p5244 a b)) (p5246 a b)) (p5248 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p209 a b)) (p4918 a b)) (p585 a b)) (p4903 a b)) (p5028 a b)) rfl
theorem p5251 : (c1623 a b) * TCGen.eval a b TCGen.B = (c1700 a b) := tc_inv a b (p5250 a b)
theorem p5252 : (c1676 a b) * TCGen.eval a b TCGen.B = (c1701 a b) := rfl
theorem p5253 : (c1701 a b) * TCGen.eval a b TCGen.b = (c1676 a b) := tc_inv a b (p5252 a b)
theorem p5254 : (c1701 a b) * TCGen.eval a b TCGen.B = (c1702 a b) := rfl
theorem p5255 : (c1702 a b) * TCGen.eval a b TCGen.b = (c1701 a b) := tc_inv a b (p5254 a b)
theorem p5256 : (c1702 a b) * TCGen.eval a b TCGen.a = (c1703 a b) := rfl
theorem p5257 : (c1703 a b) * TCGen.eval a b TCGen.A = (c1702 a b) := tc_inv a b (p5256 a b)
theorem p5258 : (c1703 a b) * TCGen.eval a b TCGen.B = (c1704 a b) := rfl
theorem p5259 : (c1704 a b) * TCGen.eval a b TCGen.b = (c1703 a b) := tc_inv a b (p5258 a b)
theorem p5260 : (c1704 a b) * TCGen.eval a b TCGen.B = (c660 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p60 a b)) (p62 a b)) (p4882 a b)) (p5085 a b)) (p4893 a b)) (p5194 a b)) (p5252 a b)) (p5254 a b)) (p5256 a b)) (p5258 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c25 a b)) (p582 a b)) (p584 a b)) (p4919 a b)) (p211 a b)) (p4887 a b)) rfl
theorem p5261 : (c660 a b) * TCGen.eval a b TCGen.b = (c1704 a b) := tc_inv a b (p5260 a b)
theorem p5262 : (c1605 a b) * TCGen.eval a b TCGen.B = (c1705 a b) := rfl
theorem p5263 : (c1705 a b) * TCGen.eval a b TCGen.b = (c1605 a b) := tc_inv a b (p5262 a b)
theorem p5265 : (c304 a b) * TCGen.eval a b TCGen.B = (c1706 a b) := rfl
theorem p5266 : (c1706 a b) * TCGen.eval a b TCGen.b = (c304 a b) := tc_inv a b (p5265 a b)
theorem p5268 : (c1603 a b) * TCGen.eval a b TCGen.b = (c1707 a b) := rfl
theorem p5269 : (c1707 a b) * TCGen.eval a b TCGen.B = (c1603 a b) := tc_inv a b (p5268 a b)
theorem p5271 : (c1607 a b) * TCGen.eval a b TCGen.b = (c1708 a b) := rfl
theorem p5272 : (c1708 a b) * TCGen.eval a b TCGen.B = (c1607 a b) := tc_inv a b (p5271 a b)
theorem p5274 : (c91 a b) * TCGen.eval a b TCGen.a = (c1709 a b) := rfl
theorem p5275 : (c1709 a b) * TCGen.eval a b TCGen.A = (c91 a b) := tc_inv a b (p5274 a b)
theorem p5276 : (c1709 a b) * TCGen.eval a b TCGen.a = (c1710 a b) := rfl
theorem p5277 : (c1710 a b) * TCGen.eval a b TCGen.A = (c1709 a b) := tc_inv a b (p5276 a b)
theorem p5278 : (c1710 a b) * TCGen.eval a b TCGen.B = (c1668 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4831 a b)) (p208 a b)) (p383 a b)) (p189 a b)) (p191 a b)) (p388 a b)) (p5274 a b)) (p5276 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4854 a b)) (p4970 a b)) (p5173 a b)) rfl
theorem p5279 : (c1668 a b) * TCGen.eval a b TCGen.b = (c1710 a b) := tc_inv a b (p5278 a b)
theorem p5280 : (c321 a b) * TCGen.eval a b TCGen.b = (c82 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4831 a b)) (p845 a b)) (p5134 a b)) (p5135 a b)) (p843 a b)) (p3627 a b)) (p3626 a b)) (p841 a b)) (p839 a b)) (p838 a b)) (path_step a b (path_nil a b (c26 a b)) (p4831 a b)) rfl
theorem p5281 : (c321 a b) = (c175 a b) := tc_col_i a b (p5280 a b) (p462 a b) rfl
theorem p5282 : (c175 a b) = (c321 a b) := tc_sym (p5281 a b)
theorem p5283 : (c321 a b) = (c175 a b) := tc_sym (p5282 a b)
theorem p5284 : (c175 a b) = (c321 a b) := tc_sym (p5283 a b)
theorem p5285 : (c173 a b) = (c320 a b) := tc_col a b (p5284 a b) (p449 a b) (p839 a b)
theorem p5286 : (c320 a b) = (c173 a b) := tc_sym (p5285 a b)
theorem p5287 : (c175 a b) = (c321 a b) := tc_sym (p5283 a b)
theorem p5288 : (c326 a b) = (c322 a b) := tc_col a b (p5287 a b) (p852 a b) (p840 a b)
theorem p5289 : (c322 a b) = (c326 a b) := tc_sym (p5288 a b)
theorem p5290 : (c326 a b) = (c322 a b) := tc_sym (p5289 a b)
theorem p5291 : (c173 a b) = (c320 a b) := tc_sym (p5286 a b)
theorem p5292 : (c327 a b) = (c319 a b) := tc_col a b (p5291 a b) (p855 a b) (p837 a b)
theorem p5293 : (c319 a b) = (c327 a b) := tc_sym (p5292 a b)
theorem p5294 : (c327 a b) = (c319 a b) := tc_sym (p5293 a b)
theorem p5295 : (c322 a b) = (c326 a b) := tc_sym (p5290 a b)
theorem p5296 : (c1658 a b) = (c1669 a b) := tc_col a b (p5295 a b) (p5144 a b) (p5178 a b)
theorem p5297 : (c1669 a b) = (c1658 a b) := tc_sym (p5296 a b)
theorem p5298 : (c322 a b) = (c326 a b) := tc_sym (p5290 a b)
theorem p5299 : (c1206 a b) = (c1204 a b) := tc_col a b (p5298 a b) (p3627 a b) (p3621 a b)
theorem p5300 : (c1204 a b) = (c1206 a b) := tc_sym (p5299 a b)
theorem p5301 : (c1206 a b) = (c1204 a b) := tc_sym (p5300 a b)
theorem p5302 : (c322 a b) = (c326 a b) := tc_sym (p5290 a b)
theorem p5303 : (c322 a b) * TCGen.eval a b TCGen.b = (c175 a b) := tc_cong a b (p5302 a b) (p853 a b) rfl
theorem p5304 : (c175 a b) * TCGen.eval a b TCGen.B = (c322 a b) := tc_inv a b (p5303 a b)
theorem p5305 : (c319 a b) = (c327 a b) := tc_sym (p5294 a b)
theorem p5306 : (c319 a b) * TCGen.eval a b TCGen.B = (c173 a b) := tc_cong a b (p5305 a b) (p856 a b) rfl
theorem p5307 : (c173 a b) * TCGen.eval a b TCGen.b = (c319 a b) := tc_inv a b (p5306 a b)
theorem p5308 : (c1658 a b) = (c1669 a b) := tc_sym (p5297 a b)
theorem p5309 : (c1659 a b) = (c1670 a b) := tc_col a b (p5308 a b) (p5146 a b) (p5180 a b)
theorem p5310 : (c1670 a b) = (c1659 a b) := tc_sym (p5309 a b)
theorem p5311 : (c1204 a b) = (c1206 a b) := tc_sym (p5301 a b)
theorem p5312 : (c1204 a b) * TCGen.eval a b TCGen.a = (c322 a b) := tc_cong a b (p5311 a b) (p3626 a b) rfl
theorem p5313 : (c322 a b) * TCGen.eval a b TCGen.A = (c1204 a b) := tc_inv a b (p5312 a b)
theorem p5314 : (c1204 a b) = (c1206 a b) := tc_sym (p5301 a b)
theorem p5315 : (c1204 a b) * TCGen.eval a b TCGen.b = (c1205 a b) := tc_cong a b (p5314 a b) (p3625 a b) rfl
theorem p5316 : (c1205 a b) * TCGen.eval a b TCGen.B = (c1204 a b) := tc_inv a b (p5315 a b)
theorem p5317 : (c1659 a b) = (c1670 a b) := tc_sym (p5310 a b)
theorem p5318 : (c1659 a b) * TCGen.eval a b TCGen.B = (c1671 a b) := tc_cong a b (p5317 a b) (p5182 a b) rfl
theorem p5319 : (c1671 a b) * TCGen.eval a b TCGen.b = (c1659 a b) := tc_inv a b (p5318 a b)
theorem p5320 : (c1658 a b) * TCGen.eval a b TCGen.b = (c1711 a b) := rfl
theorem p5321 : (c1711 a b) * TCGen.eval a b TCGen.B = (c1658 a b) := tc_inv a b (p5320 a b)
theorem p5322 : (c1711 a b) * TCGen.eval a b TCGen.b = (c1712 a b) := rfl
theorem p5323 : (c1712 a b) * TCGen.eval a b TCGen.B = (c1711 a b) := tc_inv a b (p5322 a b)
theorem p5324 : (c1712 a b) * TCGen.eval a b TCGen.a = (c1713 a b) := rfl
theorem p5325 : (c1713 a b) * TCGen.eval a b TCGen.A = (c1712 a b) := tc_inv a b (p5324 a b)
theorem p5326 : (c1713 a b) * TCGen.eval a b TCGen.b = (c1714 a b) := rfl
theorem p5327 : (c1714 a b) * TCGen.eval a b TCGen.B = (c1713 a b) := tc_inv a b (p5326 a b)
theorem p5328 : (c1714 a b) * TCGen.eval a b TCGen.b = (c1222 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4831 a b)) (p845 a b)) (p843 a b)) (p5144 a b)) (p5320 a b)) (p5322 a b)) (p5324 a b)) (p5326 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p62 a b)) (p4882 a b)) (p3673 a b)) rfl
theorem p5329 : (c1222 a b) * TCGen.eval a b TCGen.B = (c1714 a b) := tc_inv a b (p5328 a b)
theorem p5330 : (c1658 a b) * TCGen.eval a b TCGen.B = (c1715 a b) := rfl
theorem p5331 : (c1715 a b) * TCGen.eval a b TCGen.b = (c1658 a b) := tc_inv a b (p5330 a b)
theorem p5332 : (c1715 a b) * TCGen.eval a b TCGen.B = (c1716 a b) := rfl
theorem p5333 : (c1716 a b) * TCGen.eval a b TCGen.b = (c1715 a b) := tc_inv a b (p5332 a b)
theorem p5334 : (c1716 a b) * TCGen.eval a b TCGen.a = (c1717 a b) := rfl
theorem p5336 : (c1717 a b) * TCGen.eval a b TCGen.B = (c1718 a b) := rfl
theorem p5337 : (c1718 a b) * TCGen.eval a b TCGen.b = (c1717 a b) := tc_inv a b (p5336 a b)
theorem p5338 : (c1718 a b) * TCGen.eval a b TCGen.B = (c1222 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4831 a b)) (p462 a b)) (p5304 a b)) (p5144 a b)) (p5330 a b)) (p5332 a b)) (p5334 a b)) (p5336 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4854 a b)) (p5086 a b)) (p3673 a b)) rfl
theorem p5339 : (c1222 a b) * TCGen.eval a b TCGen.b = (c1718 a b) := tc_inv a b (p5338 a b)
theorem p5340 : (c1633 a b) * TCGen.eval a b TCGen.a = (c1719 a b) := rfl
theorem p5341 : (c1719 a b) * TCGen.eval a b TCGen.A = (c1633 a b) := tc_inv a b (p5340 a b)
theorem p5342 : (c1719 a b) * TCGen.eval a b TCGen.b = (c1720 a b) := rfl
theorem p5344 : (c1720 a b) * TCGen.eval a b TCGen.a = (c1721 a b) := rfl
theorem p5346 : (c1721 a b) * TCGen.eval a b TCGen.a = (c1606 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4831 a b)) (p208 a b)) (p58 a b)) (p582 a b)) (p4889 a b)) (p5052 a b)) (p5340 a b)) (p5342 a b)) (p5344 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p62 a b)) (p4859 a b)) (p1074 a b)) (p67 a b)) (p4978 a b)) (p4980 a b)) rfl
theorem p5347 : (c1606 a b) * TCGen.eval a b TCGen.A = (c1721 a b) := tc_inv a b (p5346 a b)
theorem p5348 : (c303 a b) * TCGen.eval a b TCGen.a = (c1722 a b) := rfl
theorem p5349 : (c1722 a b) * TCGen.eval a b TCGen.A = (c303 a b) := tc_inv a b (p5348 a b)
theorem p5350 : (c1722 a b) * TCGen.eval a b TCGen.a = (c1723 a b) := rfl
theorem p5351 : (c1723 a b) * TCGen.eval a b TCGen.A = (c1722 a b) := tc_inv a b (p5350 a b)
theorem p5352 : (c1723 a b) * TCGen.eval a b TCGen.B = (c1724 a b) := rfl
theorem p5353 : (c1724 a b) * TCGen.eval a b TCGen.b = (c1723 a b) := tc_inv a b (p5352 a b)
theorem p5354 : (c1724 a b) * TCGen.eval a b TCGen.a = (c1668 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4831 a b)) (p208 a b)) (p58 a b)) (p209 a b)) (p213 a b)) (p269 a b)) (p4885 a b)) (p801 a b)) (p799 a b)) (p5348 a b)) (p5350 a b)) (p5352 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4854 a b)) (p4970 a b)) (p5173 a b)) rfl
theorem p5355 : (c1668 a b) * TCGen.eval a b TCGen.A = (c1724 a b) := tc_inv a b (p5354 a b)
theorem p5356 : (c154 a b) * TCGen.eval a b TCGen.a = (c1725 a b) := rfl
theorem p5357 : (c1725 a b) * TCGen.eval a b TCGen.A = (c154 a b) := tc_inv a b (p5356 a b)
theorem p5358 : (c1725 a b) * TCGen.eval a b TCGen.B = (c1726 a b) := rfl
theorem p5359 : (c1726 a b) * TCGen.eval a b TCGen.b = (c1725 a b) := tc_inv a b (p5358 a b)
theorem p5360 : (c1726 a b) * TCGen.eval a b TCGen.A = (c1727 a b) := rfl
theorem p5361 : (c1727 a b) * TCGen.eval a b TCGen.a = (c1726 a b) := tc_inv a b (p5360 a b)
theorem p5362 : (c1727 a b) * TCGen.eval a b TCGen.a = (c1654 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4831 a b)) (p208 a b)) (p383 a b)) (p373 a b)) (p374 a b)) (p189 a b)) (p400 a b)) (p3747 a b)) (p3746 a b)) (p5356 a b)) (p5358 a b)) (p5360 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4831 a b)) (p845 a b)) (p5134 a b)) rfl
theorem p5363 : (c1726 a b) = (c1654 a b) := tc_col a b rfl (p5361 a b) (p5362 a b)
theorem p5364 : (c1654 a b) = (c1726 a b) := tc_sym (p5363 a b)
theorem p5365 : (c1726 a b) = (c1654 a b) := tc_sym (p5364 a b)
theorem p5366 : (c1654 a b) = (c1726 a b) := tc_sym (p5365 a b)
theorem p5367 : (c1654 a b) * TCGen.eval a b TCGen.A = (c1727 a b) := tc_cong a b (p5366 a b) (p5360 a b) rfl
theorem p5368 : (c1727 a b) * TCGen.eval a b TCGen.a = (c1654 a b) := tc_inv a b (p5367 a b)
theorem p5369 : (c1654 a b) = (c1726 a b) := tc_sym (p5365 a b)
theorem p5370 : (c1654 a b) * TCGen.eval a b TCGen.b = (c1725 a b) := tc_cong a b (p5369 a b) (p5359 a b) rfl
theorem p5371 : (c1725 a b) * TCGen.eval a b TCGen.B = (c1654 a b) := tc_inv a b (p5370 a b)
theorem p5372 : (c944 a b) * TCGen.eval a b TCGen.a = (c1728 a b) := rfl
theorem p5373 : (c1728 a b) * TCGen.eval a b TCGen.A = (c944 a b) := tc_inv a b (p5372 a b)
theorem p5374 : (c1728 a b) * TCGen.eval a b TCGen.b = (c1729 a b) := rfl
theorem p5376 : (c1729 a b) * TCGen.eval a b TCGen.a = (c1730 a b) := rfl
theorem p5378 : (c1730 a b) * TCGen.eval a b TCGen.B = (c1731 a b) := rfl
theorem p5379 : (c1731 a b) * TCGen.eval a b TCGen.b = (c1730 a b) := tc_inv a b (p5378 a b)
theorem p5380 : (c1731 a b) * TCGen.eval a b TCGen.a = (c1732 a b) := rfl
theorem p5381 : (c1732 a b) * TCGen.eval a b TCGen.A = (c1731 a b) := tc_inv a b (p5380 a b)
theorem p5382 : (c1732 a b) * TCGen.eval a b TCGen.b = (c1733 a b) := rfl
theorem p5383 : (c1733 a b) * TCGen.eval a b TCGen.B = (c1732 a b) := tc_inv a b (p5382 a b)
theorem p5384 : (c1733 a b) * TCGen.eval a b TCGen.a = (c1734 a b) := rfl
theorem p5385 : (c1734 a b) * TCGen.eval a b TCGen.A = (c1733 a b) := tc_inv a b (p5384 a b)
theorem p5386 : (c1734 a b) * TCGen.eval a b TCGen.B = (c1735 a b) := rfl
theorem p5387 : (c1735 a b) * TCGen.eval a b TCGen.b = (c1734 a b) := tc_inv a b (p5386 a b)
theorem p5388 : (c1735 a b) * TCGen.eval a b TCGen.a = (c1688 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4831 a b)) (p845 a b)) (p2820 a b)) (p2818 a b)) (p5372 a b)) (p5374 a b)) (p5376 a b)) (p5378 a b)) (p5380 a b)) (p5382 a b)) (p5384 a b)) (p5386 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4854 a b)) (p4970 a b)) (p5222 a b)) rfl
theorem p5389 : (c1688 a b) * TCGen.eval a b TCGen.A = (c1735 a b) := tc_inv a b (p5388 a b)
theorem p5390 : (c1725 a b) * TCGen.eval a b TCGen.a = (c1736 a b) := rfl
theorem p5392 : (c1736 a b) * TCGen.eval a b TCGen.b = (c1737 a b) := rfl
theorem p5394 : (c1737 a b) * TCGen.eval a b TCGen.A = (c1738 a b) := rfl
theorem p5395 : (c1738 a b) * TCGen.eval a b TCGen.a = (c1737 a b) := tc_inv a b (p5394 a b)
theorem p5396 : (c1738 a b) * TCGen.eval a b TCGen.b = (c1739 a b) := rfl
theorem p5397 : (c1739 a b) * TCGen.eval a b TCGen.B = (c1738 a b) := tc_inv a b (p5396 a b)
theorem p5398 : (c1739 a b) * TCGen.eval a b TCGen.a = (c1740 a b) := rfl
theorem p5399 : (c1740 a b) * TCGen.eval a b TCGen.A = (c1739 a b) := tc_inv a b (p5398 a b)
theorem p5400 : (c1740 a b) * TCGen.eval a b TCGen.b = (c1741 a b) := rfl
theorem p5401 : (c1741 a b) * TCGen.eval a b TCGen.B = (c1740 a b) := tc_inv a b (p5400 a b)
theorem p5402 : (c1741 a b) * TCGen.eval a b TCGen.A = (c1742 a b) := rfl
theorem p5403 : (c1742 a b) * TCGen.eval a b TCGen.a = (c1741 a b) := tc_inv a b (p5402 a b)
theorem p5404 : (c1742 a b) * TCGen.eval a b TCGen.b = (c1606 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4831 a b)) (p845 a b)) (p5134 a b)) (p5370 a b)) (p5390 a b)) (p5392 a b)) (p5394 a b)) (p5396 a b)) (p5398 a b)) (p5400 a b)) (p5402 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p62 a b)) (p64 a b)) (p4978 a b)) (p4980 a b)) rfl
theorem p5405 : (c1606 a b) * TCGen.eval a b TCGen.B = (c1742 a b) := tc_inv a b (p5404 a b)
theorem p5406 : (c1654 a b) * TCGen.eval a b TCGen.B = (c1743 a b) := rfl
theorem p5408 : (c1743 a b) * TCGen.eval a b TCGen.a = (c1744 a b) := rfl
theorem p5409 : (c1744 a b) * TCGen.eval a b TCGen.A = (c1743 a b) := tc_inv a b (p5408 a b)
theorem p5410 : (c1744 a b) * TCGen.eval a b TCGen.b = (c1745 a b) := rfl
theorem p5411 : (c1745 a b) * TCGen.eval a b TCGen.B = (c1744 a b) := tc_inv a b (p5410 a b)
theorem p5412 : (c1745 a b) * TCGen.eval a b TCGen.A = (c1746 a b) := rfl
theorem p5413 : (c1746 a b) * TCGen.eval a b TCGen.a = (c1745 a b) := tc_inv a b (p5412 a b)
theorem p5414 : (c1746 a b) * TCGen.eval a b TCGen.B = (c1747 a b) := rfl
theorem p5415 : (c1747 a b) * TCGen.eval a b TCGen.b = (c1746 a b) := tc_inv a b (p5414 a b)
theorem p5416 : (c1747 a b) * TCGen.eval a b TCGen.a = (c1748 a b) := rfl
theorem p5417 : (c1748 a b) * TCGen.eval a b TCGen.A = (c1747 a b) := tc_inv a b (p5416 a b)
theorem p5418 : (c1748 a b) * TCGen.eval a b TCGen.b = (c1749 a b) := rfl
theorem p5419 : (c1749 a b) * TCGen.eval a b TCGen.B = (c1748 a b) := tc_inv a b (p5418 a b)
theorem p5420 : (c1749 a b) * TCGen.eval a b TCGen.A = (c1750 a b) := rfl
theorem p5421 : (c1750 a b) * TCGen.eval a b TCGen.a = (c1749 a b) := tc_inv a b (p5420 a b)
theorem p5422 : (c1750 a b) * TCGen.eval a b TCGen.B = (c1751 a b) := rfl
theorem p5423 : (c1751 a b) * TCGen.eval a b TCGen.b = (c1750 a b) := tc_inv a b (p5422 a b)
theorem p5424 : (c1751 a b) * TCGen.eval a b TCGen.a = (c1676 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4831 a b)) (p845 a b)) (p5134 a b)) (p5406 a b)) (p5408 a b)) (p5410 a b)) (p5412 a b)) (p5414 a b)) (p5416 a b)) (p5418 a b)) (p5420 a b)) (p5422 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4854 a b)) (p4893 a b)) (p5194 a b)) rfl
theorem p5425 : (c1676 a b) * TCGen.eval a b TCGen.A = (c1751 a b) := tc_inv a b (p5424 a b)
theorem p5426 : (c324 a b) * TCGen.eval a b TCGen.b = (c1752 a b) := rfl
theorem p5427 : (c1752 a b) * TCGen.eval a b TCGen.B = (c324 a b) := tc_inv a b (p5426 a b)
theorem p5428 : (c1752 a b) * TCGen.eval a b TCGen.b = (c1753 a b) := rfl
theorem p5429 : (c1753 a b) * TCGen.eval a b TCGen.B = (c1752 a b) := tc_inv a b (p5428 a b)
theorem p5430 : (c1753 a b) * TCGen.eval a b TCGen.b = (c1754 a b) := rfl
theorem p5431 : (c1754 a b) * TCGen.eval a b TCGen.B = (c1753 a b) := tc_inv a b (p5430 a b)
theorem p5432 : (c1754 a b) * TCGen.eval a b TCGen.a = (c1755 a b) := rfl
theorem p5434 : (c1755 a b) * TCGen.eval a b TCGen.b = (c1756 a b) := rfl
theorem p5436 : (c1756 a b) * TCGen.eval a b TCGen.b = (c1688 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4831 a b)) (p845 a b)) (p843 a b)) (p5303 a b)) (p846 a b)) (p5426 a b)) (p5428 a b)) (p5430 a b)) (p5432 a b)) (p5434 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p62 a b)) (p4882 a b)) (p5085 a b)) (p4970 a b)) (p5222 a b)) rfl
theorem p5437 : (c1688 a b) * TCGen.eval a b TCGen.B = (c1756 a b) := tc_inv a b (p5436 a b)
theorem p5438 : (c944 a b) * TCGen.eval a b TCGen.B = (c1757 a b) := rfl
theorem p5439 : (c1757 a b) * TCGen.eval a b TCGen.b = (c944 a b) := tc_inv a b (p5438 a b)
theorem p5440 : (c1757 a b) * TCGen.eval a b TCGen.B = (c1758 a b) := rfl
theorem p5441 : (c1758 a b) * TCGen.eval a b TCGen.b = (c1757 a b) := tc_inv a b (p5440 a b)
theorem p5442 : (c1758 a b) * TCGen.eval a b TCGen.a = (c1759 a b) := rfl
theorem p5443 : (c1759 a b) * TCGen.eval a b TCGen.A = (c1758 a b) := tc_inv a b (p5442 a b)
theorem p5444 : (c1759 a b) * TCGen.eval a b TCGen.B = (c1760 a b) := rfl
theorem p5445 : (c1760 a b) * TCGen.eval a b TCGen.b = (c1759 a b) := tc_inv a b (p5444 a b)
theorem p5446 : (c1760 a b) * TCGen.eval a b TCGen.B = (c424 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4831 a b)) (p462 a b)) (p5304 a b)) (p842 a b)) (p2820 a b)) (p2818 a b)) (p5438 a b)) (p5440 a b)) (p5442 a b)) (p5444 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c26 a b)) (p4854 a b)) (p5086 a b)) (p4881 a b)) (p4859 a b)) (p1162 a b)) rfl
theorem p5447 : (c424 a b) * TCGen.eval a b TCGen.b = (c1760 a b) := tc_inv a b (p5446 a b)
theorem p5448 : (c1657 a b) * TCGen.eval a b TCGen.a = (c1761 a b) := rfl
theorem p5449 : (c1761 a b) * TCGen.eval a b TCGen.A = (c1657 a b) := tc_inv a b (p5448 a b)
theorem p5451 : (c644 a b) * TCGen.eval a b TCGen.B = (c1762 a b) := rfl
theorem p5452 : (c1762 a b) * TCGen.eval a b TCGen.b = (c644 a b) := tc_inv a b (p5451 a b)
theorem p5454 : (c1657 a b) * TCGen.eval a b TCGen.B = (c1763 a b) := rfl
theorem p5455 : (c1763 a b) * TCGen.eval a b TCGen.b = (c1657 a b) := tc_inv a b (p5454 a b)
theorem p5457 : (c1655 a b) * TCGen.eval a b TCGen.b = (c1764 a b) := rfl
theorem p5458 : (c1764 a b) * TCGen.eval a b TCGen.B = (c1655 a b) := tc_inv a b (p5457 a b)
theorem p5460 : (c1666 a b) * TCGen.eval a b TCGen.b = (c1765 a b) := rfl
theorem p5461 : (c1765 a b) * TCGen.eval a b TCGen.B = (c1666 a b) := tc_inv a b (p5460 a b)
theorem p5463 : (c1161 a b) * TCGen.eval a b TCGen.b = (c1766 a b) := rfl
theorem p5464 : (c1766 a b) * TCGen.eval a b TCGen.B = (c1161 a b) := tc_inv a b (p5463 a b)
theorem p5465 : (c1766 a b) * TCGen.eval a b TCGen.a = (c1714 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p4875 a b)) (p3423 a b)) (p5463 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p4882 a b)) (p3673 a b)) (p5329 a b)) rfl
theorem p5466 : (c1714 a b) * TCGen.eval a b TCGen.A = (c1766 a b) := tc_inv a b (p5465 a b)
theorem p5467 : (c432 a b) * TCGen.eval a b TCGen.a = (c1767 a b) := rfl
theorem p5468 : (c1767 a b) * TCGen.eval a b TCGen.A = (c432 a b) := tc_inv a b (p5467 a b)
theorem p5469 : (c1767 a b) * TCGen.eval a b TCGen.a = (c1220 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p66 a b)) (p1182 a b)) (p1184 a b)) (p1186 a b)) (p1188 a b)) (p5467 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p4882 a b)) (p3673 a b)) (p3671 a b)) (p3669 a b)) rfl
theorem p5471 : (c1160 a b) * TCGen.eval a b TCGen.A = (c1768 a b) := rfl
theorem p5472 : (c1768 a b) * TCGen.eval a b TCGen.a = (c1160 a b) := tc_inv a b (p5471 a b)
theorem p5473 : (c1697 a b) * TCGen.eval a b TCGen.A = (c1769 a b) := rfl
theorem p5474 : (c1769 a b) * TCGen.eval a b TCGen.a = (c1697 a b) := tc_inv a b (p5473 a b)
theorem p5475 : (c1769 a b) * TCGen.eval a b TCGen.a = (c1705 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p4875 a b)) (p5471 a b)) (p5472 a b)) (p5242 a b)) (p5473 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p4978 a b)) (p4980 a b)) (p4981 a b)) (p5262 a b)) rfl
theorem p5476 : (c1697 a b) = (c1705 a b) := tc_col a b rfl (p5474 a b) (p5475 a b)
theorem p5477 : (c1705 a b) = (c1697 a b) := tc_sym (p5476 a b)
theorem p5478 : (c1697 a b) = (c1705 a b) := tc_sym (p5477 a b)
theorem p5479 : (c1698 a b) = (c1605 a b) := tc_col a b (p5478 a b) (p5244 a b) (p5263 a b)
theorem p5480 : (c1605 a b) = (c1698 a b) := tc_sym (p5479 a b)
theorem p5481 : (c1698 a b) = (c1605 a b) := tc_sym (p5480 a b)
theorem p5482 : (c1605 a b) = (c1698 a b) := tc_sym (p5481 a b)
theorem p5483 : (c1607 a b) = (c1699 a b) := tc_col a b (p5482 a b) (p4982 a b) (p5246 a b)
theorem p5484 : (c1699 a b) = (c1607 a b) := tc_sym (p5483 a b)
theorem p5485 : (c1605 a b) = (c1698 a b) := tc_sym (p5481 a b)
theorem p5486 : (c1605 a b) * TCGen.eval a b TCGen.B = (c1697 a b) := tc_cong a b (p5485 a b) (p5245 a b) rfl
theorem p5487 : (c1697 a b) * TCGen.eval a b TCGen.b = (c1605 a b) := tc_inv a b (p5486 a b)
theorem p5488 : (c1607 a b) = (c1699 a b) := tc_sym (p5484 a b)
theorem p5489 : (c1708 a b) = (c1700 a b) := tc_col a b (p5488 a b) (p5271 a b) (p5248 a b)
theorem p5490 : (c1700 a b) = (c1708 a b) := tc_sym (p5489 a b)
theorem p5491 : (c1708 a b) = (c1700 a b) := tc_sym (p5490 a b)
theorem p5492 : (c1700 a b) = (c1708 a b) := tc_sym (p5491 a b)
theorem p5493 : (c1700 a b) * TCGen.eval a b TCGen.B = (c1607 a b) := tc_cong a b (p5492 a b) (p5272 a b) rfl
theorem p5494 : (c1607 a b) * TCGen.eval a b TCGen.b = (c1700 a b) := tc_inv a b (p5493 a b)
theorem p5495 : (c1697 a b) * TCGen.eval a b TCGen.a = (c1770 a b) := rfl
theorem p5496 : (c1770 a b) * TCGen.eval a b TCGen.A = (c1697 a b) := tc_inv a b (p5495 a b)
theorem p5497 : (c1770 a b) * TCGen.eval a b TCGen.b = (c1771 a b) := rfl
theorem p5498 : (c1771 a b) * TCGen.eval a b TCGen.B = (c1770 a b) := tc_inv a b (p5497 a b)
theorem p5499 : (c1771 a b) * TCGen.eval a b TCGen.b = (c1772 a b) := rfl
theorem p5500 : (c1772 a b) * TCGen.eval a b TCGen.B = (c1771 a b) := tc_inv a b (p5499 a b)
theorem p5501 : (c1772 a b) * TCGen.eval a b TCGen.a = (c1756 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p4875 a b)) (p5242 a b)) (p5495 a b)) (p5497 a b)) (p5499 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p4882 a b)) (p5085 a b)) (p4970 a b)) (p5222 a b)) (p5437 a b)) rfl
theorem p5502 : (c1756 a b) * TCGen.eval a b TCGen.A = (c1772 a b) := tc_inv a b (p5501 a b)
theorem p5503 : (c1770 a b) * TCGen.eval a b TCGen.B = (c1773 a b) := rfl
theorem p5504 : (c1773 a b) * TCGen.eval a b TCGen.b = (c1770 a b) := tc_inv a b (p5503 a b)
theorem p5505 : (c1773 a b) * TCGen.eval a b TCGen.B = (c1774 a b) := rfl
theorem p5506 : (c1774 a b) * TCGen.eval a b TCGen.b = (c1773 a b) := tc_inv a b (p5505 a b)
theorem p5507 : (c1774 a b) * TCGen.eval a b TCGen.a = (c1765 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p4978 a b)) (p5486 a b)) (p5495 a b)) (p5503 a b)) (p5505 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p63 a b)) (p4854 a b)) (p4970 a b)) (p5176 a b)) (p5460 a b)) rfl
theorem p5508 : (c1765 a b) * TCGen.eval a b TCGen.A = (c1774 a b) := tc_inv a b (p5507 a b)
theorem p5509 : (c518 a b) * TCGen.eval a b TCGen.a = (c1775 a b) := rfl
theorem p5510 : (c1775 a b) * TCGen.eval a b TCGen.A = (c518 a b) := tc_inv a b (p5509 a b)
theorem p5511 : (c1775 a b) * TCGen.eval a b TCGen.b = (c1776 a b) := rfl
theorem p5513 : (c1776 a b) * TCGen.eval a b TCGen.a = (c1777 a b) := rfl
theorem p5514 : (c1777 a b) * TCGen.eval a b TCGen.A = (c1776 a b) := tc_inv a b (p5513 a b)
theorem p5515 : (c1777 a b) * TCGen.eval a b TCGen.a = (c1778 a b) := rfl
theorem p5516 : (c1778 a b) * TCGen.eval a b TCGen.A = (c1777 a b) := tc_inv a b (p5515 a b)
theorem p5517 : (c1778 a b) * TCGen.eval a b TCGen.a = (c1779 a b) := rfl
theorem p5518 : (c1779 a b) * TCGen.eval a b TCGen.A = (c1778 a b) := tc_inv a b (p5517 a b)
theorem p5519 : (c1779 a b) * TCGen.eval a b TCGen.b = (c1780 a b) := rfl
theorem p5520 : (c1780 a b) * TCGen.eval a b TCGen.B = (c1779 a b) := tc_inv a b (p5519 a b)
theorem p5521 : (c1780 a b) * TCGen.eval a b TCGen.a = (c1221 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p66 a b)) (p1073 a b)) (p1162 a b)) (p1166 a b)) (p1452 a b)) (p5509 a b)) (p5511 a b)) (p5513 a b)) (p5515 a b)) (p5517 a b)) (p5519 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p4882 a b)) (p3673 a b)) (p3671 a b)) rfl
theorem p5522 : (c1221 a b) * TCGen.eval a b TCGen.A = (c1780 a b) := tc_inv a b (p5521 a b)
theorem p5523 : (c1761 a b) * TCGen.eval a b TCGen.a = (c1781 a b) := rfl
theorem p5524 : (c1781 a b) * TCGen.eval a b TCGen.A = (c1761 a b) := tc_inv a b (p5523 a b)
theorem p5525 : (c1781 a b) * TCGen.eval a b TCGen.a = (c1782 a b) := rfl
theorem p5526 : (c1782 a b) * TCGen.eval a b TCGen.A = (c1781 a b) := tc_inv a b (p5525 a b)
theorem p5527 : (c1782 a b) * TCGen.eval a b TCGen.B = (c1783 a b) := rfl
theorem p5528 : (c1783 a b) * TCGen.eval a b TCGen.b = (c1782 a b) := tc_inv a b (p5527 a b)
theorem p5529 : (c1783 a b) * TCGen.eval a b TCGen.a = (c1727 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p66 a b)) (p1073 a b)) (p5143 a b)) (p5448 a b)) (p5523 a b)) (p5525 a b)) (p5527 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p63 a b)) (p61 a b)) (p59 a b)) (p207 a b)) (p845 a b)) (p5134 a b)) (p5367 a b)) rfl
theorem p5530 : (c1727 a b) * TCGen.eval a b TCGen.A = (c1783 a b) := tc_inv a b (p5529 a b)
theorem p5531 : (c430 a b) * TCGen.eval a b TCGen.b = (c1784 a b) := rfl
theorem p5532 : (c1784 a b) * TCGen.eval a b TCGen.B = (c430 a b) := tc_inv a b (p5531 a b)
theorem p5533 : (c1784 a b) * TCGen.eval a b TCGen.A = (c1785 a b) := rfl
theorem p5534 : (c1785 a b) * TCGen.eval a b TCGen.a = (c1784 a b) := tc_inv a b (p5533 a b)
theorem p5535 : (c1784 a b) * TCGen.eval a b TCGen.a = (c1742 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p66 a b)) (p1182 a b)) (p1650 a b)) (p1649 a b)) (p1184 a b)) (p5531 a b)) (p5533 a b)) (p5534 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p4978 a b)) (p4980 a b)) (p5347 a b)) (p5346 a b)) (p5405 a b)) rfl
theorem p5536 : (c1742 a b) * TCGen.eval a b TCGen.A = (c1784 a b) := tc_inv a b (p5535 a b)
theorem p5537 : (c1154 a b) * TCGen.eval a b TCGen.a = (c1786 a b) := rfl
theorem p5539 : (c1786 a b) * TCGen.eval a b TCGen.a = (c1787 a b) := rfl
theorem p5541 : (c1787 a b) * TCGen.eval a b TCGen.b = (c1788 a b) := rfl
theorem p5543 : (c1788 a b) * TCGen.eval a b TCGen.b = (c1789 a b) := rfl
theorem p5544 : (c1789 a b) * TCGen.eval a b TCGen.B = (c1788 a b) := tc_inv a b (p5543 a b)
theorem p5545 : (c1789 a b) * TCGen.eval a b TCGen.a = (c1790 a b) := rfl
theorem p5546 : (c1790 a b) * TCGen.eval a b TCGen.A = (c1789 a b) := tc_inv a b (p5545 a b)
theorem p5547 : (c1790 a b) * TCGen.eval a b TCGen.a = (c1791 a b) := rfl
theorem p5548 : (c1791 a b) * TCGen.eval a b TCGen.A = (c1790 a b) := tc_inv a b (p5547 a b)
theorem p5549 : (c1791 a b) * TCGen.eval a b TCGen.b = (c1792 a b) := rfl
theorem p5550 : (c1792 a b) * TCGen.eval a b TCGen.B = (c1791 a b) := tc_inv a b (p5549 a b)
theorem p5551 : (c1792 a b) * TCGen.eval a b TCGen.b = (c1668 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p66 a b)) (p1182 a b)) (p3405 a b)) (p5537 a b)) (p5539 a b)) (p5541 a b)) (p5543 a b)) (p5545 a b)) (p5547 a b)) (p5549 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p4882 a b)) (p5085 a b)) (p4970 a b)) (p5173 a b)) rfl
theorem p5552 : (c1668 a b) * TCGen.eval a b TCGen.B = (c1792 a b) := tc_inv a b (p5551 a b)
theorem p5553 : (c1037 a b) * TCGen.eval a b TCGen.a = (c1160 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p66 a b)) (p68 a b)) (p1067 a b)) (p1066 a b)) (p70 a b)) (p268 a b)) (p266 a b)) (p265 a b)) (p988 a b)) (p3083 a b)) (p3491 a b)) (p3490 a b)) (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p4875 a b)) rfl
theorem p5554 : (c1037 a b) = (c1768 a b) := tc_col_i a b (p5553 a b) (p5471 a b) rfl
theorem p5555 : (c1768 a b) = (c1037 a b) := tc_sym (p5554 a b)
theorem p5556 : (c1037 a b) = (c1768 a b) := tc_sym (p5555 a b)
theorem p5557 : (c1037 a b) * TCGen.eval a b TCGen.a = (c1160 a b) := tc_cong a b (p5556 a b) (p5472 a b) rfl
theorem p5558 : (c1160 a b) * TCGen.eval a b TCGen.A = (c1037 a b) := tc_inv a b (p5557 a b)
theorem p5559 : (c409 a b) * TCGen.eval a b TCGen.B = (c1793 a b) := rfl
theorem p5560 : (c1793 a b) * TCGen.eval a b TCGen.b = (c409 a b) := tc_inv a b (p5559 a b)
theorem p5561 : (c1793 a b) * TCGen.eval a b TCGen.a = (c1794 a b) := rfl
theorem p5563 : (c1794 a b) * TCGen.eval a b TCGen.a = (c1795 a b) := rfl
theorem p5564 : (c1795 a b) * TCGen.eval a b TCGen.A = (c1794 a b) := tc_inv a b (p5563 a b)
theorem p5565 : (c1795 a b) * TCGen.eval a b TCGen.B = (c1710 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p66 a b)) (p68 a b)) (p1094 a b)) (p1096 a b)) (p1098 a b)) (p1100 a b)) (p5559 a b)) (p5561 a b)) (p5563 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p63 a b)) (p4854 a b)) (p4970 a b)) (p5173 a b)) (p5279 a b)) rfl
theorem p5566 : (c1710 a b) * TCGen.eval a b TCGen.b = (c1795 a b) := tc_inv a b (p5565 a b)
theorem p5567 : (c1161 a b) * TCGen.eval a b TCGen.B = (c1796 a b) := rfl
theorem p5568 : (c1796 a b) * TCGen.eval a b TCGen.b = (c1161 a b) := tc_inv a b (p5567 a b)
theorem p5569 : (c1796 a b) * TCGen.eval a b TCGen.a = (c1797 a b) := rfl
theorem p5570 : (c1797 a b) * TCGen.eval a b TCGen.A = (c1796 a b) := tc_inv a b (p5569 a b)
theorem p5571 : (c1797 a b) * TCGen.eval a b TCGen.b = (c1798 a b) := rfl
theorem p5572 : (c1798 a b) * TCGen.eval a b TCGen.B = (c1797 a b) := tc_inv a b (p5571 a b)
theorem p5573 : (c1798 a b) * TCGen.eval a b TCGen.a = (c1799 a b) := rfl
theorem p5574 : (c1799 a b) * TCGen.eval a b TCGen.A = (c1798 a b) := tc_inv a b (p5573 a b)
theorem p5575 : (c1799 a b) * TCGen.eval a b TCGen.B = (c1800 a b) := rfl
theorem p5576 : (c1800 a b) * TCGen.eval a b TCGen.b = (c1799 a b) := tc_inv a b (p5575 a b)
theorem p5577 : (c1800 a b) * TCGen.eval a b TCGen.a = (c1801 a b) := rfl
theorem p5578 : (c1801 a b) * TCGen.eval a b TCGen.A = (c1800 a b) := tc_inv a b (p5577 a b)
theorem p5579 : (c1801 a b) * TCGen.eval a b TCGen.b = (c1802 a b) := rfl
theorem p5580 : (c1802 a b) * TCGen.eval a b TCGen.B = (c1801 a b) := tc_inv a b (p5579 a b)
theorem p5581 : (c1802 a b) * TCGen.eval a b TCGen.a = (c660 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p4875 a b)) (p3423 a b)) (p5567 a b)) (p5569 a b)) (p5571 a b)) (p5573 a b)) (p5575 a b)) (p5577 a b)) (p5579 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p63 a b)) (p61 a b)) (p209 a b)) (p211 a b)) (p4887 a b)) rfl
theorem p5582 : (c660 a b) * TCGen.eval a b TCGen.A = (c1802 a b) := tc_inv a b (p5581 a b)
theorem p5583 : (c417 a b) * TCGen.eval a b TCGen.b = (c1803 a b) := rfl
theorem p5584 : (c1803 a b) * TCGen.eval a b TCGen.B = (c417 a b) := tc_inv a b (p5583 a b)
theorem p5585 : (c1803 a b) * TCGen.eval a b TCGen.A = (c1804 a b) := rfl
theorem p5587 : (c1804 a b) * TCGen.eval a b TCGen.b = (c1805 a b) := rfl
theorem p5588 : (c1805 a b) * TCGen.eval a b TCGen.B = (c1804 a b) := tc_inv a b (p5587 a b)
theorem p5589 : (c1805 a b) * TCGen.eval a b TCGen.a = (c1806 a b) := rfl
theorem p5590 : (c1806 a b) * TCGen.eval a b TCGen.A = (c1805 a b) := tc_inv a b (p5589 a b)
theorem p5591 : (c1806 a b) * TCGen.eval a b TCGen.b = (c1807 a b) := rfl
theorem p5592 : (c1807 a b) * TCGen.eval a b TCGen.B = (c1806 a b) := tc_inv a b (p5591 a b)
theorem p5593 : (c1807 a b) * TCGen.eval a b TCGen.A = (c1808 a b) := rfl
theorem p5594 : (c1808 a b) * TCGen.eval a b TCGen.a = (c1807 a b) := tc_inv a b (p5593 a b)
theorem p5595 : (c1808 a b) * TCGen.eval a b TCGen.b = (c1809 a b) := rfl
theorem p5596 : (c1809 a b) * TCGen.eval a b TCGen.B = (c1808 a b) := tc_inv a b (p5595 a b)
theorem p5597 : (c1809 a b) * TCGen.eval a b TCGen.a = (c1645 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p4875 a b)) (p5558 a b)) (p3084 a b)) (p1146 a b)) (p5583 a b)) (p5585 a b)) (p5587 a b)) (p5589 a b)) (p5591 a b)) (p5593 a b)) (p5595 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p4882 a b)) (p5092 a b)) (p5112 a b)) rfl
theorem p5598 : (c1645 a b) * TCGen.eval a b TCGen.A = (c1809 a b) := tc_inv a b (p5597 a b)
theorem p5599 : (c1026 a b) * TCGen.eval a b TCGen.b = (c1810 a b) := rfl
theorem p5601 : (c1810 a b) * TCGen.eval a b TCGen.A = (c1811 a b) := rfl
theorem p5603 : (c1811 a b) * TCGen.eval a b TCGen.B = (c1812 a b) := rfl
theorem p5605 : (c1812 a b) * TCGen.eval a b TCGen.a = (c1813 a b) := rfl
theorem p5606 : (c1813 a b) * TCGen.eval a b TCGen.A = (c1812 a b) := tc_inv a b (p5605 a b)
theorem p5607 : (c1813 a b) * TCGen.eval a b TCGen.b = (c1814 a b) := rfl
theorem p5608 : (c1814 a b) * TCGen.eval a b TCGen.B = (c1813 a b) := tc_inv a b (p5607 a b)
theorem p5609 : (c1814 a b) * TCGen.eval a b TCGen.A = (c319 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p4875 a b)) (p5558 a b)) (p3085 a b)) (p3087 a b)) (p5599 a b)) (p5601 a b)) (p5603 a b)) (p5605 a b)) (p5607 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p63 a b)) (p4831 a b)) (p462 a b)) (p449 a b)) (p5307 a b)) rfl
theorem p5610 : (c319 a b) * TCGen.eval a b TCGen.a = (c1814 a b) := tc_inv a b (p5609 a b)
theorem p5611 : (c1796 a b) * TCGen.eval a b TCGen.B = (c1815 a b) := rfl
theorem p5612 : (c1815 a b) * TCGen.eval a b TCGen.b = (c1796 a b) := tc_inv a b (p5611 a b)
theorem p5613 : (c1815 a b) * TCGen.eval a b TCGen.B = (c1816 a b) := rfl
theorem p5614 : (c1816 a b) * TCGen.eval a b TCGen.b = (c1815 a b) := tc_inv a b (p5613 a b)
theorem p5615 : (c1816 a b) * TCGen.eval a b TCGen.a = (c1817 a b) := rfl
theorem p5616 : (c1817 a b) * TCGen.eval a b TCGen.A = (c1816 a b) := tc_inv a b (p5615 a b)
theorem p5617 : (c1817 a b) * TCGen.eval a b TCGen.B = (c1717 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p64 a b)) (p4978 a b)) (p5486 a b)) (p5243 a b)) (p3423 a b)) (p5567 a b)) (p5611 a b)) (p5613 a b)) (p5615 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c27 a b)) (p63 a b)) (p4854 a b)) (p5086 a b)) (p3673 a b)) (p5339 a b)) (p5337 a b)) rfl
theorem p5618 : (c1717 a b) * TCGen.eval a b TCGen.b = (c1817 a b) := tc_inv a b (p5617 a b)
theorem p5619 : (c1714 a b) * TCGen.eval a b TCGen.a = (c1818 a b) := rfl
theorem p5620 : (c1818 a b) * TCGen.eval a b TCGen.A = (c1714 a b) := tc_inv a b (p5619 a b)
theorem p5622 : (c1766 a b) * TCGen.eval a b TCGen.b = (c1819 a b) := rfl
theorem p5623 : (c1819 a b) * TCGen.eval a b TCGen.B = (c1766 a b) := tc_inv a b (p5622 a b)
theorem p5625 : (c518 a b) * TCGen.eval a b TCGen.b = (c1820 a b) := rfl
theorem p5626 : (c1820 a b) * TCGen.eval a b TCGen.B = (c518 a b) := tc_inv a b (p5625 a b)
theorem p5627 : (c1820 a b) * TCGen.eval a b TCGen.a = (c1821 a b) := rfl
theorem p5628 : (c1821 a b) * TCGen.eval a b TCGen.A = (c1820 a b) := tc_inv a b (p5627 a b)
theorem p5629 : (c1821 a b) * TCGen.eval a b TCGen.a = (c1822 a b) := rfl
theorem p5630 : (c1822 a b) * TCGen.eval a b TCGen.A = (c1821 a b) := tc_inv a b (p5629 a b)
theorem p5631 : (c1822 a b) * TCGen.eval a b TCGen.b = (c1721 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p66 a b)) (p1073 a b)) (p1162 a b)) (p1166 a b)) (p1452 a b)) (p5625 a b)) (p5627 a b)) (p5629 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p4978 a b)) (p4980 a b)) (p5347 a b)) rfl
theorem p5632 : (c1721 a b) * TCGen.eval a b TCGen.B = (c1822 a b) := tc_inv a b (p5631 a b)
theorem p5633 : (c1781 a b) * TCGen.eval a b TCGen.B = (c1823 a b) := rfl
theorem p5635 : (c1823 a b) * TCGen.eval a b TCGen.a = (c1824 a b) := rfl
theorem p5636 : (c1824 a b) * TCGen.eval a b TCGen.A = (c1823 a b) := tc_inv a b (p5635 a b)
theorem p5637 : (c1824 a b) * TCGen.eval a b TCGen.a = (c1825 a b) := rfl
theorem p5638 : (c1825 a b) * TCGen.eval a b TCGen.A = (c1824 a b) := tc_inv a b (p5637 a b)
theorem p5639 : (c1825 a b) * TCGen.eval a b TCGen.B = (c1188 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p66 a b)) (p1073 a b)) (p5143 a b)) (p5448 a b)) (p5523 a b)) (p5633 a b)) (p5635 a b)) (p5637 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p4875 a b)) (p5558 a b)) (p3491 a b)) rfl
theorem p5640 : (c1188 a b) * TCGen.eval a b TCGen.b = (c1825 a b) := tc_inv a b (p5639 a b)
theorem p5641 : (c1154 a b) * TCGen.eval a b TCGen.b = (c30 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p66 a b)) (p1182 a b)) (p1650 a b)) (p1649 a b)) (p3405 a b)) (p3403 a b)) (p3402 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p66 a b)) (p68 a b)) (p1067 a b)) (p1066 a b)) rfl
theorem p5642 : (c1154 a b) = (c406 a b) := tc_col_i a b (p5641 a b) (p1094 a b) rfl
theorem p5643 : (c406 a b) = (c1154 a b) := tc_sym (p5642 a b)
theorem p5644 : (c1154 a b) = (c406 a b) := tc_sym (p5643 a b)
theorem p5645 : (c406 a b) = (c1154 a b) := tc_sym (p5644 a b)
theorem p5646 : (c407 a b) = (c1786 a b) := tc_col a b (p5645 a b) (p1096 a b) (p5537 a b)
theorem p5647 : (c1786 a b) = (c407 a b) := tc_sym (p5646 a b)
theorem p5648 : (c406 a b) = (c1154 a b) := tc_sym (p5644 a b)
theorem p5649 : (c436 a b) = (c1153 a b) := tc_col a b (p5648 a b) (p1198 a b) (p3403 a b)
theorem p5650 : (c1153 a b) = (c436 a b) := tc_sym (p5649 a b)
theorem p5651 : (c406 a b) = (c1154 a b) := tc_sym (p5644 a b)
theorem p5652 : (c440 a b) = (c429 a b) := tc_col a b (p5651 a b) (p1208 a b) (p3404 a b)
theorem p5653 : (c429 a b) = (c440 a b) := tc_sym (p5652 a b)
theorem p5654 : (c440 a b) = (c429 a b) := tc_sym (p5653 a b)
theorem p5655 : (c407 a b) = (c1786 a b) := tc_sym (p5647 a b)
theorem p5656 : (c408 a b) = (c1787 a b) := tc_col a b (p5655 a b) (p1098 a b) (p5539 a b)
theorem p5657 : (c1787 a b) = (c408 a b) := tc_sym (p5656 a b)
theorem p5658 : (c436 a b) = (c1153 a b) := tc_sym (p5650 a b)
theorem p5659 : (c1155 a b) = (c1152 a b) := tc_col a b (p5658 a b) (p3406 a b) (p3401 a b)
theorem p5660 : (c1152 a b) = (c1155 a b) := tc_sym (p5659 a b)
theorem p5661 : (c1155 a b) = (c1152 a b) := tc_sym (p5660 a b)
theorem p5662 : (c429 a b) = (c440 a b) := tc_sym (p5654 a b)
theorem p5663 : (c430 a b) = (c441 a b) := tc_col a b (p5662 a b) (p1184 a b) (p1210 a b)
theorem p5664 : (c441 a b) = (c430 a b) := tc_sym (p5663 a b)
theorem p5665 : (c429 a b) = (c440 a b) := tc_sym (p5654 a b)
theorem p5666 : (c565 a b) = (c557 a b) := tc_col a b (p5665 a b) (p1650 a b) (p1630 a b)
theorem p5667 : (c557 a b) = (c565 a b) := tc_sym (p5666 a b)
theorem p5668 : (c565 a b) = (c557 a b) := tc_sym (p5667 a b)
theorem p5669 : (c429 a b) = (c440 a b) := tc_sym (p5654 a b)
theorem p5670 : (c429 a b) * TCGen.eval a b TCGen.b = (c406 a b) := tc_cong a b (p5669 a b) (p1209 a b) rfl
theorem p5671 : (c406 a b) * TCGen.eval a b TCGen.B = (c429 a b) := tc_inv a b (p5670 a b)
theorem p5672 : (c408 a b) = (c1787 a b) := tc_sym (p5657 a b)
theorem p5673 : (c408 a b) * TCGen.eval a b TCGen.b = (c1788 a b) := tc_cong a b (p5672 a b) (p5541 a b) rfl
theorem p5674 : (c1788 a b) * TCGen.eval a b TCGen.B = (c408 a b) := tc_inv a b (p5673 a b)
theorem p5675 : (c1152 a b) = (c1155 a b) := tc_sym (p5661 a b)
theorem p5676 : (c1152 a b) * TCGen.eval a b TCGen.B = (c436 a b) := tc_cong a b (p5675 a b) (p3407 a b) rfl
theorem p5677 : (c436 a b) * TCGen.eval a b TCGen.b = (c1152 a b) := tc_inv a b (p5676 a b)
theorem p5678 : (c430 a b) = (c441 a b) := tc_sym (p5664 a b)
theorem p5679 : (c431 a b) = (c442 a b) := tc_col a b (p5678 a b) (p1186 a b) (p1212 a b)
theorem p5680 : (c442 a b) = (c431 a b) := tc_sym (p5679 a b)
theorem p5681 : (c557 a b) = (c565 a b) := tc_sym (p5668 a b)
theorem p5682 : (c557 a b) * TCGen.eval a b TCGen.a = (c429 a b) := tc_cong a b (p5681 a b) (p1649 a b) rfl
theorem p5683 : (c429 a b) * TCGen.eval a b TCGen.A = (c557 a b) := tc_inv a b (p5682 a b)
theorem p5684 : (c557 a b) = (c565 a b) := tc_sym (p5668 a b)
theorem p5685 : (c556 a b) = (c564 a b) := tc_col a b (p5684 a b) (p1628 a b) (p1648 a b)
theorem p5686 : (c564 a b) = (c556 a b) := tc_sym (p5685 a b)
theorem p5687 : (c431 a b) = (c442 a b) := tc_sym (p5680 a b)
theorem p5688 : (c431 a b) * TCGen.eval a b TCGen.B = (c443 a b) := tc_cong a b (p5687 a b) (p1214 a b) rfl
theorem p5689 : (c443 a b) * TCGen.eval a b TCGen.b = (c431 a b) := tc_inv a b (p5688 a b)
theorem p5690 : (c556 a b) = (c564 a b) := tc_sym (p5686 a b)
theorem p5691 : (c556 a b) * TCGen.eval a b TCGen.b = (c563 a b) := tc_cong a b (p5690 a b) (p1646 a b) rfl
theorem p5693 : (c407 a b) * TCGen.eval a b TCGen.b = (c1826 a b) := rfl
theorem p5694 : (c1826 a b) * TCGen.eval a b TCGen.B = (c407 a b) := tc_inv a b (p5693 a b)
theorem p5695 : (c1826 a b) * TCGen.eval a b TCGen.b = (c1827 a b) := rfl
theorem p5696 : (c1827 a b) * TCGen.eval a b TCGen.B = (c1826 a b) := tc_inv a b (p5695 a b)
theorem p5697 : (c1827 a b) * TCGen.eval a b TCGen.a = (c1828 a b) := rfl
theorem p5698 : (c1828 a b) * TCGen.eval a b TCGen.A = (c1827 a b) := tc_inv a b (p5697 a b)
theorem p5699 : (c1828 a b) * TCGen.eval a b TCGen.b = (c1829 a b) := rfl
theorem p5700 : (c1829 a b) * TCGen.eval a b TCGen.B = (c1828 a b) := tc_inv a b (p5699 a b)
theorem p5701 : (c1829 a b) * TCGen.eval a b TCGen.b = (c1769 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p66 a b)) (p1182 a b)) (p5670 a b)) (p1096 a b)) (p5693 a b)) (p5695 a b)) (p5697 a b)) (p5699 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p4978 a b)) (p5486 a b)) (p5473 a b)) rfl
theorem p5702 : (c1769 a b) * TCGen.eval a b TCGen.B = (c1829 a b) := tc_inv a b (p5701 a b)
theorem p5703 : (c437 a b) * TCGen.eval a b TCGen.B = (c1830 a b) := rfl
theorem p5704 : (c1830 a b) * TCGen.eval a b TCGen.b = (c437 a b) := tc_inv a b (p5703 a b)
theorem p5705 : (c1830 a b) * TCGen.eval a b TCGen.a = (c1831 a b) := rfl
theorem p5707 : (c1831 a b) * TCGen.eval a b TCGen.B = (c1832 a b) := rfl
theorem p5709 : (c1832 a b) * TCGen.eval a b TCGen.B = (c1769 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p66 a b)) (p68 a b)) (p1094 a b)) (p1096 a b)) (p1200 a b)) (p5703 a b)) (p5705 a b)) (p5707 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p4875 a b)) (p5242 a b)) (p5473 a b)) rfl
theorem p5710 : (c1769 a b) * TCGen.eval a b TCGen.b = (c1832 a b) := tc_inv a b (p5709 a b)
theorem p5711 : (c1360 a b) * TCGen.eval a b TCGen.a = (c1833 a b) := rfl
theorem p5713 : (c1833 a b) * TCGen.eval a b TCGen.B = (c1834 a b) := rfl
theorem p5715 : (c1834 a b) * TCGen.eval a b TCGen.a = (c1835 a b) := rfl
theorem p5717 : (c1835 a b) * TCGen.eval a b TCGen.a = (c1836 a b) := rfl
theorem p5719 : (c1836 a b) * TCGen.eval a b TCGen.a = (c1837 a b) := rfl
theorem p5720 : (c1837 a b) * TCGen.eval a b TCGen.A = (c1836 a b) := tc_inv a b (p5719 a b)
theorem p5721 : (c1837 a b) * TCGen.eval a b TCGen.B = (c1838 a b) := rfl
theorem p5722 : (c1838 a b) * TCGen.eval a b TCGen.b = (c1837 a b) := tc_inv a b (p5721 a b)
theorem p5723 : (c1838 a b) * TCGen.eval a b TCGen.a = (c1188 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p66 a b)) (p1073 a b)) (p4860 a b)) (p4882 a b)) (p5092 a b)) (p4083 a b)) (p5711 a b)) (p5713 a b)) (p5715 a b)) (p5717 a b)) (p5719 a b)) (p5721 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p4875 a b)) (p5558 a b)) (p3491 a b)) rfl
theorem p5724 : (c1188 a b) * TCGen.eval a b TCGen.A = (c1838 a b) := tc_inv a b (p5723 a b)
theorem p5725 : (c1760 a b) * TCGen.eval a b TCGen.a = (c1839 a b) := rfl
theorem p5726 : (c1839 a b) * TCGen.eval a b TCGen.A = (c1760 a b) := tc_inv a b (p5725 a b)
theorem p5727 : (c1839 a b) * TCGen.eval a b TCGen.a = (c1840 a b) := rfl
theorem p5728 : (c1840 a b) * TCGen.eval a b TCGen.A = (c1839 a b) := tc_inv a b (p5727 a b)
theorem p5729 : (c1840 a b) * TCGen.eval a b TCGen.b = (c1841 a b) := rfl
theorem p5730 : (c1841 a b) * TCGen.eval a b TCGen.B = (c1840 a b) := tc_inv a b (p5729 a b)
theorem p5731 : (c1841 a b) * TCGen.eval a b TCGen.b = (c1842 a b) := rfl
theorem p5732 : (c1842 a b) * TCGen.eval a b TCGen.B = (c1841 a b) := tc_inv a b (p5731 a b)
theorem p5733 : (c1842 a b) * TCGen.eval a b TCGen.a = (c1843 a b) := rfl
theorem p5734 : (c1843 a b) * TCGen.eval a b TCGen.A = (c1842 a b) := tc_inv a b (p5733 a b)
theorem p5735 : (c1843 a b) * TCGen.eval a b TCGen.a = (c1844 a b) := rfl
theorem p5736 : (c1844 a b) * TCGen.eval a b TCGen.A = (c1843 a b) := tc_inv a b (p5735 a b)
theorem p5737 : (c1844 a b) * TCGen.eval a b TCGen.b = (c1845 a b) := rfl
theorem p5738 : (c1845 a b) * TCGen.eval a b TCGen.B = (c1844 a b) := tc_inv a b (p5737 a b)
theorem p5739 : (c1845 a b) * TCGen.eval a b TCGen.b = (c1846 a b) := rfl
theorem p5740 : (c1846 a b) * TCGen.eval a b TCGen.B = (c1845 a b) := tc_inv a b (p5739 a b)
theorem p5741 : (c1846 a b) * TCGen.eval a b TCGen.a = (c1769 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p66 a b)) (p1073 a b)) (p1162 a b)) (p5447 a b)) (p5725 a b)) (p5727 a b)) (p5729 a b)) (p5731 a b)) (p5733 a b)) (p5735 a b)) (p5737 a b)) (p5739 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p4978 a b)) (p5486 a b)) (p5473 a b)) rfl
theorem p5742 : (c1769 a b) * TCGen.eval a b TCGen.A = (c1846 a b) := tc_inv a b (p5741 a b)
theorem p5743 : (c1761 a b) * TCGen.eval a b TCGen.B = (c1847 a b) := rfl
theorem p5744 : (c1847 a b) * TCGen.eval a b TCGen.b = (c1761 a b) := tc_inv a b (p5743 a b)
theorem p5745 : (c1847 a b) * TCGen.eval a b TCGen.A = (c1848 a b) := rfl
theorem p5746 : (c1848 a b) * TCGen.eval a b TCGen.a = (c1847 a b) := tc_inv a b (p5745 a b)
theorem p5747 : (c1847 a b) * TCGen.eval a b TCGen.a = (c1849 a b) := rfl
theorem p5748 : (c1849 a b) * TCGen.eval a b TCGen.A = (c1847 a b) := tc_inv a b (p5747 a b)
theorem p5749 : (c1849 a b) * TCGen.eval a b TCGen.B = (c557 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p66 a b)) (p1073 a b)) (p5143 a b)) (p5141 a b)) (p5140 a b)) (p5448 a b)) (p5743 a b)) (p5745 a b)) (p5746 a b)) (p5747 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p66 a b)) (p1182 a b)) (p5683 a b)) (p1628 a b)) (p1627 a b)) rfl
theorem p5750 : (c557 a b) * TCGen.eval a b TCGen.b = (c1849 a b) := tc_inv a b (p5749 a b)
theorem p5751 : (c1763 a b) * TCGen.eval a b TCGen.a = (c1850 a b) := rfl
theorem p5753 : (c1850 a b) * TCGen.eval a b TCGen.a = (c1851 a b) := rfl
theorem p5755 : (c1851 a b) * TCGen.eval a b TCGen.B = (c1852 a b) := rfl
theorem p5757 : (c1852 a b) * TCGen.eval a b TCGen.B = (c1853 a b) := rfl
theorem p5758 : (c1853 a b) * TCGen.eval a b TCGen.b = (c1852 a b) := tc_inv a b (p5757 a b)
theorem p5759 : (c1853 a b) * TCGen.eval a b TCGen.a = (c1854 a b) := rfl
theorem p5761 : (c1854 a b) * TCGen.eval a b TCGen.a = (c1855 a b) := rfl
theorem p5763 : (c1855 a b) * TCGen.eval a b TCGen.B = (c1856 a b) := rfl
theorem p5765 : (c1856 a b) * TCGen.eval a b TCGen.B = (c1846 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p66 a b)) (p1073 a b)) (p5143 a b)) (p5454 a b)) (p5751 a b)) (p5753 a b)) (p5755 a b)) (p5757 a b)) (p5759 a b)) (p5761 a b)) (p5763 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p4875 a b)) (p5242 a b)) (p5473 a b)) (p5742 a b)) rfl
theorem p5766 : (c1846 a b) * TCGen.eval a b TCGen.b = (c1856 a b) := tc_inv a b (p5765 a b)
theorem p5767 : (c430 a b) * TCGen.eval a b TCGen.B = (c1857 a b) := rfl
theorem p5768 : (c1857 a b) * TCGen.eval a b TCGen.b = (c430 a b) := tc_inv a b (p5767 a b)
theorem p5769 : (c1857 a b) * TCGen.eval a b TCGen.a = (c1858 a b) := rfl
theorem p5770 : (c1858 a b) * TCGen.eval a b TCGen.A = (c1857 a b) := tc_inv a b (p5769 a b)
theorem p5771 : (c1858 a b) * TCGen.eval a b TCGen.b = (c1859 a b) := rfl
theorem p5772 : (c1859 a b) * TCGen.eval a b TCGen.B = (c1858 a b) := tc_inv a b (p5771 a b)
theorem p5773 : (c1859 a b) * TCGen.eval a b TCGen.a = (c1860 a b) := rfl
theorem p5774 : (c1860 a b) * TCGen.eval a b TCGen.A = (c1859 a b) := tc_inv a b (p5773 a b)
theorem p5775 : (c1860 a b) * TCGen.eval a b TCGen.B = (c1861 a b) := rfl
theorem p5776 : (c1861 a b) * TCGen.eval a b TCGen.b = (c1860 a b) := tc_inv a b (p5775 a b)
theorem p5777 : (c1861 a b) * TCGen.eval a b TCGen.a = (c1862 a b) := rfl
theorem p5778 : (c1862 a b) * TCGen.eval a b TCGen.A = (c1861 a b) := tc_inv a b (p5777 a b)
theorem p5779 : (c1862 a b) * TCGen.eval a b TCGen.b = (c1863 a b) := rfl
theorem p5780 : (c1863 a b) * TCGen.eval a b TCGen.B = (c1862 a b) := tc_inv a b (p5779 a b)
theorem p5781 : (c1863 a b) * TCGen.eval a b TCGen.a = (c1864 a b) := rfl
theorem p5782 : (c1864 a b) * TCGen.eval a b TCGen.A = (c1863 a b) := tc_inv a b (p5781 a b)
theorem p5783 : (c1864 a b) * TCGen.eval a b TCGen.B = (c1865 a b) := rfl
theorem p5784 : (c1865 a b) * TCGen.eval a b TCGen.b = (c1864 a b) := tc_inv a b (p5783 a b)
theorem p5785 : (c1865 a b) * TCGen.eval a b TCGen.a = (c1038 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p66 a b)) (p1182 a b)) (p1184 a b)) (p5767 a b)) (p5769 a b)) (p5771 a b)) (p5773 a b)) (p5775 a b)) (p5777 a b)) (p5779 a b)) (p5781 a b)) (p5783 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p4875 a b)) (p5558 a b)) (p3085 a b)) rfl
theorem p5786 : (c1038 a b) * TCGen.eval a b TCGen.A = (c1865 a b) := tc_inv a b (p5785 a b)
theorem p5787 : (c1849 a b) * TCGen.eval a b TCGen.a = (c1866 a b) := rfl
theorem p5788 : (c1866 a b) * TCGen.eval a b TCGen.A = (c1849 a b) := tc_inv a b (p5787 a b)
theorem p5789 : (c1866 a b) * TCGen.eval a b TCGen.b = (c1867 a b) := rfl
theorem p5790 : (c1867 a b) * TCGen.eval a b TCGen.B = (c1866 a b) := tc_inv a b (p5789 a b)
theorem p5791 : (c1867 a b) * TCGen.eval a b TCGen.A = (c1868 a b) := rfl
theorem p5792 : (c1868 a b) * TCGen.eval a b TCGen.a = (c1867 a b) := tc_inv a b (p5791 a b)
theorem p5793 : (c1868 a b) * TCGen.eval a b TCGen.b = (c1869 a b) := rfl
theorem p5794 : (c1869 a b) * TCGen.eval a b TCGen.B = (c1868 a b) := tc_inv a b (p5793 a b)
theorem p5795 : (c1869 a b) * TCGen.eval a b TCGen.a = (c1870 a b) := rfl
theorem p5796 : (c1870 a b) * TCGen.eval a b TCGen.A = (c1869 a b) := tc_inv a b (p5795 a b)
theorem p5797 : (c1870 a b) * TCGen.eval a b TCGen.b = (c1871 a b) := rfl
theorem p5798 : (c1871 a b) * TCGen.eval a b TCGen.B = (c1870 a b) := tc_inv a b (p5797 a b)
theorem p5799 : (c1871 a b) * TCGen.eval a b TCGen.A = (c1872 a b) := rfl
theorem p5800 : (c1872 a b) * TCGen.eval a b TCGen.a = (c1871 a b) := tc_inv a b (p5799 a b)
theorem p5801 : (c1872 a b) * TCGen.eval a b TCGen.b = (c1609 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p66 a b)) (p1182 a b)) (p5683 a b)) (p5750 a b)) (p5787 a b)) (p5789 a b)) (p5791 a b)) (p5793 a b)) (p5795 a b)) (p5797 a b)) (p5799 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p4978 a b)) (p4982 a b)) (p4997 a b)) (p4993 a b)) rfl
theorem p5802 : (c1609 a b) * TCGen.eval a b TCGen.B = (c1872 a b) := tc_inv a b (p5801 a b)
theorem p5803 : (c557 a b) * TCGen.eval a b TCGen.B = (c1873 a b) := rfl
theorem p5804 : (c1873 a b) * TCGen.eval a b TCGen.b = (c557 a b) := tc_inv a b (p5803 a b)
theorem p5805 : (c1873 a b) * TCGen.eval a b TCGen.a = (c1874 a b) := rfl
theorem p5806 : (c1874 a b) * TCGen.eval a b TCGen.A = (c1873 a b) := tc_inv a b (p5805 a b)
theorem p5807 : (c1874 a b) * TCGen.eval a b TCGen.b = (c1875 a b) := rfl
theorem p5808 : (c1875 a b) * TCGen.eval a b TCGen.B = (c1874 a b) := tc_inv a b (p5807 a b)
theorem p5809 : (c1875 a b) * TCGen.eval a b TCGen.A = (c1876 a b) := rfl
theorem p5810 : (c1876 a b) * TCGen.eval a b TCGen.a = (c1875 a b) := tc_inv a b (p5809 a b)
theorem p5811 : (c1876 a b) * TCGen.eval a b TCGen.B = (c1877 a b) := rfl
theorem p5812 : (c1877 a b) * TCGen.eval a b TCGen.b = (c1876 a b) := tc_inv a b (p5811 a b)
theorem p5813 : (c1877 a b) * TCGen.eval a b TCGen.a = (c1878 a b) := rfl
theorem p5814 : (c1878 a b) * TCGen.eval a b TCGen.A = (c1877 a b) := tc_inv a b (p5813 a b)
theorem p5815 : (c1878 a b) * TCGen.eval a b TCGen.b = (c1879 a b) := rfl
theorem p5816 : (c1879 a b) * TCGen.eval a b TCGen.B = (c1878 a b) := tc_inv a b (p5815 a b)
theorem p5817 : (c1879 a b) * TCGen.eval a b TCGen.A = (c1880 a b) := rfl
theorem p5818 : (c1880 a b) * TCGen.eval a b TCGen.a = (c1879 a b) := tc_inv a b (p5817 a b)
theorem p5819 : (c1880 a b) * TCGen.eval a b TCGen.B = (c1881 a b) := rfl
theorem p5820 : (c1881 a b) * TCGen.eval a b TCGen.b = (c1880 a b) := tc_inv a b (p5819 a b)
theorem p5821 : (c1881 a b) * TCGen.eval a b TCGen.a = (c1796 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p66 a b)) (p1182 a b)) (p5683 a b)) (p5803 a b)) (p5805 a b)) (p5807 a b)) (p5809 a b)) (p5811 a b)) (p5813 a b)) (p5815 a b)) (p5817 a b)) (p5819 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p4875 a b)) (p3423 a b)) (p5567 a b)) rfl
theorem p5822 : (c1796 a b) * TCGen.eval a b TCGen.A = (c1881 a b) := tc_inv a b (p5821 a b)
theorem p5823 : (c1036 a b) * TCGen.eval a b TCGen.b = (c1037 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p66 a b)) (p1182 a b)) (p5670 a b)) (p1095 a b)) (p70 a b)) (p37 a b)) (p2702 a b)) (p321 a b)) (p988 a b)) (p990 a b)) (p3079 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p4978 a b)) (p5486 a b)) (p5243 a b)) (p5558 a b)) rfl
theorem p5824 : (c1036 a b) = (c1038 a b) := tc_col_i a b (p5823 a b) (p3085 a b) rfl
theorem p5825 : (c1038 a b) = (c1036 a b) := tc_sym (p5824 a b)
theorem p5826 : (c1036 a b) = (c1038 a b) := tc_sym (p5825 a b)
theorem p5827 : (c1017 a b) = (c1026 a b) := tc_col a b (p5826 a b) (p3081 a b) (p3087 a b)
theorem p5828 : (c1026 a b) = (c1017 a b) := tc_sym (p5827 a b)
theorem p5829 : (c1036 a b) = (c1038 a b) := tc_sym (p5825 a b)
theorem p5830 : (c1036 a b) * TCGen.eval a b TCGen.A = (c1865 a b) := tc_cong a b (p5829 a b) (p5786 a b) rfl
theorem p5831 : (c1865 a b) * TCGen.eval a b TCGen.a = (c1036 a b) := tc_inv a b (p5830 a b)
theorem p5832 : (c1036 a b) = (c1038 a b) := tc_sym (p5825 a b)
theorem p5833 : (c1036 a b) * TCGen.eval a b TCGen.b = (c1037 a b) := tc_cong a b (p5832 a b) (p3086 a b) rfl
theorem p5834 : (c1037 a b) * TCGen.eval a b TCGen.B = (c1036 a b) := tc_inv a b (p5833 a b)
theorem p5835 : (c1017 a b) = (c1026 a b) := tc_sym (p5828 a b)
theorem p5836 : (c939 a b) = (c1810 a b) := tc_col a b (p5835 a b) (p3029 a b) (p5599 a b)
theorem p5837 : (c1810 a b) = (c939 a b) := tc_sym (p5836 a b)
theorem p5838 : (c1017 a b) = (c1026 a b) := tc_sym (p5828 a b)
theorem p5839 : (c1016 a b) = (c926 a b) := tc_col a b (p5838 a b) (p3028 a b) (p3053 a b)
theorem p5840 : (c926 a b) = (c1016 a b) := tc_sym (p5839 a b)
theorem p5841 : (c1016 a b) = (c926 a b) := tc_sym (p5840 a b)
theorem p5842 : (c939 a b) = (c1810 a b) := tc_sym (p5837 a b)
theorem p5843 : (c1000 a b) = (c1811 a b) := tc_col a b (p5842 a b) (p2990 a b) (p5601 a b)
theorem p5844 : (c1811 a b) = (c1000 a b) := tc_sym (p5843 a b)
theorem p5845 : (c926 a b) = (c1016 a b) := tc_sym (p5841 a b)
theorem p5846 : (c924 a b) = (c1015 a b) := tc_col a b (p5845 a b) (p2766 a b) (p3026 a b)
theorem p5847 : (c1015 a b) = (c924 a b) := tc_sym (p5846 a b)
theorem p5848 : (c926 a b) = (c1016 a b) := tc_sym (p5841 a b)
theorem p5849 : (c926 a b) * TCGen.eval a b TCGen.b = (c1017 a b) := tc_cong a b (p5848 a b) (p3027 a b) rfl
theorem p5850 : (c1017 a b) * TCGen.eval a b TCGen.B = (c926 a b) := tc_inv a b (p5849 a b)
theorem p5851 : (c1000 a b) = (c1811 a b) := tc_sym (p5844 a b)
theorem p5852 : (c1000 a b) * TCGen.eval a b TCGen.B = (c1812 a b) := tc_cong a b (p5851 a b) (p5603 a b) rfl
theorem p5853 : (c1812 a b) * TCGen.eval a b TCGen.b = (c1000 a b) := tc_inv a b (p5852 a b)
theorem p5854 : (c924 a b) = (c1015 a b) := tc_sym (p5847 a b)
theorem p5855 : (c1023 a b) = (c1014 a b) := tc_col a b (p5854 a b) (p3043 a b) (p3024 a b)
theorem p5856 : (c1014 a b) = (c1023 a b) := tc_sym (p5855 a b)
theorem p5857 : (c1023 a b) = (c1014 a b) := tc_sym (p5856 a b)
theorem p5858 : (c1014 a b) = (c1023 a b) := tc_sym (p5857 a b)
theorem p5859 : (c1014 a b) * TCGen.eval a b TCGen.b = (c924 a b) := tc_cong a b (p5858 a b) (p3044 a b) rfl
theorem p5860 : (c924 a b) * TCGen.eval a b TCGen.B = (c1014 a b) := tc_inv a b (p5859 a b)
theorem p5861 : (c1857 a b) * TCGen.eval a b TCGen.B = (c1882 a b) := rfl
theorem p5862 : (c1882 a b) * TCGen.eval a b TCGen.b = (c1857 a b) := tc_inv a b (p5861 a b)
theorem p5863 : (c1882 a b) * TCGen.eval a b TCGen.B = (c1883 a b) := rfl
theorem p5864 : (c1883 a b) * TCGen.eval a b TCGen.b = (c1882 a b) := tc_inv a b (p5863 a b)
theorem p5865 : (c1883 a b) * TCGen.eval a b TCGen.a = (c1884 a b) := rfl
theorem p5867 : (c1884 a b) * TCGen.eval a b TCGen.B = (c1885 a b) := rfl
theorem p5869 : (c1885 a b) * TCGen.eval a b TCGen.B = (c1886 a b) := rfl
theorem p5870 : (c1886 a b) * TCGen.eval a b TCGen.b = (c1885 a b) := tc_inv a b (p5869 a b)
theorem p5871 : (c1886 a b) * TCGen.eval a b TCGen.B = (c1606 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p66 a b)) (p68 a b)) (p1094 a b)) (p5671 a b)) (p1184 a b)) (p5767 a b)) (p5861 a b)) (p5863 a b)) (p5865 a b)) (p5867 a b)) (p5869 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c28 a b)) (p4875 a b)) (p5242 a b)) (p5487 a b)) (p4980 a b)) rfl
theorem p5872 : (c1606 a b) * TCGen.eval a b TCGen.b = (c1886 a b) := tc_inv a b (p5871 a b)
theorem p5873 : (c1742 a b) * TCGen.eval a b TCGen.B = (c1887 a b) := rfl
theorem p5874 : (c1887 a b) * TCGen.eval a b TCGen.b = (c1742 a b) := tc_inv a b (p5873 a b)
theorem p5876 : (c1784 a b) * TCGen.eval a b TCGen.b = (c1888 a b) := rfl
theorem p5877 : (c1888 a b) * TCGen.eval a b TCGen.B = (c1784 a b) := tc_inv a b (p5876 a b)
theorem p5883 : (c1760 a b) * TCGen.eval a b TCGen.A = (c1890 a b) := rfl
theorem p5884 : (c1890 a b) * TCGen.eval a b TCGen.a = (c1760 a b) := tc_inv a b (p5883 a b)
theorem p5885 : (c1890 a b) * TCGen.eval a b TCGen.a = (c1763 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1073 a b)) (p1162 a b)) (p1164 a b)) (p1165 a b)) (p5447 a b)) (p5883 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1073 a b)) (p5143 a b)) (p5141 a b)) (p5140 a b)) (p5454 a b)) rfl
theorem p5886 : (c1760 a b) = (c1763 a b) := tc_col a b rfl (p5884 a b) (p5885 a b)
theorem p5887 : (c1763 a b) = (c1760 a b) := tc_sym (p5886 a b)
theorem p5888 : (c1760 a b) = (c1763 a b) := tc_sym (p5887 a b)
theorem p5889 : (c1839 a b) = (c1850 a b) := tc_col a b (p5888 a b) (p5725 a b) (p5751 a b)
theorem p5890 : (c1850 a b) = (c1839 a b) := tc_sym (p5889 a b)
theorem p5891 : (c1760 a b) = (c1763 a b) := tc_sym (p5887 a b)
theorem p5892 : (c1759 a b) = (c1657 a b) := tc_col a b (p5891 a b) (p5445 a b) (p5455 a b)
theorem p5893 : (c1657 a b) = (c1759 a b) := tc_sym (p5892 a b)
theorem p5894 : (c1759 a b) = (c1657 a b) := tc_sym (p5893 a b)
theorem p5895 : (c1839 a b) = (c1850 a b) := tc_sym (p5890 a b)
theorem p5896 : (c1840 a b) = (c1851 a b) := tc_col a b (p5895 a b) (p5727 a b) (p5753 a b)
theorem p5897 : (c1851 a b) = (c1840 a b) := tc_sym (p5896 a b)
theorem p5898 : (c1657 a b) = (c1759 a b) := tc_sym (p5894 a b)
theorem p5899 : (c1655 a b) = (c1758 a b) := tc_col a b (p5898 a b) (p5141 a b) (p5443 a b)
theorem p5900 : (c1758 a b) = (c1655 a b) := tc_sym (p5899 a b)
theorem p5901 : (c1657 a b) = (c1759 a b) := tc_sym (p5894 a b)
theorem p5902 : (c1657 a b) * TCGen.eval a b TCGen.B = (c1760 a b) := tc_cong a b (p5901 a b) (p5444 a b) rfl
theorem p5903 : (c1760 a b) * TCGen.eval a b TCGen.b = (c1657 a b) := tc_inv a b (p5902 a b)
theorem p5904 : (c1840 a b) = (c1851 a b) := tc_sym (p5897 a b)
theorem p5905 : (c1840 a b) * TCGen.eval a b TCGen.B = (c1852 a b) := tc_cong a b (p5904 a b) (p5755 a b) rfl
theorem p5906 : (c1852 a b) * TCGen.eval a b TCGen.b = (c1840 a b) := tc_inv a b (p5905 a b)
theorem p5907 : (c1655 a b) = (c1758 a b) := tc_sym (p5900 a b)
theorem p5908 : (c1764 a b) = (c1757 a b) := tc_col a b (p5907 a b) (p5457 a b) (p5441 a b)
theorem p5909 : (c1757 a b) = (c1764 a b) := tc_sym (p5908 a b)
theorem p5910 : (c1764 a b) = (c1757 a b) := tc_sym (p5909 a b)
theorem p5911 : (c1757 a b) = (c1764 a b) := tc_sym (p5910 a b)
theorem p5912 : (c1757 a b) * TCGen.eval a b TCGen.B = (c1655 a b) := tc_cong a b (p5911 a b) (p5458 a b) rfl
theorem p5913 : (c1655 a b) * TCGen.eval a b TCGen.b = (c1757 a b) := tc_inv a b (p5912 a b)
theorem p5914 : (c1839 a b) * TCGen.eval a b TCGen.b = (c1891 a b) := rfl
theorem p5915 : (c1891 a b) * TCGen.eval a b TCGen.B = (c1839 a b) := tc_inv a b (p5914 a b)
theorem p5916 : (c1891 a b) * TCGen.eval a b TCGen.b = (c1892 a b) := rfl
theorem p5917 : (c1892 a b) * TCGen.eval a b TCGen.B = (c1891 a b) := tc_inv a b (p5916 a b)
theorem p5918 : (c1892 a b) * TCGen.eval a b TCGen.a = (c1132 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1073 a b)) (p1162 a b)) (p5447 a b)) (p5725 a b)) (p5914 a b)) (p5916 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p68 a b)) (p1094 a b)) (p1198 a b)) (p3116 a b)) (p3352 a b)) rfl
theorem p5919 : (c1132 a b) * TCGen.eval a b TCGen.A = (c1892 a b) := tc_inv a b (p5918 a b)
theorem p5920 : (c1839 a b) * TCGen.eval a b TCGen.B = (c1893 a b) := rfl
theorem p5921 : (c1893 a b) * TCGen.eval a b TCGen.b = (c1839 a b) := tc_inv a b (p5920 a b)
theorem p5922 : (c1893 a b) * TCGen.eval a b TCGen.B = (c1892 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1073 a b)) (p5143 a b)) (p5902 a b)) (p5725 a b)) (p5920 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1182 a b)) (p5670 a b)) (p1198 a b)) (p5677 a b)) (p3399 a b)) (p5919 a b)) rfl
theorem p5923 : (c1892 a b) * TCGen.eval a b TCGen.b = (c1893 a b) := tc_inv a b (p5922 a b)
theorem p5924 : (c1616 a b) * TCGen.eval a b TCGen.a = (c1894 a b) := rfl
theorem p5925 : (c1894 a b) * TCGen.eval a b TCGen.A = (c1616 a b) := tc_inv a b (p5924 a b)
theorem p5926 : (c1894 a b) * TCGen.eval a b TCGen.B = (c1895 a b) := rfl
theorem p5928 : (c1895 a b) * TCGen.eval a b TCGen.a = (c1896 a b) := rfl
theorem p5930 : (c1896 a b) * TCGen.eval a b TCGen.a = (c1897 a b) := rfl
theorem p5932 : (c1897 a b) * TCGen.eval a b TCGen.a = (c1898 a b) := rfl
theorem p5933 : (c1898 a b) * TCGen.eval a b TCGen.A = (c1897 a b) := tc_inv a b (p5932 a b)
theorem p5934 : (c1898 a b) * TCGen.eval a b TCGen.B = (c1899 a b) := rfl
theorem p5935 : (c1899 a b) * TCGen.eval a b TCGen.b = (c1898 a b) := tc_inv a b (p5934 a b)
theorem p5936 : (c1899 a b) * TCGen.eval a b TCGen.a = (c556 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1073 a b)) (p4860 a b)) (p64 a b)) (p4978 a b)) (p4982 a b)) (p5012 a b)) (p5924 a b)) (p5926 a b)) (p5928 a b)) (p5930 a b)) (p5932 a b)) (p5934 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1182 a b)) (p5683 a b)) (p1628 a b)) rfl
theorem p5937 : (c556 a b) * TCGen.eval a b TCGen.A = (c1899 a b) := tc_inv a b (p5936 a b)
theorem p5938 : (c1589 a b) * TCGen.eval a b TCGen.b = (c1900 a b) := rfl
theorem p5939 : (c1900 a b) * TCGen.eval a b TCGen.B = (c1589 a b) := tc_inv a b (p5938 a b)
theorem p5940 : (c1900 a b) * TCGen.eval a b TCGen.a = (c1901 a b) := rfl
theorem p5942 : (c1901 a b) * TCGen.eval a b TCGen.a = (c1902 a b) := rfl
theorem p5943 : (c1902 a b) * TCGen.eval a b TCGen.A = (c1901 a b) := tc_inv a b (p5942 a b)
theorem p5944 : (c1902 a b) * TCGen.eval a b TCGen.b = (c480 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1073 a b)) (p4860 a b)) (p63 a b)) (p4854 a b)) (p4893 a b)) (p4895 a b)) (p4897 a b)) (p5938 a b)) (p5940 a b)) (p5942 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p68 a b)) (p1094 a b)) (p1198 a b)) (p1344 a b)) (p1342 a b)) rfl
theorem p5946 : (c1645 a b) * TCGen.eval a b TCGen.a = (c1903 a b) := rfl
theorem p5947 : (c1903 a b) * TCGen.eval a b TCGen.A = (c1645 a b) := tc_inv a b (p5946 a b)
theorem p5948 : (c1903 a b) * TCGen.eval a b TCGen.B = (c1904 a b) := rfl
theorem p5949 : (c1904 a b) * TCGen.eval a b TCGen.b = (c1903 a b) := tc_inv a b (p5948 a b)
theorem p5950 : (c1904 a b) * TCGen.eval a b TCGen.A = (c1905 a b) := rfl
theorem p5951 : (c1905 a b) * TCGen.eval a b TCGen.a = (c1904 a b) := tc_inv a b (p5950 a b)
theorem p5952 : (c1905 a b) * TCGen.eval a b TCGen.a = (c425 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1073 a b)) (p4860 a b)) (p4882 a b)) (p3673 a b)) (p3672 a b)) (p5092 a b)) (p5112 a b)) (p5598 a b)) (p5597 a b)) (p5946 a b)) (p5948 a b)) (p5950 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1073 a b)) (p1162 a b)) (p1164 a b)) rfl
theorem p5953 : (c1904 a b) = (c425 a b) := tc_col a b rfl (p5951 a b) (p5952 a b)
theorem p5954 : (c425 a b) = (c1904 a b) := tc_sym (p5953 a b)
theorem p5955 : (c1904 a b) = (c425 a b) := tc_sym (p5954 a b)
theorem p5956 : (c425 a b) = (c1904 a b) := tc_sym (p5955 a b)
theorem p5957 : (c425 a b) * TCGen.eval a b TCGen.A = (c1905 a b) := tc_cong a b (p5956 a b) (p5950 a b) rfl
theorem p5958 : (c1905 a b) * TCGen.eval a b TCGen.a = (c425 a b) := tc_inv a b (p5957 a b)
theorem p5959 : (c425 a b) = (c1904 a b) := tc_sym (p5955 a b)
theorem p5960 : (c425 a b) * TCGen.eval a b TCGen.b = (c1903 a b) := tc_cong a b (p5959 a b) (p5949 a b) rfl
theorem p5961 : (c1903 a b) * TCGen.eval a b TCGen.B = (c425 a b) := tc_inv a b (p5960 a b)
theorem p5962 : (c1588 a b) * TCGen.eval a b TCGen.B = (c1906 a b) := rfl
theorem p5963 : (c1906 a b) * TCGen.eval a b TCGen.b = (c1588 a b) := tc_inv a b (p5962 a b)
theorem p5964 : (c1906 a b) * TCGen.eval a b TCGen.B = (c1907 a b) := rfl
theorem p5966 : (c1907 a b) * TCGen.eval a b TCGen.a = (c1908 a b) := rfl
theorem p5968 : (c1908 a b) * TCGen.eval a b TCGen.a = (c1909 a b) := rfl
theorem p5969 : (c1909 a b) * TCGen.eval a b TCGen.A = (c1908 a b) := tc_inv a b (p5968 a b)
theorem p5970 : (c1909 a b) * TCGen.eval a b TCGen.B = (c1910 a b) := rfl
theorem p5971 : (c1910 a b) * TCGen.eval a b TCGen.b = (c1909 a b) := tc_inv a b (p5970 a b)
theorem p5972 : (c1910 a b) * TCGen.eval a b TCGen.B = (c481 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1073 a b)) (p4860 a b)) (p4882 a b)) (p5085 a b)) (p4893 a b)) (p4895 a b)) (p5962 a b)) (p5964 a b)) (p5966 a b)) (p5968 a b)) (p5970 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1182 a b)) (p5670 a b)) (p1198 a b)) (p1344 a b)) rfl
theorem p5973 : (c481 a b) * TCGen.eval a b TCGen.b = (c1910 a b) := tc_inv a b (p5972 a b)
theorem p5974 : (c426 a b) * TCGen.eval a b TCGen.B = (c1911 a b) := rfl
theorem p5975 : (c1911 a b) * TCGen.eval a b TCGen.b = (c426 a b) := tc_inv a b (p5974 a b)
theorem p5976 : (c1911 a b) * TCGen.eval a b TCGen.a = (c1912 a b) := rfl
theorem p5977 : (c1912 a b) * TCGen.eval a b TCGen.A = (c1911 a b) := tc_inv a b (p5976 a b)
theorem p5978 : (c1912 a b) * TCGen.eval a b TCGen.b = (c1913 a b) := rfl
theorem p5979 : (c1913 a b) * TCGen.eval a b TCGen.B = (c1912 a b) := tc_inv a b (p5978 a b)
theorem p5980 : (c1913 a b) * TCGen.eval a b TCGen.a = (c1914 a b) := rfl
theorem p5981 : (c1914 a b) * TCGen.eval a b TCGen.A = (c1913 a b) := tc_inv a b (p5980 a b)
theorem p5982 : (c1914 a b) * TCGen.eval a b TCGen.B = (c1915 a b) := rfl
theorem p5983 : (c1915 a b) * TCGen.eval a b TCGen.b = (c1914 a b) := tc_inv a b (p5982 a b)
theorem p5984 : (c1915 a b) * TCGen.eval a b TCGen.a = (c1916 a b) := rfl
theorem p5985 : (c1916 a b) * TCGen.eval a b TCGen.A = (c1915 a b) := tc_inv a b (p5984 a b)
theorem p5986 : (c1916 a b) * TCGen.eval a b TCGen.b = (c1917 a b) := rfl
theorem p5987 : (c1917 a b) * TCGen.eval a b TCGen.B = (c1916 a b) := tc_inv a b (p5986 a b)
theorem p5988 : (c1917 a b) * TCGen.eval a b TCGen.a = (c1918 a b) := rfl
theorem p5989 : (c1918 a b) * TCGen.eval a b TCGen.A = (c1917 a b) := tc_inv a b (p5988 a b)
theorem p5990 : (c1918 a b) * TCGen.eval a b TCGen.B = (c1919 a b) := rfl
theorem p5991 : (c1919 a b) * TCGen.eval a b TCGen.b = (c1918 a b) := tc_inv a b (p5990 a b)
theorem p5992 : (c1919 a b) * TCGen.eval a b TCGen.a = (c1873 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1073 a b)) (p1162 a b)) (p1166 a b)) (p5974 a b)) (p5976 a b)) (p5978 a b)) (p5980 a b)) (p5982 a b)) (p5984 a b)) (p5986 a b)) (p5988 a b)) (p5990 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1182 a b)) (p5683 a b)) (p5803 a b)) rfl
theorem p5993 : (c1873 a b) * TCGen.eval a b TCGen.A = (c1919 a b) := tc_inv a b (p5992 a b)
theorem p5994 : (c1903 a b) * TCGen.eval a b TCGen.a = (c1920 a b) := rfl
theorem p5996 : (c1920 a b) * TCGen.eval a b TCGen.b = (c1921 a b) := rfl
theorem p5998 : (c1921 a b) * TCGen.eval a b TCGen.A = (c1922 a b) := rfl
theorem p5999 : (c1922 a b) * TCGen.eval a b TCGen.a = (c1921 a b) := tc_inv a b (p5998 a b)
theorem p6000 : (c1922 a b) * TCGen.eval a b TCGen.b = (c1923 a b) := rfl
theorem p6001 : (c1923 a b) * TCGen.eval a b TCGen.B = (c1922 a b) := tc_inv a b (p6000 a b)
theorem p6002 : (c1923 a b) * TCGen.eval a b TCGen.a = (c1924 a b) := rfl
theorem p6003 : (c1924 a b) * TCGen.eval a b TCGen.A = (c1923 a b) := tc_inv a b (p6002 a b)
theorem p6004 : (c1924 a b) * TCGen.eval a b TCGen.b = (c536 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1073 a b)) (p1162 a b)) (p1164 a b)) (p5960 a b)) (p5994 a b)) (p5996 a b)) (p5998 a b)) (p6000 a b)) (p6002 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p68 a b)) (p70 a b)) (p268 a b)) (p266 a b)) (p1330 a b)) (p1494 a b)) rfl
theorem p6005 : (c536 a b) * TCGen.eval a b TCGen.B = (c1924 a b) := tc_inv a b (p6004 a b)
theorem p6006 : (c425 a b) * TCGen.eval a b TCGen.B = (c1925 a b) := rfl
theorem p6007 : (c1925 a b) * TCGen.eval a b TCGen.b = (c425 a b) := tc_inv a b (p6006 a b)
theorem p6008 : (c1925 a b) * TCGen.eval a b TCGen.a = (c1926 a b) := rfl
theorem p6009 : (c1926 a b) * TCGen.eval a b TCGen.A = (c1925 a b) := tc_inv a b (p6008 a b)
theorem p6010 : (c1926 a b) * TCGen.eval a b TCGen.b = (c1927 a b) := rfl
theorem p6011 : (c1927 a b) * TCGen.eval a b TCGen.B = (c1926 a b) := tc_inv a b (p6010 a b)
theorem p6012 : (c1927 a b) * TCGen.eval a b TCGen.A = (c1928 a b) := rfl
theorem p6013 : (c1928 a b) * TCGen.eval a b TCGen.a = (c1927 a b) := tc_inv a b (p6012 a b)
theorem p6014 : (c1928 a b) * TCGen.eval a b TCGen.B = (c1929 a b) := rfl
theorem p6015 : (c1929 a b) * TCGen.eval a b TCGen.b = (c1928 a b) := tc_inv a b (p6014 a b)
theorem p6016 : (c1929 a b) * TCGen.eval a b TCGen.a = (c1930 a b) := rfl
theorem p6017 : (c1930 a b) * TCGen.eval a b TCGen.A = (c1929 a b) := tc_inv a b (p6016 a b)
theorem p6018 : (c1930 a b) * TCGen.eval a b TCGen.b = (c1931 a b) := rfl
theorem p6019 : (c1931 a b) * TCGen.eval a b TCGen.B = (c1930 a b) := tc_inv a b (p6018 a b)
theorem p6020 : (c1931 a b) * TCGen.eval a b TCGen.A = (c1932 a b) := rfl
theorem p6021 : (c1932 a b) * TCGen.eval a b TCGen.a = (c1931 a b) := tc_inv a b (p6020 a b)
theorem p6022 : (c1932 a b) * TCGen.eval a b TCGen.B = (c1933 a b) := rfl
theorem p6023 : (c1933 a b) * TCGen.eval a b TCGen.b = (c1932 a b) := tc_inv a b (p6022 a b)
theorem p6024 : (c1933 a b) * TCGen.eval a b TCGen.a = (c1857 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1073 a b)) (p1162 a b)) (p1164 a b)) (p6006 a b)) (p6008 a b)) (p6010 a b)) (p6012 a b)) (p6014 a b)) (p6016 a b)) (p6018 a b)) (p6020 a b)) (p6022 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1182 a b)) (p1184 a b)) (p5767 a b)) rfl
theorem p6025 : (c1857 a b) * TCGen.eval a b TCGen.A = (c1933 a b) := tc_inv a b (p6024 a b)
theorem p6026 : (c1761 a b) * TCGen.eval a b TCGen.b = (c1934 a b) := rfl
theorem p6027 : (c1934 a b) * TCGen.eval a b TCGen.B = (c1761 a b) := tc_inv a b (p6026 a b)
theorem p6028 : (c1934 a b) * TCGen.eval a b TCGen.b = (c1935 a b) := rfl
theorem p6029 : (c1935 a b) * TCGen.eval a b TCGen.B = (c1934 a b) := tc_inv a b (p6028 a b)
theorem p6030 : (c1935 a b) * TCGen.eval a b TCGen.b = (c1936 a b) := rfl
theorem p6031 : (c1936 a b) * TCGen.eval a b TCGen.B = (c1935 a b) := tc_inv a b (p6030 a b)
theorem p6032 : (c1936 a b) * TCGen.eval a b TCGen.a = (c1937 a b) := rfl
theorem p6033 : (c1937 a b) * TCGen.eval a b TCGen.A = (c1936 a b) := tc_inv a b (p6032 a b)
theorem p6034 : (c1937 a b) * TCGen.eval a b TCGen.b = (c1938 a b) := rfl
theorem p6035 : (c1938 a b) * TCGen.eval a b TCGen.B = (c1937 a b) := tc_inv a b (p6034 a b)
theorem p6036 : (c1938 a b) * TCGen.eval a b TCGen.b = (c1873 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1073 a b)) (p1162 a b)) (p5447 a b)) (p5903 a b)) (p5448 a b)) (p6026 a b)) (p6028 a b)) (p6030 a b)) (p6032 a b)) (p6034 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p68 a b)) (p1094 a b)) (p5671 a b)) (p5683 a b)) (p5803 a b)) rfl
theorem p6037 : (c1873 a b) * TCGen.eval a b TCGen.B = (c1938 a b) := tc_inv a b (p6036 a b)
theorem p6038 : (c1911 a b) * TCGen.eval a b TCGen.B = (c122 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1073 a b)) (p5143 a b)) (p5902 a b)) (p5446 a b)) (p1166 a b)) (p5974 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c29 a b)) (p1182 a b)) (p5670 a b)) (p1095 a b)) (p1067 a b)) (p1089 a b)) (p1123 a b)) (p1019 a b)) (p308 a b)) (p306 a b)) rfl
theorem p6039 : (c122 a b) * TCGen.eval a b TCGen.b = (c1911 a b) := tc_inv a b (p6038 a b)
theorem p6040 : (c1847 a b) * TCGen.eval a b TCGen.B = (c1939 a b) := rfl
theorem p6041 : (c1939 a b) * TCGen.eval a b TCGen.b = (c1847 a b) := tc_inv a b (p6040 a b)
theorem p6043 : (c1849 a b) * TCGen.eval a b TCGen.b = (c1940 a b) := rfl
theorem p6044 : (c1940 a b) * TCGen.eval a b TCGen.B = (c1849 a b) := tc_inv a b (p6043 a b)
theorem p6046 : (c1095 a b) * TCGen.eval a b TCGen.a = (c1938 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c30 a b)) (p70 a b)) (p37 a b)) (p2702 a b)) (p3055 a b)) (p3057 a b)) (p3233 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c30 a b)) (p1094 a b)) (p5671 a b)) (p5683 a b)) (p5803 a b)) (p6037 a b)) rfl
theorem p6048 : (c1090 a b) * TCGen.eval a b TCGen.a = (c1940 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c30 a b)) (p70 a b)) (p268 a b)) (p322 a b)) (p3055 a b)) (p3174 a b)) (p3220 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c30 a b)) (p69 a b)) (p1182 a b)) (p5683 a b)) (p5750 a b)) (p6043 a b)) rfl
theorem p6049 : (c1940 a b) * TCGen.eval a b TCGen.A = (c1090 a b) := tc_inv a b (p6048 a b)
theorem p6050 : (c400 a b) * TCGen.eval a b TCGen.a = (c1941 a b) := rfl
theorem p6052 : (c1941 a b) * TCGen.eval a b TCGen.b = (c1942 a b) := rfl
theorem p6054 : (c1942 a b) * TCGen.eval a b TCGen.a = (c1943 a b) := rfl
theorem p6056 : (c1943 a b) * TCGen.eval a b TCGen.a = (c1944 a b) := rfl
theorem p6058 : (c1944 a b) * TCGen.eval a b TCGen.a = (c1945 a b) := rfl
theorem p6059 : (c1945 a b) * TCGen.eval a b TCGen.A = (c1944 a b) := tc_inv a b (p6058 a b)
theorem p6060 : (c1945 a b) * TCGen.eval a b TCGen.b = (c1946 a b) := rfl
theorem p6061 : (c1946 a b) * TCGen.eval a b TCGen.B = (c1945 a b) := tc_inv a b (p6060 a b)
theorem p6062 : (c1946 a b) * TCGen.eval a b TCGen.a = (c481 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c30 a b)) (p70 a b)) (p38 a b)) (p116 a b)) (p1089 a b)) (p1079 a b)) (p1030 a b)) (p6050 a b)) (p6052 a b)) (p6054 a b)) (p6056 a b)) (p6058 a b)) (p6060 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c30 a b)) (p1094 a b)) (p1198 a b)) (p1344 a b)) rfl
theorem p6063 : (c481 a b) * TCGen.eval a b TCGen.A = (c1946 a b) := tc_inv a b (p6062 a b)
theorem p6064 : (c473 a b) * TCGen.eval a b TCGen.a = (c1947 a b) := rfl
theorem p6066 : (c1947 a b) * TCGen.eval a b TCGen.B = (c1948 a b) := rfl
theorem p6068 : (c1948 a b) * TCGen.eval a b TCGen.a = (c1905 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c30 a b)) (p70 a b)) (p38 a b)) (p116 a b)) (p310 a b)) (p956 a b)) (p1284 a b)) (p6064 a b)) (p6066 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c30 a b)) (p69 a b)) (p67 a b)) (p65 a b)) (p4859 a b)) (p1162 a b)) (p1164 a b)) (p5957 a b)) rfl
theorem p6070 : (c1150 a b) * TCGen.eval a b TCGen.a = (c1949 a b) := rfl
theorem p6071 : (c1949 a b) * TCGen.eval a b TCGen.A = (c1150 a b) := tc_inv a b (p6070 a b)
theorem p6072 : (c1949 a b) * TCGen.eval a b TCGen.B = (c1950 a b) := rfl
theorem p6073 : (c1950 a b) * TCGen.eval a b TCGen.b = (c1949 a b) := tc_inv a b (p6072 a b)
theorem p6074 : (c1950 a b) * TCGen.eval a b TCGen.a = (c1951 a b) := rfl
theorem p6075 : (c1951 a b) * TCGen.eval a b TCGen.A = (c1950 a b) := tc_inv a b (p6074 a b)
theorem p6076 : (c1951 a b) * TCGen.eval a b TCGen.b = (c1952 a b) := rfl
theorem p6077 : (c1952 a b) * TCGen.eval a b TCGen.B = (c1951 a b) := tc_inv a b (p6076 a b)
theorem p6078 : (c1952 a b) * TCGen.eval a b TCGen.a = (c1886 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c30 a b)) (p70 a b)) (p37 a b)) (p337 a b)) (p2841 a b)) (p3071 a b)) (p3392 a b)) (p6070 a b)) (p6072 a b)) (p6074 a b)) (p6076 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c30 a b)) (p69 a b)) (p67 a b)) (p4978 a b)) (p4980 a b)) (p5872 a b)) rfl
theorem p6079 : (c1886 a b) * TCGen.eval a b TCGen.A = (c1952 a b) := tc_inv a b (p6078 a b)
theorem p6080 : (c907 a b) * TCGen.eval a b TCGen.A = (c1953 a b) := rfl
theorem p6081 : (c1953 a b) * TCGen.eval a b TCGen.a = (c907 a b) := tc_inv a b (p6080 a b)
theorem p6082 : (c1953 a b) * TCGen.eval a b TCGen.B = (c1954 a b) := rfl
theorem p6083 : (c1954 a b) * TCGen.eval a b TCGen.b = (c1953 a b) := tc_inv a b (p6082 a b)
theorem p6084 : (c1954 a b) * TCGen.eval a b TCGen.a = (c1955 a b) := rfl
theorem p6085 : (c1955 a b) * TCGen.eval a b TCGen.A = (c1954 a b) := tc_inv a b (p6084 a b)
theorem p6086 : (c1955 a b) * TCGen.eval a b TCGen.b = (c1956 a b) := rfl
theorem p6088 : (c1956 a b) * TCGen.eval a b TCGen.A = (c1757 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c30 a b)) (p70 a b)) (p37 a b)) (p35 a b)) (p2688 a b)) (p2715 a b)) (p2717 a b)) (p6080 a b)) (p6082 a b)) (p6084 a b)) (p6086 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c30 a b)) (p69 a b)) (p1073 a b)) (p5143 a b)) (p5141 a b)) (p5913 a b)) rfl
theorem p6090 : (c37 a b) * TCGen.eval a b TCGen.a = (c1957 a b) := rfl
theorem p6091 : (c1957 a b) * TCGen.eval a b TCGen.A = (c37 a b) := tc_inv a b (p6090 a b)
theorem p6092 : (c1957 a b) * TCGen.eval a b TCGen.b = (c209 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p73 a b)) (p74 a b)) (p92 a b)) (p94 a b)) (p6090 a b)) (path_step a b (path_step a b (path_nil a b (c31 a b)) (p289 a b)) (p543 a b)) rfl
theorem p6094 : (c657 a b) * TCGen.eval a b TCGen.B = (c1958 a b) := rfl
theorem p6096 : (c1958 a b) * TCGen.eval a b TCGen.a = (c1802 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p73 a b)) (p18 a b)) (p247 a b)) (p249 a b)) (p1962 a b)) (p6094 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p227 a b)) (p214 a b)) (p211 a b)) (p4887 a b)) (p5582 a b)) rfl
theorem p6097 : (c1802 a b) * TCGen.eval a b TCGen.A = (c1958 a b) := tc_inv a b (p6096 a b)
theorem p6098 : (c331 a b) * TCGen.eval a b TCGen.a = (c1959 a b) := rfl
theorem p6100 : (c1959 a b) * TCGen.eval a b TCGen.b = (c1960 a b) := rfl
theorem p6102 : (c1960 a b) * TCGen.eval a b TCGen.a = (c1961 a b) := rfl
theorem p6104 : (c1961 a b) * TCGen.eval a b TCGen.a = (c1962 a b) := rfl
theorem p6105 : (c1962 a b) * TCGen.eval a b TCGen.A = (c1961 a b) := tc_inv a b (p6104 a b)
theorem p6106 : (c1962 a b) * TCGen.eval a b TCGen.a = (c1963 a b) := rfl
theorem p6107 : (c1963 a b) * TCGen.eval a b TCGen.A = (c1962 a b) := tc_inv a b (p6106 a b)
theorem p6108 : (c1963 a b) * TCGen.eval a b TCGen.b = (c1964 a b) := rfl
theorem p6109 : (c1964 a b) * TCGen.eval a b TCGen.B = (c1963 a b) := tc_inv a b (p6108 a b)
theorem p6110 : (c1964 a b) * TCGen.eval a b TCGen.a = (c742 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p73 a b)) (p18 a b)) (p1729 a b)) (p372 a b)) (p1735 a b)) (p865 a b)) (p6098 a b)) (p6100 a b)) (p6102 a b)) (p6104 a b)) (p6106 a b)) (p6108 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p289 a b)) (p543 a b)) (p2195 a b)) rfl
theorem p6111 : (c742 a b) * TCGen.eval a b TCGen.A = (c1964 a b) := tc_inv a b (p6110 a b)
theorem p6112 : (c593 a b) * TCGen.eval a b TCGen.a = (c1965 a b) := rfl
theorem p6113 : (c1965 a b) * TCGen.eval a b TCGen.A = (c593 a b) := tc_inv a b (p6112 a b)
theorem p6114 : (c1965 a b) * TCGen.eval a b TCGen.B = (c1966 a b) := rfl
theorem p6115 : (c1966 a b) * TCGen.eval a b TCGen.b = (c1965 a b) := tc_inv a b (p6114 a b)
theorem p6116 : (c1966 a b) * TCGen.eval a b TCGen.a = (c1967 a b) := rfl
theorem p6117 : (c1967 a b) * TCGen.eval a b TCGen.A = (c1966 a b) := tc_inv a b (p6116 a b)
theorem p6118 : (c1967 a b) * TCGen.eval a b TCGen.a = (c108 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p73 a b)) (p18 a b)) (p1729 a b)) (p1751 a b)) (p1753 a b)) (p1755 a b)) (p6112 a b)) (p6114 a b)) (p6116 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p227 a b)) (p214 a b)) (p211 a b)) (p4884 a b)) (p271 a b)) (p273 a b)) rfl
theorem p6119 : (c108 a b) * TCGen.eval a b TCGen.A = (c1967 a b) := tc_inv a b (p6118 a b)
theorem p6120 : (c806 a b) * TCGen.eval a b TCGen.b = (c1968 a b) := rfl
theorem p6122 : (c1968 a b) * TCGen.eval a b TCGen.b = (c1969 a b) := rfl
theorem p6124 : (c1969 a b) * TCGen.eval a b TCGen.a = (c1970 a b) := rfl
theorem p6126 : (c1970 a b) * TCGen.eval a b TCGen.a = (c1971 a b) := rfl
theorem p6127 : (c1971 a b) * TCGen.eval a b TCGen.A = (c1970 a b) := tc_inv a b (p6126 a b)
theorem p6128 : (c1971 a b) * TCGen.eval a b TCGen.b = (c1972 a b) := rfl
theorem p6129 : (c1972 a b) * TCGen.eval a b TCGen.B = (c1971 a b) := tc_inv a b (p6128 a b)
theorem p6130 : (c1972 a b) * TCGen.eval a b TCGen.b = (c1973 a b) := rfl
theorem p6131 : (c1973 a b) * TCGen.eval a b TCGen.B = (c1972 a b) := tc_inv a b (p6130 a b)
theorem p6132 : (c1973 a b) * TCGen.eval a b TCGen.a = (c908 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p73 a b)) (p18 a b)) (p20 a b)) (p1778 a b)) (p1810 a b)) (p2382 a b)) (p6120 a b)) (p6122 a b)) (p6124 a b)) (p6126 a b)) (p6128 a b)) (p6130 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p289 a b)) (p593 a b)) (p2722 a b)) rfl
theorem p6133 : (c908 a b) * TCGen.eval a b TCGen.A = (c1973 a b) := tc_inv a b (p6132 a b)
theorem p6134 : (c806 a b) * TCGen.eval a b TCGen.B = (c1974 a b) := rfl
theorem p6136 : (c1974 a b) * TCGen.eval a b TCGen.B = (c1975 a b) := rfl
theorem p6138 : (c1975 a b) * TCGen.eval a b TCGen.a = (c1976 a b) := rfl
theorem p6140 : (c1976 a b) * TCGen.eval a b TCGen.a = (c1977 a b) := rfl
theorem p6141 : (c1977 a b) * TCGen.eval a b TCGen.A = (c1976 a b) := tc_inv a b (p6140 a b)
theorem p6142 : (c1977 a b) * TCGen.eval a b TCGen.B = (c1978 a b) := rfl
theorem p6143 : (c1978 a b) * TCGen.eval a b TCGen.b = (c1977 a b) := tc_inv a b (p6142 a b)
theorem p6144 : (c1978 a b) * TCGen.eval a b TCGen.B = (c1973 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p73 a b)) (p18 a b)) (p247 a b)) (p323 a b)) (p1810 a b)) (p2382 a b)) (p6134 a b)) (p6136 a b)) (p6138 a b)) (p6140 a b)) (p6142 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p227 a b)) (p4933 a b)) (p2722 a b)) (p6133 a b)) rfl
theorem p6145 : (c1973 a b) * TCGen.eval a b TCGen.b = (c1978 a b) := tc_inv a b (p6144 a b)
theorem p6146 : (c42 a b) * TCGen.eval a b TCGen.a = (c1979 a b) := rfl
theorem p6147 : (c1979 a b) * TCGen.eval a b TCGen.A = (c42 a b) := tc_inv a b (p6146 a b)
theorem p6148 : (c1979 a b) * TCGen.eval a b TCGen.b = (c1980 a b) := rfl
theorem p6150 : (c1980 a b) * TCGen.eval a b TCGen.a = (c1981 a b) := rfl
theorem p6151 : (c1981 a b) * TCGen.eval a b TCGen.A = (c1980 a b) := tc_inv a b (p6150 a b)
theorem p6152 : (c1981 a b) * TCGen.eval a b TCGen.B = (c1982 a b) := rfl
theorem p6153 : (c1982 a b) * TCGen.eval a b TCGen.b = (c1981 a b) := tc_inv a b (p6152 a b)
theorem p6154 : (c1982 a b) * TCGen.eval a b TCGen.a = (c1983 a b) := rfl
theorem p6155 : (c1983 a b) * TCGen.eval a b TCGen.A = (c1982 a b) := tc_inv a b (p6154 a b)
theorem p6156 : (c1983 a b) * TCGen.eval a b TCGen.b = (c1984 a b) := rfl
theorem p6157 : (c1984 a b) * TCGen.eval a b TCGen.B = (c1983 a b) := tc_inv a b (p6156 a b)
theorem p6158 : (c1984 a b) * TCGen.eval a b TCGen.a = (c1648 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p73 a b)) (p74 a b)) (p92 a b)) (p106 a b)) (p6146 a b)) (p6148 a b)) (p6150 a b)) (p6152 a b)) (p6154 a b)) (p6156 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p227 a b)) (p214 a b)) (p4918 a b)) (p4905 a b)) (p5121 a b)) rfl
theorem p6159 : (c1648 a b) * TCGen.eval a b TCGen.A = (c1984 a b) := tc_inv a b (p6158 a b)
theorem p6160 : (c658 a b) * TCGen.eval a b TCGen.b = (c1985 a b) := rfl
theorem p6161 : (c1985 a b) * TCGen.eval a b TCGen.B = (c658 a b) := tc_inv a b (p6160 a b)
theorem p6162 : (c1985 a b) * TCGen.eval a b TCGen.A = (c1986 a b) := rfl
theorem p6163 : (c1986 a b) * TCGen.eval a b TCGen.a = (c1985 a b) := tc_inv a b (p6162 a b)
theorem p6164 : (c1986 a b) * TCGen.eval a b TCGen.b = (c1987 a b) := rfl
theorem p6165 : (c1987 a b) * TCGen.eval a b TCGen.B = (c1986 a b) := tc_inv a b (p6164 a b)
theorem p6166 : (c1987 a b) * TCGen.eval a b TCGen.a = (c1988 a b) := rfl
theorem p6167 : (c1988 a b) * TCGen.eval a b TCGen.A = (c1987 a b) := tc_inv a b (p6166 a b)
theorem p6168 : (c1988 a b) * TCGen.eval a b TCGen.b = (c1989 a b) := rfl
theorem p6169 : (c1989 a b) * TCGen.eval a b TCGen.B = (c1988 a b) := tc_inv a b (p6168 a b)
theorem p6170 : (c1989 a b) * TCGen.eval a b TCGen.A = (c1990 a b) := rfl
theorem p6171 : (c1990 a b) * TCGen.eval a b TCGen.a = (c1989 a b) := tc_inv a b (p6170 a b)
theorem p6172 : (c1990 a b) * TCGen.eval a b TCGen.b = (c692 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p73 a b)) (p74 a b)) (p76 a b)) (p409 a b)) (p1964 a b)) (p6160 a b)) (p6162 a b)) (p6164 a b)) (p6166 a b)) (p6168 a b)) (p6170 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p289 a b)) (p291 a b)) (p2069 a b)) (p2071 a b)) rfl
theorem p6173 : (c692 a b) * TCGen.eval a b TCGen.B = (c1990 a b) := tc_inv a b (p6172 a b)
theorem p6174 : (c950 a b) * TCGen.eval a b TCGen.b = (c1991 a b) := rfl
theorem p6175 : (c1991 a b) * TCGen.eval a b TCGen.B = (c950 a b) := tc_inv a b (p6174 a b)
theorem p6176 : (c1991 a b) * TCGen.eval a b TCGen.A = (c1992 a b) := rfl
theorem p6177 : (c1992 a b) * TCGen.eval a b TCGen.a = (c1991 a b) := tc_inv a b (p6176 a b)
theorem p6178 : (c1992 a b) * TCGen.eval a b TCGen.B = (c1993 a b) := rfl
theorem p6179 : (c1993 a b) * TCGen.eval a b TCGen.b = (c1992 a b) := tc_inv a b (p6178 a b)
theorem p6180 : (c1993 a b) * TCGen.eval a b TCGen.a = (c1994 a b) := rfl
theorem p6181 : (c1994 a b) * TCGen.eval a b TCGen.A = (c1993 a b) := tc_inv a b (p6180 a b)
theorem p6182 : (c1994 a b) * TCGen.eval a b TCGen.b = (c1995 a b) := rfl
theorem p6183 : (c1995 a b) * TCGen.eval a b TCGen.B = (c1994 a b) := tc_inv a b (p6182 a b)
theorem p6184 : (c1995 a b) * TCGen.eval a b TCGen.A = (c1996 a b) := rfl
theorem p6185 : (c1996 a b) * TCGen.eval a b TCGen.a = (c1995 a b) := tc_inv a b (p6184 a b)
theorem p6186 : (c1996 a b) * TCGen.eval a b TCGen.B = (c1636 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p73 a b)) (p74 a b)) (p76 a b)) (p399 a b)) (p2831 a b)) (p6174 a b)) (p6176 a b)) (p6178 a b)) (p6180 a b)) (p6182 a b)) (p6184 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p227 a b)) (p269 a b)) (p5064 a b)) (p5062 a b)) rfl
theorem p6187 : (c1636 a b) * TCGen.eval a b TCGen.b = (c1996 a b) := tc_inv a b (p6186 a b)
theorem p6188 : (c43 a b) * TCGen.eval a b TCGen.B = (c1997 a b) := rfl
theorem p6190 : (c1997 a b) * TCGen.eval a b TCGen.a = (c1998 a b) := rfl
theorem p6192 : (c1998 a b) * TCGen.eval a b TCGen.B = (c1999 a b) := rfl
theorem p6194 : (c1999 a b) * TCGen.eval a b TCGen.B = (c208 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p73 a b)) (p17 a b)) (p28 a b)) (p90 a b)) (p92 a b)) (p106 a b)) (p108 a b)) (p6188 a b)) (p6190 a b)) (p6192 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c31 a b)) (p227 a b)) (p4933 a b)) (p592 a b)) (p543 a b)) (p541 a b)) rfl
theorem p6195 : (c208 a b) * TCGen.eval a b TCGen.b = (c1999 a b) := tc_inv a b (p6194 a b)
theorem p6196 : (c1957 a b) * TCGen.eval a b TCGen.a = (c2000 a b) := rfl
theorem p6197 : (c2000 a b) * TCGen.eval a b TCGen.A = (c1957 a b) := tc_inv a b (p6196 a b)
theorem p6199 : (c1957 a b) * TCGen.eval a b TCGen.B = (c2001 a b) := rfl
theorem p6200 : (c2001 a b) * TCGen.eval a b TCGen.b = (c1957 a b) := tc_inv a b (p6199 a b)
theorem p6202 : (c674 a b) * TCGen.eval a b TCGen.a = (c32 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p92 a b)) (p928 a b)) (p2021 a b)) (path_nil a b (c32 a b)) rfl
theorem p6203 : (c674 a b) = (c33 a b) := tc_col_i a b (p6202 a b) (p76 a b) rfl
theorem p6204 : (c33 a b) = (c674 a b) := tc_sym (p6203 a b)
theorem p6205 : (c674 a b) = (c33 a b) := tc_sym (p6204 a b)
theorem p6206 : (c33 a b) = (c674 a b) := tc_sym (p6205 a b)
theorem p6207 : (c186 a b) = (c356 a b) := tc_col a b (p6206 a b) (p483 a b) (p2022 a b)
theorem p6208 : (c356 a b) = (c186 a b) := tc_sym (p6207 a b)
theorem p6209 : (c33 a b) = (c674 a b) := tc_sym (p6205 a b)
theorem p6210 : (c157 a b) = (c675 a b) := tc_col a b (p6209 a b) (p409 a b) (p2023 a b)
theorem p6211 : (c675 a b) = (c157 a b) := tc_sym (p6210 a b)
theorem p6212 : (c33 a b) = (c674 a b) := tc_sym (p6205 a b)
theorem p6213 : (c153 a b) = (c965 a b) := tc_col a b (p6212 a b) (p399 a b) (p2899 a b)
theorem p6214 : (c965 a b) = (c153 a b) := tc_sym (p6213 a b)
theorem p6215 : (c186 a b) = (c356 a b) := tc_sym (p6208 a b)
theorem p6216 : (c607 a b) = (c36 a b) := tc_col a b (p6215 a b) (p1839 a b) (p929 a b)
theorem p6217 : (c36 a b) = (c607 a b) := tc_sym (p6216 a b)
theorem p6218 : (c607 a b) = (c36 a b) := tc_sym (p6217 a b)
theorem p6219 : (c186 a b) = (c356 a b) := tc_sym (p6208 a b)
theorem p6220 : (c200 a b) = (c357 a b) := tc_col a b (p6219 a b) (p523 a b) (p930 a b)
theorem p6221 : (c357 a b) = (c200 a b) := tc_sym (p6220 a b)
theorem p6222 : (c186 a b) = (c356 a b) := tc_sym (p6208 a b)
theorem p6223 : (c185 a b) = (c363 a b) := tc_col a b (p6222 a b) (p481 a b) (p944 a b)
theorem p6224 : (c363 a b) = (c185 a b) := tc_sym (p6223 a b)
theorem p6225 : (c157 a b) = (c675 a b) := tc_sym (p6211 a b)
theorem p6226 : (c658 a b) = (c676 a b) := tc_col a b (p6225 a b) (p1964 a b) (p2025 a b)
theorem p6227 : (c676 a b) = (c658 a b) := tc_sym (p6226 a b)
theorem p6228 : (c153 a b) = (c965 a b) := tc_sym (p6214 a b)
theorem p6229 : (c950 a b) = (c966 a b) := tc_col a b (p6228 a b) (p2831 a b) (p2901 a b)
theorem p6230 : (c966 a b) = (c950 a b) := tc_sym (p6229 a b)
theorem p6231 : (c36 a b) = (c607 a b) := tc_sym (p6218 a b)
theorem p6232 : (c36 a b) * TCGen.eval a b TCGen.a = (c186 a b) := tc_cong a b (p6231 a b) (p1838 a b) rfl
theorem p6233 : (c186 a b) * TCGen.eval a b TCGen.A = (c36 a b) := tc_inv a b (p6232 a b)
theorem p6234 : (c36 a b) = (c607 a b) := tc_sym (p6218 a b)
theorem p6235 : (c37 a b) = (c606 a b) := tc_col a b (p6234 a b) (p94 a b) (p1837 a b)
theorem p6236 : (c606 a b) = (c37 a b) := tc_sym (p6235 a b)
theorem p6237 : (c36 a b) = (c607 a b) := tc_sym (p6218 a b)
theorem p6238 : (c42 a b) = (c916 a b) := tc_col a b (p6237 a b) (p106 a b) (p2742 a b)
theorem p6239 : (c916 a b) = (c42 a b) := tc_sym (p6238 a b)
theorem p6240 : (c200 a b) = (c357 a b) := tc_sym (p6221 a b)
theorem p6241 : (c199 a b) = (c358 a b) := tc_col a b (p6240 a b) (p521 a b) (p932 a b)
theorem p6242 : (c358 a b) = (c199 a b) := tc_sym (p6241 a b)
theorem p6243 : (c185 a b) = (c363 a b) := tc_sym (p6224 a b)
theorem p6244 : (c184 a b) = (c364 a b) := tc_col a b (p6243 a b) (p479 a b) (p946 a b)
theorem p6245 : (c364 a b) = (c184 a b) := tc_sym (p6244 a b)
theorem p6246 : (c658 a b) = (c676 a b) := tc_sym (p6227 a b)
theorem p6247 : (c658 a b) * TCGen.eval a b TCGen.a = (c677 a b) := tc_cong a b (p6246 a b) (p2027 a b) rfl
theorem p6248 : (c677 a b) * TCGen.eval a b TCGen.A = (c658 a b) := tc_inv a b (p6247 a b)
theorem p6249 : (c950 a b) = (c966 a b) := tc_sym (p6230 a b)
theorem p6250 : (c950 a b) * TCGen.eval a b TCGen.a = (c967 a b) := tc_cong a b (p6249 a b) (p2903 a b) rfl
theorem p6251 : (c967 a b) * TCGen.eval a b TCGen.A = (c950 a b) := tc_inv a b (p6250 a b)
theorem p6252 : (c37 a b) = (c606 a b) := tc_sym (p6236 a b)
theorem p6253 : (c37 a b) * TCGen.eval a b TCGen.A = (c605 a b) := tc_cong a b (p6252 a b) (p1835 a b) rfl
theorem p6254 : (c605 a b) * TCGen.eval a b TCGen.a = (c37 a b) := tc_inv a b (p6253 a b)
theorem p6255 : (c42 a b) = (c916 a b) := tc_sym (p6239 a b)
theorem p6256 : (c653 a b) = (c915 a b) := tc_col a b (p6255 a b) (p1953 a b) (p2740 a b)
theorem p6257 : (c915 a b) = (c653 a b) := tc_sym (p6256 a b)
theorem p6258 : (c199 a b) = (c358 a b) := tc_sym (p6242 a b)
theorem p6259 : (c199 a b) * TCGen.eval a b TCGen.a = (c359 a b) := tc_cong a b (p6258 a b) (p934 a b) rfl
theorem p6261 : (c184 a b) = (c364 a b) := tc_sym (p6245 a b)
theorem p6262 : (c184 a b) * TCGen.eval a b TCGen.a = (c365 a b) := tc_cong a b (p6261 a b) (p948 a b) rfl
theorem p6263 : (c365 a b) * TCGen.eval a b TCGen.A = (c184 a b) := tc_inv a b (p6262 a b)
theorem p6264 : (c653 a b) = (c915 a b) := tc_sym (p6257 a b)
theorem p6265 : (c653 a b) * TCGen.eval a b TCGen.A = (c914 a b) := tc_cong a b (p6264 a b) (p2738 a b) rfl
theorem p6266 : (c914 a b) * TCGen.eval a b TCGen.a = (c653 a b) := tc_inv a b (p6265 a b)
theorem p6267 : (c1979 a b) * TCGen.eval a b TCGen.B = (c970 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p92 a b)) (p106 a b)) (p6146 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p91 a b)) (p87 a b)) (p605 a b)) (p2911 a b)) rfl
theorem p6269 : (c200 a b) * TCGen.eval a b TCGen.a = (c2002 a b) := rfl
theorem p6270 : (c2002 a b) * TCGen.eval a b TCGen.A = (c200 a b) := tc_inv a b (p6269 a b)
theorem p6271 : (c2002 a b) * TCGen.eval a b TCGen.a = (c2003 a b) := rfl
theorem p6272 : (c2003 a b) * TCGen.eval a b TCGen.A = (c2002 a b) := tc_inv a b (p6271 a b)
theorem p6273 : (c2003 a b) * TCGen.eval a b TCGen.b = (c682 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p92 a b)) (p6232 a b)) (p523 a b)) (p6269 a b)) (p6271 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p75 a b)) (p72 a b)) (p224 a b)) (p1751 a b)) (p1876 a b)) (p2046 a b)) rfl
theorem p6274 : (c682 a b) * TCGen.eval a b TCGen.B = (c2003 a b) := tc_inv a b (p6273 a b)
theorem p6275 : (c185 a b) * TCGen.eval a b TCGen.a = (c2004 a b) := rfl
theorem p6276 : (c2004 a b) * TCGen.eval a b TCGen.A = (c185 a b) := tc_inv a b (p6275 a b)
theorem p6277 : (c2004 a b) * TCGen.eval a b TCGen.a = (c2005 a b) := rfl
theorem p6278 : (c2005 a b) * TCGen.eval a b TCGen.A = (c2004 a b) := tc_inv a b (p6277 a b)
theorem p6279 : (c2005 a b) * TCGen.eval a b TCGen.B = (c984 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p92 a b)) (p6232 a b)) (p481 a b)) (p6275 a b)) (p6277 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p91 a b)) (p87 a b)) (p182 a b)) (p1903 a b)) (p2743 a b)) (p2950 a b)) rfl
theorem p6280 : (c984 a b) * TCGen.eval a b TCGen.b = (c2005 a b) := tc_inv a b (p6279 a b)
theorem p6281 : (c38 a b) * TCGen.eval a b TCGen.A = (c2006 a b) := rfl
theorem p6282 : (c2006 a b) * TCGen.eval a b TCGen.a = (c38 a b) := tc_inv a b (p6281 a b)
theorem p6283 : (c2006 a b) * TCGen.eval a b TCGen.a = (c43 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p92 a b)) (p94 a b)) (p6253 a b)) (p6254 a b)) (p96 a b)) (p6281 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p92 a b)) (p106 a b)) (p1953 a b)) (p1952 a b)) (p108 a b)) rfl
theorem p6284 : (c38 a b) = (c43 a b) := tc_col a b rfl (p6282 a b) (p6283 a b)
theorem p6285 : (c43 a b) = (c38 a b) := tc_sym (p6284 a b)
theorem p6286 : (c38 a b) = (c43 a b) := tc_sym (p6285 a b)
theorem p6287 : (c39 a b) = (c44 a b) := tc_col a b (p6286 a b) (p98 a b) (p110 a b)
theorem p6288 : (c44 a b) = (c39 a b) := tc_sym (p6287 a b)
theorem p6289 : (c38 a b) = (c43 a b) := tc_sym (p6285 a b)
theorem p6290 : (c38 a b) * TCGen.eval a b TCGen.b = (c42 a b) := tc_cong a b (p6289 a b) (p109 a b) rfl
theorem p6291 : (c42 a b) * TCGen.eval a b TCGen.B = (c38 a b) := tc_inv a b (p6290 a b)
theorem p6292 : (c38 a b) = (c43 a b) := tc_sym (p6285 a b)
theorem p6293 : (c37 a b) = (c1997 a b) := tc_col a b (p6292 a b) (p97 a b) (p6188 a b)
theorem p6294 : (c1997 a b) = (c37 a b) := tc_sym (p6293 a b)
theorem p6295 : (c39 a b) = (c44 a b) := tc_sym (p6288 a b)
theorem p6296 : (c40 a b) = (c588 a b) := tc_col a b (p6295 a b) (p100 a b) (p1704 a b)
theorem p6297 : (c588 a b) = (c40 a b) := tc_sym (p6296 a b)
theorem p6298 : (c39 a b) = (c44 a b) := tc_sym (p6288 a b)
theorem p6299 : (c472 a b) = (c45 a b) := tc_col a b (p6298 a b) (p1283 a b) (p112 a b)
theorem p6300 : (c45 a b) = (c472 a b) := tc_sym (p6299 a b)
theorem p6301 : (c472 a b) = (c45 a b) := tc_sym (p6300 a b)
theorem p6302 : (c37 a b) = (c1997 a b) := tc_sym (p6294 a b)
theorem p6303 : (c1957 a b) = (c1998 a b) := tc_col a b (p6302 a b) (p6090 a b) (p6190 a b)
theorem p6304 : (c1998 a b) = (c1957 a b) := tc_sym (p6303 a b)
theorem p6305 : (c40 a b) = (c588 a b) := tc_sym (p6297 a b)
theorem p6306 : (c455 a b) = (c587 a b) := tc_col a b (p6305 a b) (p1243 a b) (p1702 a b)
theorem p6307 : (c587 a b) = (c455 a b) := tc_sym (p6306 a b)
theorem p6308 : (c45 a b) = (c472 a b) := tc_sym (p6301 a b)
theorem p6309 : (c405 a b) = (c471 a b) := tc_col a b (p6308 a b) (p1093 a b) (p1281 a b)
theorem p6310 : (c471 a b) = (c405 a b) := tc_sym (p6309 a b)
theorem p6311 : (c45 a b) = (c472 a b) := tc_sym (p6301 a b)
theorem p6312 : (c45 a b) * TCGen.eval a b TCGen.b = (c39 a b) := tc_cong a b (p6311 a b) (p1282 a b) rfl
theorem p6313 : (c39 a b) * TCGen.eval a b TCGen.B = (c45 a b) := tc_inv a b (p6312 a b)
theorem p6314 : (c1957 a b) = (c1998 a b) := tc_sym (p6304 a b)
theorem p6315 : (c2001 a b) = (c1999 a b) := tc_col a b (p6314 a b) (p6199 a b) (p6192 a b)
theorem p6316 : (c1999 a b) = (c2001 a b) := tc_sym (p6315 a b)
theorem p6317 : (c2001 a b) = (c1999 a b) := tc_sym (p6316 a b)
theorem p6318 : (c455 a b) = (c587 a b) := tc_sym (p6307 a b)
theorem p6319 : (c454 a b) = (c586 a b) := tc_col a b (p6318 a b) (p1241 a b) (p1700 a b)
theorem p6320 : (c586 a b) = (c454 a b) := tc_sym (p6319 a b)
theorem p6321 : (c405 a b) = (c471 a b) := tc_sym (p6310 a b)
theorem p6322 : (c475 a b) = (c470 a b) := tc_col a b (p6321 a b) (p1289 a b) (p1279 a b)
theorem p6323 : (c470 a b) = (c475 a b) := tc_sym (p6322 a b)
theorem p6324 : (c475 a b) = (c470 a b) := tc_sym (p6323 a b)
theorem p6325 : (c1999 a b) = (c2001 a b) := tc_sym (p6317 a b)
theorem p6326 : (c1999 a b) * TCGen.eval a b TCGen.b = (c1957 a b) := tc_cong a b (p6325 a b) (p6200 a b) rfl
theorem p6327 : (c1957 a b) * TCGen.eval a b TCGen.B = (c1999 a b) := tc_inv a b (p6326 a b)
theorem p6328 : (c454 a b) = (c586 a b) := tc_sym (p6320 a b)
theorem p6329 : (c454 a b) * TCGen.eval a b TCGen.b = (c566 a b) := tc_cong a b (p6328 a b) (p1698 a b) rfl
theorem p6330 : (c566 a b) * TCGen.eval a b TCGen.B = (c454 a b) := tc_inv a b (p6329 a b)
theorem p6331 : (c470 a b) = (c475 a b) := tc_sym (p6324 a b)
theorem p6332 : (c470 a b) * TCGen.eval a b TCGen.b = (c405 a b) := tc_cong a b (p6331 a b) (p1290 a b) rfl
theorem p6333 : (c405 a b) * TCGen.eval a b TCGen.B = (c470 a b) := tc_inv a b (p6332 a b)
theorem p6334 : (c2002 a b) * TCGen.eval a b TCGen.b = (c2007 a b) := rfl
theorem p6335 : (c2007 a b) * TCGen.eval a b TCGen.B = (c2002 a b) := tc_inv a b (p6334 a b)
theorem p6336 : (c2007 a b) * TCGen.eval a b TCGen.A = (c2008 a b) := rfl
theorem p6337 : (c2008 a b) * TCGen.eval a b TCGen.a = (c2007 a b) := tc_inv a b (p6336 a b)
theorem p6338 : (c2007 a b) * TCGen.eval a b TCGen.a = (c938 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p92 a b)) (p6232 a b)) (p523 a b)) (p1762 a b)) (p1761 a b)) (p6269 a b)) (p6334 a b)) (p6336 a b)) (p6337 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p92 a b)) (p106 a b)) (p1953 a b)) (p6265 a b)) (p6266 a b)) (p2804 a b)) rfl
theorem p6339 : (c938 a b) * TCGen.eval a b TCGen.A = (c2007 a b) := tc_inv a b (p6338 a b)
theorem p6340 : (c2004 a b) * TCGen.eval a b TCGen.B = (c2009 a b) := rfl
theorem p6341 : (c2009 a b) * TCGen.eval a b TCGen.b = (c2004 a b) := tc_inv a b (p6340 a b)
theorem p6342 : (c2009 a b) * TCGen.eval a b TCGen.A = (c2010 a b) := rfl
theorem p6343 : (c2010 a b) * TCGen.eval a b TCGen.a = (c2009 a b) := tc_inv a b (p6342 a b)
theorem p6344 : (c2009 a b) * TCGen.eval a b TCGen.a = (c2011 a b) := rfl
theorem p6345 : (c2011 a b) * TCGen.eval a b TCGen.A = (c2009 a b) := tc_inv a b (p6344 a b)
theorem p6346 : (c2011 a b) * TCGen.eval a b TCGen.B = (c605 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p92 a b)) (p6232 a b)) (p481 a b)) (p2672 a b)) (p2671 a b)) (p6275 a b)) (p6340 a b)) (p6342 a b)) (p6343 a b)) (p6344 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p92 a b)) (p94 a b)) (p6253 a b)) (p1833 a b)) (p1832 a b)) rfl
theorem p6347 : (c605 a b) * TCGen.eval a b TCGen.b = (c2011 a b) := tc_inv a b (p6346 a b)
theorem p6348 : (c1999 a b) * TCGen.eval a b TCGen.a = (c2012 a b) := rfl
theorem p6349 : (c2012 a b) * TCGen.eval a b TCGen.A = (c1999 a b) := tc_inv a b (p6348 a b)
theorem p6350 : (c2012 a b) * TCGen.eval a b TCGen.b = (c2013 a b) := rfl
theorem p6351 : (c2013 a b) * TCGen.eval a b TCGen.B = (c2012 a b) := tc_inv a b (p6350 a b)
theorem p6352 : (c2013 a b) * TCGen.eval a b TCGen.a = (c2014 a b) := rfl
theorem p6353 : (c2014 a b) * TCGen.eval a b TCGen.A = (c2013 a b) := tc_inv a b (p6352 a b)
theorem p6354 : (c2014 a b) * TCGen.eval a b TCGen.B = (c2015 a b) := rfl
theorem p6355 : (c2015 a b) * TCGen.eval a b TCGen.b = (c2014 a b) := tc_inv a b (p6354 a b)
theorem p6356 : (c2015 a b) * TCGen.eval a b TCGen.a = (c1271 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p92 a b)) (p94 a b)) (p6090 a b)) (p6327 a b)) (p6348 a b)) (p6350 a b)) (p6352 a b)) (p6354 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p91 a b)) (p87 a b)) (p185 a b)) (p172 a b)) (p3586 a b)) (p3576 a b)) (p3806 a b)) rfl
theorem p6357 : (c1271 a b) * TCGen.eval a b TCGen.A = (c2015 a b) := tc_inv a b (p6356 a b)
theorem p6358 : (c2011 a b) * TCGen.eval a b TCGen.a = (c2016 a b) := rfl
theorem p6359 : (c2016 a b) * TCGen.eval a b TCGen.A = (c2011 a b) := tc_inv a b (p6358 a b)
theorem p6360 : (c2016 a b) * TCGen.eval a b TCGen.b = (c2017 a b) := rfl
theorem p6361 : (c2017 a b) * TCGen.eval a b TCGen.B = (c2016 a b) := tc_inv a b (p6360 a b)
theorem p6362 : (c2017 a b) * TCGen.eval a b TCGen.A = (c2018 a b) := rfl
theorem p6363 : (c2018 a b) * TCGen.eval a b TCGen.a = (c2017 a b) := tc_inv a b (p6362 a b)
theorem p6364 : (c2018 a b) * TCGen.eval a b TCGen.b = (c2019 a b) := rfl
theorem p6365 : (c2019 a b) * TCGen.eval a b TCGen.B = (c2018 a b) := tc_inv a b (p6364 a b)
theorem p6366 : (c2019 a b) * TCGen.eval a b TCGen.a = (c2020 a b) := rfl
theorem p6367 : (c2020 a b) * TCGen.eval a b TCGen.A = (c2019 a b) := tc_inv a b (p6366 a b)
theorem p6368 : (c2020 a b) * TCGen.eval a b TCGen.b = (c734 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p92 a b)) (p94 a b)) (p6253 a b)) (p6347 a b)) (p6358 a b)) (p6360 a b)) (p6362 a b)) (p6364 a b)) (p6366 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p75 a b)) (p18 a b)) (p247 a b)) (p581 a b)) (p1858 a b)) (p2169 a b)) rfl
theorem p6369 : (c734 a b) * TCGen.eval a b TCGen.B = (c2020 a b) := tc_inv a b (p6368 a b)
theorem p6370 : (c605 a b) * TCGen.eval a b TCGen.B = (c2021 a b) := rfl
theorem p6371 : (c2021 a b) * TCGen.eval a b TCGen.b = (c605 a b) := tc_inv a b (p6370 a b)
theorem p6372 : (c2021 a b) * TCGen.eval a b TCGen.a = (c2022 a b) := rfl
theorem p6373 : (c2022 a b) * TCGen.eval a b TCGen.A = (c2021 a b) := tc_inv a b (p6372 a b)
theorem p6374 : (c2022 a b) * TCGen.eval a b TCGen.b = (c2023 a b) := rfl
theorem p6376 : (c2023 a b) * TCGen.eval a b TCGen.A = (c2024 a b) := rfl
theorem p6378 : (c2024 a b) * TCGen.eval a b TCGen.B = (c2025 a b) := rfl
theorem p6380 : (c2025 a b) * TCGen.eval a b TCGen.a = (c2026 a b) := rfl
theorem p6382 : (c2026 a b) * TCGen.eval a b TCGen.b = (c1039 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p92 a b)) (p94 a b)) (p6253 a b)) (p6370 a b)) (p6372 a b)) (p6374 a b)) (p6376 a b)) (p6378 a b)) (p6380 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p91 a b)) (p30 a b)) (p32 a b)) (p2657 a b)) (p3042 a b)) (p3089 a b)) rfl
theorem p6384 : (c1980 a b) * TCGen.eval a b TCGen.b = (c1615 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p92 a b)) (p94 a b)) (p96 a b)) (p6290 a b)) (p6146 a b)) (p6148 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c32 a b)) (p75 a b)) (p17 a b)) (p28 a b)) (p87 a b)) (p185 a b)) (p3601 a b)) (p602 a b)) (p2911 a b)) (p5011 a b)) rfl
theorem p6385 : (c1615 a b) * TCGen.eval a b TCGen.B = (c1980 a b) := tc_inv a b (p6384 a b)
theorem p6386 : (c1979 a b) * TCGen.eval a b TCGen.a = (c2027 a b) := rfl
theorem p6387 : (c2027 a b) * TCGen.eval a b TCGen.A = (c1979 a b) := tc_inv a b (p6386 a b)
theorem p6389 : (c948 a b) * TCGen.eval a b TCGen.b = (c33 a b) := tc_ded a b [TCGen.b, TCGen.b, TCGen.b] [] [TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c33 a b)) (p409 a b)) (p407 a b)) (p2828 a b)) (path_nil a b (c33 a b)) rfl
theorem p6390 : (c948 a b) = (c153 a b) := tc_col_i a b (p6389 a b) (p399 a b) rfl
theorem p6391 : (c153 a b) = (c948 a b) := tc_sym (p6390 a b)
theorem p6392 : (c948 a b) = (c153 a b) := tc_sym (p6391 a b)
theorem p6393 : (c153 a b) = (c948 a b) := tc_sym (p6392 a b)
theorem p6394 : (c639 a b) = (c947 a b) := tc_col a b (p6393 a b) (p1921 a b) (p2826 a b)
theorem p6395 : (c947 a b) = (c639 a b) := tc_sym (p6394 a b)
theorem p6396 : (c153 a b) = (c948 a b) := tc_sym (p6392 a b)
theorem p6397 : (c152 a b) = (c156 a b) := tc_col a b (p6396 a b) (p397 a b) (p2827 a b)
theorem p6398 : (c156 a b) = (c152 a b) := tc_sym (p6397 a b)
theorem p6399 : (c639 a b) = (c947 a b) := tc_sym (p6395 a b)
theorem p6400 : (c638 a b) = (c946 a b) := tc_col a b (p6399 a b) (p1919 a b) (p2824 a b)
theorem p6401 : (c946 a b) = (c638 a b) := tc_sym (p6400 a b)
theorem p6402 : (c152 a b) = (c156 a b) := tc_sym (p6398 a b)
theorem p6403 : (c151 a b) = (c155 a b) := tc_col a b (p6402 a b) (p395 a b) (p405 a b)
theorem p6404 : (c155 a b) = (c151 a b) := tc_sym (p6403 a b)
theorem p6405 : (c152 a b) = (c156 a b) := tc_sym (p6398 a b)
theorem p6406 : (c656 a b) = (c157 a b) := tc_col a b (p6405 a b) (p1961 a b) (p406 a b)
theorem p6407 : (c157 a b) = (c656 a b) := tc_sym (p6406 a b)
theorem p6408 : (c656 a b) = (c157 a b) := tc_sym (p6407 a b)
theorem p6409 : (c638 a b) = (c946 a b) := tc_sym (p6401 a b)
theorem p6410 : (c638 a b) * TCGen.eval a b TCGen.b = (c886 a b) := tc_cong a b (p6409 a b) (p2822 a b) rfl
theorem p6411 : (c886 a b) * TCGen.eval a b TCGen.B = (c638 a b) := tc_inv a b (p6410 a b)
theorem p6412 : (c151 a b) = (c155 a b) := tc_sym (p6404 a b)
theorem p6413 : (c151 a b) * TCGen.eval a b TCGen.b = (c154 a b) := tc_cong a b (p6412 a b) (p403 a b) rfl
theorem p6414 : (c154 a b) * TCGen.eval a b TCGen.B = (c151 a b) := tc_inv a b (p6413 a b)
theorem p6415 : (c157 a b) = (c656 a b) := tc_sym (p6408 a b)
theorem p6416 : (c590 a b) = (c655 a b) := tc_col a b (p6415 a b) (p1750 a b) (p1959 a b)
theorem p6417 : (c655 a b) = (c590 a b) := tc_sym (p6416 a b)
theorem p6418 : (c157 a b) = (c656 a b) := tc_sym (p6408 a b)
theorem p6419 : (c157 a b) * TCGen.eval a b TCGen.b = (c152 a b) := tc_cong a b (p6418 a b) (p1960 a b) rfl
theorem p6420 : (c152 a b) * TCGen.eval a b TCGen.B = (c157 a b) := tc_inv a b (p6419 a b)
theorem p6421 : (c590 a b) = (c655 a b) := tc_sym (p6417 a b)
theorem p6422 : (c659 a b) = (c654 a b) := tc_col a b (p6421 a b) (p1967 a b) (p1957 a b)
theorem p6423 : (c654 a b) = (c659 a b) := tc_sym (p6422 a b)
theorem p6424 : (c659 a b) = (c654 a b) := tc_sym (p6423 a b)
theorem p6425 : (c654 a b) = (c659 a b) := tc_sym (p6424 a b)
theorem p6426 : (c654 a b) * TCGen.eval a b TCGen.A = (c1074 a b) := tc_cong a b (p6425 a b) (p3185 a b) rfl
theorem p6427 : (c1074 a b) * TCGen.eval a b TCGen.a = (c654 a b) := tc_inv a b (p6426 a b)
theorem p6428 : (c654 a b) = (c659 a b) := tc_sym (p6424 a b)
theorem p6429 : (c654 a b) * TCGen.eval a b TCGen.b = (c590 a b) := tc_cong a b (p6428 a b) (p1968 a b) rfl
theorem p6430 : (c590 a b) * TCGen.eval a b TCGen.B = (c654 a b) := tc_inv a b (p6429 a b)
theorem p6431 : (c2000 a b) * TCGen.eval a b TCGen.b = (c2028 a b) := rfl
theorem p6433 : (c2028 a b) * TCGen.eval a b TCGen.a = (c2029 a b) := rfl
theorem p6435 : (c2029 a b) * TCGen.eval a b TCGen.a = (c2030 a b) := rfl
theorem p6437 : (c2030 a b) * TCGen.eval a b TCGen.b = (c2031 a b) := rfl
theorem p6438 : (c2031 a b) * TCGen.eval a b TCGen.B = (c2030 a b) := tc_inv a b (p6437 a b)
theorem p6439 : (c2031 a b) * TCGen.eval a b TCGen.a = (c639 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c33 a b)) (p77 a b)) (p92 a b)) (p94 a b)) (p6090 a b)) (p6196 a b)) (p6431 a b)) (p6433 a b)) (p6435 a b)) (p6437 a b)) (path_step a b (path_step a b (path_nil a b (c33 a b)) (p399 a b)) (p1921 a b)) rfl
theorem p6440 : (c639 a b) * TCGen.eval a b TCGen.A = (c2031 a b) := tc_inv a b (p6439 a b)
theorem p6441 : (c2027 a b) * TCGen.eval a b TCGen.B = (c2032 a b) := rfl
theorem p6443 : (c2032 a b) * TCGen.eval a b TCGen.a = (c2033 a b) := rfl
theorem p6445 : (c2033 a b) * TCGen.eval a b TCGen.a = (c2034 a b) := rfl
theorem p6446 : (c2034 a b) * TCGen.eval a b TCGen.A = (c2033 a b) := tc_inv a b (p6445 a b)
theorem p6447 : (c2034 a b) * TCGen.eval a b TCGen.B = (c717 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c33 a b)) (p77 a b)) (p92 a b)) (p106 a b)) (p6146 a b)) (p6386 a b)) (p6441 a b)) (p6443 a b)) (p6445 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c33 a b)) (p409 a b)) (p1750 a b)) (p2130 a b)) rfl

end BurnsideFiniteness.B24
