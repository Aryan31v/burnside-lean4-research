import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf6

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p22988 : (c3550 a b) = (c3539 a b) := tc_sym (p22987 a b)
theorem p22989 : (c3539 a b) = (c3550 a b) := tc_sym (p22988 a b)
theorem p22990 : (c5660 a b) = (c5654 a b) := tc_col a b (p22989 a b) (p22562 a b) (p22559 a b)
theorem p22991 : (c5654 a b) = (c5660 a b) := tc_sym (p22990 a b)
theorem p22992 : (c5660 a b) = (c5654 a b) := tc_sym (p22991 a b)
theorem p22993 : (c3539 a b) = (c3550 a b) := tc_sym (p22988 a b)
theorem p22994 : (c3538 a b) = (c3549 a b) := tc_col a b (p22993 a b) (p11458 a b) (p11484 a b)
theorem p22995 : (c3549 a b) = (c3538 a b) := tc_sym (p22994 a b)
theorem p22996 : (c3539 a b) = (c3550 a b) := tc_sym (p22988 a b)
theorem p22997 : (c3539 a b) * TCGen.eval a b TCGen.B = (c3551 a b) := tc_cong a b (p22996 a b) (p11485 a b) rfl
theorem p22998 : (c3551 a b) * TCGen.eval a b TCGen.b = (c3539 a b) := tc_inv a b (p22997 a b)
theorem p22999 : (c5654 a b) = (c5660 a b) := tc_sym (p22992 a b)
theorem p23000 : (c5655 a b) = (c5661 a b) := tc_col a b (p22999 a b) (p22049 a b) (p22063 a b)
theorem p23001 : (c5661 a b) = (c5655 a b) := tc_sym (p23000 a b)
theorem p23002 : (c5654 a b) = (c5660 a b) := tc_sym (p22992 a b)
theorem p23003 : (c5654 a b) * TCGen.eval a b TCGen.A = (c3539 a b) := tc_cong a b (p23002 a b) (p22563 a b) rfl
theorem p23004 : (c3539 a b) * TCGen.eval a b TCGen.a = (c5654 a b) := tc_inv a b (p23003 a b)
theorem p23005 : (c3538 a b) = (c3549 a b) := tc_sym (p22995 a b)
theorem p23006 : (c3537 a b) = (c3548 a b) := tc_col a b (p23005 a b) (p11456 a b) (p11482 a b)
theorem p23007 : (c3548 a b) = (c3537 a b) := tc_sym (p23006 a b)
theorem p23008 : (c3538 a b) = (c3549 a b) := tc_sym (p22995 a b)
theorem p23009 : (c3538 a b) * TCGen.eval a b TCGen.b = (c4811 a b) := tc_cong a b (p23008 a b) (p22710 a b) rfl
theorem p23010 : (c4811 a b) * TCGen.eval a b TCGen.B = (c3538 a b) := tc_inv a b (p23009 a b)
theorem p23011 : (c3538 a b) = (c3549 a b) := tc_sym (p22995 a b)
theorem p23012 : (c3538 a b) * TCGen.eval a b TCGen.B = (c4282 a b) := tc_cong a b (p23011 a b) (p22908 a b) rfl
theorem p23013 : (c4282 a b) * TCGen.eval a b TCGen.b = (c3538 a b) := tc_inv a b (p23012 a b)
theorem p23014 : (c5655 a b) = (c5661 a b) := tc_sym (p23001 a b)
theorem p23015 : (c5655 a b) * TCGen.eval a b TCGen.B = (c5662 a b) := tc_cong a b (p23014 a b) (p22065 a b) rfl
theorem p23016 : (c5662 a b) * TCGen.eval a b TCGen.b = (c5655 a b) := tc_inv a b (p23015 a b)
theorem p23017 : (c3537 a b) = (c3548 a b) := tc_sym (p23007 a b)
theorem p23018 : (c3537 a b) * TCGen.eval a b TCGen.b = (c3547 a b) := tc_cong a b (p23017 a b) (p11480 a b) rfl
theorem p23019 : (c3547 a b) * TCGen.eval a b TCGen.B = (c3537 a b) := tc_inv a b (p23018 a b)
theorem p23020 : (c5654 a b) * TCGen.eval a b TCGen.b = (c5734 a b) := rfl
theorem p23021 : (c5734 a b) * TCGen.eval a b TCGen.B = (c5654 a b) := tc_inv a b (p23020 a b)
theorem p23022 : (c5734 a b) * TCGen.eval a b TCGen.b = (c183 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p6449 a b)) (p22548 a b)) (p22998 a b)) (p23004 a b)) (p23020 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p6420 a b)) (p408 a b)) (p483 a b)) (p481 a b)) (p479 a b)) (p477 a b)) rfl
theorem p23023 : (c183 a b) * TCGen.eval a b TCGen.B = (c5734 a b) := tc_inv a b (p23022 a b)
theorem p23024 : (c5654 a b) * TCGen.eval a b TCGen.B = (c5735 a b) := rfl
theorem p23025 : (c5735 a b) * TCGen.eval a b TCGen.b = (c5654 a b) := tc_inv a b (p23024 a b)
theorem p23026 : (c5735 a b) * TCGen.eval a b TCGen.B = (c183 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p6449 a b)) (p22551 a b)) (p11460 a b)) (p23004 a b)) (p23024 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p396 a b)) (p398 a b)) (p483 a b)) (p523 a b)) (p6617 a b)) (p477 a b)) rfl
theorem p23027 : (c183 a b) * TCGen.eval a b TCGen.b = (c5735 a b) := tc_inv a b (p23026 a b)
theorem p23028 : (c5708 a b) * TCGen.eval a b TCGen.b = (c5736 a b) := rfl
theorem p23029 : (c5736 a b) * TCGen.eval a b TCGen.B = (c5708 a b) := tc_inv a b (p23028 a b)
theorem p23030 : (c5736 a b) * TCGen.eval a b TCGen.A = (c5737 a b) := rfl
theorem p23031 : (c5737 a b) * TCGen.eval a b TCGen.a = (c5736 a b) := tc_inv a b (p23030 a b)
theorem p23032 : (c5736 a b) * TCGen.eval a b TCGen.a = (c5738 a b) := rfl
theorem p23033 : (c5738 a b) * TCGen.eval a b TCGen.A = (c5736 a b) := tc_inv a b (p23032 a b)
theorem p23034 : (c5738 a b) * TCGen.eval a b TCGen.b = (c5739 a b) := rfl
theorem p23035 : (c5739 a b) * TCGen.eval a b TCGen.B = (c5738 a b) := tc_inv a b (p23034 a b)
theorem p23036 : (c5739 a b) * TCGen.eval a b TCGen.A = (c5740 a b) := rfl
theorem p23037 : (c5740 a b) * TCGen.eval a b TCGen.a = (c5739 a b) := tc_inv a b (p23036 a b)
theorem p23038 : (c5740 a b) * TCGen.eval a b TCGen.a = (c5723 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p6449 a b)) (p22527 a b)) (p6507 a b)) (p22489 a b)) (p22488 a b)) (p22820 a b)) (p23028 a b)) (p23030 a b)) (p23031 a b)) (p23032 a b)) (p23034 a b)) (p23036 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p6449 a b)) (p22551 a b)) (p22910 a b)) rfl
theorem p23039 : (c5739 a b) = (c5723 a b) := tc_col a b rfl (p23037 a b) (p23038 a b)
theorem p23040 : (c5723 a b) = (c5739 a b) := tc_sym (p23039 a b)
theorem p23041 : (c5739 a b) = (c5723 a b) := tc_sym (p23040 a b)
theorem p23042 : (c5723 a b) = (c5739 a b) := tc_sym (p23041 a b)
theorem p23043 : (c5723 a b) * TCGen.eval a b TCGen.A = (c5740 a b) := tc_cong a b (p23042 a b) (p23036 a b) rfl
theorem p23044 : (c5740 a b) * TCGen.eval a b TCGen.a = (c5723 a b) := tc_inv a b (p23043 a b)
theorem p23045 : (c5723 a b) = (c5739 a b) := tc_sym (p23041 a b)
theorem p23046 : (c5723 a b) * TCGen.eval a b TCGen.B = (c5738 a b) := tc_cong a b (p23045 a b) (p23035 a b) rfl
theorem p23047 : (c5738 a b) * TCGen.eval a b TCGen.b = (c5723 a b) := tc_inv a b (p23046 a b)
theorem p23048 : (c5717 a b) * TCGen.eval a b TCGen.B = (c5741 a b) := rfl
theorem p23049 : (c5741 a b) * TCGen.eval a b TCGen.b = (c5717 a b) := tc_inv a b (p23048 a b)
theorem p23050 : (c5741 a b) * TCGen.eval a b TCGen.A = (c5742 a b) := rfl
theorem p23051 : (c5742 a b) * TCGen.eval a b TCGen.a = (c5741 a b) := tc_inv a b (p23050 a b)
theorem p23052 : (c5742 a b) * TCGen.eval a b TCGen.a = (c4665 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p6449 a b)) (p22527 a b)) (p6493 a b)) (p22771 a b)) (p22770 a b)) (p22867 a b)) (p23048 a b)) (p23050 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p6449 a b)) (p22548 a b)) (p22661 a b)) (p16233 a b)) (p16232 a b)) (p16110 a b)) (p16108 a b)) rfl
theorem p23053 : (c5741 a b) = (c4665 a b) := tc_col a b rfl (p23051 a b) (p23052 a b)
theorem p23054 : (c4665 a b) = (c5741 a b) := tc_sym (p23053 a b)
theorem p23055 : (c5741 a b) = (c4665 a b) := tc_sym (p23054 a b)
theorem p23056 : (c4665 a b) = (c5741 a b) := tc_sym (p23055 a b)
theorem p23057 : (c4665 a b) * TCGen.eval a b TCGen.A = (c5742 a b) := tc_cong a b (p23056 a b) (p23050 a b) rfl
theorem p23059 : (c4665 a b) = (c5741 a b) := tc_sym (p23055 a b)
theorem p23060 : (c4664 a b) = (c5717 a b) := tc_col a b (p23059 a b) (p16106 a b) (p23049 a b)
theorem p23061 : (c5717 a b) = (c4664 a b) := tc_sym (p23060 a b)
theorem p23062 : (c4664 a b) = (c5717 a b) := tc_sym (p23061 a b)
theorem p23063 : (c4664 a b) * TCGen.eval a b TCGen.a = (c5718 a b) := tc_cong a b (p23062 a b) (p22869 a b) rfl
theorem p23064 : (c5718 a b) * TCGen.eval a b TCGen.A = (c4664 a b) := tc_inv a b (p23063 a b)
theorem p23065 : (c4664 a b) = (c5717 a b) := tc_sym (p23061 a b)
theorem p23066 : (c4664 a b) * TCGen.eval a b TCGen.A = (c2053 a b) := tc_cong a b (p23065 a b) (p22868 a b) rfl
theorem p23067 : (c2053 a b) * TCGen.eval a b TCGen.a = (c4664 a b) := tc_inv a b (p23066 a b)
theorem p23068 : (c4666 a b) * TCGen.eval a b TCGen.a = (c5743 a b) := rfl
theorem p23070 : (c5743 a b) * TCGen.eval a b TCGen.b = (c5744 a b) := rfl
theorem p23071 : (c5744 a b) * TCGen.eval a b TCGen.B = (c5743 a b) := tc_inv a b (p23070 a b)
theorem p23072 : (c5744 a b) * TCGen.eval a b TCGen.A = (c5745 a b) := rfl
theorem p23073 : (c5745 a b) * TCGen.eval a b TCGen.a = (c5744 a b) := tc_inv a b (p23072 a b)
theorem p23074 : (c5745 a b) * TCGen.eval a b TCGen.b = (c5746 a b) := rfl
theorem p23075 : (c5746 a b) * TCGen.eval a b TCGen.B = (c5745 a b) := tc_inv a b (p23074 a b)
theorem p23076 : (c5746 a b) * TCGen.eval a b TCGen.a = (c1463 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p6449 a b)) (p22548 a b)) (p22661 a b)) (p16110 a b)) (p23068 a b)) (p23070 a b)) (p23072 a b)) (p23074 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p6420 a b)) (p1964 a b)) (p6535 a b)) (p19484 a b)) (p3930 a b)) (p1667 a b)) (p4376 a b)) rfl
theorem p23077 : (c1463 a b) * TCGen.eval a b TCGen.A = (c5746 a b) := tc_inv a b (p23076 a b)
theorem p23078 : (c3475 a b) * TCGen.eval a b TCGen.B = (c2039 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p6449 a b)) (p22548 a b)) (p22661 a b)) (p16111 a b)) (p13209 a b)) (p13217 a b)) (p5062 a b)) (p22800 a b)) (p11010 a b)) (p22193 a b)) (p11203 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p396 a b)) (p2831 a b)) (p20175 a b)) (p6461 a b)) rfl
theorem p23079 : (c2039 a b) * TCGen.eval a b TCGen.b = (c3475 a b) := tc_inv a b (p23078 a b)
theorem p23080 : (c5711 a b) * TCGen.eval a b TCGen.b = (c5747 a b) := rfl
theorem p23081 : (c5747 a b) * TCGen.eval a b TCGen.B = (c5711 a b) := tc_inv a b (p23080 a b)
theorem p23082 : (c5747 a b) * TCGen.eval a b TCGen.b = (c636 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p6449 a b)) (p22548 a b)) (p22998 a b)) (p11459 a b)) (p22851 a b)) (p23080 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c152 a b)) (p6420 a b)) (p408 a b)) (p399 a b)) (p1921 a b)) (p2662 a b)) (p2585 a b)) (p6411 a b)) (p1917 a b)) (p1915 a b)) rfl
theorem p23083 : (c636 a b) * TCGen.eval a b TCGen.B = (c5747 a b) := tc_inv a b (p23082 a b)
theorem p23084 : (c5326 a b) * TCGen.eval a b TCGen.a = (c5748 a b) := rfl
theorem p23086 : (c5748 a b) * TCGen.eval a b TCGen.b = (c5749 a b) := rfl
theorem p23088 : (c5749 a b) * TCGen.eval a b TCGen.a = (c5702 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c153 a b)) (p2831 a b)) (p6250 a b)) (p20305 a b)) (p20324 a b)) (p23084 a b)) (p23086 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c153 a b)) (p397 a b)) (p395 a b)) (p6495 a b)) (p6493 a b)) (p22771 a b)) rfl
theorem p23090 : (c5305 a b) * TCGen.eval a b TCGen.a = (c5750 a b) := rfl
theorem p23091 : (c5750 a b) * TCGen.eval a b TCGen.A = (c5305 a b) := tc_inv a b (p23090 a b)
theorem p23092 : (c5750 a b) * TCGen.eval a b TCGen.a = (c5751 a b) := rfl
theorem p23093 : (c5751 a b) * TCGen.eval a b TCGen.A = (c5750 a b) := tc_inv a b (p23092 a b)
theorem p23094 : (c5751 a b) * TCGen.eval a b TCGen.b = (c5752 a b) := rfl
theorem p23095 : (c5752 a b) * TCGen.eval a b TCGen.B = (c5751 a b) := tc_inv a b (p23094 a b)
theorem p23096 : (c5752 a b) * TCGen.eval a b TCGen.a = (c5740 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c153 a b)) (p2831 a b)) (p6250 a b)) (p20128 a b)) (p1919 a b)) (p20194 a b)) (p23090 a b)) (p23092 a b)) (p23094 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c153 a b)) (p397 a b)) (p395 a b)) (p6495 a b)) (p22528 a b)) (p22551 a b)) (p22910 a b)) (p23043 a b)) rfl
theorem p23097 : (c5740 a b) * TCGen.eval a b TCGen.A = (c5752 a b) := tc_inv a b (p23096 a b)
theorem p23098 : (c5327 a b) * TCGen.eval a b TCGen.a = (c2063 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c153 a b)) (p2831 a b)) (p6250 a b)) (p20305 a b)) (p20303 a b)) (p20302 a b)) (p20324 a b)) (p20326 a b)) (p20328 a b)) (p20329 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c153 a b)) (p2831 a b)) (p20175 a b)) (p6461 a b)) (p6459 a b)) (p6458 a b)) (p20180 a b)) rfl
theorem p23099 : (c2063 a b) * TCGen.eval a b TCGen.A = (c5327 a b) := tc_inv a b (p23098 a b)
theorem p23100 : (c5318 a b) * TCGen.eval a b TCGen.b = (c5753 a b) := rfl
theorem p23102 : (c5753 a b) * TCGen.eval a b TCGen.a = (c5754 a b) := rfl
theorem p23103 : (c5754 a b) * TCGen.eval a b TCGen.A = (c5753 a b) := tc_inv a b (p23102 a b)
theorem p23104 : (c5754 a b) * TCGen.eval a b TCGen.a = (c5755 a b) := rfl
theorem p23105 : (c5755 a b) * TCGen.eval a b TCGen.A = (c5754 a b) := tc_inv a b (p23104 a b)
theorem p23106 : (c5755 a b) * TCGen.eval a b TCGen.b = (c5756 a b) := rfl
theorem p23107 : (c5756 a b) * TCGen.eval a b TCGen.B = (c5755 a b) := tc_inv a b (p23106 a b)
theorem p23108 : (c5756 a b) * TCGen.eval a b TCGen.b = (c5757 a b) := rfl
theorem p23109 : (c5757 a b) * TCGen.eval a b TCGen.B = (c5756 a b) := tc_inv a b (p23108 a b)
theorem p23110 : (c5757 a b) * TCGen.eval a b TCGen.a = (c4247 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c153 a b)) (p2831 a b)) (p6250 a b)) (p20305 a b)) (p23100 a b)) (p23102 a b)) (p23104 a b)) (p23106 a b)) (p23108 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c153 a b)) (p397 a b)) (p6420 a b)) (p1750 a b)) (p14116 a b)) (p14125 a b)) (p14484 a b)) (p14592 a b)) rfl
theorem p23111 : (c4247 a b) * TCGen.eval a b TCGen.A = (c5757 a b) := tc_inv a b (p23110 a b)
theorem p23112 : (c1890 a b) * TCGen.eval a b TCGen.B = (c5758 a b) := rfl
theorem p23113 : (c5758 a b) * TCGen.eval a b TCGen.b = (c1890 a b) := tc_inv a b (p23112 a b)
theorem p23114 : (c5758 a b) * TCGen.eval a b TCGen.a = (c5759 a b) := rfl
theorem p23116 : (c5759 a b) * TCGen.eval a b TCGen.a = (c5760 a b) := rfl
theorem p23118 : (c5760 a b) * TCGen.eval a b TCGen.B = (c5761 a b) := rfl
theorem p23120 : (c5761 a b) * TCGen.eval a b TCGen.B = (c5762 a b) := rfl
theorem p23121 : (c5762 a b) * TCGen.eval a b TCGen.b = (c5761 a b) := tc_inv a b (p23120 a b)
theorem p23122 : (c5762 a b) * TCGen.eval a b TCGen.a = (c4249 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c153 a b)) (p2831 a b)) (p6250 a b)) (p17739 a b)) (p23112 a b)) (p23114 a b)) (p23116 a b)) (p23118 a b)) (p23120 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c153 a b)) (p398 a b)) (p409 a b)) (p1750 a b)) (p14116 a b)) (p22213 a b)) (p22209 a b)) (p14598 a b)) rfl
theorem p23123 : (c4249 a b) * TCGen.eval a b TCGen.A = (c5762 a b) := tc_inv a b (p23122 a b)
theorem p23124 : (c3581 a b) * TCGen.eval a b TCGen.a = (c5763 a b) := rfl
theorem p23125 : (c5763 a b) * TCGen.eval a b TCGen.A = (c3581 a b) := tc_inv a b (p23124 a b)
theorem p23126 : (c5763 a b) * TCGen.eval a b TCGen.b = (c5764 a b) := rfl
theorem p23127 : (c5764 a b) * TCGen.eval a b TCGen.B = (c5763 a b) := tc_inv a b (p23126 a b)
theorem p23128 : (c5764 a b) * TCGen.eval a b TCGen.a = (c5765 a b) := rfl
theorem p23129 : (c5765 a b) * TCGen.eval a b TCGen.A = (c5764 a b) := tc_inv a b (p23128 a b)
theorem p23130 : (c5765 a b) * TCGen.eval a b TCGen.B = (c5766 a b) := rfl
theorem p23131 : (c5766 a b) * TCGen.eval a b TCGen.b = (c5765 a b) := tc_inv a b (p23130 a b)
theorem p23132 : (c5766 a b) * TCGen.eval a b TCGen.a = (c5767 a b) := rfl
theorem p23133 : (c5767 a b) * TCGen.eval a b TCGen.A = (c5766 a b) := tc_inv a b (p23132 a b)
theorem p23134 : (c5767 a b) * TCGen.eval a b TCGen.b = (c5768 a b) := rfl
theorem p23135 : (c5768 a b) * TCGen.eval a b TCGen.B = (c5767 a b) := tc_inv a b (p23134 a b)
theorem p23136 : (c5768 a b) * TCGen.eval a b TCGen.a = (c2433 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c153 a b)) (p2831 a b)) (p19203 a b)) (p19640 a b)) (p11556 a b)) (p23124 a b)) (p23126 a b)) (p23128 a b)) (p23130 a b)) (p23132 a b)) (p23134 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c153 a b)) (p398 a b)) (p483 a b)) (p481 a b)) (p2672 a b)) (p7964 a b)) rfl
theorem p23137 : (c2433 a b) * TCGen.eval a b TCGen.A = (c5768 a b) := tc_inv a b (p23136 a b)
theorem p23138 : (c1820 a b) * TCGen.eval a b TCGen.A = (c5769 a b) := rfl
theorem p23139 : (c5769 a b) * TCGen.eval a b TCGen.a = (c1820 a b) := tc_inv a b (p23138 a b)
theorem p23140 : (c5769 a b) * TCGen.eval a b TCGen.b = (c5770 a b) := rfl
theorem p23142 : (c5770 a b) * TCGen.eval a b TCGen.a = (c5771 a b) := rfl
theorem p23144 : (c5771 a b) * TCGen.eval a b TCGen.b = (c5772 a b) := rfl
theorem p23145 : (c5772 a b) * TCGen.eval a b TCGen.B = (c5771 a b) := tc_inv a b (p23144 a b)
theorem p23146 : (c5772 a b) * TCGen.eval a b TCGen.A = (c5738 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c153 a b)) (p2831 a b)) (p19203 a b)) (p5977 a b)) (p5975 a b)) (p1452 a b)) (p5625 a b)) (p23138 a b)) (p23140 a b)) (p23142 a b)) (p23144 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c153 a b)) (p397 a b)) (p6449 a b)) (p22551 a b)) (p22910 a b)) (p23046 a b)) rfl
theorem p23147 : (c5738 a b) * TCGen.eval a b TCGen.a = (c5772 a b) := tc_inv a b (p23146 a b)
theorem p23148 : (c5726 a b) * TCGen.eval a b TCGen.b = (c2137 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c153 a b)) (p2831 a b)) (p19203 a b)) (p5978 a b)) (p22970 a b)) (p20168 a b)) (p22926 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c153 a b)) (p397 a b)) (p6420 a b)) (p408 a b)) (p483 a b)) (p481 a b)) (p479 a b)) (p6616 a b)) (p1762 a b)) (p6725 a b)) rfl
theorem p23149 : (c2137 a b) * TCGen.eval a b TCGen.B = (c5726 a b) := tc_inv a b (p23148 a b)
theorem p23150 : (c3342 a b) * TCGen.eval a b TCGen.b = (c5702 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p20417 a b)) (p20419 a b)) (p10803 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p6414 a b)) (p6495 a b)) (p6493 a b)) (p22771 a b)) rfl
theorem p23151 : (c5702 a b) * TCGen.eval a b TCGen.B = (c3342 a b) := tc_inv a b (p23150 a b)
theorem p23152 : (c1737 a b) * TCGen.eval a b TCGen.a = (c5773 a b) := rfl
theorem p23153 : (c5773 a b) * TCGen.eval a b TCGen.A = (c1737 a b) := tc_inv a b (p23152 a b)
theorem p23154 : (c5773 a b) * TCGen.eval a b TCGen.a = (c5774 a b) := rfl
theorem p23156 : (c5774 a b) * TCGen.eval a b TCGen.b = (c5740 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p20417 a b)) (p4962 a b)) (p20428 a b)) (p23152 a b)) (p23154 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p6414 a b)) (p6495 a b)) (p22528 a b)) (p22551 a b)) (p22910 a b)) (p23043 a b)) rfl
theorem p23158 : (c1745 a b) * TCGen.eval a b TCGen.b = (c5775 a b) := rfl
theorem p23159 : (c5775 a b) * TCGen.eval a b TCGen.B = (c1745 a b) := tc_inv a b (p23158 a b)
theorem p23160 : (c5775 a b) * TCGen.eval a b TCGen.a = (c3581 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p20417 a b)) (p20419 a b)) (p11425 a b)) (p5408 a b)) (p5410 a b)) (p23158 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p6414 a b)) (p393 a b)) (p11371 a b)) (p11411 a b)) (p11556 a b)) rfl
theorem p23161 : (c3581 a b) * TCGen.eval a b TCGen.A = (c5775 a b) := tc_inv a b (p23160 a b)
theorem p23162 : (c1744 a b) * TCGen.eval a b TCGen.B = (c5776 a b) := rfl
theorem p23163 : (c5776 a b) * TCGen.eval a b TCGen.b = (c1744 a b) := tc_inv a b (p23162 a b)
theorem p23164 : (c5776 a b) * TCGen.eval a b TCGen.B = (c5775 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p20417 a b)) (p4961 a b)) (p20401 a b)) (p5408 a b)) (p23162 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p401 a b)) (p390 a b)) (p11371 a b)) (p11388 a b)) (p13832 a b)) (p23161 a b)) rfl
theorem p23165 : (c5775 a b) * TCGen.eval a b TCGen.b = (c5776 a b) := tc_inv a b (p23164 a b)
theorem p23166 : (c5773 a b) * TCGen.eval a b TCGen.b = (c4742 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p20417 a b)) (p4962 a b)) (p20428 a b)) (p5394 a b)) (p5395 a b)) (p23152 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p20417 a b)) (p4961 a b)) (p4959 a b)) (p4957 a b)) (p4956 a b)) (p20411 a b)) (p20407 a b)) (p16304 a b)) (p16303 a b)) rfl
theorem p23168 : (c5696 a b) * TCGen.eval a b TCGen.a = (c5777 a b) := rfl
theorem p23170 : (c5777 a b) * TCGen.eval a b TCGen.a = (c5778 a b) := rfl
theorem p23171 : (c5778 a b) * TCGen.eval a b TCGen.A = (c5777 a b) := tc_inv a b (p23170 a b)
theorem p23176 : (c5651 a b) * TCGen.eval a b TCGen.B = (c5780 a b) := rfl
theorem p23178 : (c5780 a b) * TCGen.eval a b TCGen.A = (c5781 a b) := rfl
theorem p23179 : (c5781 a b) * TCGen.eval a b TCGen.a = (c5780 a b) := tc_inv a b (p23178 a b)
theorem p23180 : (c5780 a b) * TCGen.eval a b TCGen.a = (c5782 a b) := rfl
theorem p23182 : (c5782 a b) * TCGen.eval a b TCGen.B = (c5722 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p20417 a b)) (p4962 a b)) (p11434 a b)) (p11432 a b)) (p11431 a b)) (p22039 a b)) (p23176 a b)) (p23178 a b)) (p23179 a b)) (p23180 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p20417 a b)) (p20419 a b)) (p22880 a b)) (p22878 a b)) (p22877 a b)) rfl
theorem p23183 : (c5722 a b) * TCGen.eval a b TCGen.b = (c5782 a b) := tc_inv a b (p23182 a b)
theorem p23184 : (c5692 a b) * TCGen.eval a b TCGen.a = (c5783 a b) := rfl
theorem p23186 : (c5783 a b) * TCGen.eval a b TCGen.a = (c5784 a b) := rfl
theorem p23188 : (c5784 a b) * TCGen.eval a b TCGen.B = (c5785 a b) := rfl
theorem p23190 : (c5785 a b) * TCGen.eval a b TCGen.B = (c4733 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p20417 a b)) (p4962 a b)) (p11434 a b)) (p22599 a b)) (p23184 a b)) (p23186 a b)) (p23188 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p401 a b)) (p390 a b)) (p11371 a b)) (p3637 a b)) (p11442 a b)) (p22690 a b)) (p16278 a b)) (p16275 a b)) rfl
theorem p23191 : (c4733 a b) * TCGen.eval a b TCGen.b = (c5785 a b) := tc_inv a b (p23190 a b)
theorem p23192 : (c5782 a b) * TCGen.eval a b TCGen.a = (c5786 a b) := rfl
theorem p23193 : (c5786 a b) * TCGen.eval a b TCGen.A = (c5782 a b) := tc_inv a b (p23192 a b)
theorem p23194 : (c5786 a b) * TCGen.eval a b TCGen.b = (c5787 a b) := rfl
theorem p23195 : (c5787 a b) * TCGen.eval a b TCGen.B = (c5786 a b) := tc_inv a b (p23194 a b)
theorem p23196 : (c5787 a b) * TCGen.eval a b TCGen.A = (c5788 a b) := rfl
theorem p23197 : (c5788 a b) * TCGen.eval a b TCGen.a = (c5787 a b) := tc_inv a b (p23196 a b)
theorem p23198 : (c5788 a b) * TCGen.eval a b TCGen.b = (c4300 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p20417 a b)) (p20419 a b)) (p22880 a b)) (p23183 a b)) (p23192 a b)) (p23194 a b)) (p23196 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p6414 a b)) (p394 a b)) (p6420 a b)) (p1750 a b)) (p6430 a b)) (p14178 a b)) (p14186 a b)) (p14726 a b)) rfl
theorem p23199 : (c4300 a b) * TCGen.eval a b TCGen.B = (c5788 a b) := tc_inv a b (p23198 a b)
theorem p23200 : (c5722 a b) * TCGen.eval a b TCGen.B = (c5789 a b) := rfl
theorem p23201 : (c5789 a b) * TCGen.eval a b TCGen.b = (c5722 a b) := tc_inv a b (p23200 a b)
theorem p23202 : (c5789 a b) * TCGen.eval a b TCGen.a = (c5790 a b) := rfl
theorem p23204 : (c5790 a b) * TCGen.eval a b TCGen.b = (c5791 a b) := rfl
theorem p23206 : (c5791 a b) * TCGen.eval a b TCGen.A = (c5792 a b) := rfl
theorem p23208 : (c5792 a b) * TCGen.eval a b TCGen.B = (c5793 a b) := rfl
theorem p23210 : (c5793 a b) * TCGen.eval a b TCGen.a = (c5794 a b) := rfl
theorem p23212 : (c5794 a b) * TCGen.eval a b TCGen.b = (c3752 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p20417 a b)) (p20419 a b)) (p22880 a b)) (p23200 a b)) (p23202 a b)) (p23204 a b)) (p23206 a b)) (p23208 a b)) (p23210 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p401 a b)) (p191 a b)) (p388 a b)) (p11351 a b)) (p11798 a b)) (p12402 a b)) rfl
theorem p23214 : (c3343 a b) * TCGen.eval a b TCGen.B = (c5701 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p20417 a b)) (p4961 a b)) (p20401 a b)) (p11426 a b)) (p10803 a b)) (p10805 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c154 a b)) (p401 a b)) (p390 a b)) (p392 a b)) (p6495 a b)) (p6507 a b)) (p7216 a b)) (p6490 a b)) (p22771 a b)) (p22769 a b)) rfl
theorem p23215 : (c5701 a b) * TCGen.eval a b TCGen.b = (c3343 a b) := tc_inv a b (p23214 a b)
theorem p23216 : (c3342 a b) * TCGen.eval a b TCGen.a = (c5795 a b) := rfl
theorem p23217 : (c5795 a b) * TCGen.eval a b TCGen.A = (c3342 a b) := tc_inv a b (p23216 a b)
theorem p23219 : (c715 a b) * TCGen.eval a b TCGen.a = (c5796 a b) := rfl
theorem p23220 : (c5796 a b) * TCGen.eval a b TCGen.A = (c715 a b) := tc_inv a b (p23219 a b)
theorem p23221 : (c5796 a b) * TCGen.eval a b TCGen.B = (c5797 a b) := rfl
theorem p23222 : (c5797 a b) * TCGen.eval a b TCGen.b = (c5796 a b) := tc_inv a b (p23221 a b)
theorem p23223 : (c5797 a b) * TCGen.eval a b TCGen.a = (c5672 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p1964 a b)) (p6247 a b)) (p14125 a b)) (p2126 a b)) (p23219 a b)) (p23221 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p6419 a b)) (p395 a b)) (p6495 a b)) (p6507 a b)) (p22489 a b)) rfl
theorem p23224 : (c5672 a b) * TCGen.eval a b TCGen.A = (c5797 a b) := tc_inv a b (p23223 a b)
theorem p23225 : (c4080 a b) * TCGen.eval a b TCGen.a = (c5798 a b) := rfl
theorem p23226 : (c5798 a b) * TCGen.eval a b TCGen.A = (c4080 a b) := tc_inv a b (p23225 a b)
theorem p23227 : (c5798 a b) * TCGen.eval a b TCGen.b = (c5308 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p1964 a b)) (p6160 a b)) (p22955 a b)) (p23225 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p408 a b)) (p399 a b)) (p1921 a b)) (p2662 a b)) (p2585 a b)) (p3018 a b)) (p20284 a b)) rfl
theorem p23228 : (c5308 a b) * TCGen.eval a b TCGen.B = (c5798 a b) := tc_inv a b (p23227 a b)
theorem p23229 : (c5798 a b) * TCGen.eval a b TCGen.B = (c1011 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p1964 a b)) (p6535 a b)) (p22838 a b)) (p23225 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p6419 a b)) (p396 a b)) (p1921 a b)) (p1919 a b)) (p6410 a b)) (p3018 a b)) (p3016 a b)) rfl
theorem p23230 : (c1011 a b) * TCGen.eval a b TCGen.b = (c5798 a b) := tc_inv a b (p23229 a b)
theorem p23231 : (c4320 a b) * TCGen.eval a b TCGen.B = (c4796 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p1964 a b)) (p6247 a b)) (p14115 a b)) (p6430 a b)) (p14178 a b)) (p14789 a b)) (p14791 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p6419 a b)) (p395 a b)) (p6495 a b)) (p22528 a b)) (p22548 a b)) (p22661 a b)) (p16233 a b)) (p16465 a b)) rfl
theorem p23233 : (c4237 a b) * TCGen.eval a b TCGen.a = (c5799 a b) := rfl
theorem p23234 : (c5799 a b) * TCGen.eval a b TCGen.A = (c4237 a b) := tc_inv a b (p23233 a b)
theorem p23235 : (c5799 a b) * TCGen.eval a b TCGen.a = (c5800 a b) := rfl
theorem p23236 : (c5800 a b) * TCGen.eval a b TCGen.A = (c5799 a b) := tc_inv a b (p23235 a b)
theorem p23237 : (c5800 a b) * TCGen.eval a b TCGen.b = (c5801 a b) := rfl
theorem p23239 : (c5801 a b) * TCGen.eval a b TCGen.b = (c5802 a b) := rfl
theorem p23240 : (c5802 a b) * TCGen.eval a b TCGen.B = (c5801 a b) := tc_inv a b (p23239 a b)
theorem p23241 : (c5802 a b) * TCGen.eval a b TCGen.a = (c5803 a b) := rfl
theorem p23242 : (c5803 a b) * TCGen.eval a b TCGen.A = (c5802 a b) := tc_inv a b (p23241 a b)
theorem p23243 : (c5803 a b) * TCGen.eval a b TCGen.a = (c5758 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p1964 a b)) (p6247 a b)) (p22213 a b)) (p22209 a b)) (p23233 a b)) (p23235 a b)) (p23237 a b)) (p23239 a b)) (p23241 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p408 a b)) (p399 a b)) (p1921 a b)) (p20129 a b)) (p17739 a b)) (p23112 a b)) rfl
theorem p23244 : (c5758 a b) * TCGen.eval a b TCGen.A = (c5803 a b) := tc_inv a b (p23243 a b)
theorem p23245 : (c714 a b) * TCGen.eval a b TCGen.a = (c1987 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p1964 a b)) (p6247 a b)) (p14125 a b)) (p14213 a b)) (p14212 a b)) (p2126 a b)) (p2124 a b)) (p2122 a b)) (p2121 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p1964 a b)) (p6160 a b)) (p6162 a b)) (p14161 a b)) (p14162 a b)) (p6164 a b)) rfl
theorem p23246 : (c1987 a b) * TCGen.eval a b TCGen.A = (c714 a b) := tc_inv a b (p23245 a b)
theorem p23247 : (c4238 a b) * TCGen.eval a b TCGen.a = (c5804 a b) := rfl
theorem p23249 : (c5804 a b) * TCGen.eval a b TCGen.a = (c5805 a b) := rfl
theorem p23251 : (c5805 a b) * TCGen.eval a b TCGen.B = (c5806 a b) := rfl
theorem p23253 : (c5806 a b) * TCGen.eval a b TCGen.B = (c5807 a b) := rfl
theorem p23254 : (c5807 a b) * TCGen.eval a b TCGen.b = (c5806 a b) := tc_inv a b (p23253 a b)
theorem p23255 : (c5807 a b) * TCGen.eval a b TCGen.a = (c5808 a b) := rfl
theorem p23256 : (c5808 a b) * TCGen.eval a b TCGen.A = (c5807 a b) := tc_inv a b (p23255 a b)
theorem p23257 : (c5808 a b) * TCGen.eval a b TCGen.a = (c5753 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p1964 a b)) (p6247 a b)) (p14125 a b)) (p14484 a b)) (p23247 a b)) (p23249 a b)) (p23251 a b)) (p23253 a b)) (p23255 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p6419 a b)) (p396 a b)) (p1921 a b)) (p20129 a b)) (p20305 a b)) (p23100 a b)) rfl
theorem p23258 : (c5753 a b) * TCGen.eval a b TCGen.A = (c5808 a b) := tc_inv a b (p23257 a b)
theorem p23259 : (c2043 a b) * TCGen.eval a b TCGen.B = (c5809 a b) := rfl
theorem p23260 : (c5809 a b) * TCGen.eval a b TCGen.b = (c2043 a b) := tc_inv a b (p23259 a b)
theorem p23261 : (c5809 a b) * TCGen.eval a b TCGen.a = (c5810 a b) := rfl
theorem p23262 : (c5810 a b) * TCGen.eval a b TCGen.A = (c5809 a b) := tc_inv a b (p23261 a b)
theorem p23263 : (c5810 a b) * TCGen.eval a b TCGen.b = (c5811 a b) := rfl
theorem p23264 : (c5811 a b) * TCGen.eval a b TCGen.B = (c5810 a b) := tc_inv a b (p23263 a b)
theorem p23265 : (c5811 a b) * TCGen.eval a b TCGen.a = (c5812 a b) := rfl
theorem p23266 : (c5812 a b) * TCGen.eval a b TCGen.A = (c5811 a b) := tc_inv a b (p23265 a b)
theorem p23267 : (c5812 a b) * TCGen.eval a b TCGen.B = (c4054 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p1964 a b)) (p6160 a b)) (p11973 a b)) (p23259 a b)) (p23261 a b)) (p23263 a b)) (p23265 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p6419 a b)) (p395 a b)) (p393 a b)) (p11371 a b)) (p11388 a b)) (p11386 a b)) (p13824 a b)) (p13811 a b)) rfl
theorem p23268 : (c4054 a b) * TCGen.eval a b TCGen.b = (c5812 a b) := tc_inv a b (p23267 a b)
theorem p23269 : (c1986 a b) * TCGen.eval a b TCGen.B = (c5813 a b) := rfl
theorem p23270 : (c5813 a b) * TCGen.eval a b TCGen.b = (c1986 a b) := tc_inv a b (p23269 a b)
theorem p23271 : (c5813 a b) * TCGen.eval a b TCGen.a = (c5814 a b) := rfl
theorem p23272 : (c5814 a b) * TCGen.eval a b TCGen.A = (c5813 a b) := tc_inv a b (p23271 a b)
theorem p23273 : (c5814 a b) * TCGen.eval a b TCGen.b = (c5815 a b) := rfl
theorem p23274 : (c5815 a b) * TCGen.eval a b TCGen.B = (c5814 a b) := tc_inv a b (p23273 a b)
theorem p23275 : (c5815 a b) * TCGen.eval a b TCGen.A = (c5816 a b) := rfl
theorem p23276 : (c5816 a b) * TCGen.eval a b TCGen.a = (c5815 a b) := tc_inv a b (p23275 a b)
theorem p23277 : (c5816 a b) * TCGen.eval a b TCGen.B = (c5817 a b) := rfl
theorem p23278 : (c5817 a b) * TCGen.eval a b TCGen.b = (c5816 a b) := tc_inv a b (p23277 a b)
theorem p23279 : (c5817 a b) * TCGen.eval a b TCGen.a = (c5818 a b) := rfl
theorem p23280 : (c5818 a b) * TCGen.eval a b TCGen.A = (c5817 a b) := tc_inv a b (p23279 a b)
theorem p23281 : (c5818 a b) * TCGen.eval a b TCGen.b = (c5819 a b) := rfl
theorem p23282 : (c5819 a b) * TCGen.eval a b TCGen.B = (c5818 a b) := tc_inv a b (p23281 a b)
theorem p23283 : (c5819 a b) * TCGen.eval a b TCGen.A = (c5820 a b) := rfl
theorem p23284 : (c5820 a b) * TCGen.eval a b TCGen.a = (c5819 a b) := tc_inv a b (p23283 a b)
theorem p23285 : (c5820 a b) * TCGen.eval a b TCGen.B = (c5723 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p1964 a b)) (p6160 a b)) (p6162 a b)) (p23269 a b)) (p23271 a b)) (p23273 a b)) (p23275 a b)) (p23277 a b)) (p23279 a b)) (p23281 a b)) (p23283 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p6419 a b)) (p6449 a b)) (p22551 a b)) (p22910 a b)) rfl
theorem p23286 : (c5723 a b) * TCGen.eval a b TCGen.b = (c5820 a b) := tc_inv a b (p23285 a b)
theorem p23287 : (c5809 a b) * TCGen.eval a b TCGen.B = (c2433 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p1964 a b)) (p6535 a b)) (p22838 a b)) (p22954 a b)) (p11973 a b)) (p23259 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c157 a b)) (p6419 a b)) (p396 a b)) (p398 a b)) (p483 a b)) (p523 a b)) (p6617 a b)) (p478 a b)) (p2672 a b)) (p7964 a b)) rfl
theorem p23288 : (c2433 a b) * TCGen.eval a b TCGen.b = (c5809 a b) := tc_inv a b (p23287 a b)
theorem p23289 : (c379 a b) * TCGen.eval a b TCGen.a = (c213 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c162 a b)) (p2656 a b)) (p34 a b)) (p337 a b)) (p974 a b)) (p3061 a b)) (p3063 a b)) (p13647 a b)) (p978 a b)) (p980 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c162 a b)) (p2659 a b)) (p2750 a b)) (p2747 a b)) (p11963 a b)) (p555 a b)) (p553 a b)) rfl
theorem p23290 : (c213 a b) * TCGen.eval a b TCGen.A = (c379 a b) := tc_inv a b (p23289 a b)
theorem p23291 : (c842 a b) * TCGen.eval a b TCGen.a = (c825 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c162 a b)) (p2656 a b)) (p34 a b)) (p337 a b)) (p2841 a b)) (p3071 a b)) (p7754 a b)) (p2836 a b)) (p7770 a b)) (p2474 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c162 a b)) (p3042 a b)) (p7792 a b)) (p3094 a b)) (p3092 a b)) (p7782 a b)) (p2434 a b)) rfl
theorem p23292 : (c825 a b) * TCGen.eval a b TCGen.A = (c842 a b) := tc_inv a b (p23291 a b)
theorem p23293 : (c893 a b) * TCGen.eval a b TCGen.a = (c642 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c169 a b)) (p1745 a b)) (p22 a b)) (p342 a b)) (p2196 a b)) (p2198 a b)) (p2200 a b)) (p12066 a b)) (p2412 a b)) (p2604 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c169 a b)) (p1885 a b)) (p1883 a b)) (p1880 a b)) (p13764 a b)) (p1924 a b)) (p1926 a b)) rfl
theorem p23294 : (c642 a b) * TCGen.eval a b TCGen.A = (c893 a b) := tc_inv a b (p23293 a b)
theorem p23295 : (c2872 a b) * TCGen.eval a b TCGen.a = (c5821 a b) := rfl
theorem p23297 : (c5821 a b) * TCGen.eval a b TCGen.B = (c5822 a b) := rfl
theorem p23299 : (c5822 a b) * TCGen.eval a b TCGen.a = (c5823 a b) := rfl
theorem p23301 : (c5823 a b) * TCGen.eval a b TCGen.b = (c5824 a b) := rfl
theorem p23302 : (c5824 a b) * TCGen.eval a b TCGen.B = (c5823 a b) := tc_inv a b (p23301 a b)
theorem p23303 : (c5824 a b) * TCGen.eval a b TCGen.a = (c5825 a b) := rfl
theorem p23304 : (c5825 a b) * TCGen.eval a b TCGen.A = (c5824 a b) := tc_inv a b (p23303 a b)
theorem p23305 : (c5825 a b) * TCGen.eval a b TCGen.B = (c2270 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c169 a b)) (p1745 a b)) (p1778 a b)) (p1810 a b)) (p1818 a b)) (p3940 a b)) (p19576 a b)) (p23295 a b)) (p23297 a b)) (p23299 a b)) (p23301 a b)) (p23303 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c169 a b)) (p1885 a b)) (p1883 a b)) (p21279 a b)) (p21313 a b)) rfl
theorem p23306 : (c2270 a b) * TCGen.eval a b TCGen.b = (c5825 a b) := tc_inv a b (p23305 a b)
theorem p23307 : (c797 a b) * TCGen.eval a b TCGen.b = (c5826 a b) := rfl
theorem p23308 : (c5826 a b) * TCGen.eval a b TCGen.B = (c797 a b) := tc_inv a b (p23307 a b)
theorem p23309 : (c5826 a b) * TCGen.eval a b TCGen.A = (c5827 a b) := rfl
theorem p23311 : (c5827 a b) * TCGen.eval a b TCGen.b = (c5828 a b) := rfl
theorem p23312 : (c5828 a b) * TCGen.eval a b TCGen.B = (c5827 a b) := tc_inv a b (p23311 a b)
theorem p23313 : (c5828 a b) * TCGen.eval a b TCGen.a = (c5829 a b) := rfl
theorem p23314 : (c5829 a b) * TCGen.eval a b TCGen.A = (c5828 a b) := tc_inv a b (p23313 a b)
theorem p23315 : (c5829 a b) * TCGen.eval a b TCGen.b = (c5830 a b) := rfl
theorem p23316 : (c5830 a b) * TCGen.eval a b TCGen.B = (c5829 a b) := tc_inv a b (p23315 a b)
theorem p23317 : (c5830 a b) * TCGen.eval a b TCGen.A = (c5831 a b) := rfl
theorem p23318 : (c5831 a b) * TCGen.eval a b TCGen.a = (c5830 a b) := tc_inv a b (p23317 a b)
theorem p23319 : (c5831 a b) * TCGen.eval a b TCGen.b = (c825 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c169 a b)) (p1745 a b)) (p1778 a b)) (p1768 a b)) (p2020 a b)) (p2339 a b)) (p23307 a b)) (p23309 a b)) (p23311 a b)) (p23313 a b)) (p23315 a b)) (p23317 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c169 a b)) (p1934 a b)) (p1936 a b)) (p2432 a b)) (p2434 a b)) rfl
theorem p23320 : (c825 a b) * TCGen.eval a b TCGen.B = (c5831 a b) := tc_inv a b (p23319 a b)
theorem p23321 : (c3350 a b) * TCGen.eval a b TCGen.b = (c640 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c169 a b)) (p1745 a b)) (p1778 a b)) (p1768 a b)) (p1436 a b)) (p19700 a b)) (p12866 a b)) (p12864 a b)) (p6765 a b)) (p1949 a b)) (p19085 a b)) (p3874 a b)) (p10826 a b)) (p10824 a b)) (path_step a b (path_step a b (path_nil a b (c169 a b)) (p1885 a b)) (p1922 a b)) rfl
theorem p23322 : (c3350 a b) = (c5483 a b) := tc_col_i a b (p23321 a b) (p21300 a b) rfl
theorem p23323 : (c5483 a b) = (c3350 a b) := tc_sym (p23322 a b)
theorem p23324 : (c3350 a b) = (c5483 a b) := tc_sym (p23323 a b)
theorem p23325 : (c3350 a b) * TCGen.eval a b TCGen.a = (c5484 a b) := tc_cong a b (p23324 a b) (p21302 a b) rfl
theorem p23326 : (c5484 a b) * TCGen.eval a b TCGen.A = (c3350 a b) := tc_inv a b (p23325 a b)
theorem p23327 : (c3350 a b) = (c5483 a b) := tc_sym (p23323 a b)
theorem p23328 : (c3350 a b) * TCGen.eval a b TCGen.b = (c640 a b) := tc_cong a b (p23327 a b) (p21301 a b) rfl
theorem p23329 : (c640 a b) * TCGen.eval a b TCGen.B = (c3350 a b) := tc_inv a b (p23328 a b)
theorem p23330 : (c3350 a b) = (c5483 a b) := tc_sym (p23323 a b)
theorem p23331 : (c3349 a b) = (c5485 a b) := tc_col a b (p23330 a b) (p10822 a b) (p21428 a b)
theorem p23332 : (c5485 a b) = (c3349 a b) := tc_sym (p23331 a b)
theorem p23333 : (c3349 a b) = (c5485 a b) := tc_sym (p23332 a b)
theorem p23334 : (c3349 a b) * TCGen.eval a b TCGen.B = (c5486 a b) := tc_cong a b (p23333 a b) (p21430 a b) rfl
theorem p23335 : (c5486 a b) * TCGen.eval a b TCGen.b = (c3349 a b) := tc_inv a b (p23334 a b)
theorem p23336 : (c1715 a b) * TCGen.eval a b TCGen.a = (c2699 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c173 a b)) (p448 a b)) (p5304 a b)) (p5144 a b)) (p5330 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c173 a b)) (p5307 a b)) (p8807 a b)) (p8972 a b)) rfl
theorem p23337 : (c2699 a b) * TCGen.eval a b TCGen.A = (c1715 a b) := tc_inv a b (p23336 a b)
theorem p23338 : (c1685 a b) * TCGen.eval a b TCGen.B = (c5832 a b) := rfl
theorem p23339 : (c5832 a b) * TCGen.eval a b TCGen.b = (c1685 a b) := tc_inv a b (p23338 a b)
theorem p23340 : (c5832 a b) * TCGen.eval a b TCGen.a = (c5833 a b) := rfl
theorem p23341 : (c5833 a b) * TCGen.eval a b TCGen.A = (c5832 a b) := tc_inv a b (p23340 a b)
theorem p23342 : (c5833 a b) * TCGen.eval a b TCGen.a = (c2722 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c173 a b)) (p448 a b)) (p846 a b)) (p1933 a b)) (p5162 a b)) (p5214 a b)) (p23338 a b)) (p23340 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c173 a b)) (p5307 a b)) (p8807 a b)) (p9018 a b)) (p9036 a b)) rfl
theorem p23343 : (c2722 a b) * TCGen.eval a b TCGen.A = (c5833 a b) := tc_inv a b (p23342 a b)
theorem p23344 : (c1640 a b) * TCGen.eval a b TCGen.a = (c5834 a b) := rfl
theorem p23345 : (c5834 a b) * TCGen.eval a b TCGen.A = (c1640 a b) := tc_inv a b (p23344 a b)
theorem p23346 : (c5834 a b) * TCGen.eval a b TCGen.B = (c5835 a b) := rfl
theorem p23348 : (c5835 a b) * TCGen.eval a b TCGen.a = (c5836 a b) := rfl
theorem p23350 : (c5836 a b) * TCGen.eval a b TCGen.a = (c5837 a b) := rfl
theorem p23351 : (c5837 a b) * TCGen.eval a b TCGen.A = (c5836 a b) := tc_inv a b (p23350 a b)
theorem p23352 : (c5837 a b) * TCGen.eval a b TCGen.a = (c5838 a b) := rfl
theorem p23353 : (c5838 a b) * TCGen.eval a b TCGen.A = (c5837 a b) := tc_inv a b (p23352 a b)
theorem p23354 : (c5838 a b) * TCGen.eval a b TCGen.B = (c5839 a b) := rfl
theorem p23355 : (c5839 a b) * TCGen.eval a b TCGen.b = (c5838 a b) := tc_inv a b (p23354 a b)
theorem p23356 : (c5839 a b) * TCGen.eval a b TCGen.a = (c2715 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c173 a b)) (p448 a b)) (p846 a b)) (p8782 a b)) (p8784 a b)) (p5067 a b)) (p5069 a b)) (p23344 a b)) (p23346 a b)) (p23348 a b)) (p23350 a b)) (p23352 a b)) (p23354 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c173 a b)) (p5307 a b)) (p8807 a b)) (p9018 a b)) rfl
theorem p23357 : (c2715 a b) * TCGen.eval a b TCGen.A = (c5839 a b) := tc_inv a b (p23356 a b)
theorem p23358 : (c2791 a b) * TCGen.eval a b TCGen.b = (c5840 a b) := rfl
theorem p23359 : (c5840 a b) * TCGen.eval a b TCGen.B = (c2791 a b) := tc_inv a b (p23358 a b)
theorem p23360 : (c5840 a b) * TCGen.eval a b TCGen.A = (c5841 a b) := rfl
theorem p23361 : (c5841 a b) * TCGen.eval a b TCGen.a = (c5840 a b) := tc_inv a b (p23360 a b)
theorem p23362 : (c5840 a b) * TCGen.eval a b TCGen.a = (c1203 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c173 a b)) (p448 a b)) (p846 a b)) (p5426 a b)) (p8923 a b)) (p8922 a b)) (p9218 a b)) (p23358 a b)) (p23360 a b)) (p23361 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c173 a b)) (p448 a b)) (p5304 a b)) (p5313 a b)) (p12928 a b)) (p12927 a b)) (p3619 a b)) rfl
theorem p23363 : (c1203 a b) * TCGen.eval a b TCGen.A = (c5840 a b) := tc_inv a b (p23362 a b)
theorem p23364 : (c1753 a b) * TCGen.eval a b TCGen.a = (c4288 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c173 a b)) (p448 a b)) (p846 a b)) (p5426 a b)) (p5428 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c173 a b)) (p445 a b)) (p766 a b)) (p1005 a b)) (p8848 a b)) (p18384 a b)) (p8341 a b)) (p8339 a b)) (p12446 a b)) (p12442 a b)) (p12647 a b)) (p19726 a b)) rfl
theorem p23365 : (c4288 a b) * TCGen.eval a b TCGen.A = (c1753 a b) := tc_inv a b (p23364 a b)
theorem p23366 : (c1762 a b) * TCGen.eval a b TCGen.a = (c5842 a b) := rfl
theorem p23368 : (c5842 a b) * TCGen.eval a b TCGen.a = (c5843 a b) := rfl
theorem p23370 : (c5843 a b) * TCGen.eval a b TCGen.B = (c5844 a b) := rfl
theorem p23372 : (c5844 a b) * TCGen.eval a b TCGen.B = (c5845 a b) := rfl
theorem p23374 : (c5845 a b) * TCGen.eval a b TCGen.a = (c5846 a b) := rfl
theorem p23376 : (c5846 a b) * TCGen.eval a b TCGen.a = (c4606 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c173 a b)) (p448 a b)) (p846 a b)) (p1933 a b)) (p5451 a b)) (p23366 a b)) (p23368 a b)) (p23370 a b)) (p23372 a b)) (p23374 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c173 a b)) (p5307 a b)) (p835 a b)) (p1005 a b)) (p8848 a b)) (p20020 a b)) (p15743 a b)) rfl
theorem p23378 : (c1712 a b) * TCGen.eval a b TCGen.b = (c5847 a b) := rfl
theorem p23379 : (c5847 a b) * TCGen.eval a b TCGen.B = (c1712 a b) := tc_inv a b (p23378 a b)
theorem p23380 : (c5847 a b) * TCGen.eval a b TCGen.a = (c5848 a b) := rfl
theorem p23381 : (c5848 a b) * TCGen.eval a b TCGen.A = (c5847 a b) := tc_inv a b (p23380 a b)
theorem p23382 : (c5848 a b) * TCGen.eval a b TCGen.b = (c2694 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c173 a b)) (p448 a b)) (p463 a b)) (p845 a b)) (p843 a b)) (p5144 a b)) (p5320 a b)) (p5322 a b)) (p23378 a b)) (p23380 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c173 a b)) (p445 a b)) (p766 a b)) (p834 a b)) (p8807 a b)) (p8962 a b)) (p8960 a b)) rfl
theorem p23383 : (c2694 a b) * TCGen.eval a b TCGen.B = (c5848 a b) := tc_inv a b (p23382 a b)
theorem p23384 : (c2699 a b) * TCGen.eval a b TCGen.a = (c5849 a b) := rfl
theorem p23387 : (c2752 a b) * TCGen.eval a b TCGen.b = (c1638 a b) := tc_ded a b [TCGen.b, TCGen.b] [TCGen.B] [TCGen.b] TCGen.b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p2597 a b)) (p9108 a b)) (path_step a b (path_nil a b (c174 a b)) (p8784 a b)) rfl
theorem p23388 : (c2752 a b) = (c2744 a b) := tc_col_i a b (p23387 a b) (p9088 a b) rfl
theorem p23389 : (c2744 a b) = (c2752 a b) := tc_sym (p23388 a b)
theorem p23390 : (c2752 a b) = (c2744 a b) := tc_sym (p23389 a b)
theorem p23391 : (c2744 a b) = (c2752 a b) := tc_sym (p23390 a b)
theorem p23392 : (c2743 a b) = (c891 a b) := tc_col a b (p23391 a b) (p9086 a b) (p9109 a b)
theorem p23393 : (c891 a b) = (c2743 a b) := tc_sym (p23392 a b)
theorem p23394 : (c2743 a b) = (c891 a b) := tc_sym (p23393 a b)
theorem p23395 : (c891 a b) = (c2743 a b) := tc_sym (p23394 a b)
theorem p23396 : (c2587 a b) = (c2742 a b) := tc_col a b (p23395 a b) (p8868 a b) (p9084 a b)
theorem p23397 : (c2742 a b) = (c2587 a b) := tc_sym (p23396 a b)
theorem p23398 : (c891 a b) = (c2743 a b) := tc_sym (p23394 a b)
theorem p23399 : (c891 a b) * TCGen.eval a b TCGen.b = (c2744 a b) := tc_cong a b (p23398 a b) (p9085 a b) rfl
theorem p23400 : (c2744 a b) * TCGen.eval a b TCGen.B = (c891 a b) := tc_inv a b (p23399 a b)
theorem p23401 : (c2587 a b) = (c2742 a b) := tc_sym (p23397 a b)
theorem p23402 : (c2750 a b) = (c2741 a b) := tc_col a b (p23401 a b) (p9102 a b) (p9082 a b)
theorem p23403 : (c2741 a b) = (c2750 a b) := tc_sym (p23402 a b)
theorem p23404 : (c2750 a b) = (c2741 a b) := tc_sym (p23403 a b)
theorem p23405 : (c2741 a b) = (c2750 a b) := tc_sym (p23404 a b)
theorem p23406 : (c2741 a b) * TCGen.eval a b TCGen.b = (c2587 a b) := tc_cong a b (p23405 a b) (p9103 a b) rfl
theorem p23407 : (c2587 a b) * TCGen.eval a b TCGen.B = (c2741 a b) := tc_inv a b (p23406 a b)
theorem p23408 : (c3183 a b) * TCGen.eval a b TCGen.b = (c2729 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p447 a b)) (p5307 a b)) (p5610 a b)) (p8810 a b)) (p10359 a b)) (path_step a b (path_step a b (path_nil a b (c174 a b)) (p8784 a b)) (p9052 a b)) rfl
theorem p23409 : (c2729 a b) * TCGen.eval a b TCGen.B = (c3183 a b) := tc_inv a b (p23408 a b)
theorem p23410 : (c1671 a b) * TCGen.eval a b TCGen.a = (c5850 a b) := rfl
theorem p23411 : (c5850 a b) * TCGen.eval a b TCGen.A = (c1671 a b) := tc_inv a b (p23410 a b)
theorem p23412 : (c5850 a b) * TCGen.eval a b TCGen.a = (c5851 a b) := rfl
theorem p23413 : (c5851 a b) * TCGen.eval a b TCGen.A = (c5850 a b) := tc_inv a b (p23412 a b)
theorem p23414 : (c5851 a b) * TCGen.eval a b TCGen.B = (c2586 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p447 a b)) (p448 a b)) (p5304 a b)) (p5144 a b)) (p5146 a b)) (p5318 a b)) (p23410 a b)) (p23412 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p2597 a b)) (p8868 a b)) (p8455 a b)) rfl
theorem p23415 : (c2586 a b) * TCGen.eval a b TCGen.b = (c5851 a b) := tc_inv a b (p23414 a b)
theorem p23416 : (c2686 a b) * TCGen.eval a b TCGen.a = (c5852 a b) := rfl
theorem p23417 : (c5852 a b) * TCGen.eval a b TCGen.A = (c2686 a b) := tc_inv a b (p23416 a b)
theorem p23418 : (c5852 a b) * TCGen.eval a b TCGen.b = (c5853 a b) := rfl
theorem p23420 : (c5853 a b) * TCGen.eval a b TCGen.b = (c5854 a b) := rfl
theorem p23421 : (c5854 a b) * TCGen.eval a b TCGen.B = (c5853 a b) := tc_inv a b (p23420 a b)
theorem p23422 : (c5854 a b) * TCGen.eval a b TCGen.a = (c2744 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p447 a b)) (p5307 a b)) (p835 a b)) (p768 a b)) (p770 a b)) (p8905 a b)) (p23416 a b)) (p23418 a b)) (p23420 a b)) (path_step a b (path_step a b (path_nil a b (c174 a b)) (p8784 a b)) (p9088 a b)) rfl
theorem p23423 : (c2744 a b) * TCGen.eval a b TCGen.A = (c5854 a b) := tc_inv a b (p23422 a b)
theorem p23424 : (c5852 a b) * TCGen.eval a b TCGen.B = (c5855 a b) := rfl
theorem p23426 : (c5855 a b) * TCGen.eval a b TCGen.B = (c5854 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p447 a b)) (p445 a b)) (p766 a b)) (p768 a b)) (p8795 a b)) (p8908 a b)) (p23416 a b)) (p23424 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p2597 a b)) (p23399 a b)) (p23423 a b)) rfl
theorem p23427 : (c5854 a b) * TCGen.eval a b TCGen.b = (c5855 a b) := tc_inv a b (p23426 a b)
theorem p23428 : (c2744 a b) * TCGen.eval a b TCGen.a = (c5856 a b) := rfl
theorem p23429 : (c5856 a b) * TCGen.eval a b TCGen.A = (c2744 a b) := tc_inv a b (p23428 a b)
theorem p23431 : (c2792 a b) * TCGen.eval a b TCGen.a = (c5857 a b) := rfl
theorem p23433 : (c5857 a b) * TCGen.eval a b TCGen.b = (c5858 a b) := rfl
theorem p23435 : (c5858 a b) * TCGen.eval a b TCGen.a = (c5859 a b) := rfl
theorem p23436 : (c5859 a b) * TCGen.eval a b TCGen.A = (c5858 a b) := tc_inv a b (p23435 a b)
theorem p23437 : (c5859 a b) * TCGen.eval a b TCGen.a = (c5860 a b) := rfl
theorem p23438 : (c5860 a b) * TCGen.eval a b TCGen.A = (c5859 a b) := tc_inv a b (p23437 a b)
theorem p23439 : (c5860 a b) * TCGen.eval a b TCGen.a = (c5861 a b) := rfl
theorem p23440 : (c5861 a b) * TCGen.eval a b TCGen.A = (c5860 a b) := tc_inv a b (p23439 a b)
theorem p23441 : (c5861 a b) * TCGen.eval a b TCGen.b = (c5862 a b) := rfl
theorem p23442 : (c5862 a b) * TCGen.eval a b TCGen.B = (c5861 a b) := tc_inv a b (p23441 a b)
theorem p23443 : (c5862 a b) * TCGen.eval a b TCGen.a = (c3909 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p447 a b)) (p448 a b)) (p846 a b)) (p5426 a b)) (p9218 a b)) (p9220 a b)) (p23431 a b)) (p23433 a b)) (p23435 a b)) (p23437 a b)) (p23439 a b)) (p23441 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p8784 a b)) (p9052 a b)) (p12898 a b)) rfl
theorem p23444 : (c3909 a b) * TCGen.eval a b TCGen.A = (c5862 a b) := tc_inv a b (p23443 a b)
theorem p23445 : (c4754 a b) * TCGen.eval a b TCGen.a = (c5863 a b) := rfl
theorem p23446 : (c5863 a b) * TCGen.eval a b TCGen.A = (c4754 a b) := tc_inv a b (p23445 a b)
theorem p23447 : (c5863 a b) * TCGen.eval a b TCGen.a = (c5864 a b) := rfl
theorem p23448 : (c5864 a b) * TCGen.eval a b TCGen.A = (c5863 a b) := tc_inv a b (p23447 a b)
theorem p23449 : (c5864 a b) * TCGen.eval a b TCGen.b = (c5865 a b) := rfl
theorem p23450 : (c5865 a b) * TCGen.eval a b TCGen.B = (c5864 a b) := tc_inv a b (p23449 a b)
theorem p23451 : (c5865 a b) * TCGen.eval a b TCGen.b = (c5866 a b) := rfl
theorem p23452 : (c5866 a b) * TCGen.eval a b TCGen.B = (c5865 a b) := tc_inv a b (p23451 a b)
theorem p23453 : (c5866 a b) * TCGen.eval a b TCGen.a = (c5854 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p447 a b)) (p448 a b)) (p463 a b)) (p845 a b)) (p2820 a b)) (p4956 a b)) (p5057 a b)) (p16334 a b)) (p23445 a b)) (p23447 a b)) (p23449 a b)) (p23451 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p8784 a b)) (p9088 a b)) (p23423 a b)) rfl
theorem p23454 : (c5854 a b) * TCGen.eval a b TCGen.A = (c5866 a b) := tc_inv a b (p23453 a b)
theorem p23455 : (c1715 a b) * TCGen.eval a b TCGen.A = (c5867 a b) := rfl
theorem p23458 : (c3567 a b) * TCGen.eval a b TCGen.B = (c5868 a b) := rfl
theorem p23460 : (c5868 a b) * TCGen.eval a b TCGen.a = (c5869 a b) := rfl
theorem p23461 : (c5869 a b) * TCGen.eval a b TCGen.A = (c5868 a b) := tc_inv a b (p23460 a b)
theorem p23462 : (c5869 a b) * TCGen.eval a b TCGen.a = (c5870 a b) := rfl
theorem p23464 : (c5870 a b) * TCGen.eval a b TCGen.B = (c5871 a b) := rfl
theorem p23466 : (c5871 a b) * TCGen.eval a b TCGen.B = (c5866 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p447 a b)) (p448 a b)) (p5304 a b)) (p842 a b)) (p2820 a b)) (p4956 a b)) (p20411 a b)) (p23458 a b)) (p23460 a b)) (p23462 a b)) (p23464 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p2597 a b)) (p23399 a b)) (p23423 a b)) (p23454 a b)) rfl
theorem p23467 : (c5866 a b) * TCGen.eval a b TCGen.b = (c5871 a b) := tc_inv a b (p23466 a b)
theorem p23468 : (c5124 a b) * TCGen.eval a b TCGen.a = (c5872 a b) := rfl
theorem p23470 : (c5872 a b) * TCGen.eval a b TCGen.b = (c5873 a b) := rfl
theorem p23472 : (c5873 a b) * TCGen.eval a b TCGen.a = (c5874 a b) := rfl
theorem p23473 : (c5874 a b) * TCGen.eval a b TCGen.A = (c5873 a b) := tc_inv a b (p23472 a b)
theorem p23474 : (c5874 a b) * TCGen.eval a b TCGen.B = (c5875 a b) := rfl
theorem p23475 : (c5875 a b) * TCGen.eval a b TCGen.b = (c5874 a b) := tc_inv a b (p23474 a b)
theorem p23476 : (c5875 a b) * TCGen.eval a b TCGen.a = (c2741 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p447 a b)) (p5307 a b)) (p5610 a b)) (p5608 a b)) (p17916 a b)) (p5815 a b)) (p17856 a b)) (p17483 a b)) (p23468 a b)) (p23470 a b)) (p23472 a b)) (p23474 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p2597 a b)) (p8868 a b)) (p23407 a b)) rfl
theorem p23477 : (c2741 a b) * TCGen.eval a b TCGen.A = (c5875 a b) := tc_inv a b (p23476 a b)
theorem p23478 : (c5849 a b) * TCGen.eval a b TCGen.b = (c5876 a b) := rfl
theorem p23480 : (c5876 a b) * TCGen.eval a b TCGen.A = (c5877 a b) := rfl
theorem p23482 : (c5877 a b) * TCGen.eval a b TCGen.b = (c5878 a b) := rfl
theorem p23484 : (c5878 a b) * TCGen.eval a b TCGen.a = (c5879 a b) := rfl
theorem p23486 : (c5879 a b) * TCGen.eval a b TCGen.b = (c5880 a b) := rfl
theorem p23487 : (c5880 a b) * TCGen.eval a b TCGen.B = (c5879 a b) := tc_inv a b (p23486 a b)
theorem p23488 : (c5880 a b) * TCGen.eval a b TCGen.A = (c5881 a b) := rfl
theorem p23489 : (c5881 a b) * TCGen.eval a b TCGen.a = (c5880 a b) := tc_inv a b (p23488 a b)
theorem p23490 : (c5881 a b) * TCGen.eval a b TCGen.b = (c5882 a b) := rfl
theorem p23491 : (c5882 a b) * TCGen.eval a b TCGen.B = (c5881 a b) := tc_inv a b (p23490 a b)
theorem p23492 : (c5882 a b) * TCGen.eval a b TCGen.a = (c5883 a b) := rfl
theorem p23493 : (c5883 a b) * TCGen.eval a b TCGen.A = (c5882 a b) := tc_inv a b (p23492 a b)
theorem p23494 : (c5883 a b) * TCGen.eval a b TCGen.b = (c1639 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p447 a b)) (p5307 a b)) (p8807 a b)) (p8972 a b)) (p23384 a b)) (p23478 a b)) (p23480 a b)) (p23482 a b)) (p23484 a b)) (p23486 a b)) (p23488 a b)) (p23490 a b)) (p23492 a b)) (path_step a b (path_step a b (path_nil a b (c174 a b)) (p8784 a b)) (p5067 a b)) rfl
theorem p23495 : (c1639 a b) * TCGen.eval a b TCGen.B = (c5883 a b) := tc_inv a b (p23494 a b)
theorem p23496 : (c2695 a b) * TCGen.eval a b TCGen.a = (c5884 a b) := rfl
theorem p23497 : (c5884 a b) * TCGen.eval a b TCGen.A = (c2695 a b) := tc_inv a b (p23496 a b)
theorem p23498 : (c5884 a b) * TCGen.eval a b TCGen.b = (c5885 a b) := rfl
theorem p23500 : (c5885 a b) * TCGen.eval a b TCGen.A = (c5886 a b) := rfl
theorem p23502 : (c5886 a b) * TCGen.eval a b TCGen.B = (c5887 a b) := rfl
theorem p23504 : (c5887 a b) * TCGen.eval a b TCGen.a = (c5888 a b) := rfl
theorem p23506 : (c5888 a b) * TCGen.eval a b TCGen.b = (c5889 a b) := rfl
theorem p23508 : (c5889 a b) * TCGen.eval a b TCGen.A = (c5890 a b) := rfl
theorem p23510 : (c5890 a b) * TCGen.eval a b TCGen.B = (c5891 a b) := rfl
theorem p23512 : (c5891 a b) * TCGen.eval a b TCGen.a = (c5892 a b) := rfl
theorem p23514 : (c5892 a b) * TCGen.eval a b TCGen.b = (c892 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p447 a b)) (p5307 a b)) (p8807 a b)) (p8962 a b)) (p23496 a b)) (p23498 a b)) (p23500 a b)) (p23502 a b)) (p23504 a b)) (p23506 a b)) (p23508 a b)) (p23510 a b)) (p23512 a b)) (path_step a b (path_step a b (path_nil a b (c174 a b)) (p2597 a b)) (p2599 a b)) rfl
theorem p23516 : (c3183 a b) * TCGen.eval a b TCGen.B = (c5893 a b) := rfl
theorem p23517 : (c5893 a b) * TCGen.eval a b TCGen.b = (c3183 a b) := tc_inv a b (p23516 a b)
theorem p23518 : (c5893 a b) * TCGen.eval a b TCGen.B = (c2728 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p447 a b)) (p445 a b)) (p766 a b)) (p834 a b)) (p5610 a b)) (p5608 a b)) (p8821 a b)) (p8813 a b)) (p10359 a b)) (p23516 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c174 a b)) (p2597 a b)) (p23399 a b)) (p9087 a b)) (p9052 a b)) (p9050 a b)) rfl
theorem p23519 : (c2728 a b) * TCGen.eval a b TCGen.b = (c5893 a b) := tc_inv a b (p23518 a b)
theorem p23520 : (c3183 a b) * TCGen.eval a b TCGen.a = (c5894 a b) := rfl
theorem p23521 : (c5894 a b) * TCGen.eval a b TCGen.A = (c3183 a b) := tc_inv a b (p23520 a b)
theorem p23523 : (c5851 a b) * TCGen.eval a b TCGen.a = (c5895 a b) := rfl
theorem p23524 : (c5895 a b) * TCGen.eval a b TCGen.A = (c5851 a b) := tc_inv a b (p23523 a b)
theorem p23525 : (c5895 a b) * TCGen.eval a b TCGen.a = (c3920 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p846 a b)) (p8782 a b)) (p2597 a b)) (p2599 a b)) (p13320 a b)) (p23415 a b)) (p23523 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p5304 a b)) (p5313 a b)) (p12928 a b)) (p12926 a b)) rfl
theorem p23526 : (c3920 a b) * TCGen.eval a b TCGen.A = (c5895 a b) := tc_inv a b (p23525 a b)
theorem p23527 : (c1753 a b) * TCGen.eval a b TCGen.A = (c5896 a b) := rfl
theorem p23528 : (c5896 a b) * TCGen.eval a b TCGen.a = (c1753 a b) := tc_inv a b (p23527 a b)
theorem p23529 : (c5896 a b) * TCGen.eval a b TCGen.a = (c1762 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p846 a b)) (p5426 a b)) (p8923 a b)) (p8922 a b)) (p5428 a b)) (p23527 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p846 a b)) (p1933 a b)) (p1931 a b)) (p1930 a b)) (p5451 a b)) rfl
theorem p23530 : (c1753 a b) = (c1762 a b) := tc_col a b rfl (p23528 a b) (p23529 a b)
theorem p23531 : (c1762 a b) = (c1753 a b) := tc_sym (p23530 a b)
theorem p23532 : (c1753 a b) = (c1762 a b) := tc_sym (p23531 a b)
theorem p23533 : (c4288 a b) = (c5842 a b) := tc_col a b (p23532 a b) (p23364 a b) (p23366 a b)
theorem p23534 : (c5842 a b) = (c4288 a b) := tc_sym (p23533 a b)
theorem p23535 : (c1753 a b) = (c1762 a b) := tc_sym (p23531 a b)
theorem p23536 : (c1754 a b) = (c644 a b) := tc_col a b (p23535 a b) (p5430 a b) (p5452 a b)
theorem p23537 : (c644 a b) = (c1754 a b) := tc_sym (p23536 a b)
theorem p23538 : (c1754 a b) = (c644 a b) := tc_sym (p23537 a b)
theorem p23539 : (c4288 a b) = (c5842 a b) := tc_sym (p23534 a b)
theorem p23540 : (c3827 a b) = (c5843 a b) := tc_col a b (p23539 a b) (p19727 a b) (p23368 a b)
theorem p23541 : (c5843 a b) = (c3827 a b) := tc_sym (p23540 a b)
theorem p23542 : (c644 a b) = (c1754 a b) := tc_sym (p23538 a b)
theorem p23543 : (c1666 a b) = (c1755 a b) := tc_col a b (p23542 a b) (p5162 a b) (p5432 a b)
theorem p23544 : (c1755 a b) = (c1666 a b) := tc_sym (p23543 a b)
theorem p23545 : (c644 a b) = (c1754 a b) := tc_sym (p23538 a b)
theorem p23546 : (c644 a b) * TCGen.eval a b TCGen.B = (c1753 a b) := tc_cong a b (p23545 a b) (p5431 a b) rfl
theorem p23547 : (c1753 a b) * TCGen.eval a b TCGen.b = (c644 a b) := tc_inv a b (p23546 a b)
theorem p23548 : (c3827 a b) = (c5843 a b) := tc_sym (p23541 a b)
theorem p23549 : (c3847 a b) = (c5844 a b) := tc_col a b (p23548 a b) (p12695 a b) (p23370 a b)
theorem p23550 : (c5844 a b) = (c3847 a b) := tc_sym (p23549 a b)
theorem p23551 : (c1666 a b) = (c1755 a b) := tc_sym (p23544 a b)
theorem p23552 : (c1765 a b) = (c1756 a b) := tc_col a b (p23551 a b) (p5460 a b) (p5434 a b)
theorem p23553 : (c1756 a b) = (c1765 a b) := tc_sym (p23552 a b)
theorem p23554 : (c1765 a b) = (c1756 a b) := tc_sym (p23553 a b)
theorem p23555 : (c3847 a b) = (c5844 a b) := tc_sym (p23550 a b)
theorem p23556 : (c3767 a b) = (c5845 a b) := tc_col a b (p23555 a b) (p12697 a b) (p23372 a b)
theorem p23557 : (c5845 a b) = (c3767 a b) := tc_sym (p23556 a b)
theorem p23558 : (c1756 a b) = (c1765 a b) := tc_sym (p23554 a b)
theorem p23559 : (c1772 a b) = (c1774 a b) := tc_col a b (p23558 a b) (p5502 a b) (p5508 a b)
theorem p23560 : (c1774 a b) = (c1772 a b) := tc_sym (p23559 a b)
theorem p23561 : (c1756 a b) = (c1765 a b) := tc_sym (p23554 a b)
theorem p23562 : (c1756 a b) * TCGen.eval a b TCGen.B = (c1666 a b) := tc_cong a b (p23561 a b) (p5461 a b) rfl
theorem p23563 : (c1666 a b) * TCGen.eval a b TCGen.b = (c1756 a b) := tc_inv a b (p23562 a b)
theorem p23564 : (c3767 a b) = (c5845 a b) := tc_sym (p23557 a b)
theorem p23565 : (c2370 a b) = (c5846 a b) := tc_col a b (p23564 a b) (p12445 a b) (p23374 a b)
theorem p23566 : (c5846 a b) = (c2370 a b) := tc_sym (p23565 a b)
theorem p23567 : (c1772 a b) = (c1774 a b) := tc_sym (p23560 a b)
theorem p23568 : (c1772 a b) * TCGen.eval a b TCGen.b = (c1773 a b) := tc_cong a b (p23567 a b) (p5506 a b) rfl
theorem p23569 : (c1773 a b) * TCGen.eval a b TCGen.B = (c1772 a b) := tc_inv a b (p23568 a b)
theorem p23570 : (c2370 a b) = (c5846 a b) := tc_sym (p23566 a b)
theorem p23571 : (c2540 a b) = (c4606 a b) := tc_col a b (p23570 a b) (p8338 a b) (p23376 a b)
theorem p23572 : (c4606 a b) = (c2540 a b) := tc_sym (p23571 a b)
theorem p23573 : (c2540 a b) = (c4606 a b) := tc_sym (p23572 a b)
theorem p23574 : (c4097 a b) = (c4605 a b) := tc_col a b (p23573 a b) (p13979 a b) (p15741 a b)
theorem p23575 : (c4605 a b) = (c4097 a b) := tc_sym (p23574 a b)
theorem p23576 : (c2540 a b) = (c4606 a b) := tc_sym (p23572 a b)
theorem p23577 : (c2540 a b) * TCGen.eval a b TCGen.B = (c4607 a b) := tc_cong a b (p23576 a b) (p15742 a b) rfl
theorem p23578 : (c4607 a b) * TCGen.eval a b TCGen.b = (c2540 a b) := tc_inv a b (p23577 a b)
theorem p23579 : (c4097 a b) = (c4605 a b) := tc_sym (p23575 a b)
theorem p23580 : (c4097 a b) * TCGen.eval a b TCGen.B = (c4604 a b) := tc_cong a b (p23579 a b) (p15739 a b) rfl
theorem p23582 : (c4289 a b) * TCGen.eval a b TCGen.b = (c5722 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p846 a b)) (p5426 a b)) (p5428 a b)) (p23364 a b)) (p14699 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p5304 a b)) (p842 a b)) (p20396 a b)) (p20401 a b)) (p11426 a b)) (p22880 a b)) rfl
theorem p23583 : (c4289 a b) = (c5789 a b) := tc_col_i a b (p23582 a b) (p23200 a b) rfl
theorem p23584 : (c5789 a b) = (c4289 a b) := tc_sym (p23583 a b)
theorem p23585 : (c4289 a b) = (c5789 a b) := tc_sym (p23584 a b)
theorem p23586 : (c4290 a b) = (c5790 a b) := tc_col a b (p23585 a b) (p14701 a b) (p23202 a b)
theorem p23587 : (c5790 a b) = (c4290 a b) := tc_sym (p23586 a b)
theorem p23588 : (c4289 a b) = (c5789 a b) := tc_sym (p23584 a b)
theorem p23589 : (c4289 a b) * TCGen.eval a b TCGen.b = (c5722 a b) := tc_cong a b (p23588 a b) (p23201 a b) rfl
theorem p23590 : (c5722 a b) * TCGen.eval a b TCGen.B = (c4289 a b) := tc_inv a b (p23589 a b)
theorem p23591 : (c4290 a b) = (c5790 a b) := tc_sym (p23587 a b)
theorem p23592 : (c4291 a b) = (c5791 a b) := tc_col a b (p23591 a b) (p14703 a b) (p23204 a b)
theorem p23593 : (c5791 a b) = (c4291 a b) := tc_sym (p23592 a b)
theorem p23594 : (c4291 a b) = (c5791 a b) := tc_sym (p23593 a b)
theorem p23595 : (c1248 a b) = (c5792 a b) := tc_col a b (p23594 a b) (p19224 a b) (p23206 a b)
theorem p23596 : (c5792 a b) = (c1248 a b) := tc_sym (p23595 a b)
theorem p23597 : (c1248 a b) = (c5792 a b) := tc_sym (p23596 a b)
theorem p23598 : (c955 a b) = (c5793 a b) := tc_col a b (p23597 a b) (p3733 a b) (p23208 a b)
theorem p23599 : (c5793 a b) = (c955 a b) := tc_sym (p23598 a b)
theorem p23600 : (c955 a b) = (c5793 a b) := tc_sym (p23599 a b)
theorem p23601 : (c956 a b) = (c5794 a b) := tc_col a b (p23600 a b) (p2846 a b) (p23210 a b)
theorem p23602 : (c5794 a b) = (c956 a b) := tc_sym (p23601 a b)
theorem p23603 : (c956 a b) = (c5794 a b) := tc_sym (p23602 a b)
theorem p23604 : (c1069 a b) = (c3752 a b) := tc_col a b (p23603 a b) (p3173 a b) (p23212 a b)
theorem p23605 : (c3752 a b) = (c1069 a b) := tc_sym (p23604 a b)
theorem p23606 : (c1069 a b) = (c3752 a b) := tc_sym (p23605 a b)
theorem p23607 : (c5311 a b) = (c3764 a b) := tc_col a b (p23606 a b) (p20286 a b) (p13491 a b)
theorem p23608 : (c3764 a b) = (c5311 a b) := tc_sym (p23607 a b)
theorem p23609 : (c5311 a b) = (c3764 a b) := tc_sym (p23608 a b)
theorem p23610 : (c1069 a b) = (c3752 a b) := tc_sym (p23605 a b)
theorem p23611 : (c1068 a b) = (c3636 a b) := tc_col a b (p23610 a b) (p3171 a b) (p12403 a b)
theorem p23612 : (c3636 a b) = (c1068 a b) := tc_sym (p23611 a b)
theorem p23613 : (c3764 a b) = (c5311 a b) := tc_sym (p23609 a b)
theorem p23614 : (c3765 a b) = (c5312 a b) := tc_col a b (p23613 a b) (p12435 a b) (p20288 a b)
theorem p23615 : (c5312 a b) = (c3765 a b) := tc_sym (p23614 a b)
theorem p23616 : (c3764 a b) = (c5311 a b) := tc_sym (p23609 a b)
theorem p23617 : (c3764 a b) * TCGen.eval a b TCGen.A = (c1069 a b) := tc_cong a b (p23616 a b) (p20287 a b) rfl
theorem p23618 : (c1069 a b) * TCGen.eval a b TCGen.a = (c3764 a b) := tc_inv a b (p23617 a b)
theorem p23619 : (c1068 a b) = (c3636 a b) := tc_sym (p23612 a b)
theorem p23620 : (c1067 a b) = (c3706 a b) := tc_col a b (p23619 a b) (p3169 a b) (p12283 a b)
theorem p23621 : (c3706 a b) = (c1067 a b) := tc_sym (p23620 a b)
theorem p23622 : (c1068 a b) = (c3636 a b) := tc_sym (p23612 a b)
theorem p23623 : (c1068 a b) * TCGen.eval a b TCGen.b = (c3635 a b) := tc_cong a b (p23622 a b) (p11796 a b) rfl
theorem p23624 : (c3635 a b) * TCGen.eval a b TCGen.B = (c1068 a b) := tc_inv a b (p23623 a b)
theorem p23625 : (c1068 a b) = (c3636 a b) := tc_sym (p23612 a b)
theorem p23626 : (c1068 a b) * TCGen.eval a b TCGen.B = (c1590 a b) := tc_cong a b (p23625 a b) (p11797 a b) rfl
theorem p23628 : (c3765 a b) = (c5312 a b) := tc_sym (p23615 a b)
theorem p23629 : (c3766 a b) = (c5313 a b) := tc_col a b (p23628 a b) (p12437 a b) (p20290 a b)
theorem p23630 : (c5313 a b) = (c3766 a b) := tc_sym (p23629 a b)
theorem p23631 : (c1067 a b) = (c3706 a b) := tc_sym (p23621 a b)
theorem p23632 : (c1067 a b) * TCGen.eval a b TCGen.A = (c3796 a b) := tc_cong a b (p23631 a b) (p12520 a b) rfl
theorem p23634 : (c1067 a b) = (c3706 a b) := tc_sym (p23621 a b)
theorem p23635 : (c1066 a b) = (c3705 a b) := tc_col a b (p23634 a b) (p3167 a b) (p12281 a b)
theorem p23636 : (c3705 a b) = (c1066 a b) := tc_sym (p23635 a b)
theorem p23640 : (c3766 a b) = (c5313 a b) := tc_sym (p23630 a b)
theorem p23641 : (c3766 a b) * TCGen.eval a b TCGen.b = (c5314 a b) := tc_cong a b (p23640 a b) (p20292 a b) rfl
theorem p23642 : (c5314 a b) * TCGen.eval a b TCGen.B = (c3766 a b) := tc_inv a b (p23641 a b)
theorem p23643 : (c1066 a b) = (c3705 a b) := tc_sym (p23636 a b)
theorem p23644 : (c1066 a b) * TCGen.eval a b TCGen.a = (c3751 a b) := tc_cong a b (p23643 a b) (p12400 a b) rfl
theorem p23645 : (c3751 a b) * TCGen.eval a b TCGen.A = (c1066 a b) := tc_inv a b (p23644 a b)
theorem p23646 : (c1066 a b) = (c3705 a b) := tc_sym (p23636 a b)
theorem p23647 : (c1066 a b) * TCGen.eval a b TCGen.A = (c2275 a b) := tc_cong a b (p23646 a b) (p12279 a b) rfl
theorem p23648 : (c2275 a b) * TCGen.eval a b TCGen.a = (c1066 a b) := tc_inv a b (p23647 a b)
theorem p23649 : (c1066 a b) = (c3705 a b) := tc_sym (p23636 a b)
theorem p23650 : (c1052 a b) = (c3744 a b) := tc_col a b (p23649 a b) (p3262 a b) (p12382 a b)
theorem p23651 : (c3744 a b) = (c1052 a b) := tc_sym (p23650 a b)
theorem p23652 : (c1052 a b) = (c3744 a b) := tc_sym (p23651 a b)
theorem p23653 : (c1053 a b) = (c3745 a b) := tc_col a b (p23652 a b) (p3123 a b) (p12384 a b)
theorem p23654 : (c3745 a b) = (c1053 a b) := tc_sym (p23653 a b)
theorem p23655 : (c1053 a b) = (c3745 a b) := tc_sym (p23654 a b)
theorem p23656 : (c1054 a b) = (c3746 a b) := tc_col a b (p23655 a b) (p3125 a b) (p12386 a b)
theorem p23657 : (c3746 a b) = (c1054 a b) := tc_sym (p23656 a b)
theorem p23658 : (c1054 a b) = (c3746 a b) := tc_sym (p23657 a b)
theorem p23659 : (c1055 a b) = (c3747 a b) := tc_col a b (p23658 a b) (p3127 a b) (p12388 a b)
theorem p23660 : (c3747 a b) = (c1055 a b) := tc_sym (p23659 a b)
theorem p23661 : (c1055 a b) = (c3747 a b) := tc_sym (p23660 a b)
theorem p23662 : (c1055 a b) * TCGen.eval a b TCGen.b = (c3639 a b) := tc_cong a b (p23661 a b) (p12390 a b) rfl
theorem p23663 : (c3639 a b) * TCGen.eval a b TCGen.B = (c1055 a b) := tc_inv a b (p23662 a b)
theorem p23664 : (c4288 a b) * TCGen.eval a b TCGen.B = (c5782 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p846 a b)) (p1933 a b)) (p23546 a b)) (p23364 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p463 a b)) (p845 a b)) (p20396 a b)) (p4960 a b)) (p20419 a b)) (p22880 a b)) (p23183 a b)) rfl
theorem p23665 : (c5782 a b) * TCGen.eval a b TCGen.b = (c4288 a b) := tc_inv a b (p23664 a b)
theorem p23666 : (c1875 a b) * TCGen.eval a b TCGen.a = (c5897 a b) := rfl
theorem p23667 : (c5897 a b) * TCGen.eval a b TCGen.A = (c1875 a b) := tc_inv a b (p23666 a b)
theorem p23668 : (c5897 a b) * TCGen.eval a b TCGen.b = (c5898 a b) := rfl
theorem p23670 : (c5898 a b) * TCGen.eval a b TCGen.a = (c5899 a b) := rfl
theorem p23672 : (c5899 a b) * TCGen.eval a b TCGen.a = (c5900 a b) := rfl
theorem p23674 : (c5900 a b) * TCGen.eval a b TCGen.a = (c5901 a b) := rfl
theorem p23676 : (c5901 a b) * TCGen.eval a b TCGen.b = (c5902 a b) := rfl
theorem p23678 : (c5902 a b) * TCGen.eval a b TCGen.a = (c3921 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p846 a b)) (p8782 a b)) (p447 a b)) (p5307 a b)) (p5610 a b)) (p17951 a b)) (p23666 a b)) (p23668 a b)) (p23670 a b)) (p23672 a b)) (p23674 a b)) (p23676 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p5304 a b)) (p5313 a b)) (p12928 a b)) rfl
theorem p23680 : (c5856 a b) * TCGen.eval a b TCGen.a = (c5903 a b) := rfl
theorem p23682 : (c5903 a b) * TCGen.eval a b TCGen.b = (c5904 a b) := rfl
theorem p23684 : (c5904 a b) * TCGen.eval a b TCGen.b = (c5905 a b) := rfl
theorem p23686 : (c5905 a b) * TCGen.eval a b TCGen.a = (c5906 a b) := rfl
theorem p23687 : (c5906 a b) * TCGen.eval a b TCGen.A = (c5905 a b) := tc_inv a b (p23686 a b)
theorem p23688 : (c5906 a b) * TCGen.eval a b TCGen.a = (c5868 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p846 a b)) (p8782 a b)) (p2597 a b)) (p23399 a b)) (p23428 a b)) (p23680 a b)) (p23682 a b)) (p23684 a b)) (p23686 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p5304 a b)) (p842 a b)) (p20396 a b)) (p4959 a b)) (p20411 a b)) (p23458 a b)) rfl
theorem p23689 : (c5868 a b) * TCGen.eval a b TCGen.A = (c5906 a b) := tc_inv a b (p23688 a b)
theorem p23690 : (c5883 a b) * TCGen.eval a b TCGen.a = (c5907 a b) := rfl
theorem p23691 : (c5907 a b) * TCGen.eval a b TCGen.A = (c5883 a b) := tc_inv a b (p23690 a b)
theorem p23692 : (c5907 a b) * TCGen.eval a b TCGen.B = (c2691 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p846 a b)) (p8782 a b)) (p8784 a b)) (p9052 a b)) (p9051 a b)) (p5067 a b)) (p23495 a b)) (p23493 a b)) (p23492 a b)) (p23690 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p846 a b)) (p5426 a b)) (p8923 a b)) (p8921 a b)) (p8920 a b)) rfl
theorem p23693 : (c2691 a b) * TCGen.eval a b TCGen.b = (c5907 a b) := tc_inv a b (p23692 a b)
theorem p23694 : (c5903 a b) * TCGen.eval a b TCGen.B = (c5908 a b) := rfl
theorem p23695 : (c5908 a b) * TCGen.eval a b TCGen.b = (c5903 a b) := tc_inv a b (p23694 a b)
theorem p23696 : (c5908 a b) * TCGen.eval a b TCGen.B = (c5909 a b) := rfl
theorem p23697 : (c5909 a b) * TCGen.eval a b TCGen.b = (c5908 a b) := tc_inv a b (p23696 a b)
theorem p23698 : (c5909 a b) * TCGen.eval a b TCGen.a = (c5259 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p846 a b)) (p8782 a b)) (p8784 a b)) (p9088 a b)) (p23428 a b)) (p23680 a b)) (p23694 a b)) (p23696 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p463 a b)) (p845 a b)) (p20396 a b)) (p4959 a b)) (p5057 a b)) (p16334 a b)) (p19747 a b)) rfl
theorem p23699 : (c5259 a b) * TCGen.eval a b TCGen.A = (c5909 a b) := tc_inv a b (p23698 a b)
theorem p23700 : (c2791 a b) * TCGen.eval a b TCGen.B = (c5910 a b) := rfl
theorem p23701 : (c5910 a b) * TCGen.eval a b TCGen.b = (c2791 a b) := tc_inv a b (p23700 a b)
theorem p23702 : (c5910 a b) * TCGen.eval a b TCGen.a = (c5911 a b) := rfl
theorem p23703 : (c5911 a b) * TCGen.eval a b TCGen.A = (c5910 a b) := tc_inv a b (p23702 a b)
theorem p23704 : (c5911 a b) * TCGen.eval a b TCGen.b = (c5912 a b) := rfl
theorem p23705 : (c5912 a b) * TCGen.eval a b TCGen.B = (c5911 a b) := tc_inv a b (p23704 a b)
theorem p23706 : (c5912 a b) * TCGen.eval a b TCGen.a = (c5913 a b) := rfl
theorem p23707 : (c5913 a b) * TCGen.eval a b TCGen.A = (c5912 a b) := tc_inv a b (p23706 a b)
theorem p23708 : (c5913 a b) * TCGen.eval a b TCGen.B = (c5276 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p846 a b)) (p5426 a b)) (p9218 a b)) (p23700 a b)) (p23702 a b)) (p23704 a b)) (p23706 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p463 a b)) (p4832 a b)) (p62 a b)) (p4859 a b)) (p1162 a b)) (p1164 a b)) (p6006 a b)) (p19886 a b)) rfl
theorem p23709 : (c5276 a b) * TCGen.eval a b TCGen.b = (c5913 a b) := tc_inv a b (p23708 a b)
theorem p23710 : (c5907 a b) * TCGen.eval a b TCGen.a = (c5914 a b) := rfl
theorem p23712 : (c5914 a b) * TCGen.eval a b TCGen.b = (c5915 a b) := rfl
theorem p23714 : (c5915 a b) * TCGen.eval a b TCGen.A = (c5916 a b) := rfl
theorem p23715 : (c5916 a b) * TCGen.eval a b TCGen.a = (c5915 a b) := tc_inv a b (p23714 a b)
theorem p23716 : (c5916 a b) * TCGen.eval a b TCGen.b = (c5917 a b) := rfl
theorem p23717 : (c5917 a b) * TCGen.eval a b TCGen.B = (c5916 a b) := tc_inv a b (p23716 a b)
theorem p23718 : (c5917 a b) * TCGen.eval a b TCGen.a = (c5918 a b) := rfl
theorem p23719 : (c5918 a b) * TCGen.eval a b TCGen.A = (c5917 a b) := tc_inv a b (p23718 a b)
theorem p23720 : (c5918 a b) * TCGen.eval a b TCGen.b = (c5919 a b) := rfl
theorem p23721 : (c5919 a b) * TCGen.eval a b TCGen.B = (c5918 a b) := tc_inv a b (p23720 a b)
theorem p23722 : (c5919 a b) * TCGen.eval a b TCGen.A = (c5920 a b) := rfl
theorem p23723 : (c5920 a b) * TCGen.eval a b TCGen.a = (c5919 a b) := tc_inv a b (p23722 a b)
theorem p23724 : (c5920 a b) * TCGen.eval a b TCGen.b = (c5867 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p846 a b)) (p5426 a b)) (p8923 a b)) (p23693 a b)) (p23710 a b)) (p23712 a b)) (p23714 a b)) (p23716 a b)) (p23718 a b)) (p23720 a b)) (p23722 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p5304 a b)) (p5144 a b)) (p5330 a b)) (p23455 a b)) rfl
theorem p23725 : (c5867 a b) * TCGen.eval a b TCGen.B = (c5920 a b) := tc_inv a b (p23724 a b)
theorem p23726 : (c5910 a b) * TCGen.eval a b TCGen.B = (c5921 a b) := rfl
theorem p23727 : (c5921 a b) * TCGen.eval a b TCGen.b = (c5910 a b) := tc_inv a b (p23726 a b)
theorem p23728 : (c5921 a b) * TCGen.eval a b TCGen.B = (c5840 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p846 a b)) (p1933 a b)) (p23546 a b)) (p5429 a b)) (p9218 a b)) (p23700 a b)) (p23726 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c175 a b)) (p463 a b)) (p845 a b)) (p843 a b)) (p5313 a b)) (p5315 a b)) (p3623 a b)) (p3616 a b)) (p23363 a b)) rfl
theorem p23729 : (c5840 a b) * TCGen.eval a b TCGen.b = (c5921 a b) := tc_inv a b (p23728 a b)
theorem p23730 : (c2700 a b) * TCGen.eval a b TCGen.a = (c178 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c178 a b)) (p466 a b)) (p468 a b)) (p8973 a b)) (path_nil a b (c178 a b)) rfl
theorem p23731 : (c2700 a b) = (c248 a b) := tc_col_i a b (p23730 a b) (p637 a b) rfl
theorem p23732 : (c248 a b) = (c2700 a b) := tc_sym (p23731 a b)
theorem p23733 : (c2700 a b) = (c248 a b) := tc_sym (p23732 a b)
theorem p23734 : (c248 a b) = (c2700 a b) := tc_sym (p23733 a b)
theorem p23735 : (c362 a b) = (c180 a b) := tc_col a b (p23734 a b) (p943 a b) (p8974 a b)
theorem p23736 : (c180 a b) = (c362 a b) := tc_sym (p23735 a b)
theorem p23737 : (c362 a b) = (c180 a b) := tc_sym (p23736 a b)
theorem p23738 : (c248 a b) = (c2700 a b) := tc_sym (p23733 a b)
theorem p23739 : (c342 a b) = (c2701 a b) := tc_col a b (p23738 a b) (p896 a b) (p8975 a b)
theorem p23740 : (c2701 a b) = (c342 a b) := tc_sym (p23739 a b)
theorem p23741 : (c248 a b) = (c2700 a b) := tc_sym (p23733 a b)
theorem p23742 : (c338 a b) = (c3009 a b) := tc_col a b (p23741 a b) (p886 a b) (p9886 a b)
theorem p23743 : (c3009 a b) = (c338 a b) := tc_sym (p23742 a b)
theorem p23744 : (c180 a b) = (c362 a b) := tc_sym (p23737 a b)
theorem p23745 : (c180 a b) * TCGen.eval a b TCGen.a = (c248 a b) := tc_cong a b (p23744 a b) (p942 a b) rfl
theorem p23746 : (c248 a b) * TCGen.eval a b TCGen.A = (c180 a b) := tc_inv a b (p23745 a b)
theorem p23747 : (c180 a b) = (c362 a b) := tc_sym (p23737 a b)
theorem p23748 : (c179 a b) = (c2614 a b) := tc_col a b (p23747 a b) (p469 a b) (p8616 a b)
theorem p23749 : (c2614 a b) = (c179 a b) := tc_sym (p23748 a b)
theorem p23750 : (c180 a b) = (c362 a b) := tc_sym (p23737 a b)
theorem p23751 : (c181 a b) = (c367 a b) := tc_col a b (p23750 a b) (p470 a b) (p955 a b)
theorem p23752 : (c367 a b) = (c181 a b) := tc_sym (p23751 a b)
theorem p23753 : (c180 a b) = (c362 a b) := tc_sym (p23737 a b)
theorem p23754 : (c196 a b) = (c361 a b) := tc_col a b (p23753 a b) (p652 a b) (p941 a b)
theorem p23755 : (c361 a b) = (c196 a b) := tc_sym (p23754 a b)
theorem p23756 : (c342 a b) = (c2701 a b) := tc_sym (p23740 a b)
theorem p23757 : (c2688 a b) = (c2702 a b) := tc_col a b (p23756 a b) (p8911 a b) (p8977 a b)
theorem p23758 : (c2702 a b) = (c2688 a b) := tc_sym (p23757 a b)
theorem p23759 : (c338 a b) = (c3009 a b) := tc_sym (p23743 a b)
theorem p23760 : (c2649 a b) = (c3010 a b) := tc_col a b (p23759 a b) (p8707 a b) (p9888 a b)
theorem p23761 : (c3010 a b) = (c2649 a b) := tc_sym (p23760 a b)
theorem p23762 : (c179 a b) = (c2614 a b) := tc_sym (p23749 a b)
theorem p23763 : (c249 a b) = (c2661 a b) := tc_col a b (p23762 a b) (p654 a b) (p8836 a b)
theorem p23764 : (c2661 a b) = (c249 a b) := tc_sym (p23763 a b)
theorem p23765 : (c179 a b) = (c2614 a b) := tc_sym (p23749 a b)
theorem p23766 : (c253 a b) = (c2613 a b) := tc_col a b (p23765 a b) (p664 a b) (p8614 a b)
theorem p23767 : (c2613 a b) = (c253 a b) := tc_sym (p23766 a b)
theorem p23768 : (c181 a b) = (c367 a b) := tc_sym (p23752 a b)
theorem p23769 : (c181 a b) * TCGen.eval a b TCGen.A = (c2653 a b) := tc_cong a b (p23768 a b) (p8806 a b) rfl
theorem p23770 : (c2653 a b) * TCGen.eval a b TCGen.a = (c181 a b) := tc_inv a b (p23769 a b)
theorem p23771 : (c181 a b) = (c367 a b) := tc_sym (p23752 a b)
theorem p23772 : (c182 a b) = (c360 a b) := tc_col a b (p23771 a b) (p472 a b) (p6629 a b)
theorem p23773 : (c360 a b) = (c182 a b) := tc_sym (p23772 a b)
theorem p23774 : (c196 a b) = (c361 a b) := tc_sym (p23755 a b)
theorem p23775 : (c196 a b) * TCGen.eval a b TCGen.A = (c2605 a b) := tc_cong a b (p23774 a b) (p8584 a b) rfl
theorem p23776 : (c2605 a b) * TCGen.eval a b TCGen.a = (c196 a b) := tc_inv a b (p23775 a b)
theorem p23777 : (c2688 a b) = (c2702 a b) := tc_sym (p23758 a b)
theorem p23778 : (c1829 a b) = (c2703 a b) := tc_col a b (p23777 a b) (p18027 a b) (p8979 a b)
theorem p23779 : (c2703 a b) = (c1829 a b) := tc_sym (p23778 a b)
theorem p23780 : (c2649 a b) = (c3010 a b) := tc_sym (p23761 a b)
theorem p23781 : (c2649 a b) * TCGen.eval a b TCGen.a = (c3011 a b) := tc_cong a b (p23780 a b) (p9890 a b) rfl
theorem p23782 : (c3011 a b) * TCGen.eval a b TCGen.A = (c2649 a b) := tc_inv a b (p23781 a b)
theorem p23783 : (c249 a b) = (c2661 a b) := tc_sym (p23764 a b)
theorem p23784 : (c2768 a b) = (c2660 a b) := tc_col a b (p23783 a b) (p9151 a b) (p8834 a b)
theorem p23785 : (c2660 a b) = (c2768 a b) := tc_sym (p23784 a b)
theorem p23786 : (c2768 a b) = (c2660 a b) := tc_sym (p23785 a b)
theorem p23787 : (c253 a b) = (c2613 a b) := tc_sym (p23767 a b)
theorem p23788 : (c2646 a b) = (c2612 a b) := tc_col a b (p23787 a b) (p8700 a b) (p8612 a b)
theorem p23789 : (c2612 a b) = (c2646 a b) := tc_sym (p23788 a b)
theorem p23790 : (c2646 a b) = (c2612 a b) := tc_sym (p23789 a b)
theorem p23791 : (c182 a b) = (c360 a b) := tc_sym (p23773 a b)
theorem p23792 : (c182 a b) * TCGen.eval a b TCGen.A = (c359 a b) := tc_cong a b (p23791 a b) (p937 a b) rfl
theorem p23793 : (c359 a b) * TCGen.eval a b TCGen.a = (c182 a b) := tc_inv a b (p23792 a b)
theorem p23794 : (c1829 a b) = (c2703 a b) := tc_sym (p23779 a b)
theorem p23795 : (c1829 a b) * TCGen.eval a b TCGen.a = (c2704 a b) := tc_cong a b (p23794 a b) (p8981 a b) rfl
theorem p23796 : (c2704 a b) * TCGen.eval a b TCGen.A = (c1829 a b) := tc_inv a b (p23795 a b)
theorem p23797 : (c2660 a b) = (c2768 a b) := tc_sym (p23786 a b)
theorem p23798 : (c2660 a b) * TCGen.eval a b TCGen.a = (c249 a b) := tc_cong a b (p23797 a b) (p9152 a b) rfl
theorem p23799 : (c249 a b) * TCGen.eval a b TCGen.A = (c2660 a b) := tc_inv a b (p23798 a b)
theorem p23800 : (c2612 a b) = (c2646 a b) := tc_sym (p23790 a b)
theorem p23801 : (c2612 a b) * TCGen.eval a b TCGen.a = (c253 a b) := tc_cong a b (p23800 a b) (p8699 a b) rfl
theorem p23802 : (c253 a b) * TCGen.eval a b TCGen.A = (c2612 a b) := tc_inv a b (p23801 a b)
theorem p23803 : (c2612 a b) = (c2646 a b) := tc_sym (p23790 a b)
theorem p23804 : (c2612 a b) * TCGen.eval a b TCGen.b = (c2685 a b) := tc_cong a b (p23803 a b) (p8904 a b) rfl
theorem p23805 : (c2685 a b) * TCGen.eval a b TCGen.B = (c2612 a b) := tc_inv a b (p23804 a b)
theorem p23806 : (c2612 a b) = (c2646 a b) := tc_sym (p23790 a b)
theorem p23807 : (c2612 a b) * TCGen.eval a b TCGen.B = (c2645 a b) := tc_cong a b (p23806 a b) (p8698 a b) rfl
theorem p23808 : (c2645 a b) * TCGen.eval a b TCGen.b = (c2612 a b) := tc_inv a b (p23807 a b)
theorem p23809 : (c2753 a b) * TCGen.eval a b TCGen.b = (c5922 a b) := rfl
theorem p23810 : (c5922 a b) * TCGen.eval a b TCGen.B = (c2753 a b) := tc_inv a b (p23809 a b)
theorem p23811 : (c5922 a b) * TCGen.eval a b TCGen.A = (c5923 a b) := rfl
theorem p23812 : (c5923 a b) * TCGen.eval a b TCGen.a = (c5922 a b) := tc_inv a b (p23811 a b)
theorem p23813 : (c5922 a b) * TCGen.eval a b TCGen.a = (c2645 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c178 a b)) (p466 a b)) (p468 a b)) (p470 a b)) (p23769 a b)) (p23770 a b)) (p9111 a b)) (p23809 a b)) (p23811 a b)) (p23812 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c178 a b)) (p466 a b)) (p664 a b)) (p23802 a b)) (p8610 a b)) (p8609 a b)) (p23807 a b)) rfl
theorem p23814 : (c2645 a b) * TCGen.eval a b TCGen.A = (c5922 a b) := tc_inv a b (p23813 a b)
theorem p23815 : (c3060 a b) * TCGen.eval a b TCGen.B = (c5924 a b) := rfl
theorem p23816 : (c5924 a b) * TCGen.eval a b TCGen.b = (c3060 a b) := tc_inv a b (p23815 a b)
theorem p23817 : (c5924 a b) * TCGen.eval a b TCGen.A = (c5925 a b) := rfl
theorem p23818 : (c5925 a b) * TCGen.eval a b TCGen.a = (c5924 a b) := tc_inv a b (p23817 a b)
theorem p23819 : (c5924 a b) * TCGen.eval a b TCGen.a = (c5926 a b) := rfl
theorem p23820 : (c5926 a b) * TCGen.eval a b TCGen.A = (c5924 a b) := tc_inv a b (p23819 a b)
theorem p23821 : (c5926 a b) * TCGen.eval a b TCGen.B = (c2660 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c178 a b)) (p466 a b)) (p468 a b)) (p652 a b)) (p23775 a b)) (p23776 a b)) (p10020 a b)) (p23815 a b)) (p23817 a b)) (p23818 a b)) (p23819 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c178 a b)) (p466 a b)) (p654 a b)) (p23799 a b)) (p8832 a b)) (p8831 a b)) rfl
theorem p23822 : (c2660 a b) * TCGen.eval a b TCGen.b = (c5926 a b) := tc_inv a b (p23821 a b)
theorem p23823 : (c5926 a b) * TCGen.eval a b TCGen.a = (c5927 a b) := rfl
theorem p23825 : (c5927 a b) * TCGen.eval a b TCGen.b = (c5928 a b) := rfl
theorem p23827 : (c5928 a b) * TCGen.eval a b TCGen.A = (c5929 a b) := rfl
theorem p23828 : (c5929 a b) * TCGen.eval a b TCGen.a = (c5928 a b) := tc_inv a b (p23827 a b)
theorem p23829 : (c5929 a b) * TCGen.eval a b TCGen.b = (c5930 a b) := rfl
theorem p23831 : (c5930 a b) * TCGen.eval a b TCGen.a = (c5931 a b) := rfl
theorem p23832 : (c5931 a b) * TCGen.eval a b TCGen.A = (c5930 a b) := tc_inv a b (p23831 a b)
theorem p23833 : (c5931 a b) * TCGen.eval a b TCGen.b = (c2364 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c178 a b)) (p466 a b)) (p654 a b)) (p23799 a b)) (p23822 a b)) (p23823 a b)) (p23825 a b)) (p23827 a b)) (p23829 a b)) (p23831 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c178 a b)) (p465 a b)) (p129 a b)) (p766 a b)) (p1005 a b)) (p8851 a b)) (p18083 a b)) rfl
theorem p23834 : (c2364 a b) * TCGen.eval a b TCGen.B = (c5931 a b) := tc_inv a b (p23833 a b)
theorem p23835 : (c2660 a b) * TCGen.eval a b TCGen.B = (c5932 a b) := rfl
theorem p23836 : (c5932 a b) * TCGen.eval a b TCGen.b = (c2660 a b) := tc_inv a b (p23835 a b)
theorem p23837 : (c5932 a b) * TCGen.eval a b TCGen.a = (c5933 a b) := rfl
theorem p23838 : (c5933 a b) * TCGen.eval a b TCGen.A = (c5932 a b) := tc_inv a b (p23837 a b)
theorem p23839 : (c5933 a b) * TCGen.eval a b TCGen.b = (c5934 a b) := rfl
theorem p23840 : (c5934 a b) * TCGen.eval a b TCGen.B = (c5933 a b) := tc_inv a b (p23839 a b)
theorem p23841 : (c5934 a b) * TCGen.eval a b TCGen.A = (c5935 a b) := rfl
theorem p23842 : (c5935 a b) * TCGen.eval a b TCGen.a = (c5934 a b) := tc_inv a b (p23841 a b)
theorem p23843 : (c5935 a b) * TCGen.eval a b TCGen.B = (c5936 a b) := rfl
theorem p23844 : (c5936 a b) * TCGen.eval a b TCGen.b = (c5935 a b) := tc_inv a b (p23843 a b)
theorem p23845 : (c5936 a b) * TCGen.eval a b TCGen.a = (c5937 a b) := rfl
theorem p23846 : (c5937 a b) * TCGen.eval a b TCGen.A = (c5936 a b) := tc_inv a b (p23845 a b)
theorem p23847 : (c5937 a b) * TCGen.eval a b TCGen.b = (c1262 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c178 a b)) (p466 a b)) (p654 a b)) (p23799 a b)) (p23835 a b)) (p23837 a b)) (p23839 a b)) (p23841 a b)) (p23843 a b)) (p23845 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c178 a b)) (p646 a b)) (p147 a b)) (p486 a b)) (p488 a b)) (p8555 a b)) (p3766 a b)) rfl
theorem p23848 : (c1262 a b) * TCGen.eval a b TCGen.B = (c5937 a b) := tc_inv a b (p23847 a b)
theorem p23849 : (c1771 a b) * TCGen.eval a b TCGen.a = (c2612 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p468 a b)) (p23745 a b)) (p896 a b)) (p8911 a b)) (p18027 a b)) (p5701 a b)) (p5474 a b)) (p5495 a b)) (p5497 a b)) (path_step a b (path_step a b (path_nil a b (c179 a b)) (p664 a b)) (p23802 a b)) rfl
theorem p23850 : (c1771 a b) = (c2611 a b) := tc_col_i a b (p23849 a b) (p8610 a b) rfl
theorem p23851 : (c2611 a b) = (c1771 a b) := tc_sym (p23850 a b)
theorem p23852 : (c1771 a b) = (c2611 a b) := tc_sym (p23851 a b)
theorem p23853 : (c1771 a b) * TCGen.eval a b TCGen.a = (c2612 a b) := tc_cong a b (p23852 a b) (p8609 a b) rfl
theorem p23854 : (c2612 a b) * TCGen.eval a b TCGen.A = (c1771 a b) := tc_inv a b (p23853 a b)
theorem p23855 : (c1771 a b) = (c2611 a b) := tc_sym (p23851 a b)
theorem p23856 : (c1771 a b) * TCGen.eval a b TCGen.A = (c2610 a b) := tc_cong a b (p23855 a b) (p8608 a b) rfl
theorem p23857 : (c2610 a b) * TCGen.eval a b TCGen.a = (c1771 a b) := tc_inv a b (p23856 a b)
theorem p23858 : (c3011 a b) * TCGen.eval a b TCGen.B = (c5938 a b) := rfl
theorem p23859 : (c5938 a b) * TCGen.eval a b TCGen.b = (c3011 a b) := tc_inv a b (p23858 a b)
theorem p23860 : (c5938 a b) * TCGen.eval a b TCGen.a = (c5939 a b) := rfl
theorem p23861 : (c5939 a b) * TCGen.eval a b TCGen.A = (c5938 a b) := tc_inv a b (p23860 a b)
theorem p23862 : (c5939 a b) * TCGen.eval a b TCGen.a = (c5940 a b) := rfl
theorem p23863 : (c5940 a b) * TCGen.eval a b TCGen.A = (c5939 a b) := tc_inv a b (p23862 a b)
theorem p23864 : (c5940 a b) * TCGen.eval a b TCGen.B = (c2659 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p468 a b)) (p23745 a b)) (p886 a b)) (p8707 a b)) (p23781 a b)) (p23858 a b)) (p23860 a b)) (p23862 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p654 a b)) (p23799 a b)) (p8832 a b)) rfl
theorem p23865 : (c2659 a b) * TCGen.eval a b TCGen.b = (c5940 a b) := tc_inv a b (p23864 a b)
theorem p23866 : (c2818 a b) * TCGen.eval a b TCGen.a = (c5941 a b) := rfl
theorem p23867 : (c5941 a b) * TCGen.eval a b TCGen.A = (c2818 a b) := tc_inv a b (p23866 a b)
theorem p23868 : (c5941 a b) * TCGen.eval a b TCGen.b = (c2605 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p468 a b)) (p23745 a b)) (p896 a b)) (p8798 a b)) (p8797 a b)) (p8911 a b)) (p9286 a b)) (p9288 a b)) (p9289 a b)) (p23866 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p468 a b)) (p652 a b)) (p23775 a b)) (p8582 a b)) (p8581 a b)) rfl
theorem p23869 : (c2605 a b) * TCGen.eval a b TCGen.B = (c5941 a b) := tc_inv a b (p23868 a b)
theorem p23870 : (c2385 a b) * TCGen.eval a b TCGen.a = (c5942 a b) := rfl
theorem p23871 : (c5942 a b) * TCGen.eval a b TCGen.A = (c2385 a b) := tc_inv a b (p23870 a b)
theorem p23872 : (c5942 a b) * TCGen.eval a b TCGen.b = (c5943 a b) := rfl
theorem p23874 : (c5943 a b) * TCGen.eval a b TCGen.b = (c5944 a b) := rfl
theorem p23876 : (c5944 a b) * TCGen.eval a b TCGen.a = (c5945 a b) := rfl
theorem p23878 : (c5945 a b) * TCGen.eval a b TCGen.a = (c5946 a b) := rfl
theorem p23879 : (c5946 a b) * TCGen.eval a b TCGen.A = (c5945 a b) := tc_inv a b (p23878 a b)
theorem p23880 : (c5946 a b) * TCGen.eval a b TCGen.b = (c5947 a b) := rfl
theorem p23881 : (c5947 a b) * TCGen.eval a b TCGen.B = (c5946 a b) := tc_inv a b (p23880 a b)
theorem p23882 : (c5947 a b) * TCGen.eval a b TCGen.b = (c5948 a b) := rfl
theorem p23883 : (c5948 a b) * TCGen.eval a b TCGen.B = (c5947 a b) := tc_inv a b (p23882 a b)
theorem p23884 : (c5948 a b) * TCGen.eval a b TCGen.a = (c5657 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p468 a b)) (p23745 a b)) (p896 a b)) (p1368 a b)) (p7648 a b)) (p23870 a b)) (p23872 a b)) (p23874 a b)) (p23876 a b)) (p23878 a b)) (p23880 a b)) (p23882 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p664 a b)) (p11632 a b)) (p22056 a b)) rfl
theorem p23885 : (c5657 a b) * TCGen.eval a b TCGen.A = (c5948 a b) := tc_inv a b (p23884 a b)
theorem p23886 : (c2649 a b) * TCGen.eval a b TCGen.B = (c5949 a b) := rfl
theorem p23887 : (c5949 a b) * TCGen.eval a b TCGen.b = (c2649 a b) := tc_inv a b (p23886 a b)
theorem p23888 : (c5949 a b) * TCGen.eval a b TCGen.A = (c5950 a b) := rfl
theorem p23889 : (c5950 a b) * TCGen.eval a b TCGen.a = (c5949 a b) := tc_inv a b (p23888 a b)
theorem p23890 : (c5949 a b) * TCGen.eval a b TCGen.a = (c5951 a b) := rfl
theorem p23891 : (c5951 a b) * TCGen.eval a b TCGen.A = (c5949 a b) := tc_inv a b (p23890 a b)
theorem p23892 : (c5951 a b) * TCGen.eval a b TCGen.B = (c2653 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p468 a b)) (p23745 a b)) (p886 a b)) (p8574 a b)) (p8573 a b)) (p8707 a b)) (p23886 a b)) (p23888 a b)) (p23889 a b)) (p23890 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p468 a b)) (p470 a b)) (p23769 a b)) (p8804 a b)) (p8803 a b)) rfl
theorem p23893 : (c2653 a b) * TCGen.eval a b TCGen.b = (c5951 a b) := tc_inv a b (p23892 a b)
theorem p23894 : (c5942 a b) * TCGen.eval a b TCGen.B = (c5952 a b) := rfl
theorem p23896 : (c5952 a b) * TCGen.eval a b TCGen.B = (c5953 a b) := rfl
theorem p23898 : (c5953 a b) * TCGen.eval a b TCGen.a = (c5954 a b) := rfl
theorem p23900 : (c5954 a b) * TCGen.eval a b TCGen.a = (c5955 a b) := rfl
theorem p23901 : (c5955 a b) * TCGen.eval a b TCGen.A = (c5954 a b) := tc_inv a b (p23900 a b)
theorem p23902 : (c5955 a b) * TCGen.eval a b TCGen.B = (c5956 a b) := rfl
theorem p23903 : (c5956 a b) * TCGen.eval a b TCGen.b = (c5955 a b) := tc_inv a b (p23902 a b)
theorem p23904 : (c5956 a b) * TCGen.eval a b TCGen.B = (c5948 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p468 a b)) (p23745 a b)) (p886 a b)) (p884 a b)) (p7648 a b)) (p23870 a b)) (p23894 a b)) (p23896 a b)) (p23898 a b)) (p23900 a b)) (p23902 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p654 a b)) (p656 a b)) (p22056 a b)) (p23885 a b)) rfl
theorem p23905 : (c5948 a b) * TCGen.eval a b TCGen.b = (c5956 a b) := tc_inv a b (p23904 a b)
theorem p23906 : (c2753 a b) * TCGen.eval a b TCGen.B = (c5957 a b) := rfl
theorem p23907 : (c5957 a b) * TCGen.eval a b TCGen.b = (c2753 a b) := tc_inv a b (p23906 a b)
theorem p23908 : (c5957 a b) * TCGen.eval a b TCGen.a = (c5958 a b) := rfl
theorem p23910 : (c5958 a b) * TCGen.eval a b TCGen.b = (c5959 a b) := rfl
theorem p23912 : (c5959 a b) * TCGen.eval a b TCGen.a = (c5960 a b) := rfl
theorem p23913 : (c5960 a b) * TCGen.eval a b TCGen.A = (c5959 a b) := tc_inv a b (p23912 a b)
theorem p23914 : (c5960 a b) * TCGen.eval a b TCGen.B = (c5961 a b) := rfl
theorem p23915 : (c5961 a b) * TCGen.eval a b TCGen.b = (c5960 a b) := tc_inv a b (p23914 a b)
theorem p23916 : (c5961 a b) * TCGen.eval a b TCGen.a = (c5962 a b) := rfl
theorem p23917 : (c5962 a b) * TCGen.eval a b TCGen.A = (c5961 a b) := tc_inv a b (p23916 a b)
theorem p23918 : (c5962 a b) * TCGen.eval a b TCGen.b = (c5963 a b) := rfl
theorem p23919 : (c5963 a b) * TCGen.eval a b TCGen.B = (c5962 a b) := tc_inv a b (p23918 a b)
theorem p23920 : (c5963 a b) * TCGen.eval a b TCGen.a = (c5964 a b) := rfl
theorem p23921 : (c5964 a b) * TCGen.eval a b TCGen.A = (c5963 a b) := tc_inv a b (p23920 a b)
theorem p23922 : (c5964 a b) * TCGen.eval a b TCGen.B = (c5965 a b) := rfl
theorem p23923 : (c5965 a b) * TCGen.eval a b TCGen.b = (c5964 a b) := tc_inv a b (p23922 a b)
theorem p23924 : (c5965 a b) * TCGen.eval a b TCGen.a = (c5932 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p468 a b)) (p470 a b)) (p9111 a b)) (p23906 a b)) (p23908 a b)) (p23910 a b)) (p23912 a b)) (p23914 a b)) (p23916 a b)) (p23918 a b)) (p23920 a b)) (p23922 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p654 a b)) (p23799 a b)) (p23835 a b)) rfl
theorem p23925 : (c5932 a b) * TCGen.eval a b TCGen.A = (c5965 a b) := tc_inv a b (p23924 a b)
theorem p23926 : (c5951 a b) * TCGen.eval a b TCGen.a = (c5966 a b) := rfl
theorem p23927 : (c5966 a b) * TCGen.eval a b TCGen.A = (c5951 a b) := tc_inv a b (p23926 a b)
theorem p23928 : (c5966 a b) * TCGen.eval a b TCGen.b = (c5967 a b) := rfl
theorem p23930 : (c5967 a b) * TCGen.eval a b TCGen.A = (c5968 a b) := rfl
theorem p23931 : (c5968 a b) * TCGen.eval a b TCGen.a = (c5967 a b) := tc_inv a b (p23930 a b)
theorem p23932 : (c5968 a b) * TCGen.eval a b TCGen.b = (c5969 a b) := rfl
theorem p23933 : (c5969 a b) * TCGen.eval a b TCGen.B = (c5968 a b) := tc_inv a b (p23932 a b)
theorem p23934 : (c5969 a b) * TCGen.eval a b TCGen.a = (c5970 a b) := rfl
theorem p23935 : (c5970 a b) * TCGen.eval a b TCGen.A = (c5969 a b) := tc_inv a b (p23934 a b)
theorem p23936 : (c5970 a b) * TCGen.eval a b TCGen.b = (c5971 a b) := rfl
theorem p23937 : (c5971 a b) * TCGen.eval a b TCGen.B = (c5970 a b) := tc_inv a b (p23936 a b)
theorem p23938 : (c5971 a b) * TCGen.eval a b TCGen.A = (c3152 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p468 a b)) (p470 a b)) (p23769 a b)) (p23893 a b)) (p23926 a b)) (p23928 a b)) (p23930 a b)) (p23932 a b)) (p23934 a b)) (p23936 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p664 a b)) (p9272 a b)) (p10073 a b)) (p10069 a b)) (p10286 a b)) rfl
theorem p23939 : (c3152 a b) * TCGen.eval a b TCGen.a = (c5971 a b) := tc_inv a b (p23938 a b)
theorem p23940 : (c2653 a b) * TCGen.eval a b TCGen.B = (c5972 a b) := rfl
theorem p23941 : (c5972 a b) * TCGen.eval a b TCGen.b = (c2653 a b) := tc_inv a b (p23940 a b)
theorem p23942 : (c5972 a b) * TCGen.eval a b TCGen.a = (c5973 a b) := rfl
theorem p23943 : (c5973 a b) * TCGen.eval a b TCGen.A = (c5972 a b) := tc_inv a b (p23942 a b)
theorem p23944 : (c5973 a b) * TCGen.eval a b TCGen.b = (c5974 a b) := rfl
theorem p23946 : (c5974 a b) * TCGen.eval a b TCGen.A = (c5975 a b) := rfl
theorem p23948 : (c5975 a b) * TCGen.eval a b TCGen.B = (c5976 a b) := rfl
theorem p23950 : (c5976 a b) * TCGen.eval a b TCGen.a = (c5977 a b) := rfl
theorem p23952 : (c5977 a b) * TCGen.eval a b TCGen.b = (c5978 a b) := rfl
theorem p23954 : (c5978 a b) * TCGen.eval a b TCGen.A = (c2842 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p468 a b)) (p470 a b)) (p23769 a b)) (p23940 a b)) (p23942 a b)) (p23944 a b)) (p23946 a b)) (p23948 a b)) (p23950 a b)) (p23952 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p654 a b)) (p9153 a b)) (p11670 a b)) (p11682 a b)) (p11684 a b)) rfl
theorem p23955 : (c2842 a b) * TCGen.eval a b TCGen.a = (c5978 a b) := tc_inv a b (p23954 a b)
theorem p23956 : (c3060 a b) * TCGen.eval a b TCGen.b = (c5979 a b) := rfl
theorem p23957 : (c5979 a b) * TCGen.eval a b TCGen.B = (c3060 a b) := tc_inv a b (p23956 a b)
theorem p23958 : (c5979 a b) * TCGen.eval a b TCGen.b = (c5980 a b) := rfl
theorem p23959 : (c5980 a b) * TCGen.eval a b TCGen.B = (c5979 a b) := tc_inv a b (p23958 a b)
theorem p23960 : (c5980 a b) * TCGen.eval a b TCGen.b = (c5981 a b) := rfl
theorem p23961 : (c5981 a b) * TCGen.eval a b TCGen.B = (c5980 a b) := tc_inv a b (p23960 a b)
theorem p23962 : (c5981 a b) * TCGen.eval a b TCGen.a = (c5982 a b) := rfl
theorem p23964 : (c5982 a b) * TCGen.eval a b TCGen.b = (c5983 a b) := rfl
theorem p23966 : (c5983 a b) * TCGen.eval a b TCGen.b = (c5932 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p468 a b)) (p470 a b)) (p472 a b)) (p6631 a b)) (p10020 a b)) (p23956 a b)) (p23958 a b)) (p23960 a b)) (p23962 a b)) (p23964 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p664 a b)) (p11632 a b)) (p657 a b)) (p23799 a b)) (p23835 a b)) rfl
theorem p23967 : (c5932 a b) * TCGen.eval a b TCGen.B = (c5983 a b) := tc_inv a b (p23966 a b)
theorem p23968 : (c5957 a b) * TCGen.eval a b TCGen.B = (c5984 a b) := rfl
theorem p23969 : (c5984 a b) * TCGen.eval a b TCGen.b = (c5957 a b) := tc_inv a b (p23968 a b)
theorem p23970 : (c5984 a b) * TCGen.eval a b TCGen.B = (c5985 a b) := rfl
theorem p23971 : (c5985 a b) * TCGen.eval a b TCGen.b = (c5984 a b) := tc_inv a b (p23970 a b)
theorem p23972 : (c5985 a b) * TCGen.eval a b TCGen.a = (c5986 a b) := rfl
theorem p23974 : (c5986 a b) * TCGen.eval a b TCGen.B = (c5987 a b) := rfl
theorem p23976 : (c5987 a b) * TCGen.eval a b TCGen.B = (c2685 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p468 a b)) (p652 a b)) (p6632 a b)) (p473 a b)) (p9111 a b)) (p23906 a b)) (p23968 a b)) (p23970 a b)) (p23972 a b)) (p23974 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c179 a b)) (p654 a b)) (p656 a b)) (p11633 a b)) (p23802 a b)) (p23804 a b)) rfl
theorem p23977 : (c2685 a b) * TCGen.eval a b TCGen.b = (c5987 a b) := tc_inv a b (p23976 a b)
theorem p23978 : (c5924 a b) * TCGen.eval a b TCGen.B = (c5988 a b) := rfl
theorem p23979 : (c5988 a b) * TCGen.eval a b TCGen.b = (c5924 a b) := tc_inv a b (p23978 a b)
theorem p23981 : (c2645 a b) * TCGen.eval a b TCGen.B = (c5989 a b) := rfl
theorem p23982 : (c5989 a b) * TCGen.eval a b TCGen.b = (c2645 a b) := tc_inv a b (p23981 a b)
theorem p23984 : (c5922 a b) * TCGen.eval a b TCGen.b = (c5990 a b) := rfl
theorem p23985 : (c5990 a b) * TCGen.eval a b TCGen.B = (c5922 a b) := tc_inv a b (p23984 a b)
theorem p23987 : (c5926 a b) * TCGen.eval a b TCGen.b = (c5991 a b) := rfl
theorem p23988 : (c5991 a b) * TCGen.eval a b TCGen.B = (c5926 a b) := tc_inv a b (p23987 a b)
theorem p23990 : (c2100 a b) * TCGen.eval a b TCGen.b = (c2103 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c180 a b)) (p23745 a b)) (p896 a b)) (p1368 a b)) (p7648 a b)) (p7650 a b)) (p7652 a b)) (p7654 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c180 a b)) (p652 a b)) (p6632 a b)) (p23792 a b)) (p6643 a b)) rfl
theorem p23991 : (c2100 a b) = (c2104 a b) := tc_col_i a b (p23990 a b) (p6645 a b) rfl
theorem p23992 : (c2104 a b) = (c2100 a b) := tc_sym (p23991 a b)
theorem p23993 : (c2100 a b) = (c2104 a b) := tc_sym (p23992 a b)
theorem p23994 : (c2101 a b) = (c2105 a b) := tc_col a b (p23993 a b) (p6637 a b) (p6647 a b)
theorem p23995 : (c2105 a b) = (c2101 a b) := tc_sym (p23994 a b)
theorem p23999 : (c2100 a b) = (c2104 a b) := tc_sym (p23992 a b)
theorem p24000 : (c2100 a b) * TCGen.eval a b TCGen.b = (c2103 a b) := tc_cong a b (p23999 a b) (p6646 a b) rfl
theorem p24001 : (c2103 a b) * TCGen.eval a b TCGen.B = (c2100 a b) := tc_inv a b (p24000 a b)
theorem p24002 : (c2101 a b) = (c2105 a b) := tc_sym (p23995 a b)
theorem p24003 : (c2295 a b) = (c2288 a b) := tc_col a b (p24002 a b) (p7280 a b) (p7262 a b)
theorem p24004 : (c2288 a b) = (c2295 a b) := tc_sym (p24003 a b)
theorem p24005 : (c2295 a b) = (c2288 a b) := tc_sym (p24004 a b)
theorem p24006 : (c2101 a b) = (c2105 a b) := tc_sym (p23995 a b)
theorem p24007 : (c2102 a b) = (c2436 a b) := tc_col a b (p24006 a b) (p6639 a b) (p7972 a b)
theorem p24008 : (c2436 a b) = (c2102 a b) := tc_sym (p24007 a b)
theorem p24009 : (c2101 a b) = (c2105 a b) := tc_sym (p23995 a b)
theorem p24010 : (c2220 a b) = (c2106 a b) := tc_col a b (p24009 a b) (p6993 a b) (p6649 a b)
theorem p24011 : (c2106 a b) = (c2220 a b) := tc_sym (p24010 a b)
theorem p24012 : (c2220 a b) = (c2106 a b) := tc_sym (p24011 a b)
theorem p24016 : (c2288 a b) = (c2295 a b) := tc_sym (p24005 a b)
theorem p24017 : (c2289 a b) = (c2296 a b) := tc_col a b (p24016 a b) (p7264 a b) (p7282 a b)
theorem p24018 : (c2296 a b) = (c2289 a b) := tc_sym (p24017 a b)
theorem p24019 : (c2288 a b) = (c2295 a b) := tc_sym (p24005 a b)
theorem p24020 : (c2288 a b) * TCGen.eval a b TCGen.A = (c2101 a b) := tc_cong a b (p24019 a b) (p7281 a b) rfl
theorem p24021 : (c2101 a b) * TCGen.eval a b TCGen.a = (c2288 a b) := tc_inv a b (p24020 a b)
theorem p24022 : (c2102 a b) = (c2436 a b) := tc_sym (p24008 a b)
theorem p24023 : (c2210 a b) = (c2435 a b) := tc_col a b (p24022 a b) (p6967 a b) (p7970 a b)
theorem p24024 : (c2435 a b) = (c2210 a b) := tc_sym (p24023 a b)
theorem p24025 : (c2106 a b) = (c2220 a b) := tc_sym (p24012 a b)
theorem p24026 : (c2159 a b) = (c2219 a b) := tc_col a b (p24025 a b) (p6837 a b) (p6991 a b)
theorem p24027 : (c2219 a b) = (c2159 a b) := tc_sym (p24026 a b)
theorem p24028 : (c2106 a b) = (c2220 a b) := tc_sym (p24012 a b)
theorem p24029 : (c2106 a b) * TCGen.eval a b TCGen.b = (c2101 a b) := tc_cong a b (p24028 a b) (p6992 a b) rfl
theorem p24030 : (c2101 a b) * TCGen.eval a b TCGen.B = (c2106 a b) := tc_inv a b (p24029 a b)
theorem p24031 : (c2289 a b) = (c2296 a b) := tc_sym (p24018 a b)
theorem p24032 : (c2289 a b) * TCGen.eval a b TCGen.B = (c2297 a b) := tc_cong a b (p24031 a b) (p7284 a b) rfl
theorem p24033 : (c2297 a b) * TCGen.eval a b TCGen.b = (c2289 a b) := tc_inv a b (p24032 a b)
theorem p24034 : (c2210 a b) = (c2435 a b) := tc_sym (p24024 a b)
theorem p24035 : (c2209 a b) = (c2434 a b) := tc_col a b (p24034 a b) (p6965 a b) (p7968 a b)
theorem p24036 : (c2434 a b) = (c2209 a b) := tc_sym (p24035 a b)
theorem p24037 : (c2159 a b) = (c2219 a b) := tc_sym (p24027 a b)
theorem p24038 : (c2223 a b) = (c2218 a b) := tc_col a b (p24037 a b) (p6999 a b) (p6989 a b)
theorem p24039 : (c2218 a b) = (c2223 a b) := tc_sym (p24038 a b)
theorem p24040 : (c2223 a b) = (c2218 a b) := tc_sym (p24039 a b)
theorem p24041 : (c2209 a b) = (c2434 a b) := tc_sym (p24036 a b)
theorem p24042 : (c2209 a b) * TCGen.eval a b TCGen.b = (c1982 a b) := tc_cong a b (p24041 a b) (p7966 a b) rfl
theorem p24043 : (c1982 a b) * TCGen.eval a b TCGen.B = (c2209 a b) := tc_inv a b (p24042 a b)
theorem p24044 : (c2218 a b) = (c2223 a b) := tc_sym (p24040 a b)
theorem p24045 : (c2218 a b) * TCGen.eval a b TCGen.b = (c2159 a b) := tc_cong a b (p24044 a b) (p7000 a b) rfl
theorem p24046 : (c2159 a b) * TCGen.eval a b TCGen.B = (c2218 a b) := tc_inv a b (p24045 a b)
theorem p24047 : (c2833 a b) * TCGen.eval a b TCGen.a = (c5992 a b) := rfl
theorem p24048 : (c5992 a b) * TCGen.eval a b TCGen.A = (c2833 a b) := tc_inv a b (p24047 a b)
theorem p24049 : (c5992 a b) * TCGen.eval a b TCGen.b = (c5993 a b) := rfl
theorem p24050 : (c5993 a b) * TCGen.eval a b TCGen.B = (c5992 a b) := tc_inv a b (p24049 a b)
theorem p24051 : (c5993 a b) * TCGen.eval a b TCGen.a = (c5994 a b) := rfl
theorem p24052 : (c5994 a b) * TCGen.eval a b TCGen.A = (c5993 a b) := tc_inv a b (p24051 a b)
theorem p24053 : (c5994 a b) * TCGen.eval a b TCGen.a = (c5925 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c180 a b)) (p23745 a b)) (p638 a b)) (p466 a b)) (p654 a b)) (p9153 a b)) (p9322 a b)) (p24047 a b)) (p24049 a b)) (p24051 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c180 a b)) (p652 a b)) (p23775 a b)) (p8582 a b)) (p13803 a b)) (p23815 a b)) (p23817 a b)) rfl
theorem p24054 : (c5925 a b) * TCGen.eval a b TCGen.A = (c5994 a b) := tc_inv a b (p24053 a b)
theorem p24055 : (c3085 a b) * TCGen.eval a b TCGen.a = (c5995 a b) := rfl
theorem p24057 : (c5995 a b) * TCGen.eval a b TCGen.B = (c5996 a b) := rfl
theorem p24059 : (c5996 a b) * TCGen.eval a b TCGen.a = (c5997 a b) := rfl
theorem p24061 : (c5997 a b) * TCGen.eval a b TCGen.a = (c5923 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c180 a b)) (p23745 a b)) (p638 a b)) (p466 a b)) (p664 a b)) (p9272 a b)) (p10092 a b)) (p24055 a b)) (p24057 a b)) (p24059 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c180 a b)) (p470 a b)) (p23769 a b)) (p8804 a b)) (p13313 a b)) (p23809 a b)) (p23811 a b)) rfl
theorem p24062 : (c5923 a b) * TCGen.eval a b TCGen.A = (c5997 a b) := tc_inv a b (p24061 a b)
theorem p24063 : (c4540 a b) * TCGen.eval a b TCGen.a = (c5998 a b) := rfl
theorem p24064 : (c5998 a b) * TCGen.eval a b TCGen.A = (c4540 a b) := tc_inv a b (p24063 a b)
theorem p24065 : (c5998 a b) * TCGen.eval a b TCGen.b = (c5999 a b) := rfl
theorem p24066 : (c5999 a b) * TCGen.eval a b TCGen.B = (c5998 a b) := tc_inv a b (p24065 a b)
theorem p24067 : (c5999 a b) * TCGen.eval a b TCGen.a = (c6000 a b) := rfl
theorem p24068 : (c6000 a b) * TCGen.eval a b TCGen.A = (c5999 a b) := tc_inv a b (p24067 a b)
theorem p24069 : (c6000 a b) * TCGen.eval a b TCGen.B = (c6001 a b) := rfl
theorem p24070 : (c6001 a b) * TCGen.eval a b TCGen.b = (c6000 a b) := tc_inv a b (p24069 a b)
theorem p24071 : (c6001 a b) * TCGen.eval a b TCGen.a = (c5972 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c180 a b)) (p23745 a b)) (p896 a b)) (p8911 a b)) (p10354 a b)) (p18060 a b)) (p8373 a b)) (p14023 a b)) (p15631 a b)) (p24063 a b)) (p24065 a b)) (p24067 a b)) (p24069 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c180 a b)) (p470 a b)) (p23769 a b)) (p23940 a b)) rfl
theorem p24072 : (c5972 a b) * TCGen.eval a b TCGen.A = (c6001 a b) := tc_inv a b (p24071 a b)
theorem p24073 : (c5010 a b) * TCGen.eval a b TCGen.b = (c6002 a b) := rfl
theorem p24075 : (c6002 a b) * TCGen.eval a b TCGen.a = (c6003 a b) := rfl
theorem p24076 : (c6003 a b) * TCGen.eval a b TCGen.A = (c6002 a b) := tc_inv a b (p24075 a b)
theorem p24077 : (c6003 a b) * TCGen.eval a b TCGen.b = (c6004 a b) := rfl
theorem p24078 : (c6004 a b) * TCGen.eval a b TCGen.B = (c6003 a b) := tc_inv a b (p24077 a b)
theorem p24079 : (c6004 a b) * TCGen.eval a b TCGen.A = (c6005 a b) := rfl
theorem p24080 : (c6005 a b) * TCGen.eval a b TCGen.a = (c6004 a b) := tc_inv a b (p24079 a b)
theorem p24081 : (c6005 a b) * TCGen.eval a b TCGen.b = (c5925 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c180 a b)) (p23745 a b)) (p896 a b)) (p8798 a b)) (p8796 a b)) (p8909 a b)) (p17090 a b)) (p17088 a b)) (p24073 a b)) (p24075 a b)) (p24077 a b)) (p24079 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c180 a b)) (p652 a b)) (p10020 a b)) (p23815 a b)) (p23817 a b)) rfl
theorem p24082 : (c5925 a b) * TCGen.eval a b TCGen.B = (c6005 a b) := tc_inv a b (p24081 a b)
theorem p24083 : (c5853 a b) * TCGen.eval a b TCGen.A = (c6006 a b) := rfl
theorem p24084 : (c6006 a b) * TCGen.eval a b TCGen.a = (c5853 a b) := tc_inv a b (p24083 a b)
theorem p24085 : (c6006 a b) * TCGen.eval a b TCGen.B = (c6007 a b) := rfl
theorem p24086 : (c6007 a b) * TCGen.eval a b TCGen.b = (c6006 a b) := tc_inv a b (p24085 a b)
theorem p24087 : (c6007 a b) * TCGen.eval a b TCGen.a = (c6008 a b) := rfl
theorem p24088 : (c6008 a b) * TCGen.eval a b TCGen.A = (c6007 a b) := tc_inv a b (p24087 a b)
theorem p24089 : (c6008 a b) * TCGen.eval a b TCGen.b = (c6009 a b) := rfl
theorem p24090 : (c6009 a b) * TCGen.eval a b TCGen.B = (c6008 a b) := tc_inv a b (p24089 a b)
theorem p24091 : (c6009 a b) * TCGen.eval a b TCGen.A = (c6010 a b) := rfl
theorem p24092 : (c6010 a b) * TCGen.eval a b TCGen.a = (c6009 a b) := tc_inv a b (p24091 a b)
theorem p24093 : (c6010 a b) * TCGen.eval a b TCGen.B = (c6011 a b) := rfl
theorem p24094 : (c6011 a b) * TCGen.eval a b TCGen.b = (c6010 a b) := tc_inv a b (p24093 a b)
theorem p24095 : (c6011 a b) * TCGen.eval a b TCGen.a = (c5957 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c180 a b)) (p23745 a b)) (p896 a b)) (p8798 a b)) (p8908 a b)) (p23416 a b)) (p23418 a b)) (p24083 a b)) (p24085 a b)) (p24087 a b)) (p24089 a b)) (p24091 a b)) (p24093 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c180 a b)) (p470 a b)) (p9111 a b)) (p23906 a b)) rfl
theorem p24096 : (c5957 a b) * TCGen.eval a b TCGen.A = (c6011 a b) := tc_inv a b (p24095 a b)
theorem p24097 : (c1434 a b) * TCGen.eval a b TCGen.b = (c6012 a b) := rfl
theorem p24098 : (c6012 a b) * TCGen.eval a b TCGen.B = (c1434 a b) := tc_inv a b (p24097 a b)
theorem p24099 : (c6012 a b) * TCGen.eval a b TCGen.a = (c6013 a b) := rfl
theorem p24100 : (c6013 a b) * TCGen.eval a b TCGen.A = (c6012 a b) := tc_inv a b (p24099 a b)
theorem p24101 : (c6013 a b) * TCGen.eval a b TCGen.b = (c6014 a b) := rfl
theorem p24102 : (c6014 a b) * TCGen.eval a b TCGen.B = (c6013 a b) := tc_inv a b (p24101 a b)
theorem p24103 : (c6014 a b) * TCGen.eval a b TCGen.b = (c5972 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c180 a b)) (p23745 a b)) (p896 a b)) (p1368 a b)) (p883 a b)) (p8707 a b)) (p19629 a b)) (p4306 a b)) (p24097 a b)) (p24099 a b)) (p24101 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c180 a b)) (p652 a b)) (p6632 a b)) (p473 a b)) (p23769 a b)) (p23940 a b)) rfl
theorem p24104 : (c5972 a b) * TCGen.eval a b TCGen.B = (c6014 a b) := tc_inv a b (p24103 a b)
theorem p24105 : (c5079 a b) * TCGen.eval a b TCGen.a = (c6015 a b) := rfl
theorem p24107 : (c6015 a b) * TCGen.eval a b TCGen.B = (c6016 a b) := rfl
theorem p24109 : (c6016 a b) * TCGen.eval a b TCGen.B = (c6017 a b) := rfl
theorem p24110 : (c6017 a b) * TCGen.eval a b TCGen.b = (c6016 a b) := tc_inv a b (p24109 a b)
theorem p24111 : (c6017 a b) * TCGen.eval a b TCGen.B = (c2605 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c180 a b)) (p23745 a b)) (p886 a b)) (p884 a b)) (p1367 a b)) (p8911 a b)) (p10354 a b)) (p18066 a b)) (p17826 a b)) (p24105 a b)) (p24107 a b)) (p24109 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c180 a b)) (p470 a b)) (p472 a b)) (p6631 a b)) (p23775 a b)) rfl
theorem p24112 : (c2605 a b) * TCGen.eval a b TCGen.b = (c6017 a b) := tc_inv a b (p24111 a b)
theorem p24113 : (c5941 a b) * TCGen.eval a b TCGen.a = (c6018 a b) := rfl
theorem p24114 : (c6018 a b) * TCGen.eval a b TCGen.A = (c5941 a b) := tc_inv a b (p24113 a b)
theorem p24116 : (c5949 a b) * TCGen.eval a b TCGen.B = (c6019 a b) := rfl
theorem p24117 : (c6019 a b) * TCGen.eval a b TCGen.b = (c5949 a b) := tc_inv a b (p24116 a b)
theorem p24119 : (c5941 a b) * TCGen.eval a b TCGen.B = (c6020 a b) := rfl
theorem p24120 : (c6020 a b) * TCGen.eval a b TCGen.b = (c5941 a b) := tc_inv a b (p24119 a b)
theorem p24122 : (c2818 a b) * TCGen.eval a b TCGen.b = (c6021 a b) := rfl
theorem p24123 : (c6021 a b) * TCGen.eval a b TCGen.B = (c2818 a b) := tc_inv a b (p24122 a b)
theorem p24125 : (c5951 a b) * TCGen.eval a b TCGen.b = (c6022 a b) := rfl
theorem p24126 : (c6022 a b) * TCGen.eval a b TCGen.B = (c5951 a b) := tc_inv a b (p24125 a b)
theorem p24128 : (c5958 a b) * TCGen.eval a b TCGen.B = (c6023 a b) := rfl
theorem p24129 : (c6023 a b) * TCGen.eval a b TCGen.b = (c5958 a b) := tc_inv a b (p24128 a b)
theorem p24130 : (c6023 a b) * TCGen.eval a b TCGen.a = (c2099 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p9111 a b)) (p23906 a b)) (p23908 a b)) (p24128 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p472 a b)) (p23792 a b)) (p6633 a b)) rfl
theorem p24131 : (c2099 a b) * TCGen.eval a b TCGen.A = (c6023 a b) := tc_inv a b (p24130 a b)
theorem p24132 : (c5990 a b) * TCGen.eval a b TCGen.A = (c6024 a b) := rfl
theorem p24133 : (c6024 a b) * TCGen.eval a b TCGen.a = (c5990 a b) := tc_inv a b (p24132 a b)
theorem p24134 : (c6024 a b) * TCGen.eval a b TCGen.a = (c5984 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p9111 a b)) (p23809 a b)) (p23811 a b)) (p23812 a b)) (p23984 a b)) (p24132 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p9111 a b)) (p23906 a b)) (p24096 a b)) (p24095 a b)) (p23968 a b)) rfl
theorem p24135 : (c5990 a b) = (c5984 a b) := tc_col a b rfl (p24133 a b) (p24134 a b)
theorem p24136 : (c5984 a b) = (c5990 a b) := tc_sym (p24135 a b)
theorem p24137 : (c5990 a b) = (c5984 a b) := tc_sym (p24136 a b)
theorem p24138 : (c5984 a b) = (c5990 a b) := tc_sym (p24137 a b)
theorem p24139 : (c5984 a b) * TCGen.eval a b TCGen.A = (c6024 a b) := tc_cong a b (p24138 a b) (p24132 a b) rfl
theorem p24140 : (c6024 a b) * TCGen.eval a b TCGen.a = (c5984 a b) := tc_inv a b (p24139 a b)
theorem p24141 : (c5984 a b) = (c5990 a b) := tc_sym (p24137 a b)
theorem p24142 : (c5985 a b) = (c5922 a b) := tc_col a b (p24141 a b) (p23970 a b) (p23985 a b)
theorem p24143 : (c5922 a b) = (c5985 a b) := tc_sym (p24142 a b)
theorem p24144 : (c5985 a b) = (c5922 a b) := tc_sym (p24143 a b)
theorem p24145 : (c5922 a b) = (c5985 a b) := tc_sym (p24144 a b)
theorem p24146 : (c2645 a b) = (c5986 a b) := tc_col a b (p24145 a b) (p23813 a b) (p23972 a b)
theorem p24147 : (c5986 a b) = (c2645 a b) := tc_sym (p24146 a b)
theorem p24148 : (c5922 a b) = (c5985 a b) := tc_sym (p24144 a b)
theorem p24149 : (c5922 a b) * TCGen.eval a b TCGen.b = (c5984 a b) := tc_cong a b (p24148 a b) (p23971 a b) rfl
theorem p24150 : (c5984 a b) * TCGen.eval a b TCGen.B = (c5922 a b) := tc_inv a b (p24149 a b)
theorem p24151 : (c2645 a b) = (c5986 a b) := tc_sym (p24147 a b)
theorem p24152 : (c5989 a b) = (c5987 a b) := tc_col a b (p24151 a b) (p23981 a b) (p23974 a b)
theorem p24153 : (c5987 a b) = (c5989 a b) := tc_sym (p24152 a b)
theorem p24154 : (c5989 a b) = (c5987 a b) := tc_sym (p24153 a b)
theorem p24155 : (c5987 a b) = (c5989 a b) := tc_sym (p24154 a b)
theorem p24156 : (c5987 a b) * TCGen.eval a b TCGen.b = (c2645 a b) := tc_cong a b (p24155 a b) (p23982 a b) rfl
theorem p24157 : (c2645 a b) * TCGen.eval a b TCGen.B = (c5987 a b) := tc_inv a b (p24156 a b)
theorem p24158 : (c5984 a b) * TCGen.eval a b TCGen.a = (c6025 a b) := rfl
theorem p24159 : (c6025 a b) * TCGen.eval a b TCGen.A = (c5984 a b) := tc_inv a b (p24158 a b)
theorem p24160 : (c6025 a b) * TCGen.eval a b TCGen.b = (c6026 a b) := rfl
theorem p24161 : (c6026 a b) * TCGen.eval a b TCGen.B = (c6025 a b) := tc_inv a b (p24160 a b)
theorem p24162 : (c6026 a b) * TCGen.eval a b TCGen.b = (c6027 a b) := rfl
theorem p24163 : (c6027 a b) * TCGen.eval a b TCGen.B = (c6026 a b) := tc_inv a b (p24162 a b)
theorem p24164 : (c6027 a b) * TCGen.eval a b TCGen.a = (c6020 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p9111 a b)) (p23809 a b)) (p24149 a b)) (p24158 a b)) (p24160 a b)) (p24162 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p471 a b)) (p652 a b)) (p23775 a b)) (p23869 a b)) (p24119 a b)) rfl
theorem p24165 : (c6020 a b) * TCGen.eval a b TCGen.A = (c6027 a b) := tc_inv a b (p24164 a b)
theorem p24166 : (c6025 a b) * TCGen.eval a b TCGen.B = (c6028 a b) := rfl
theorem p24167 : (c6028 a b) * TCGen.eval a b TCGen.b = (c6025 a b) := tc_inv a b (p24166 a b)
theorem p24168 : (c6028 a b) * TCGen.eval a b TCGen.B = (c6029 a b) := rfl
theorem p24169 : (c6029 a b) * TCGen.eval a b TCGen.b = (c6028 a b) := tc_inv a b (p24168 a b)
theorem p24170 : (c6029 a b) * TCGen.eval a b TCGen.a = (c6016 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p9111 a b)) (p23906 a b)) (p23968 a b)) (p24158 a b)) (p24166 a b)) (p24168 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p472 a b)) (p6631 a b)) (p23775 a b)) (p24112 a b)) (p24110 a b)) rfl
theorem p24171 : (c6016 a b) * TCGen.eval a b TCGen.A = (c6029 a b) := tc_inv a b (p24170 a b)
theorem p24172 : (c5966 a b) * TCGen.eval a b TCGen.a = (c5950 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p9111 a b)) (p13314 a b)) (p8803 a b)) (p23893 a b)) (p23926 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p471 a b)) (p469 a b)) (p467 a b)) (p637 a b)) (p886 a b)) (p8574 a b)) (p20975 a b)) (p23782 a b)) (p23886 a b)) (p23888 a b)) rfl
theorem p24173 : (c5950 a b) * TCGen.eval a b TCGen.A = (c5966 a b) := tc_inv a b (p24172 a b)
theorem p24174 : (c5973 a b) * TCGen.eval a b TCGen.a = (c6030 a b) := rfl
theorem p24175 : (c6030 a b) * TCGen.eval a b TCGen.A = (c5973 a b) := tc_inv a b (p24174 a b)
theorem p24176 : (c6030 a b) * TCGen.eval a b TCGen.a = (c6031 a b) := rfl
theorem p24177 : (c6031 a b) * TCGen.eval a b TCGen.A = (c6030 a b) := tc_inv a b (p24176 a b)
theorem p24178 : (c6031 a b) * TCGen.eval a b TCGen.B = (c6032 a b) := rfl
theorem p24179 : (c6032 a b) * TCGen.eval a b TCGen.b = (c6031 a b) := tc_inv a b (p24178 a b)
theorem p24180 : (c6032 a b) * TCGen.eval a b TCGen.a = (c6033 a b) := rfl
theorem p24181 : (c6033 a b) * TCGen.eval a b TCGen.A = (c6032 a b) := tc_inv a b (p24180 a b)
theorem p24182 : (c6033 a b) * TCGen.eval a b TCGen.a = (c6034 a b) := rfl
theorem p24183 : (c6034 a b) * TCGen.eval a b TCGen.A = (c6033 a b) := tc_inv a b (p24182 a b)
theorem p24184 : (c6034 a b) * TCGen.eval a b TCGen.a = (c5735 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p9111 a b)) (p13314 a b)) (p8803 a b)) (p23940 a b)) (p23942 a b)) (p24174 a b)) (p24176 a b)) (p24178 a b)) (p24180 a b)) (p24182 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p472 a b)) (p23792 a b)) (p6622 a b)) (p477 a b)) (p23027 a b)) rfl
theorem p24185 : (c5735 a b) * TCGen.eval a b TCGen.A = (c6034 a b) := tc_inv a b (p24184 a b)
theorem p24186 : (c2787 a b) * TCGen.eval a b TCGen.A = (c6035 a b) := rfl
theorem p24187 : (c6035 a b) * TCGen.eval a b TCGen.a = (c2787 a b) := tc_inv a b (p24186 a b)
theorem p24188 : (c2787 a b) * TCGen.eval a b TCGen.a = (c6036 a b) := rfl
theorem p24189 : (c6036 a b) * TCGen.eval a b TCGen.A = (c2787 a b) := tc_inv a b (p24188 a b)
theorem p24190 : (c6036 a b) * TCGen.eval a b TCGen.b = (c6037 a b) := rfl
theorem p24191 : (c6037 a b) * TCGen.eval a b TCGen.B = (c6036 a b) := tc_inv a b (p24190 a b)
theorem p24192 : (c6037 a b) * TCGen.eval a b TCGen.A = (c6038 a b) := rfl
theorem p24193 : (c6038 a b) * TCGen.eval a b TCGen.a = (c6037 a b) := tc_inv a b (p24192 a b)
theorem p24194 : (c6038 a b) * TCGen.eval a b TCGen.a = (c6011 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p9111 a b)) (p13314 a b)) (p8802 a b)) (p8800 a b)) (p8799 a b)) (p13301 a b)) (p9208 a b)) (p24186 a b)) (p24187 a b)) (p24188 a b)) (p24190 a b)) (p24192 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p9111 a b)) (p23906 a b)) (p24096 a b)) rfl
theorem p24195 : (c6037 a b) = (c6011 a b) := tc_col a b rfl (p24193 a b) (p24194 a b)
theorem p24196 : (c6011 a b) = (c6037 a b) := tc_sym (p24195 a b)
theorem p24197 : (c6037 a b) = (c6011 a b) := tc_sym (p24196 a b)
theorem p24198 : (c6011 a b) = (c6037 a b) := tc_sym (p24197 a b)
theorem p24199 : (c6011 a b) * TCGen.eval a b TCGen.A = (c6038 a b) := tc_cong a b (p24198 a b) (p24192 a b) rfl
theorem p24201 : (c6011 a b) = (c6037 a b) := tc_sym (p24197 a b)
theorem p24202 : (c6011 a b) * TCGen.eval a b TCGen.B = (c6036 a b) := tc_cong a b (p24201 a b) (p24191 a b) rfl
theorem p24203 : (c6036 a b) * TCGen.eval a b TCGen.b = (c6011 a b) := tc_inv a b (p24202 a b)
theorem p24204 : (c5504 a b) * TCGen.eval a b TCGen.a = (c6039 a b) := rfl
theorem p24205 : (c6039 a b) * TCGen.eval a b TCGen.A = (c5504 a b) := tc_inv a b (p24204 a b)
theorem p24206 : (c6039 a b) * TCGen.eval a b TCGen.a = (c6040 a b) := rfl
theorem p24208 : (c6040 a b) * TCGen.eval a b TCGen.b = (c6041 a b) := rfl
theorem p24210 : (c6041 a b) * TCGen.eval a b TCGen.b = (c6042 a b) := rfl
theorem p24211 : (c6042 a b) * TCGen.eval a b TCGen.B = (c6041 a b) := tc_inv a b (p24210 a b)
theorem p24212 : (c6042 a b) * TCGen.eval a b TCGen.a = (c6043 a b) := rfl
theorem p24213 : (c6043 a b) * TCGen.eval a b TCGen.A = (c6042 a b) := tc_inv a b (p24212 a b)
theorem p24214 : (c6043 a b) * TCGen.eval a b TCGen.a = (c3224 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p9111 a b)) (p13314 a b)) (p8802 a b)) (p21546 a b)) (p24204 a b)) (p24206 a b)) (p24208 a b)) (p24210 a b)) (p24212 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p471 a b)) (p652 a b)) (p23775 a b)) (p8582 a b)) (p8580 a b)) (p13791 a b)) rfl
theorem p24215 : (c3224 a b) * TCGen.eval a b TCGen.A = (c6043 a b) := tc_inv a b (p24214 a b)
theorem p24216 : (c5559 a b) * TCGen.eval a b TCGen.B = (c6044 a b) := rfl
theorem p24218 : (c6044 a b) * TCGen.eval a b TCGen.A = (c6045 a b) := rfl
theorem p24219 : (c6045 a b) * TCGen.eval a b TCGen.a = (c6044 a b) := tc_inv a b (p24218 a b)
theorem p24220 : (c6044 a b) * TCGen.eval a b TCGen.a = (c6046 a b) := rfl
theorem p24221 : (c6046 a b) * TCGen.eval a b TCGen.A = (c6044 a b) := tc_inv a b (p24220 a b)
theorem p24222 : (c6046 a b) * TCGen.eval a b TCGen.B = (c5923 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p9111 a b)) (p13314 a b)) (p21528 a b)) (p21526 a b)) (p21525 a b)) (p21743 a b)) (p24216 a b)) (p24218 a b)) (p24219 a b)) (p24220 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p9111 a b)) (p23809 a b)) (p23811 a b)) (p24062 a b)) (p24061 a b)) rfl
theorem p24223 : (c5923 a b) * TCGen.eval a b TCGen.b = (c6046 a b) := tc_inv a b (p24222 a b)
theorem p24224 : (c5497 a b) * TCGen.eval a b TCGen.B = (c6047 a b) := rfl
theorem p24225 : (c6047 a b) * TCGen.eval a b TCGen.b = (c5497 a b) := tc_inv a b (p24224 a b)
theorem p24226 : (c6047 a b) * TCGen.eval a b TCGen.a = (c6048 a b) := rfl
theorem p24228 : (c6048 a b) * TCGen.eval a b TCGen.a = (c6049 a b) := rfl
theorem p24230 : (c6049 a b) * TCGen.eval a b TCGen.B = (c6050 a b) := rfl
theorem p24232 : (c6050 a b) * TCGen.eval a b TCGen.B = (c6051 a b) := rfl
theorem p24234 : (c6051 a b) * TCGen.eval a b TCGen.a = (c6052 a b) := rfl
theorem p24236 : (c6052 a b) * TCGen.eval a b TCGen.a = (c6053 a b) := rfl
theorem p24238 : (c6053 a b) * TCGen.eval a b TCGen.B = (c5587 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p9111 a b)) (p13314 a b)) (p21528 a b)) (p24224 a b)) (p24226 a b)) (p24228 a b)) (p24230 a b)) (p24232 a b)) (p24234 a b)) (p24236 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p472 a b)) (p6631 a b)) (p23775 a b)) (p8582 a b)) (p21834 a b)) rfl
theorem p24239 : (c5587 a b) * TCGen.eval a b TCGen.b = (c6053 a b) := tc_inv a b (p24238 a b)
theorem p24240 : (c5987 a b) * TCGen.eval a b TCGen.a = (c6054 a b) := rfl
theorem p24242 : (c6054 a b) * TCGen.eval a b TCGen.b = (c6055 a b) := rfl
theorem p24244 : (c6055 a b) * TCGen.eval a b TCGen.a = (c6056 a b) := rfl
theorem p24246 : (c6056 a b) * TCGen.eval a b TCGen.B = (c6057 a b) := rfl
theorem p24248 : (c6057 a b) * TCGen.eval a b TCGen.a = (c6058 a b) := rfl
theorem p24249 : (c6058 a b) * TCGen.eval a b TCGen.A = (c6057 a b) := tc_inv a b (p24248 a b)
theorem p24250 : (c6058 a b) * TCGen.eval a b TCGen.b = (c6059 a b) := rfl
theorem p24251 : (c6059 a b) * TCGen.eval a b TCGen.B = (c6058 a b) := tc_inv a b (p24250 a b)
theorem p24252 : (c6059 a b) * TCGen.eval a b TCGen.a = (c6060 a b) := rfl
theorem p24253 : (c6060 a b) * TCGen.eval a b TCGen.A = (c6059 a b) := tc_inv a b (p24252 a b)
theorem p24254 : (c6060 a b) * TCGen.eval a b TCGen.B = (c6061 a b) := rfl
theorem p24255 : (c6061 a b) * TCGen.eval a b TCGen.b = (c6060 a b) := tc_inv a b (p24254 a b)
theorem p24256 : (c6061 a b) * TCGen.eval a b TCGen.a = (c2103 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p9111 a b)) (p23809 a b)) (p23813 a b)) (p24157 a b)) (p24240 a b)) (p24242 a b)) (p24244 a b)) (p24246 a b)) (p24248 a b)) (p24250 a b)) (p24252 a b)) (p24254 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p472 a b)) (p23792 a b)) (p6643 a b)) rfl
theorem p24257 : (c2103 a b) * TCGen.eval a b TCGen.A = (c6061 a b) := tc_inv a b (p24256 a b)
theorem p24258 : (c6046 a b) * TCGen.eval a b TCGen.a = (c6062 a b) := rfl
theorem p24259 : (c6062 a b) * TCGen.eval a b TCGen.A = (c6046 a b) := tc_inv a b (p24258 a b)
theorem p24260 : (c6062 a b) * TCGen.eval a b TCGen.b = (c6063 a b) := rfl
theorem p24261 : (c6063 a b) * TCGen.eval a b TCGen.B = (c6062 a b) := tc_inv a b (p24260 a b)
theorem p24262 : (c6063 a b) * TCGen.eval a b TCGen.A = (c6064 a b) := rfl
theorem p24263 : (c6064 a b) * TCGen.eval a b TCGen.a = (c6063 a b) := tc_inv a b (p24262 a b)
theorem p24264 : (c6064 a b) * TCGen.eval a b TCGen.b = (c6065 a b) := rfl
theorem p24265 : (c6065 a b) * TCGen.eval a b TCGen.B = (c6064 a b) := tc_inv a b (p24264 a b)
theorem p24266 : (c6065 a b) * TCGen.eval a b TCGen.a = (c5622 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p9111 a b)) (p23809 a b)) (p23811 a b)) (p24223 a b)) (p24258 a b)) (p24260 a b)) (p24262 a b)) (p24264 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p471 a b)) (p23745 a b)) (p886 a b)) (p8574 a b)) (p8572 a b)) (p20955 a b)) (p21953 a b)) rfl
theorem p24267 : (c5622 a b) * TCGen.eval a b TCGen.A = (c6065 a b) := tc_inv a b (p24266 a b)
theorem p24268 : (c5923 a b) * TCGen.eval a b TCGen.B = (c6066 a b) := rfl
theorem p24269 : (c6066 a b) * TCGen.eval a b TCGen.b = (c5923 a b) := tc_inv a b (p24268 a b)
theorem p24270 : (c6066 a b) * TCGen.eval a b TCGen.a = (c6067 a b) := rfl
theorem p24271 : (c6067 a b) * TCGen.eval a b TCGen.A = (c6066 a b) := tc_inv a b (p24270 a b)
theorem p24272 : (c6067 a b) * TCGen.eval a b TCGen.b = (c6068 a b) := rfl
theorem p24273 : (c6068 a b) * TCGen.eval a b TCGen.B = (c6067 a b) := tc_inv a b (p24272 a b)
theorem p24274 : (c6068 a b) * TCGen.eval a b TCGen.A = (c6069 a b) := rfl
theorem p24275 : (c6069 a b) * TCGen.eval a b TCGen.a = (c6068 a b) := tc_inv a b (p24274 a b)
theorem p24276 : (c6069 a b) * TCGen.eval a b TCGen.B = (c6070 a b) := rfl
theorem p24277 : (c6070 a b) * TCGen.eval a b TCGen.b = (c6069 a b) := tc_inv a b (p24276 a b)
theorem p24278 : (c6070 a b) * TCGen.eval a b TCGen.a = (c6071 a b) := rfl
theorem p24279 : (c6071 a b) * TCGen.eval a b TCGen.A = (c6070 a b) := tc_inv a b (p24278 a b)
theorem p24280 : (c6071 a b) * TCGen.eval a b TCGen.b = (c6072 a b) := rfl
theorem p24281 : (c6072 a b) * TCGen.eval a b TCGen.B = (c6071 a b) := tc_inv a b (p24280 a b)
theorem p24282 : (c6072 a b) * TCGen.eval a b TCGen.A = (c6073 a b) := rfl
theorem p24283 : (c6073 a b) * TCGen.eval a b TCGen.a = (c6072 a b) := tc_inv a b (p24282 a b)
theorem p24284 : (c6073 a b) * TCGen.eval a b TCGen.B = (c6074 a b) := rfl
theorem p24285 : (c6074 a b) * TCGen.eval a b TCGen.b = (c6073 a b) := tc_inv a b (p24284 a b)
theorem p24286 : (c6074 a b) * TCGen.eval a b TCGen.a = (c5734 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p9111 a b)) (p23809 a b)) (p23811 a b)) (p24268 a b)) (p24270 a b)) (p24272 a b)) (p24274 a b)) (p24276 a b)) (p24278 a b)) (p24280 a b)) (p24282 a b)) (p24284 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p472 a b)) (p474 a b)) (p23023 a b)) rfl
theorem p24287 : (c5734 a b) * TCGen.eval a b TCGen.A = (c6074 a b) := tc_inv a b (p24286 a b)
theorem p24288 : (c5959 a b) * TCGen.eval a b TCGen.b = (c6075 a b) := rfl
theorem p24290 : (c6075 a b) * TCGen.eval a b TCGen.b = (c6023 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p9111 a b)) (p23809 a b)) (p24149 a b)) (p23969 a b)) (p23908 a b)) (p23910 a b)) (p24288 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c181 a b)) (p471 a b)) (p652 a b)) (p6632 a b)) (p23792 a b)) (p6643 a b)) (p24001 a b)) (p6636 a b)) (p24131 a b)) rfl
theorem p24291 : (c6023 a b) * TCGen.eval a b TCGen.B = (c6075 a b) := tc_inv a b (p24290 a b)
theorem p24292 : (c5958 a b) * TCGen.eval a b TCGen.a = (c6076 a b) := rfl
theorem p24294 : (c2099 a b) * TCGen.eval a b TCGen.a = (c6077 a b) := rfl
theorem p24295 : (c6077 a b) * TCGen.eval a b TCGen.A = (c2099 a b) := tc_inv a b (p24294 a b)
theorem p24297 : (c5735 a b) * TCGen.eval a b TCGen.a = (c6078 a b) := rfl
theorem p24298 : (c6078 a b) * TCGen.eval a b TCGen.A = (c5735 a b) := tc_inv a b (p24297 a b)
theorem p24299 : (c6078 a b) * TCGen.eval a b TCGen.b = (c6001 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p474 a b)) (p23027 a b)) (p24297 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p473 a b)) (p23769 a b)) (p23940 a b)) (p24072 a b)) rfl
theorem p24301 : (c5734 a b) * TCGen.eval a b TCGen.a = (c6079 a b) := rfl
theorem p24302 : (c6079 a b) * TCGen.eval a b TCGen.A = (c5734 a b) := tc_inv a b (p24301 a b)
theorem p24303 : (c6079 a b) * TCGen.eval a b TCGen.B = (c6080 a b) := rfl
theorem p24304 : (c6080 a b) * TCGen.eval a b TCGen.b = (c6079 a b) := tc_inv a b (p24303 a b)
theorem p24305 : (c6080 a b) * TCGen.eval a b TCGen.a = (c6017 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p474 a b)) (p23023 a b)) (p24301 a b)) (p24303 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p6631 a b)) (p23775 a b)) (p24112 a b)) rfl
theorem p24306 : (c6017 a b) * TCGen.eval a b TCGen.A = (c6080 a b) := tc_inv a b (p24305 a b)
theorem p24307 : (c6077 a b) * TCGen.eval a b TCGen.a = (c6081 a b) := rfl
theorem p24309 : (c6081 a b) * TCGen.eval a b TCGen.a = (c6082 a b) := rfl
theorem p24310 : (c6082 a b) * TCGen.eval a b TCGen.A = (c6081 a b) := tc_inv a b (p24309 a b)
theorem p24311 : (c6082 a b) * TCGen.eval a b TCGen.b = (c6083 a b) := rfl
theorem p24312 : (c6083 a b) * TCGen.eval a b TCGen.B = (c6082 a b) := tc_inv a b (p24311 a b)
theorem p24313 : (c6083 a b) * TCGen.eval a b TCGen.a = (c6038 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p474 a b)) (p476 a b)) (p6623 a b)) (p6633 a b)) (p24294 a b)) (p24307 a b)) (p24309 a b)) (p24311 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p473 a b)) (p23769 a b)) (p8804 a b)) (p13313 a b)) (p23906 a b)) (p24096 a b)) (p24199 a b)) rfl
theorem p24314 : (c6038 a b) * TCGen.eval a b TCGen.A = (c6083 a b) := tc_inv a b (p24313 a b)
theorem p24315 : (c2103 a b) * TCGen.eval a b TCGen.a = (c6084 a b) := rfl
theorem p24316 : (c6084 a b) * TCGen.eval a b TCGen.A = (c2103 a b) := tc_inv a b (p24315 a b)
theorem p24317 : (c6084 a b) * TCGen.eval a b TCGen.a = (c6085 a b) := rfl
theorem p24319 : (c6085 a b) * TCGen.eval a b TCGen.a = (c6086 a b) := rfl
theorem p24320 : (c6086 a b) * TCGen.eval a b TCGen.A = (c6085 a b) := tc_inv a b (p24319 a b)
theorem p24321 : (c6086 a b) * TCGen.eval a b TCGen.B = (c6087 a b) := rfl
theorem p24322 : (c6087 a b) * TCGen.eval a b TCGen.b = (c6086 a b) := tc_inv a b (p24321 a b)
theorem p24323 : (c6087 a b) * TCGen.eval a b TCGen.a = (c6088 a b) := rfl
theorem p24324 : (c6088 a b) * TCGen.eval a b TCGen.A = (c6087 a b) := tc_inv a b (p24323 a b)
theorem p24325 : (c6088 a b) * TCGen.eval a b TCGen.a = (c6089 a b) := rfl
theorem p24326 : (c6089 a b) * TCGen.eval a b TCGen.A = (c6088 a b) := tc_inv a b (p24325 a b)
theorem p24327 : (c6089 a b) * TCGen.eval a b TCGen.a = (c5979 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p474 a b)) (p476 a b)) (p6623 a b)) (p6643 a b)) (p24315 a b)) (p24317 a b)) (p24319 a b)) (p24321 a b)) (p24323 a b)) (p24325 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p6631 a b)) (p23775 a b)) (p8582 a b)) (p13803 a b)) (p23956 a b)) rfl
theorem p24328 : (c5979 a b) * TCGen.eval a b TCGen.A = (c6089 a b) := tc_inv a b (p24327 a b)
theorem p24329 : (c2146 a b) * TCGen.eval a b TCGen.A = (c6090 a b) := rfl
theorem p24330 : (c6090 a b) * TCGen.eval a b TCGen.a = (c2146 a b) := tc_inv a b (p24329 a b)
theorem p24331 : (c2146 a b) * TCGen.eval a b TCGen.a = (c6091 a b) := rfl
theorem p24332 : (c6091 a b) * TCGen.eval a b TCGen.A = (c2146 a b) := tc_inv a b (p24331 a b)
theorem p24333 : (c6091 a b) * TCGen.eval a b TCGen.b = (c6092 a b) := rfl
theorem p24334 : (c6092 a b) * TCGen.eval a b TCGen.B = (c6091 a b) := tc_inv a b (p24333 a b)
theorem p24335 : (c6092 a b) * TCGen.eval a b TCGen.A = (c6093 a b) := rfl
theorem p24336 : (c6093 a b) * TCGen.eval a b TCGen.a = (c6092 a b) := tc_inv a b (p24335 a b)
theorem p24337 : (c6093 a b) * TCGen.eval a b TCGen.a = (c6074 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p474 a b)) (p476 a b)) (p478 a b)) (p2672 a b)) (p2671 a b)) (p6275 a b)) (p6745 a b)) (p24329 a b)) (p24330 a b)) (p24331 a b)) (p24333 a b)) (p24335 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p474 a b)) (p23023 a b)) (p24287 a b)) rfl
theorem p24338 : (c6092 a b) = (c6074 a b) := tc_col a b rfl (p24336 a b) (p24337 a b)
theorem p24339 : (c6074 a b) = (c6092 a b) := tc_sym (p24338 a b)
theorem p24340 : (c6092 a b) = (c6074 a b) := tc_sym (p24339 a b)
theorem p24341 : (c6074 a b) = (c6092 a b) := tc_sym (p24340 a b)
theorem p24342 : (c6074 a b) * TCGen.eval a b TCGen.A = (c6093 a b) := tc_cong a b (p24341 a b) (p24335 a b) rfl
theorem p24344 : (c6074 a b) = (c6092 a b) := tc_sym (p24340 a b)
theorem p24345 : (c6074 a b) * TCGen.eval a b TCGen.B = (c6091 a b) := tc_cong a b (p24344 a b) (p24334 a b) rfl
theorem p24346 : (c6091 a b) * TCGen.eval a b TCGen.b = (c6074 a b) := tc_inv a b (p24345 a b)
theorem p24347 : (c2121 a b) * TCGen.eval a b TCGen.A = (c6094 a b) := rfl
theorem p24348 : (c6094 a b) * TCGen.eval a b TCGen.a = (c2121 a b) := tc_inv a b (p24347 a b)
theorem p24349 : (c2122 a b) * TCGen.eval a b TCGen.B = (c6034 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p474 a b)) (p476 a b)) (p6616 a b)) (p1762 a b)) (p1761 a b)) (p6269 a b)) (p6689 a b)) (p24347 a b)) (p24348 a b)) (p6691 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p474 a b)) (p23027 a b)) (p24185 a b)) (p24183 a b)) (p24182 a b)) rfl
theorem p24350 : (c6034 a b) * TCGen.eval a b TCGen.b = (c2122 a b) := tc_inv a b (p24349 a b)
theorem p24351 : (c6078 a b) * TCGen.eval a b TCGen.B = (c6095 a b) := rfl
theorem p24353 : (c6095 a b) * TCGen.eval a b TCGen.a = (c6096 a b) := rfl
theorem p24354 : (c6096 a b) * TCGen.eval a b TCGen.A = (c6095 a b) := tc_inv a b (p24353 a b)
theorem p24355 : (c6096 a b) * TCGen.eval a b TCGen.b = (c6097 a b) := rfl
theorem p24356 : (c6097 a b) * TCGen.eval a b TCGen.B = (c6096 a b) := tc_inv a b (p24355 a b)
theorem p24357 : (c6097 a b) * TCGen.eval a b TCGen.a = (c6098 a b) := rfl
theorem p24358 : (c6098 a b) * TCGen.eval a b TCGen.A = (c6097 a b) := tc_inv a b (p24357 a b)
theorem p24359 : (c6098 a b) * TCGen.eval a b TCGen.B = (c6099 a b) := rfl
theorem p24360 : (c6099 a b) * TCGen.eval a b TCGen.b = (c6098 a b) := tc_inv a b (p24359 a b)
theorem p24361 : (c6099 a b) * TCGen.eval a b TCGen.a = (c6100 a b) := rfl
theorem p24362 : (c6100 a b) * TCGen.eval a b TCGen.A = (c6099 a b) := tc_inv a b (p24361 a b)
theorem p24363 : (c6100 a b) * TCGen.eval a b TCGen.b = (c6101 a b) := rfl
theorem p24364 : (c6101 a b) * TCGen.eval a b TCGen.B = (c6100 a b) := tc_inv a b (p24363 a b)
theorem p24365 : (c6101 a b) * TCGen.eval a b TCGen.a = (c6021 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p474 a b)) (p23027 a b)) (p24297 a b)) (p24351 a b)) (p24353 a b)) (p24355 a b)) (p24357 a b)) (p24359 a b)) (p24361 a b)) (p24363 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p6631 a b)) (p23775 a b)) (p23869 a b)) (p23867 a b)) (p24122 a b)) rfl
theorem p24366 : (c6021 a b) * TCGen.eval a b TCGen.A = (c6101 a b) := tc_inv a b (p24365 a b)
theorem p24367 : (c2122 a b) * TCGen.eval a b TCGen.a = (c6102 a b) := rfl
theorem p24368 : (c6102 a b) * TCGen.eval a b TCGen.A = (c2122 a b) := tc_inv a b (p24367 a b)
theorem p24369 : (c6102 a b) * TCGen.eval a b TCGen.b = (c6103 a b) := rfl
theorem p24370 : (c6103 a b) * TCGen.eval a b TCGen.B = (c6102 a b) := tc_inv a b (p24369 a b)
theorem p24371 : (c6103 a b) * TCGen.eval a b TCGen.A = (c6104 a b) := rfl
theorem p24372 : (c6104 a b) * TCGen.eval a b TCGen.a = (c6103 a b) := tc_inv a b (p24371 a b)
theorem p24373 : (c6104 a b) * TCGen.eval a b TCGen.b = (c6105 a b) := rfl
theorem p24374 : (c6105 a b) * TCGen.eval a b TCGen.B = (c6104 a b) := tc_inv a b (p24373 a b)
theorem p24375 : (c6105 a b) * TCGen.eval a b TCGen.a = (c6106 a b) := rfl
theorem p24376 : (c6106 a b) * TCGen.eval a b TCGen.A = (c6105 a b) := tc_inv a b (p24375 a b)
theorem p24377 : (c6106 a b) * TCGen.eval a b TCGen.b = (c6107 a b) := rfl
theorem p24378 : (c6107 a b) * TCGen.eval a b TCGen.B = (c6106 a b) := tc_inv a b (p24377 a b)
theorem p24379 : (c6107 a b) * TCGen.eval a b TCGen.A = (c6036 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p474 a b)) (p23027 a b)) (p24185 a b)) (p24350 a b)) (p24367 a b)) (p24369 a b)) (p24371 a b)) (p24373 a b)) (p24375 a b)) (p24377 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p473 a b)) (p9111 a b)) (p23906 a b)) (p24096 a b)) (p24202 a b)) rfl
theorem p24380 : (c6036 a b) * TCGen.eval a b TCGen.a = (c6107 a b) := tc_inv a b (p24379 a b)
theorem p24381 : (c6034 a b) * TCGen.eval a b TCGen.B = (c6108 a b) := rfl
theorem p24382 : (c6108 a b) * TCGen.eval a b TCGen.b = (c6034 a b) := tc_inv a b (p24381 a b)
theorem p24383 : (c6108 a b) * TCGen.eval a b TCGen.a = (c6109 a b) := rfl
theorem p24384 : (c6109 a b) * TCGen.eval a b TCGen.A = (c6108 a b) := tc_inv a b (p24383 a b)
theorem p24385 : (c6109 a b) * TCGen.eval a b TCGen.b = (c6110 a b) := rfl
theorem p24386 : (c6110 a b) * TCGen.eval a b TCGen.B = (c6109 a b) := tc_inv a b (p24385 a b)
theorem p24387 : (c6110 a b) * TCGen.eval a b TCGen.A = (c6111 a b) := rfl
theorem p24388 : (c6111 a b) * TCGen.eval a b TCGen.a = (c6110 a b) := tc_inv a b (p24387 a b)
theorem p24389 : (c6111 a b) * TCGen.eval a b TCGen.B = (c6112 a b) := rfl
theorem p24390 : (c6112 a b) * TCGen.eval a b TCGen.b = (c6111 a b) := tc_inv a b (p24389 a b)
theorem p24391 : (c6112 a b) * TCGen.eval a b TCGen.a = (c6113 a b) := rfl
theorem p24392 : (c6113 a b) * TCGen.eval a b TCGen.A = (c6112 a b) := tc_inv a b (p24391 a b)
theorem p24393 : (c6113 a b) * TCGen.eval a b TCGen.b = (c6114 a b) := rfl
theorem p24394 : (c6114 a b) * TCGen.eval a b TCGen.B = (c6113 a b) := tc_inv a b (p24393 a b)
theorem p24395 : (c6114 a b) * TCGen.eval a b TCGen.A = (c6115 a b) := rfl
theorem p24396 : (c6115 a b) * TCGen.eval a b TCGen.a = (c6114 a b) := tc_inv a b (p24395 a b)
theorem p24397 : (c6115 a b) * TCGen.eval a b TCGen.B = (c5925 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p474 a b)) (p23027 a b)) (p24185 a b)) (p24381 a b)) (p24383 a b)) (p24385 a b)) (p24387 a b)) (p24389 a b)) (p24391 a b)) (p24393 a b)) (p24395 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p6631 a b)) (p10020 a b)) (p23815 a b)) (p23817 a b)) rfl
theorem p24398 : (c5925 a b) * TCGen.eval a b TCGen.b = (c6115 a b) := tc_inv a b (p24397 a b)
theorem p24399 : (c6079 a b) * TCGen.eval a b TCGen.b = (c6116 a b) := rfl
theorem p24401 : (c6116 a b) * TCGen.eval a b TCGen.b = (c6117 a b) := rfl
theorem p24403 : (c6117 a b) * TCGen.eval a b TCGen.b = (c6118 a b) := rfl
theorem p24405 : (c6118 a b) * TCGen.eval a b TCGen.a = (c6119 a b) := rfl
theorem p24407 : (c6119 a b) * TCGen.eval a b TCGen.b = (c6020 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p474 a b)) (p23027 a b)) (p23025 a b)) (p23020 a b)) (p24301 a b)) (p24399 a b)) (p24401 a b)) (p24403 a b)) (p24405 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p473 a b)) (p471 a b)) (p652 a b)) (p23775 a b)) (p23869 a b)) (p24119 a b)) rfl
theorem p24409 : (c6095 a b) * TCGen.eval a b TCGen.B = (c6120 a b) := rfl
theorem p24410 : (c6120 a b) * TCGen.eval a b TCGen.b = (c6095 a b) := tc_inv a b (p24409 a b)
theorem p24411 : (c6120 a b) * TCGen.eval a b TCGen.B = (c6121 a b) := rfl
theorem p24412 : (c6121 a b) * TCGen.eval a b TCGen.b = (c6120 a b) := tc_inv a b (p24411 a b)
theorem p24413 : (c6121 a b) * TCGen.eval a b TCGen.a = (c6122 a b) := rfl
theorem p24415 : (c6122 a b) * TCGen.eval a b TCGen.B = (c6022 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p474 a b)) (p23023 a b)) (p23021 a b)) (p23024 a b)) (p24297 a b)) (p24351 a b)) (p24409 a b)) (p24411 a b)) (p24413 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c182 a b)) (p6631 a b)) (p653 a b)) (p470 a b)) (p23769 a b)) (p23893 a b)) (p24125 a b)) rfl
theorem p24417 : (c6079 a b) * TCGen.eval a b TCGen.a = (c6123 a b) := rfl
theorem p24419 : (c6017 a b) * TCGen.eval a b TCGen.a = (c6124 a b) := rfl
theorem p24422 : (c6078 a b) * TCGen.eval a b TCGen.a = (c6125 a b) := rfl
theorem p24423 : (c6125 a b) * TCGen.eval a b TCGen.A = (c6078 a b) := tc_inv a b (p24422 a b)
theorem p24428 : (c6081 a b) * TCGen.eval a b TCGen.b = (c6127 a b) := rfl
theorem p24429 : (c6127 a b) * TCGen.eval a b TCGen.B = (c6081 a b) := tc_inv a b (p24428 a b)
theorem p24430 : (c6127 a b) * TCGen.eval a b TCGen.a = (c6128 a b) := rfl
theorem p24432 : (c6128 a b) * TCGen.eval a b TCGen.a = (c6129 a b) := rfl
theorem p24434 : (c6129 a b) * TCGen.eval a b TCGen.b = (c6093 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p476 a b)) (p6623 a b)) (p6633 a b)) (p24294 a b)) (p24307 a b)) (p24428 a b)) (p24430 a b)) (p24432 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p23023 a b)) (p24287 a b)) (p24342 a b)) rfl
theorem p24435 : (c6093 a b) * TCGen.eval a b TCGen.B = (c6129 a b) := tc_inv a b (p24434 a b)
theorem p24436 : (c6085 a b) * TCGen.eval a b TCGen.B = (c6130 a b) := rfl
theorem p24437 : (c6130 a b) * TCGen.eval a b TCGen.b = (c6085 a b) := tc_inv a b (p24436 a b)
theorem p24438 : (c6130 a b) * TCGen.eval a b TCGen.a = (c6131 a b) := rfl
theorem p24440 : (c6131 a b) * TCGen.eval a b TCGen.a = (c6132 a b) := rfl
theorem p24441 : (c6132 a b) * TCGen.eval a b TCGen.A = (c6131 a b) := tc_inv a b (p24440 a b)
theorem p24442 : (c6132 a b) * TCGen.eval a b TCGen.B = (c6033 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p476 a b)) (p6623 a b)) (p6643 a b)) (p24315 a b)) (p24317 a b)) (p24436 a b)) (p24438 a b)) (p24440 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p23027 a b)) (p24185 a b)) (p24183 a b)) rfl
theorem p24443 : (c6033 a b) * TCGen.eval a b TCGen.b = (c6132 a b) := tc_inv a b (p24442 a b)
theorem p24444 : (c6124 a b) * TCGen.eval a b TCGen.a = (c6133 a b) := rfl
theorem p24446 : (c6133 a b) * TCGen.eval a b TCGen.a = (c6134 a b) := rfl
theorem p24448 : (c6134 a b) * TCGen.eval a b TCGen.b = (c6135 a b) := rfl
theorem p24450 : (c6135 a b) * TCGen.eval a b TCGen.a = (c6093 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p476 a b)) (p6623 a b)) (p23793 a b)) (p6631 a b)) (p10020 a b)) (p13804 a b)) (p8581 a b)) (p24112 a b)) (p24419 a b)) (p24444 a b)) (p24446 a b)) (p24448 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p23023 a b)) (p24287 a b)) (p24342 a b)) rfl
theorem p24452 : (c6077 a b) * TCGen.eval a b TCGen.b = (c6136 a b) := rfl
theorem p24453 : (c6136 a b) * TCGen.eval a b TCGen.B = (c6077 a b) := tc_inv a b (p24452 a b)
theorem p24454 : (c6136 a b) * TCGen.eval a b TCGen.A = (c6137 a b) := rfl
theorem p24455 : (c6137 a b) * TCGen.eval a b TCGen.a = (c6136 a b) := tc_inv a b (p24454 a b)
theorem p24456 : (c6136 a b) * TCGen.eval a b TCGen.a = (c2137 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p476 a b)) (p6623 a b)) (p6633 a b)) (p24131 a b)) (p24130 a b)) (p24294 a b)) (p24452 a b)) (p24454 a b)) (p24455 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p476 a b)) (p6616 a b)) (p1762 a b)) (p1760 a b)) (p1759 a b)) (p6725 a b)) rfl
theorem p24457 : (c2137 a b) * TCGen.eval a b TCGen.A = (c6136 a b) := tc_inv a b (p24456 a b)
theorem p24458 : (c2288 a b) * TCGen.eval a b TCGen.b = (c6138 a b) := rfl
theorem p24459 : (c6138 a b) * TCGen.eval a b TCGen.B = (c2288 a b) := tc_inv a b (p24458 a b)
theorem p24460 : (c6138 a b) * TCGen.eval a b TCGen.b = (c6139 a b) := rfl
theorem p24461 : (c6139 a b) * TCGen.eval a b TCGen.B = (c6138 a b) := tc_inv a b (p24460 a b)
theorem p24462 : (c6139 a b) * TCGen.eval a b TCGen.a = (c6140 a b) := rfl
theorem p24464 : (c6140 a b) * TCGen.eval a b TCGen.a = (c6141 a b) := rfl
theorem p24465 : (c6141 a b) * TCGen.eval a b TCGen.A = (c6140 a b) := tc_inv a b (p24464 a b)
theorem p24466 : (c6141 a b) * TCGen.eval a b TCGen.b = (c4282 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p476 a b)) (p6623 a b)) (p6633 a b)) (p6635 a b)) (p6637 a b)) (p24021 a b)) (p24458 a b)) (p24460 a b)) (p24462 a b)) (p24464 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p23023 a b)) (p23021 a b)) (p23003 a b)) (p11458 a b)) (p23012 a b)) rfl
theorem p24467 : (c4282 a b) * TCGen.eval a b TCGen.B = (c6141 a b) := tc_inv a b (p24466 a b)
theorem p24468 : (c6084 a b) * TCGen.eval a b TCGen.B = (c6142 a b) := rfl
theorem p24469 : (c6142 a b) * TCGen.eval a b TCGen.b = (c6084 a b) := tc_inv a b (p24468 a b)
theorem p24470 : (c6142 a b) * TCGen.eval a b TCGen.A = (c6143 a b) := rfl
theorem p24471 : (c6143 a b) * TCGen.eval a b TCGen.a = (c6142 a b) := tc_inv a b (p24470 a b)
theorem p24472 : (c6143 a b) * TCGen.eval a b TCGen.a = (c5768 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p476 a b)) (p6623 a b)) (p6643 a b)) (p24257 a b)) (p24256 a b)) (p24315 a b)) (p24468 a b)) (p24470 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p476 a b)) (p478 a b)) (p2672 a b)) (p2670 a b)) (p2669 a b)) (p7964 a b)) (p23137 a b)) rfl
theorem p24473 : (c6142 a b) = (c5768 a b) := tc_col a b rfl (p24471 a b) (p24472 a b)
theorem p24474 : (c5768 a b) = (c6142 a b) := tc_sym (p24473 a b)
theorem p24475 : (c6142 a b) = (c5768 a b) := tc_sym (p24474 a b)
theorem p24476 : (c5768 a b) = (c6142 a b) := tc_sym (p24475 a b)
theorem p24477 : (c5768 a b) * TCGen.eval a b TCGen.A = (c6143 a b) := tc_cong a b (p24476 a b) (p24470 a b) rfl
theorem p24479 : (c5768 a b) = (c6142 a b) := tc_sym (p24475 a b)
theorem p24480 : (c5768 a b) * TCGen.eval a b TCGen.b = (c6084 a b) := tc_cong a b (p24479 a b) (p24469 a b) rfl
theorem p24482 : (c2288 a b) * TCGen.eval a b TCGen.B = (c6144 a b) := rfl
theorem p24483 : (c6144 a b) * TCGen.eval a b TCGen.b = (c2288 a b) := tc_inv a b (p24482 a b)
theorem p24484 : (c6144 a b) * TCGen.eval a b TCGen.B = (c6145 a b) := rfl
theorem p24485 : (c6145 a b) * TCGen.eval a b TCGen.b = (c6144 a b) := tc_inv a b (p24484 a b)
theorem p24486 : (c6145 a b) * TCGen.eval a b TCGen.a = (c6146 a b) := rfl
theorem p24488 : (c6146 a b) * TCGen.eval a b TCGen.a = (c6147 a b) := rfl
theorem p24489 : (c6147 a b) * TCGen.eval a b TCGen.A = (c6146 a b) := tc_inv a b (p24488 a b)
theorem p24490 : (c6147 a b) * TCGen.eval a b TCGen.B = (c4811 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p476 a b)) (p6623 a b)) (p6643 a b)) (p24001 a b)) (p6637 a b)) (p24021 a b)) (p24482 a b)) (p24484 a b)) (p24486 a b)) (p24488 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p23027 a b)) (p23025 a b)) (p23003 a b)) (p11458 a b)) (p23009 a b)) rfl
theorem p24491 : (c4811 a b) * TCGen.eval a b TCGen.b = (c6147 a b) := tc_inv a b (p24490 a b)
theorem p24492 : (c5240 a b) * TCGen.eval a b TCGen.a = (c6148 a b) := rfl
theorem p24494 : (c6148 a b) * TCGen.eval a b TCGen.b = (c6149 a b) := rfl
theorem p24496 : (c6149 a b) * TCGen.eval a b TCGen.a = (c6150 a b) := rfl
theorem p24498 : (c6150 a b) * TCGen.eval a b TCGen.B = (c6151 a b) := rfl
theorem p24500 : (c6151 a b) * TCGen.eval a b TCGen.a = (c6108 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p476 a b)) (p478 a b)) (p6275 a b)) (p6340 a b)) (p6344 a b)) (p7487 a b)) (p7576 a b)) (p19392 a b)) (p24492 a b)) (p24494 a b)) (p24496 a b)) (p24498 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p23027 a b)) (p24185 a b)) (p24381 a b)) rfl
theorem p24502 : (c2432 a b) * TCGen.eval a b TCGen.b = (c6152 a b) := rfl
theorem p24503 : (c6152 a b) * TCGen.eval a b TCGen.B = (c2432 a b) := tc_inv a b (p24502 a b)
theorem p24504 : (c6152 a b) * TCGen.eval a b TCGen.A = (c6153 a b) := rfl
theorem p24506 : (c6153 a b) * TCGen.eval a b TCGen.b = (c6154 a b) := rfl
theorem p24508 : (c6154 a b) * TCGen.eval a b TCGen.a = (c6155 a b) := rfl
theorem p24509 : (c6155 a b) * TCGen.eval a b TCGen.A = (c6154 a b) := tc_inv a b (p24508 a b)
theorem p24510 : (c6155 a b) * TCGen.eval a b TCGen.b = (c6156 a b) := rfl
theorem p24511 : (c6156 a b) * TCGen.eval a b TCGen.B = (c6155 a b) := tc_inv a b (p24510 a b)
theorem p24512 : (c6156 a b) * TCGen.eval a b TCGen.A = (c6157 a b) := rfl
theorem p24513 : (c6157 a b) * TCGen.eval a b TCGen.a = (c6156 a b) := tc_inv a b (p24512 a b)
theorem p24514 : (c6157 a b) * TCGen.eval a b TCGen.b = (c6158 a b) := rfl
theorem p24515 : (c6158 a b) * TCGen.eval a b TCGen.B = (c6157 a b) := tc_inv a b (p24514 a b)
theorem p24516 : (c6158 a b) * TCGen.eval a b TCGen.a = (c6080 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p476 a b)) (p478 a b)) (p2672 a b)) (p7964 a b)) (p7962 a b)) (p24502 a b)) (p24504 a b)) (p24506 a b)) (p24508 a b)) (p24510 a b)) (p24512 a b)) (p24514 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p23023 a b)) (p24301 a b)) (p24303 a b)) rfl
theorem p24517 : (c6080 a b) * TCGen.eval a b TCGen.A = (c6158 a b) := tc_inv a b (p24516 a b)
theorem p24518 : (c2044 a b) * TCGen.eval a b TCGen.b = (c6159 a b) := rfl
theorem p24519 : (c6159 a b) * TCGen.eval a b TCGen.B = (c2044 a b) := tc_inv a b (p24518 a b)
theorem p24520 : (c6159 a b) * TCGen.eval a b TCGen.A = (c6160 a b) := rfl
theorem p24521 : (c6160 a b) * TCGen.eval a b TCGen.a = (c6159 a b) := tc_inv a b (p24520 a b)
theorem p24522 : (c6160 a b) * TCGen.eval a b TCGen.B = (c6161 a b) := rfl
theorem p24523 : (c6161 a b) * TCGen.eval a b TCGen.b = (c6160 a b) := tc_inv a b (p24522 a b)
theorem p24524 : (c6161 a b) * TCGen.eval a b TCGen.a = (c6162 a b) := rfl
theorem p24526 : (c6162 a b) * TCGen.eval a b TCGen.b = (c6163 a b) := rfl
theorem p24528 : (c6163 a b) * TCGen.eval a b TCGen.A = (c6164 a b) := rfl
theorem p24530 : (c6164 a b) * TCGen.eval a b TCGen.B = (c6165 a b) := rfl
theorem p24531 : (c6165 a b) * TCGen.eval a b TCGen.b = (c6164 a b) := tc_inv a b (p24530 a b)
theorem p24532 : (c6165 a b) * TCGen.eval a b TCGen.a = (c6095 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p476 a b)) (p478 a b)) (p2672 a b)) (p11976 a b)) (p6470 a b)) (p24518 a b)) (p24520 a b)) (p24522 a b)) (p24524 a b)) (p24526 a b)) (p24528 a b)) (p24530 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p23027 a b)) (p24297 a b)) (p24351 a b)) rfl
theorem p24533 : (c6095 a b) * TCGen.eval a b TCGen.A = (c6165 a b) := tc_inv a b (p24532 a b)
theorem p24534 : (c2123 a b) * TCGen.eval a b TCGen.b = (c6108 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p476 a b)) (p478 a b)) (p480 a b)) (p523 a b)) (p6269 a b)) (p6334 a b)) (p8041 a b)) (p6758 a b)) (p6691 a b)) (p6693 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p23023 a b)) (p23021 a b)) (p23024 a b)) (p24185 a b)) (p24381 a b)) rfl
theorem p24535 : (c6108 a b) * TCGen.eval a b TCGen.B = (c2123 a b) := tc_inv a b (p24534 a b)
theorem p24536 : (c6091 a b) * TCGen.eval a b TCGen.B = (c6166 a b) := rfl
theorem p24538 : (c6166 a b) * TCGen.eval a b TCGen.B = (c6073 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p476 a b)) (p6616 a b)) (p522 a b)) (p481 a b)) (p6275 a b)) (p6340 a b)) (p7495 a b)) (p6748 a b)) (p24331 a b)) (p24536 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c183 a b)) (p23027 a b)) (p23025 a b)) (p23020 a b)) (p24287 a b)) (p24285 a b)) rfl
theorem p24540 : (c6091 a b) * TCGen.eval a b TCGen.a = (c6167 a b) := rfl
theorem p24543 : (c6125 a b) * TCGen.eval a b TCGen.a = (c6168 a b) := rfl
theorem p24544 : (c6168 a b) * TCGen.eval a b TCGen.A = (c6125 a b) := tc_inv a b (p24543 a b)
theorem p24545 : (c6168 a b) * TCGen.eval a b TCGen.b = (c6169 a b) := rfl
theorem p24546 : (c6169 a b) * TCGen.eval a b TCGen.B = (c6168 a b) := tc_inv a b (p24545 a b)
theorem p24547 : (c6169 a b) * TCGen.eval a b TCGen.a = (c6170 a b) := rfl
theorem p24548 : (c6170 a b) * TCGen.eval a b TCGen.A = (c6169 a b) := tc_inv a b (p24547 a b)
theorem p24549 : (c6170 a b) * TCGen.eval a b TCGen.a = (c6094 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c184 a b)) (p6623 a b)) (p23793 a b)) (p474 a b)) (p23027 a b)) (p24297 a b)) (p24422 a b)) (p24543 a b)) (p24545 a b)) (p24547 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c184 a b)) (p6616 a b)) (p1762 a b)) (p1760 a b)) (p13755 a b)) (p6689 a b)) (p24347 a b)) rfl
theorem p24550 : (c6094 a b) * TCGen.eval a b TCGen.A = (c6170 a b) := tc_inv a b (p24549 a b)
theorem p24551 : (c6123 a b) * TCGen.eval a b TCGen.a = (c6171 a b) := rfl
theorem p24552 : (c6171 a b) * TCGen.eval a b TCGen.A = (c6123 a b) := tc_inv a b (p24551 a b)
theorem p24553 : (c6171 a b) * TCGen.eval a b TCGen.B = (c6172 a b) := rfl
theorem p24554 : (c6172 a b) * TCGen.eval a b TCGen.b = (c6171 a b) := tc_inv a b (p24553 a b)
theorem p24555 : (c6172 a b) * TCGen.eval a b TCGen.a = (c6173 a b) := rfl
theorem p24556 : (c6173 a b) * TCGen.eval a b TCGen.A = (c6172 a b) := tc_inv a b (p24555 a b)
theorem p24557 : (c6173 a b) * TCGen.eval a b TCGen.a = (c6090 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c184 a b)) (p6623 a b)) (p23793 a b)) (p474 a b)) (p23023 a b)) (p24301 a b)) (p24417 a b)) (p24551 a b)) (p24553 a b)) (p24555 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c184 a b)) (p478 a b)) (p2672 a b)) (p2670 a b)) (p11958 a b)) (p6745 a b)) (p24329 a b)) rfl
theorem p24558 : (c6090 a b) * TCGen.eval a b TCGen.A = (c6173 a b) := tc_inv a b (p24557 a b)
theorem p24559 : (c5979 a b) * TCGen.eval a b TCGen.a = (c6174 a b) := rfl
theorem p24561 : (c6174 a b) * TCGen.eval a b TCGen.b = (c6175 a b) := rfl
theorem p24562 : (c6175 a b) * TCGen.eval a b TCGen.B = (c6174 a b) := tc_inv a b (p24561 a b)
theorem p24563 : (c6175 a b) * TCGen.eval a b TCGen.A = (c6176 a b) := rfl
theorem p24564 : (c6176 a b) * TCGen.eval a b TCGen.a = (c6175 a b) := tc_inv a b (p24563 a b)
theorem p24565 : (c6176 a b) * TCGen.eval a b TCGen.a = (c6061 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c184 a b)) (p6623 a b)) (p23793 a b)) (p6631 a b)) (p23775 a b)) (p23776 a b)) (p10020 a b)) (p23956 a b)) (p24328 a b)) (p24327 a b)) (p24559 a b)) (p24561 a b)) (p24563 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c184 a b)) (p6623 a b)) (p6643 a b)) (p24257 a b)) rfl
theorem p24566 : (c6175 a b) = (c6061 a b) := tc_col a b rfl (p24564 a b) (p24565 a b)
theorem p24567 : (c6061 a b) = (c6175 a b) := tc_sym (p24566 a b)
theorem p24568 : (c6175 a b) = (c6061 a b) := tc_sym (p24567 a b)
theorem p24569 : (c6061 a b) = (c6175 a b) := tc_sym (p24568 a b)
theorem p24570 : (c6061 a b) * TCGen.eval a b TCGen.A = (c6176 a b) := tc_cong a b (p24569 a b) (p24563 a b) rfl
theorem p24572 : (c6061 a b) = (c6175 a b) := tc_sym (p24568 a b)
theorem p24573 : (c6061 a b) * TCGen.eval a b TCGen.B = (c6174 a b) := tc_cong a b (p24572 a b) (p24562 a b) rfl
theorem p24574 : (c6174 a b) * TCGen.eval a b TCGen.b = (c6061 a b) := tc_inv a b (p24573 a b)
theorem p24575 : (c6023 a b) * TCGen.eval a b TCGen.A = (c6177 a b) := rfl
theorem p24578 : (c6077 a b) * TCGen.eval a b TCGen.B = (c6178 a b) := rfl
theorem p24580 : (c6178 a b) * TCGen.eval a b TCGen.a = (c6179 a b) := rfl
theorem p24582 : (c6179 a b) * TCGen.eval a b TCGen.b = (c6180 a b) := rfl
theorem p24584 : (c6180 a b) * TCGen.eval a b TCGen.a = (c6181 a b) := rfl
theorem p24586 : (c6181 a b) * TCGen.eval a b TCGen.B = (c6182 a b) := rfl
theorem p24587 : (c6182 a b) * TCGen.eval a b TCGen.b = (c6181 a b) := tc_inv a b (p24586 a b)
theorem p24590 : (c6076 a b) * TCGen.eval a b TCGen.b = (c6183 a b) := rfl
theorem p24592 : (c6183 a b) * TCGen.eval a b TCGen.A = (c6184 a b) := rfl
theorem p24593 : (c6184 a b) * TCGen.eval a b TCGen.a = (c6183 a b) := tc_inv a b (p24592 a b)
theorem p24594 : (c6184 a b) * TCGen.eval a b TCGen.b = (c6185 a b) := rfl
theorem p24595 : (c6185 a b) * TCGen.eval a b TCGen.B = (c6184 a b) := tc_inv a b (p24594 a b)
theorem p24596 : (c6185 a b) * TCGen.eval a b TCGen.a = (c6186 a b) := rfl
theorem p24597 : (c6186 a b) * TCGen.eval a b TCGen.A = (c6185 a b) := tc_inv a b (p24596 a b)
theorem p24598 : (c6186 a b) * TCGen.eval a b TCGen.b = (c6187 a b) := rfl
theorem p24599 : (c6187 a b) * TCGen.eval a b TCGen.B = (c6186 a b) := tc_inv a b (p24598 a b)
theorem p24600 : (c6187 a b) * TCGen.eval a b TCGen.A = (c6188 a b) := rfl
theorem p24601 : (c6188 a b) * TCGen.eval a b TCGen.a = (c6187 a b) := tc_inv a b (p24600 a b)
theorem p24602 : (c6188 a b) * TCGen.eval a b TCGen.b = (c6094 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c184 a b)) (p6623 a b)) (p6633 a b)) (p24131 a b)) (p24129 a b)) (p24292 a b)) (p24590 a b)) (p24592 a b)) (p24594 a b)) (p24596 a b)) (p24598 a b)) (p24600 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c184 a b)) (p6616 a b)) (p6269 a b)) (p6689 a b)) (p24347 a b)) rfl
theorem p24603 : (c6094 a b) * TCGen.eval a b TCGen.B = (c6188 a b) := tc_inv a b (p24602 a b)
theorem p24604 : (c6075 a b) * TCGen.eval a b TCGen.a = (c6189 a b) := rfl
theorem p24606 : (c6189 a b) * TCGen.eval a b TCGen.b = (c6190 a b) := rfl
theorem p24608 : (c6190 a b) * TCGen.eval a b TCGen.A = (c6191 a b) := rfl
theorem p24610 : (c6191 a b) * TCGen.eval a b TCGen.B = (c6192 a b) := rfl
theorem p24612 : (c6192 a b) * TCGen.eval a b TCGen.a = (c6193 a b) := rfl
theorem p24613 : (c6193 a b) * TCGen.eval a b TCGen.A = (c6192 a b) := tc_inv a b (p24612 a b)
theorem p24614 : (c6193 a b) * TCGen.eval a b TCGen.b = (c6194 a b) := rfl
theorem p24615 : (c6194 a b) * TCGen.eval a b TCGen.B = (c6193 a b) := tc_inv a b (p24614 a b)
theorem p24616 : (c6194 a b) * TCGen.eval a b TCGen.A = (c6195 a b) := rfl
theorem p24617 : (c6195 a b) * TCGen.eval a b TCGen.a = (c6194 a b) := tc_inv a b (p24616 a b)
theorem p24618 : (c6195 a b) * TCGen.eval a b TCGen.B = (c2010 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c184 a b)) (p6623 a b)) (p6633 a b)) (p24131 a b)) (p24291 a b)) (p24604 a b)) (p24606 a b)) (p24608 a b)) (p24610 a b)) (p24612 a b)) (p24614 a b)) (p24616 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c184 a b)) (p478 a b)) (p6275 a b)) (p6340 a b)) (p6342 a b)) rfl
theorem p24619 : (c2010 a b) * TCGen.eval a b TCGen.b = (c6195 a b) := tc_inv a b (p24618 a b)
theorem p24620 : (c6084 a b) * TCGen.eval a b TCGen.b = (c6196 a b) := rfl
theorem p24622 : (c6196 a b) * TCGen.eval a b TCGen.b = (c5767 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c184 a b)) (p6623 a b)) (p6633 a b)) (p6635 a b)) (p24000 a b)) (p24315 a b)) (p24620 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c184 a b)) (p6616 a b)) (p522 a b)) (p481 a b)) (p2672 a b)) (p11976 a b)) (p23259 a b)) (p23287 a b)) (p23137 a b)) (p23135 a b)) rfl
theorem p24624 : (c6178 a b) * TCGen.eval a b TCGen.B = (c6197 a b) := rfl
theorem p24625 : (c6197 a b) * TCGen.eval a b TCGen.b = (c6178 a b) := tc_inv a b (p24624 a b)
theorem p24626 : (c6197 a b) * TCGen.eval a b TCGen.B = (c6136 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c184 a b)) (p6623 a b)) (p6643 a b)) (p24001 a b)) (p6636 a b)) (p24294 a b)) (p24578 a b)) (p24624 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c184 a b)) (p478 a b)) (p480 a b)) (p523 a b)) (p1762 a b)) (p13777 a b)) (p22926 a b)) (p23148 a b)) (p24457 a b)) rfl
theorem p24627 : (c6136 a b) * TCGen.eval a b TCGen.b = (c6197 a b) := tc_inv a b (p24626 a b)
theorem p24628 : (c2147 a b) * TCGen.eval a b TCGen.a = (c6198 a b) := rfl
theorem p24629 : (c6198 a b) * TCGen.eval a b TCGen.A = (c2147 a b) := tc_inv a b (p24628 a b)
theorem p24630 : (c6198 a b) * TCGen.eval a b TCGen.b = (c6199 a b) := rfl
theorem p24631 : (c6199 a b) * TCGen.eval a b TCGen.B = (c6198 a b) := tc_inv a b (p24630 a b)
theorem p24632 : (c6199 a b) * TCGen.eval a b TCGen.b = (c6200 a b) := rfl
theorem p24634 : (c6200 a b) * TCGen.eval a b TCGen.a = (c5726 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p6275 a b)) (p6745 a b)) (p6747 a b)) (p24628 a b)) (p24630 a b)) (p24632 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p479 a b)) (p6616 a b)) (p1762 a b)) (p6725 a b)) (p23149 a b)) rfl
theorem p24635 : (c5726 a b) * TCGen.eval a b TCGen.A = (c6200 a b) := tc_inv a b (p24634 a b)
theorem p24636 : (c6198 a b) * TCGen.eval a b TCGen.B = (c6201 a b) := rfl
theorem p24638 : (c6201 a b) * TCGen.eval a b TCGen.B = (c6200 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p6275 a b)) (p6340 a b)) (p7495 a b)) (p24628 a b)) (p24636 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p480 a b)) (p523 a b)) (p1762 a b)) (p13777 a b)) (p22926 a b)) (p24635 a b)) rfl
theorem p24639 : (c6200 a b) * TCGen.eval a b TCGen.b = (c6201 a b) := tc_inv a b (p24638 a b)
theorem p24640 : (c2432 a b) * TCGen.eval a b TCGen.a = (c6202 a b) := rfl
theorem p24641 : (c6202 a b) * TCGen.eval a b TCGen.A = (c2432 a b) := tc_inv a b (p24640 a b)
theorem p24642 : (c6202 a b) * TCGen.eval a b TCGen.a = (c6203 a b) := rfl
theorem p24644 : (c6203 a b) * TCGen.eval a b TCGen.b = (c6204 a b) := rfl
theorem p24646 : (c6204 a b) * TCGen.eval a b TCGen.a = (c6176 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p6275 a b)) (p11957 a b)) (p2669 a b)) (p7964 a b)) (p7962 a b)) (p24640 a b)) (p24642 a b)) (p24644 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p479 a b)) (p477 a b)) (p475 a b)) (p23792 a b)) (p6643 a b)) (p24257 a b)) (p24570 a b)) rfl
theorem p24648 : (c5496 a b) * TCGen.eval a b TCGen.b = (c6205 a b) := rfl
theorem p24649 : (c6205 a b) * TCGen.eval a b TCGen.B = (c5496 a b) := tc_inv a b (p24648 a b)
theorem p24650 : (c6205 a b) * TCGen.eval a b TCGen.A = (c6206 a b) := rfl
theorem p24651 : (c6206 a b) * TCGen.eval a b TCGen.a = (c6205 a b) := tc_inv a b (p24650 a b)
theorem p24652 : (c6205 a b) * TCGen.eval a b TCGen.a = (c4223 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p6275 a b)) (p11957 a b)) (p21521 a b)) (p21746 a b)) (p21745 a b)) (p21523 a b)) (p24648 a b)) (p24650 a b)) (p24651 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p6275 a b)) (p6340 a b)) (p6342 a b)) (p11984 a b)) (p11985 a b)) (p14449 a b)) rfl
theorem p24653 : (c4223 a b) * TCGen.eval a b TCGen.A = (c6205 a b) := tc_inv a b (p24652 a b)
theorem p24654 : (c5495 a b) * TCGen.eval a b TCGen.b = (c6207 a b) := rfl
theorem p24655 : (c6207 a b) * TCGen.eval a b TCGen.B = (c5495 a b) := tc_inv a b (p24654 a b)
theorem p24656 : (c6207 a b) * TCGen.eval a b TCGen.a = (c6208 a b) := rfl
theorem p24657 : (c6208 a b) * TCGen.eval a b TCGen.A = (c6207 a b) := tc_inv a b (p24656 a b)
theorem p24658 : (c6208 a b) * TCGen.eval a b TCGen.a = (c6209 a b) := rfl
theorem p24659 : (c6209 a b) * TCGen.eval a b TCGen.A = (c6208 a b) := tc_inv a b (p24658 a b)
theorem p24660 : (c6209 a b) * TCGen.eval a b TCGen.b = (c6210 a b) := rfl
theorem p24661 : (c6210 a b) * TCGen.eval a b TCGen.B = (c6209 a b) := tc_inv a b (p24660 a b)
theorem p24662 : (c6210 a b) * TCGen.eval a b TCGen.b = (c6211 a b) := rfl
theorem p24663 : (c6211 a b) * TCGen.eval a b TCGen.B = (c6210 a b) := tc_inv a b (p24662 a b)
theorem p24664 : (c6211 a b) * TCGen.eval a b TCGen.a = (c6212 a b) := rfl
theorem p24665 : (c6212 a b) * TCGen.eval a b TCGen.A = (c6211 a b) := tc_inv a b (p24664 a b)
theorem p24666 : (c6212 a b) * TCGen.eval a b TCGen.a = (c6213 a b) := rfl
theorem p24667 : (c6213 a b) * TCGen.eval a b TCGen.A = (c6212 a b) := tc_inv a b (p24666 a b)
theorem p24668 : (c6213 a b) * TCGen.eval a b TCGen.b = (c5585 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p6275 a b)) (p11957 a b)) (p21521 a b)) (p24654 a b)) (p24656 a b)) (p24658 a b)) (p24660 a b)) (p24662 a b)) (p24664 a b)) (p24666 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p479 a b)) (p6616 a b)) (p1762 a b)) (p1760 a b)) (p21827 a b)) rfl
theorem p24669 : (c5585 a b) * TCGen.eval a b TCGen.B = (c6213 a b) := tc_inv a b (p24668 a b)
theorem p24670 : (c1005 a b) * TCGen.eval a b TCGen.B = (c6090 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p6275 a b)) (p11957 a b)) (p2668 a b)) (p2666 a b)) (p2665 a b)) (p11931 a b)) (p2999 a b)) (p11261 a b)) (p11260 a b)) (p3001 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p6275 a b)) (p6745 a b)) (p24329 a b)) (p24558 a b)) (p24557 a b)) rfl
theorem p24671 : (c6090 a b) * TCGen.eval a b TCGen.b = (c1005 a b) := tc_inv a b (p24670 a b)
theorem p24672 : (c5500 a b) * TCGen.eval a b TCGen.a = (c6214 a b) := rfl
theorem p24674 : (c6214 a b) * TCGen.eval a b TCGen.a = (c6215 a b) := rfl
theorem p24675 : (c6215 a b) * TCGen.eval a b TCGen.A = (c6214 a b) := tc_inv a b (p24674 a b)
theorem p24676 : (c6215 a b) * TCGen.eval a b TCGen.B = (c6216 a b) := rfl
theorem p24677 : (c6216 a b) * TCGen.eval a b TCGen.b = (c6215 a b) := tc_inv a b (p24676 a b)
theorem p24678 : (c6216 a b) * TCGen.eval a b TCGen.B = (c4745 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p6275 a b)) (p11957 a b)) (p2668 a b)) (p21535 a b)) (p24672 a b)) (p24674 a b)) (p24676 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p480 a b)) (p523 a b)) (p1762 a b)) (p1760 a b)) (p1758 a b)) (p16316 a b)) (p16314 a b)) (p16311 a b)) rfl
theorem p24679 : (c4745 a b) * TCGen.eval a b TCGen.b = (c6216 a b) := tc_inv a b (p24678 a b)
theorem p24680 : (c6166 a b) * TCGen.eval a b TCGen.a = (c6217 a b) := rfl
theorem p24682 : (c6217 a b) * TCGen.eval a b TCGen.b = (c6218 a b) := rfl
theorem p24683 : (c6218 a b) * TCGen.eval a b TCGen.B = (c6217 a b) := tc_inv a b (p24682 a b)
theorem p24684 : (c6218 a b) * TCGen.eval a b TCGen.a = (c6219 a b) := rfl
theorem p24685 : (c6219 a b) * TCGen.eval a b TCGen.A = (c6218 a b) := tc_inv a b (p24684 a b)
theorem p24686 : (c6219 a b) * TCGen.eval a b TCGen.B = (c2444 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p6275 a b)) (p6745 a b)) (p24331 a b)) (p24536 a b)) (p24680 a b)) (p24682 a b)) (p24684 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p480 a b)) (p6233 a b)) (p106 a b)) (p1953 a b)) (p1951 a b)) (p7054 a b)) (p8007 a b)) (p7994 a b)) rfl
theorem p24687 : (c2444 a b) * TCGen.eval a b TCGen.b = (c6219 a b) := tc_inv a b (p24686 a b)
theorem p24688 : (c1005 a b) * TCGen.eval a b TCGen.a = (c6220 a b) := rfl
theorem p24689 : (c6220 a b) * TCGen.eval a b TCGen.A = (c1005 a b) := tc_inv a b (p24688 a b)
theorem p24690 : (c6220 a b) * TCGen.eval a b TCGen.b = (c6221 a b) := rfl
theorem p24692 : (c6221 a b) * TCGen.eval a b TCGen.A = (c6222 a b) := rfl
theorem p24693 : (c6222 a b) * TCGen.eval a b TCGen.a = (c6221 a b) := tc_inv a b (p24692 a b)
theorem p24694 : (c6222 a b) * TCGen.eval a b TCGen.b = (c6223 a b) := rfl
theorem p24695 : (c6223 a b) * TCGen.eval a b TCGen.B = (c6222 a b) := tc_inv a b (p24694 a b)
theorem p24696 : (c6223 a b) * TCGen.eval a b TCGen.a = (c6224 a b) := rfl
theorem p24697 : (c6224 a b) * TCGen.eval a b TCGen.A = (c6223 a b) := tc_inv a b (p24696 a b)
theorem p24698 : (c6224 a b) * TCGen.eval a b TCGen.b = (c6225 a b) := rfl
theorem p24699 : (c6225 a b) * TCGen.eval a b TCGen.B = (c6224 a b) := tc_inv a b (p24698 a b)
theorem p24700 : (c6225 a b) * TCGen.eval a b TCGen.A = (c6174 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p6275 a b)) (p6745 a b)) (p24329 a b)) (p24671 a b)) (p24688 a b)) (p24690 a b)) (p24692 a b)) (p24694 a b)) (p24696 a b)) (p24698 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p479 a b)) (p6623 a b)) (p6643 a b)) (p24257 a b)) (p24573 a b)) rfl
theorem p24701 : (c6174 a b) * TCGen.eval a b TCGen.a = (c6225 a b) := tc_inv a b (p24700 a b)
theorem p24702 : (c6090 a b) * TCGen.eval a b TCGen.B = (c6226 a b) := rfl
theorem p24704 : (c6226 a b) * TCGen.eval a b TCGen.a = (c6227 a b) := rfl
theorem p24706 : (c6227 a b) * TCGen.eval a b TCGen.b = (c6228 a b) := rfl
theorem p24708 : (c6228 a b) * TCGen.eval a b TCGen.A = (c6229 a b) := rfl
theorem p24710 : (c6229 a b) * TCGen.eval a b TCGen.B = (c6230 a b) := rfl
theorem p24712 : (c6230 a b) * TCGen.eval a b TCGen.a = (c5307 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p6275 a b)) (p6745 a b)) (p24329 a b)) (p24702 a b)) (p24704 a b)) (p24706 a b)) (p24708 a b)) (p24710 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c185 a b)) (p480 a b)) (p482 a b)) (p399 a b)) (p1921 a b)) (p1919 a b)) (p20194 a b)) (p20200 a b)) rfl
theorem p24713 : (c5307 a b) * TCGen.eval a b TCGen.A = (c6230 a b) := tc_inv a b (p24712 a b)
theorem p24714 : (c3676 a b) * TCGen.eval a b TCGen.B = (c6231 a b) := rfl
theorem p24716 : (c6231 a b) * TCGen.eval a b TCGen.a = (c6232 a b) := rfl
theorem p24718 : (c6232 a b) * TCGen.eval a b TCGen.b = (c6233 a b) := rfl
theorem p24719 : (c6233 a b) * TCGen.eval a b TCGen.B = (c6232 a b) := tc_inv a b (p24718 a b)
theorem p24720 : (c6233 a b) * TCGen.eval a b TCGen.a = (c6197 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c186 a b)) (p482 a b)) (p409 a b)) (p1964 a b)) (p6535 a b)) (p22827 a b)) (p11566 a b)) (p12208 a b)) (p24714 a b)) (p24716 a b)) (p24718 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c186 a b)) (p523 a b)) (p1762 a b)) (p6725 a b)) (p24457 a b)) (p24627 a b)) rfl
theorem p24721 : (c6197 a b) * TCGen.eval a b TCGen.A = (c6233 a b) := tc_inv a b (p24720 a b)
theorem p24722 : (c4137 a b) * TCGen.eval a b TCGen.A = (c6234 a b) := rfl
theorem p24723 : (c6234 a b) * TCGen.eval a b TCGen.a = (c4137 a b) := tc_inv a b (p24722 a b)
theorem p24724 : (c6234 a b) * TCGen.eval a b TCGen.B = (c6235 a b) := rfl
theorem p24725 : (c6235 a b) * TCGen.eval a b TCGen.b = (c6234 a b) := tc_inv a b (p24724 a b)
theorem p24726 : (c6235 a b) * TCGen.eval a b TCGen.a = (c6236 a b) := rfl
theorem p24727 : (c6236 a b) * TCGen.eval a b TCGen.A = (c6235 a b) := tc_inv a b (p24726 a b)
theorem p24728 : (c6236 a b) * TCGen.eval a b TCGen.b = (c6237 a b) := rfl
theorem p24729 : (c6237 a b) * TCGen.eval a b TCGen.B = (c6236 a b) := tc_inv a b (p24728 a b)
theorem p24730 : (c6237 a b) * TCGen.eval a b TCGen.A = (c6238 a b) := rfl
theorem p24731 : (c6238 a b) * TCGen.eval a b TCGen.a = (c6237 a b) := tc_inv a b (p24730 a b)
theorem p24732 : (c6238 a b) * TCGen.eval a b TCGen.B = (c6094 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c186 a b)) (p482 a b)) (p409 a b)) (p1750 a b)) (p6430 a b)) (p14178 a b)) (p14180 a b)) (p24722 a b)) (p24724 a b)) (p24726 a b)) (p24728 a b)) (p24730 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c186 a b)) (p523 a b)) (p6269 a b)) (p6689 a b)) (p24347 a b)) rfl
theorem p24733 : (c6094 a b) * TCGen.eval a b TCGen.b = (c6238 a b) := tc_inv a b (p24732 a b)
theorem p24734 : (c5697 a b) * TCGen.eval a b TCGen.b = (c2606 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c188 a b)) (p490 a b)) (p4011 a b)) (p4006 a b)) (p4023 a b)) (p22758 a b)) (path_step a b (path_step a b (path_nil a b (c188 a b)) (p4022 a b)) (p8585 a b)) rfl
theorem p24735 : (c5697 a b) = (c3004 a b) := tc_col_i a b (p24734 a b) (p9875 a b) rfl
theorem p24736 : (c3004 a b) = (c5697 a b) := tc_sym (p24735 a b)
theorem p24737 : (c5697 a b) = (c3004 a b) := tc_sym (p24736 a b)
theorem p24738 : (c3004 a b) = (c5697 a b) := tc_sym (p24737 a b)
theorem p24739 : (c3004 a b) * TCGen.eval a b TCGen.A = (c1339 a b) := tc_cong a b (p24738 a b) (p22759 a b) rfl
theorem p24740 : (c1339 a b) * TCGen.eval a b TCGen.a = (c3004 a b) := tc_inv a b (p24739 a b)
theorem p24741 : (c3004 a b) = (c5697 a b) := tc_sym (p24737 a b)
theorem p24742 : (c3003 a b) = (c5698 a b) := tc_col a b (p24741 a b) (p9873 a b) (p22760 a b)
theorem p24743 : (c5698 a b) = (c3003 a b) := tc_sym (p24742 a b)
theorem p24744 : (c3003 a b) = (c5698 a b) := tc_sym (p24743 a b)
theorem p24745 : (c3003 a b) * TCGen.eval a b TCGen.a = (c5699 a b) := tc_cong a b (p24744 a b) (p22762 a b) rfl
theorem p24747 : (c1398 a b) * TCGen.eval a b TCGen.b = (c6239 a b) := rfl
theorem p24748 : (c6239 a b) * TCGen.eval a b TCGen.B = (c1398 a b) := tc_inv a b (p24747 a b)
theorem p24749 : (c6239 a b) * TCGen.eval a b TCGen.a = (c6240 a b) := rfl
theorem p24750 : (c6240 a b) * TCGen.eval a b TCGen.A = (c6239 a b) := tc_inv a b (p24749 a b)
theorem p24751 : (c6240 a b) * TCGen.eval a b TCGen.a = (c3021 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c188 a b)) (p490 a b)) (p544 a b)) (p546 a b)) (p3831 a b)) (p4173 a b)) (p24747 a b)) (p24749 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c188 a b)) (p4022 a b)) (p8585 a b)) (p9919 a b)) (p9917 a b)) rfl
theorem p24752 : (c3021 a b) * TCGen.eval a b TCGen.A = (c6240 a b) := tc_inv a b (p24751 a b)
theorem p24753 : (c1263 a b) * TCGen.eval a b TCGen.a = (c6241 a b) := rfl
theorem p24754 : (c6241 a b) * TCGen.eval a b TCGen.A = (c1263 a b) := tc_inv a b (p24753 a b)
theorem p24755 : (c6241 a b) * TCGen.eval a b TCGen.b = (c6242 a b) := rfl
theorem p24757 : (c6242 a b) * TCGen.eval a b TCGen.a = (c6243 a b) := rfl
theorem p24759 : (c6243 a b) * TCGen.eval a b TCGen.a = (c6244 a b) := rfl
theorem p24760 : (c6244 a b) * TCGen.eval a b TCGen.A = (c6243 a b) := tc_inv a b (p24759 a b)
theorem p24761 : (c6244 a b) * TCGen.eval a b TCGen.a = (c6245 a b) := rfl
theorem p24762 : (c6245 a b) * TCGen.eval a b TCGen.A = (c6244 a b) := tc_inv a b (p24761 a b)
theorem p24763 : (c6245 a b) * TCGen.eval a b TCGen.b = (c6246 a b) := rfl
theorem p24764 : (c6246 a b) * TCGen.eval a b TCGen.B = (c6245 a b) := tc_inv a b (p24763 a b)
theorem p24765 : (c6246 a b) * TCGen.eval a b TCGen.a = (c3022 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c188 a b)) (p490 a b)) (p544 a b)) (p8553 a b)) (p8555 a b)) (p3766 a b)) (p3768 a b)) (p24753 a b)) (p24755 a b)) (p24757 a b)) (p24759 a b)) (p24761 a b)) (p24763 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c188 a b)) (p4022 a b)) (p8585 a b)) (p9919 a b)) rfl
theorem p24766 : (c3022 a b) * TCGen.eval a b TCGen.A = (c6246 a b) := tc_inv a b (p24765 a b)
theorem p24767 : (c1400 a b) * TCGen.eval a b TCGen.a = (c6247 a b) := rfl
theorem p24769 : (c6247 a b) * TCGen.eval a b TCGen.a = (c6248 a b) := rfl
theorem p24770 : (c6248 a b) * TCGen.eval a b TCGen.A = (c6247 a b) := tc_inv a b (p24769 a b)
theorem p24771 : (c6248 a b) * TCGen.eval a b TCGen.b = (c6249 a b) := rfl
theorem p24773 : (c6249 a b) * TCGen.eval a b TCGen.b = (c6250 a b) := rfl
theorem p24775 : (c6250 a b) * TCGen.eval a b TCGen.a = (c6251 a b) := rfl
theorem p24777 : (c6251 a b) * TCGen.eval a b TCGen.a = (c6252 a b) := rfl
theorem p24779 : (c6252 a b) * TCGen.eval a b TCGen.b = (c5622 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c188 a b)) (p490 a b)) (p544 a b)) (p546 a b)) (p4179 a b)) (p24767 a b)) (p24769 a b)) (p24771 a b)) (p24773 a b)) (p24775 a b)) (p24777 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c188 a b)) (p4022 a b)) (p825 a b)) (p2605 a b)) (p8650 a b)) (p21953 a b)) rfl
theorem p24780 : (c5622 a b) * TCGen.eval a b TCGen.B = (c6252 a b) := tc_inv a b (p24779 a b)
theorem p24781 : (c1368 a b) * TCGen.eval a b TCGen.B = (c6253 a b) := rfl
theorem p24782 : (c6253 a b) * TCGen.eval a b TCGen.b = (c1368 a b) := tc_inv a b (p24781 a b)
theorem p24783 : (c6253 a b) * TCGen.eval a b TCGen.A = (c6254 a b) := rfl
theorem p24784 : (c6254 a b) * TCGen.eval a b TCGen.a = (c6253 a b) := tc_inv a b (p24783 a b)
theorem p24785 : (c6254 a b) * TCGen.eval a b TCGen.a = (c3963 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c188 a b)) (p490 a b)) (p544 a b)) (p4101 a b)) (p9833 a b)) (p9832 a b)) (p4103 a b)) (p24781 a b)) (p24783 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c188 a b)) (p490 a b)) (p4011 a b)) (p3995 a b)) (p10788 a b)) (p10787 a b)) (p4955 a b)) (p13077 a b)) rfl
theorem p24786 : (c6253 a b) = (c3963 a b) := tc_col a b rfl (p24784 a b) (p24785 a b)
theorem p24787 : (c3963 a b) = (c6253 a b) := tc_sym (p24786 a b)
theorem p24788 : (c6253 a b) = (c3963 a b) := tc_sym (p24787 a b)
theorem p24789 : (c3963 a b) = (c6253 a b) := tc_sym (p24788 a b)
theorem p24790 : (c3963 a b) * TCGen.eval a b TCGen.A = (c6254 a b) := tc_cong a b (p24789 a b) (p24783 a b) rfl
theorem p24792 : (c3963 a b) = (c6253 a b) := tc_sym (p24788 a b)
theorem p24793 : (c3963 a b) * TCGen.eval a b TCGen.b = (c1368 a b) := tc_cong a b (p24792 a b) (p24782 a b) rfl
theorem p24794 : (c1368 a b) * TCGen.eval a b TCGen.B = (c3963 a b) := tc_inv a b (p24793 a b)
theorem p24795 : (c1393 a b) * TCGen.eval a b TCGen.a = (c6255 a b) := rfl
theorem p24796 : (c6255 a b) * TCGen.eval a b TCGen.A = (c1393 a b) := tc_inv a b (p24795 a b)
theorem p24797 : (c6255 a b) * TCGen.eval a b TCGen.a = (c6256 a b) := rfl
theorem p24799 : (c6256 a b) * TCGen.eval a b TCGen.B = (c6257 a b) := rfl
theorem p24801 : (c6257 a b) * TCGen.eval a b TCGen.B = (c6258 a b) := rfl
theorem p24802 : (c6258 a b) * TCGen.eval a b TCGen.b = (c6257 a b) := tc_inv a b (p24801 a b)
theorem p24803 : (c6258 a b) * TCGen.eval a b TCGen.a = (c6259 a b) := rfl
theorem p24804 : (c6259 a b) * TCGen.eval a b TCGen.A = (c6258 a b) := tc_inv a b (p24803 a b)
theorem p24805 : (c6259 a b) * TCGen.eval a b TCGen.a = (c6260 a b) := rfl
theorem p24806 : (c6260 a b) * TCGen.eval a b TCGen.A = (c6259 a b) := tc_inv a b (p24805 a b)
theorem p24807 : (c6260 a b) * TCGen.eval a b TCGen.B = (c3000 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c188 a b)) (p490 a b)) (p544 a b)) (p4101 a b)) (p4161 a b)) (p24795 a b)) (p24797 a b)) (p24799 a b)) (p24801 a b)) (p24803 a b)) (p24805 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c188 a b)) (p487 a b)) (p822 a b)) (p2605 a b)) (p8650 a b)) (p9837 a b)) rfl
theorem p24808 : (c3000 a b) * TCGen.eval a b TCGen.b = (c6260 a b) := tc_inv a b (p24807 a b)
theorem p24809 : (c1343 a b) * TCGen.eval a b TCGen.a = (c6261 a b) := rfl
theorem p24810 : (c6261 a b) * TCGen.eval a b TCGen.A = (c1343 a b) := tc_inv a b (p24809 a b)
theorem p24811 : (c6261 a b) * TCGen.eval a b TCGen.b = (c6262 a b) := rfl
theorem p24812 : (c6262 a b) * TCGen.eval a b TCGen.B = (c6261 a b) := tc_inv a b (p24811 a b)
theorem p24813 : (c6262 a b) * TCGen.eval a b TCGen.a = (c6263 a b) := rfl
theorem p24814 : (c6263 a b) * TCGen.eval a b TCGen.A = (c6262 a b) := tc_inv a b (p24813 a b)
theorem p24815 : (c6263 a b) * TCGen.eval a b TCGen.B = (c6264 a b) := rfl
theorem p24816 : (c6264 a b) * TCGen.eval a b TCGen.b = (c6263 a b) := tc_inv a b (p24815 a b)
theorem p24817 : (c6264 a b) * TCGen.eval a b TCGen.a = (c2686 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c188 a b)) (p490 a b)) (p4011 a b)) (p4006 a b)) (p4033 a b)) (p24809 a b)) (p24811 a b)) (p24813 a b)) (p24815 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c188 a b)) (p487 a b)) (p148 a b)) (p647 a b)) (p637 a b)) (p896 a b)) (p8798 a b)) (p8908 a b)) rfl
theorem p24818 : (c2686 a b) * TCGen.eval a b TCGen.A = (c6264 a b) := tc_inv a b (p24817 a b)
theorem p24819 : (c4000 a b) * TCGen.eval a b TCGen.A = (c6265 a b) := rfl
theorem p24820 : (c6265 a b) * TCGen.eval a b TCGen.a = (c4000 a b) := tc_inv a b (p24819 a b)
theorem p24821 : (c6265 a b) * TCGen.eval a b TCGen.b = (c6266 a b) := rfl
theorem p24822 : (c6266 a b) * TCGen.eval a b TCGen.B = (c6265 a b) := tc_inv a b (p24821 a b)
theorem p24823 : (c6266 a b) * TCGen.eval a b TCGen.a = (c6267 a b) := rfl
theorem p24824 : (c6267 a b) * TCGen.eval a b TCGen.A = (c6266 a b) := tc_inv a b (p24823 a b)
theorem p24825 : (c6267 a b) * TCGen.eval a b TCGen.b = (c6268 a b) := rfl
theorem p24826 : (c6268 a b) * TCGen.eval a b TCGen.B = (c6267 a b) := tc_inv a b (p24825 a b)
theorem p24827 : (c6268 a b) * TCGen.eval a b TCGen.A = (c2882 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c188 a b)) (p490 a b)) (p4011 a b)) (p3995 a b)) (p4955 a b)) (p14132 a b)) (p14134 a b)) (p24819 a b)) (p24821 a b)) (p24823 a b)) (p24825 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c188 a b)) (p4022 a b)) (p4133 a b)) (p8597 a b)) (p9331 a b)) (p9471 a b)) rfl
theorem p24828 : (c2882 a b) * TCGen.eval a b TCGen.a = (c6268 a b) := tc_inv a b (p24827 a b)
theorem p24829 : (c1344 a b) * TCGen.eval a b TCGen.B = (c6269 a b) := rfl
theorem p24831 : (c6269 a b) * TCGen.eval a b TCGen.a = (c6270 a b) := rfl
theorem p24833 : (c6270 a b) * TCGen.eval a b TCGen.B = (c3007 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c188 a b)) (p490 a b)) (p505 a b)) (p562 a b)) (p833 a b)) (p4006 a b)) (p4033 a b)) (p4035 a b)) (p24829 a b)) (p24831 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c188 a b)) (p487 a b)) (p822 a b)) (p824 a b)) (p8585 a b)) (p9885 a b)) (p9883 a b)) rfl
theorem p24838 : (c3055 a b) * TCGen.eval a b TCGen.b = (c189 a b) := tc_ded a b [TCGen.b, TCGen.b, TCGen.b] [] [TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c189 a b)) (p8555 a b)) (p10010 a b)) (p10008 a b)) (path_nil a b (c189 a b)) rfl
theorem p24839 : (c3055 a b) = (c381 a b) := tc_col_i a b (p24838 a b) (p987 a b) rfl
theorem p24840 : (c381 a b) = (c3055 a b) := tc_sym (p24839 a b)
theorem p24841 : (c3055 a b) = (c381 a b) := tc_sym (p24840 a b)
theorem p24842 : (c381 a b) = (c3055 a b) := tc_sym (p24841 a b)
theorem p24843 : (c2615 a b) = (c3054 a b) := tc_col a b (p24842 a b) (p8622 a b) (p10006 a b)
theorem p24844 : (c3054 a b) = (c2615 a b) := tc_sym (p24843 a b)
theorem p24845 : (c381 a b) = (c3055 a b) := tc_sym (p24841 a b)
theorem p24846 : (c3058 a b) = (c3056 a b) := tc_col a b (p24845 a b) (p10014 a b) (p10007 a b)
theorem p24847 : (c3056 a b) = (c3058 a b) := tc_sym (p24846 a b)
theorem p24848 : (c3058 a b) = (c3056 a b) := tc_sym (p24847 a b)
theorem p24849 : (c2615 a b) = (c3054 a b) := tc_sym (p24844 a b)
theorem p24850 : (c3059 a b) = (c3053 a b) := tc_col a b (p24849 a b) (p10017 a b) (p10004 a b)
theorem p24851 : (c3053 a b) = (c3059 a b) := tc_sym (p24850 a b)
theorem p24852 : (c3059 a b) = (c3053 a b) := tc_sym (p24851 a b)
theorem p24853 : (c3056 a b) = (c3058 a b) := tc_sym (p24848 a b)
theorem p24854 : (c3056 a b) * TCGen.eval a b TCGen.b = (c381 a b) := tc_cong a b (p24853 a b) (p10015 a b) rfl
theorem p24855 : (c381 a b) * TCGen.eval a b TCGen.B = (c3056 a b) := tc_inv a b (p24854 a b)
theorem p24856 : (c3053 a b) = (c3059 a b) := tc_sym (p24852 a b)
theorem p24857 : (c3053 a b) * TCGen.eval a b TCGen.B = (c2615 a b) := tc_cong a b (p24856 a b) (p10018 a b) rfl
theorem p24858 : (c2615 a b) * TCGen.eval a b TCGen.b = (c3053 a b) := tc_inv a b (p24857 a b)
theorem p24859 : (c2883 a b) * TCGen.eval a b TCGen.B = (c3325 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c189 a b)) (p489 a b)) (p4022 a b)) (p4133 a b)) (p8597 a b)) (p9472 a b)) (path_step a b (path_step a b (path_nil a b (c189 a b)) (p8555 a b)) (p10764 a b)) rfl
theorem p24860 : (c3325 a b) * TCGen.eval a b TCGen.b = (c2883 a b) := tc_inv a b (p24859 a b)
theorem p24861 : (c1287 a b) * TCGen.eval a b TCGen.a = (c6272 a b) := rfl
theorem p24862 : (c6272 a b) * TCGen.eval a b TCGen.A = (c1287 a b) := tc_inv a b (p24861 a b)
theorem p24863 : (c6272 a b) * TCGen.eval a b TCGen.a = (c6273 a b) := rfl
theorem p24864 : (c6273 a b) * TCGen.eval a b TCGen.A = (c6272 a b) := tc_inv a b (p24863 a b)
theorem p24865 : (c6273 a b) * TCGen.eval a b TCGen.b = (c2616 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c189 a b)) (p489 a b)) (p490 a b)) (p4011 a b)) (p4006 a b)) (p3849 a b)) (p3851 a b)) (p24861 a b)) (p24863 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c189 a b)) (p987 a b)) (p8622 a b)) (p8619 a b)) rfl
theorem p24866 : (c2616 a b) * TCGen.eval a b TCGen.B = (c6273 a b) := tc_inv a b (p24865 a b)
theorem p24867 : (c2647 a b) * TCGen.eval a b TCGen.a = (c6274 a b) := rfl
theorem p24868 : (c6274 a b) * TCGen.eval a b TCGen.A = (c2647 a b) := tc_inv a b (p24867 a b)
theorem p24869 : (c6274 a b) * TCGen.eval a b TCGen.b = (c6275 a b) := rfl
theorem p24870 : (c6275 a b) * TCGen.eval a b TCGen.B = (c6274 a b) := tc_inv a b (p24869 a b)
theorem p24871 : (c6275 a b) * TCGen.eval a b TCGen.b = (c6276 a b) := rfl
theorem p24872 : (c6276 a b) * TCGen.eval a b TCGen.B = (c6275 a b) := tc_inv a b (p24871 a b)
theorem p24873 : (c6276 a b) * TCGen.eval a b TCGen.a = (c3056 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c189 a b)) (p489 a b)) (p487 a b)) (p822 a b)) (p8569 a b)) (p8571 a b)) (p8704 a b)) (p24867 a b)) (p24869 a b)) (p24871 a b)) (path_step a b (path_step a b (path_nil a b (c189 a b)) (p987 a b)) (p24855 a b)) rfl
theorem p24874 : (c3056 a b) * TCGen.eval a b TCGen.A = (c6276 a b) := tc_inv a b (p24873 a b)
theorem p24875 : (c6274 a b) * TCGen.eval a b TCGen.B = (c6277 a b) := rfl
theorem p24876 : (c6277 a b) * TCGen.eval a b TCGen.b = (c6274 a b) := tc_inv a b (p24875 a b)
theorem p24877 : (c6277 a b) * TCGen.eval a b TCGen.B = (c6276 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c189 a b)) (p489 a b)) (p4022 a b)) (p825 a b)) (p8569 a b)) (p8671 a b)) (p8701 a b)) (p24867 a b)) (p24875 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c189 a b)) (p8555 a b)) (p10010 a b)) (p24874 a b)) rfl
theorem p24878 : (c6276 a b) * TCGen.eval a b TCGen.b = (c6277 a b) := tc_inv a b (p24877 a b)
theorem p24879 : (c3056 a b) * TCGen.eval a b TCGen.a = (c6278 a b) := rfl
theorem p24880 : (c6278 a b) * TCGen.eval a b TCGen.A = (c3056 a b) := tc_inv a b (p24879 a b)
theorem p24882 : (c3108 a b) * TCGen.eval a b TCGen.a = (c6279 a b) := rfl
theorem p24883 : (c6279 a b) * TCGen.eval a b TCGen.A = (c3108 a b) := tc_inv a b (p24882 a b)
theorem p24884 : (c6279 a b) * TCGen.eval a b TCGen.B = (c6280 a b) := rfl
theorem p24885 : (c6280 a b) * TCGen.eval a b TCGen.b = (c6279 a b) := tc_inv a b (p24884 a b)
theorem p24886 : (c6280 a b) * TCGen.eval a b TCGen.a = (c6281 a b) := rfl
theorem p24887 : (c6281 a b) * TCGen.eval a b TCGen.A = (c6280 a b) := tc_inv a b (p24886 a b)
theorem p24888 : (c6281 a b) * TCGen.eval a b TCGen.a = (c6282 a b) := rfl
theorem p24889 : (c6282 a b) * TCGen.eval a b TCGen.A = (c6281 a b) := tc_inv a b (p24888 a b)
theorem p24890 : (c6282 a b) * TCGen.eval a b TCGen.a = (c6283 a b) := rfl
theorem p24891 : (c6283 a b) * TCGen.eval a b TCGen.A = (c6282 a b) := tc_inv a b (p24890 a b)
theorem p24892 : (c6283 a b) * TCGen.eval a b TCGen.B = (c6284 a b) := rfl
theorem p24893 : (c6284 a b) * TCGen.eval a b TCGen.b = (c6283 a b) := tc_inv a b (p24892 a b)
theorem p24894 : (c6284 a b) * TCGen.eval a b TCGen.a = (c3324 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c189 a b)) (p489 a b)) (p490 a b)) (p544 a b)) (p4101 a b)) (p4103 a b)) (p10150 a b)) (p24882 a b)) (p24884 a b)) (p24886 a b)) (p24888 a b)) (p24890 a b)) (p24892 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c189 a b)) (p8555 a b)) (p10764 a b)) (p10762 a b)) rfl
theorem p24895 : (c3324 a b) * TCGen.eval a b TCGen.A = (c6284 a b) := tc_inv a b (p24894 a b)
theorem p24896 : (c1339 a b) * TCGen.eval a b TCGen.A = (c6285 a b) := rfl
theorem p24897 : (c6285 a b) * TCGen.eval a b TCGen.a = (c1339 a b) := tc_inv a b (p24896 a b)
theorem p24899 : (c4722 a b) * TCGen.eval a b TCGen.a = (c6286 a b) := rfl
theorem p24900 : (c6286 a b) * TCGen.eval a b TCGen.A = (c4722 a b) := tc_inv a b (p24899 a b)
theorem p24901 : (c6286 a b) * TCGen.eval a b TCGen.a = (c6287 a b) := rfl
theorem p24903 : (c6287 a b) * TCGen.eval a b TCGen.b = (c6288 a b) := rfl
theorem p24905 : (c6288 a b) * TCGen.eval a b TCGen.b = (c6289 a b) := rfl
theorem p24907 : (c6289 a b) * TCGen.eval a b TCGen.a = (c6276 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c189 a b)) (p489 a b)) (p490 a b)) (p4011 a b)) (p832 a b)) (p564 a b)) (p3628 a b)) (p4710 a b)) (p19189 a b)) (p24899 a b)) (p24901 a b)) (p24903 a b)) (p24905 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c189 a b)) (p987 a b)) (p24855 a b)) (p24874 a b)) rfl
theorem p24913 : (c2990 a b) * TCGen.eval a b TCGen.b = (c5592 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c189 a b)) (p489 a b)) (p487 a b)) (p822 a b)) (p824 a b)) (p4133 a b)) (p4135 a b)) (p8595 a b)) (p8600 a b)) (p9472 a b)) (p9807 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c189 a b)) (p987 a b)) (p24855 a b)) (p10009 a b)) (p10764 a b)) (p21846 a b)) rfl
theorem p24914 : (c5592 a b) * TCGen.eval a b TCGen.B = (c2990 a b) := tc_inv a b (p24913 a b)
theorem p24915 : (c2883 a b) * TCGen.eval a b TCGen.a = (c6291 a b) := rfl
theorem p24916 : (c6291 a b) * TCGen.eval a b TCGen.A = (c2883 a b) := tc_inv a b (p24915 a b)
theorem p24918 : (c6273 a b) * TCGen.eval a b TCGen.a = (c6292 a b) := rfl
theorem p24920 : (c6292 a b) * TCGen.eval a b TCGen.a = (c3340 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p544 a b)) (p8553 a b)) (p987 a b)) (p985 a b)) (p13810 a b)) (p24866 a b)) (p24918 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p4011 a b)) (p3995 a b)) (p10788 a b)) (p10800 a b)) rfl
theorem p24921 : (c3340 a b) * TCGen.eval a b TCGen.A = (c6292 a b) := tc_inv a b (p24920 a b)
theorem p24922 : (c1400 a b) * TCGen.eval a b TCGen.A = (c6293 a b) := rfl
theorem p24923 : (c6293 a b) * TCGen.eval a b TCGen.a = (c1400 a b) := tc_inv a b (p24922 a b)
theorem p24924 : (c6293 a b) * TCGen.eval a b TCGen.a = (c1393 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p544 a b)) (p546 a b)) (p548 a b)) (p549 a b)) (p4179 a b)) (p24922 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p544 a b)) (p4101 a b)) (p9833 a b)) (p9832 a b)) (p4161 a b)) rfl
theorem p24925 : (c1400 a b) = (c1393 a b) := tc_col a b rfl (p24923 a b) (p24924 a b)
theorem p24926 : (c1393 a b) = (c1400 a b) := tc_sym (p24925 a b)
theorem p24927 : (c1400 a b) = (c1393 a b) := tc_sym (p24926 a b)
theorem p24928 : (c1393 a b) = (c1400 a b) := tc_sym (p24927 a b)
theorem p24929 : (c6255 a b) = (c6247 a b) := tc_col a b (p24928 a b) (p24795 a b) (p24767 a b)
theorem p24930 : (c6247 a b) = (c6255 a b) := tc_sym (p24929 a b)
theorem p24931 : (c6255 a b) = (c6247 a b) := tc_sym (p24930 a b)
theorem p24932 : (c1393 a b) = (c1400 a b) := tc_sym (p24927 a b)
theorem p24933 : (c1393 a b) * TCGen.eval a b TCGen.A = (c6293 a b) := tc_cong a b (p24932 a b) (p24922 a b) rfl
theorem p24934 : (c6293 a b) * TCGen.eval a b TCGen.a = (c1393 a b) := tc_inv a b (p24933 a b)
theorem p24935 : (c1393 a b) = (c1400 a b) := tc_sym (p24927 a b)
theorem p24936 : (c1394 a b) = (c211 a b) := tc_col a b (p24935 a b) (p4163 a b) (p4180 a b)
theorem p24937 : (c211 a b) = (c1394 a b) := tc_sym (p24936 a b)
theorem p24938 : (c1394 a b) = (c211 a b) := tc_sym (p24937 a b)
theorem p24939 : (c6247 a b) = (c6255 a b) := tc_sym (p24931 a b)
theorem p24940 : (c6248 a b) = (c6256 a b) := tc_col a b (p24939 a b) (p24769 a b) (p24797 a b)
theorem p24941 : (c6256 a b) = (c6248 a b) := tc_sym (p24940 a b)
theorem p24942 : (c6247 a b) = (c6255 a b) := tc_sym (p24931 a b)
theorem p24943 : (c6247 a b) * TCGen.eval a b TCGen.A = (c1393 a b) := tc_cong a b (p24942 a b) (p24796 a b) rfl
theorem p24944 : (c1393 a b) * TCGen.eval a b TCGen.a = (c6247 a b) := tc_inv a b (p24943 a b)
theorem p24945 : (c211 a b) = (c1394 a b) := tc_sym (p24938 a b)
theorem p24946 : (c1282 a b) = (c1395 a b) := tc_col a b (p24945 a b) (p3831 a b) (p4165 a b)
theorem p24947 : (c1395 a b) = (c1282 a b) := tc_sym (p24946 a b)
theorem p24948 : (c211 a b) = (c1394 a b) := tc_sym (p24938 a b)
theorem p24949 : (c211 a b) * TCGen.eval a b TCGen.b = (c1393 a b) := tc_cong a b (p24948 a b) (p4164 a b) rfl
theorem p24950 : (c1393 a b) * TCGen.eval a b TCGen.B = (c211 a b) := tc_inv a b (p24949 a b)
theorem p24951 : (c6248 a b) = (c6256 a b) := tc_sym (p24941 a b)
theorem p24952 : (c6248 a b) * TCGen.eval a b TCGen.B = (c6257 a b) := tc_cong a b (p24951 a b) (p24799 a b) rfl
theorem p24953 : (c6257 a b) * TCGen.eval a b TCGen.b = (c6248 a b) := tc_inv a b (p24952 a b)
theorem p24954 : (c1282 a b) = (c1395 a b) := tc_sym (p24947 a b)
theorem p24955 : (c1399 a b) = (c1396 a b) := tc_col a b (p24954 a b) (p4176 a b) (p4167 a b)
theorem p24956 : (c1396 a b) = (c1399 a b) := tc_sym (p24955 a b)
theorem p24957 : (c1399 a b) = (c1396 a b) := tc_sym (p24956 a b)
theorem p24958 : (c1396 a b) = (c1399 a b) := tc_sym (p24957 a b)
theorem p24959 : (c1409 a b) = (c1407 a b) := tc_col a b (p24958 a b) (p4232 a b) (p4226 a b)
theorem p24960 : (c1407 a b) = (c1409 a b) := tc_sym (p24959 a b)
theorem p24961 : (c1409 a b) = (c1407 a b) := tc_sym (p24960 a b)
theorem p24962 : (c1396 a b) = (c1399 a b) := tc_sym (p24957 a b)
theorem p24963 : (c1396 a b) * TCGen.eval a b TCGen.b = (c1282 a b) := tc_cong a b (p24962 a b) (p4177 a b) rfl
theorem p24964 : (c1282 a b) * TCGen.eval a b TCGen.B = (c1396 a b) := tc_inv a b (p24963 a b)
theorem p24965 : (c1407 a b) = (c1409 a b) := tc_sym (p24961 a b)
theorem p24966 : (c1407 a b) * TCGen.eval a b TCGen.a = (c1396 a b) := tc_cong a b (p24965 a b) (p4231 a b) rfl
theorem p24967 : (c1396 a b) * TCGen.eval a b TCGen.A = (c1407 a b) := tc_inv a b (p24966 a b)
theorem p24968 : (c1407 a b) = (c1409 a b) := tc_sym (p24961 a b)
theorem p24969 : (c1407 a b) * TCGen.eval a b TCGen.b = (c1408 a b) := tc_cong a b (p24968 a b) (p4230 a b) rfl
theorem p24970 : (c1408 a b) * TCGen.eval a b TCGen.B = (c1407 a b) := tc_inv a b (p24969 a b)
theorem p24971 : (c6247 a b) * TCGen.eval a b TCGen.b = (c5683 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p544 a b)) (p546 a b)) (p24949 a b)) (p24944 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p505 a b)) (p562 a b)) (p785 a b)) (p22134 a b)) (p22121 a b)) (p11544 a b)) (p22582 a b)) rfl
theorem p24972 : (c5683 a b) * TCGen.eval a b TCGen.B = (c6247 a b) := tc_inv a b (p24971 a b)
theorem p24973 : (c6247 a b) * TCGen.eval a b TCGen.B = (c3575 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p544 a b)) (p4101 a b)) (p4161 a b)) (p24944 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p4011 a b)) (p832 a b)) (p785 a b)) (p783 a b)) (p10844 a b)) (p11544 a b)) (p11542 a b)) rfl
theorem p24974 : (c3575 a b) * TCGen.eval a b TCGen.b = (c6247 a b) := tc_inv a b (p24973 a b)
theorem p24975 : (c3116 a b) * TCGen.eval a b TCGen.a = (c6294 a b) := rfl
theorem p24976 : (c6294 a b) * TCGen.eval a b TCGen.A = (c3116 a b) := tc_inv a b (p24975 a b)
theorem p24977 : (c6294 a b) * TCGen.eval a b TCGen.B = (c6295 a b) := rfl
theorem p24978 : (c6295 a b) * TCGen.eval a b TCGen.b = (c6294 a b) := tc_inv a b (p24977 a b)
theorem p24979 : (c6295 a b) * TCGen.eval a b TCGen.a = (c6296 a b) := rfl
theorem p24980 : (c6296 a b) * TCGen.eval a b TCGen.A = (c6295 a b) := tc_inv a b (p24979 a b)
theorem p24981 : (c6296 a b) * TCGen.eval a b TCGen.a = (c6297 a b) := rfl
theorem p24982 : (c6297 a b) * TCGen.eval a b TCGen.A = (c6296 a b) := tc_inv a b (p24981 a b)
theorem p24983 : (c6297 a b) * TCGen.eval a b TCGen.a = (c6298 a b) := rfl
theorem p24984 : (c6298 a b) * TCGen.eval a b TCGen.A = (c6297 a b) := tc_inv a b (p24983 a b)
theorem p24985 : (c6298 a b) * TCGen.eval a b TCGen.B = (c6299 a b) := rfl
theorem p24986 : (c6299 a b) * TCGen.eval a b TCGen.b = (c6298 a b) := tc_inv a b (p24985 a b)
theorem p24987 : (c6299 a b) * TCGen.eval a b TCGen.a = (c3335 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p544 a b)) (p8553 a b)) (p489 a b)) (p4022 a b)) (p4133 a b)) (p10173 a b)) (p24975 a b)) (p24977 a b)) (p24979 a b)) (p24981 a b)) (p24983 a b)) (p24985 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p4011 a b)) (p3995 a b)) (p10788 a b)) rfl
theorem p24988 : (c3335 a b) * TCGen.eval a b TCGen.A = (c6299 a b) := tc_inv a b (p24987 a b)
theorem p24989 : (c1262 a b) * TCGen.eval a b TCGen.b = (c6300 a b) := rfl
theorem p24990 : (c6300 a b) * TCGen.eval a b TCGen.B = (c1262 a b) := tc_inv a b (p24989 a b)
theorem p24991 : (c6300 a b) * TCGen.eval a b TCGen.A = (c6301 a b) := rfl
theorem p24992 : (c6301 a b) * TCGen.eval a b TCGen.a = (c6300 a b) := tc_inv a b (p24991 a b)
theorem p24993 : (c6300 a b) * TCGen.eval a b TCGen.a = (c6302 a b) := rfl
theorem p24995 : (c6302 a b) * TCGen.eval a b TCGen.b = (c2999 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p544 a b)) (p8553 a b)) (p8555 a b)) (p10764 a b)) (p10763 a b)) (p3766 a b)) (p24989 a b)) (p24991 a b)) (p24992 a b)) (p24993 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p544 a b)) (p4101 a b)) (p9833 a b)) (p9831 a b)) (p9830 a b)) rfl
theorem p24996 : (c2999 a b) * TCGen.eval a b TCGen.B = (c6302 a b) := tc_inv a b (p24995 a b)
theorem p24997 : (c6278 a b) * TCGen.eval a b TCGen.a = (c6303 a b) := rfl
theorem p24999 : (c6303 a b) * TCGen.eval a b TCGen.b = (c6304 a b) := rfl
theorem p25000 : (c6304 a b) * TCGen.eval a b TCGen.B = (c6303 a b) := tc_inv a b (p24999 a b)
theorem p25001 : (c6304 a b) * TCGen.eval a b TCGen.b = (c6305 a b) := rfl
theorem p25002 : (c6305 a b) * TCGen.eval a b TCGen.B = (c6304 a b) := tc_inv a b (p25001 a b)
theorem p25003 : (c6305 a b) * TCGen.eval a b TCGen.a = (c6306 a b) := rfl
theorem p25004 : (c6306 a b) * TCGen.eval a b TCGen.A = (c6305 a b) := tc_inv a b (p25003 a b)
theorem p25005 : (c6306 a b) * TCGen.eval a b TCGen.a = (c4722 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p544 a b)) (p8553 a b)) (p8555 a b)) (p10010 a b)) (p24879 a b)) (p24997 a b)) (p24999 a b)) (p25001 a b)) (p25003 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p505 a b)) (p562 a b)) (p785 a b)) (p22138 a b)) (p3772 a b)) (p22813 a b)) rfl
theorem p25006 : (c4722 a b) * TCGen.eval a b TCGen.A = (c6306 a b) := tc_inv a b (p25005 a b)
theorem p25011 : (c1396 a b) * TCGen.eval a b TCGen.a = (c6308 a b) := rfl
theorem p25012 : (c6308 a b) * TCGen.eval a b TCGen.A = (c1396 a b) := tc_inv a b (p25011 a b)
theorem p25013 : (c6308 a b) * TCGen.eval a b TCGen.b = (c6309 a b) := rfl
theorem p25015 : (c6309 a b) * TCGen.eval a b TCGen.a = (c6310 a b) := rfl
theorem p25017 : (c6310 a b) * TCGen.eval a b TCGen.B = (c6311 a b) := rfl
theorem p25018 : (c6311 a b) * TCGen.eval a b TCGen.b = (c6310 a b) := tc_inv a b (p25017 a b)
theorem p25019 : (c6311 a b) * TCGen.eval a b TCGen.a = (c6312 a b) := rfl
theorem p25020 : (c6312 a b) * TCGen.eval a b TCGen.A = (c6311 a b) := tc_inv a b (p25019 a b)
theorem p25021 : (c6312 a b) * TCGen.eval a b TCGen.b = (c4338 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p544 a b)) (p546 a b)) (p3831 a b)) (p24964 a b)) (p25011 a b)) (p25013 a b)) (p25015 a b)) (p25017 a b)) (p25019 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p4011 a b)) (p3995 a b)) (p4951 a b)) (p18833 a b)) (p10619 a b)) (p19942 a b)) rfl
theorem p25022 : (c4338 a b) * TCGen.eval a b TCGen.B = (c6312 a b) := tc_inv a b (p25021 a b)
theorem p25023 : (c212 a b) * TCGen.eval a b TCGen.B = (c6313 a b) := rfl
theorem p25024 : (c6313 a b) * TCGen.eval a b TCGen.b = (c212 a b) := tc_inv a b (p25023 a b)
theorem p25025 : (c6313 a b) * TCGen.eval a b TCGen.a = (c6314 a b) := rfl
theorem p25027 : (c6314 a b) * TCGen.eval a b TCGen.b = (c6315 a b) := rfl
theorem p25029 : (c6315 a b) * TCGen.eval a b TCGen.A = (c6316 a b) := rfl
theorem p25031 : (c6316 a b) * TCGen.eval a b TCGen.B = (c6317 a b) := rfl
theorem p25033 : (c6317 a b) * TCGen.eval a b TCGen.a = (c6318 a b) := rfl
theorem p25035 : (c6318 a b) * TCGen.eval a b TCGen.b = (c6319 a b) := rfl
theorem p25037 : (c6319 a b) * TCGen.eval a b TCGen.A = (c6320 a b) := rfl
theorem p25039 : (c6320 a b) * TCGen.eval a b TCGen.B = (c6321 a b) := rfl
theorem p25041 : (c6321 a b) * TCGen.eval a b TCGen.a = (c1343 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p544 a b)) (p546 a b)) (p548 a b)) (p25023 a b)) (p25025 a b)) (p25027 a b)) (p25029 a b)) (p25031 a b)) (p25033 a b)) (p25035 a b)) (p25037 a b)) (p25039 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p4011 a b)) (p4006 a b)) (p4033 a b)) rfl
theorem p25042 : (c1343 a b) * TCGen.eval a b TCGen.A = (c6321 a b) := tc_inv a b (p25041 a b)
theorem p25043 : (c1369 a b) * TCGen.eval a b TCGen.b = (c3962 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p544 a b)) (p546 a b)) (p24949 a b)) (p4162 a b)) (p4103 a b)) (p4105 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c190 a b)) (p505 a b)) (p562 a b)) (p833 a b)) (p3995 a b)) (p4951 a b)) (p4949 a b)) (p4952 a b)) (p13077 a b)) (p13075 a b)) rfl
theorem p25044 : (c3962 a b) * TCGen.eval a b TCGen.B = (c1369 a b) := tc_inv a b (p25043 a b)
theorem p25045 : (c5980 a b) * TCGen.eval a b TCGen.A = (c6322 a b) := rfl
theorem p25046 : (c6322 a b) * TCGen.eval a b TCGen.a = (c5980 a b) := tc_inv a b (p25045 a b)
theorem p25047 : (c6322 a b) * TCGen.eval a b TCGen.a = (c5988 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p10020 a b)) (p23956 a b)) (p24328 a b)) (p24327 a b)) (p23958 a b)) (p25045 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p10020 a b)) (p23815 a b)) (p23817 a b)) (p23818 a b)) (p23978 a b)) rfl
theorem p25048 : (c5980 a b) = (c5988 a b) := tc_col a b rfl (p25046 a b) (p25047 a b)
theorem p25049 : (c5988 a b) = (c5980 a b) := tc_sym (p25048 a b)
theorem p25050 : (c5980 a b) = (c5988 a b) := tc_sym (p25049 a b)
theorem p25051 : (c5981 a b) = (c5924 a b) := tc_col a b (p25050 a b) (p23960 a b) (p23979 a b)
theorem p25052 : (c5924 a b) = (c5981 a b) := tc_sym (p25051 a b)
theorem p25053 : (c5981 a b) = (c5924 a b) := tc_sym (p25052 a b)
theorem p25054 : (c5924 a b) = (c5981 a b) := tc_sym (p25053 a b)
theorem p25055 : (c5926 a b) = (c5982 a b) := tc_col a b (p25054 a b) (p23819 a b) (p23962 a b)
theorem p25056 : (c5982 a b) = (c5926 a b) := tc_sym (p25055 a b)
theorem p25057 : (c5924 a b) = (c5981 a b) := tc_sym (p25053 a b)
theorem p25058 : (c5924 a b) * TCGen.eval a b TCGen.B = (c5980 a b) := tc_cong a b (p25057 a b) (p23961 a b) rfl
theorem p25059 : (c5980 a b) * TCGen.eval a b TCGen.b = (c5924 a b) := tc_inv a b (p25058 a b)
theorem p25060 : (c5926 a b) = (c5982 a b) := tc_sym (p25056 a b)
theorem p25061 : (c5991 a b) = (c5983 a b) := tc_col a b (p25060 a b) (p23987 a b) (p23964 a b)
theorem p25062 : (c5983 a b) = (c5991 a b) := tc_sym (p25061 a b)
theorem p25063 : (c5991 a b) = (c5983 a b) := tc_sym (p25062 a b)
theorem p25064 : (c5983 a b) = (c5991 a b) := tc_sym (p25063 a b)
theorem p25065 : (c5983 a b) * TCGen.eval a b TCGen.B = (c5926 a b) := tc_cong a b (p25064 a b) (p23988 a b) rfl
theorem p25067 : (c5980 a b) * TCGen.eval a b TCGen.a = (c6323 a b) := rfl
theorem p25068 : (c6323 a b) * TCGen.eval a b TCGen.A = (c5980 a b) := tc_inv a b (p25067 a b)
theorem p25069 : (c6323 a b) * TCGen.eval a b TCGen.b = (c6324 a b) := rfl
theorem p25070 : (c6324 a b) * TCGen.eval a b TCGen.B = (c6323 a b) := tc_inv a b (p25069 a b)
theorem p25071 : (c6324 a b) * TCGen.eval a b TCGen.b = (c6325 a b) := rfl
theorem p25073 : (c6325 a b) * TCGen.eval a b TCGen.a = (c6014 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p10020 a b)) (p23956 a b)) (p23958 a b)) (p25067 a b)) (p25069 a b)) (p25071 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p6632 a b)) (p473 a b)) (p23769 a b)) (p23940 a b)) (p24104 a b)) rfl
theorem p25074 : (c6014 a b) * TCGen.eval a b TCGen.A = (c6325 a b) := tc_inv a b (p25073 a b)
theorem p25075 : (c6323 a b) * TCGen.eval a b TCGen.B = (c6326 a b) := rfl
theorem p25077 : (c6326 a b) * TCGen.eval a b TCGen.B = (c6327 a b) := rfl
theorem p25078 : (c6327 a b) * TCGen.eval a b TCGen.b = (c6326 a b) := tc_inv a b (p25077 a b)
theorem p25079 : (c6327 a b) * TCGen.eval a b TCGen.a = (c6022 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p10020 a b)) (p23815 a b)) (p25058 a b)) (p25067 a b)) (p25075 a b)) (p25077 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p653 a b)) (p470 a b)) (p23769 a b)) (p23893 a b)) (p24125 a b)) rfl
theorem p25080 : (c6022 a b) * TCGen.eval a b TCGen.A = (c6327 a b) := tc_inv a b (p25079 a b)
theorem p25081 : (c6018 a b) * TCGen.eval a b TCGen.a = (c6328 a b) := rfl
theorem p25083 : (c6328 a b) * TCGen.eval a b TCGen.a = (c6329 a b) := rfl
theorem p25085 : (c6329 a b) * TCGen.eval a b TCGen.B = (c6330 a b) := rfl
theorem p25087 : (c6330 a b) * TCGen.eval a b TCGen.a = (c2737 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p10020 a b)) (p13804 a b)) (p8581 a b)) (p23869 a b)) (p24113 a b)) (p25081 a b)) (p25083 a b)) (p25085 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p653 a b)) (p469 a b)) (p467 a b)) (p637 a b)) (p896 a b)) (p8798 a b)) (p9070 a b)) rfl
theorem p25089 : (c5634 a b) * TCGen.eval a b TCGen.b = (c6331 a b) := rfl
theorem p25090 : (c6331 a b) * TCGen.eval a b TCGen.B = (c5634 a b) := tc_inv a b (p25089 a b)
theorem p25091 : (c6331 a b) * TCGen.eval a b TCGen.A = (c6332 a b) := rfl
theorem p25092 : (c6332 a b) * TCGen.eval a b TCGen.a = (c6331 a b) := tc_inv a b (p25091 a b)
theorem p25093 : (c6331 a b) * TCGen.eval a b TCGen.a = (c6005 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p10020 a b)) (p13804 a b)) (p21834 a b)) (p21832 a b)) (p21831 a b)) (p21988 a b)) (p25089 a b)) (p25091 a b)) (p25092 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p10020 a b)) (p23815 a b)) (p23817 a b)) (p24054 a b)) (p24053 a b)) (p24082 a b)) rfl
theorem p25094 : (c6005 a b) * TCGen.eval a b TCGen.A = (c6331 a b) := tc_inv a b (p25093 a b)
theorem p25095 : (c6053 a b) * TCGen.eval a b TCGen.a = (c6333 a b) := rfl
theorem p25097 : (c6333 a b) * TCGen.eval a b TCGen.a = (c6334 a b) := rfl
theorem p25099 : (c6334 a b) * TCGen.eval a b TCGen.b = (c6335 a b) := rfl
theorem p25100 : (c6335 a b) * TCGen.eval a b TCGen.B = (c6334 a b) := tc_inv a b (p25099 a b)
theorem p25101 : (c6335 a b) * TCGen.eval a b TCGen.b = (c6336 a b) := rfl
theorem p25103 : (c6336 a b) * TCGen.eval a b TCGen.a = (c6337 a b) := rfl
theorem p25105 : (c6337 a b) * TCGen.eval a b TCGen.a = (c6047 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p10020 a b)) (p13804 a b)) (p21834 a b)) (p24239 a b)) (p25095 a b)) (p25097 a b)) (p25099 a b)) (p25101 a b)) (p25103 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p6632 a b)) (p473 a b)) (p23769 a b)) (p8804 a b)) (p21528 a b)) (p24224 a b)) rfl
theorem p25107 : (c3041 a b) * TCGen.eval a b TCGen.B = (c6089 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p10020 a b)) (p13804 a b)) (p8580 a b)) (p8578 a b)) (p8577 a b)) (p13782 a b)) (p9971 a b)) (p10091 a b)) (p10090 a b)) (p9973 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p10020 a b)) (p23956 a b)) (p24328 a b)) (p24326 a b)) (p24325 a b)) rfl
theorem p25108 : (c6089 a b) * TCGen.eval a b TCGen.b = (c3041 a b) := tc_inv a b (p25107 a b)
theorem p25109 : (c3223 a b) * TCGen.eval a b TCGen.a = (c6338 a b) := rfl
theorem p25110 : (c6338 a b) * TCGen.eval a b TCGen.A = (c3223 a b) := tc_inv a b (p25109 a b)
theorem p25111 : (c6338 a b) * TCGen.eval a b TCGen.B = (c6339 a b) := rfl
theorem p25113 : (c6339 a b) * TCGen.eval a b TCGen.B = (c6340 a b) := rfl
theorem p25114 : (c6340 a b) * TCGen.eval a b TCGen.b = (c6339 a b) := tc_inv a b (p25113 a b)
theorem p25115 : (c6340 a b) * TCGen.eval a b TCGen.a = (c6341 a b) := rfl
theorem p25116 : (c6341 a b) * TCGen.eval a b TCGen.A = (c6340 a b) := tc_inv a b (p25115 a b)
theorem p25117 : (c6341 a b) * TCGen.eval a b TCGen.a = (c5504 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p10020 a b)) (p13804 a b)) (p8580 a b)) (p13791 a b)) (p10502 a b)) (p25109 a b)) (p25111 a b)) (p25113 a b)) (p25115 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p653 a b)) (p470 a b)) (p23769 a b)) (p8804 a b)) (p8802 a b)) (p21546 a b)) rfl
theorem p25118 : (c5504 a b) * TCGen.eval a b TCGen.A = (c6341 a b) := tc_inv a b (p25117 a b)
theorem p25119 : (c6174 a b) * TCGen.eval a b TCGen.B = (c6342 a b) := rfl
theorem p25121 : (c6342 a b) * TCGen.eval a b TCGen.a = (c6343 a b) := rfl
theorem p25123 : (c6343 a b) * TCGen.eval a b TCGen.b = (c6344 a b) := rfl
theorem p25124 : (c6344 a b) * TCGen.eval a b TCGen.B = (c6343 a b) := tc_inv a b (p25123 a b)
theorem p25125 : (c6344 a b) * TCGen.eval a b TCGen.a = (c6345 a b) := rfl
theorem p25126 : (c6345 a b) * TCGen.eval a b TCGen.A = (c6344 a b) := tc_inv a b (p25125 a b)
theorem p25127 : (c6345 a b) * TCGen.eval a b TCGen.B = (c6346 a b) := rfl
theorem p25128 : (c6346 a b) * TCGen.eval a b TCGen.b = (c6345 a b) := tc_inv a b (p25127 a b)
theorem p25129 : (c6346 a b) * TCGen.eval a b TCGen.a = (c6347 a b) := rfl
theorem p25130 : (c6347 a b) * TCGen.eval a b TCGen.A = (c6346 a b) := tc_inv a b (p25129 a b)
theorem p25131 : (c6347 a b) * TCGen.eval a b TCGen.b = (c6348 a b) := rfl
theorem p25132 : (c6348 a b) * TCGen.eval a b TCGen.B = (c6347 a b) := tc_inv a b (p25131 a b)
theorem p25133 : (c6348 a b) * TCGen.eval a b TCGen.a = (c2685 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p10020 a b)) (p23956 a b)) (p24559 a b)) (p25119 a b)) (p25121 a b)) (p25123 a b)) (p25125 a b)) (p25127 a b)) (p25129 a b)) (p25131 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p653 a b)) (p469 a b)) (p664 a b)) (p23802 a b)) (p23804 a b)) rfl
theorem p25134 : (c2685 a b) * TCGen.eval a b TCGen.A = (c6348 a b) := tc_inv a b (p25133 a b)
theorem p25135 : (c3041 a b) * TCGen.eval a b TCGen.a = (c6349 a b) := rfl
theorem p25137 : (c6349 a b) * TCGen.eval a b TCGen.b = (c6350 a b) := rfl
theorem p25139 : (c6350 a b) * TCGen.eval a b TCGen.A = (c6351 a b) := rfl
theorem p25140 : (c6351 a b) * TCGen.eval a b TCGen.a = (c6350 a b) := tc_inv a b (p25139 a b)
theorem p25141 : (c6351 a b) * TCGen.eval a b TCGen.b = (c6352 a b) := rfl
theorem p25142 : (c6352 a b) * TCGen.eval a b TCGen.B = (c6351 a b) := tc_inv a b (p25141 a b)
theorem p25143 : (c6352 a b) * TCGen.eval a b TCGen.a = (c6353 a b) := rfl
theorem p25144 : (c6353 a b) * TCGen.eval a b TCGen.A = (c6352 a b) := tc_inv a b (p25143 a b)
theorem p25145 : (c6353 a b) * TCGen.eval a b TCGen.b = (c6167 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p10020 a b)) (p23956 a b)) (p24328 a b)) (p25108 a b)) (p25135 a b)) (p25137 a b)) (p25139 a b)) (p25141 a b)) (p25143 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p6632 a b)) (p474 a b)) (p23023 a b)) (p24287 a b)) (p24345 a b)) (p24540 a b)) rfl
theorem p25146 : (c6167 a b) * TCGen.eval a b TCGen.B = (c6353 a b) := tc_inv a b (p25145 a b)
theorem p25147 : (c6089 a b) * TCGen.eval a b TCGen.B = (c6354 a b) := rfl
theorem p25148 : (c6354 a b) * TCGen.eval a b TCGen.b = (c6089 a b) := tc_inv a b (p25147 a b)
theorem p25149 : (c6354 a b) * TCGen.eval a b TCGen.a = (c6355 a b) := rfl
theorem p25150 : (c6355 a b) * TCGen.eval a b TCGen.A = (c6354 a b) := tc_inv a b (p25149 a b)
theorem p25151 : (c6355 a b) * TCGen.eval a b TCGen.b = (c6356 a b) := rfl
theorem p25152 : (c6356 a b) * TCGen.eval a b TCGen.B = (c6355 a b) := tc_inv a b (p25151 a b)
theorem p25153 : (c6356 a b) * TCGen.eval a b TCGen.A = (c6357 a b) := rfl
theorem p25154 : (c6357 a b) * TCGen.eval a b TCGen.a = (c6356 a b) := tc_inv a b (p25153 a b)
theorem p25155 : (c6357 a b) * TCGen.eval a b TCGen.B = (c6358 a b) := rfl
theorem p25156 : (c6358 a b) * TCGen.eval a b TCGen.b = (c6357 a b) := tc_inv a b (p25155 a b)
theorem p25157 : (c6358 a b) * TCGen.eval a b TCGen.a = (c6277 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p10020 a b)) (p23956 a b)) (p24328 a b)) (p25147 a b)) (p25149 a b)) (p25151 a b)) (p25153 a b)) (p25155 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p653 a b)) (p23745 a b)) (p886 a b)) (p8574 a b)) (p8704 a b)) (p24867 a b)) (p24875 a b)) rfl
theorem p25158 : (c6277 a b) * TCGen.eval a b TCGen.A = (c6358 a b) := tc_inv a b (p25157 a b)
theorem p25159 : (c6342 a b) * TCGen.eval a b TCGen.B = (c6060 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p10020 a b)) (p23815 a b)) (p25058 a b)) (p23959 a b)) (p24559 a b)) (p25119 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c196 a b)) (p653 a b)) (p470 a b)) (p472 a b)) (p23792 a b)) (p6633 a b)) (p6635 a b)) (p24000 a b)) (p24257 a b)) (p24255 a b)) rfl
theorem p25160 : (c6060 a b) * TCGen.eval a b TCGen.b = (c6342 a b) := tc_inv a b (p25159 a b)
theorem p25161 : (c2151 a b) * TCGen.eval a b TCGen.a = (c6359 a b) := rfl
theorem p25162 : (c6359 a b) * TCGen.eval a b TCGen.A = (c2151 a b) := tc_inv a b (p25161 a b)
theorem p25163 : (c6359 a b) * TCGen.eval a b TCGen.b = (c6360 a b) := rfl
theorem p25164 : (c6360 a b) * TCGen.eval a b TCGen.B = (c6359 a b) := tc_inv a b (p25163 a b)
theorem p25165 : (c6360 a b) * TCGen.eval a b TCGen.b = (c6361 a b) := rfl
theorem p25166 : (c6361 a b) * TCGen.eval a b TCGen.B = (c6360 a b) := tc_inv a b (p25165 a b)
theorem p25167 : (c6361 a b) * TCGen.eval a b TCGen.a = (c5809 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p6269 a b)) (p6334 a b)) (p8041 a b)) (p25161 a b)) (p25163 a b)) (p25165 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p522 a b)) (p481 a b)) (p2672 a b)) (p11976 a b)) (p23259 a b)) rfl
theorem p25168 : (c5809 a b) * TCGen.eval a b TCGen.A = (c6361 a b) := tc_inv a b (p25167 a b)
theorem p25169 : (c6359 a b) * TCGen.eval a b TCGen.B = (c6362 a b) := rfl
theorem p25170 : (c6362 a b) * TCGen.eval a b TCGen.b = (c6359 a b) := tc_inv a b (p25169 a b)
theorem p25171 : (c6362 a b) * TCGen.eval a b TCGen.B = (c6361 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p6269 a b)) (p6689 a b)) (p6757 a b)) (p25161 a b)) (p25169 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p6617 a b)) (p478 a b)) (p2672 a b)) (p7964 a b)) (p23288 a b)) (p25168 a b)) rfl
theorem p25173 : (c2138 a b) * TCGen.eval a b TCGen.a = (c6363 a b) := rfl
theorem p25174 : (c6363 a b) * TCGen.eval a b TCGen.A = (c2138 a b) := tc_inv a b (p25173 a b)
theorem p25175 : (c6363 a b) * TCGen.eval a b TCGen.a = (c6364 a b) := rfl
theorem p25177 : (c6364 a b) * TCGen.eval a b TCGen.B = (c6365 a b) := rfl
theorem p25179 : (c6365 a b) * TCGen.eval a b TCGen.a = (c6177 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p6269 a b)) (p13754 a b)) (p1759 a b)) (p6725 a b)) (p6727 a b)) (p25173 a b)) (p25175 a b)) (p25177 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p6617 a b)) (p477 a b)) (p475 a b)) (p23792 a b)) (p6633 a b)) (p24131 a b)) (p24575 a b)) rfl
theorem p25181 : (c6286 a b) * TCGen.eval a b TCGen.b = (c2002 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p6269 a b)) (p13754 a b)) (p1758 a b)) (p1756 a b)) (p1755 a b)) (p13709 a b)) (p19221 a b)) (p19214 a b)) (p19215 a b)) (p4713 a b)) (p19189 a b)) (p25006 a b)) (p25005 a b)) (p24899 a b)) (path_step a b (path_nil a b (c200 a b)) (p6269 a b)) rfl
theorem p25182 : (c6286 a b) = (c2121 a b) := tc_col_i a b (p25181 a b) (p6689 a b) rfl
theorem p25183 : (c2121 a b) = (c6286 a b) := tc_sym (p25182 a b)
theorem p25184 : (c6286 a b) = (c2121 a b) := tc_sym (p25183 a b)
theorem p25185 : (c2121 a b) = (c6286 a b) := tc_sym (p25184 a b)
theorem p25186 : (c2122 a b) = (c6287 a b) := tc_col a b (p25185 a b) (p6691 a b) (p24901 a b)
theorem p25187 : (c6287 a b) = (c2122 a b) := tc_sym (p25186 a b)
theorem p25188 : (c2121 a b) = (c6286 a b) := tc_sym (p25184 a b)
theorem p25189 : (c6094 a b) = (c4722 a b) := tc_col a b (p25188 a b) (p24347 a b) (p24900 a b)
theorem p25190 : (c4722 a b) = (c6094 a b) := tc_sym (p25189 a b)
theorem p25191 : (c6094 a b) = (c4722 a b) := tc_sym (p25190 a b)
theorem p25192 : (c2122 a b) = (c6287 a b) := tc_sym (p25187 a b)
theorem p25193 : (c2123 a b) = (c6288 a b) := tc_col a b (p25192 a b) (p6693 a b) (p24903 a b)
theorem p25194 : (c6288 a b) = (c2123 a b) := tc_sym (p25193 a b)
theorem p25198 : (c4722 a b) = (c6094 a b) := tc_sym (p25191 a b)
theorem p25199 : (c4722 a b) * TCGen.eval a b TCGen.a = (c2121 a b) := tc_cong a b (p25198 a b) (p24348 a b) rfl
theorem p25200 : (c2121 a b) * TCGen.eval a b TCGen.A = (c4722 a b) := tc_inv a b (p25199 a b)
theorem p25201 : (c4722 a b) = (c6094 a b) := tc_sym (p25191 a b)
theorem p25202 : (c6306 a b) = (c6170 a b) := tc_col a b (p25201 a b) (p25006 a b) (p24550 a b)
theorem p25203 : (c6170 a b) = (c6306 a b) := tc_sym (p25202 a b)
theorem p25204 : (c6306 a b) = (c6170 a b) := tc_sym (p25203 a b)
theorem p25205 : (c4722 a b) = (c6094 a b) := tc_sym (p25191 a b)
theorem p25206 : (c1264 a b) = (c6238 a b) := tc_col a b (p25205 a b) (p22812 a b) (p24733 a b)
theorem p25207 : (c6238 a b) = (c1264 a b) := tc_sym (p25206 a b)
theorem p25208 : (c4722 a b) = (c6094 a b) := tc_sym (p25191 a b)
theorem p25209 : (c1543 a b) = (c6188 a b) := tc_col a b (p25208 a b) (p19190 a b) (p24603 a b)
theorem p25210 : (c6188 a b) = (c1543 a b) := tc_sym (p25209 a b)
theorem p25211 : (c2123 a b) = (c6288 a b) := tc_sym (p25194 a b)
theorem p25212 : (c6108 a b) = (c6289 a b) := tc_col a b (p25211 a b) (p24534 a b) (p24905 a b)
theorem p25213 : (c6289 a b) = (c6108 a b) := tc_sym (p25212 a b)
theorem p25214 : (c6170 a b) = (c6306 a b) := tc_sym (p25204 a b)
theorem p25215 : (c6170 a b) * TCGen.eval a b TCGen.a = (c4722 a b) := tc_cong a b (p25214 a b) (p25005 a b) rfl
theorem p25217 : (c6170 a b) = (c6306 a b) := tc_sym (p25204 a b)
theorem p25218 : (c6169 a b) = (c6305 a b) := tc_col a b (p25217 a b) (p24548 a b) (p25004 a b)
theorem p25219 : (c6305 a b) = (c6169 a b) := tc_sym (p25218 a b)
theorem p25220 : (c1264 a b) = (c6238 a b) := tc_sym (p25207 a b)
theorem p25221 : (c1265 a b) = (c6237 a b) := tc_col a b (p25220 a b) (p3774 a b) (p24731 a b)
theorem p25222 : (c6237 a b) = (c1265 a b) := tc_sym (p25221 a b)
theorem p25223 : (c1543 a b) = (c6188 a b) := tc_sym (p25210 a b)
theorem p25224 : (c4789 a b) = (c6187 a b) := tc_col a b (p25223 a b) (p19209 a b) (p24601 a b)
theorem p25225 : (c6187 a b) = (c4789 a b) := tc_sym (p25224 a b)
theorem p25226 : (c6108 a b) = (c6289 a b) := tc_sym (p25213 a b)
theorem p25227 : (c6109 a b) = (c6276 a b) := tc_col a b (p25226 a b) (p24383 a b) (p24907 a b)
theorem p25228 : (c6276 a b) = (c6109 a b) := tc_sym (p25227 a b)
theorem p25232 : (c6169 a b) = (c6305 a b) := tc_sym (p25219 a b)
theorem p25233 : (c6168 a b) = (c6304 a b) := tc_col a b (p25232 a b) (p24546 a b) (p25002 a b)
theorem p25234 : (c6304 a b) = (c6168 a b) := tc_sym (p25233 a b)
theorem p25235 : (c1265 a b) = (c6237 a b) := tc_sym (p25222 a b)
theorem p25236 : (c1996 a b) = (c6236 a b) := tc_col a b (p25235 a b) (p19128 a b) (p24729 a b)
theorem p25237 : (c6236 a b) = (c1996 a b) := tc_sym (p25236 a b)
theorem p25238 : (c4789 a b) = (c6187 a b) := tc_sym (p25225 a b)
theorem p25239 : (c4797 a b) = (c6186 a b) := tc_col a b (p25238 a b) (p16468 a b) (p24599 a b)
theorem p25240 : (c6186 a b) = (c4797 a b) := tc_sym (p25239 a b)
theorem p25241 : (c6109 a b) = (c6276 a b) := tc_sym (p25228 a b)
theorem p25242 : (c6109 a b) * TCGen.eval a b TCGen.a = (c3056 a b) := tc_cong a b (p25241 a b) (p24873 a b) rfl
theorem p25243 : (c3056 a b) * TCGen.eval a b TCGen.A = (c6109 a b) := tc_inv a b (p25242 a b)
theorem p25244 : (c6109 a b) = (c6276 a b) := tc_sym (p25228 a b)
theorem p25245 : (c6110 a b) = (c6277 a b) := tc_col a b (p25244 a b) (p24385 a b) (p24878 a b)
theorem p25246 : (c6277 a b) = (c6110 a b) := tc_sym (p25245 a b)
theorem p25247 : (c6109 a b) = (c6276 a b) := tc_sym (p25228 a b)
theorem p25248 : (c6109 a b) * TCGen.eval a b TCGen.B = (c6275 a b) := tc_cong a b (p25247 a b) (p24872 a b) rfl
theorem p25249 : (c6275 a b) * TCGen.eval a b TCGen.b = (c6109 a b) := tc_inv a b (p25248 a b)
theorem p25250 : (c6168 a b) = (c6304 a b) := tc_sym (p25234 a b)
theorem p25251 : (c6168 a b) * TCGen.eval a b TCGen.B = (c6303 a b) := tc_cong a b (p25250 a b) (p25000 a b) rfl
theorem p25252 : (c6303 a b) * TCGen.eval a b TCGen.b = (c6168 a b) := tc_inv a b (p25251 a b)
theorem p25253 : (c1996 a b) = (c6236 a b) := tc_sym (p25237 a b)
theorem p25254 : (c5224 a b) = (c6235 a b) := tc_col a b (p25253 a b) (p19094 a b) (p24727 a b)
theorem p25255 : (c6235 a b) = (c5224 a b) := tc_sym (p25254 a b)
theorem p25256 : (c4797 a b) = (c6186 a b) := tc_sym (p25240 a b)
theorem p25257 : (c4797 a b) * TCGen.eval a b TCGen.A = (c6185 a b) := tc_cong a b (p25256 a b) (p24597 a b) rfl
theorem p25259 : (c6110 a b) = (c6277 a b) := tc_sym (p25246 a b)
theorem p25260 : (c6111 a b) = (c6358 a b) := tc_col a b (p25259 a b) (p24387 a b) (p25158 a b)
theorem p25261 : (c6358 a b) = (c6111 a b) := tc_sym (p25260 a b)
theorem p25262 : (c6110 a b) = (c6277 a b) := tc_sym (p25246 a b)
theorem p25263 : (c6110 a b) * TCGen.eval a b TCGen.b = (c6274 a b) := tc_cong a b (p25262 a b) (p24876 a b) rfl
theorem p25264 : (c6274 a b) * TCGen.eval a b TCGen.B = (c6110 a b) := tc_inv a b (p25263 a b)
theorem p25265 : (c5224 a b) = (c6235 a b) := tc_sym (p25255 a b)
theorem p25266 : (c4254 a b) = (c6234 a b) := tc_col a b (p25265 a b) (p19421 a b) (p24725 a b)
theorem p25267 : (c6234 a b) = (c4254 a b) := tc_sym (p25266 a b)
theorem p25268 : (c6111 a b) = (c6358 a b) := tc_sym (p25261 a b)
theorem p25269 : (c6111 a b) * TCGen.eval a b TCGen.b = (c6357 a b) := tc_cong a b (p25268 a b) (p25156 a b) rfl
theorem p25271 : (c4254 a b) = (c6234 a b) := tc_sym (p25267 a b)
theorem p25272 : (c4255 a b) = (c4137 a b) := tc_col a b (p25271 a b) (p14611 a b) (p24723 a b)
theorem p25273 : (c4137 a b) = (c4255 a b) := tc_sym (p25272 a b)
theorem p25274 : (c4255 a b) = (c4137 a b) := tc_sym (p25273 a b)
theorem p25275 : (c4137 a b) = (c4255 a b) := tc_sym (p25274 a b)
theorem p25276 : (c4137 a b) * TCGen.eval a b TCGen.A = (c4254 a b) := tc_cong a b (p25275 a b) (p14612 a b) rfl
theorem p25277 : (c4254 a b) * TCGen.eval a b TCGen.a = (c4137 a b) := tc_inv a b (p25276 a b)
theorem p25278 : (c4137 a b) = (c4255 a b) := tc_sym (p25274 a b)
theorem p25279 : (c4136 a b) = (c4256 a b) := tc_col a b (p25278 a b) (p14181 a b) (p14613 a b)
theorem p25280 : (c4256 a b) = (c4136 a b) := tc_sym (p25279 a b)
theorem p25281 : (c4136 a b) = (c4256 a b) := tc_sym (p25280 a b)
theorem p25282 : (c4319 a b) = (c4203 a b) := tc_col a b (p25281 a b) (p14789 a b) (p14615 a b)
theorem p25283 : (c4203 a b) = (c4319 a b) := tc_sym (p25282 a b)
theorem p25284 : (c4319 a b) = (c4203 a b) := tc_sym (p25283 a b)
theorem p25285 : (c4203 a b) = (c4319 a b) := tc_sym (p25284 a b)
theorem p25286 : (c1074 a b) = (c4320 a b) := tc_col a b (p25285 a b) (p14392 a b) (p14791 a b)
theorem p25287 : (c4320 a b) = (c1074 a b) := tc_sym (p25286 a b)
theorem p25288 : (c4203 a b) = (c4319 a b) := tc_sym (p25284 a b)
theorem p25289 : (c4203 a b) * TCGen.eval a b TCGen.A = (c4136 a b) := tc_cong a b (p25288 a b) (p14790 a b) rfl
theorem p25290 : (c4136 a b) * TCGen.eval a b TCGen.a = (c4203 a b) := tc_inv a b (p25289 a b)
theorem p25291 : (c1074 a b) = (c4320 a b) := tc_sym (p25287 a b)
theorem p25292 : (c1073 a b) = (c4321 a b) := tc_col a b (p25291 a b) (p3183 a b) (p14793 a b)
theorem p25293 : (c4321 a b) = (c1073 a b) := tc_sym (p25292 a b)
theorem p25294 : (c1074 a b) = (c4320 a b) := tc_sym (p25287 a b)
theorem p25295 : (c4185 a b) = (c4796 a b) := tc_col a b (p25294 a b) (p14341 a b) (p23231 a b)
theorem p25296 : (c4796 a b) = (c4185 a b) := tc_sym (p25295 a b)
theorem p25297 : (c1073 a b) = (c4321 a b) := tc_sym (p25293 a b)
theorem p25298 : (c4305 a b) = (c4322 a b) := tc_col a b (p25297 a b) (p14737 a b) (p14795 a b)
theorem p25299 : (c4322 a b) = (c4305 a b) := tc_sym (p25298 a b)
theorem p25300 : (c4185 a b) = (c4796 a b) := tc_sym (p25296 a b)
theorem p25301 : (c5709 a b) = (c4716 a b) := tc_col a b (p25300 a b) (p22886 a b) (p16466 a b)
theorem p25302 : (c4716 a b) = (c5709 a b) := tc_sym (p25301 a b)
theorem p25303 : (c5709 a b) = (c4716 a b) := tc_sym (p25302 a b)
theorem p25307 : (c4305 a b) = (c4322 a b) := tc_sym (p25299 a b)
theorem p25308 : (c4305 a b) * TCGen.eval a b TCGen.b = (c4544 a b) := tc_cong a b (p25307 a b) (p15480 a b) rfl
theorem p25310 : (c4305 a b) = (c4322 a b) := tc_sym (p25299 a b)
theorem p25311 : (c4305 a b) * TCGen.eval a b TCGen.B = (c4442 a b) := tc_cong a b (p25310 a b) (p15166 a b) rfl
theorem p25313 : (c4716 a b) = (c5709 a b) := tc_sym (p25303 a b)
theorem p25314 : (c4716 a b) * TCGen.eval a b TCGen.A = (c4185 a b) := tc_cong a b (p25313 a b) (p22887 a b) rfl
theorem p25315 : (c4185 a b) * TCGen.eval a b TCGen.a = (c4716 a b) := tc_inv a b (p25314 a b)
theorem p25316 : (c4716 a b) = (c5709 a b) := tc_sym (p25303 a b)
theorem p25317 : (c1546 a b) = (c5710 a b) := tc_col a b (p25316 a b) (p19304 a b) (p22847 a b)
theorem p25318 : (c5710 a b) = (c1546 a b) := tc_sym (p25317 a b)
theorem p25319 : (c1546 a b) = (c5710 a b) := tc_sym (p25318 a b)
theorem p25320 : (c4772 a b) = (c1444 a b) := tc_col a b (p25319 a b) (p19297 a b) (p22849 a b)
theorem p25321 : (c1444 a b) = (c4772 a b) := tc_sym (p25320 a b)
theorem p25322 : (c4772 a b) = (c1444 a b) := tc_sym (p25321 a b)
theorem p25323 : (c1444 a b) = (c4772 a b) := tc_sym (p25322 a b)
theorem p25324 : (c1444 a b) * TCGen.eval a b TCGen.A = (c1546 a b) := tc_cong a b (p25323 a b) (p19298 a b) rfl
theorem p25325 : (c1546 a b) * TCGen.eval a b TCGen.a = (c1444 a b) := tc_inv a b (p25324 a b)
theorem p25326 : (c1444 a b) = (c4772 a b) := tc_sym (p25322 a b)
theorem p25327 : (c1443 a b) = (c4778 a b) := tc_col a b (p25326 a b) (p4329 a b) (p16416 a b)
theorem p25328 : (c4778 a b) = (c1443 a b) := tc_sym (p25327 a b)
theorem p25329 : (c1443 a b) = (c4778 a b) := tc_sym (p25328 a b)
theorem p25330 : (c1442 a b) = (c4779 a b) := tc_col a b (p25329 a b) (p4327 a b) (p16418 a b)
theorem p25331 : (c4779 a b) = (c1442 a b) := tc_sym (p25330 a b)
theorem p25332 : (c1442 a b) = (c4779 a b) := tc_sym (p25331 a b)
theorem p25333 : (c1442 a b) * TCGen.eval a b TCGen.a = (c2939 a b) := tc_cong a b (p25332 a b) (p16579 a b) rfl
theorem p25334 : (c2939 a b) * TCGen.eval a b TCGen.A = (c1442 a b) := tc_inv a b (p25333 a b)
theorem p25335 : (c1442 a b) = (c4779 a b) := tc_sym (p25331 a b)
theorem p25336 : (c1442 a b) * TCGen.eval a b TCGen.b = (c4907 a b) := tc_cong a b (p25335 a b) (p16784 a b) rfl
theorem p25337 : (c4907 a b) * TCGen.eval a b TCGen.B = (c1442 a b) := tc_inv a b (p25336 a b)
theorem p25338 : (c1442 a b) = (c4779 a b) := tc_sym (p25331 a b)
theorem p25339 : (c1441 a b) = (c4927 a b) := tc_col a b (p25338 a b) (p4325 a b) (p16829 a b)
theorem p25340 : (c4927 a b) = (c1441 a b) := tc_sym (p25339 a b)
theorem p25341 : (c1441 a b) = (c4927 a b) := tc_sym (p25340 a b)
theorem p25342 : (c1441 a b) * TCGen.eval a b TCGen.a = (c4928 a b) := tc_cong a b (p25341 a b) (p16831 a b) rfl
theorem p25343 : (c4928 a b) * TCGen.eval a b TCGen.A = (c1441 a b) := tc_inv a b (p25342 a b)
theorem p25344 : (c4761 a b) * TCGen.eval a b TCGen.a = (c6366 a b) := rfl
theorem p25346 : (c6366 a b) * TCGen.eval a b TCGen.b = (c6367 a b) := rfl
theorem p25348 : (c6367 a b) * TCGen.eval a b TCGen.b = (c6368 a b) := rfl
theorem p25350 : (c6368 a b) * TCGen.eval a b TCGen.a = (c6369 a b) := rfl
theorem p25352 : (c6369 a b) * TCGen.eval a b TCGen.a = (c5500 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p6269 a b)) (p13754 a b)) (p1758 a b)) (p16316 a b)) (p16349 a b)) (p25344 a b)) (p25346 a b)) (p25348 a b)) (p25350 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p522 a b)) (p481 a b)) (p2672 a b)) (p2670 a b)) (p2668 a b)) (p21535 a b)) rfl
theorem p25353 : (c5500 a b) * TCGen.eval a b TCGen.A = (c6369 a b) := tc_inv a b (p25352 a b)
theorem p25354 : (c5586 a b) * TCGen.eval a b TCGen.B = (c6370 a b) := rfl
theorem p25356 : (c6370 a b) * TCGen.eval a b TCGen.A = (c6371 a b) := rfl
theorem p25357 : (c6371 a b) * TCGen.eval a b TCGen.a = (c6370 a b) := tc_inv a b (p25356 a b)
theorem p25358 : (c6370 a b) * TCGen.eval a b TCGen.a = (c6372 a b) := rfl
theorem p25359 : (c6372 a b) * TCGen.eval a b TCGen.A = (c6370 a b) := tc_inv a b (p25358 a b)
theorem p25360 : (c6372 a b) * TCGen.eval a b TCGen.B = (c2008 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p6269 a b)) (p13754 a b)) (p21827 a b)) (p21991 a b)) (p21990 a b)) (p21829 a b)) (p25354 a b)) (p25356 a b)) (p25357 a b)) (p25358 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p6269 a b)) (p6334 a b)) (p6336 a b)) (p13797 a b)) (p13798 a b)) rfl
theorem p25361 : (c2008 a b) * TCGen.eval a b TCGen.b = (c6372 a b) := tc_inv a b (p25360 a b)
theorem p25362 : (c6213 a b) * TCGen.eval a b TCGen.a = (c6373 a b) := rfl
theorem p25364 : (c6373 a b) * TCGen.eval a b TCGen.a = (c6374 a b) := rfl
theorem p25366 : (c6374 a b) * TCGen.eval a b TCGen.B = (c6375 a b) := rfl
theorem p25368 : (c6375 a b) * TCGen.eval a b TCGen.B = (c6376 a b) := rfl
theorem p25370 : (c6376 a b) * TCGen.eval a b TCGen.a = (c6377 a b) := rfl
theorem p25372 : (c6377 a b) * TCGen.eval a b TCGen.a = (c6207 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p6269 a b)) (p13754 a b)) (p21827 a b)) (p24669 a b)) (p25362 a b)) (p25364 a b)) (p25366 a b)) (p25368 a b)) (p25370 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p6617 a b)) (p478 a b)) (p2672 a b)) (p2670 a b)) (p21521 a b)) (p24654 a b)) rfl
theorem p25374 : (c4421 a b) * TCGen.eval a b TCGen.a = (c6378 a b) := rfl
theorem p25376 : (c6378 a b) * TCGen.eval a b TCGen.B = (c6379 a b) := rfl
theorem p25377 : (c6379 a b) * TCGen.eval a b TCGen.b = (c6378 a b) := tc_inv a b (p25376 a b)
theorem p25378 : (c6379 a b) * TCGen.eval a b TCGen.a = (c6380 a b) := rfl
theorem p25379 : (c6380 a b) * TCGen.eval a b TCGen.A = (c6379 a b) := tc_inv a b (p25378 a b)
theorem p25380 : (c6380 a b) * TCGen.eval a b TCGen.b = (c6381 a b) := rfl
theorem p25381 : (c6381 a b) * TCGen.eval a b TCGen.B = (c6380 a b) := tc_inv a b (p25380 a b)
theorem p25382 : (c6381 a b) * TCGen.eval a b TCGen.a = (c6073 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p6269 a b)) (p6334 a b)) (p6338 a b)) (p8030 a b)) (p12863 a b)) (p19690 a b)) (p25374 a b)) (p25376 a b)) (p25378 a b)) (p25380 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p6617 a b)) (p477 a b)) (p23023 a b)) (p24287 a b)) (p24285 a b)) rfl
theorem p25383 : (c6073 a b) * TCGen.eval a b TCGen.A = (c6381 a b) := tc_inv a b (p25382 a b)
theorem p25384 : (c6372 a b) * TCGen.eval a b TCGen.a = (c6382 a b) := rfl
theorem p25385 : (c6382 a b) * TCGen.eval a b TCGen.A = (c6372 a b) := tc_inv a b (p25384 a b)
theorem p25386 : (c6382 a b) * TCGen.eval a b TCGen.b = (c6383 a b) := rfl
theorem p25387 : (c6383 a b) * TCGen.eval a b TCGen.B = (c6382 a b) := tc_inv a b (p25386 a b)
theorem p25388 : (c6383 a b) * TCGen.eval a b TCGen.A = (c6384 a b) := rfl
theorem p25389 : (c6384 a b) * TCGen.eval a b TCGen.a = (c6383 a b) := tc_inv a b (p25388 a b)
theorem p25390 : (c6384 a b) * TCGen.eval a b TCGen.b = (c5315 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p6269 a b)) (p6334 a b)) (p6336 a b)) (p25361 a b)) (p25384 a b)) (p25386 a b)) (p25388 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p522 a b)) (p482 a b)) (p399 a b)) (p1921 a b)) (p2662 a b)) (p20097 a b)) (p3134 a b)) (p20296 a b)) rfl
theorem p25391 : (c5315 a b) * TCGen.eval a b TCGen.B = (c6384 a b) := tc_inv a b (p25390 a b)
theorem p25392 : (c2008 a b) * TCGen.eval a b TCGen.B = (c6385 a b) := rfl
theorem p25393 : (c6385 a b) * TCGen.eval a b TCGen.b = (c2008 a b) := tc_inv a b (p25392 a b)
theorem p25394 : (c6385 a b) * TCGen.eval a b TCGen.a = (c6386 a b) := rfl
theorem p25395 : (c6386 a b) * TCGen.eval a b TCGen.A = (c6385 a b) := tc_inv a b (p25394 a b)
theorem p25396 : (c6386 a b) * TCGen.eval a b TCGen.b = (c6387 a b) := rfl
theorem p25397 : (c6387 a b) * TCGen.eval a b TCGen.B = (c6386 a b) := tc_inv a b (p25396 a b)
theorem p25398 : (c6387 a b) * TCGen.eval a b TCGen.A = (c6388 a b) := rfl
theorem p25399 : (c6388 a b) * TCGen.eval a b TCGen.a = (c6387 a b) := tc_inv a b (p25398 a b)
theorem p25400 : (c6388 a b) * TCGen.eval a b TCGen.B = (c6389 a b) := rfl
theorem p25401 : (c6389 a b) * TCGen.eval a b TCGen.b = (c6388 a b) := tc_inv a b (p25400 a b)
theorem p25402 : (c6389 a b) * TCGen.eval a b TCGen.a = (c6390 a b) := rfl
theorem p25403 : (c6390 a b) * TCGen.eval a b TCGen.A = (c6389 a b) := tc_inv a b (p25402 a b)
theorem p25404 : (c6390 a b) * TCGen.eval a b TCGen.b = (c6391 a b) := rfl
theorem p25405 : (c6391 a b) * TCGen.eval a b TCGen.B = (c6390 a b) := tc_inv a b (p25404 a b)
theorem p25406 : (c6391 a b) * TCGen.eval a b TCGen.A = (c6060 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p6269 a b)) (p6334 a b)) (p6336 a b)) (p25392 a b)) (p25394 a b)) (p25396 a b)) (p25398 a b)) (p25400 a b)) (p25402 a b)) (p25404 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c200 a b)) (p6617 a b)) (p6623 a b)) (p6643 a b)) (p24257 a b)) (p24255 a b)) rfl
theorem p25407 : (c6060 a b) * TCGen.eval a b TCGen.a = (c6391 a b) := tc_inv a b (p25406 a b)
theorem p25408 : (c1350 a b) * TCGen.eval a b TCGen.a = (c201 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p526 a b)) (p3756 a b)) (p4051 a b)) (path_nil a b (c201 a b)) rfl
theorem p25409 : (c1350 a b) = (c313 a b) := tc_col_i a b (p25408 a b) (p821 a b) rfl
theorem p25410 : (c313 a b) = (c1350 a b) := tc_sym (p25409 a b)
theorem p25411 : (c1350 a b) = (c313 a b) := tc_sym (p25410 a b)
theorem p25412 : (c313 a b) = (c1350 a b) := tc_sym (p25411 a b)
theorem p25413 : (c1216 a b) = (c1258 a b) := tc_col a b (p25412 a b) (p3655 a b) (p4052 a b)
theorem p25414 : (c1258 a b) = (c1216 a b) := tc_sym (p25413 a b)
theorem p25415 : (c313 a b) = (c1350 a b) := tc_sym (p25411 a b)
theorem p25416 : (c1214 a b) = (c1351 a b) := tc_col a b (p25415 a b) (p3658 a b) (p4053 a b)
theorem p25417 : (c1351 a b) = (c1214 a b) := tc_sym (p25416 a b)
theorem p25418 : (c1216 a b) = (c1258 a b) := tc_sym (p25414 a b)
theorem p25419 : (c1281 a b) = (c202 a b) := tc_col a b (p25418 a b) (p3830 a b) (p3757 a b)
theorem p25420 : (c202 a b) = (c1281 a b) := tc_sym (p25419 a b)
theorem p25421 : (c1281 a b) = (c202 a b) := tc_sym (p25420 a b)
theorem p25422 : (c1216 a b) = (c1258 a b) := tc_sym (p25414 a b)
theorem p25423 : (c3384 a b) = (c3616 a b) := tc_col a b (p25422 a b) (p10933 a b) (p11749 a b)
theorem p25424 : (c3616 a b) = (c3384 a b) := tc_sym (p25423 a b)
theorem p25425 : (c1216 a b) = (c1258 a b) := tc_sym (p25414 a b)
theorem p25426 : (c1263 a b) = (c3324 a b) := tc_col a b (p25425 a b) (p3771 a b) (p10759 a b)
theorem p25427 : (c3324 a b) = (c1263 a b) := tc_sym (p25426 a b)
theorem p25428 : (c1214 a b) = (c1351 a b) := tc_sym (p25417 a b)
theorem p25429 : (c1331 a b) = (c1352 a b) := tc_col a b (p25428 a b) (p3963 a b) (p4055 a b)
theorem p25430 : (c1352 a b) = (c1331 a b) := tc_sym (p25429 a b)
theorem p25431 : (c202 a b) = (c1281 a b) := tc_sym (p25421 a b)
theorem p25432 : (c202 a b) * TCGen.eval a b TCGen.a = (c1216 a b) := tc_cong a b (p25431 a b) (p3829 a b) rfl
theorem p25433 : (c1216 a b) * TCGen.eval a b TCGen.A = (c202 a b) := tc_inv a b (p25432 a b)
theorem p25434 : (c202 a b) = (c1281 a b) := tc_sym (p25421 a b)
theorem p25435 : (c1195 a b) = (c1280 a b) := tc_col a b (p25434 a b) (p3553 a b) (p3828 a b)
theorem p25436 : (c1280 a b) = (c1195 a b) := tc_sym (p25435 a b)
theorem p25437 : (c3384 a b) = (c3616 a b) := tc_sym (p25424 a b)
theorem p25438 : (c5089 a b) = (c3617 a b) := tc_col a b (p25437 a b) (p19634 a b) (p11751 a b)
theorem p25439 : (c3617 a b) = (c5089 a b) := tc_sym (p25438 a b)
theorem p25440 : (c5089 a b) = (c3617 a b) := tc_sym (p25439 a b)
theorem p25441 : (c1263 a b) = (c3324 a b) := tc_sym (p25427 a b)
theorem p25442 : (c6241 a b) = (c3325 a b) := tc_col a b (p25441 a b) (p24753 a b) (p10761 a b)
theorem p25443 : (c3325 a b) = (c6241 a b) := tc_sym (p25442 a b)
theorem p25444 : (c6241 a b) = (c3325 a b) := tc_sym (p25443 a b)
theorem p25445 : (c1263 a b) = (c3324 a b) := tc_sym (p25427 a b)
theorem p25446 : (c1262 a b) = (c6284 a b) := tc_col a b (p25445 a b) (p3769 a b) (p24895 a b)
theorem p25447 : (c6284 a b) = (c1262 a b) := tc_sym (p25446 a b)
theorem p25448 : (c1331 a b) = (c1352 a b) := tc_sym (p25430 a b)
theorem p25449 : (c1518 a b) = (c840 a b) := tc_col a b (p25448 a b) (p4642 a b) (p4057 a b)
theorem p25450 : (c840 a b) = (c1518 a b) := tc_sym (p25449 a b)
theorem p25451 : (c1518 a b) = (c840 a b) := tc_sym (p25450 a b)
theorem p25452 : (c1331 a b) = (c1352 a b) := tc_sym (p25430 a b)
theorem p25453 : (c1331 a b) * TCGen.eval a b TCGen.b = (c1465 a b) := tc_cong a b (p25452 a b) (p4383 a b) rfl
theorem p25454 : (c1465 a b) * TCGen.eval a b TCGen.B = (c1331 a b) := tc_inv a b (p25453 a b)
theorem p25455 : (c1195 a b) = (c1280 a b) := tc_sym (p25436 a b)
theorem p25456 : (c1316 a b) = (c1279 a b) := tc_col a b (p25455 a b) (p3928 a b) (p3826 a b)
theorem p25457 : (c1279 a b) = (c1316 a b) := tc_sym (p25456 a b)
theorem p25458 : (c1316 a b) = (c1279 a b) := tc_sym (p25457 a b)
theorem p25459 : (c3617 a b) = (c5089 a b) := tc_sym (p25440 a b)
theorem p25460 : (c3617 a b) * TCGen.eval a b TCGen.a = (c3384 a b) := tc_cong a b (p25459 a b) (p19635 a b) rfl
theorem p25461 : (c3384 a b) * TCGen.eval a b TCGen.A = (c3617 a b) := tc_inv a b (p25460 a b)
theorem p25462 : (c3617 a b) = (c5089 a b) := tc_sym (p25440 a b)
theorem p25463 : (c3617 a b) * TCGen.eval a b TCGen.B = (c5088 a b) := tc_cong a b (p25462 a b) (p17351 a b) rfl
theorem p25464 : (c5088 a b) * TCGen.eval a b TCGen.b = (c3617 a b) := tc_inv a b (p25463 a b)
theorem p25465 : (c3325 a b) = (c6241 a b) := tc_sym (p25444 a b)
theorem p25466 : (c3325 a b) * TCGen.eval a b TCGen.A = (c1263 a b) := tc_cong a b (p25465 a b) (p24754 a b) rfl
theorem p25467 : (c1263 a b) * TCGen.eval a b TCGen.a = (c3325 a b) := tc_inv a b (p25466 a b)
theorem p25468 : (c3325 a b) = (c6241 a b) := tc_sym (p25444 a b)
theorem p25469 : (c2883 a b) = (c6242 a b) := tc_col a b (p25468 a b) (p24860 a b) (p24755 a b)
theorem p25470 : (c6242 a b) = (c2883 a b) := tc_sym (p25469 a b)
theorem p25471 : (c1262 a b) = (c6284 a b) := tc_sym (p25447 a b)
theorem p25472 : (c6300 a b) = (c6283 a b) := tc_col a b (p25471 a b) (p24989 a b) (p24893 a b)
theorem p25473 : (c6283 a b) = (c6300 a b) := tc_sym (p25472 a b)
theorem p25474 : (c6300 a b) = (c6283 a b) := tc_sym (p25473 a b)
theorem p25475 : (c840 a b) = (c1518 a b) := tc_sym (p25451 a b)
theorem p25476 : (c840 a b) * TCGen.eval a b TCGen.A = (c1331 a b) := tc_cong a b (p25475 a b) (p4643 a b) rfl
theorem p25477 : (c1331 a b) * TCGen.eval a b TCGen.a = (c840 a b) := tc_inv a b (p25476 a b)
theorem p25478 : (c840 a b) = (c1518 a b) := tc_sym (p25451 a b)
theorem p25479 : (c1425 a b) = (c1519 a b) := tc_col a b (p25478 a b) (p4287 a b) (p4644 a b)
theorem p25480 : (c1519 a b) = (c1425 a b) := tc_sym (p25479 a b)
theorem p25481 : (c1279 a b) = (c1316 a b) := tc_sym (p25458 a b)
theorem p25482 : (c1279 a b) * TCGen.eval a b TCGen.a = (c1195 a b) := tc_cong a b (p25481 a b) (p3927 a b) rfl
theorem p25483 : (c1195 a b) * TCGen.eval a b TCGen.A = (c1279 a b) := tc_inv a b (p25482 a b)
theorem p25484 : (c1279 a b) = (c1316 a b) := tc_sym (p25458 a b)
theorem p25485 : (c1259 a b) = (c4062 a b) := tc_col a b (p25484 a b) (p11355 a b) (p13854 a b)
theorem p25486 : (c4062 a b) = (c1259 a b) := tc_sym (p25485 a b)
theorem p25487 : (c1279 a b) = (c1316 a b) := tc_sym (p25458 a b)
theorem p25488 : (c3527 a b) = (c5652 a b) := tc_col a b (p25487 a b) (p11427 a b) (p22044 a b)
theorem p25489 : (c5652 a b) = (c3527 a b) := tc_sym (p25488 a b)
theorem p25490 : (c1279 a b) = (c1316 a b) := tc_sym (p25458 a b)
theorem p25491 : (c1279 a b) * TCGen.eval a b TCGen.B = (c1315 a b) := tc_cong a b (p25490 a b) (p3926 a b) rfl
theorem p25492 : (c1315 a b) * TCGen.eval a b TCGen.b = (c1279 a b) := tc_inv a b (p25491 a b)
theorem p25493 : (c2883 a b) = (c6242 a b) := tc_sym (p25470 a b)
theorem p25494 : (c6291 a b) = (c6243 a b) := tc_col a b (p25493 a b) (p24915 a b) (p24757 a b)
theorem p25495 : (c6243 a b) = (c6291 a b) := tc_sym (p25494 a b)
theorem p25496 : (c6291 a b) = (c6243 a b) := tc_sym (p25495 a b)
theorem p25497 : (c6283 a b) = (c6300 a b) := tc_sym (p25474 a b)
theorem p25498 : (c6283 a b) * TCGen.eval a b TCGen.a = (c6302 a b) := tc_cong a b (p25497 a b) (p24993 a b) rfl
theorem p25499 : (c6302 a b) * TCGen.eval a b TCGen.A = (c6283 a b) := tc_inv a b (p25498 a b)
theorem p25503 : (c6283 a b) = (c6300 a b) := tc_sym (p25474 a b)
theorem p25504 : (c6283 a b) * TCGen.eval a b TCGen.B = (c1262 a b) := tc_cong a b (p25503 a b) (p24990 a b) rfl
theorem p25505 : (c1262 a b) * TCGen.eval a b TCGen.b = (c6283 a b) := tc_inv a b (p25504 a b)
theorem p25506 : (c1425 a b) = (c1519 a b) := tc_sym (p25480 a b)
theorem p25507 : (c1441 a b) = (c1520 a b) := tc_col a b (p25506 a b) (p4322 a b) (p4646 a b)
theorem p25508 : (c1520 a b) = (c1441 a b) := tc_sym (p25507 a b)
theorem p25509 : (c1259 a b) = (c4062 a b) := tc_sym (p25486 a b)
theorem p25510 : (c3346 a b) = (c4061 a b) := tc_col a b (p25509 a b) (p10813 a b) (p13852 a b)
theorem p25511 : (c4061 a b) = (c3346 a b) := tc_sym (p25510 a b)
theorem p25512 : (c3527 a b) = (c5652 a b) := tc_sym (p25489 a b)
theorem p25513 : (c3527 a b) * TCGen.eval a b TCGen.A = (c5651 a b) := tc_cong a b (p25512 a b) (p22042 a b) rfl
theorem p25514 : (c5651 a b) * TCGen.eval a b TCGen.a = (c3527 a b) := tc_inv a b (p25513 a b)
theorem p25515 : (c6243 a b) = (c6291 a b) := tc_sym (p25496 a b)
theorem p25516 : (c6243 a b) * TCGen.eval a b TCGen.A = (c2883 a b) := tc_cong a b (p25515 a b) (p24916 a b) rfl
theorem p25517 : (c2883 a b) * TCGen.eval a b TCGen.a = (c6243 a b) := tc_inv a b (p25516 a b)
theorem p25518 : (c1441 a b) = (c1520 a b) := tc_sym (p25508 a b)
theorem p25519 : (c4928 a b) = (c1521 a b) := tc_col a b (p25518 a b) (p25342 a b) (p4648 a b)
theorem p25520 : (c1521 a b) = (c4928 a b) := tc_sym (p25519 a b)
theorem p25521 : (c4928 a b) = (c1521 a b) := tc_sym (p25520 a b)
theorem p25522 : (c3346 a b) = (c4061 a b) := tc_sym (p25511 a b)
theorem p25523 : (c3347 a b) = (c4060 a b) := tc_col a b (p25522 a b) (p10815 a b) (p13850 a b)
theorem p25524 : (c4060 a b) = (c3347 a b) := tc_sym (p25523 a b)
theorem p25525 : (c1521 a b) = (c4928 a b) := tc_sym (p25521 a b)
theorem p25526 : (c1521 a b) * TCGen.eval a b TCGen.A = (c1441 a b) := tc_cong a b (p25525 a b) (p25343 a b) rfl
theorem p25528 : (c1521 a b) = (c4928 a b) := tc_sym (p25521 a b)
theorem p25529 : (c1521 a b) * TCGen.eval a b TCGen.b = (c4929 a b) := tc_cong a b (p25528 a b) (p16833 a b) rfl
theorem p25531 : (c3347 a b) = (c4060 a b) := tc_sym (p25524 a b)
theorem p25532 : (c3347 a b) * TCGen.eval a b TCGen.A = (c3637 a b) := tc_cong a b (p25531 a b) (p13848 a b) rfl
theorem p25533 : (c3637 a b) * TCGen.eval a b TCGen.a = (c3347 a b) := tc_inv a b (p25532 a b)
theorem p25534 : (c204 a b) * TCGen.eval a b TCGen.b = (c2015 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p526 a b)) (p528 a b)) (p530 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p594 a b)) (p3576 a b)) (p3806 a b)) (p6357 a b)) rfl
theorem p25535 : (c2015 a b) * TCGen.eval a b TCGen.B = (c204 a b) := tc_inv a b (p25534 a b)
theorem p25536 : (c3384 a b) * TCGen.eval a b TCGen.a = (c6392 a b) := rfl
theorem p25537 : (c6392 a b) * TCGen.eval a b TCGen.A = (c3384 a b) := tc_inv a b (p25536 a b)
theorem p25538 : (c6392 a b) * TCGen.eval a b TCGen.a = (c6393 a b) := rfl
theorem p25539 : (c6393 a b) * TCGen.eval a b TCGen.A = (c6392 a b) := tc_inv a b (p25538 a b)
theorem p25540 : (c6393 a b) * TCGen.eval a b TCGen.b = (c6394 a b) := rfl
theorem p25541 : (c6394 a b) * TCGen.eval a b TCGen.B = (c6393 a b) := tc_inv a b (p25540 a b)
theorem p25542 : (c6394 a b) * TCGen.eval a b TCGen.a = (c6395 a b) := rfl
theorem p25543 : (c6395 a b) * TCGen.eval a b TCGen.A = (c6394 a b) := tc_inv a b (p25542 a b)
theorem p25544 : (c6395 a b) * TCGen.eval a b TCGen.a = (c1291 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p526 a b)) (p25432 a b)) (p10933 a b)) (p25536 a b)) (p25538 a b)) (p25540 a b)) (p25542 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p594 a b)) (p3576 a b)) (p3864 a b)) (p3862 a b)) rfl
theorem p25545 : (c1291 a b) * TCGen.eval a b TCGen.A = (c6395 a b) := tc_inv a b (p25544 a b)
theorem p25546 : (c203 a b) * TCGen.eval a b TCGen.A = (c6396 a b) := rfl
theorem p25547 : (c6396 a b) * TCGen.eval a b TCGen.a = (c203 a b) := tc_inv a b (p25546 a b)
theorem p25549 : (c3453 a b) * TCGen.eval a b TCGen.a = (c232 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p526 a b)) (p25432 a b)) (p3656 a b)) (p819 a b)) (p817 a b)) (p19607 a b)) (p9071 a b)) (p15957 a b)) (p3370 a b)) (p3204 a b)) (p19508 a b)) (p3623 a b)) (p10773 a b)) (p11147 a b)) (path_step a b (path_nil a b (c201 a b)) (p594 a b)) rfl
theorem p25550 : (c3453 a b) = (c1201 a b) := tc_col_i a b (p25549 a b) (p3576 a b) rfl
theorem p25551 : (c1201 a b) = (c3453 a b) := tc_sym (p25550 a b)
theorem p25552 : (c3453 a b) = (c1201 a b) := tc_sym (p25551 a b)
theorem p25553 : (c1201 a b) = (c3453 a b) := tc_sym (p25552 a b)
theorem p25554 : (c1292 a b) = (c3329 a b) := tc_col a b (p25553 a b) (p3864 a b) (p11148 a b)
theorem p25555 : (c3329 a b) = (c1292 a b) := tc_sym (p25554 a b)
theorem p25556 : (c1201 a b) = (c3453 a b) := tc_sym (p25552 a b)
theorem p25557 : (c1275 a b) = (c3454 a b) := tc_col a b (p25556 a b) (p3816 a b) (p11149 a b)
theorem p25558 : (c3454 a b) = (c1275 a b) := tc_sym (p25557 a b)
theorem p25559 : (c1292 a b) = (c3329 a b) := tc_sym (p25555 a b)
theorem p25560 : (c3367 a b) = (c1202 a b) := tc_col a b (p25559 a b) (p10893 a b) (p10774 a b)
theorem p25561 : (c1202 a b) = (c3367 a b) := tc_sym (p25560 a b)
theorem p25562 : (c3367 a b) = (c1202 a b) := tc_sym (p25561 a b)
theorem p25563 : (c1292 a b) = (c3329 a b) := tc_sym (p25555 a b)
theorem p25564 : (c1301 a b) = (c3330 a b) := tc_col a b (p25563 a b) (p3894 a b) (p10775 a b)
theorem p25565 : (c3330 a b) = (c1301 a b) := tc_sym (p25564 a b)
theorem p25566 : (c1292 a b) = (c3329 a b) := tc_sym (p25555 a b)
theorem p25567 : (c1291 a b) = (c3336 a b) := tc_col a b (p25566 a b) (p3862 a b) (p10789 a b)
theorem p25568 : (c3336 a b) = (c1291 a b) := tc_sym (p25567 a b)
theorem p25569 : (c1275 a b) = (c3454 a b) := tc_sym (p25558 a b)
theorem p25570 : (c3391 a b) = (c3455 a b) := tc_col a b (p25569 a b) (p10952 a b) (p11151 a b)
theorem p25571 : (c3455 a b) = (c3391 a b) := tc_sym (p25570 a b)
theorem p25572 : (c1202 a b) = (c3367 a b) := tc_sym (p25562 a b)
theorem p25573 : (c1202 a b) * TCGen.eval a b TCGen.a = (c1292 a b) := tc_cong a b (p25572 a b) (p10892 a b) rfl
theorem p25574 : (c1292 a b) * TCGen.eval a b TCGen.A = (c1202 a b) := tc_inv a b (p25573 a b)
theorem p25575 : (c1202 a b) = (c3367 a b) := tc_sym (p25562 a b)
theorem p25576 : (c1203 a b) = (c3366 a b) := tc_col a b (p25575 a b) (p3616 a b) (p10891 a b)
theorem p25577 : (c3366 a b) = (c1203 a b) := tc_sym (p25576 a b)
theorem p25578 : (c1301 a b) = (c3330 a b) := tc_sym (p25565 a b)
theorem p25579 : (c1300 a b) = (c3331 a b) := tc_col a b (p25578 a b) (p3892 a b) (p10777 a b)
theorem p25580 : (c3331 a b) = (c1300 a b) := tc_sym (p25579 a b)
theorem p25581 : (c1291 a b) = (c3336 a b) := tc_sym (p25568 a b)
theorem p25582 : (c1290 a b) = (c3337 a b) := tc_col a b (p25581 a b) (p3860 a b) (p10791 a b)
theorem p25583 : (c3337 a b) = (c1290 a b) := tc_sym (p25582 a b)
theorem p25584 : (c3391 a b) = (c3455 a b) := tc_sym (p25571 a b)
theorem p25585 : (c3391 a b) * TCGen.eval a b TCGen.a = (c3456 a b) := tc_cong a b (p25584 a b) (p11153 a b) rfl
theorem p25586 : (c3456 a b) * TCGen.eval a b TCGen.A = (c3391 a b) := tc_inv a b (p25585 a b)
theorem p25587 : (c1203 a b) = (c3366 a b) := tc_sym (p25577 a b)
theorem p25588 : (c5840 a b) = (c3365 a b) := tc_col a b (p25587 a b) (p23363 a b) (p10889 a b)
theorem p25589 : (c3365 a b) = (c5840 a b) := tc_sym (p25588 a b)
theorem p25590 : (c5840 a b) = (c3365 a b) := tc_sym (p25589 a b)
theorem p25591 : (c1300 a b) = (c3331 a b) := tc_sym (p25580 a b)
theorem p25592 : (c1300 a b) * TCGen.eval a b TCGen.a = (c3332 a b) := tc_cong a b (p25591 a b) (p10779 a b) rfl
theorem p25593 : (c3332 a b) * TCGen.eval a b TCGen.A = (c1300 a b) := tc_inv a b (p25592 a b)
theorem p25594 : (c1290 a b) = (c3337 a b) := tc_sym (p25583 a b)
theorem p25595 : (c1290 a b) * TCGen.eval a b TCGen.a = (c3338 a b) := tc_cong a b (p25594 a b) (p10793 a b) rfl
theorem p25596 : (c3338 a b) * TCGen.eval a b TCGen.A = (c1290 a b) := tc_inv a b (p25595 a b)
theorem p25597 : (c3365 a b) = (c5840 a b) := tc_sym (p25590 a b)
theorem p25598 : (c3365 a b) * TCGen.eval a b TCGen.a = (c1203 a b) := tc_cong a b (p25597 a b) (p23362 a b) rfl
theorem p25599 : (c1203 a b) * TCGen.eval a b TCGen.A = (c3365 a b) := tc_inv a b (p25598 a b)
theorem p25603 : (c3365 a b) = (c5840 a b) := tc_sym (p25590 a b)
theorem p25604 : (c3365 a b) * TCGen.eval a b TCGen.b = (c5921 a b) := tc_cong a b (p25603 a b) (p23729 a b) rfl
theorem p25605 : (c5921 a b) * TCGen.eval a b TCGen.B = (c3365 a b) := tc_inv a b (p25604 a b)
theorem p25606 : (c3365 a b) = (c5840 a b) := tc_sym (p25590 a b)
theorem p25607 : (c3365 a b) * TCGen.eval a b TCGen.B = (c2791 a b) := tc_cong a b (p25606 a b) (p23359 a b) rfl
theorem p25608 : (c2791 a b) * TCGen.eval a b TCGen.b = (c3365 a b) := tc_inv a b (p25607 a b)
theorem p25609 : (c6392 a b) * TCGen.eval a b TCGen.b = (c6397 a b) := rfl
theorem p25611 : (c6397 a b) * TCGen.eval a b TCGen.A = (c6398 a b) := rfl
theorem p25612 : (c6398 a b) * TCGen.eval a b TCGen.a = (c6397 a b) := tc_inv a b (p25611 a b)
theorem p25613 : (c6397 a b) * TCGen.eval a b TCGen.a = (c1315 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p526 a b)) (p25432 a b)) (p10933 a b)) (p25461 a b)) (p25460 a b)) (p25536 a b)) (p25609 a b)) (p25611 a b)) (p25612 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p526 a b)) (p3553 a b)) (p25483 a b)) (p11355 a b)) (p11354 a b)) (p25491 a b)) rfl
theorem p25614 : (c1315 a b) * TCGen.eval a b TCGen.A = (c6397 a b) := tc_inv a b (p25613 a b)
theorem p25615 : (c3383 a b) * TCGen.eval a b TCGen.a = (c6399 a b) := rfl
theorem p25617 : (c6399 a b) * TCGen.eval a b TCGen.a = (c6400 a b) := rfl
theorem p25618 : (c6400 a b) * TCGen.eval a b TCGen.A = (c6399 a b) := tc_inv a b (p25617 a b)
theorem p25619 : (c6400 a b) * TCGen.eval a b TCGen.b = (c6401 a b) := rfl
theorem p25620 : (c6401 a b) * TCGen.eval a b TCGen.B = (c6400 a b) := tc_inv a b (p25619 a b)
theorem p25621 : (c6401 a b) * TCGen.eval a b TCGen.b = (c6402 a b) := rfl
theorem p25622 : (c6402 a b) * TCGen.eval a b TCGen.B = (c6401 a b) := tc_inv a b (p25621 a b)
theorem p25623 : (c6402 a b) * TCGen.eval a b TCGen.a = (c3452 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p526 a b)) (p25432 a b)) (p10933 a b)) (p10931 a b)) (p25615 a b)) (p25617 a b)) (p25619 a b)) (p25621 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p594 a b)) (p3587 a b)) (p169 a b)) (p3548 a b)) (p1255 a b)) (p11136 a b)) (p11126 a b)) rfl
theorem p25624 : (c3452 a b) * TCGen.eval a b TCGen.A = (c6402 a b) := tc_inv a b (p25623 a b)
theorem p25625 : (c5592 a b) * TCGen.eval a b TCGen.a = (c6403 a b) := rfl
theorem p25626 : (c6403 a b) * TCGen.eval a b TCGen.A = (c5592 a b) := tc_inv a b (p25625 a b)
theorem p25627 : (c6403 a b) * TCGen.eval a b TCGen.B = (c6404 a b) := rfl
theorem p25628 : (c6404 a b) * TCGen.eval a b TCGen.b = (c6403 a b) := tc_inv a b (p25627 a b)
theorem p25629 : (c6404 a b) * TCGen.eval a b TCGen.A = (c6405 a b) := rfl
theorem p25630 : (c6405 a b) * TCGen.eval a b TCGen.a = (c6404 a b) := tc_inv a b (p25629 a b)
theorem p25631 : (c6405 a b) * TCGen.eval a b TCGen.a = (c6396 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p526 a b)) (p25432 a b)) (p3771 a b)) (p3769 a b)) (p3768 a b)) (p25467 a b)) (p21846 a b)) (p21844 a b)) (p21843 a b)) (p25625 a b)) (p25627 a b)) (p25629 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p526 a b)) (p528 a b)) (p25546 a b)) rfl
theorem p25632 : (c6404 a b) = (c6396 a b) := tc_col a b rfl (p25630 a b) (p25631 a b)
theorem p25633 : (c6396 a b) = (c6404 a b) := tc_sym (p25632 a b)
theorem p25634 : (c6404 a b) = (c6396 a b) := tc_sym (p25633 a b)
theorem p25635 : (c6396 a b) = (c6404 a b) := tc_sym (p25634 a b)
theorem p25636 : (c6396 a b) * TCGen.eval a b TCGen.A = (c6405 a b) := tc_cong a b (p25635 a b) (p25629 a b) rfl
theorem p25637 : (c6405 a b) * TCGen.eval a b TCGen.a = (c6396 a b) := tc_inv a b (p25636 a b)
theorem p25638 : (c6396 a b) = (c6404 a b) := tc_sym (p25634 a b)
theorem p25639 : (c6396 a b) * TCGen.eval a b TCGen.b = (c6403 a b) := tc_cong a b (p25638 a b) (p25628 a b) rfl
theorem p25640 : (c6403 a b) * TCGen.eval a b TCGen.B = (c6396 a b) := tc_inv a b (p25639 a b)
theorem p25641 : (c3376 a b) * TCGen.eval a b TCGen.a = (c6406 a b) := rfl
theorem p25642 : (c6406 a b) * TCGen.eval a b TCGen.A = (c3376 a b) := tc_inv a b (p25641 a b)
theorem p25643 : (c6406 a b) * TCGen.eval a b TCGen.a = (c6407 a b) := rfl
theorem p25645 : (c6407 a b) * TCGen.eval a b TCGen.B = (c6408 a b) := rfl
theorem p25647 : (c6408 a b) * TCGen.eval a b TCGen.B = (c6402 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p526 a b)) (p25432 a b)) (p3771 a b)) (p10915 a b)) (p25641 a b)) (p25643 a b)) (p25645 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p525 a b)) (p167 a b)) (p169 a b)) (p3548 a b)) (p3779 a b)) (p10900 a b)) (p11126 a b)) (p25624 a b)) rfl
theorem p25648 : (c6402 a b) * TCGen.eval a b TCGen.b = (c6408 a b) := tc_inv a b (p25647 a b)
theorem p25649 : (c6403 a b) * TCGen.eval a b TCGen.a = (c6409 a b) := rfl
theorem p25650 : (c6409 a b) * TCGen.eval a b TCGen.A = (c6403 a b) := tc_inv a b (p25649 a b)
theorem p25651 : (c6409 a b) * TCGen.eval a b TCGen.b = (c6410 a b) := rfl
theorem p25652 : (c6410 a b) * TCGen.eval a b TCGen.B = (c6409 a b) := tc_inv a b (p25651 a b)
theorem p25653 : (c6410 a b) * TCGen.eval a b TCGen.A = (c6411 a b) := rfl
theorem p25654 : (c6411 a b) * TCGen.eval a b TCGen.a = (c6410 a b) := tc_inv a b (p25653 a b)
theorem p25655 : (c6411 a b) * TCGen.eval a b TCGen.b = (c6412 a b) := rfl
theorem p25656 : (c6412 a b) * TCGen.eval a b TCGen.B = (c6411 a b) := tc_inv a b (p25655 a b)
theorem p25657 : (c6412 a b) * TCGen.eval a b TCGen.a = (c6413 a b) := rfl
theorem p25659 : (c6413 a b) * TCGen.eval a b TCGen.b = (c6414 a b) := rfl
theorem p25661 : (c6414 a b) * TCGen.eval a b TCGen.A = (c4602 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p526 a b)) (p528 a b)) (p25546 a b)) (p25639 a b)) (p25649 a b)) (p25651 a b)) (p25653 a b)) (p25655 a b)) (p25657 a b)) (p25659 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p594 a b)) (p3614 a b)) (p3622 a b)) (p19509 a b)) (p15733 a b)) rfl
theorem p25662 : (c4602 a b) * TCGen.eval a b TCGen.a = (c6414 a b) := tc_inv a b (p25661 a b)
theorem p25663 : (c6396 a b) * TCGen.eval a b TCGen.B = (c6415 a b) := rfl
theorem p25664 : (c6415 a b) * TCGen.eval a b TCGen.b = (c6396 a b) := tc_inv a b (p25663 a b)
theorem p25665 : (c6415 a b) * TCGen.eval a b TCGen.a = (c6416 a b) := rfl
theorem p25666 : (c6416 a b) * TCGen.eval a b TCGen.A = (c6415 a b) := tc_inv a b (p25665 a b)
theorem p25667 : (c6416 a b) * TCGen.eval a b TCGen.b = (c6417 a b) := rfl
theorem p25668 : (c6417 a b) * TCGen.eval a b TCGen.B = (c6416 a b) := tc_inv a b (p25667 a b)
theorem p25669 : (c6417 a b) * TCGen.eval a b TCGen.A = (c6418 a b) := rfl
theorem p25670 : (c6418 a b) * TCGen.eval a b TCGen.a = (c6417 a b) := tc_inv a b (p25669 a b)
theorem p25671 : (c6418 a b) * TCGen.eval a b TCGen.B = (c6419 a b) := rfl
theorem p25672 : (c6419 a b) * TCGen.eval a b TCGen.b = (c6418 a b) := tc_inv a b (p25671 a b)
theorem p25673 : (c6419 a b) * TCGen.eval a b TCGen.a = (c6420 a b) := rfl
theorem p25674 : (c6420 a b) * TCGen.eval a b TCGen.A = (c6419 a b) := tc_inv a b (p25673 a b)
theorem p25675 : (c6420 a b) * TCGen.eval a b TCGen.b = (c3658 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p526 a b)) (p528 a b)) (p25546 a b)) (p25663 a b)) (p25665 a b)) (p25667 a b)) (p25669 a b)) (p25671 a b)) (p25673 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p525 a b)) (p44 a b)) (p3557 a b)) (p3676 a b)) (p4172 a b)) (p12156 a b)) rfl
theorem p25676 : (c3658 a b) * TCGen.eval a b TCGen.B = (c6420 a b) := tc_inv a b (p25675 a b)
theorem p25677 : (c205 a b) * TCGen.eval a b TCGen.B = (c6421 a b) := rfl
theorem p25678 : (c6421 a b) * TCGen.eval a b TCGen.b = (c205 a b) := tc_inv a b (p25677 a b)
theorem p25679 : (c6421 a b) * TCGen.eval a b TCGen.B = (c6422 a b) := rfl
theorem p25681 : (c6422 a b) * TCGen.eval a b TCGen.a = (c6423 a b) := rfl
theorem p25683 : (c6423 a b) * TCGen.eval a b TCGen.B = (c1274 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p526 a b)) (p3553 a b)) (p11653 a b)) (p3749 a b)) (p530 a b)) (p532 a b)) (p25677 a b)) (p25679 a b)) (p25681 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c201 a b)) (p525 a b)) (p167 a b)) (p3586 a b)) (p3576 a b)) (p3816 a b)) (p3814 a b)) rfl
theorem p25685 : (c204 a b) * TCGen.eval a b TCGen.a = (c6424 a b) := rfl
theorem p25686 : (c6424 a b) * TCGen.eval a b TCGen.A = (c204 a b) := tc_inv a b (p25685 a b)
theorem p25688 : (c4619 a b) * TCGen.eval a b TCGen.a = (c1279 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p25432 a b)) (p3656 a b)) (p819 a b)) (p817 a b)) (p19607 a b)) (p3079 a b)) (p3081 a b)) (p15977 a b)) (p15979 a b)) (path_step a b (path_step a b (path_nil a b (c202 a b)) (p3553 a b)) (p25483 a b)) rfl
theorem p25689 : (c4619 a b) = (c1259 a b) := tc_col_i a b (p25688 a b) (p11355 a b) rfl
theorem p25690 : (c1259 a b) = (c4619 a b) := tc_sym (p25689 a b)
theorem p25691 : (c4619 a b) = (c1259 a b) := tc_sym (p25690 a b)
theorem p25692 : (c1259 a b) = (c4619 a b) := tc_sym (p25691 a b)
theorem p25693 : (c3346 a b) = (c4620 a b) := tc_col a b (p25692 a b) (p10813 a b) (p15981 a b)
theorem p25694 : (c4620 a b) = (c3346 a b) := tc_sym (p25693 a b)
theorem p25695 : (c1259 a b) = (c4619 a b) := tc_sym (p25691 a b)
theorem p25696 : (c3607 a b) = (c4618 a b) := tc_col a b (p25695 a b) (p11729 a b) (p15980 a b)
theorem p25697 : (c4618 a b) = (c3607 a b) := tc_sym (p25696 a b)
theorem p25698 : (c3346 a b) = (c4620 a b) := tc_sym (p25694 a b)
theorem p25699 : (c3533 a b) = (c4621 a b) := tc_col a b (p25698 a b) (p11443 a b) (p15983 a b)
theorem p25700 : (c4621 a b) = (c3533 a b) := tc_sym (p25699 a b)
theorem p25701 : (c3607 a b) = (c4618 a b) := tc_sym (p25697 a b)
theorem p25702 : (c5671 a b) = (c1017 a b) := tc_col a b (p25701 a b) (p22090 a b) (p15978 a b)
theorem p25703 : (c1017 a b) = (c5671 a b) := tc_sym (p25702 a b)
theorem p25704 : (c5671 a b) = (c1017 a b) := tc_sym (p25703 a b)
theorem p25705 : (c3607 a b) = (c4618 a b) := tc_sym (p25697 a b)
theorem p25706 : (c3632 a b) = (c4624 a b) := tc_col a b (p25705 a b) (p11787 a b) (p15991 a b)
theorem p25707 : (c4624 a b) = (c3632 a b) := tc_sym (p25706 a b)
theorem p25708 : (c3533 a b) = (c4621 a b) := tc_sym (p25700 a b)
theorem p25709 : (c3637 a b) = (c4622 a b) := tc_col a b (p25708 a b) (p11799 a b) (p15985 a b)
theorem p25710 : (c4622 a b) = (c3637 a b) := tc_sym (p25709 a b)
theorem p25711 : (c1017 a b) = (c5671 a b) := tc_sym (p25704 a b)
theorem p25712 : (c1017 a b) * TCGen.eval a b TCGen.a = (c3607 a b) := tc_cong a b (p25711 a b) (p22089 a b) rfl
theorem p25713 : (c3607 a b) * TCGen.eval a b TCGen.A = (c1017 a b) := tc_inv a b (p25712 a b)
theorem p25714 : (c1017 a b) = (c5671 a b) := tc_sym (p25704 a b)
theorem p25715 : (c939 a b) = (c5670 a b) := tc_col a b (p25714 a b) (p3029 a b) (p22088 a b)
theorem p25716 : (c5670 a b) = (c939 a b) := tc_sym (p25715 a b)
theorem p25717 : (c3632 a b) = (c4624 a b) := tc_sym (p25707 a b)
theorem p25718 : (c3632 a b) * TCGen.eval a b TCGen.A = (c5260 a b) := tc_cong a b (p25717 a b) (p19751 a b) rfl
theorem p25719 : (c5260 a b) * TCGen.eval a b TCGen.a = (c3632 a b) := tc_inv a b (p25718 a b)
theorem p25720 : (c3632 a b) = (c4624 a b) := tc_sym (p25707 a b)
theorem p25721 : (c3633 a b) = (c4625 a b) := tc_col a b (p25720 a b) (p11789 a b) (p15993 a b)
theorem p25722 : (c4625 a b) = (c3633 a b) := tc_sym (p25721 a b)
theorem p25723 : (c3637 a b) = (c4622 a b) := tc_sym (p25710 a b)
theorem p25724 : (c3637 a b) * TCGen.eval a b TCGen.b = (c4623 a b) := tc_cong a b (p25723 a b) (p15987 a b) rfl
theorem p25725 : (c4623 a b) * TCGen.eval a b TCGen.B = (c3637 a b) := tc_inv a b (p25724 a b)
theorem p25726 : (c939 a b) = (c5670 a b) := tc_sym (p25716 a b)
theorem p25727 : (c940 a b) = (c5669 a b) := tc_col a b (p25726 a b) (p2807 a b) (p22086 a b)
theorem p25728 : (c5669 a b) = (c940 a b) := tc_sym (p25727 a b)
theorem p25729 : (c3633 a b) = (c4625 a b) := tc_sym (p25722 a b)
theorem p25730 : (c3634 a b) = (c4626 a b) := tc_col a b (p25729 a b) (p11791 a b) (p15995 a b)
theorem p25731 : (c4626 a b) = (c3634 a b) := tc_sym (p25730 a b)
theorem p25732 : (c940 a b) = (c5669 a b) := tc_sym (p25728 a b)
theorem p25733 : (c1249 a b) = (c5668 a b) := tc_col a b (p25732 a b) (p19267 a b) (p22084 a b)
theorem p25734 : (c5668 a b) = (c1249 a b) := tc_sym (p25733 a b)
theorem p25735 : (c3634 a b) = (c4626 a b) := tc_sym (p25731 a b)
theorem p25736 : (c3634 a b) * TCGen.eval a b TCGen.a = (c4627 a b) := tc_cong a b (p25735 a b) (p15997 a b) rfl
theorem p25738 : (c1249 a b) = (c5668 a b) := tc_sym (p25734 a b)
theorem p25739 : (c4195 a b) = (c5667 a b) := tc_col a b (p25738 a b) (p19263 a b) (p22082 a b)
theorem p25740 : (c5667 a b) = (c4195 a b) := tc_sym (p25739 a b)
theorem p25741 : (c4195 a b) = (c5667 a b) := tc_sym (p25740 a b)
theorem p25742 : (c4195 a b) * TCGen.eval a b TCGen.b = (c2691 a b) := tc_cong a b (p25741 a b) (p22080 a b) rfl
theorem p25744 : (c1447 a b) * TCGen.eval a b TCGen.a = (c6425 a b) := rfl
theorem p25745 : (c6425 a b) * TCGen.eval a b TCGen.A = (c1447 a b) := tc_inv a b (p25744 a b)
theorem p25746 : (c6425 a b) * TCGen.eval a b TCGen.B = (c6405 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p25432 a b)) (p3656 a b)) (p3658 a b)) (p3963 a b)) (p25477 a b)) (p2469 a b)) (p4336 a b)) (p25744 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p528 a b)) (p25546 a b)) (p25636 a b)) rfl
theorem p25747 : (c6405 a b) * TCGen.eval a b TCGen.b = (c6425 a b) := tc_inv a b (p25746 a b)
theorem p25748 : (c3383 a b) * TCGen.eval a b TCGen.b = (c1263 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p25432 a b)) (p10933 a b)) (p25461 a b)) (p25460 a b)) (p10931 a b)) (p10929 a b)) (p10928 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p25432 a b)) (p3771 a b)) (p3769 a b)) (p3768 a b)) rfl
theorem p25749 : (c3383 a b) = (c3376 a b) := tc_col_i a b (p25748 a b) (p10915 a b) rfl
theorem p25750 : (c3376 a b) = (c3383 a b) := tc_sym (p25749 a b)
theorem p25751 : (c3383 a b) = (c3376 a b) := tc_sym (p25750 a b)
theorem p25752 : (c3376 a b) = (c3383 a b) := tc_sym (p25751 a b)
theorem p25753 : (c6406 a b) = (c6399 a b) := tc_col a b (p25752 a b) (p25641 a b) (p25615 a b)
theorem p25754 : (c6399 a b) = (c6406 a b) := tc_sym (p25753 a b)
theorem p25755 : (c6406 a b) = (c6399 a b) := tc_sym (p25754 a b)
theorem p25756 : (c3376 a b) = (c3383 a b) := tc_sym (p25751 a b)
theorem p25757 : (c3375 a b) = (c3382 a b) := tc_col a b (p25756 a b) (p10913 a b) (p10929 a b)
theorem p25758 : (c3382 a b) = (c3375 a b) := tc_sym (p25757 a b)
theorem p25759 : (c3376 a b) = (c3383 a b) := tc_sym (p25751 a b)
theorem p25760 : (c3376 a b) * TCGen.eval a b TCGen.B = (c3384 a b) := tc_cong a b (p25759 a b) (p10930 a b) rfl
theorem p25761 : (c3384 a b) * TCGen.eval a b TCGen.b = (c3376 a b) := tc_inv a b (p25760 a b)
theorem p25762 : (c6399 a b) = (c6406 a b) := tc_sym (p25755 a b)
theorem p25763 : (c6400 a b) = (c6407 a b) := tc_col a b (p25762 a b) (p25617 a b) (p25643 a b)
theorem p25764 : (c6407 a b) = (c6400 a b) := tc_sym (p25763 a b)
theorem p25765 : (c6399 a b) = (c6406 a b) := tc_sym (p25755 a b)
theorem p25766 : (c6399 a b) * TCGen.eval a b TCGen.A = (c3376 a b) := tc_cong a b (p25765 a b) (p25642 a b) rfl
theorem p25767 : (c3376 a b) * TCGen.eval a b TCGen.a = (c6399 a b) := tc_inv a b (p25766 a b)
theorem p25768 : (c3375 a b) = (c3382 a b) := tc_sym (p25758 a b)
theorem p25769 : (c3374 a b) = (c3381 a b) := tc_col a b (p25768 a b) (p10911 a b) (p10927 a b)
theorem p25770 : (c3381 a b) = (c3374 a b) := tc_sym (p25769 a b)
theorem p25771 : (c6400 a b) = (c6407 a b) := tc_sym (p25764 a b)
theorem p25772 : (c6400 a b) * TCGen.eval a b TCGen.B = (c6408 a b) := tc_cong a b (p25771 a b) (p25645 a b) rfl
theorem p25773 : (c6408 a b) * TCGen.eval a b TCGen.b = (c6400 a b) := tc_inv a b (p25772 a b)
theorem p25774 : (c3374 a b) = (c3381 a b) := tc_sym (p25770 a b)
theorem p25775 : (c3374 a b) * TCGen.eval a b TCGen.b = (c3380 a b) := tc_cong a b (p25774 a b) (p10925 a b) rfl
theorem p25776 : (c3380 a b) * TCGen.eval a b TCGen.B = (c3374 a b) := tc_inv a b (p25775 a b)
theorem p25777 : (c6399 a b) * TCGen.eval a b TCGen.b = (c6426 a b) := rfl
theorem p25779 : (c6426 a b) * TCGen.eval a b TCGen.b = (c6427 a b) := rfl
theorem p25780 : (c6427 a b) * TCGen.eval a b TCGen.B = (c6426 a b) := tc_inv a b (p25779 a b)
theorem p25781 : (c6427 a b) * TCGen.eval a b TCGen.a = (c6428 a b) := rfl
theorem p25782 : (c6428 a b) * TCGen.eval a b TCGen.A = (c6427 a b) := tc_inv a b (p25781 a b)
theorem p25783 : (c6428 a b) * TCGen.eval a b TCGen.b = (c6429 a b) := rfl
theorem p25784 : (c6429 a b) * TCGen.eval a b TCGen.B = (c6428 a b) := tc_inv a b (p25783 a b)
theorem p25785 : (c6429 a b) * TCGen.eval a b TCGen.b = (c3955 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p25432 a b)) (p10933 a b)) (p25761 a b)) (p25767 a b)) (p25777 a b)) (p25779 a b)) (p25781 a b)) (p25783 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p3553 a b)) (p11653 a b)) (p13059 a b)) rfl
theorem p25786 : (c3955 a b) * TCGen.eval a b TCGen.B = (c6429 a b) := tc_inv a b (p25785 a b)
theorem p25787 : (c6399 a b) * TCGen.eval a b TCGen.B = (c6430 a b) := rfl
theorem p25789 : (c6430 a b) * TCGen.eval a b TCGen.B = (c6431 a b) := rfl
theorem p25790 : (c6431 a b) * TCGen.eval a b TCGen.b = (c6430 a b) := tc_inv a b (p25789 a b)
theorem p25791 : (c6431 a b) * TCGen.eval a b TCGen.a = (c6432 a b) := rfl
theorem p25792 : (c6432 a b) * TCGen.eval a b TCGen.A = (c6431 a b) := tc_inv a b (p25791 a b)
theorem p25793 : (c6432 a b) * TCGen.eval a b TCGen.B = (c3954 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p25432 a b)) (p3771 a b)) (p10915 a b)) (p25767 a b)) (p25787 a b)) (p25789 a b)) (p25791 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p528 a b)) (p3748 a b)) (p13059 a b)) (p13057 a b)) rfl
theorem p25794 : (c3954 a b) * TCGen.eval a b TCGen.b = (c6432 a b) := tc_inv a b (p25793 a b)
theorem p25795 : (c3439 a b) * TCGen.eval a b TCGen.a = (c6433 a b) := rfl
theorem p25796 : (c6433 a b) * TCGen.eval a b TCGen.A = (c3439 a b) := tc_inv a b (p25795 a b)
theorem p25797 : (c6433 a b) * TCGen.eval a b TCGen.a = (c6434 a b) := rfl
theorem p25798 : (c6434 a b) * TCGen.eval a b TCGen.A = (c6433 a b) := tc_inv a b (p25797 a b)
theorem p25799 : (c6434 a b) * TCGen.eval a b TCGen.B = (c6435 a b) := rfl
theorem p25800 : (c6435 a b) * TCGen.eval a b TCGen.b = (c6434 a b) := tc_inv a b (p25799 a b)
theorem p25801 : (c6435 a b) * TCGen.eval a b TCGen.a = (c6405 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p25432 a b)) (p3656 a b)) (p820 a b)) (p594 a b)) (p3614 a b)) (p25573 a b)) (p3863 a b)) (p3806 a b)) (p11093 a b)) (p25795 a b)) (p25797 a b)) (p25799 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p528 a b)) (p25546 a b)) (p25636 a b)) rfl
theorem p25802 : (c6405 a b) * TCGen.eval a b TCGen.A = (c6435 a b) := tc_inv a b (p25801 a b)
theorem p25803 : (c4654 a b) * TCGen.eval a b TCGen.a = (c1263 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p25432 a b)) (p3656 a b)) (p819 a b)) (p15960 a b)) (p15961 a b)) (p817 a b)) (p19613 a b)) (p9310 a b)) (p9311 a b)) (p18454 a b)) (p16075 a b)) (p16077 a b)) (p16078 a b)) (path_step a b (path_step a b (path_nil a b (c202 a b)) (p25432 a b)) (p3771 a b)) rfl
theorem p25804 : (c4654 a b) = (c1262 a b) := tc_col_i a b (p25803 a b) (p3769 a b) rfl
theorem p25805 : (c1262 a b) = (c4654 a b) := tc_sym (p25804 a b)
theorem p25806 : (c4654 a b) = (c1262 a b) := tc_sym (p25805 a b)
theorem p25807 : (c1262 a b) = (c4654 a b) := tc_sym (p25806 a b)
theorem p25808 : (c1261 a b) = (c4655 a b) := tc_col a b (p25807 a b) (p3767 a b) (p16077 a b)
theorem p25809 : (c4655 a b) = (c1261 a b) := tc_sym (p25808 a b)
theorem p25810 : (c1262 a b) = (c4654 a b) := tc_sym (p25806 a b)
theorem p25811 : (c5937 a b) = (c4653 a b) := tc_col a b (p25810 a b) (p23848 a b) (p16076 a b)
theorem p25812 : (c4653 a b) = (c5937 a b) := tc_sym (p25811 a b)
theorem p25813 : (c5937 a b) = (c4653 a b) := tc_sym (p25812 a b)
theorem p25814 : (c1261 a b) = (c4655 a b) := tc_sym (p25809 a b)
theorem p25815 : (c3056 a b) = (c4656 a b) := tc_col a b (p25814 a b) (p10010 a b) (p16079 a b)
theorem p25816 : (c4656 a b) = (c3056 a b) := tc_sym (p25815 a b)
theorem p25817 : (c4653 a b) = (c5937 a b) := tc_sym (p25813 a b)
theorem p25818 : (c2828 a b) = (c5936 a b) := tc_col a b (p25817 a b) (p18455 a b) (p23846 a b)
theorem p25819 : (c5936 a b) = (c2828 a b) := tc_sym (p25818 a b)
theorem p25820 : (c4653 a b) = (c5937 a b) := tc_sym (p25813 a b)
theorem p25821 : (c4653 a b) * TCGen.eval a b TCGen.b = (c1262 a b) := tc_cong a b (p25820 a b) (p23847 a b) rfl
theorem p25822 : (c1262 a b) * TCGen.eval a b TCGen.B = (c4653 a b) := tc_inv a b (p25821 a b)
theorem p25823 : (c3056 a b) = (c4656 a b) := tc_sym (p25816 a b)
theorem p25824 : (c6278 a b) = (c4657 a b) := tc_col a b (p25823 a b) (p24879 a b) (p16081 a b)
theorem p25825 : (c4657 a b) = (c6278 a b) := tc_sym (p25824 a b)
theorem p25826 : (c6278 a b) = (c4657 a b) := tc_sym (p25825 a b)
theorem p25827 : (c2828 a b) = (c5936 a b) := tc_sym (p25819 a b)
theorem p25828 : (c899 a b) = (c5935 a b) := tc_col a b (p25827 a b) (p18538 a b) (p23844 a b)
theorem p25829 : (c5935 a b) = (c899 a b) := tc_sym (p25828 a b)
theorem p25830 : (c4657 a b) = (c6278 a b) := tc_sym (p25826 a b)
theorem p25831 : (c4657 a b) * TCGen.eval a b TCGen.a = (c6303 a b) := tc_cong a b (p25830 a b) (p24997 a b) rfl
theorem p25832 : (c6303 a b) * TCGen.eval a b TCGen.A = (c4657 a b) := tc_inv a b (p25831 a b)
theorem p25833 : (c4657 a b) = (c6278 a b) := tc_sym (p25826 a b)
theorem p25834 : (c4657 a b) * TCGen.eval a b TCGen.A = (c3056 a b) := tc_cong a b (p25833 a b) (p24880 a b) rfl
theorem p25835 : (c3056 a b) * TCGen.eval a b TCGen.a = (c4657 a b) := tc_inv a b (p25834 a b)
theorem p25836 : (c899 a b) = (c5935 a b) := tc_sym (p25829 a b)
theorem p25837 : (c750 a b) = (c5934 a b) := tc_col a b (p25836 a b) (p2617 a b) (p23842 a b)
theorem p25838 : (c5934 a b) = (c750 a b) := tc_sym (p25837 a b)
theorem p25839 : (c750 a b) = (c5934 a b) := tc_sym (p25838 a b)
theorem p25840 : (c749 a b) = (c5933 a b) := tc_col a b (p25839 a b) (p4557 a b) (p23840 a b)
theorem p25841 : (c5933 a b) = (c749 a b) := tc_sym (p25840 a b)
theorem p25842 : (c749 a b) = (c5933 a b) := tc_sym (p25841 a b)
theorem p25843 : (c5225 a b) = (c5932 a b) := tc_col a b (p25842 a b) (p18887 a b) (p23838 a b)
theorem p25844 : (c5932 a b) = (c5225 a b) := tc_sym (p25843 a b)
theorem p25845 : (c5225 a b) = (c5932 a b) := tc_sym (p25844 a b)
theorem p25846 : (c5225 a b) * TCGen.eval a b TCGen.A = (c5965 a b) := tc_cong a b (p25845 a b) (p23925 a b) rfl
theorem p25848 : (c5225 a b) = (c5932 a b) := tc_sym (p25844 a b)
theorem p25849 : (c5225 a b) * TCGen.eval a b TCGen.b = (c2660 a b) := tc_cong a b (p25848 a b) (p23836 a b) rfl
theorem p25851 : (c5225 a b) = (c5932 a b) := tc_sym (p25844 a b)
theorem p25852 : (c5225 a b) * TCGen.eval a b TCGen.B = (c5983 a b) := tc_cong a b (p25851 a b) (p23967 a b) rfl
theorem p25854 : (c3845 a b) * TCGen.eval a b TCGen.b = (c6436 a b) := rfl
theorem p25855 : (c6436 a b) * TCGen.eval a b TCGen.B = (c3845 a b) := tc_inv a b (p25854 a b)
theorem p25856 : (c6436 a b) * TCGen.eval a b TCGen.a = (c3955 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p25432 a b)) (p3656 a b)) (p819 a b)) (p3962 a b)) (p4304 a b)) (p15969 a b)) (p1454 a b)) (p1422 a b)) (p1439 a b)) (p15901 a b)) (p12690 a b)) (p25854 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p3553 a b)) (p11653 a b)) (p13059 a b)) rfl
theorem p25857 : (c3955 a b) * TCGen.eval a b TCGen.A = (c6436 a b) := tc_inv a b (p25856 a b)
theorem p25858 : (c3520 a b) * TCGen.eval a b TCGen.a = (c6437 a b) := rfl
theorem p25859 : (c6437 a b) * TCGen.eval a b TCGen.A = (c3520 a b) := tc_inv a b (p25858 a b)
theorem p25860 : (c6437 a b) * TCGen.eval a b TCGen.B = (c6438 a b) := rfl
theorem p25861 : (c6438 a b) * TCGen.eval a b TCGen.b = (c6437 a b) := tc_inv a b (p25860 a b)
theorem p25862 : (c6438 a b) * TCGen.eval a b TCGen.A = (c6439 a b) := rfl
theorem p25863 : (c6439 a b) * TCGen.eval a b TCGen.a = (c6438 a b) := tc_inv a b (p25862 a b)
theorem p25864 : (c6439 a b) * TCGen.eval a b TCGen.a = (c3617 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p25432 a b)) (p3656 a b)) (p3658 a b)) (p3645 a b)) (p3644 a b)) (p3963 a b)) (p11410 a b)) (p11408 a b)) (p11407 a b)) (p25858 a b)) (p25860 a b)) (p25862 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p25432 a b)) (p10933 a b)) (p25461 a b)) rfl
theorem p25865 : (c6438 a b) = (c3617 a b) := tc_col a b rfl (p25863 a b) (p25864 a b)
theorem p25866 : (c3617 a b) = (c6438 a b) := tc_sym (p25865 a b)
theorem p25867 : (c6438 a b) = (c3617 a b) := tc_sym (p25866 a b)
theorem p25868 : (c3617 a b) = (c6438 a b) := tc_sym (p25867 a b)
theorem p25869 : (c3617 a b) * TCGen.eval a b TCGen.A = (c6439 a b) := tc_cong a b (p25868 a b) (p25862 a b) rfl
theorem p25870 : (c6439 a b) * TCGen.eval a b TCGen.a = (c3617 a b) := tc_inv a b (p25869 a b)
theorem p25871 : (c3617 a b) = (c6438 a b) := tc_sym (p25867 a b)
theorem p25872 : (c3618 a b) = (c6437 a b) := tc_col a b (p25871 a b) (p11753 a b) (p25861 a b)
theorem p25873 : (c6437 a b) = (c3618 a b) := tc_sym (p25872 a b)
theorem p25874 : (c3618 a b) = (c6437 a b) := tc_sym (p25873 a b)
theorem p25875 : (c3618 a b) * TCGen.eval a b TCGen.A = (c3520 a b) := tc_cong a b (p25874 a b) (p25859 a b) rfl
theorem p25876 : (c3520 a b) * TCGen.eval a b TCGen.a = (c3618 a b) := tc_inv a b (p25875 a b)
theorem p25877 : (c3858 a b) * TCGen.eval a b TCGen.B = (c6436 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p25432 a b)) (p3656 a b)) (p3658 a b)) (p4218 a b)) (p4304 a b)) (p15969 a b)) (p8363 a b)) (p12732 a b)) (p1439 a b)) (p15901 a b)) (p12775 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p528 a b)) (p3748 a b)) (p13059 a b)) (p25857 a b)) rfl
theorem p25878 : (c6436 a b) * TCGen.eval a b TCGen.b = (c3858 a b) := tc_inv a b (p25877 a b)
theorem p25879 : (c6392 a b) * TCGen.eval a b TCGen.B = (c6440 a b) := rfl
theorem p25881 : (c6440 a b) * TCGen.eval a b TCGen.a = (c6441 a b) := rfl
theorem p25883 : (c6441 a b) * TCGen.eval a b TCGen.b = (c6442 a b) := rfl
theorem p25885 : (c6442 a b) * TCGen.eval a b TCGen.a = (c6443 a b) := rfl
theorem p25887 : (c6443 a b) * TCGen.eval a b TCGen.B = (c6444 a b) := rfl
theorem p25889 : (c6444 a b) * TCGen.eval a b TCGen.a = (c6445 a b) := rfl
theorem p25891 : (c6445 a b) * TCGen.eval a b TCGen.b = (c6446 a b) := rfl
theorem p25892 : (c6446 a b) * TCGen.eval a b TCGen.B = (c6445 a b) := tc_inv a b (p25891 a b)
theorem p25893 : (c6446 a b) * TCGen.eval a b TCGen.a = (c6447 a b) := rfl
theorem p25894 : (c6447 a b) * TCGen.eval a b TCGen.A = (c6446 a b) := tc_inv a b (p25893 a b)
theorem p25895 : (c6447 a b) * TCGen.eval a b TCGen.B = (c6448 a b) := rfl
theorem p25896 : (c6448 a b) * TCGen.eval a b TCGen.b = (c6447 a b) := tc_inv a b (p25895 a b)
theorem p25897 : (c6448 a b) * TCGen.eval a b TCGen.a = (c6415 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p25432 a b)) (p10933 a b)) (p25536 a b)) (p25879 a b)) (p25881 a b)) (p25883 a b)) (p25885 a b)) (p25887 a b)) (p25889 a b)) (p25891 a b)) (p25893 a b)) (p25895 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p528 a b)) (p25546 a b)) (p25663 a b)) rfl
theorem p25898 : (c6415 a b) * TCGen.eval a b TCGen.A = (c6448 a b) := tc_inv a b (p25897 a b)
theorem p25899 : (c5088 a b) * TCGen.eval a b TCGen.a = (c6449 a b) := rfl
theorem p25901 : (c6449 a b) * TCGen.eval a b TCGen.b = (c6450 a b) := rfl
theorem p25903 : (c6450 a b) * TCGen.eval a b TCGen.A = (c6451 a b) := rfl
theorem p25904 : (c6451 a b) * TCGen.eval a b TCGen.a = (c6450 a b) := tc_inv a b (p25903 a b)
theorem p25905 : (c6451 a b) * TCGen.eval a b TCGen.B = (c6452 a b) := rfl
theorem p25906 : (c6452 a b) * TCGen.eval a b TCGen.b = (c6451 a b) := tc_inv a b (p25905 a b)
theorem p25907 : (c6452 a b) * TCGen.eval a b TCGen.a = (c6453 a b) := rfl
theorem p25908 : (c6453 a b) * TCGen.eval a b TCGen.A = (c6452 a b) := tc_inv a b (p25907 a b)
theorem p25909 : (c6453 a b) * TCGen.eval a b TCGen.b = (c6454 a b) := rfl
theorem p25910 : (c6454 a b) * TCGen.eval a b TCGen.B = (c6453 a b) := tc_inv a b (p25909 a b)
theorem p25911 : (c6454 a b) * TCGen.eval a b TCGen.A = (c6455 a b) := rfl
theorem p25912 : (c6455 a b) * TCGen.eval a b TCGen.a = (c6454 a b) := tc_inv a b (p25911 a b)
theorem p25913 : (c6455 a b) * TCGen.eval a b TCGen.B = (c6456 a b) := rfl
theorem p25914 : (c6456 a b) * TCGen.eval a b TCGen.b = (c6455 a b) := tc_inv a b (p25913 a b)
theorem p25915 : (c6456 a b) * TCGen.eval a b TCGen.a = (c205 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p25432 a b)) (p10933 a b)) (p25461 a b)) (p25463 a b)) (p25899 a b)) (p25901 a b)) (p25903 a b)) (p25905 a b)) (p25907 a b)) (p25909 a b)) (p25911 a b)) (p25913 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p528 a b)) (p530 a b)) (p532 a b)) rfl
theorem p25916 : (c205 a b) * TCGen.eval a b TCGen.A = (c6456 a b) := tc_inv a b (p25915 a b)
theorem p25917 : (c6403 a b) * TCGen.eval a b TCGen.b = (c6457 a b) := rfl
theorem p25919 : (c6457 a b) * TCGen.eval a b TCGen.b = (c6415 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p25432 a b)) (p10933 a b)) (p25761 a b)) (p10914 a b)) (p25467 a b)) (p24860 a b)) (p9807 a b)) (p24913 a b)) (p25625 a b)) (p25917 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p3553 a b)) (p11653 a b)) (p3749 a b)) (p25546 a b)) (p25663 a b)) rfl
theorem p25920 : (c6415 a b) * TCGen.eval a b TCGen.B = (c6457 a b) := tc_inv a b (p25919 a b)
theorem p25921 : (c6440 a b) * TCGen.eval a b TCGen.B = (c6458 a b) := rfl
theorem p25923 : (c6458 a b) * TCGen.eval a b TCGen.B = (c6459 a b) := rfl
theorem p25925 : (c6459 a b) * TCGen.eval a b TCGen.a = (c6460 a b) := rfl
theorem p25927 : (c6460 a b) * TCGen.eval a b TCGen.B = (c6461 a b) := rfl
theorem p25929 : (c6461 a b) * TCGen.eval a b TCGen.B = (c3527 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p25432 a b)) (p3771 a b)) (p10915 a b)) (p25760 a b)) (p25536 a b)) (p25879 a b)) (p25921 a b)) (p25923 a b)) (p25925 a b)) (p25927 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c202 a b)) (p528 a b)) (p3748 a b)) (p11652 a b)) (p25483 a b)) (p11427 a b)) rfl
theorem p25930 : (c3527 a b) * TCGen.eval a b TCGen.b = (c6461 a b) := tc_inv a b (p25929 a b)
theorem p25931 : (c1315 a b) * TCGen.eval a b TCGen.B = (c6462 a b) := rfl
theorem p25932 : (c6462 a b) * TCGen.eval a b TCGen.b = (c1315 a b) := tc_inv a b (p25931 a b)
theorem p25937 : (c6424 a b) * TCGen.eval a b TCGen.a = (c6396 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p25685 a b)) (path_step a b (path_nil a b (c203 a b)) (p25546 a b)) rfl
theorem p25938 : (c6424 a b) = (c6405 a b) := tc_col_i a b (p25937 a b) (p25636 a b) rfl
theorem p25939 : (c6405 a b) = (c6424 a b) := tc_sym (p25938 a b)
theorem p25940 : (c6424 a b) = (c6405 a b) := tc_sym (p25939 a b)
theorem p25941 : (c6405 a b) = (c6424 a b) := tc_sym (p25940 a b)
theorem p25942 : (c6435 a b) = (c204 a b) := tc_col a b (p25941 a b) (p25802 a b) (p25686 a b)
theorem p25943 : (c204 a b) = (c6435 a b) := tc_sym (p25942 a b)
theorem p25944 : (c6435 a b) = (c204 a b) := tc_sym (p25943 a b)
theorem p25945 : (c204 a b) = (c6435 a b) := tc_sym (p25944 a b)
theorem p25946 : (c204 a b) * TCGen.eval a b TCGen.a = (c6405 a b) := tc_cong a b (p25945 a b) (p25801 a b) rfl
theorem p25947 : (c6405 a b) * TCGen.eval a b TCGen.A = (c204 a b) := tc_inv a b (p25946 a b)
theorem p25948 : (c204 a b) = (c6435 a b) := tc_sym (p25944 a b)
theorem p25949 : (c2015 a b) = (c6434 a b) := tc_col a b (p25948 a b) (p25534 a b) (p25800 a b)
theorem p25950 : (c6434 a b) = (c2015 a b) := tc_sym (p25949 a b)
theorem p25951 : (c2015 a b) = (c6434 a b) := tc_sym (p25950 a b)
theorem p25952 : (c2015 a b) * TCGen.eval a b TCGen.A = (c6433 a b) := tc_cong a b (p25951 a b) (p25798 a b) rfl
theorem p25953 : (c6433 a b) * TCGen.eval a b TCGen.a = (c2015 a b) := tc_inv a b (p25952 a b)
theorem p25954 : (c206 a b) * TCGen.eval a b TCGen.B = (c3953 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p532 a b)) (p534 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p3748 a b)) (p13059 a b)) (p13057 a b)) (p13055 a b)) rfl
theorem p25955 : (c3953 a b) * TCGen.eval a b TCGen.b = (c206 a b) := tc_inv a b (p25954 a b)
theorem p25956 : (c6425 a b) * TCGen.eval a b TCGen.a = (c838 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p25946 a b)) (p25747 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p529 a b)) (p527 a b)) (p821 a b)) (p3658 a b)) (p3645 a b)) (p2471 a b)) (p2469 a b)) (p2467 a b)) rfl
theorem p25958 : (c6405 a b) * TCGen.eval a b TCGen.B = (c6464 a b) := rfl
theorem p25959 : (c6464 a b) * TCGen.eval a b TCGen.b = (c6405 a b) := tc_inv a b (p25958 a b)
theorem p25960 : (c6464 a b) * TCGen.eval a b TCGen.a = (c6465 a b) := rfl
theorem p25961 : (c6465 a b) * TCGen.eval a b TCGen.A = (c6464 a b) := tc_inv a b (p25960 a b)
theorem p25962 : (c6465 a b) * TCGen.eval a b TCGen.a = (c6466 a b) := rfl
theorem p25963 : (c6466 a b) * TCGen.eval a b TCGen.A = (c6465 a b) := tc_inv a b (p25962 a b)
theorem p25964 : (c6466 a b) * TCGen.eval a b TCGen.B = (c3857 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p25946 a b)) (p25958 a b)) (p25960 a b)) (p25962 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p3748 a b)) (p13059 a b)) (p25857 a b)) (p25878 a b)) (p12762 a b)) (p12759 a b)) rfl
theorem p25965 : (c3857 a b) * TCGen.eval a b TCGen.b = (c6466 a b) := tc_inv a b (p25964 a b)
theorem p25966 : (c2014 a b) * TCGen.eval a b TCGen.b = (c205 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p25534 a b)) (p25952 a b)) (p25953 a b)) (p6355 a b)) (p6353 a b)) (p6352 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p532 a b)) (p25916 a b)) (p25915 a b)) rfl
theorem p25967 : (c2014 a b) = (c6421 a b) := tc_col_i a b (p25966 a b) (p25677 a b) rfl
theorem p25968 : (c6421 a b) = (c2014 a b) := tc_sym (p25967 a b)
theorem p25969 : (c2014 a b) = (c6421 a b) := tc_sym (p25968 a b)
theorem p25970 : (c2014 a b) * TCGen.eval a b TCGen.b = (c205 a b) := tc_cong a b (p25969 a b) (p25678 a b) rfl
theorem p25971 : (c205 a b) * TCGen.eval a b TCGen.B = (c2014 a b) := tc_inv a b (p25970 a b)
theorem p25972 : (c2014 a b) = (c6421 a b) := tc_sym (p25968 a b)
theorem p25973 : (c2015 a b) = (c6422 a b) := tc_col a b (p25972 a b) (p6354 a b) (p25679 a b)
theorem p25974 : (c6422 a b) = (c2015 a b) := tc_sym (p25973 a b)
theorem p25975 : (c2015 a b) = (c6422 a b) := tc_sym (p25974 a b)
theorem p25976 : (c1271 a b) = (c6423 a b) := tc_col a b (p25975 a b) (p6356 a b) (p25681 a b)
theorem p25977 : (c6423 a b) = (c1271 a b) := tc_sym (p25976 a b)
theorem p25978 : (c1271 a b) = (c6423 a b) := tc_sym (p25977 a b)
theorem p25979 : (c1270 a b) = (c1274 a b) := tc_col a b (p25978 a b) (p3804 a b) (p25683 a b)
theorem p25980 : (c1274 a b) = (c1270 a b) := tc_sym (p25979 a b)
theorem p25981 : (c1270 a b) = (c1274 a b) := tc_sym (p25980 a b)
theorem p25982 : (c1269 a b) = (c1273 a b) := tc_col a b (p25981 a b) (p3802 a b) (p3812 a b)
theorem p25983 : (c1273 a b) = (c1269 a b) := tc_sym (p25982 a b)
theorem p25984 : (c1270 a b) = (c1274 a b) := tc_sym (p25980 a b)
theorem p25985 : (c3390 a b) = (c1275 a b) := tc_col a b (p25984 a b) (p10951 a b) (p3813 a b)
theorem p25986 : (c1275 a b) = (c3390 a b) := tc_sym (p25985 a b)
theorem p25987 : (c3390 a b) = (c1275 a b) := tc_sym (p25986 a b)
theorem p25988 : (c1269 a b) = (c1273 a b) := tc_sym (p25983 a b)
theorem p25989 : (c1269 a b) * TCGen.eval a b TCGen.b = (c1272 a b) := tc_cong a b (p25988 a b) (p3810 a b) rfl
theorem p25990 : (c1272 a b) * TCGen.eval a b TCGen.B = (c1269 a b) := tc_inv a b (p25989 a b)
theorem p25991 : (c1275 a b) = (c3390 a b) := tc_sym (p25987 a b)
theorem p25992 : (c3359 a b) = (c3389 a b) := tc_col a b (p25991 a b) (p10848 a b) (p10949 a b)
theorem p25993 : (c3389 a b) = (c3359 a b) := tc_sym (p25992 a b)
theorem p25994 : (c1275 a b) = (c3390 a b) := tc_sym (p25987 a b)
theorem p25995 : (c1275 a b) * TCGen.eval a b TCGen.b = (c1270 a b) := tc_cong a b (p25994 a b) (p10950 a b) rfl
theorem p25996 : (c1270 a b) * TCGen.eval a b TCGen.B = (c1275 a b) := tc_inv a b (p25995 a b)
theorem p25997 : (c3359 a b) = (c3389 a b) := tc_sym (p25993 a b)
theorem p25998 : (c3392 a b) = (c3388 a b) := tc_col a b (p25997 a b) (p10955 a b) (p10947 a b)
theorem p25999 : (c3388 a b) = (c3392 a b) := tc_sym (p25998 a b)
theorem p26000 : (c3392 a b) = (c3388 a b) := tc_sym (p25999 a b)
theorem p26001 : (c3388 a b) = (c3392 a b) := tc_sym (p26000 a b)
theorem p26002 : (c3483 a b) = (c3485 a b) := tc_col a b (p26001 a b) (p11226 a b) (p11232 a b)
theorem p26003 : (c3485 a b) = (c3483 a b) := tc_sym (p26002 a b)
theorem p26004 : (c3388 a b) = (c3392 a b) := tc_sym (p26000 a b)
theorem p26005 : (c3388 a b) * TCGen.eval a b TCGen.b = (c3359 a b) := tc_cong a b (p26004 a b) (p10956 a b) rfl
theorem p26006 : (c3359 a b) * TCGen.eval a b TCGen.B = (c3388 a b) := tc_inv a b (p26005 a b)
theorem p26007 : (c3483 a b) = (c3485 a b) := tc_sym (p26003 a b)
theorem p26008 : (c3484 a b) = (c5571 a b) := tc_col a b (p26007 a b) (p11228 a b) (p21776 a b)
theorem p26009 : (c5571 a b) = (c3484 a b) := tc_sym (p26008 a b)
theorem p26010 : (c3483 a b) = (c3485 a b) := tc_sym (p26003 a b)
theorem p26011 : (c3483 a b) * TCGen.eval a b TCGen.B = (c3486 a b) := tc_cong a b (p26010 a b) (p11234 a b) rfl
theorem p26012 : (c3486 a b) * TCGen.eval a b TCGen.b = (c3483 a b) := tc_inv a b (p26011 a b)
theorem p26013 : (c3484 a b) = (c5571 a b) := tc_sym (p26009 a b)
theorem p26014 : (c2731 a b) = (c5570 a b) := tc_col a b (p26013 a b) (p21675 a b) (p21774 a b)
theorem p26015 : (c5570 a b) = (c2731 a b) := tc_sym (p26014 a b)
theorem p26016 : (c2731 a b) = (c5570 a b) := tc_sym (p26015 a b)
theorem p26017 : (c5573 a b) = (c5569 a b) := tc_col a b (p26016 a b) (p21780 a b) (p21772 a b)
theorem p26018 : (c5569 a b) = (c5573 a b) := tc_sym (p26017 a b)
theorem p26019 : (c5573 a b) = (c5569 a b) := tc_sym (p26018 a b)
theorem p26020 : (c5569 a b) = (c5573 a b) := tc_sym (p26019 a b)
theorem p26021 : (c5569 a b) * TCGen.eval a b TCGen.B = (c2731 a b) := tc_cong a b (p26020 a b) (p21781 a b) rfl
theorem p26022 : (c2731 a b) * TCGen.eval a b TCGen.b = (c5569 a b) := tc_inv a b (p26021 a b)
theorem p26023 : (c2014 a b) * TCGen.eval a b TCGen.a = (c6467 a b) := rfl
theorem p26024 : (c6467 a b) * TCGen.eval a b TCGen.A = (c2014 a b) := tc_inv a b (p26023 a b)
theorem p26025 : (c6467 a b) * TCGen.eval a b TCGen.b = (c6468 a b) := rfl
theorem p26027 : (c6468 a b) * TCGen.eval a b TCGen.b = (c6469 a b) := rfl
theorem p26028 : (c6469 a b) * TCGen.eval a b TCGen.B = (c6468 a b) := tc_inv a b (p26027 a b)
theorem p26029 : (c6469 a b) * TCGen.eval a b TCGen.a = (c6462 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p25534 a b)) (p6355 a b)) (p26023 a b)) (p26025 a b)) (p26027 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p529 a b)) (p3553 a b)) (p25483 a b)) (p25491 a b)) (p25931 a b)) rfl
theorem p26030 : (c6462 a b) * TCGen.eval a b TCGen.A = (c6469 a b) := tc_inv a b (p26029 a b)
theorem p26031 : (c6467 a b) * TCGen.eval a b TCGen.B = (c6470 a b) := rfl
theorem p26032 : (c6470 a b) * TCGen.eval a b TCGen.b = (c6467 a b) := tc_inv a b (p26031 a b)
theorem p26033 : (c6470 a b) * TCGen.eval a b TCGen.B = (c6471 a b) := rfl
theorem p26035 : (c6471 a b) * TCGen.eval a b TCGen.a = (c6461 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p532 a b)) (p25971 a b)) (p26023 a b)) (p26031 a b)) (p26033 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p3748 a b)) (p11652 a b)) (p25483 a b)) (p11427 a b)) (p25930 a b)) rfl
theorem p26036 : (c6461 a b) * TCGen.eval a b TCGen.A = (c6471 a b) := tc_inv a b (p26035 a b)
theorem p26037 : (c6409 a b) * TCGen.eval a b TCGen.a = (c5591 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p25946 a b)) (p25637 a b)) (p25639 a b)) (p25649 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p529 a b)) (p527 a b)) (p821 a b)) (p3655 a b)) (p3771 a b)) (p3769 a b)) (p3767 a b)) (p10764 a b)) (p21846 a b)) (p21844 a b)) rfl
theorem p26039 : (c6416 a b) * TCGen.eval a b TCGen.a = (c6472 a b) := rfl
theorem p26041 : (c6472 a b) * TCGen.eval a b TCGen.a = (c6473 a b) := rfl
theorem p26043 : (c6473 a b) * TCGen.eval a b TCGen.B = (c6474 a b) := rfl
theorem p26044 : (c6474 a b) * TCGen.eval a b TCGen.b = (c6473 a b) := tc_inv a b (p26043 a b)
theorem p26045 : (c6474 a b) * TCGen.eval a b TCGen.a = (c6475 a b) := rfl
theorem p26046 : (c6475 a b) * TCGen.eval a b TCGen.A = (c6474 a b) := tc_inv a b (p26045 a b)
theorem p26047 : (c6475 a b) * TCGen.eval a b TCGen.a = (c6476 a b) := rfl
theorem p26048 : (c6476 a b) * TCGen.eval a b TCGen.A = (c6475 a b) := tc_inv a b (p26047 a b)
theorem p26049 : (c6476 a b) * TCGen.eval a b TCGen.a = (c6477 a b) := rfl
theorem p26051 : (c6477 a b) * TCGen.eval a b TCGen.B = (c6478 a b) := rfl
theorem p26053 : (c6478 a b) * TCGen.eval a b TCGen.a = (c6436 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p25946 a b)) (p25637 a b)) (p25663 a b)) (p25665 a b)) (p26039 a b)) (p26041 a b)) (p26043 a b)) (p26045 a b)) (p26047 a b)) (p26049 a b)) (p26051 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p3748 a b)) (p13059 a b)) (p25857 a b)) rfl
theorem p26055 : (c837 a b) * TCGen.eval a b TCGen.a = (c6479 a b) := rfl
theorem p26056 : (c6479 a b) * TCGen.eval a b TCGen.A = (c837 a b) := tc_inv a b (p26055 a b)
theorem p26057 : (c6479 a b) * TCGen.eval a b TCGen.b = (c6480 a b) := rfl
theorem p26058 : (c6480 a b) * TCGen.eval a b TCGen.B = (c6479 a b) := tc_inv a b (p26057 a b)
theorem p26059 : (c6480 a b) * TCGen.eval a b TCGen.A = (c6481 a b) := rfl
theorem p26060 : (c6481 a b) * TCGen.eval a b TCGen.a = (c6480 a b) := tc_inv a b (p26059 a b)
theorem p26061 : (c6481 a b) * TCGen.eval a b TCGen.a = (c6456 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p25946 a b)) (p25747 a b)) (p25745 a b)) (p25744 a b)) (p25956 a b)) (p2465 a b)) (p2463 a b)) (p2462 a b)) (p26055 a b)) (p26057 a b)) (p26059 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p532 a b)) (p25916 a b)) rfl
theorem p26062 : (c6480 a b) = (c6456 a b) := tc_col a b rfl (p26060 a b) (p26061 a b)
theorem p26063 : (c6456 a b) = (c6480 a b) := tc_sym (p26062 a b)
theorem p26064 : (c6480 a b) = (c6456 a b) := tc_sym (p26063 a b)
theorem p26065 : (c6456 a b) = (c6480 a b) := tc_sym (p26064 a b)
theorem p26066 : (c6456 a b) * TCGen.eval a b TCGen.A = (c6481 a b) := tc_cong a b (p26065 a b) (p26059 a b) rfl
theorem p26067 : (c6481 a b) * TCGen.eval a b TCGen.a = (c6456 a b) := tc_inv a b (p26066 a b)
theorem p26068 : (c6456 a b) = (c6480 a b) := tc_sym (p26064 a b)
theorem p26069 : (c6456 a b) * TCGen.eval a b TCGen.B = (c6479 a b) := tc_cong a b (p26068 a b) (p26058 a b) rfl
theorem p26070 : (c6479 a b) * TCGen.eval a b TCGen.b = (c6456 a b) := tc_inv a b (p26069 a b)
theorem p26071 : (c6425 a b) * TCGen.eval a b TCGen.b = (c6482 a b) := rfl
theorem p26072 : (c6482 a b) * TCGen.eval a b TCGen.B = (c6425 a b) := tc_inv a b (p26071 a b)
theorem p26073 : (c6482 a b) * TCGen.eval a b TCGen.a = (c6483 a b) := rfl
theorem p26075 : (c6483 a b) * TCGen.eval a b TCGen.a = (c6484 a b) := rfl
theorem p26077 : (c6484 a b) * TCGen.eval a b TCGen.b = (c6485 a b) := rfl
theorem p26078 : (c6485 a b) * TCGen.eval a b TCGen.B = (c6484 a b) := tc_inv a b (p26077 a b)
theorem p26079 : (c6485 a b) * TCGen.eval a b TCGen.b = (c6486 a b) := rfl
theorem p26081 : (c6486 a b) * TCGen.eval a b TCGen.a = (c5260 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p25946 a b)) (p25747 a b)) (p26071 a b)) (p26073 a b)) (p26075 a b)) (p26077 a b)) (p26079 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p529 a b)) (p3553 a b)) (p25483 a b)) (p11355 a b)) (p11729 a b)) (p11787 a b)) (p25718 a b)) rfl
theorem p26082 : (c5260 a b) * TCGen.eval a b TCGen.A = (c6486 a b) := tc_inv a b (p26081 a b)
theorem p26083 : (c6464 a b) * TCGen.eval a b TCGen.A = (c6487 a b) := rfl
theorem p26084 : (c6487 a b) * TCGen.eval a b TCGen.a = (c6464 a b) := tc_inv a b (p26083 a b)
theorem p26085 : (c6465 a b) * TCGen.eval a b TCGen.B = (c6488 a b) := rfl
theorem p26087 : (c6488 a b) * TCGen.eval a b TCGen.A = (c6489 a b) := rfl
theorem p26088 : (c6489 a b) * TCGen.eval a b TCGen.a = (c6488 a b) := tc_inv a b (p26087 a b)
theorem p26089 : (c6488 a b) * TCGen.eval a b TCGen.a = (c6490 a b) := rfl
theorem p26090 : (c6490 a b) * TCGen.eval a b TCGen.A = (c6488 a b) := tc_inv a b (p26089 a b)
theorem p26091 : (c6490 a b) * TCGen.eval a b TCGen.B = (c6433 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p25946 a b)) (p25958 a b)) (p26083 a b)) (p26084 a b)) (p25960 a b)) (p26085 a b)) (p26087 a b)) (p26088 a b)) (p26089 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p25534 a b)) (p25952 a b)) (p25796 a b)) (p25795 a b)) rfl
theorem p26092 : (c6433 a b) * TCGen.eval a b TCGen.b = (c6490 a b) := tc_inv a b (p26091 a b)
theorem p26093 : (c6464 a b) * TCGen.eval a b TCGen.B = (c6491 a b) := rfl
theorem p26094 : (c6491 a b) * TCGen.eval a b TCGen.b = (c6464 a b) := tc_inv a b (p26093 a b)
theorem p26095 : (c6491 a b) * TCGen.eval a b TCGen.a = (c6492 a b) := rfl
theorem p26097 : (c6492 a b) * TCGen.eval a b TCGen.a = (c6493 a b) := rfl
theorem p26099 : (c6493 a b) * TCGen.eval a b TCGen.B = (c6494 a b) := rfl
theorem p26101 : (c6494 a b) * TCGen.eval a b TCGen.B = (c6495 a b) := rfl
theorem p26102 : (c6495 a b) * TCGen.eval a b TCGen.b = (c6494 a b) := tc_inv a b (p26101 a b)
theorem p26103 : (c6495 a b) * TCGen.eval a b TCGen.a = (c3729 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p25946 a b)) (p25958 a b)) (p26093 a b)) (p26095 a b)) (p26097 a b)) (p26099 a b)) (p26101 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p3748 a b)) (p11652 a b)) (p25483 a b)) (p11355 a b)) (p10813 a b)) (p11808 a b)) (p12349 a b)) rfl
theorem p26104 : (c3729 a b) * TCGen.eval a b TCGen.A = (c6495 a b) := tc_inv a b (p26103 a b)
theorem p26105 : (c1270 a b) * TCGen.eval a b TCGen.a = (c6496 a b) := rfl
theorem p26106 : (c6496 a b) * TCGen.eval a b TCGen.A = (c1270 a b) := tc_inv a b (p26105 a b)
theorem p26107 : (c6496 a b) * TCGen.eval a b TCGen.b = (c6497 a b) := rfl
theorem p26108 : (c6497 a b) * TCGen.eval a b TCGen.B = (c6496 a b) := tc_inv a b (p26107 a b)
theorem p26109 : (c6497 a b) * TCGen.eval a b TCGen.a = (c6498 a b) := rfl
theorem p26110 : (c6498 a b) * TCGen.eval a b TCGen.A = (c6497 a b) := tc_inv a b (p26109 a b)
theorem p26111 : (c6498 a b) * TCGen.eval a b TCGen.B = (c6499 a b) := rfl
theorem p26112 : (c6499 a b) * TCGen.eval a b TCGen.b = (c6498 a b) := tc_inv a b (p26111 a b)
theorem p26113 : (c6499 a b) * TCGen.eval a b TCGen.a = (c6500 a b) := rfl
theorem p26114 : (c6500 a b) * TCGen.eval a b TCGen.A = (c6499 a b) := tc_inv a b (p26113 a b)
theorem p26115 : (c6500 a b) * TCGen.eval a b TCGen.b = (c6501 a b) := rfl
theorem p26116 : (c6501 a b) * TCGen.eval a b TCGen.B = (c6500 a b) := tc_inv a b (p26115 a b)
theorem p26117 : (c6501 a b) * TCGen.eval a b TCGen.a = (c6502 a b) := rfl
theorem p26118 : (c6502 a b) * TCGen.eval a b TCGen.A = (c6501 a b) := tc_inv a b (p26117 a b)
theorem p26119 : (c6502 a b) * TCGen.eval a b TCGen.B = (c6503 a b) := rfl
theorem p26120 : (c6503 a b) * TCGen.eval a b TCGen.b = (c6502 a b) := tc_inv a b (p26119 a b)
theorem p26121 : (c6503 a b) * TCGen.eval a b TCGen.a = (c6429 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p25534 a b)) (p6356 a b)) (p3804 a b)) (p26105 a b)) (p26107 a b)) (p26109 a b)) (p26111 a b)) (p26113 a b)) (p26115 a b)) (p26117 a b)) (p26119 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p3748 a b)) (p13059 a b)) (p25786 a b)) rfl
theorem p26122 : (c6429 a b) * TCGen.eval a b TCGen.A = (c6503 a b) := tc_inv a b (p26121 a b)
theorem p26123 : (c6490 a b) * TCGen.eval a b TCGen.a = (c6504 a b) := rfl
theorem p26125 : (c6504 a b) * TCGen.eval a b TCGen.b = (c6505 a b) := rfl
theorem p26127 : (c6505 a b) * TCGen.eval a b TCGen.A = (c6506 a b) := rfl
theorem p26129 : (c6506 a b) * TCGen.eval a b TCGen.b = (c6507 a b) := rfl
theorem p26131 : (c6507 a b) * TCGen.eval a b TCGen.a = (c5226 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p25534 a b)) (p25952 a b)) (p26092 a b)) (p26123 a b)) (p26125 a b)) (p26127 a b)) (p26129 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p529 a b)) (p25432 a b)) (p3771 a b)) (p3769 a b)) (p25822 a b)) (p18871 a b)) (p19357 a b)) rfl
theorem p26133 : (c6433 a b) * TCGen.eval a b TCGen.B = (c6508 a b) := rfl
theorem p26135 : (c6508 a b) * TCGen.eval a b TCGen.a = (c6509 a b) := rfl
theorem p26137 : (c6509 a b) * TCGen.eval a b TCGen.b = (c6510 a b) := rfl
theorem p26139 : (c6510 a b) * TCGen.eval a b TCGen.A = (c6511 a b) := rfl
theorem p26141 : (c6511 a b) * TCGen.eval a b TCGen.B = (c6512 a b) := rfl
theorem p26143 : (c6512 a b) * TCGen.eval a b TCGen.a = (c6513 a b) := rfl
theorem p26145 : (c6513 a b) * TCGen.eval a b TCGen.b = (c6514 a b) := rfl
theorem p26147 : (c6514 a b) * TCGen.eval a b TCGen.A = (c6515 a b) := rfl
theorem p26148 : (c6515 a b) * TCGen.eval a b TCGen.a = (c6514 a b) := tc_inv a b (p26147 a b)
theorem p26149 : (c6515 a b) * TCGen.eval a b TCGen.B = (c6516 a b) := rfl
theorem p26150 : (c6516 a b) * TCGen.eval a b TCGen.b = (c6515 a b) := tc_inv a b (p26149 a b)
theorem p26151 : (c6516 a b) * TCGen.eval a b TCGen.a = (c3400 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p25534 a b)) (p25952 a b)) (p26133 a b)) (p26135 a b)) (p26137 a b)) (p26139 a b)) (p26141 a b)) (p26143 a b)) (p26145 a b)) (p26147 a b)) (p26149 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p3748 a b)) (p10989 a b)) (p11672 a b)) rfl
theorem p26152 : (c3400 a b) * TCGen.eval a b TCGen.A = (c6516 a b) := tc_inv a b (p26151 a b)
theorem p26153 : (c207 a b) * TCGen.eval a b TCGen.b = (c6517 a b) := rfl
theorem p26154 : (c6517 a b) * TCGen.eval a b TCGen.B = (c207 a b) := tc_inv a b (p26153 a b)
theorem p26155 : (c6517 a b) * TCGen.eval a b TCGen.b = (c6518 a b) := rfl
theorem p26157 : (c6518 a b) * TCGen.eval a b TCGen.a = (c6519 a b) := rfl
theorem p26159 : (c6519 a b) * TCGen.eval a b TCGen.b = (c6428 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p530 a b)) (p25534 a b)) (p6355 a b)) (p25970 a b)) (p534 a b)) (p536 a b)) (p26153 a b)) (p26155 a b)) (p26157 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c203 a b)) (p529 a b)) (p3553 a b)) (p11653 a b)) (p13059 a b)) (p25786 a b)) (p25784 a b)) rfl
theorem p26161 : (c206 a b) * TCGen.eval a b TCGen.a = (c6520 a b) := rfl
theorem p26162 : (c6520 a b) * TCGen.eval a b TCGen.A = (c206 a b) := tc_inv a b (p26161 a b)
theorem p26163 : (c3954 a b) * TCGen.eval a b TCGen.a = (c6521 a b) := rfl
theorem p26164 : (c6521 a b) * TCGen.eval a b TCGen.A = (c3954 a b) := tc_inv a b (p26163 a b)
theorem p26166 : (c5590 a b) * TCGen.eval a b TCGen.a = (c6522 a b) := rfl
theorem p26167 : (c6522 a b) * TCGen.eval a b TCGen.A = (c5590 a b) := tc_inv a b (p26166 a b)
theorem p26168 : (c6522 a b) * TCGen.eval a b TCGen.a = (c6523 a b) := rfl
theorem p26169 : (c6523 a b) * TCGen.eval a b TCGen.A = (c6522 a b) := tc_inv a b (p26168 a b)
theorem p26170 : (c6523 a b) * TCGen.eval a b TCGen.b = (c6481 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25637 a b)) (p25639 a b)) (p25649 a b)) (p26037 a b)) (p21842 a b)) (p26166 a b)) (p26168 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p532 a b)) (p25916 a b)) (p26066 a b)) rfl
theorem p26171 : (c6481 a b) * TCGen.eval a b TCGen.B = (c6523 a b) := tc_inv a b (p26170 a b)
theorem p26172 : (c6472 a b) * TCGen.eval a b TCGen.B = (c6524 a b) := rfl
theorem p26173 : (c6524 a b) * TCGen.eval a b TCGen.b = (c6472 a b) := tc_inv a b (p26172 a b)
theorem p26174 : (c6524 a b) * TCGen.eval a b TCGen.a = (c3441 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25637 a b)) (p25663 a b)) (p25665 a b)) (p26039 a b)) (p26172 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25534 a b)) (p25952 a b)) (p25796 a b)) (p11095 a b)) (p11097 a b)) rfl
theorem p26176 : (c6482 a b) * TCGen.eval a b TCGen.A = (c6525 a b) := rfl
theorem p26177 : (c6525 a b) * TCGen.eval a b TCGen.a = (c6482 a b) := tc_inv a b (p26176 a b)
theorem p26178 : (c6525 a b) * TCGen.eval a b TCGen.a = (c6491 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25747 a b)) (p25745 a b)) (p25744 a b)) (p26071 a b)) (p26176 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25958 a b)) (p26083 a b)) (p26084 a b)) (p26093 a b)) rfl
theorem p26179 : (c6482 a b) = (c6491 a b) := tc_col a b rfl (p26177 a b) (p26178 a b)
theorem p26180 : (c6491 a b) = (c6482 a b) := tc_sym (p26179 a b)
theorem p26181 : (c6482 a b) = (c6491 a b) := tc_sym (p26180 a b)
theorem p26182 : (c6483 a b) = (c6492 a b) := tc_col a b (p26181 a b) (p26073 a b) (p26095 a b)
theorem p26183 : (c6492 a b) = (c6483 a b) := tc_sym (p26182 a b)
theorem p26184 : (c6482 a b) = (c6491 a b) := tc_sym (p26180 a b)
theorem p26185 : (c6482 a b) * TCGen.eval a b TCGen.b = (c6464 a b) := tc_cong a b (p26184 a b) (p26094 a b) rfl
theorem p26186 : (c6464 a b) * TCGen.eval a b TCGen.B = (c6482 a b) := tc_inv a b (p26185 a b)
theorem p26187 : (c6483 a b) = (c6492 a b) := tc_sym (p26183 a b)
theorem p26188 : (c6484 a b) = (c6493 a b) := tc_col a b (p26187 a b) (p26075 a b) (p26097 a b)
theorem p26189 : (c6493 a b) = (c6484 a b) := tc_sym (p26188 a b)
theorem p26190 : (c6484 a b) = (c6493 a b) := tc_sym (p26189 a b)
theorem p26191 : (c6484 a b) * TCGen.eval a b TCGen.B = (c6494 a b) := tc_cong a b (p26190 a b) (p26099 a b) rfl
theorem p26192 : (c6494 a b) * TCGen.eval a b TCGen.b = (c6484 a b) := tc_inv a b (p26191 a b)
theorem p26193 : (c6483 a b) * TCGen.eval a b TCGen.b = (c6526 a b) := rfl
theorem p26195 : (c6526 a b) * TCGen.eval a b TCGen.b = (c2443 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25747 a b)) (p26071 a b)) (p26073 a b)) (p26193 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p532 a b)) (p25971 a b)) (p6353 a b)) (p6351 a b)) (p6834 a b)) (p7993 a b)) rfl
theorem p26196 : (c2443 a b) * TCGen.eval a b TCGen.B = (c6526 a b) := tc_inv a b (p26195 a b)
theorem p26197 : (c6483 a b) * TCGen.eval a b TCGen.B = (c2442 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25958 a b)) (p26186 a b)) (p26073 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25534 a b)) (p6355 a b)) (p6353 a b)) (p6986 a b)) (p24045 a b)) (p7993 a b)) (p7991 a b)) rfl
theorem p26199 : (c3396 a b) * TCGen.eval a b TCGen.a = (c6527 a b) := rfl
theorem p26200 : (c6527 a b) * TCGen.eval a b TCGen.A = (c3396 a b) := tc_inv a b (p26199 a b)
theorem p26201 : (c6527 a b) * TCGen.eval a b TCGen.a = (c6528 a b) := rfl
theorem p26203 : (c6528 a b) * TCGen.eval a b TCGen.b = (c6529 a b) := rfl
theorem p26205 : (c6529 a b) * TCGen.eval a b TCGen.a = (c6530 a b) := rfl
theorem p26207 : (c6530 a b) * TCGen.eval a b TCGen.a = (c6531 a b) := rfl
theorem p26208 : (c6531 a b) * TCGen.eval a b TCGen.A = (c6530 a b) := tc_inv a b (p26207 a b)
theorem p26209 : (c6531 a b) * TCGen.eval a b TCGen.a = (c6532 a b) := rfl
theorem p26210 : (c6532 a b) * TCGen.eval a b TCGen.A = (c6531 a b) := tc_inv a b (p26209 a b)
theorem p26211 : (c6532 a b) * TCGen.eval a b TCGen.b = (c6533 a b) := rfl
theorem p26212 : (c6533 a b) * TCGen.eval a b TCGen.B = (c6532 a b) := tc_inv a b (p26211 a b)
theorem p26213 : (c6533 a b) * TCGen.eval a b TCGen.a = (c6481 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25637 a b)) (p25547 a b)) (p3748 a b)) (p10989 a b)) (p26199 a b)) (p26201 a b)) (p26203 a b)) (p26205 a b)) (p26207 a b)) (p26209 a b)) (p26211 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p532 a b)) (p25916 a b)) (p26066 a b)) rfl
theorem p26214 : (c6481 a b) * TCGen.eval a b TCGen.A = (c6533 a b) := tc_inv a b (p26213 a b)
theorem p26215 : (c6410 a b) * TCGen.eval a b TCGen.a = (c6534 a b) := rfl
theorem p26216 : (c6534 a b) * TCGen.eval a b TCGen.A = (c6410 a b) := tc_inv a b (p26215 a b)
theorem p26217 : (c6534 a b) * TCGen.eval a b TCGen.b = (c6535 a b) := rfl
theorem p26218 : (c6535 a b) * TCGen.eval a b TCGen.B = (c6534 a b) := tc_inv a b (p26217 a b)
theorem p26219 : (c6535 a b) * TCGen.eval a b TCGen.A = (c6536 a b) := rfl
theorem p26220 : (c6536 a b) * TCGen.eval a b TCGen.a = (c6535 a b) := tc_inv a b (p26219 a b)
theorem p26221 : (c6536 a b) * TCGen.eval a b TCGen.a = (c6487 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25637 a b)) (p25639 a b)) (p25626 a b)) (p25625 a b)) (p25649 a b)) (p25651 a b)) (p25653 a b)) (p25654 a b)) (p26215 a b)) (p26217 a b)) (p26219 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25958 a b)) (p26083 a b)) rfl
theorem p26222 : (c6535 a b) = (c6487 a b) := tc_col a b rfl (p26220 a b) (p26221 a b)
theorem p26223 : (c6487 a b) = (c6535 a b) := tc_sym (p26222 a b)
theorem p26224 : (c6535 a b) = (c6487 a b) := tc_sym (p26223 a b)
theorem p26225 : (c6487 a b) = (c6535 a b) := tc_sym (p26224 a b)
theorem p26226 : (c6487 a b) * TCGen.eval a b TCGen.A = (c6536 a b) := tc_cong a b (p26225 a b) (p26219 a b) rfl
theorem p26227 : (c6536 a b) * TCGen.eval a b TCGen.a = (c6487 a b) := tc_inv a b (p26226 a b)
theorem p26228 : (c6487 a b) = (c6535 a b) := tc_sym (p26224 a b)
theorem p26229 : (c6487 a b) * TCGen.eval a b TCGen.B = (c6534 a b) := tc_cong a b (p26228 a b) (p26218 a b) rfl
theorem p26230 : (c6534 a b) * TCGen.eval a b TCGen.b = (c6487 a b) := tc_inv a b (p26229 a b)
theorem p26231 : (c6457 a b) * TCGen.eval a b TCGen.a = (c6537 a b) := rfl
theorem p26233 : (c6537 a b) * TCGen.eval a b TCGen.a = (c6538 a b) := rfl
theorem p26234 : (c6538 a b) * TCGen.eval a b TCGen.A = (c6537 a b) := tc_inv a b (p26233 a b)
theorem p26235 : (c6538 a b) * TCGen.eval a b TCGen.b = (c6539 a b) := rfl
theorem p26237 : (c6539 a b) * TCGen.eval a b TCGen.b = (c6540 a b) := rfl
theorem p26239 : (c6540 a b) * TCGen.eval a b TCGen.a = (c6541 a b) := rfl
theorem p26240 : (c6541 a b) * TCGen.eval a b TCGen.A = (c6540 a b) := tc_inv a b (p26239 a b)
theorem p26241 : (c6541 a b) * TCGen.eval a b TCGen.a = (c6542 a b) := rfl
theorem p26243 : (c6542 a b) * TCGen.eval a b TCGen.b = (c6543 a b) := rfl
theorem p26244 : (c6543 a b) * TCGen.eval a b TCGen.B = (c6542 a b) := tc_inv a b (p26243 a b)
theorem p26245 : (c6543 a b) * TCGen.eval a b TCGen.b = (c6544 a b) := rfl
theorem p26246 : (c6544 a b) * TCGen.eval a b TCGen.B = (c6543 a b) := tc_inv a b (p26245 a b)
theorem p26247 : (c6544 a b) * TCGen.eval a b TCGen.a = (c2013 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25637 a b)) (p25639 a b)) (p25917 a b)) (p26231 a b)) (p26233 a b)) (p26235 a b)) (p26237 a b)) (p26239 a b)) (p26241 a b)) (p26243 a b)) (p26245 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p532 a b)) (p25971 a b)) (p6353 a b)) rfl
theorem p26248 : (c2013 a b) * TCGen.eval a b TCGen.A = (c6544 a b) := tc_inv a b (p26247 a b)
theorem p26249 : (c6416 a b) * TCGen.eval a b TCGen.B = (c6545 a b) := rfl
theorem p26250 : (c6545 a b) * TCGen.eval a b TCGen.b = (c6416 a b) := tc_inv a b (p26249 a b)
theorem p26251 : (c6545 a b) * TCGen.eval a b TCGen.A = (c6546 a b) := rfl
theorem p26252 : (c6546 a b) * TCGen.eval a b TCGen.a = (c6545 a b) := tc_inv a b (p26251 a b)
theorem p26253 : (c6546 a b) * TCGen.eval a b TCGen.a = (c1449 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25637 a b)) (p25663 a b)) (p25898 a b)) (p25897 a b)) (p25665 a b)) (p26249 a b)) (p26251 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25747 a b)) (p25745 a b)) (p4337 a b)) (p4336 a b)) (p4338 a b)) (p4340 a b)) rfl
theorem p26254 : (c6545 a b) = (c1449 a b) := tc_col a b rfl (p26252 a b) (p26253 a b)
theorem p26255 : (c1449 a b) = (c6545 a b) := tc_sym (p26254 a b)
theorem p26256 : (c6545 a b) = (c1449 a b) := tc_sym (p26255 a b)
theorem p26257 : (c1449 a b) = (c6545 a b) := tc_sym (p26256 a b)
theorem p26258 : (c1449 a b) * TCGen.eval a b TCGen.A = (c6546 a b) := tc_cong a b (p26257 a b) (p26251 a b) rfl
theorem p26259 : (c6546 a b) * TCGen.eval a b TCGen.a = (c1449 a b) := tc_inv a b (p26258 a b)
theorem p26260 : (c1449 a b) = (c6545 a b) := tc_sym (p26256 a b)
theorem p26261 : (c1449 a b) * TCGen.eval a b TCGen.b = (c6416 a b) := tc_cong a b (p26260 a b) (p26250 a b) rfl
theorem p26262 : (c6416 a b) * TCGen.eval a b TCGen.B = (c1449 a b) := tc_inv a b (p26261 a b)
theorem p26263 : (c6538 a b) * TCGen.eval a b TCGen.B = (c6547 a b) := rfl
theorem p26265 : (c6547 a b) * TCGen.eval a b TCGen.B = (c6548 a b) := rfl
theorem p26267 : (c6548 a b) * TCGen.eval a b TCGen.a = (c6549 a b) := rfl
theorem p26269 : (c6549 a b) * TCGen.eval a b TCGen.a = (c6550 a b) := rfl
theorem p26271 : (c6550 a b) * TCGen.eval a b TCGen.B = (c6551 a b) := rfl
theorem p26273 : (c6551 a b) * TCGen.eval a b TCGen.B = (c6544 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25637 a b)) (p25663 a b)) (p25920 a b)) (p26231 a b)) (p26233 a b)) (p26263 a b)) (p26265 a b)) (p26267 a b)) (p26269 a b)) (p26271 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25534 a b)) (p6355 a b)) (p6353 a b)) (p26248 a b)) rfl
theorem p26274 : (c6544 a b) * TCGen.eval a b TCGen.b = (c6551 a b) := tc_inv a b (p26273 a b)
theorem p26275 : (c838 a b) * TCGen.eval a b TCGen.B = (c6552 a b) := rfl
theorem p26276 : (c6552 a b) * TCGen.eval a b TCGen.b = (c838 a b) := tc_inv a b (p26275 a b)
theorem p26277 : (c6552 a b) * TCGen.eval a b TCGen.a = (c6553 a b) := rfl
theorem p26279 : (c6553 a b) * TCGen.eval a b TCGen.b = (c6554 a b) := rfl
theorem p26280 : (c6554 a b) * TCGen.eval a b TCGen.B = (c6553 a b) := tc_inv a b (p26279 a b)
theorem p26281 : (c6554 a b) * TCGen.eval a b TCGen.a = (c6555 a b) := rfl
theorem p26282 : (c6555 a b) * TCGen.eval a b TCGen.A = (c6554 a b) := tc_inv a b (p26281 a b)
theorem p26283 : (c6555 a b) * TCGen.eval a b TCGen.B = (c6556 a b) := rfl
theorem p26284 : (c6556 a b) * TCGen.eval a b TCGen.b = (c6555 a b) := tc_inv a b (p26283 a b)
theorem p26285 : (c6556 a b) * TCGen.eval a b TCGen.a = (c6557 a b) := rfl
theorem p26286 : (c6557 a b) * TCGen.eval a b TCGen.A = (c6556 a b) := tc_inv a b (p26285 a b)
theorem p26287 : (c6557 a b) * TCGen.eval a b TCGen.b = (c6558 a b) := rfl
theorem p26288 : (c6558 a b) * TCGen.eval a b TCGen.B = (c6557 a b) := tc_inv a b (p26287 a b)
theorem p26289 : (c6558 a b) * TCGen.eval a b TCGen.a = (c6559 a b) := rfl
theorem p26290 : (c6559 a b) * TCGen.eval a b TCGen.A = (c6558 a b) := tc_inv a b (p26289 a b)
theorem p26291 : (c6559 a b) * TCGen.eval a b TCGen.B = (c6560 a b) := rfl
theorem p26292 : (c6560 a b) * TCGen.eval a b TCGen.b = (c6559 a b) := tc_inv a b (p26291 a b)
theorem p26293 : (c6560 a b) * TCGen.eval a b TCGen.a = (c6508 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25747 a b)) (p25956 a b)) (p26275 a b)) (p26277 a b)) (p26279 a b)) (p26281 a b)) (p26283 a b)) (p26285 a b)) (p26287 a b)) (p26289 a b)) (p26291 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25534 a b)) (p25952 a b)) (p26133 a b)) rfl
theorem p26294 : (c6508 a b) * TCGen.eval a b TCGen.A = (c6560 a b) := tc_inv a b (p26293 a b)
theorem p26295 : (c1448 a b) * TCGen.eval a b TCGen.a = (c6561 a b) := rfl
theorem p26296 : (c6561 a b) * TCGen.eval a b TCGen.A = (c1448 a b) := tc_inv a b (p26295 a b)
theorem p26297 : (c6561 a b) * TCGen.eval a b TCGen.b = (c6562 a b) := rfl
theorem p26298 : (c6562 a b) * TCGen.eval a b TCGen.B = (c6561 a b) := tc_inv a b (p26297 a b)
theorem p26299 : (c6562 a b) * TCGen.eval a b TCGen.A = (c6563 a b) := rfl
theorem p26300 : (c6563 a b) * TCGen.eval a b TCGen.a = (c6562 a b) := tc_inv a b (p26299 a b)
theorem p26301 : (c6563 a b) * TCGen.eval a b TCGen.b = (c6564 a b) := rfl
theorem p26302 : (c6564 a b) * TCGen.eval a b TCGen.B = (c6563 a b) := tc_inv a b (p26301 a b)
theorem p26303 : (c6564 a b) * TCGen.eval a b TCGen.a = (c6565 a b) := rfl
theorem p26304 : (c6565 a b) * TCGen.eval a b TCGen.A = (c6564 a b) := tc_inv a b (p26303 a b)
theorem p26305 : (c6565 a b) * TCGen.eval a b TCGen.b = (c6566 a b) := rfl
theorem p26306 : (c6566 a b) * TCGen.eval a b TCGen.B = (c6565 a b) := tc_inv a b (p26305 a b)
theorem p26307 : (c6566 a b) * TCGen.eval a b TCGen.A = (c6567 a b) := rfl
theorem p26308 : (c6567 a b) * TCGen.eval a b TCGen.a = (c6566 a b) := tc_inv a b (p26307 a b)
theorem p26309 : (c6567 a b) * TCGen.eval a b TCGen.b = (c6568 a b) := rfl
theorem p26310 : (c6568 a b) * TCGen.eval a b TCGen.B = (c6567 a b) := tc_inv a b (p26309 a b)
theorem p26311 : (c6568 a b) * TCGen.eval a b TCGen.a = (c3953 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25747 a b)) (p25745 a b)) (p4338 a b)) (p26295 a b)) (p26297 a b)) (p26299 a b)) (p26301 a b)) (p26303 a b)) (p26305 a b)) (p26307 a b)) (p26309 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p532 a b)) (p534 a b)) (p25954 a b)) rfl
theorem p26312 : (c3953 a b) * TCGen.eval a b TCGen.A = (c6568 a b) := tc_inv a b (p26311 a b)
theorem p26313 : (c1447 a b) * TCGen.eval a b TCGen.B = (c6569 a b) := rfl
theorem p26314 : (c6569 a b) * TCGen.eval a b TCGen.b = (c1447 a b) := tc_inv a b (p26313 a b)
theorem p26315 : (c6569 a b) * TCGen.eval a b TCGen.a = (c6570 a b) := rfl
theorem p26316 : (c6570 a b) * TCGen.eval a b TCGen.A = (c6569 a b) := tc_inv a b (p26315 a b)
theorem p26317 : (c6570 a b) * TCGen.eval a b TCGen.b = (c6571 a b) := rfl
theorem p26318 : (c6571 a b) * TCGen.eval a b TCGen.B = (c6570 a b) := tc_inv a b (p26317 a b)
theorem p26319 : (c6571 a b) * TCGen.eval a b TCGen.A = (c6572 a b) := rfl
theorem p26320 : (c6572 a b) * TCGen.eval a b TCGen.a = (c6571 a b) := tc_inv a b (p26319 a b)
theorem p26321 : (c6572 a b) * TCGen.eval a b TCGen.B = (c6573 a b) := rfl
theorem p26322 : (c6573 a b) * TCGen.eval a b TCGen.b = (c6572 a b) := tc_inv a b (p26321 a b)
theorem p26323 : (c6573 a b) * TCGen.eval a b TCGen.a = (c6574 a b) := rfl
theorem p26324 : (c6574 a b) * TCGen.eval a b TCGen.A = (c6573 a b) := tc_inv a b (p26323 a b)
theorem p26325 : (c6574 a b) * TCGen.eval a b TCGen.b = (c6575 a b) := rfl
theorem p26326 : (c6575 a b) * TCGen.eval a b TCGen.B = (c6574 a b) := tc_inv a b (p26325 a b)
theorem p26327 : (c6575 a b) * TCGen.eval a b TCGen.A = (c1272 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25747 a b)) (p25745 a b)) (p26313 a b)) (p26315 a b)) (p26317 a b)) (p26319 a b)) (p26321 a b)) (p26323 a b)) (p26325 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25534 a b)) (p6356 a b)) (p3804 a b)) (p3802 a b)) (p25989 a b)) rfl
theorem p26328 : (c1272 a b) * TCGen.eval a b TCGen.a = (c6575 a b) := tc_inv a b (p26327 a b)
theorem p26329 : (c6465 a b) * TCGen.eval a b TCGen.b = (c6576 a b) := rfl
theorem p26331 : (c6576 a b) * TCGen.eval a b TCGen.b = (c6577 a b) := rfl
theorem p26333 : (c6577 a b) * TCGen.eval a b TCGen.b = (c6578 a b) := rfl
theorem p26334 : (c6578 a b) * TCGen.eval a b TCGen.B = (c6577 a b) := tc_inv a b (p26333 a b)
theorem p26335 : (c6578 a b) * TCGen.eval a b TCGen.a = (c6579 a b) := rfl
theorem p26336 : (c6579 a b) * TCGen.eval a b TCGen.A = (c6578 a b) := tc_inv a b (p26335 a b)
theorem p26337 : (c6579 a b) * TCGen.eval a b TCGen.b = (c6580 a b) := rfl
theorem p26338 : (c6580 a b) * TCGen.eval a b TCGen.B = (c6579 a b) := tc_inv a b (p26337 a b)
theorem p26339 : (c6580 a b) * TCGen.eval a b TCGen.b = (c6508 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25747 a b)) (p26071 a b)) (p26185 a b)) (p25960 a b)) (p26329 a b)) (p26331 a b)) (p26333 a b)) (p26335 a b)) (p26337 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p532 a b)) (p25971 a b)) (p6354 a b)) (p25952 a b)) (p26133 a b)) rfl
theorem p26340 : (c6508 a b) * TCGen.eval a b TCGen.B = (c6580 a b) := tc_inv a b (p26339 a b)
theorem p26341 : (c6552 a b) * TCGen.eval a b TCGen.B = (c6581 a b) := rfl
theorem p26343 : (c6581 a b) * TCGen.eval a b TCGen.B = (c6582 a b) := rfl
theorem p26344 : (c6582 a b) * TCGen.eval a b TCGen.b = (c6581 a b) := tc_inv a b (p26343 a b)
theorem p26345 : (c6582 a b) * TCGen.eval a b TCGen.a = (c6583 a b) := rfl
theorem p26346 : (c6583 a b) * TCGen.eval a b TCGen.A = (c6582 a b) := tc_inv a b (p26345 a b)
theorem p26347 : (c6583 a b) * TCGen.eval a b TCGen.B = (c6584 a b) := rfl
theorem p26348 : (c6584 a b) * TCGen.eval a b TCGen.b = (c6583 a b) := tc_inv a b (p26347 a b)
theorem p26349 : (c6584 a b) * TCGen.eval a b TCGen.B = (c6455 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25946 a b)) (p25958 a b)) (p26186 a b)) (p26072 a b)) (p25956 a b)) (p26275 a b)) (p26341 a b)) (p26343 a b)) (p26345 a b)) (p26347 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c204 a b)) (p25534 a b)) (p6355 a b)) (p25970 a b)) (p25916 a b)) (p25914 a b)) rfl
theorem p26350 : (c6455 a b) * TCGen.eval a b TCGen.b = (c6584 a b) := tc_inv a b (p26349 a b)
theorem p26351 : (c6479 a b) * TCGen.eval a b TCGen.a = (c6585 a b) := rfl
theorem p26352 : (c6585 a b) * TCGen.eval a b TCGen.A = (c6479 a b) := tc_inv a b (p26351 a b)
theorem p26354 : (c6488 a b) * TCGen.eval a b TCGen.B = (c6586 a b) := rfl
theorem p26355 : (c6586 a b) * TCGen.eval a b TCGen.b = (c6488 a b) := tc_inv a b (p26354 a b)
theorem p26357 : (c6479 a b) * TCGen.eval a b TCGen.B = (c6587 a b) := rfl
theorem p26360 : (c837 a b) * TCGen.eval a b TCGen.b = (c6588 a b) := rfl
theorem p26361 : (c6588 a b) * TCGen.eval a b TCGen.B = (c837 a b) := tc_inv a b (p26360 a b)
theorem p26363 : (c6490 a b) * TCGen.eval a b TCGen.b = (c6589 a b) := rfl
theorem p26364 : (c6589 a b) * TCGen.eval a b TCGen.B = (c6490 a b) := tc_inv a b (p26363 a b)
theorem p26366 : (c6520 a b) * TCGen.eval a b TCGen.a = (c6456 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c205 a b)) (p534 a b)) (p26161 a b)) (path_step a b (path_nil a b (c205 a b)) (p25916 a b)) rfl
theorem p26367 : (c6520 a b) = (c6481 a b) := tc_col_i a b (p26366 a b) (p26066 a b) rfl
theorem p26368 : (c6481 a b) = (c6520 a b) := tc_sym (p26367 a b)
theorem p26369 : (c6520 a b) = (c6481 a b) := tc_sym (p26368 a b)
theorem p26370 : (c6481 a b) = (c6520 a b) := tc_sym (p26369 a b)
theorem p26371 : (c6533 a b) = (c206 a b) := tc_col a b (p26370 a b) (p26214 a b) (p26162 a b)
theorem p26372 : (c206 a b) = (c6533 a b) := tc_sym (p26371 a b)
theorem p26373 : (c6533 a b) = (c206 a b) := tc_sym (p26372 a b)
theorem p26374 : (c206 a b) = (c6533 a b) := tc_sym (p26373 a b)
theorem p26375 : (c206 a b) * TCGen.eval a b TCGen.a = (c6481 a b) := tc_cong a b (p26374 a b) (p26213 a b) rfl
theorem p26376 : (c6481 a b) * TCGen.eval a b TCGen.A = (c206 a b) := tc_inv a b (p26375 a b)
theorem p26377 : (c206 a b) = (c6533 a b) := tc_sym (p26373 a b)
theorem p26378 : (c3953 a b) = (c6532 a b) := tc_col a b (p26377 a b) (p25954 a b) (p26212 a b)
theorem p26379 : (c6532 a b) = (c3953 a b) := tc_sym (p26378 a b)
theorem p26380 : (c3953 a b) = (c6532 a b) := tc_sym (p26379 a b)
theorem p26381 : (c6568 a b) = (c6531 a b) := tc_col a b (p26380 a b) (p26312 a b) (p26210 a b)
theorem p26382 : (c6531 a b) = (c6568 a b) := tc_sym (p26381 a b)
theorem p26383 : (c6568 a b) = (c6531 a b) := tc_sym (p26382 a b)
theorem p26384 : (c6531 a b) = (c6568 a b) := tc_sym (p26383 a b)
theorem p26385 : (c6531 a b) * TCGen.eval a b TCGen.a = (c3953 a b) := tc_cong a b (p26384 a b) (p26311 a b) rfl
theorem p26386 : (c3953 a b) * TCGen.eval a b TCGen.A = (c6531 a b) := tc_inv a b (p26385 a b)
theorem p26387 : (c6531 a b) = (c6568 a b) := tc_sym (p26383 a b)
theorem p26388 : (c6531 a b) * TCGen.eval a b TCGen.B = (c6567 a b) := tc_cong a b (p26387 a b) (p26310 a b) rfl
theorem p26389 : (c6567 a b) * TCGen.eval a b TCGen.b = (c6531 a b) := tc_inv a b (p26388 a b)
theorem p26390 : (c6481 a b) * TCGen.eval a b TCGen.b = (c6590 a b) := rfl
theorem p26391 : (c6590 a b) * TCGen.eval a b TCGen.B = (c6481 a b) := tc_inv a b (p26390 a b)
theorem p26392 : (c6590 a b) * TCGen.eval a b TCGen.a = (c6591 a b) := rfl
theorem p26394 : (c6591 a b) * TCGen.eval a b TCGen.a = (c6592 a b) := rfl
theorem p26396 : (c6592 a b) * TCGen.eval a b TCGen.b = (c6593 a b) := rfl
theorem p26398 : (c6593 a b) * TCGen.eval a b TCGen.a = (c6594 a b) := rfl
theorem p26400 : (c6594 a b) * TCGen.eval a b TCGen.a = (c6543 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p534 a b)) (p26375 a b)) (p26390 a b)) (p26392 a b)) (p26394 a b)) (p26396 a b)) (p26398 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p25971 a b)) (p6353 a b)) (p26248 a b)) (p26246 a b)) rfl
theorem p26401 : (c6543 a b) * TCGen.eval a b TCGen.A = (c6594 a b) := tc_inv a b (p26400 a b)
theorem p26402 : (c6523 a b) * TCGen.eval a b TCGen.a = (c5589 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p534 a b)) (p26375 a b)) (p26171 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p533 a b)) (p531 a b)) (p25546 a b)) (p25639 a b)) (p25626 a b)) (p21844 a b)) (p21842 a b)) (p21840 a b)) rfl
theorem p26404 : (c207 a b) * TCGen.eval a b TCGen.A = (c6595 a b) := rfl
theorem p26405 : (c6595 a b) * TCGen.eval a b TCGen.a = (c207 a b) := tc_inv a b (p26404 a b)
theorem p26406 : (c207 a b) * TCGen.eval a b TCGen.b = (c3952 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p534 a b)) (p536 a b)) (p26404 a b)) (p26405 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p534 a b)) (p25954 a b)) (p26386 a b)) (p26385 a b)) (p13053 a b)) (p13051 a b)) (p13050 a b)) rfl
theorem p26407 : (c6517 a b) = (c3952 a b) := tc_col a b rfl (p26153 a b) (p26406 a b)
theorem p26408 : (c3952 a b) = (c6517 a b) := tc_sym (p26407 a b)
theorem p26409 : (c6517 a b) = (c3952 a b) := tc_sym (p26408 a b)
theorem p26410 : (c3952 a b) = (c6517 a b) := tc_sym (p26409 a b)
theorem p26411 : (c3953 a b) = (c6518 a b) := tc_col a b (p26410 a b) (p13052 a b) (p26155 a b)
theorem p26412 : (c6518 a b) = (c3953 a b) := tc_sym (p26411 a b)

end BurnsideFiniteness.B24
