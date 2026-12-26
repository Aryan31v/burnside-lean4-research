import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf1

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p6448 : (c717 a b) * TCGen.eval a b TCGen.b = (c2034 a b) := tc_inv a b (p6447 a b)
theorem p6449 : (c152 a b) * TCGen.eval a b TCGen.a = (c2035 a b) := rfl
theorem p6450 : (c2035 a b) * TCGen.eval a b TCGen.A = (c152 a b) := tc_inv a b (p6449 a b)
theorem p6452 : (c2003 a b) * TCGen.eval a b TCGen.a = (c2036 a b) := rfl
theorem p6454 : (c2036 a b) * TCGen.eval a b TCGen.b = (c2037 a b) := rfl
theorem p6456 : (c2037 a b) * TCGen.eval a b TCGen.a = (c2038 a b) := rfl
theorem p6457 : (c2038 a b) * TCGen.eval a b TCGen.A = (c2037 a b) := tc_inv a b (p6456 a b)
theorem p6458 : (c2038 a b) * TCGen.eval a b TCGen.a = (c2039 a b) := rfl
theorem p6459 : (c2039 a b) * TCGen.eval a b TCGen.A = (c2038 a b) := tc_inv a b (p6458 a b)
theorem p6460 : (c2039 a b) * TCGen.eval a b TCGen.a = (c2040 a b) := rfl
theorem p6461 : (c2040 a b) * TCGen.eval a b TCGen.A = (c2039 a b) := tc_inv a b (p6460 a b)
theorem p6462 : (c2040 a b) * TCGen.eval a b TCGen.b = (c2041 a b) := rfl
theorem p6463 : (c2041 a b) * TCGen.eval a b TCGen.B = (c2040 a b) := tc_inv a b (p6462 a b)
theorem p6464 : (c2041 a b) * TCGen.eval a b TCGen.a = (c2031 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c33 a b)) (p77 a b)) (p92 a b)) (p6232 a b)) (p523 a b)) (p6269 a b)) (p6271 a b)) (p6452 a b)) (p6454 a b)) (p6456 a b)) (p6458 a b)) (p6460 a b)) (p6462 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c33 a b)) (p399 a b)) (p1921 a b)) (p6440 a b)) rfl
theorem p6465 : (c2031 a b) * TCGen.eval a b TCGen.A = (c2041 a b) := tc_inv a b (p6464 a b)
theorem p6466 : (c2005 a b) * TCGen.eval a b TCGen.a = (c2042 a b) := rfl
theorem p6468 : (c2042 a b) * TCGen.eval a b TCGen.B = (c2043 a b) := rfl
theorem p6470 : (c2043 a b) * TCGen.eval a b TCGen.a = (c2044 a b) := rfl
theorem p6471 : (c2044 a b) * TCGen.eval a b TCGen.A = (c2043 a b) := tc_inv a b (p6470 a b)
theorem p6472 : (c2044 a b) * TCGen.eval a b TCGen.a = (c2045 a b) := rfl
theorem p6473 : (c2045 a b) * TCGen.eval a b TCGen.A = (c2044 a b) := tc_inv a b (p6472 a b)
theorem p6474 : (c2045 a b) * TCGen.eval a b TCGen.a = (c2046 a b) := rfl
theorem p6475 : (c2046 a b) * TCGen.eval a b TCGen.A = (c2045 a b) := tc_inv a b (p6474 a b)
theorem p6476 : (c2046 a b) * TCGen.eval a b TCGen.B = (c2047 a b) := rfl
theorem p6477 : (c2047 a b) * TCGen.eval a b TCGen.b = (c2046 a b) := tc_inv a b (p6476 a b)
theorem p6478 : (c2047 a b) * TCGen.eval a b TCGen.a = (c717 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c33 a b)) (p77 a b)) (p92 a b)) (p6232 a b)) (p481 a b)) (p6275 a b)) (p6277 a b)) (p6466 a b)) (p6468 a b)) (p6470 a b)) (p6472 a b)) (p6474 a b)) (p6476 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c33 a b)) (p409 a b)) (p1750 a b)) (p2130 a b)) rfl
theorem p6479 : (c717 a b) * TCGen.eval a b TCGen.A = (c2047 a b) := tc_inv a b (p6478 a b)
theorem p6480 : (c39 a b) * TCGen.eval a b TCGen.a = (c2048 a b) := rfl
theorem p6481 : (c2048 a b) * TCGen.eval a b TCGen.A = (c39 a b) := tc_inv a b (p6480 a b)
theorem p6482 : (c2048 a b) * TCGen.eval a b TCGen.b = (c2049 a b) := rfl
theorem p6483 : (c2049 a b) * TCGen.eval a b TCGen.B = (c2048 a b) := tc_inv a b (p6482 a b)
theorem p6484 : (c2049 a b) * TCGen.eval a b TCGen.b = (c2050 a b) := rfl
theorem p6485 : (c2050 a b) * TCGen.eval a b TCGen.B = (c2049 a b) := tc_inv a b (p6484 a b)
theorem p6486 : (c2050 a b) * TCGen.eval a b TCGen.a = (c2051 a b) := rfl
theorem p6487 : (c2051 a b) * TCGen.eval a b TCGen.A = (c2050 a b) := tc_inv a b (p6486 a b)
theorem p6488 : (c2051 a b) * TCGen.eval a b TCGen.a = (c2052 a b) := rfl
theorem p6489 : (c2052 a b) * TCGen.eval a b TCGen.A = (c2051 a b) := tc_inv a b (p6488 a b)
theorem p6490 : (c2052 a b) * TCGen.eval a b TCGen.b = (c2053 a b) := rfl
theorem p6491 : (c2053 a b) * TCGen.eval a b TCGen.B = (c2052 a b) := tc_inv a b (p6490 a b)
theorem p6492 : (c2053 a b) * TCGen.eval a b TCGen.b = (c2054 a b) := rfl
theorem p6493 : (c2054 a b) * TCGen.eval a b TCGen.B = (c2053 a b) := tc_inv a b (p6492 a b)
theorem p6494 : (c2054 a b) * TCGen.eval a b TCGen.a = (c151 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c33 a b)) (p77 a b)) (p92 a b)) (p94 a b)) (p96 a b)) (p98 a b)) (p6480 a b)) (p6482 a b)) (p6484 a b)) (p6486 a b)) (p6488 a b)) (p6490 a b)) (p6492 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c33 a b)) (p399 a b)) (p397 a b)) (p395 a b)) rfl
theorem p6495 : (c151 a b) * TCGen.eval a b TCGen.A = (c2054 a b) := tc_inv a b (p6494 a b)
theorem p6496 : (c2048 a b) * TCGen.eval a b TCGen.B = (c2055 a b) := rfl
theorem p6497 : (c2055 a b) * TCGen.eval a b TCGen.b = (c2048 a b) := tc_inv a b (p6496 a b)
theorem p6498 : (c2055 a b) * TCGen.eval a b TCGen.B = (c2056 a b) := rfl
theorem p6499 : (c2056 a b) * TCGen.eval a b TCGen.b = (c2055 a b) := tc_inv a b (p6498 a b)
theorem p6500 : (c2056 a b) * TCGen.eval a b TCGen.a = (c2057 a b) := rfl
theorem p6502 : (c2057 a b) * TCGen.eval a b TCGen.a = (c2058 a b) := rfl
theorem p6504 : (c2058 a b) * TCGen.eval a b TCGen.B = (c2059 a b) := rfl
theorem p6506 : (c2059 a b) * TCGen.eval a b TCGen.B = (c2054 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c33 a b)) (p77 a b)) (p92 a b)) (p106 a b)) (p6291 a b)) (p98 a b)) (p6480 a b)) (p6496 a b)) (p6498 a b)) (p6500 a b)) (p6502 a b)) (p6504 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c33 a b)) (p409 a b)) (p6419 a b)) (p395 a b)) (p6495 a b)) rfl
theorem p6507 : (c2054 a b) * TCGen.eval a b TCGen.b = (c2059 a b) := tc_inv a b (p6506 a b)
theorem p6508 : (c972 a b) * TCGen.eval a b TCGen.b = (c2060 a b) := rfl
theorem p6509 : (c2060 a b) * TCGen.eval a b TCGen.B = (c972 a b) := tc_inv a b (p6508 a b)
theorem p6510 : (c2060 a b) * TCGen.eval a b TCGen.a = (c2061 a b) := rfl
theorem p6511 : (c2061 a b) * TCGen.eval a b TCGen.A = (c2060 a b) := tc_inv a b (p6510 a b)
theorem p6512 : (c2061 a b) * TCGen.eval a b TCGen.b = (c2062 a b) := rfl
theorem p6513 : (c2062 a b) * TCGen.eval a b TCGen.B = (c2061 a b) := tc_inv a b (p6512 a b)
theorem p6514 : (c2062 a b) * TCGen.eval a b TCGen.A = (c2063 a b) := rfl
theorem p6515 : (c2063 a b) * TCGen.eval a b TCGen.a = (c2062 a b) := tc_inv a b (p6514 a b)
theorem p6516 : (c2063 a b) * TCGen.eval a b TCGen.b = (c2064 a b) := rfl
theorem p6517 : (c2064 a b) * TCGen.eval a b TCGen.B = (c2063 a b) := tc_inv a b (p6516 a b)
theorem p6518 : (c2064 a b) * TCGen.eval a b TCGen.a = (c2065 a b) := rfl
theorem p6519 : (c2065 a b) * TCGen.eval a b TCGen.A = (c2064 a b) := tc_inv a b (p6518 a b)
theorem p6520 : (c2065 a b) * TCGen.eval a b TCGen.b = (c950 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c33 a b)) (p77 a b)) (p91 a b)) (p87 a b)) (p605 a b)) (p1696 a b)) (p2913 a b)) (p2915 a b)) (p6508 a b)) (p6510 a b)) (p6512 a b)) (p6514 a b)) (p6516 a b)) (p6518 a b)) (path_step a b (path_step a b (path_nil a b (c33 a b)) (p399 a b)) (p2831 a b)) rfl
theorem p6521 : (c950 a b) * TCGen.eval a b TCGen.B = (c2065 a b) := tc_inv a b (p6520 a b)
theorem p6522 : (c1265 a b) * TCGen.eval a b TCGen.B = (c2066 a b) := rfl
theorem p6523 : (c2066 a b) * TCGen.eval a b TCGen.b = (c1265 a b) := tc_inv a b (p6522 a b)
theorem p6524 : (c2066 a b) * TCGen.eval a b TCGen.a = (c2067 a b) := rfl
theorem p6525 : (c2067 a b) * TCGen.eval a b TCGen.A = (c2066 a b) := tc_inv a b (p6524 a b)
theorem p6526 : (c2067 a b) * TCGen.eval a b TCGen.b = (c2068 a b) := rfl
theorem p6527 : (c2068 a b) * TCGen.eval a b TCGen.B = (c2067 a b) := tc_inv a b (p6526 a b)
theorem p6528 : (c2068 a b) * TCGen.eval a b TCGen.A = (c2069 a b) := rfl
theorem p6529 : (c2069 a b) * TCGen.eval a b TCGen.a = (c2068 a b) := tc_inv a b (p6528 a b)
theorem p6530 : (c2069 a b) * TCGen.eval a b TCGen.B = (c2070 a b) := rfl
theorem p6531 : (c2070 a b) * TCGen.eval a b TCGen.b = (c2069 a b) := tc_inv a b (p6530 a b)
theorem p6532 : (c2070 a b) * TCGen.eval a b TCGen.a = (c2071 a b) := rfl
theorem p6533 : (c2071 a b) * TCGen.eval a b TCGen.A = (c2070 a b) := tc_inv a b (p6532 a b)
theorem p6534 : (c2071 a b) * TCGen.eval a b TCGen.b = (c658 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c33 a b)) (p77 a b)) (p91 a b)) (p87 a b)) (p185 a b)) (p606 a b)) (p3779 a b)) (p3777 a b)) (p6522 a b)) (p6524 a b)) (p6526 a b)) (p6528 a b)) (p6530 a b)) (p6532 a b)) (path_step a b (path_step a b (path_nil a b (c33 a b)) (p409 a b)) (p1964 a b)) rfl
theorem p6535 : (c658 a b) * TCGen.eval a b TCGen.B = (c2071 a b) := tc_inv a b (p6534 a b)
theorem p6536 : (c949 a b) * TCGen.eval a b TCGen.b = (c2072 a b) := rfl
theorem p6538 : (c2072 a b) * TCGen.eval a b TCGen.a = (c1308 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c35 a b)) (p88 a b)) (p30 a b)) (p311 a b)) (p2583 a b)) (p2829 a b)) (p6536 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c35 a b)) (p185 a b)) (p172 a b)) (p169 a b)) (p3551 a b)) (p3910 a b)) rfl
theorem p6539 : (c1308 a b) * TCGen.eval a b TCGen.A = (c2072 a b) := tc_inv a b (p6538 a b)
theorem p6540 : (c901 a b) * TCGen.eval a b TCGen.a = (c2073 a b) := rfl
theorem p6541 : (c2073 a b) * TCGen.eval a b TCGen.A = (c901 a b) := tc_inv a b (p6540 a b)
theorem p6542 : (c2073 a b) * TCGen.eval a b TCGen.b = (c2074 a b) := rfl
theorem p6543 : (c2074 a b) * TCGen.eval a b TCGen.B = (c2073 a b) := tc_inv a b (p6542 a b)
theorem p6544 : (c2074 a b) * TCGen.eval a b TCGen.a = (c2075 a b) := rfl
theorem p6545 : (c2075 a b) * TCGen.eval a b TCGen.A = (c2074 a b) := tc_inv a b (p6544 a b)
theorem p6546 : (c2075 a b) * TCGen.eval a b TCGen.a = (c459 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c35 a b)) (p88 a b)) (p30 a b)) (p2640 a b)) (p1903 a b)) (p2663 a b)) (p2665 a b)) (p6540 a b)) (p6542 a b)) (p6544 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c35 a b)) (p185 a b)) (p172 a b)) (p169 a b)) (p3548 a b)) (p1255 a b)) (p1253 a b)) rfl
theorem p6547 : (c459 a b) * TCGen.eval a b TCGen.A = (c2075 a b) := tc_inv a b (p6546 a b)
theorem p6548 : (c334 a b) * TCGen.eval a b TCGen.a = (c2076 a b) := rfl
theorem p6550 : (c2076 a b) * TCGen.eval a b TCGen.B = (c2077 a b) := rfl
theorem p6552 : (c2077 a b) * TCGen.eval a b TCGen.a = (c2078 a b) := rfl
theorem p6554 : (c2078 a b) * TCGen.eval a b TCGen.a = (c2079 a b) := rfl
theorem p6555 : (c2079 a b) * TCGen.eval a b TCGen.A = (c2078 a b) := tc_inv a b (p6554 a b)
theorem p6556 : (c2079 a b) * TCGen.eval a b TCGen.a = (c2080 a b) := rfl
theorem p6557 : (c2080 a b) * TCGen.eval a b TCGen.A = (c2079 a b) := tc_inv a b (p6556 a b)
theorem p6558 : (c2080 a b) * TCGen.eval a b TCGen.B = (c2081 a b) := rfl
theorem p6559 : (c2081 a b) * TCGen.eval a b TCGen.b = (c2080 a b) := tc_inv a b (p6558 a b)
theorem p6560 : (c2081 a b) * TCGen.eval a b TCGen.a = (c1035 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c35 a b)) (p88 a b)) (p30 a b)) (p2640 a b)) (p364 a b)) (p2646 a b)) (p873 a b)) (p6548 a b)) (p6550 a b)) (p6552 a b)) (p6554 a b)) (p6556 a b)) (p6558 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c35 a b)) (p605 a b)) (p2911 a b)) (p3078 a b)) rfl
theorem p6561 : (c1035 a b) * TCGen.eval a b TCGen.A = (c2081 a b) := tc_inv a b (p6560 a b)
theorem p6562 : (c1103 a b) * TCGen.eval a b TCGen.b = (c2082 a b) := rfl
theorem p6564 : (c2082 a b) * TCGen.eval a b TCGen.b = (c2083 a b) := rfl
theorem p6566 : (c2083 a b) * TCGen.eval a b TCGen.a = (c2084 a b) := rfl
theorem p6568 : (c2084 a b) * TCGen.eval a b TCGen.a = (c2085 a b) := rfl
theorem p6569 : (c2085 a b) * TCGen.eval a b TCGen.A = (c2084 a b) := tc_inv a b (p6568 a b)
theorem p6570 : (c2085 a b) * TCGen.eval a b TCGen.b = (c2086 a b) := rfl
theorem p6571 : (c2086 a b) * TCGen.eval a b TCGen.B = (c2085 a b) := tc_inv a b (p6570 a b)
theorem p6572 : (c2086 a b) * TCGen.eval a b TCGen.b = (c2087 a b) := rfl
theorem p6573 : (c2087 a b) * TCGen.eval a b TCGen.B = (c2086 a b) := tc_inv a b (p6572 a b)
theorem p6574 : (c2087 a b) * TCGen.eval a b TCGen.a = (c598 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c35 a b)) (p88 a b)) (p30 a b)) (p311 a b)) (p313 a b)) (p2715 a b)) (p3273 a b)) (p6562 a b)) (p6564 a b)) (p6566 a b)) (p6568 a b)) (p6570 a b)) (p6572 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c35 a b)) (p185 a b)) (p3601 a b)) (p3607 a b)) rfl
theorem p6575 : (c598 a b) * TCGen.eval a b TCGen.A = (c2087 a b) := tc_inv a b (p6574 a b)
theorem p6576 : (c1103 a b) * TCGen.eval a b TCGen.B = (c2088 a b) := rfl
theorem p6578 : (c2088 a b) * TCGen.eval a b TCGen.B = (c2089 a b) := rfl
theorem p6580 : (c2089 a b) * TCGen.eval a b TCGen.a = (c2090 a b) := rfl
theorem p6582 : (c2090 a b) * TCGen.eval a b TCGen.a = (c2091 a b) := rfl
theorem p6583 : (c2091 a b) * TCGen.eval a b TCGen.A = (c2090 a b) := tc_inv a b (p6582 a b)
theorem p6584 : (c2091 a b) * TCGen.eval a b TCGen.B = (c2092 a b) := rfl
theorem p6585 : (c2092 a b) * TCGen.eval a b TCGen.b = (c2091 a b) := tc_inv a b (p6584 a b)
theorem p6586 : (c2092 a b) * TCGen.eval a b TCGen.B = (c2087 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c35 a b)) (p88 a b)) (p30 a b)) (p32 a b)) (p2688 a b)) (p2715 a b)) (p3273 a b)) (p6576 a b)) (p6578 a b)) (p6580 a b)) (p6582 a b)) (p6584 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c35 a b)) (p605 a b)) (p603 a b)) (p3607 a b)) (p6575 a b)) rfl
theorem p6587 : (c2087 a b) * TCGen.eval a b TCGen.b = (c2092 a b) := tc_inv a b (p6586 a b)
theorem p6588 : (c677 a b) * TCGen.eval a b TCGen.b = (c2093 a b) := rfl
theorem p6589 : (c2093 a b) * TCGen.eval a b TCGen.B = (c677 a b) := tc_inv a b (p6588 a b)
theorem p6590 : (c2093 a b) * TCGen.eval a b TCGen.a = (c2094 a b) := rfl
theorem p6592 : (c2094 a b) * TCGen.eval a b TCGen.a = (c2095 a b) := rfl
theorem p6593 : (c2095 a b) * TCGen.eval a b TCGen.A = (c2094 a b) := tc_inv a b (p6592 a b)
theorem p6594 : (c2095 a b) * TCGen.eval a b TCGen.b = (c914 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p6232 a b)) (p482 a b)) (p409 a b)) (p1964 a b)) (p6247 a b)) (p6588 a b)) (p6590 a b)) (p6592 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p106 a b)) (p1953 a b)) (p6265 a b)) rfl
theorem p6595 : (c914 a b) * TCGen.eval a b TCGen.B = (c2095 a b) := tc_inv a b (p6594 a b)
theorem p6596 : (c967 a b) * TCGen.eval a b TCGen.B = (c2096 a b) := rfl
theorem p6597 : (c2096 a b) * TCGen.eval a b TCGen.b = (c967 a b) := tc_inv a b (p6596 a b)
theorem p6598 : (c2096 a b) * TCGen.eval a b TCGen.a = (c2097 a b) := rfl
theorem p6599 : (c2097 a b) * TCGen.eval a b TCGen.A = (c2096 a b) := tc_inv a b (p6598 a b)
theorem p6600 : (c2097 a b) * TCGen.eval a b TCGen.a = (c2098 a b) := rfl
theorem p6601 : (c2098 a b) * TCGen.eval a b TCGen.A = (c2097 a b) := tc_inv a b (p6600 a b)
theorem p6602 : (c2098 a b) * TCGen.eval a b TCGen.B = (c604 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p6232 a b)) (p482 a b)) (p399 a b)) (p2831 a b)) (p6250 a b)) (p6596 a b)) (p6598 a b)) (p6600 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p94 a b)) (p6253 a b)) (p1833 a b)) rfl
theorem p6603 : (c604 a b) * TCGen.eval a b TCGen.b = (c2098 a b) := tc_inv a b (p6602 a b)
theorem p6604 : (c199 a b) * TCGen.eval a b TCGen.b = (c185 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p6232 a b)) (p523 a b)) (p1762 a b)) (p1761 a b)) (p521 a b)) (p519 a b)) (p518 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p6232 a b)) (p481 a b)) (p2672 a b)) (p2671 a b)) rfl
theorem p6605 : (c199 a b) = (c184 a b) := tc_col_i a b (p6604 a b) (p479 a b) rfl
theorem p6606 : (c184 a b) = (c199 a b) := tc_sym (p6605 a b)
theorem p6607 : (c199 a b) = (c184 a b) := tc_sym (p6606 a b)
theorem p6608 : (c184 a b) = (c199 a b) := tc_sym (p6607 a b)
theorem p6609 : (c365 a b) = (c359 a b) := tc_col a b (p6608 a b) (p6262 a b) (p6259 a b)
theorem p6610 : (c359 a b) = (c365 a b) := tc_sym (p6609 a b)
theorem p6611 : (c365 a b) = (c359 a b) := tc_sym (p6610 a b)
theorem p6612 : (c184 a b) = (c199 a b) := tc_sym (p6607 a b)
theorem p6613 : (c183 a b) = (c198 a b) := tc_col a b (p6612 a b) (p477 a b) (p519 a b)
theorem p6614 : (c198 a b) = (c183 a b) := tc_sym (p6613 a b)
theorem p6615 : (c184 a b) = (c199 a b) := tc_sym (p6607 a b)
theorem p6616 : (c184 a b) * TCGen.eval a b TCGen.B = (c200 a b) := tc_cong a b (p6615 a b) (p520 a b) rfl
theorem p6617 : (c200 a b) * TCGen.eval a b TCGen.b = (c184 a b) := tc_inv a b (p6616 a b)
theorem p6618 : (c359 a b) = (c365 a b) := tc_sym (p6611 a b)
theorem p6619 : (c360 a b) = (c366 a b) := tc_col a b (p6618 a b) (p936 a b) (p950 a b)
theorem p6620 : (c366 a b) = (c360 a b) := tc_sym (p6619 a b)
theorem p6621 : (c359 a b) = (c365 a b) := tc_sym (p6611 a b)
theorem p6622 : (c359 a b) * TCGen.eval a b TCGen.A = (c184 a b) := tc_cong a b (p6621 a b) (p6263 a b) rfl
theorem p6623 : (c184 a b) * TCGen.eval a b TCGen.a = (c359 a b) := tc_inv a b (p6622 a b)
theorem p6624 : (c183 a b) = (c198 a b) := tc_sym (p6614 a b)
theorem p6625 : (c182 a b) = (c197 a b) := tc_col a b (p6624 a b) (p475 a b) (p517 a b)
theorem p6626 : (c197 a b) = (c182 a b) := tc_sym (p6625 a b)
theorem p6627 : (c360 a b) = (c366 a b) := tc_sym (p6620 a b)
theorem p6628 : (c360 a b) * TCGen.eval a b TCGen.B = (c367 a b) := tc_cong a b (p6627 a b) (p952 a b) rfl
theorem p6629 : (c367 a b) * TCGen.eval a b TCGen.b = (c360 a b) := tc_inv a b (p6628 a b)
theorem p6630 : (c182 a b) = (c197 a b) := tc_sym (p6626 a b)
theorem p6631 : (c182 a b) * TCGen.eval a b TCGen.b = (c196 a b) := tc_cong a b (p6630 a b) (p515 a b) rfl
theorem p6632 : (c196 a b) * TCGen.eval a b TCGen.B = (c182 a b) := tc_inv a b (p6631 a b)
theorem p6633 : (c359 a b) * TCGen.eval a b TCGen.b = (c2099 a b) := rfl
theorem p6634 : (c2099 a b) * TCGen.eval a b TCGen.B = (c359 a b) := tc_inv a b (p6633 a b)
theorem p6635 : (c2099 a b) * TCGen.eval a b TCGen.b = (c2100 a b) := rfl
theorem p6636 : (c2100 a b) * TCGen.eval a b TCGen.B = (c2099 a b) := tc_inv a b (p6635 a b)
theorem p6637 : (c2100 a b) * TCGen.eval a b TCGen.a = (c2101 a b) := rfl
theorem p6638 : (c2101 a b) * TCGen.eval a b TCGen.A = (c2100 a b) := tc_inv a b (p6637 a b)
theorem p6639 : (c2101 a b) * TCGen.eval a b TCGen.b = (c2102 a b) := rfl
theorem p6640 : (c2102 a b) * TCGen.eval a b TCGen.B = (c2101 a b) := tc_inv a b (p6639 a b)
theorem p6641 : (c2102 a b) * TCGen.eval a b TCGen.b = (c2006 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p6232 a b)) (p523 a b)) (p6617 a b)) (p6623 a b)) (p6633 a b)) (p6635 a b)) (p6637 a b)) (p6639 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p106 a b)) (p6291 a b)) (p6281 a b)) rfl
theorem p6642 : (c2006 a b) * TCGen.eval a b TCGen.B = (c2102 a b) := tc_inv a b (p6641 a b)
theorem p6643 : (c359 a b) * TCGen.eval a b TCGen.B = (c2103 a b) := rfl
theorem p6644 : (c2103 a b) * TCGen.eval a b TCGen.b = (c359 a b) := tc_inv a b (p6643 a b)
theorem p6645 : (c2103 a b) * TCGen.eval a b TCGen.B = (c2104 a b) := rfl
theorem p6646 : (c2104 a b) * TCGen.eval a b TCGen.b = (c2103 a b) := tc_inv a b (p6645 a b)
theorem p6647 : (c2104 a b) * TCGen.eval a b TCGen.a = (c2105 a b) := rfl
theorem p6649 : (c2105 a b) * TCGen.eval a b TCGen.B = (c2106 a b) := rfl
theorem p6650 : (c2106 a b) * TCGen.eval a b TCGen.b = (c2105 a b) := tc_inv a b (p6649 a b)
theorem p6651 : (c2106 a b) * TCGen.eval a b TCGen.B = (c2006 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p6232 a b)) (p481 a b)) (p479 a b)) (p6623 a b)) (p6643 a b)) (p6645 a b)) (p6647 a b)) (p6649 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p94 a b)) (p96 a b)) (p6281 a b)) rfl
theorem p6652 : (c2006 a b) * TCGen.eval a b TCGen.b = (c2106 a b) := tc_inv a b (p6651 a b)
theorem p6653 : (c1985 a b) * TCGen.eval a b TCGen.a = (c2107 a b) := rfl
theorem p6654 : (c2107 a b) * TCGen.eval a b TCGen.A = (c1985 a b) := tc_inv a b (p6653 a b)
theorem p6655 : (c2107 a b) * TCGen.eval a b TCGen.b = (c903 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p6232 a b)) (p482 a b)) (p409 a b)) (p1750 a b)) (p1749 a b)) (p1964 a b)) (p6160 a b)) (p6162 a b)) (p6163 a b)) (p6653 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p6232 a b)) (p481 a b)) (p2672 a b)) (p2670 a b)) (p2669 a b)) rfl
theorem p6656 : (c903 a b) * TCGen.eval a b TCGen.B = (c2107 a b) := tc_inv a b (p6655 a b)
theorem p6657 : (c2035 a b) * TCGen.eval a b TCGen.a = (c2108 a b) := rfl
theorem p6658 : (c2108 a b) * TCGen.eval a b TCGen.A = (c2035 a b) := tc_inv a b (p6657 a b)
theorem p6659 : (c2108 a b) * TCGen.eval a b TCGen.b = (c2109 a b) := rfl
theorem p6661 : (c2109 a b) * TCGen.eval a b TCGen.b = (c2110 a b) := rfl
theorem p6663 : (c2110 a b) * TCGen.eval a b TCGen.a = (c2111 a b) := rfl
theorem p6665 : (c2111 a b) * TCGen.eval a b TCGen.a = (c2112 a b) := rfl
theorem p6666 : (c2112 a b) * TCGen.eval a b TCGen.A = (c2111 a b) := tc_inv a b (p6665 a b)
theorem p6667 : (c2112 a b) * TCGen.eval a b TCGen.b = (c2113 a b) := rfl
theorem p6668 : (c2113 a b) * TCGen.eval a b TCGen.B = (c2112 a b) := tc_inv a b (p6667 a b)
theorem p6669 : (c2113 a b) * TCGen.eval a b TCGen.b = (c2114 a b) := rfl
theorem p6670 : (c2114 a b) * TCGen.eval a b TCGen.B = (c2113 a b) := tc_inv a b (p6669 a b)
theorem p6671 : (c2114 a b) * TCGen.eval a b TCGen.a = (c2006 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p6232 a b)) (p482 a b)) (p409 a b)) (p6419 a b)) (p6449 a b)) (p6657 a b)) (p6659 a b)) (p6661 a b)) (p6663 a b)) (p6665 a b)) (p6667 a b)) (p6669 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p106 a b)) (p6291 a b)) (p6281 a b)) rfl
theorem p6672 : (c2006 a b) * TCGen.eval a b TCGen.A = (c2114 a b) := tc_inv a b (p6671 a b)
theorem p6673 : (c2065 a b) * TCGen.eval a b TCGen.a = (c2115 a b) := rfl
theorem p6674 : (c2115 a b) * TCGen.eval a b TCGen.A = (c2065 a b) := tc_inv a b (p6673 a b)
theorem p6675 : (c2115 a b) * TCGen.eval a b TCGen.B = (c595 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p6232 a b)) (p482 a b)) (p399 a b)) (p1921 a b)) (p1920 a b)) (p2831 a b)) (p6521 a b)) (p6519 a b)) (p6518 a b)) (p6673 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p6232 a b)) (p523 a b)) (p1762 a b)) (p1760 a b)) (p1759 a b)) rfl
theorem p6676 : (c595 a b) * TCGen.eval a b TCGen.b = (c2115 a b) := tc_inv a b (p6675 a b)
theorem p6677 : (c2108 a b) * TCGen.eval a b TCGen.B = (c2116 a b) := rfl
theorem p6679 : (c2116 a b) * TCGen.eval a b TCGen.B = (c2117 a b) := rfl
theorem p6681 : (c2117 a b) * TCGen.eval a b TCGen.a = (c2118 a b) := rfl
theorem p6683 : (c2118 a b) * TCGen.eval a b TCGen.a = (c2119 a b) := rfl
theorem p6684 : (c2119 a b) * TCGen.eval a b TCGen.A = (c2118 a b) := tc_inv a b (p6683 a b)
theorem p6685 : (c2119 a b) * TCGen.eval a b TCGen.B = (c2120 a b) := rfl
theorem p6686 : (c2120 a b) * TCGen.eval a b TCGen.b = (c2119 a b) := tc_inv a b (p6685 a b)
theorem p6687 : (c2120 a b) * TCGen.eval a b TCGen.B = (c2114 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p6232 a b)) (p482 a b)) (p399 a b)) (p397 a b)) (p6449 a b)) (p6657 a b)) (p6677 a b)) (p6679 a b)) (p6681 a b)) (p6683 a b)) (p6685 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p94 a b)) (p96 a b)) (p6281 a b)) (p6672 a b)) rfl
theorem p6688 : (c2114 a b) * TCGen.eval a b TCGen.b = (c2120 a b) := tc_inv a b (p6687 a b)
theorem p6689 : (c2002 a b) * TCGen.eval a b TCGen.B = (c2121 a b) := rfl
theorem p6690 : (c2121 a b) * TCGen.eval a b TCGen.b = (c2002 a b) := tc_inv a b (p6689 a b)
theorem p6691 : (c2121 a b) * TCGen.eval a b TCGen.a = (c2122 a b) := rfl
theorem p6692 : (c2122 a b) * TCGen.eval a b TCGen.A = (c2121 a b) := tc_inv a b (p6691 a b)
theorem p6693 : (c2122 a b) * TCGen.eval a b TCGen.b = (c2123 a b) := rfl
theorem p6694 : (c2123 a b) * TCGen.eval a b TCGen.B = (c2122 a b) := tc_inv a b (p6693 a b)
theorem p6695 : (c2123 a b) * TCGen.eval a b TCGen.a = (c2124 a b) := rfl
theorem p6696 : (c2124 a b) * TCGen.eval a b TCGen.A = (c2123 a b) := tc_inv a b (p6695 a b)
theorem p6697 : (c2124 a b) * TCGen.eval a b TCGen.B = (c2125 a b) := rfl
theorem p6698 : (c2125 a b) * TCGen.eval a b TCGen.b = (c2124 a b) := tc_inv a b (p6697 a b)
theorem p6699 : (c2125 a b) * TCGen.eval a b TCGen.a = (c2126 a b) := rfl
theorem p6700 : (c2126 a b) * TCGen.eval a b TCGen.A = (c2125 a b) := tc_inv a b (p6699 a b)
theorem p6701 : (c2126 a b) * TCGen.eval a b TCGen.b = (c2127 a b) := rfl
theorem p6702 : (c2127 a b) * TCGen.eval a b TCGen.B = (c2126 a b) := tc_inv a b (p6701 a b)
theorem p6703 : (c2127 a b) * TCGen.eval a b TCGen.a = (c2128 a b) := rfl
theorem p6704 : (c2128 a b) * TCGen.eval a b TCGen.A = (c2127 a b) := tc_inv a b (p6703 a b)
theorem p6705 : (c2128 a b) * TCGen.eval a b TCGen.B = (c2129 a b) := rfl
theorem p6706 : (c2129 a b) * TCGen.eval a b TCGen.b = (c2128 a b) := tc_inv a b (p6705 a b)
theorem p6707 : (c2129 a b) * TCGen.eval a b TCGen.a = (c2021 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p6232 a b)) (p523 a b)) (p6269 a b)) (p6689 a b)) (p6691 a b)) (p6693 a b)) (p6695 a b)) (p6697 a b)) (p6699 a b)) (p6701 a b)) (p6703 a b)) (p6705 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p94 a b)) (p6253 a b)) (p6370 a b)) rfl
theorem p6708 : (c2021 a b) * TCGen.eval a b TCGen.A = (c2129 a b) := tc_inv a b (p6707 a b)
theorem p6709 : (c2115 a b) * TCGen.eval a b TCGen.a = (c2130 a b) := rfl
theorem p6711 : (c2130 a b) * TCGen.eval a b TCGen.b = (c2131 a b) := rfl
theorem p6713 : (c2131 a b) * TCGen.eval a b TCGen.A = (c2132 a b) := rfl
theorem p6714 : (c2132 a b) * TCGen.eval a b TCGen.a = (c2131 a b) := tc_inv a b (p6713 a b)
theorem p6715 : (c2132 a b) * TCGen.eval a b TCGen.b = (c2133 a b) := rfl
theorem p6716 : (c2133 a b) * TCGen.eval a b TCGen.B = (c2132 a b) := tc_inv a b (p6715 a b)
theorem p6717 : (c2133 a b) * TCGen.eval a b TCGen.a = (c2134 a b) := rfl
theorem p6718 : (c2134 a b) * TCGen.eval a b TCGen.A = (c2133 a b) := tc_inv a b (p6717 a b)
theorem p6719 : (c2134 a b) * TCGen.eval a b TCGen.b = (c2135 a b) := rfl
theorem p6720 : (c2135 a b) * TCGen.eval a b TCGen.B = (c2134 a b) := tc_inv a b (p6719 a b)
theorem p6721 : (c2135 a b) * TCGen.eval a b TCGen.A = (c2136 a b) := rfl
theorem p6722 : (c2136 a b) * TCGen.eval a b TCGen.a = (c2135 a b) := tc_inv a b (p6721 a b)
theorem p6723 : (c2136 a b) * TCGen.eval a b TCGen.b = (c1035 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p6232 a b)) (p523 a b)) (p1762 a b)) (p6676 a b)) (p6709 a b)) (p6711 a b)) (p6713 a b)) (p6715 a b)) (p6717 a b)) (p6719 a b)) (p6721 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p106 a b)) (p6146 a b)) (p6267 a b)) (p3078 a b)) rfl
theorem p6724 : (c1035 a b) * TCGen.eval a b TCGen.B = (c2136 a b) := tc_inv a b (p6723 a b)
theorem p6725 : (c595 a b) * TCGen.eval a b TCGen.B = (c2137 a b) := rfl
theorem p6726 : (c2137 a b) * TCGen.eval a b TCGen.b = (c595 a b) := tc_inv a b (p6725 a b)
theorem p6727 : (c2137 a b) * TCGen.eval a b TCGen.a = (c2138 a b) := rfl
theorem p6728 : (c2138 a b) * TCGen.eval a b TCGen.A = (c2137 a b) := tc_inv a b (p6727 a b)
theorem p6729 : (c2138 a b) * TCGen.eval a b TCGen.b = (c2139 a b) := rfl
theorem p6730 : (c2139 a b) * TCGen.eval a b TCGen.B = (c2138 a b) := tc_inv a b (p6729 a b)
theorem p6731 : (c2139 a b) * TCGen.eval a b TCGen.A = (c2140 a b) := rfl
theorem p6732 : (c2140 a b) * TCGen.eval a b TCGen.a = (c2139 a b) := tc_inv a b (p6731 a b)
theorem p6733 : (c2140 a b) * TCGen.eval a b TCGen.B = (c2141 a b) := rfl
theorem p6734 : (c2141 a b) * TCGen.eval a b TCGen.b = (c2140 a b) := tc_inv a b (p6733 a b)
theorem p6735 : (c2141 a b) * TCGen.eval a b TCGen.a = (c2142 a b) := rfl
theorem p6736 : (c2142 a b) * TCGen.eval a b TCGen.A = (c2141 a b) := tc_inv a b (p6735 a b)
theorem p6737 : (c2142 a b) * TCGen.eval a b TCGen.b = (c2143 a b) := rfl
theorem p6738 : (c2143 a b) * TCGen.eval a b TCGen.B = (c2142 a b) := tc_inv a b (p6737 a b)
theorem p6739 : (c2143 a b) * TCGen.eval a b TCGen.A = (c2144 a b) := rfl
theorem p6740 : (c2144 a b) * TCGen.eval a b TCGen.a = (c2143 a b) := tc_inv a b (p6739 a b)
theorem p6741 : (c2144 a b) * TCGen.eval a b TCGen.B = (c2145 a b) := rfl
theorem p6742 : (c2145 a b) * TCGen.eval a b TCGen.b = (c2144 a b) := tc_inv a b (p6741 a b)
theorem p6743 : (c2145 a b) * TCGen.eval a b TCGen.a = (c1999 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p6232 a b)) (p523 a b)) (p1762 a b)) (p6725 a b)) (p6727 a b)) (p6729 a b)) (p6731 a b)) (p6733 a b)) (p6735 a b)) (p6737 a b)) (p6739 a b)) (p6741 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p94 a b)) (p6090 a b)) (p6327 a b)) rfl
theorem p6744 : (c1999 a b) * TCGen.eval a b TCGen.A = (c2145 a b) := tc_inv a b (p6743 a b)
theorem p6745 : (c2004 a b) * TCGen.eval a b TCGen.b = (c2146 a b) := rfl
theorem p6746 : (c2146 a b) * TCGen.eval a b TCGen.B = (c2004 a b) := tc_inv a b (p6745 a b)
theorem p6747 : (c2146 a b) * TCGen.eval a b TCGen.b = (c2147 a b) := rfl
theorem p6748 : (c2147 a b) * TCGen.eval a b TCGen.B = (c2146 a b) := tc_inv a b (p6747 a b)
theorem p6749 : (c2147 a b) * TCGen.eval a b TCGen.b = (c2148 a b) := rfl
theorem p6750 : (c2148 a b) * TCGen.eval a b TCGen.B = (c2147 a b) := tc_inv a b (p6749 a b)
theorem p6751 : (c2148 a b) * TCGen.eval a b TCGen.a = (c2149 a b) := rfl
theorem p6752 : (c2149 a b) * TCGen.eval a b TCGen.A = (c2148 a b) := tc_inv a b (p6751 a b)
theorem p6753 : (c2149 a b) * TCGen.eval a b TCGen.b = (c2150 a b) := rfl
theorem p6754 : (c2150 a b) * TCGen.eval a b TCGen.B = (c2149 a b) := tc_inv a b (p6753 a b)
theorem p6755 : (c2150 a b) * TCGen.eval a b TCGen.b = (c2021 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p6232 a b)) (p523 a b)) (p6617 a b)) (p478 a b)) (p6275 a b)) (p6745 a b)) (p6747 a b)) (p6749 a b)) (p6751 a b)) (p6753 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p106 a b)) (p6291 a b)) (p97 a b)) (p6253 a b)) (p6370 a b)) rfl
theorem p6756 : (c2021 a b) * TCGen.eval a b TCGen.B = (c2150 a b) := tc_inv a b (p6755 a b)
theorem p6757 : (c2121 a b) * TCGen.eval a b TCGen.B = (c2151 a b) := rfl
theorem p6758 : (c2151 a b) * TCGen.eval a b TCGen.b = (c2121 a b) := tc_inv a b (p6757 a b)
theorem p6759 : (c2151 a b) * TCGen.eval a b TCGen.B = (c2152 a b) := rfl
theorem p6760 : (c2152 a b) * TCGen.eval a b TCGen.b = (c2151 a b) := tc_inv a b (p6759 a b)
theorem p6761 : (c2152 a b) * TCGen.eval a b TCGen.a = (c2153 a b) := rfl
theorem p6762 : (c2153 a b) * TCGen.eval a b TCGen.A = (c2152 a b) := tc_inv a b (p6761 a b)
theorem p6763 : (c2153 a b) * TCGen.eval a b TCGen.B = (c2154 a b) := rfl
theorem p6764 : (c2154 a b) * TCGen.eval a b TCGen.b = (c2153 a b) := tc_inv a b (p6763 a b)
theorem p6765 : (c2154 a b) * TCGen.eval a b TCGen.B = (c652 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p6232 a b)) (p481 a b)) (p479 a b)) (p6616 a b)) (p6269 a b)) (p6689 a b)) (p6757 a b)) (p6759 a b)) (p6761 a b)) (p6763 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c36 a b)) (p94 a b)) (p96 a b)) (p6290 a b)) (p1953 a b)) (p1951 a b)) rfl
theorem p6766 : (c652 a b) * TCGen.eval a b TCGen.b = (c2154 a b) := tc_inv a b (p6765 a b)
theorem p6767 : (c2009 a b) * TCGen.eval a b TCGen.B = (c2155 a b) := rfl
theorem p6768 : (c2155 a b) * TCGen.eval a b TCGen.b = (c2009 a b) := tc_inv a b (p6767 a b)
theorem p6770 : (c938 a b) * TCGen.eval a b TCGen.B = (c2156 a b) := rfl
theorem p6771 : (c2156 a b) * TCGen.eval a b TCGen.b = (c938 a b) := tc_inv a b (p6770 a b)
theorem p6773 : (c2007 a b) * TCGen.eval a b TCGen.b = (c2157 a b) := rfl
theorem p6774 : (c2157 a b) * TCGen.eval a b TCGen.B = (c2007 a b) := tc_inv a b (p6773 a b)
theorem p6776 : (c2011 a b) * TCGen.eval a b TCGen.b = (c2158 a b) := rfl
theorem p6777 : (c2158 a b) * TCGen.eval a b TCGen.B = (c2011 a b) := tc_inv a b (p6776 a b)
theorem p6779 : (c2000 a b) * TCGen.eval a b TCGen.a = (c605 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c37 a b)) (p6090 a b)) (p6196 a b)) (path_step a b (path_nil a b (c37 a b)) (p6253 a b)) rfl
theorem p6780 : (c2000 a b) = (c604 a b) := tc_col_i a b (p6779 a b) (p1833 a b) rfl
theorem p6781 : (c604 a b) = (c2000 a b) := tc_sym (p6780 a b)
theorem p6782 : (c2000 a b) = (c604 a b) := tc_sym (p6781 a b)
theorem p6783 : (c604 a b) = (c2000 a b) := tc_sym (p6782 a b)
theorem p6784 : (c603 a b) = (c1957 a b) := tc_col a b (p6783 a b) (p1831 a b) (p6197 a b)
theorem p6785 : (c1957 a b) = (c603 a b) := tc_sym (p6784 a b)
theorem p6786 : (c604 a b) = (c2000 a b) := tc_sym (p6782 a b)
theorem p6787 : (c2098 a b) = (c2028 a b) := tc_col a b (p6786 a b) (p6603 a b) (p6431 a b)
theorem p6788 : (c2028 a b) = (c2098 a b) := tc_sym (p6787 a b)
theorem p6789 : (c2098 a b) = (c2028 a b) := tc_sym (p6788 a b)
theorem p6790 : (c603 a b) = (c1957 a b) := tc_sym (p6785 a b)
theorem p6791 : (c603 a b) * TCGen.eval a b TCGen.A = (c37 a b) := tc_cong a b (p6790 a b) (p6091 a b) rfl
theorem p6792 : (c37 a b) * TCGen.eval a b TCGen.a = (c603 a b) := tc_inv a b (p6791 a b)
theorem p6793 : (c603 a b) = (c1957 a b) := tc_sym (p6785 a b)
theorem p6794 : (c602 a b) = (c209 a b) := tc_col a b (p6793 a b) (p1829 a b) (p6092 a b)
theorem p6795 : (c209 a b) = (c602 a b) := tc_sym (p6794 a b)
theorem p6796 : (c602 a b) = (c209 a b) := tc_sym (p6795 a b)
theorem p6797 : (c603 a b) = (c1957 a b) := tc_sym (p6785 a b)
theorem p6798 : (c603 a b) * TCGen.eval a b TCGen.B = (c1999 a b) := tc_cong a b (p6797 a b) (p6327 a b) rfl
theorem p6799 : (c1999 a b) * TCGen.eval a b TCGen.b = (c603 a b) := tc_inv a b (p6798 a b)
theorem p6800 : (c2028 a b) = (c2098 a b) := tc_sym (p6789 a b)
theorem p6801 : (c2028 a b) * TCGen.eval a b TCGen.A = (c2097 a b) := tc_cong a b (p6800 a b) (p6601 a b) rfl
theorem p6802 : (c2097 a b) * TCGen.eval a b TCGen.a = (c2028 a b) := tc_inv a b (p6801 a b)
theorem p6803 : (c2028 a b) = (c2098 a b) := tc_sym (p6789 a b)
theorem p6804 : (c2028 a b) * TCGen.eval a b TCGen.B = (c604 a b) := tc_cong a b (p6803 a b) (p6602 a b) rfl
theorem p6805 : (c604 a b) * TCGen.eval a b TCGen.b = (c2028 a b) := tc_inv a b (p6804 a b)
theorem p6806 : (c209 a b) = (c602 a b) := tc_sym (p6796 a b)
theorem p6807 : (c742 a b) = (c601 a b) := tc_col a b (p6806 a b) (p2195 a b) (p1827 a b)
theorem p6808 : (c601 a b) = (c742 a b) := tc_sym (p6807 a b)
theorem p6809 : (c742 a b) = (c601 a b) := tc_sym (p6808 a b)
theorem p6810 : (c209 a b) = (c602 a b) := tc_sym (p6796 a b)
theorem p6811 : (c209 a b) * TCGen.eval a b TCGen.B = (c603 a b) := tc_cong a b (p6810 a b) (p1828 a b) rfl
theorem p6812 : (c603 a b) * TCGen.eval a b TCGen.b = (c209 a b) := tc_inv a b (p6811 a b)
theorem p6813 : (c601 a b) = (c742 a b) := tc_sym (p6809 a b)
theorem p6814 : (c601 a b) * TCGen.eval a b TCGen.a = (c209 a b) := tc_cong a b (p6813 a b) (p2194 a b) rfl
theorem p6815 : (c209 a b) * TCGen.eval a b TCGen.A = (c601 a b) := tc_inv a b (p6814 a b)
theorem p6816 : (c601 a b) = (c742 a b) := tc_sym (p6809 a b)
theorem p6817 : (c116 a b) = (c1964 a b) := tc_col a b (p6816 a b) (p1825 a b) (p6111 a b)
theorem p6818 : (c1964 a b) = (c116 a b) := tc_sym (p6817 a b)
theorem p6819 : (c601 a b) = (c742 a b) := tc_sym (p6809 a b)
theorem p6820 : (c663 a b) = (c741 a b) := tc_col a b (p6819 a b) (p1978 a b) (p2193 a b)
theorem p6821 : (c741 a b) = (c663 a b) := tc_sym (p6820 a b)
theorem p6822 : (c116 a b) = (c1964 a b) := tc_sym (p6818 a b)
theorem p6823 : (c691 a b) = (c1963 a b) := tc_col a b (p6822 a b) (p2069 a b) (p6109 a b)
theorem p6824 : (c1963 a b) = (c691 a b) := tc_sym (p6823 a b)
theorem p6825 : (c663 a b) = (c741 a b) := tc_sym (p6821 a b)
theorem p6826 : (c663 a b) * TCGen.eval a b TCGen.A = (c740 a b) := tc_cong a b (p6825 a b) (p2191 a b) rfl
theorem p6827 : (c740 a b) * TCGen.eval a b TCGen.a = (c663 a b) := tc_inv a b (p6826 a b)
theorem p6828 : (c691 a b) = (c1963 a b) := tc_sym (p6824 a b)
theorem p6829 : (c692 a b) = (c1962 a b) := tc_col a b (p6828 a b) (p2071 a b) (p6107 a b)
theorem p6830 : (c1962 a b) = (c692 a b) := tc_sym (p6829 a b)
theorem p6831 : (c692 a b) = (c1962 a b) := tc_sym (p6830 a b)
theorem p6832 : (c692 a b) * TCGen.eval a b TCGen.A = (c1961 a b) := tc_cong a b (p6831 a b) (p6105 a b) rfl
theorem p6833 : (c1961 a b) * TCGen.eval a b TCGen.a = (c692 a b) := tc_inv a b (p6832 a b)
theorem p6834 : (c2012 a b) * TCGen.eval a b TCGen.B = (c2159 a b) := rfl
theorem p6835 : (c2159 a b) * TCGen.eval a b TCGen.b = (c2012 a b) := tc_inv a b (p6834 a b)
theorem p6836 : (c2159 a b) * TCGen.eval a b TCGen.a = (c2106 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p6792 a b)) (p6798 a b)) (p6348 a b)) (p6834 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p96 a b)) (p6281 a b)) (p6652 a b)) rfl
theorem p6837 : (c2106 a b) * TCGen.eval a b TCGen.A = (c2159 a b) := tc_inv a b (p6836 a b)
theorem p6838 : (c604 a b) * TCGen.eval a b TCGen.B = (c2160 a b) := rfl
theorem p6839 : (c2160 a b) * TCGen.eval a b TCGen.b = (c604 a b) := tc_inv a b (p6838 a b)
theorem p6840 : (c2160 a b) * TCGen.eval a b TCGen.a = (c2161 a b) := rfl
theorem p6841 : (c2161 a b) * TCGen.eval a b TCGen.A = (c2160 a b) := tc_inv a b (p6840 a b)
theorem p6842 : (c2161 a b) * TCGen.eval a b TCGen.a = (c2162 a b) := rfl
theorem p6844 : (c2162 a b) * TCGen.eval a b TCGen.B = (c2163 a b) := rfl
theorem p6846 : (c2163 a b) * TCGen.eval a b TCGen.a = (c2164 a b) := rfl
theorem p6847 : (c2164 a b) * TCGen.eval a b TCGen.A = (c2163 a b) := tc_inv a b (p6846 a b)
theorem p6848 : (c2164 a b) * TCGen.eval a b TCGen.a = (c2120 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p6792 a b)) (p1830 a b)) (p6838 a b)) (p6840 a b)) (p6842 a b)) (p6844 a b)) (p6846 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p96 a b)) (p6281 a b)) (p6672 a b)) (p6688 a b)) rfl
theorem p6849 : (c2120 a b) * TCGen.eval a b TCGen.A = (c2164 a b) := tc_inv a b (p6848 a b)
theorem p6850 : (c208 a b) * TCGen.eval a b TCGen.a = (c2165 a b) := rfl
theorem p6851 : (c2165 a b) * TCGen.eval a b TCGen.A = (c208 a b) := tc_inv a b (p6850 a b)
theorem p6852 : (c2165 a b) * TCGen.eval a b TCGen.b = (c2166 a b) := rfl
theorem p6853 : (c2166 a b) * TCGen.eval a b TCGen.B = (c2165 a b) := tc_inv a b (p6852 a b)
theorem p6854 : (c2166 a b) * TCGen.eval a b TCGen.b = (c2167 a b) := rfl
theorem p6855 : (c2167 a b) * TCGen.eval a b TCGen.B = (c2166 a b) := tc_inv a b (p6854 a b)
theorem p6856 : (c2167 a b) * TCGen.eval a b TCGen.a = (c2156 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p6792 a b)) (p6812 a b)) (p541 a b)) (p6850 a b)) (p6852 a b)) (p6854 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p95 a b)) (p106 a b)) (p1953 a b)) (p2804 a b)) (p6770 a b)) rfl
theorem p6857 : (c2156 a b) * TCGen.eval a b TCGen.A = (c2167 a b) := tc_inv a b (p6856 a b)
theorem p6858 : (c2165 a b) * TCGen.eval a b TCGen.B = (c2168 a b) := rfl
theorem p6859 : (c2168 a b) * TCGen.eval a b TCGen.b = (c2165 a b) := tc_inv a b (p6858 a b)
theorem p6860 : (c2168 a b) * TCGen.eval a b TCGen.B = (c2169 a b) := rfl
theorem p6861 : (c2169 a b) * TCGen.eval a b TCGen.b = (c2168 a b) := tc_inv a b (p6860 a b)
theorem p6862 : (c2169 a b) * TCGen.eval a b TCGen.a = (c2154 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p6792 a b)) (p6798 a b)) (p6194 a b)) (p6850 a b)) (p6858 a b)) (p6860 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p96 a b)) (p6290 a b)) (p1953 a b)) (p1951 a b)) (p6766 a b)) rfl
theorem p6863 : (c2154 a b) * TCGen.eval a b TCGen.A = (c2169 a b) := tc_inv a b (p6862 a b)
theorem p6864 : (c2016 a b) * TCGen.eval a b TCGen.a = (c2170 a b) := rfl
theorem p6865 : (c2170 a b) * TCGen.eval a b TCGen.A = (c2016 a b) := tc_inv a b (p6864 a b)
theorem p6866 : (c2170 a b) * TCGen.eval a b TCGen.a = (c2171 a b) := rfl
theorem p6867 : (c2171 a b) * TCGen.eval a b TCGen.A = (c2170 a b) := tc_inv a b (p6866 a b)
theorem p6868 : (c2171 a b) * TCGen.eval a b TCGen.b = (c2172 a b) := rfl
theorem p6869 : (c2172 a b) * TCGen.eval a b TCGen.B = (c2171 a b) := tc_inv a b (p6868 a b)
theorem p6870 : (c2172 a b) * TCGen.eval a b TCGen.a = (c902 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p6792 a b)) (p1830 a b)) (p1832 a b)) (p6347 a b)) (p6358 a b)) (p6864 a b)) (p6866 a b)) (p6868 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p95 a b)) (p93 a b)) (p76 a b)) (p483 a b)) (p481 a b)) (p2672 a b)) (p2670 a b)) rfl
theorem p6871 : (c902 a b) * TCGen.eval a b TCGen.A = (c2172 a b) := tc_inv a b (p6870 a b)
theorem p6872 : (c2022 a b) * TCGen.eval a b TCGen.a = (c2173 a b) := rfl
theorem p6873 : (c2173 a b) * TCGen.eval a b TCGen.A = (c2022 a b) := tc_inv a b (p6872 a b)
theorem p6874 : (c2173 a b) * TCGen.eval a b TCGen.a = (c2174 a b) := rfl
theorem p6875 : (c2174 a b) * TCGen.eval a b TCGen.A = (c2173 a b) := tc_inv a b (p6874 a b)
theorem p6876 : (c2174 a b) * TCGen.eval a b TCGen.B = (c2175 a b) := rfl
theorem p6877 : (c2175 a b) * TCGen.eval a b TCGen.b = (c2174 a b) := tc_inv a b (p6876 a b)
theorem p6878 : (c2175 a b) * TCGen.eval a b TCGen.a = (c2176 a b) := rfl
theorem p6879 : (c2176 a b) * TCGen.eval a b TCGen.A = (c2175 a b) := tc_inv a b (p6878 a b)
theorem p6880 : (c2176 a b) * TCGen.eval a b TCGen.a = (c2177 a b) := rfl
theorem p6881 : (c2177 a b) * TCGen.eval a b TCGen.A = (c2176 a b) := tc_inv a b (p6880 a b)
theorem p6882 : (c2177 a b) * TCGen.eval a b TCGen.a = (c2178 a b) := rfl
theorem p6883 : (c2178 a b) * TCGen.eval a b TCGen.A = (c2177 a b) := tc_inv a b (p6882 a b)
theorem p6884 : (c2178 a b) * TCGen.eval a b TCGen.B = (c2179 a b) := rfl
theorem p6885 : (c2179 a b) * TCGen.eval a b TCGen.b = (c2178 a b) := tc_inv a b (p6884 a b)
theorem p6886 : (c2179 a b) * TCGen.eval a b TCGen.a = (c2114 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p6792 a b)) (p1830 a b)) (p1832 a b)) (p6370 a b)) (p6372 a b)) (p6872 a b)) (p6874 a b)) (p6876 a b)) (p6878 a b)) (p6880 a b)) (p6882 a b)) (p6884 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p96 a b)) (p6281 a b)) (p6672 a b)) rfl
theorem p6887 : (c2114 a b) * TCGen.eval a b TCGen.A = (c2179 a b) := tc_inv a b (p6886 a b)
theorem p6888 : (c2029 a b) * TCGen.eval a b TCGen.b = (c2180 a b) := rfl
theorem p6890 : (c2180 a b) * TCGen.eval a b TCGen.A = (c2181 a b) := rfl
theorem p6891 : (c2181 a b) * TCGen.eval a b TCGen.a = (c2180 a b) := tc_inv a b (p6890 a b)
theorem p6892 : (c2180 a b) * TCGen.eval a b TCGen.a = (c2182 a b) := rfl
theorem p6894 : (c2182 a b) * TCGen.eval a b TCGen.b = (c2183 a b) := rfl
theorem p6895 : (c2183 a b) * TCGen.eval a b TCGen.B = (c2182 a b) := tc_inv a b (p6894 a b)
theorem p6896 : (c2183 a b) * TCGen.eval a b TCGen.A = (c2184 a b) := rfl
theorem p6897 : (c2184 a b) * TCGen.eval a b TCGen.a = (c2183 a b) := tc_inv a b (p6896 a b)
theorem p6898 : (c2184 a b) * TCGen.eval a b TCGen.a = (c2145 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p6792 a b)) (p1830 a b)) (p6805 a b)) (p6801 a b)) (p6802 a b)) (p6433 a b)) (p6888 a b)) (p6890 a b)) (p6891 a b)) (p6892 a b)) (p6894 a b)) (p6896 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p6792 a b)) (p6798 a b)) (p6744 a b)) rfl
theorem p6899 : (c2183 a b) = (c2145 a b) := tc_col a b rfl (p6897 a b) (p6898 a b)
theorem p6900 : (c2145 a b) = (c2183 a b) := tc_sym (p6899 a b)
theorem p6901 : (c2183 a b) = (c2145 a b) := tc_sym (p6900 a b)
theorem p6902 : (c2145 a b) = (c2183 a b) := tc_sym (p6901 a b)
theorem p6903 : (c2145 a b) * TCGen.eval a b TCGen.A = (c2184 a b) := tc_cong a b (p6902 a b) (p6896 a b) rfl
theorem p6904 : (c2184 a b) * TCGen.eval a b TCGen.a = (c2145 a b) := tc_inv a b (p6903 a b)
theorem p6905 : (c2145 a b) = (c2183 a b) := tc_sym (p6901 a b)
theorem p6906 : (c2145 a b) * TCGen.eval a b TCGen.B = (c2182 a b) := tc_cong a b (p6905 a b) (p6895 a b) rfl
theorem p6907 : (c2182 a b) * TCGen.eval a b TCGen.b = (c2145 a b) := tc_inv a b (p6906 a b)
theorem p6908 : (c2028 a b) * TCGen.eval a b TCGen.b = (c2185 a b) := rfl
theorem p6910 : (c2185 a b) * TCGen.eval a b TCGen.a = (c2186 a b) := rfl
theorem p6912 : (c2186 a b) * TCGen.eval a b TCGen.a = (c2187 a b) := rfl
theorem p6913 : (c2187 a b) * TCGen.eval a b TCGen.A = (c2186 a b) := tc_inv a b (p6912 a b)
theorem p6914 : (c2187 a b) * TCGen.eval a b TCGen.b = (c2188 a b) := rfl
theorem p6915 : (c2188 a b) * TCGen.eval a b TCGen.B = (c2187 a b) := tc_inv a b (p6914 a b)
theorem p6916 : (c2188 a b) * TCGen.eval a b TCGen.b = (c2189 a b) := rfl
theorem p6917 : (c2189 a b) * TCGen.eval a b TCGen.B = (c2188 a b) := tc_inv a b (p6916 a b)
theorem p6918 : (c2189 a b) * TCGen.eval a b TCGen.a = (c2190 a b) := rfl
theorem p6919 : (c2190 a b) * TCGen.eval a b TCGen.A = (c2189 a b) := tc_inv a b (p6918 a b)
theorem p6920 : (c2190 a b) * TCGen.eval a b TCGen.a = (c2191 a b) := rfl
theorem p6921 : (c2191 a b) * TCGen.eval a b TCGen.A = (c2190 a b) := tc_inv a b (p6920 a b)
theorem p6922 : (c2191 a b) * TCGen.eval a b TCGen.b = (c2095 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p6792 a b)) (p1830 a b)) (p6805 a b)) (p6908 a b)) (p6910 a b)) (p6912 a b)) (p6914 a b)) (p6916 a b)) (p6918 a b)) (p6920 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p95 a b)) (p106 a b)) (p1953 a b)) (p6265 a b)) (p6595 a b)) rfl
theorem p6923 : (c2095 a b) * TCGen.eval a b TCGen.B = (c2191 a b) := tc_inv a b (p6922 a b)
theorem p6924 : (c2160 a b) * TCGen.eval a b TCGen.A = (c2192 a b) := rfl
theorem p6925 : (c2192 a b) * TCGen.eval a b TCGen.a = (c2160 a b) := tc_inv a b (p6924 a b)
theorem p6926 : (c2161 a b) * TCGen.eval a b TCGen.B = (c2193 a b) := rfl
theorem p6927 : (c2193 a b) * TCGen.eval a b TCGen.b = (c2161 a b) := tc_inv a b (p6926 a b)
theorem p6928 : (c2193 a b) * TCGen.eval a b TCGen.A = (c2194 a b) := rfl
theorem p6929 : (c2194 a b) * TCGen.eval a b TCGen.a = (c2193 a b) := tc_inv a b (p6928 a b)
theorem p6930 : (c2193 a b) * TCGen.eval a b TCGen.a = (c2195 a b) := rfl
theorem p6931 : (c2195 a b) * TCGen.eval a b TCGen.A = (c2193 a b) := tc_inv a b (p6930 a b)
theorem p6932 : (c2195 a b) * TCGen.eval a b TCGen.B = (c601 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p6792 a b)) (p1830 a b)) (p6838 a b)) (p6924 a b)) (p6925 a b)) (p6840 a b)) (p6926 a b)) (p6928 a b)) (p6929 a b)) (p6930 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p6792 a b)) (p6812 a b)) (p6815 a b)) (p1825 a b)) (p1824 a b)) rfl
theorem p6933 : (c601 a b) * TCGen.eval a b TCGen.b = (c2195 a b) := tc_inv a b (p6932 a b)
theorem p6934 : (c2160 a b) * TCGen.eval a b TCGen.B = (c2196 a b) := rfl
theorem p6936 : (c2196 a b) * TCGen.eval a b TCGen.a = (c2197 a b) := rfl
theorem p6938 : (c2197 a b) * TCGen.eval a b TCGen.a = (c2198 a b) := rfl
theorem p6940 : (c2198 a b) * TCGen.eval a b TCGen.B = (c2199 a b) := rfl
theorem p6942 : (c2199 a b) * TCGen.eval a b TCGen.B = (c2200 a b) := rfl
theorem p6943 : (c2200 a b) * TCGen.eval a b TCGen.b = (c2199 a b) := tc_inv a b (p6942 a b)
theorem p6944 : (c2200 a b) * TCGen.eval a b TCGen.a = (c2201 a b) := rfl
theorem p6945 : (c2201 a b) * TCGen.eval a b TCGen.A = (c2200 a b) := tc_inv a b (p6944 a b)
theorem p6946 : (c2201 a b) * TCGen.eval a b TCGen.a = (c2202 a b) := rfl
theorem p6947 : (c2202 a b) * TCGen.eval a b TCGen.A = (c2201 a b) := tc_inv a b (p6946 a b)
theorem p6948 : (c2202 a b) * TCGen.eval a b TCGen.B = (c2203 a b) := rfl
theorem p6949 : (c2203 a b) * TCGen.eval a b TCGen.b = (c2202 a b) := tc_inv a b (p6948 a b)
theorem p6950 : (c2203 a b) * TCGen.eval a b TCGen.B = (c914 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p6792 a b)) (p1830 a b)) (p6838 a b)) (p6934 a b)) (p6936 a b)) (p6938 a b)) (p6940 a b)) (p6942 a b)) (p6944 a b)) (p6946 a b)) (p6948 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p96 a b)) (p6290 a b)) (p1953 a b)) (p6265 a b)) rfl
theorem p6951 : (c914 a b) * TCGen.eval a b TCGen.b = (c2203 a b) := tc_inv a b (p6950 a b)
theorem p6952 : (c683 a b) * TCGen.eval a b TCGen.b = (c2204 a b) := rfl
theorem p6953 : (c2204 a b) * TCGen.eval a b TCGen.B = (c683 a b) := tc_inv a b (p6952 a b)
theorem p6954 : (c2204 a b) * TCGen.eval a b TCGen.a = (c2205 a b) := rfl
theorem p6955 : (c2205 a b) * TCGen.eval a b TCGen.A = (c2204 a b) := tc_inv a b (p6954 a b)
theorem p6956 : (c2205 a b) * TCGen.eval a b TCGen.B = (c2206 a b) := rfl
theorem p6958 : (c2206 a b) * TCGen.eval a b TCGen.a = (c2207 a b) := rfl
theorem p6960 : (c2207 a b) * TCGen.eval a b TCGen.b = (c2208 a b) := rfl
theorem p6961 : (c2208 a b) * TCGen.eval a b TCGen.B = (c2207 a b) := tc_inv a b (p6960 a b)
theorem p6962 : (c2208 a b) * TCGen.eval a b TCGen.a = (c2209 a b) := rfl
theorem p6963 : (c2209 a b) * TCGen.eval a b TCGen.A = (c2208 a b) := tc_inv a b (p6962 a b)
theorem p6964 : (c2209 a b) * TCGen.eval a b TCGen.B = (c2210 a b) := rfl
theorem p6965 : (c2210 a b) * TCGen.eval a b TCGen.b = (c2209 a b) := tc_inv a b (p6964 a b)
theorem p6966 : (c2210 a b) * TCGen.eval a b TCGen.a = (c2102 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p6792 a b)) (p6812 a b)) (p542 a b)) (p593 a b)) (p4939 a b)) (p6952 a b)) (p6954 a b)) (p6956 a b)) (p6958 a b)) (p6960 a b)) (p6962 a b)) (p6964 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p96 a b)) (p6281 a b)) (p6642 a b)) rfl
theorem p6967 : (c2102 a b) * TCGen.eval a b TCGen.A = (c2210 a b) := tc_inv a b (p6966 a b)
theorem p6968 : (c2195 a b) * TCGen.eval a b TCGen.a = (c2211 a b) := rfl
theorem p6969 : (c2211 a b) * TCGen.eval a b TCGen.A = (c2195 a b) := tc_inv a b (p6968 a b)
theorem p6970 : (c2211 a b) * TCGen.eval a b TCGen.b = (c2212 a b) := rfl
theorem p6971 : (c2212 a b) * TCGen.eval a b TCGen.B = (c2211 a b) := tc_inv a b (p6970 a b)
theorem p6972 : (c2212 a b) * TCGen.eval a b TCGen.A = (c2213 a b) := rfl
theorem p6973 : (c2213 a b) * TCGen.eval a b TCGen.a = (c2212 a b) := tc_inv a b (p6972 a b)
theorem p6974 : (c2213 a b) * TCGen.eval a b TCGen.b = (c2214 a b) := rfl
theorem p6975 : (c2214 a b) * TCGen.eval a b TCGen.B = (c2213 a b) := tc_inv a b (p6974 a b)
theorem p6976 : (c2214 a b) * TCGen.eval a b TCGen.a = (c2215 a b) := rfl
theorem p6977 : (c2215 a b) * TCGen.eval a b TCGen.A = (c2214 a b) := tc_inv a b (p6976 a b)
theorem p6978 : (c2215 a b) * TCGen.eval a b TCGen.b = (c2216 a b) := rfl
theorem p6979 : (c2216 a b) * TCGen.eval a b TCGen.B = (c2215 a b) := tc_inv a b (p6978 a b)
theorem p6980 : (c2216 a b) * TCGen.eval a b TCGen.A = (c2107 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p6792 a b)) (p6812 a b)) (p6815 a b)) (p6933 a b)) (p6968 a b)) (p6970 a b)) (p6972 a b)) (p6974 a b)) (p6976 a b)) (p6978 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p95 a b)) (p6232 a b)) (p481 a b)) (p2672 a b)) (p6656 a b)) rfl
theorem p6981 : (c2107 a b) * TCGen.eval a b TCGen.a = (c2216 a b) := tc_inv a b (p6980 a b)
theorem p6982 : (c824 a b) * TCGen.eval a b TCGen.B = (c2217 a b) := rfl
theorem p6983 : (c2217 a b) * TCGen.eval a b TCGen.b = (c824 a b) := tc_inv a b (p6982 a b)
theorem p6984 : (c2217 a b) * TCGen.eval a b TCGen.a = (c1158 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p6792 a b)) (p6812 a b)) (p6815 a b)) (p1978 a b)) (p1980 a b)) (p2439 a b)) (p2437 a b)) (p6982 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p96 a b)) (p98 a b)) (p6313 a b)) (p1093 a b)) (p1091 a b)) (p1284 a b)) (p3415 a b)) rfl
theorem p6986 : (c2013 a b) * TCGen.eval a b TCGen.b = (c2218 a b) := rfl
theorem p6987 : (c2218 a b) * TCGen.eval a b TCGen.B = (c2013 a b) := tc_inv a b (p6986 a b)
theorem p6988 : (c2218 a b) * TCGen.eval a b TCGen.b = (c2219 a b) := rfl
theorem p6989 : (c2219 a b) * TCGen.eval a b TCGen.B = (c2218 a b) := tc_inv a b (p6988 a b)
theorem p6990 : (c2219 a b) * TCGen.eval a b TCGen.a = (c2220 a b) := rfl
theorem p6991 : (c2220 a b) * TCGen.eval a b TCGen.A = (c2219 a b) := tc_inv a b (p6990 a b)
theorem p6992 : (c2220 a b) * TCGen.eval a b TCGen.b = (c2101 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p6792 a b)) (p6812 a b)) (p541 a b)) (p6195 a b)) (p6348 a b)) (p6350 a b)) (p6986 a b)) (p6988 a b)) (p6990 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c37 a b)) (p95 a b)) (p106 a b)) (p6291 a b)) (p6281 a b)) (p6642 a b)) (p6640 a b)) rfl
theorem p6993 : (c2101 a b) * TCGen.eval a b TCGen.B = (c2220 a b) := tc_inv a b (p6992 a b)
theorem p6994 : (c2012 a b) * TCGen.eval a b TCGen.a = (c2221 a b) := rfl
theorem p6995 : (c2221 a b) * TCGen.eval a b TCGen.A = (c2012 a b) := tc_inv a b (p6994 a b)
theorem p6996 : (c2106 a b) * TCGen.eval a b TCGen.a = (c2222 a b) := rfl
theorem p6997 : (c2222 a b) * TCGen.eval a b TCGen.A = (c2106 a b) := tc_inv a b (p6996 a b)
theorem p6999 : (c2159 a b) * TCGen.eval a b TCGen.B = (c2223 a b) := rfl
theorem p7000 : (c2223 a b) * TCGen.eval a b TCGen.b = (c2159 a b) := tc_inv a b (p6999 a b)
theorem p7002 : (c2048 a b) * TCGen.eval a b TCGen.a = (c2006 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c38 a b)) (p98 a b)) (p6480 a b)) (path_step a b (path_nil a b (c38 a b)) (p6281 a b)) rfl
theorem p7003 : (c2048 a b) = (c2114 a b) := tc_col_i a b (p7002 a b) (p6672 a b) rfl
theorem p7004 : (c2114 a b) = (c2048 a b) := tc_sym (p7003 a b)
theorem p7005 : (c2048 a b) = (c2114 a b) := tc_sym (p7004 a b)
theorem p7006 : (c2048 a b) * TCGen.eval a b TCGen.a = (c2006 a b) := tc_cong a b (p7005 a b) (p6671 a b) rfl
theorem p7007 : (c2006 a b) * TCGen.eval a b TCGen.A = (c2048 a b) := tc_inv a b (p7006 a b)
theorem p7008 : (c2048 a b) = (c2114 a b) := tc_sym (p7004 a b)
theorem p7009 : (c39 a b) = (c2179 a b) := tc_col a b (p7008 a b) (p6481 a b) (p6887 a b)
theorem p7010 : (c2179 a b) = (c39 a b) := tc_sym (p7009 a b)
theorem p7011 : (c2048 a b) = (c2114 a b) := tc_sym (p7004 a b)
theorem p7012 : (c2049 a b) = (c2120 a b) := tc_col a b (p7011 a b) (p6482 a b) (p6688 a b)
theorem p7013 : (c2120 a b) = (c2049 a b) := tc_sym (p7012 a b)
theorem p7014 : (c2048 a b) = (c2114 a b) := tc_sym (p7004 a b)
theorem p7015 : (c2055 a b) = (c2113 a b) := tc_col a b (p7014 a b) (p6496 a b) (p6670 a b)
theorem p7016 : (c2113 a b) = (c2055 a b) := tc_sym (p7015 a b)
theorem p7017 : (c39 a b) = (c2179 a b) := tc_sym (p7010 a b)
theorem p7018 : (c40 a b) = (c2178 a b) := tc_col a b (p7017 a b) (p100 a b) (p6885 a b)
theorem p7019 : (c2178 a b) = (c40 a b) := tc_sym (p7018 a b)
theorem p7020 : (c2049 a b) = (c2120 a b) := tc_sym (p7013 a b)
theorem p7021 : (c2049 a b) * TCGen.eval a b TCGen.A = (c2164 a b) := tc_cong a b (p7020 a b) (p6849 a b) rfl
theorem p7022 : (c2164 a b) * TCGen.eval a b TCGen.a = (c2049 a b) := tc_inv a b (p7021 a b)
theorem p7023 : (c2049 a b) = (c2120 a b) := tc_sym (p7013 a b)
theorem p7024 : (c2050 a b) = (c2119 a b) := tc_col a b (p7023 a b) (p6484 a b) (p6686 a b)
theorem p7025 : (c2119 a b) = (c2050 a b) := tc_sym (p7024 a b)
theorem p7026 : (c2055 a b) = (c2113 a b) := tc_sym (p7016 a b)
theorem p7027 : (c2056 a b) = (c2112 a b) := tc_col a b (p7026 a b) (p6498 a b) (p6668 a b)
theorem p7028 : (c2112 a b) = (c2056 a b) := tc_sym (p7027 a b)
theorem p7029 : (c40 a b) = (c2178 a b) := tc_sym (p7019 a b)
theorem p7030 : (c455 a b) = (c2177 a b) := tc_col a b (p7029 a b) (p1243 a b) (p6883 a b)
theorem p7031 : (c2177 a b) = (c455 a b) := tc_sym (p7030 a b)
theorem p7032 : (c2050 a b) = (c2119 a b) := tc_sym (p7025 a b)
theorem p7033 : (c2050 a b) * TCGen.eval a b TCGen.A = (c2118 a b) := tc_cong a b (p7032 a b) (p6684 a b) rfl
theorem p7034 : (c2118 a b) * TCGen.eval a b TCGen.a = (c2050 a b) := tc_inv a b (p7033 a b)
theorem p7035 : (c2056 a b) = (c2112 a b) := tc_sym (p7028 a b)
theorem p7036 : (c2056 a b) * TCGen.eval a b TCGen.A = (c2111 a b) := tc_cong a b (p7035 a b) (p6666 a b) rfl
theorem p7038 : (c455 a b) = (c2177 a b) := tc_sym (p7031 a b)
theorem p7039 : (c874 a b) = (c2176 a b) := tc_col a b (p7038 a b) (p2556 a b) (p6881 a b)
theorem p7040 : (c2176 a b) = (c874 a b) := tc_sym (p7039 a b)
theorem p7041 : (c874 a b) = (c2176 a b) := tc_sym (p7040 a b)
theorem p7042 : (c874 a b) * TCGen.eval a b TCGen.A = (c2175 a b) := tc_cong a b (p7041 a b) (p6879 a b) rfl
theorem p7044 : (c1189 a b) * TCGen.eval a b TCGen.a = (c2021 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p98 a b)) (p100 a b)) (p1377 a b)) (p3492 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p97 a b)) (p6253 a b)) (p6370 a b)) rfl
theorem p7045 : (c1189 a b) = (c2129 a b) := tc_col_i a b (p7044 a b) (p6708 a b) rfl
theorem p7046 : (c2129 a b) = (c1189 a b) := tc_sym (p7045 a b)
theorem p7047 : (c1189 a b) = (c2129 a b) := tc_sym (p7046 a b)
theorem p7048 : (c1189 a b) * TCGen.eval a b TCGen.a = (c2021 a b) := tc_cong a b (p7047 a b) (p6707 a b) rfl
theorem p7050 : (c1189 a b) = (c2129 a b) := tc_sym (p7046 a b)
theorem p7051 : (c1189 a b) * TCGen.eval a b TCGen.b = (c2128 a b) := tc_cong a b (p7050 a b) (p6706 a b) rfl
theorem p7052 : (c2128 a b) * TCGen.eval a b TCGen.B = (c1189 a b) := tc_inv a b (p7051 a b)
theorem p7053 : (c855 a b) * TCGen.eval a b TCGen.a = (c652 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p98 a b)) (p6313 a b)) (p1286 a b)) (p2505 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p6290 a b)) (p1953 a b)) (p1951 a b)) rfl
theorem p7054 : (c652 a b) * TCGen.eval a b TCGen.A = (c855 a b) := tc_inv a b (p7053 a b)
theorem p7055 : (c2049 a b) * TCGen.eval a b TCGen.a = (c2224 a b) := rfl
theorem p7056 : (c2224 a b) * TCGen.eval a b TCGen.A = (c2049 a b) := tc_inv a b (p7055 a b)
theorem p7057 : (c2224 a b) * TCGen.eval a b TCGen.a = (c2225 a b) := rfl
theorem p7058 : (c2225 a b) * TCGen.eval a b TCGen.A = (c2224 a b) := tc_inv a b (p7057 a b)
theorem p7059 : (c2225 a b) * TCGen.eval a b TCGen.b = (c2226 a b) := rfl
theorem p7061 : (c2226 a b) * TCGen.eval a b TCGen.a = (c2192 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p98 a b)) (p6480 a b)) (p6482 a b)) (p7055 a b)) (p7057 a b)) (p7059 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p97 a b)) (p6253 a b)) (p1833 a b)) (p6838 a b)) (p6924 a b)) rfl
theorem p7062 : (c2192 a b) * TCGen.eval a b TCGen.A = (c2226 a b) := tc_inv a b (p7061 a b)
theorem p7063 : (c2055 a b) * TCGen.eval a b TCGen.a = (c2227 a b) := rfl
theorem p7064 : (c2227 a b) * TCGen.eval a b TCGen.A = (c2055 a b) := tc_inv a b (p7063 a b)
theorem p7065 : (c2227 a b) * TCGen.eval a b TCGen.a = (c2228 a b) := rfl
theorem p7066 : (c2228 a b) * TCGen.eval a b TCGen.A = (c2227 a b) := tc_inv a b (p7065 a b)
theorem p7067 : (c2228 a b) * TCGen.eval a b TCGen.B = (c2229 a b) := rfl
theorem p7068 : (c2229 a b) * TCGen.eval a b TCGen.b = (c2228 a b) := tc_inv a b (p7067 a b)
theorem p7069 : (c2229 a b) * TCGen.eval a b TCGen.a = (c2230 a b) := rfl
theorem p7070 : (c2230 a b) * TCGen.eval a b TCGen.A = (c2229 a b) := tc_inv a b (p7069 a b)
theorem p7071 : (c2230 a b) * TCGen.eval a b TCGen.a = (c2203 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p98 a b)) (p6480 a b)) (p6496 a b)) (p7063 a b)) (p7065 a b)) (p7067 a b)) (p7069 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p6290 a b)) (p1953 a b)) (p6265 a b)) (p6951 a b)) rfl
theorem p7072 : (c2203 a b) * TCGen.eval a b TCGen.A = (c2230 a b) := tc_inv a b (p7071 a b)
theorem p7073 : (c2222 a b) * TCGen.eval a b TCGen.a = (c2231 a b) := rfl
theorem p7074 : (c2231 a b) * TCGen.eval a b TCGen.A = (c2222 a b) := tc_inv a b (p7073 a b)
theorem p7075 : (c2231 a b) * TCGen.eval a b TCGen.a = (c2232 a b) := rfl
theorem p7076 : (c2232 a b) * TCGen.eval a b TCGen.A = (c2231 a b) := tc_inv a b (p7075 a b)
theorem p7077 : (c2232 a b) * TCGen.eval a b TCGen.b = (c2233 a b) := rfl
theorem p7079 : (c2233 a b) * TCGen.eval a b TCGen.a = (c2184 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p98 a b)) (p6480 a b)) (p7006 a b)) (p6652 a b)) (p6996 a b)) (p7073 a b)) (p7075 a b)) (p7077 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p97 a b)) (p6253 a b)) (p1833 a b)) (p1831 a b)) (p6798 a b)) (p6744 a b)) (p6903 a b)) rfl
theorem p7080 : (c2184 a b) * TCGen.eval a b TCGen.A = (c2233 a b) := tc_inv a b (p7079 a b)
theorem p7081 : (c2102 a b) * TCGen.eval a b TCGen.a = (c2234 a b) := rfl
theorem p7082 : (c2234 a b) * TCGen.eval a b TCGen.A = (c2102 a b) := tc_inv a b (p7081 a b)
theorem p7083 : (c2234 a b) * TCGen.eval a b TCGen.a = (c2235 a b) := rfl
theorem p7084 : (c2235 a b) * TCGen.eval a b TCGen.A = (c2234 a b) := tc_inv a b (p7083 a b)
theorem p7085 : (c2235 a b) * TCGen.eval a b TCGen.a = (c2236 a b) := rfl
theorem p7086 : (c2236 a b) * TCGen.eval a b TCGen.A = (c2235 a b) := tc_inv a b (p7085 a b)
theorem p7087 : (c2236 a b) * TCGen.eval a b TCGen.B = (c2237 a b) := rfl
theorem p7089 : (c2237 a b) * TCGen.eval a b TCGen.a = (c2238 a b) := rfl
theorem p7091 : (c2238 a b) * TCGen.eval a b TCGen.a = (c2239 a b) := rfl
theorem p7092 : (c2239 a b) * TCGen.eval a b TCGen.A = (c2238 a b) := tc_inv a b (p7091 a b)
theorem p7093 : (c2239 a b) * TCGen.eval a b TCGen.a = (c2240 a b) := rfl
theorem p7094 : (c2240 a b) * TCGen.eval a b TCGen.A = (c2239 a b) := tc_inv a b (p7093 a b)
theorem p7095 : (c2240 a b) * TCGen.eval a b TCGen.B = (c913 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p98 a b)) (p6480 a b)) (p7006 a b)) (p6642 a b)) (p7081 a b)) (p7083 a b)) (p7085 a b)) (p7087 a b)) (p7089 a b)) (p7091 a b)) (p7093 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p6290 a b)) (p1953 a b)) (p6265 a b)) (p2736 a b)) rfl
theorem p7096 : (c913 a b) * TCGen.eval a b TCGen.b = (c2240 a b) := tc_inv a b (p7095 a b)
theorem p7097 : (c2224 a b) * TCGen.eval a b TCGen.b = (c2241 a b) := rfl
theorem p7098 : (c2241 a b) * TCGen.eval a b TCGen.B = (c2224 a b) := tc_inv a b (p7097 a b)
theorem p7099 : (c2241 a b) * TCGen.eval a b TCGen.A = (c2242 a b) := rfl
theorem p7100 : (c2242 a b) * TCGen.eval a b TCGen.a = (c2241 a b) := tc_inv a b (p7099 a b)
theorem p7101 : (c2241 a b) * TCGen.eval a b TCGen.a = (c470 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p98 a b)) (p6480 a b)) (p6482 a b)) (p7021 a b)) (p7022 a b)) (p7055 a b)) (p7097 a b)) (p7099 a b)) (p7100 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p98 a b)) (p6313 a b)) (p1093 a b)) (p3453 a b)) (p3454 a b)) (p6333 a b)) rfl
theorem p7102 : (c470 a b) * TCGen.eval a b TCGen.A = (c2241 a b) := tc_inv a b (p7101 a b)
theorem p7103 : (c2055 a b) * TCGen.eval a b TCGen.A = (c2243 a b) := rfl
theorem p7104 : (c2243 a b) * TCGen.eval a b TCGen.a = (c2055 a b) := tc_inv a b (p7103 a b)
theorem p7105 : (c2227 a b) * TCGen.eval a b TCGen.B = (c2244 a b) := rfl
theorem p7106 : (c2244 a b) * TCGen.eval a b TCGen.b = (c2227 a b) := tc_inv a b (p7105 a b)
theorem p7107 : (c2244 a b) * TCGen.eval a b TCGen.A = (c2245 a b) := rfl
theorem p7108 : (c2245 a b) * TCGen.eval a b TCGen.a = (c2244 a b) := tc_inv a b (p7107 a b)
theorem p7109 : (c2245 a b) * TCGen.eval a b TCGen.a = (c453 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p98 a b)) (p6480 a b)) (p6496 a b)) (p7103 a b)) (p7104 a b)) (p7063 a b)) (p7105 a b)) (p7107 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p98 a b)) (p100 a b)) (p1243 a b)) (p2556 a b)) (p2557 a b)) (p1241 a b)) (p1239 a b)) rfl
theorem p7110 : (c2244 a b) = (c453 a b) := tc_col a b rfl (p7108 a b) (p7109 a b)
theorem p7111 : (c453 a b) = (c2244 a b) := tc_sym (p7110 a b)
theorem p7112 : (c2244 a b) = (c453 a b) := tc_sym (p7111 a b)
theorem p7113 : (c453 a b) = (c2244 a b) := tc_sym (p7112 a b)
theorem p7114 : (c453 a b) * TCGen.eval a b TCGen.A = (c2245 a b) := tc_cong a b (p7113 a b) (p7107 a b) rfl
theorem p7115 : (c2245 a b) * TCGen.eval a b TCGen.a = (c453 a b) := tc_inv a b (p7114 a b)
theorem p7116 : (c453 a b) = (c2244 a b) := tc_sym (p7112 a b)
theorem p7117 : (c453 a b) * TCGen.eval a b TCGen.b = (c2227 a b) := tc_cong a b (p7116 a b) (p7106 a b) rfl
theorem p7118 : (c2227 a b) * TCGen.eval a b TCGen.B = (c453 a b) := tc_inv a b (p7117 a b)
theorem p7119 : (c490 a b) * TCGen.eval a b TCGen.B = (c2246 a b) := rfl
theorem p7120 : (c2246 a b) * TCGen.eval a b TCGen.b = (c490 a b) := tc_inv a b (p7119 a b)
theorem p7121 : (c2246 a b) * TCGen.eval a b TCGen.a = (c2247 a b) := rfl
theorem p7122 : (c2247 a b) * TCGen.eval a b TCGen.A = (c2246 a b) := tc_inv a b (p7121 a b)
theorem p7123 : (c2247 a b) * TCGen.eval a b TCGen.b = (c2248 a b) := rfl
theorem p7124 : (c2248 a b) * TCGen.eval a b TCGen.B = (c2247 a b) := tc_inv a b (p7123 a b)
theorem p7125 : (c2248 a b) * TCGen.eval a b TCGen.a = (c2249 a b) := rfl
theorem p7126 : (c2249 a b) * TCGen.eval a b TCGen.A = (c2248 a b) := tc_inv a b (p7125 a b)
theorem p7127 : (c2249 a b) * TCGen.eval a b TCGen.B = (c2250 a b) := rfl
theorem p7128 : (c2250 a b) * TCGen.eval a b TCGen.b = (c2249 a b) := tc_inv a b (p7127 a b)
theorem p7129 : (c2250 a b) * TCGen.eval a b TCGen.a = (c2251 a b) := rfl
theorem p7130 : (c2251 a b) * TCGen.eval a b TCGen.A = (c2250 a b) := tc_inv a b (p7129 a b)
theorem p7131 : (c2251 a b) * TCGen.eval a b TCGen.b = (c2252 a b) := rfl
theorem p7132 : (c2252 a b) * TCGen.eval a b TCGen.B = (c2251 a b) := tc_inv a b (p7131 a b)
theorem p7133 : (c2252 a b) * TCGen.eval a b TCGen.a = (c2157 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p98 a b)) (p100 a b)) (p1377 a b)) (p7119 a b)) (p7121 a b)) (p7123 a b)) (p7125 a b)) (p7127 a b)) (p7129 a b)) (p7131 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p6290 a b)) (p1953 a b)) (p2804 a b)) (p6339 a b)) (p6773 a b)) rfl
theorem p7134 : (c2157 a b) * TCGen.eval a b TCGen.A = (c2252 a b) := tc_inv a b (p7133 a b)
theorem p7135 : (c454 a b) * TCGen.eval a b TCGen.a = (c2253 a b) := rfl
theorem p7136 : (c2253 a b) * TCGen.eval a b TCGen.A = (c454 a b) := tc_inv a b (p7135 a b)
theorem p7137 : (c2253 a b) * TCGen.eval a b TCGen.b = (c2254 a b) := rfl
theorem p7138 : (c2254 a b) * TCGen.eval a b TCGen.B = (c2253 a b) := tc_inv a b (p7137 a b)
theorem p7139 : (c2254 a b) * TCGen.eval a b TCGen.A = (c2255 a b) := rfl
theorem p7140 : (c2255 a b) * TCGen.eval a b TCGen.a = (c2254 a b) := tc_inv a b (p7139 a b)
theorem p7141 : (c2255 a b) * TCGen.eval a b TCGen.b = (c2256 a b) := rfl
theorem p7142 : (c2256 a b) * TCGen.eval a b TCGen.B = (c2255 a b) := tc_inv a b (p7141 a b)
theorem p7143 : (c2256 a b) * TCGen.eval a b TCGen.a = (c2257 a b) := rfl
theorem p7144 : (c2257 a b) * TCGen.eval a b TCGen.A = (c2256 a b) := tc_inv a b (p7143 a b)
theorem p7145 : (c2257 a b) * TCGen.eval a b TCGen.b = (c2258 a b) := rfl
theorem p7146 : (c2258 a b) * TCGen.eval a b TCGen.B = (c2257 a b) := tc_inv a b (p7145 a b)
theorem p7147 : (c2258 a b) * TCGen.eval a b TCGen.A = (c2182 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p98 a b)) (p100 a b)) (p1243 a b)) (p1241 a b)) (p7135 a b)) (p7137 a b)) (p7139 a b)) (p7141 a b)) (p7143 a b)) (p7145 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p97 a b)) (p6792 a b)) (p6798 a b)) (p6744 a b)) (p6906 a b)) rfl
theorem p7148 : (c2182 a b) * TCGen.eval a b TCGen.a = (c2258 a b) := tc_inv a b (p7147 a b)
theorem p7149 : (c863 a b) * TCGen.eval a b TCGen.A = (c2259 a b) := rfl
theorem p7151 : (c2259 a b) * TCGen.eval a b TCGen.B = (c2260 a b) := rfl
theorem p7153 : (c2260 a b) * TCGen.eval a b TCGen.a = (c2261 a b) := rfl
theorem p7155 : (c2261 a b) * TCGen.eval a b TCGen.b = (c2262 a b) := rfl
theorem p7157 : (c2262 a b) * TCGen.eval a b TCGen.A = (c1034 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p98 a b)) (p100 a b)) (p1243 a b)) (p1560 a b)) (p1705 a b)) (p2526 a b)) (p7149 a b)) (p7151 a b)) (p7153 a b)) (p7155 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p6290 a b)) (p6146 a b)) (p6267 a b)) (p3078 a b)) (p3076 a b)) rfl
theorem p7158 : (c1034 a b) * TCGen.eval a b TCGen.a = (c2262 a b) := tc_inv a b (p7157 a b)
theorem p7159 : (c1182 a b) * TCGen.eval a b TCGen.b = (c2263 a b) := rfl
theorem p7160 : (c2263 a b) * TCGen.eval a b TCGen.B = (c1182 a b) := tc_inv a b (p7159 a b)
theorem p7161 : (c2263 a b) * TCGen.eval a b TCGen.b = (c2264 a b) := rfl
theorem p7162 : (c2264 a b) * TCGen.eval a b TCGen.B = (c2263 a b) := tc_inv a b (p7161 a b)
theorem p7163 : (c2264 a b) * TCGen.eval a b TCGen.a = (c2265 a b) := rfl
theorem p7165 : (c2265 a b) * TCGen.eval a b TCGen.b = (c2156 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p98 a b)) (p100 a b)) (p102 a b)) (p115 a b)) (p1286 a b)) (p3476 a b)) (p7159 a b)) (p7161 a b)) (p7163 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p97 a b)) (p95 a b)) (p106 a b)) (p1953 a b)) (p2804 a b)) (p6770 a b)) rfl
theorem p7167 : (c2246 a b) * TCGen.eval a b TCGen.B = (c2266 a b) := rfl
theorem p7168 : (c2266 a b) * TCGen.eval a b TCGen.b = (c2246 a b) := tc_inv a b (p7167 a b)
theorem p7169 : (c2266 a b) * TCGen.eval a b TCGen.B = (c2267 a b) := rfl
theorem p7171 : (c2267 a b) * TCGen.eval a b TCGen.a = (c2268 a b) := rfl
theorem p7173 : (c2268 a b) * TCGen.eval a b TCGen.B = (c2158 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p98 a b)) (p6313 a b)) (p114 a b)) (p103 a b)) (p1377 a b)) (p7119 a b)) (p7167 a b)) (p7169 a b)) (p7171 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c38 a b)) (p6290 a b)) (p107 a b)) (p94 a b)) (p6253 a b)) (p6347 a b)) (p6776 a b)) rfl
theorem p7175 : (c855 a b) * TCGen.eval a b TCGen.B = (c2269 a b) := rfl
theorem p7176 : (c2269 a b) * TCGen.eval a b TCGen.b = (c855 a b) := tc_inv a b (p7175 a b)
theorem p7178 : (c2231 a b) * TCGen.eval a b TCGen.b = (c2270 a b) := rfl
theorem p7179 : (c2270 a b) * TCGen.eval a b TCGen.B = (c2231 a b) := tc_inv a b (p7178 a b)
theorem p7180 : (c2270 a b) * TCGen.eval a b TCGen.a = (c2271 a b) := rfl
theorem p7181 : (c2271 a b) * TCGen.eval a b TCGen.A = (c2270 a b) := tc_inv a b (p7180 a b)
theorem p7182 : (c2271 a b) * TCGen.eval a b TCGen.a = (c2272 a b) := rfl
theorem p7183 : (c2272 a b) * TCGen.eval a b TCGen.A = (c2271 a b) := tc_inv a b (p7182 a b)
theorem p7184 : (c2272 a b) * TCGen.eval a b TCGen.b = (c1173 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p7006 a b)) (p6652 a b)) (p6996 a b)) (p7073 a b)) (p7178 a b)) (p7180 a b)) (p7182 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6313 a b)) (p1093 a b)) (p3453 a b)) rfl
theorem p7185 : (c1173 a b) * TCGen.eval a b TCGen.B = (c2272 a b) := tc_inv a b (p7184 a b)
theorem p7186 : (c2235 a b) * TCGen.eval a b TCGen.B = (c2273 a b) := rfl
theorem p7187 : (c2273 a b) * TCGen.eval a b TCGen.b = (c2235 a b) := tc_inv a b (p7186 a b)
theorem p7188 : (c2273 a b) * TCGen.eval a b TCGen.a = (c2274 a b) := rfl
theorem p7189 : (c2274 a b) * TCGen.eval a b TCGen.A = (c2273 a b) := tc_inv a b (p7188 a b)
theorem p7190 : (c2274 a b) * TCGen.eval a b TCGen.a = (c1495 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p7006 a b)) (p6642 a b)) (p7081 a b)) (p7083 a b)) (p7186 a b)) (p7188 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p100 a b)) (p1243 a b)) (p2556 a b)) (p4509 a b)) rfl
theorem p7191 : (c1495 a b) * TCGen.eval a b TCGen.A = (c2274 a b) := tc_inv a b (p7190 a b)
theorem p7192 : (c2050 a b) * TCGen.eval a b TCGen.b = (c2055 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p6482 a b)) (p7021 a b)) (p7022 a b)) (p6484 a b)) (p7033 a b)) (p7034 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p6496 a b)) (p7103 a b)) (p7104 a b)) rfl
theorem p7193 : (c2050 a b) = (c2056 a b) := tc_col_i a b (p7192 a b) (p6498 a b) rfl
theorem p7194 : (c2056 a b) = (c2050 a b) := tc_sym (p7193 a b)
theorem p7195 : (c2050 a b) = (c2056 a b) := tc_sym (p7194 a b)
theorem p7196 : (c2051 a b) = (c2057 a b) := tc_col a b (p7195 a b) (p6486 a b) (p6500 a b)
theorem p7197 : (c2057 a b) = (c2051 a b) := tc_sym (p7196 a b)
theorem p7198 : (c2050 a b) = (c2056 a b) := tc_sym (p7194 a b)
theorem p7199 : (c2118 a b) = (c2111 a b) := tc_col a b (p7198 a b) (p7033 a b) (p7036 a b)
theorem p7200 : (c2111 a b) = (c2118 a b) := tc_sym (p7199 a b)
theorem p7201 : (c2118 a b) = (c2111 a b) := tc_sym (p7200 a b)
theorem p7202 : (c2050 a b) = (c2056 a b) := tc_sym (p7194 a b)
theorem p7203 : (c2050 a b) * TCGen.eval a b TCGen.b = (c2055 a b) := tc_cong a b (p7202 a b) (p6499 a b) rfl
theorem p7204 : (c2055 a b) * TCGen.eval a b TCGen.B = (c2050 a b) := tc_inv a b (p7203 a b)
theorem p7205 : (c2051 a b) = (c2057 a b) := tc_sym (p7197 a b)
theorem p7206 : (c2052 a b) = (c2058 a b) := tc_col a b (p7205 a b) (p6488 a b) (p6502 a b)
theorem p7207 : (c2058 a b) = (c2052 a b) := tc_sym (p7206 a b)
theorem p7208 : (c2111 a b) = (c2118 a b) := tc_sym (p7201 a b)
theorem p7209 : (c2111 a b) * TCGen.eval a b TCGen.a = (c2050 a b) := tc_cong a b (p7208 a b) (p7034 a b) rfl
theorem p7210 : (c2050 a b) * TCGen.eval a b TCGen.A = (c2111 a b) := tc_inv a b (p7209 a b)
theorem p7214 : (c2052 a b) = (c2058 a b) := tc_sym (p7207 a b)
theorem p7215 : (c2052 a b) * TCGen.eval a b TCGen.B = (c2059 a b) := tc_cong a b (p7214 a b) (p6504 a b) rfl
theorem p7216 : (c2059 a b) * TCGen.eval a b TCGen.b = (c2052 a b) := tc_inv a b (p7215 a b)
theorem p7220 : (c2051 a b) * TCGen.eval a b TCGen.b = (c2275 a b) := rfl
theorem p7221 : (c2275 a b) * TCGen.eval a b TCGen.B = (c2051 a b) := tc_inv a b (p7220 a b)
theorem p7222 : (c2275 a b) * TCGen.eval a b TCGen.b = (c78 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p6482 a b)) (p6484 a b)) (p6486 a b)) (p7220 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6313 a b)) (p114 a b)) (p206 a b)) (p204 a b)) (p202 a b)) (p200 a b)) rfl
theorem p7223 : (c78 a b) * TCGen.eval a b TCGen.B = (c2275 a b) := tc_inv a b (p7222 a b)
theorem p7224 : (c2051 a b) * TCGen.eval a b TCGen.B = (c2276 a b) := rfl
theorem p7225 : (c2276 a b) * TCGen.eval a b TCGen.b = (c2051 a b) := tc_inv a b (p7224 a b)
theorem p7226 : (c2276 a b) * TCGen.eval a b TCGen.B = (c93 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p6496 a b)) (p7204 a b)) (p6486 a b)) (p7224 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p100 a b)) (p102 a b)) (p206 a b)) (p246 a b)) (p244 a b)) (p242 a b)) rfl
theorem p7227 : (c93 a b) * TCGen.eval a b TCGen.b = (c2276 a b) := tc_inv a b (p7226 a b)
theorem p7228 : (c2027 a b) * TCGen.eval a b TCGen.a = (c2277 a b) := rfl
theorem p7229 : (c2277 a b) * TCGen.eval a b TCGen.A = (c2027 a b) := tc_inv a b (p7228 a b)
theorem p7230 : (c2277 a b) * TCGen.eval a b TCGen.b = (c2278 a b) := rfl
theorem p7232 : (c2278 a b) * TCGen.eval a b TCGen.a = (c2279 a b) := rfl
theorem p7234 : (c2279 a b) * TCGen.eval a b TCGen.a = (c2280 a b) := rfl
theorem p7236 : (c2280 a b) * TCGen.eval a b TCGen.a = (c2281 a b) := rfl
theorem p7237 : (c2281 a b) * TCGen.eval a b TCGen.A = (c2280 a b) := tc_inv a b (p7236 a b)
theorem p7238 : (c2281 a b) * TCGen.eval a b TCGen.b = (c2282 a b) := rfl
theorem p7239 : (c2282 a b) * TCGen.eval a b TCGen.B = (c2281 a b) := tc_inv a b (p7238 a b)
theorem p7240 : (c2282 a b) * TCGen.eval a b TCGen.a = (c1173 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p7006 a b)) (p6282 a b)) (p6290 a b)) (p6146 a b)) (p6386 a b)) (p7228 a b)) (p7230 a b)) (p7232 a b)) (p7234 a b)) (p7236 a b)) (p7238 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6313 a b)) (p1093 a b)) (p3453 a b)) rfl
theorem p7241 : (c1173 a b) * TCGen.eval a b TCGen.A = (c2282 a b) := tc_inv a b (p7240 a b)
theorem p7242 : (c2222 a b) * TCGen.eval a b TCGen.b = (c2283 a b) := rfl
theorem p7243 : (c2283 a b) * TCGen.eval a b TCGen.B = (c2222 a b) := tc_inv a b (p7242 a b)
theorem p7244 : (c2283 a b) * TCGen.eval a b TCGen.A = (c2284 a b) := rfl
theorem p7245 : (c2284 a b) * TCGen.eval a b TCGen.a = (c2283 a b) := tc_inv a b (p7244 a b)
theorem p7246 : (c2283 a b) * TCGen.eval a b TCGen.a = (c2285 a b) := rfl
theorem p7247 : (c2285 a b) * TCGen.eval a b TCGen.A = (c2283 a b) := tc_inv a b (p7246 a b)
theorem p7248 : (c2285 a b) * TCGen.eval a b TCGen.b = (c2286 a b) := rfl
theorem p7249 : (c2286 a b) * TCGen.eval a b TCGen.B = (c2285 a b) := tc_inv a b (p7248 a b)
theorem p7250 : (c2286 a b) * TCGen.eval a b TCGen.A = (c2287 a b) := rfl
theorem p7251 : (c2287 a b) * TCGen.eval a b TCGen.a = (c2286 a b) := tc_inv a b (p7250 a b)
theorem p7252 : (c2287 a b) * TCGen.eval a b TCGen.a = (c2243 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p7006 a b)) (p6652 a b)) (p6837 a b)) (p6836 a b)) (p6996 a b)) (p7242 a b)) (p7244 a b)) (p7245 a b)) (p7246 a b)) (p7248 a b)) (p7250 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p6496 a b)) (p7103 a b)) rfl
theorem p7253 : (c2286 a b) = (c2243 a b) := tc_col a b rfl (p7251 a b) (p7252 a b)
theorem p7254 : (c2243 a b) = (c2286 a b) := tc_sym (p7253 a b)
theorem p7255 : (c2286 a b) = (c2243 a b) := tc_sym (p7254 a b)
theorem p7256 : (c2243 a b) = (c2286 a b) := tc_sym (p7255 a b)
theorem p7257 : (c2243 a b) * TCGen.eval a b TCGen.A = (c2287 a b) := tc_cong a b (p7256 a b) (p7250 a b) rfl
theorem p7258 : (c2287 a b) * TCGen.eval a b TCGen.a = (c2243 a b) := tc_inv a b (p7257 a b)
theorem p7259 : (c2243 a b) = (c2286 a b) := tc_sym (p7255 a b)
theorem p7260 : (c2243 a b) * TCGen.eval a b TCGen.B = (c2285 a b) := tc_cong a b (p7259 a b) (p7249 a b) rfl
theorem p7261 : (c2285 a b) * TCGen.eval a b TCGen.b = (c2243 a b) := tc_inv a b (p7260 a b)
theorem p7262 : (c2105 a b) * TCGen.eval a b TCGen.a = (c2288 a b) := rfl
theorem p7264 : (c2288 a b) * TCGen.eval a b TCGen.a = (c2289 a b) := rfl
theorem p7265 : (c2289 a b) * TCGen.eval a b TCGen.A = (c2288 a b) := tc_inv a b (p7264 a b)
theorem p7266 : (c2289 a b) * TCGen.eval a b TCGen.b = (c2290 a b) := rfl
theorem p7267 : (c2290 a b) * TCGen.eval a b TCGen.B = (c2289 a b) := tc_inv a b (p7266 a b)
theorem p7268 : (c2290 a b) * TCGen.eval a b TCGen.b = (c2291 a b) := rfl
theorem p7269 : (c2291 a b) * TCGen.eval a b TCGen.B = (c2290 a b) := tc_inv a b (p7268 a b)
theorem p7270 : (c2291 a b) * TCGen.eval a b TCGen.a = (c486 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p7006 a b)) (p6652 a b)) (p6650 a b)) (p7262 a b)) (p7264 a b)) (p7266 a b)) (p7268 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6313 a b)) (p114 a b)) (p206 a b)) (p1308 a b)) (p887 a b)) (p1365 a b)) (p1355 a b)) rfl
theorem p7271 : (c486 a b) * TCGen.eval a b TCGen.A = (c2291 a b) := tc_inv a b (p7270 a b)
theorem p7272 : (c2234 a b) * TCGen.eval a b TCGen.B = (c2292 a b) := rfl
theorem p7273 : (c2292 a b) * TCGen.eval a b TCGen.b = (c2234 a b) := tc_inv a b (p7272 a b)
theorem p7274 : (c2292 a b) * TCGen.eval a b TCGen.A = (c2293 a b) := rfl
theorem p7275 : (c2293 a b) * TCGen.eval a b TCGen.a = (c2292 a b) := tc_inv a b (p7274 a b)
theorem p7276 : (c2292 a b) * TCGen.eval a b TCGen.a = (c2294 a b) := rfl
theorem p7277 : (c2294 a b) * TCGen.eval a b TCGen.A = (c2292 a b) := tc_inv a b (p7276 a b)
theorem p7278 : (c2294 a b) * TCGen.eval a b TCGen.B = (c2164 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p7006 a b)) (p6642 a b)) (p6967 a b)) (p6966 a b)) (p7081 a b)) (p7272 a b)) (p7274 a b)) (p7275 a b)) (p7276 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p6482 a b)) (p7021 a b)) (p6847 a b)) (p6846 a b)) rfl
theorem p7279 : (c2164 a b) * TCGen.eval a b TCGen.b = (c2294 a b) := tc_inv a b (p7278 a b)
theorem p7280 : (c2101 a b) * TCGen.eval a b TCGen.a = (c2295 a b) := rfl
theorem p7281 : (c2295 a b) * TCGen.eval a b TCGen.A = (c2101 a b) := tc_inv a b (p7280 a b)
theorem p7282 : (c2295 a b) * TCGen.eval a b TCGen.a = (c2296 a b) := rfl
theorem p7284 : (c2296 a b) * TCGen.eval a b TCGen.B = (c2297 a b) := rfl
theorem p7286 : (c2297 a b) * TCGen.eval a b TCGen.B = (c2291 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p7006 a b)) (p6642 a b)) (p6640 a b)) (p7280 a b)) (p7282 a b)) (p7284 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p100 a b)) (p102 a b)) (p206 a b)) (p1308 a b)) (p877 a b)) (p879 a b)) (p1355 a b)) (p7271 a b)) rfl
theorem p7287 : (c2291 a b) * TCGen.eval a b TCGen.b = (c2297 a b) := tc_inv a b (p7286 a b)
theorem p7288 : (c2224 a b) * TCGen.eval a b TCGen.B = (c2298 a b) := rfl
theorem p7289 : (c2298 a b) * TCGen.eval a b TCGen.b = (c2224 a b) := tc_inv a b (p7288 a b)
theorem p7290 : (c2298 a b) * TCGen.eval a b TCGen.a = (c2299 a b) := rfl
theorem p7291 : (c2299 a b) * TCGen.eval a b TCGen.A = (c2298 a b) := tc_inv a b (p7290 a b)
theorem p7292 : (c2299 a b) * TCGen.eval a b TCGen.b = (c2300 a b) := rfl
theorem p7293 : (c2300 a b) * TCGen.eval a b TCGen.B = (c2299 a b) := tc_inv a b (p7292 a b)
theorem p7294 : (c2300 a b) * TCGen.eval a b TCGen.a = (c2301 a b) := rfl
theorem p7295 : (c2301 a b) * TCGen.eval a b TCGen.A = (c2300 a b) := tc_inv a b (p7294 a b)
theorem p7296 : (c2301 a b) * TCGen.eval a b TCGen.B = (c2302 a b) := rfl
theorem p7297 : (c2302 a b) * TCGen.eval a b TCGen.b = (c2301 a b) := tc_inv a b (p7296 a b)
theorem p7298 : (c2302 a b) * TCGen.eval a b TCGen.a = (c2303 a b) := rfl
theorem p7299 : (c2303 a b) * TCGen.eval a b TCGen.A = (c2302 a b) := tc_inv a b (p7298 a b)
theorem p7300 : (c2303 a b) * TCGen.eval a b TCGen.b = (c542 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p6482 a b)) (p7055 a b)) (p7288 a b)) (p7290 a b)) (p7292 a b)) (p7294 a b)) (p7296 a b)) (p7298 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p100 a b)) (p1243 a b)) (p1560 a b)) (p1558 a b)) (p1008 a b)) (p1569 a b)) rfl
theorem p7301 : (c542 a b) * TCGen.eval a b TCGen.B = (c2303 a b) := tc_inv a b (p7300 a b)
theorem p7302 : (c2294 a b) * TCGen.eval a b TCGen.a = (c2304 a b) := rfl
theorem p7303 : (c2304 a b) * TCGen.eval a b TCGen.A = (c2294 a b) := tc_inv a b (p7302 a b)
theorem p7304 : (c2304 a b) * TCGen.eval a b TCGen.b = (c2305 a b) := rfl
theorem p7305 : (c2305 a b) * TCGen.eval a b TCGen.B = (c2304 a b) := tc_inv a b (p7304 a b)
theorem p7306 : (c2305 a b) * TCGen.eval a b TCGen.A = (c2306 a b) := rfl
theorem p7307 : (c2306 a b) * TCGen.eval a b TCGen.a = (c2305 a b) := tc_inv a b (p7306 a b)
theorem p7308 : (c2306 a b) * TCGen.eval a b TCGen.b = (c2307 a b) := rfl
theorem p7309 : (c2307 a b) * TCGen.eval a b TCGen.B = (c2306 a b) := tc_inv a b (p7308 a b)
theorem p7310 : (c2307 a b) * TCGen.eval a b TCGen.a = (c2308 a b) := rfl
theorem p7311 : (c2308 a b) * TCGen.eval a b TCGen.A = (c2307 a b) := tc_inv a b (p7310 a b)
theorem p7312 : (c2308 a b) * TCGen.eval a b TCGen.b = (c2309 a b) := rfl
theorem p7313 : (c2309 a b) * TCGen.eval a b TCGen.B = (c2308 a b) := tc_inv a b (p7312 a b)
theorem p7314 : (c2309 a b) * TCGen.eval a b TCGen.A = (c2310 a b) := rfl
theorem p7315 : (c2310 a b) * TCGen.eval a b TCGen.a = (c2309 a b) := tc_inv a b (p7314 a b)
theorem p7316 : (c2310 a b) * TCGen.eval a b TCGen.b = (c854 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p6482 a b)) (p7021 a b)) (p7279 a b)) (p7302 a b)) (p7304 a b)) (p7306 a b)) (p7308 a b)) (p7310 a b)) (p7312 a b)) (p7314 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6313 a b)) (p1286 a b)) (p2505 a b)) (p2503 a b)) rfl
theorem p7317 : (c854 a b) * TCGen.eval a b TCGen.B = (c2310 a b) := tc_inv a b (p7316 a b)
theorem p7318 : (c2164 a b) * TCGen.eval a b TCGen.B = (c2311 a b) := rfl
theorem p7319 : (c2311 a b) * TCGen.eval a b TCGen.b = (c2164 a b) := tc_inv a b (p7318 a b)
theorem p7320 : (c2311 a b) * TCGen.eval a b TCGen.a = (c2312 a b) := rfl
theorem p7322 : (c2312 a b) * TCGen.eval a b TCGen.b = (c2313 a b) := rfl
theorem p7324 : (c2313 a b) * TCGen.eval a b TCGen.A = (c2314 a b) := rfl
theorem p7326 : (c2314 a b) * TCGen.eval a b TCGen.B = (c2315 a b) := rfl
theorem p7328 : (c2315 a b) * TCGen.eval a b TCGen.a = (c2316 a b) := rfl
theorem p7330 : (c2316 a b) * TCGen.eval a b TCGen.b = (c2317 a b) := rfl
theorem p7332 : (c2317 a b) * TCGen.eval a b TCGen.A = (c2318 a b) := rfl
theorem p7334 : (c2318 a b) * TCGen.eval a b TCGen.B = (c2319 a b) := rfl
theorem p7336 : (c2319 a b) * TCGen.eval a b TCGen.a = (c2246 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p6482 a b)) (p7021 a b)) (p7318 a b)) (p7320 a b)) (p7322 a b)) (p7324 a b)) (p7326 a b)) (p7328 a b)) (p7330 a b)) (p7332 a b)) (p7334 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p100 a b)) (p1377 a b)) (p7119 a b)) rfl
theorem p7337 : (c2246 a b) * TCGen.eval a b TCGen.A = (c2319 a b) := tc_inv a b (p7336 a b)
theorem p7338 : (c2227 a b) * TCGen.eval a b TCGen.b = (c2320 a b) := rfl
theorem p7339 : (c2320 a b) * TCGen.eval a b TCGen.B = (c2227 a b) := tc_inv a b (p7338 a b)
theorem p7340 : (c2320 a b) * TCGen.eval a b TCGen.b = (c452 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p6482 a b)) (p6484 a b)) (p7203 a b)) (p7063 a b)) (p7338 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6313 a b)) (p114 a b)) (p103 a b)) (p1243 a b)) (p1560 a b)) (p1651 a b)) (p6330 a b)) (p1239 a b)) (p1237 a b)) rfl
theorem p7341 : (c452 a b) * TCGen.eval a b TCGen.B = (c2320 a b) := tc_inv a b (p7340 a b)
theorem p7342 : (c2298 a b) * TCGen.eval a b TCGen.B = (c2321 a b) := rfl
theorem p7343 : (c2321 a b) * TCGen.eval a b TCGen.b = (c2298 a b) := tc_inv a b (p7342 a b)
theorem p7344 : (c2321 a b) * TCGen.eval a b TCGen.B = (c2241 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p6480 a b)) (p6496 a b)) (p7204 a b)) (p6485 a b)) (p7055 a b)) (p7288 a b)) (p7342 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c39 a b)) (p100 a b)) (p102 a b)) (p115 a b)) (p1093 a b)) (p1091 a b)) (p958 a b)) (p1276 a b)) (p7102 a b)) rfl
theorem p7345 : (c2241 a b) * TCGen.eval a b TCGen.b = (c2321 a b) := tc_inv a b (p7344 a b)
theorem p7346 : (c470 a b) * TCGen.eval a b TCGen.a = (c2322 a b) := rfl
theorem p7347 : (c2322 a b) * TCGen.eval a b TCGen.A = (c470 a b) := tc_inv a b (p7346 a b)
theorem p7349 : (c492 a b) * TCGen.eval a b TCGen.a = (c40 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p1379 a b)) (p1381 a b)) (path_nil a b (c40 a b)) rfl
theorem p7350 : (c492 a b) = (c455 a b) := tc_col_i a b (p7349 a b) (p1243 a b) rfl
theorem p7351 : (c455 a b) = (c492 a b) := tc_sym (p7350 a b)
theorem p7352 : (c492 a b) = (c455 a b) := tc_sym (p7351 a b)
theorem p7353 : (c455 a b) = (c492 a b) := tc_sym (p7352 a b)
theorem p7354 : (c874 a b) = (c491 a b) := tc_col a b (p7353 a b) (p2556 a b) (p1382 a b)
theorem p7355 : (c491 a b) = (c874 a b) := tc_sym (p7354 a b)
theorem p7356 : (c874 a b) = (c491 a b) := tc_sym (p7355 a b)
theorem p7357 : (c455 a b) = (c492 a b) := tc_sym (p7352 a b)
theorem p7358 : (c538 a b) = (c493 a b) := tc_col a b (p7357 a b) (p1560 a b) (p1383 a b)
theorem p7359 : (c493 a b) = (c538 a b) := tc_sym (p7358 a b)
theorem p7360 : (c538 a b) = (c493 a b) := tc_sym (p7359 a b)
theorem p7361 : (c491 a b) = (c874 a b) := tc_sym (p7356 a b)
theorem p7362 : (c491 a b) * TCGen.eval a b TCGen.a = (c455 a b) := tc_cong a b (p7361 a b) (p2557 a b) rfl
theorem p7363 : (c455 a b) * TCGen.eval a b TCGen.A = (c491 a b) := tc_inv a b (p7362 a b)
theorem p7364 : (c491 a b) = (c874 a b) := tc_sym (p7356 a b)
theorem p7365 : (c490 a b) = (c2175 a b) := tc_col a b (p7364 a b) (p1380 a b) (p7042 a b)
theorem p7366 : (c2175 a b) = (c490 a b) := tc_sym (p7365 a b)
theorem p7367 : (c491 a b) = (c874 a b) := tc_sym (p7356 a b)
theorem p7368 : (c491 a b) * TCGen.eval a b TCGen.b = (c1495 a b) := tc_cong a b (p7367 a b) (p4509 a b) rfl
theorem p7369 : (c1495 a b) * TCGen.eval a b TCGen.B = (c491 a b) := tc_inv a b (p7368 a b)
theorem p7370 : (c493 a b) = (c538 a b) := tc_sym (p7360 a b)
theorem p7371 : (c494 a b) = (c589 a b) := tc_col a b (p7370 a b) (p1385 a b) (p1705 a b)
theorem p7372 : (c589 a b) = (c494 a b) := tc_sym (p7371 a b)
theorem p7373 : (c493 a b) = (c538 a b) := tc_sym (p7360 a b)
theorem p7374 : (c493 a b) * TCGen.eval a b TCGen.A = (c390 a b) := tc_cong a b (p7373 a b) (p1558 a b) rfl
theorem p7375 : (c390 a b) * TCGen.eval a b TCGen.a = (c493 a b) := tc_inv a b (p7374 a b)
theorem p7376 : (c493 a b) = (c538 a b) := tc_sym (p7360 a b)
theorem p7377 : (c493 a b) * TCGen.eval a b TCGen.b = (c455 a b) := tc_cong a b (p7376 a b) (p1559 a b) rfl
theorem p7378 : (c455 a b) * TCGen.eval a b TCGen.B = (c493 a b) := tc_inv a b (p7377 a b)
theorem p7379 : (c493 a b) = (c538 a b) := tc_sym (p7360 a b)
theorem p7380 : (c493 a b) * TCGen.eval a b TCGen.B = (c566 a b) := tc_cong a b (p7379 a b) (p1651 a b) rfl
theorem p7381 : (c566 a b) * TCGen.eval a b TCGen.b = (c493 a b) := tc_inv a b (p7380 a b)
theorem p7382 : (c490 a b) = (c2175 a b) := tc_sym (p7366 a b)
theorem p7383 : (c1189 a b) = (c2174 a b) := tc_col a b (p7382 a b) (p3492 a b) (p6877 a b)
theorem p7384 : (c2174 a b) = (c1189 a b) := tc_sym (p7383 a b)
theorem p7385 : (c494 a b) = (c589 a b) := tc_sym (p7372 a b)
theorem p7386 : (c495 a b) = (c1557 a b) := tc_col a b (p7385 a b) (p1387 a b) (p4751 a b)
theorem p7387 : (c1557 a b) = (c495 a b) := tc_sym (p7386 a b)
theorem p7388 : (c494 a b) = (c589 a b) := tc_sym (p7372 a b)
theorem p7389 : (c755 a b) = (c863 a b) := tc_col a b (p7388 a b) (p2354 a b) (p2526 a b)
theorem p7390 : (c863 a b) = (c755 a b) := tc_sym (p7389 a b)
theorem p7391 : (c1189 a b) = (c2174 a b) := tc_sym (p7384 a b)
theorem p7392 : (c1190 a b) = (c2173 a b) := tc_col a b (p7391 a b) (p3494 a b) (p6875 a b)
theorem p7393 : (c2173 a b) = (c1190 a b) := tc_sym (p7392 a b)
theorem p7394 : (c495 a b) = (c1557 a b) := tc_sym (p7387 a b)
theorem p7395 : (c560 a b) = (c1558 a b) := tc_col a b (p7394 a b) (p1638 a b) (p4753 a b)
theorem p7396 : (c1558 a b) = (c560 a b) := tc_sym (p7395 a b)
theorem p7397 : (c755 a b) = (c863 a b) := tc_sym (p7390 a b)
theorem p7398 : (c756 a b) = (c709 a b) := tc_col a b (p7397 a b) (p2230 a b) (p2528 a b)
theorem p7399 : (c709 a b) = (c756 a b) := tc_sym (p7398 a b)
theorem p7400 : (c756 a b) = (c709 a b) := tc_sym (p7399 a b)
theorem p7401 : (c755 a b) = (c863 a b) := tc_sym (p7390 a b)
theorem p7402 : (c646 a b) = (c2259 a b) := tc_col a b (p7401 a b) (p2229 a b) (p7149 a b)
theorem p7403 : (c2259 a b) = (c646 a b) := tc_sym (p7402 a b)
theorem p7404 : (c1190 a b) = (c2173 a b) := tc_sym (p7393 a b)
theorem p7405 : (c1190 a b) * TCGen.eval a b TCGen.A = (c2022 a b) := tc_cong a b (p7404 a b) (p6873 a b) rfl
theorem p7406 : (c2022 a b) * TCGen.eval a b TCGen.a = (c1190 a b) := tc_inv a b (p7405 a b)
theorem p7407 : (c560 a b) = (c1558 a b) := tc_sym (p7396 a b)
theorem p7408 : (c573 a b) = (c1527 a b) := tc_col a b (p7407 a b) (p1667 a b) (p4755 a b)
theorem p7409 : (c1527 a b) = (c573 a b) := tc_sym (p7408 a b)
theorem p7410 : (c709 a b) = (c756 a b) := tc_sym (p7400 a b)
theorem p7411 : (c709 a b) * TCGen.eval a b TCGen.A = (c755 a b) := tc_cong a b (p7410 a b) (p2231 a b) rfl
theorem p7412 : (c755 a b) * TCGen.eval a b TCGen.a = (c709 a b) := tc_inv a b (p7411 a b)
theorem p7413 : (c709 a b) = (c756 a b) := tc_sym (p7400 a b)
theorem p7414 : (c709 a b) * TCGen.eval a b TCGen.B = (c757 a b) := tc_cong a b (p7413 a b) (p2232 a b) rfl
theorem p7415 : (c757 a b) * TCGen.eval a b TCGen.b = (c709 a b) := tc_inv a b (p7414 a b)
theorem p7416 : (c646 a b) = (c2259 a b) := tc_sym (p7403 a b)
theorem p7417 : (c824 a b) = (c2260 a b) := tc_col a b (p7416 a b) (p2432 a b) (p7151 a b)
theorem p7418 : (c2260 a b) = (c824 a b) := tc_sym (p7417 a b)
theorem p7419 : (c573 a b) = (c1527 a b) := tc_sym (p7409 a b)
theorem p7420 : (c1413 a b) = (c559 a b) := tc_col a b (p7419 a b) (p4241 a b) (p4670 a b)
theorem p7421 : (c559 a b) = (c1413 a b) := tc_sym (p7420 a b)
theorem p7422 : (c1413 a b) = (c559 a b) := tc_sym (p7421 a b)
theorem p7423 : (c824 a b) = (c2260 a b) := tc_sym (p7418 a b)
theorem p7424 : (c826 a b) = (c2261 a b) := tc_col a b (p7423 a b) (p2436 a b) (p7153 a b)
theorem p7425 : (c2261 a b) = (c826 a b) := tc_sym (p7424 a b)
theorem p7426 : (c559 a b) = (c1413 a b) := tc_sym (p7422 a b)
theorem p7427 : (c559 a b) * TCGen.eval a b TCGen.A = (c573 a b) := tc_cong a b (p7426 a b) (p4242 a b) rfl
theorem p7428 : (c573 a b) * TCGen.eval a b TCGen.a = (c559 a b) := tc_inv a b (p7427 a b)
theorem p7429 : (c559 a b) = (c1413 a b) := tc_sym (p7422 a b)
theorem p7430 : (c1525 a b) = (c1414 a b) := tc_col a b (p7429 a b) (p4672 a b) (p4243 a b)
theorem p7431 : (c1414 a b) = (c1525 a b) := tc_sym (p7430 a b)
theorem p7432 : (c1525 a b) = (c1414 a b) := tc_sym (p7431 a b)
theorem p7433 : (c826 a b) = (c2261 a b) := tc_sym (p7425 a b)
theorem p7434 : (c826 a b) * TCGen.eval a b TCGen.b = (c2262 a b) := tc_cong a b (p7433 a b) (p7155 a b) rfl
theorem p7435 : (c2262 a b) * TCGen.eval a b TCGen.B = (c826 a b) := tc_inv a b (p7434 a b)
theorem p7436 : (c1414 a b) = (c1525 a b) := tc_sym (p7432 a b)
theorem p7437 : (c1415 a b) = (c1577 a b) := tc_col a b (p7436 a b) (p4245 a b) (p4800 a b)
theorem p7438 : (c1577 a b) = (c1415 a b) := tc_sym (p7437 a b)
theorem p7439 : (c1414 a b) = (c1525 a b) := tc_sym (p7432 a b)
theorem p7440 : (c1414 a b) * TCGen.eval a b TCGen.A = (c1268 a b) := tc_cong a b (p7439 a b) (p4659 a b) rfl
theorem p7441 : (c1268 a b) * TCGen.eval a b TCGen.a = (c1414 a b) := tc_inv a b (p7440 a b)
theorem p7442 : (c1414 a b) = (c1525 a b) := tc_sym (p7432 a b)
theorem p7443 : (c1414 a b) * TCGen.eval a b TCGen.b = (c559 a b) := tc_cong a b (p7442 a b) (p4673 a b) rfl
theorem p7444 : (c559 a b) * TCGen.eval a b TCGen.B = (c1414 a b) := tc_inv a b (p7443 a b)
theorem p7445 : (c1415 a b) = (c1577 a b) := tc_sym (p7438 a b)
theorem p7446 : (c1415 a b) * TCGen.eval a b TCGen.B = (c1576 a b) := tc_cong a b (p7445 a b) (p4798 a b) rfl
theorem p7447 : (c1576 a b) * TCGen.eval a b TCGen.b = (c1415 a b) := tc_inv a b (p7446 a b)
theorem p7448 : (c2247 a b) * TCGen.eval a b TCGen.B = (c410 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p7119 a b)) (p7121 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p102 a b)) (p206 a b)) (p246 a b)) (p1105 a b)) rfl
theorem p7449 : (c410 a b) * TCGen.eval a b TCGen.b = (c2247 a b) := tc_inv a b (p7448 a b)
theorem p7450 : (c1496 a b) * TCGen.eval a b TCGen.a = (c2323 a b) := rfl
theorem p7451 : (c2323 a b) * TCGen.eval a b TCGen.A = (c1496 a b) := tc_inv a b (p7450 a b)
theorem p7452 : (c2323 a b) * TCGen.eval a b TCGen.b = (c2324 a b) := rfl
theorem p7454 : (c2324 a b) * TCGen.eval a b TCGen.a = (c2210 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p1379 a b)) (p7368 a b)) (p4511 a b)) (p7450 a b)) (p7452 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p101 a b)) (p99 a b)) (p6281 a b)) (p6642 a b)) (p6967 a b)) rfl
theorem p7456 : (c491 a b) * TCGen.eval a b TCGen.B = (c2325 a b) := rfl
theorem p7457 : (c2325 a b) * TCGen.eval a b TCGen.b = (c491 a b) := tc_inv a b (p7456 a b)
theorem p7458 : (c2325 a b) * TCGen.eval a b TCGen.a = (c2326 a b) := rfl
theorem p7459 : (c2326 a b) * TCGen.eval a b TCGen.A = (c2325 a b) := tc_inv a b (p7458 a b)
theorem p7460 : (c2326 a b) * TCGen.eval a b TCGen.a = (c2327 a b) := rfl
theorem p7461 : (c2327 a b) * TCGen.eval a b TCGen.A = (c2326 a b) := tc_inv a b (p7460 a b)
theorem p7462 : (c2327 a b) * TCGen.eval a b TCGen.B = (c420 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p1379 a b)) (p7456 a b)) (p7458 a b)) (p7460 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p102 a b)) (p206 a b)) (p1308 a b)) (p877 a b)) (p1319 a b)) (p1155 a b)) rfl
theorem p7463 : (c420 a b) * TCGen.eval a b TCGen.b = (c2327 a b) := tc_inv a b (p7462 a b)
theorem p7464 : (c2128 a b) * TCGen.eval a b TCGen.b = (c2246 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p3492 a b)) (p3494 a b)) (p3495 a b)) (p7051 a b)) (p6704 a b)) (p6703 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p7119 a b)) (p7337 a b)) (p7336 a b)) rfl
theorem p7465 : (c2128 a b) = (c2266 a b) := tc_col_i a b (p7464 a b) (p7167 a b) rfl
theorem p7466 : (c2266 a b) = (c2128 a b) := tc_sym (p7465 a b)
theorem p7467 : (c2128 a b) = (c2266 a b) := tc_sym (p7466 a b)
theorem p7468 : (c2128 a b) * TCGen.eval a b TCGen.b = (c2246 a b) := tc_cong a b (p7467 a b) (p7168 a b) rfl
theorem p7469 : (c2246 a b) * TCGen.eval a b TCGen.B = (c2128 a b) := tc_inv a b (p7468 a b)
theorem p7470 : (c2128 a b) = (c2266 a b) := tc_sym (p7466 a b)
theorem p7471 : (c1189 a b) = (c2267 a b) := tc_col a b (p7470 a b) (p7052 a b) (p7169 a b)
theorem p7472 : (c2267 a b) = (c1189 a b) := tc_sym (p7471 a b)
theorem p7473 : (c1189 a b) = (c2267 a b) := tc_sym (p7472 a b)
theorem p7474 : (c2021 a b) = (c2268 a b) := tc_col a b (p7473 a b) (p7048 a b) (p7171 a b)
theorem p7475 : (c2268 a b) = (c2021 a b) := tc_sym (p7474 a b)
theorem p7476 : (c2021 a b) = (c2268 a b) := tc_sym (p7475 a b)
theorem p7477 : (c2150 a b) = (c2158 a b) := tc_col a b (p7476 a b) (p6756 a b) (p7173 a b)
theorem p7478 : (c2158 a b) = (c2150 a b) := tc_sym (p7477 a b)
theorem p7479 : (c2150 a b) = (c2158 a b) := tc_sym (p7478 a b)
theorem p7480 : (c2149 a b) = (c2011 a b) := tc_col a b (p7479 a b) (p6754 a b) (p6777 a b)
theorem p7481 : (c2011 a b) = (c2149 a b) := tc_sym (p7480 a b)
theorem p7482 : (c2149 a b) = (c2011 a b) := tc_sym (p7481 a b)
theorem p7483 : (c2011 a b) = (c2149 a b) := tc_sym (p7482 a b)
theorem p7484 : (c2009 a b) = (c2148 a b) := tc_col a b (p7483 a b) (p6345 a b) (p6752 a b)
theorem p7485 : (c2148 a b) = (c2009 a b) := tc_sym (p7484 a b)
theorem p7486 : (c2011 a b) = (c2149 a b) := tc_sym (p7482 a b)
theorem p7487 : (c2011 a b) * TCGen.eval a b TCGen.b = (c2150 a b) := tc_cong a b (p7486 a b) (p6753 a b) rfl
theorem p7488 : (c2150 a b) * TCGen.eval a b TCGen.B = (c2011 a b) := tc_inv a b (p7487 a b)
theorem p7489 : (c2009 a b) = (c2148 a b) := tc_sym (p7485 a b)
theorem p7490 : (c2155 a b) = (c2147 a b) := tc_col a b (p7489 a b) (p6767 a b) (p6750 a b)
theorem p7491 : (c2147 a b) = (c2155 a b) := tc_sym (p7490 a b)
theorem p7492 : (c2155 a b) = (c2147 a b) := tc_sym (p7491 a b)
theorem p7493 : (c2147 a b) = (c2155 a b) := tc_sym (p7492 a b)
theorem p7494 : (c2147 a b) * TCGen.eval a b TCGen.b = (c2009 a b) := tc_cong a b (p7493 a b) (p6768 a b) rfl
theorem p7495 : (c2009 a b) * TCGen.eval a b TCGen.B = (c2147 a b) := tc_inv a b (p7494 a b)
theorem p7496 : (c2128 a b) * TCGen.eval a b TCGen.a = (c2328 a b) := rfl
theorem p7498 : (c2328 a b) * TCGen.eval a b TCGen.b = (c2329 a b) := rfl
theorem p7499 : (c2329 a b) * TCGen.eval a b TCGen.B = (c2328 a b) := tc_inv a b (p7498 a b)
theorem p7500 : (c2329 a b) * TCGen.eval a b TCGen.b = (c2330 a b) := rfl
theorem p7501 : (c2330 a b) * TCGen.eval a b TCGen.B = (c2329 a b) := tc_inv a b (p7500 a b)
theorem p7502 : (c2330 a b) * TCGen.eval a b TCGen.a = (c369 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p3492 a b)) (p7051 a b)) (p7496 a b)) (p7498 a b)) (p7500 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p101 a b)) (p6313 a b)) (p1093 a b)) (p6333 a b)) (p1277 a b)) rfl
theorem p7503 : (c369 a b) * TCGen.eval a b TCGen.A = (c2330 a b) := tc_inv a b (p7502 a b)
theorem p7504 : (c2328 a b) * TCGen.eval a b TCGen.B = (c2331 a b) := rfl
theorem p7505 : (c2331 a b) * TCGen.eval a b TCGen.b = (c2328 a b) := tc_inv a b (p7504 a b)
theorem p7506 : (c2331 a b) * TCGen.eval a b TCGen.B = (c2330 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p7119 a b)) (p7469 a b)) (p7496 a b)) (p7504 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p102 a b)) (p115 a b)) (p1093 a b)) (p1091 a b)) (p958 a b)) (p7503 a b)) rfl
theorem p7507 : (c2330 a b) * TCGen.eval a b TCGen.b = (c2331 a b) := tc_inv a b (p7506 a b)
theorem p7508 : (c2253 a b) * TCGen.eval a b TCGen.a = (c2332 a b) := rfl
theorem p7509 : (c2332 a b) * TCGen.eval a b TCGen.A = (c2253 a b) := tc_inv a b (p7508 a b)
theorem p7510 : (c2332 a b) * TCGen.eval a b TCGen.a = (c2333 a b) := rfl
theorem p7511 : (c2333 a b) * TCGen.eval a b TCGen.A = (c2332 a b) := tc_inv a b (p7510 a b)
theorem p7512 : (c2333 a b) * TCGen.eval a b TCGen.b = (c2334 a b) := rfl
theorem p7514 : (c2334 a b) * TCGen.eval a b TCGen.a = (c2287 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p1379 a b)) (p7362 a b)) (p1241 a b)) (p7135 a b)) (p7508 a b)) (p7510 a b)) (p7512 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p101 a b)) (p99 a b)) (p6281 a b)) (p7007 a b)) (p6496 a b)) (p7103 a b)) (p7257 a b)) rfl
theorem p7516 : (c1497 a b) * TCGen.eval a b TCGen.a = (c2335 a b) := rfl
theorem p7517 : (c2335 a b) * TCGen.eval a b TCGen.A = (c1497 a b) := tc_inv a b (p7516 a b)
theorem p7518 : (c2335 a b) * TCGen.eval a b TCGen.b = (c2336 a b) := rfl
theorem p7519 : (c2336 a b) * TCGen.eval a b TCGen.B = (c2335 a b) := tc_inv a b (p7518 a b)
theorem p7520 : (c2336 a b) * TCGen.eval a b TCGen.A = (c2337 a b) := rfl
theorem p7521 : (c2337 a b) * TCGen.eval a b TCGen.a = (c2336 a b) := tc_inv a b (p7520 a b)
theorem p7522 : (c2337 a b) * TCGen.eval a b TCGen.a = (c2319 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p1379 a b)) (p7368 a b)) (p7191 a b)) (p7190 a b)) (p4511 a b)) (p4513 a b)) (p4515 a b)) (p4516 a b)) (p7516 a b)) (p7518 a b)) (p7520 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p7119 a b)) (p7337 a b)) rfl
theorem p7523 : (c2336 a b) = (c2319 a b) := tc_col a b rfl (p7521 a b) (p7522 a b)
theorem p7524 : (c2319 a b) = (c2336 a b) := tc_sym (p7523 a b)
theorem p7525 : (c2336 a b) = (c2319 a b) := tc_sym (p7524 a b)
theorem p7526 : (c2319 a b) = (c2336 a b) := tc_sym (p7525 a b)
theorem p7527 : (c2319 a b) * TCGen.eval a b TCGen.A = (c2337 a b) := tc_cong a b (p7526 a b) (p7520 a b) rfl
theorem p7528 : (c2337 a b) * TCGen.eval a b TCGen.a = (c2319 a b) := tc_inv a b (p7527 a b)
theorem p7529 : (c2319 a b) = (c2336 a b) := tc_sym (p7525 a b)
theorem p7530 : (c2319 a b) * TCGen.eval a b TCGen.B = (c2335 a b) := tc_cong a b (p7529 a b) (p7519 a b) rfl
theorem p7531 : (c2335 a b) * TCGen.eval a b TCGen.b = (c2319 a b) := tc_inv a b (p7530 a b)
theorem p7532 : (c1495 a b) * TCGen.eval a b TCGen.b = (c2338 a b) := rfl
theorem p7533 : (c2338 a b) * TCGen.eval a b TCGen.B = (c1495 a b) := tc_inv a b (p7532 a b)
theorem p7534 : (c2338 a b) * TCGen.eval a b TCGen.a = (c2339 a b) := rfl
theorem p7535 : (c2339 a b) * TCGen.eval a b TCGen.A = (c2338 a b) := tc_inv a b (p7534 a b)
theorem p7536 : (c2339 a b) * TCGen.eval a b TCGen.a = (c2340 a b) := rfl
theorem p7537 : (c2340 a b) * TCGen.eval a b TCGen.A = (c2339 a b) := tc_inv a b (p7536 a b)
theorem p7538 : (c2340 a b) * TCGen.eval a b TCGen.b = (c2341 a b) := rfl
theorem p7539 : (c2341 a b) * TCGen.eval a b TCGen.B = (c2340 a b) := tc_inv a b (p7538 a b)
theorem p7540 : (c2341 a b) * TCGen.eval a b TCGen.b = (c2342 a b) := rfl
theorem p7541 : (c2342 a b) * TCGen.eval a b TCGen.B = (c2341 a b) := tc_inv a b (p7540 a b)
theorem p7542 : (c2342 a b) * TCGen.eval a b TCGen.a = (c2343 a b) := rfl
theorem p7543 : (c2343 a b) * TCGen.eval a b TCGen.A = (c2342 a b) := tc_inv a b (p7542 a b)
theorem p7544 : (c2343 a b) * TCGen.eval a b TCGen.a = (c2344 a b) := rfl
theorem p7545 : (c2344 a b) * TCGen.eval a b TCGen.A = (c2343 a b) := tc_inv a b (p7544 a b)
theorem p7546 : (c2344 a b) * TCGen.eval a b TCGen.b = (c2272 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p1379 a b)) (p7368 a b)) (p7532 a b)) (p7534 a b)) (p7536 a b)) (p7538 a b)) (p7540 a b)) (p7542 a b)) (p7544 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p101 a b)) (p6313 a b)) (p1093 a b)) (p3453 a b)) (p7185 a b)) rfl
theorem p7547 : (c2272 a b) * TCGen.eval a b TCGen.B = (c2344 a b) := tc_inv a b (p7546 a b)
theorem p7548 : (c2325 a b) * TCGen.eval a b TCGen.A = (c2345 a b) := rfl
theorem p7549 : (c2345 a b) * TCGen.eval a b TCGen.a = (c2325 a b) := tc_inv a b (p7548 a b)
theorem p7550 : (c2326 a b) * TCGen.eval a b TCGen.B = (c2346 a b) := rfl
theorem p7551 : (c2346 a b) * TCGen.eval a b TCGen.b = (c2326 a b) := tc_inv a b (p7550 a b)
theorem p7552 : (c2346 a b) * TCGen.eval a b TCGen.A = (c2347 a b) := rfl
theorem p7553 : (c2347 a b) * TCGen.eval a b TCGen.a = (c2346 a b) := tc_inv a b (p7552 a b)
theorem p7554 : (c2346 a b) * TCGen.eval a b TCGen.a = (c2348 a b) := rfl
theorem p7555 : (c2348 a b) * TCGen.eval a b TCGen.A = (c2346 a b) := tc_inv a b (p7554 a b)
theorem p7556 : (c2348 a b) * TCGen.eval a b TCGen.B = (c1190 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p1379 a b)) (p7456 a b)) (p7548 a b)) (p7549 a b)) (p7458 a b)) (p7550 a b)) (p7552 a b)) (p7553 a b)) (p7554 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p3492 a b)) (p3494 a b)) (p7405 a b)) (p7406 a b)) rfl
theorem p7557 : (c1190 a b) * TCGen.eval a b TCGen.b = (c2348 a b) := tc_inv a b (p7556 a b)
theorem p7558 : (c2325 a b) * TCGen.eval a b TCGen.B = (c2349 a b) := rfl
theorem p7559 : (c2349 a b) * TCGen.eval a b TCGen.b = (c2325 a b) := tc_inv a b (p7558 a b)
theorem p7560 : (c2349 a b) * TCGen.eval a b TCGen.a = (c2350 a b) := rfl
theorem p7562 : (c2350 a b) * TCGen.eval a b TCGen.a = (c2351 a b) := rfl
theorem p7564 : (c2351 a b) * TCGen.eval a b TCGen.B = (c2352 a b) := rfl
theorem p7566 : (c2352 a b) * TCGen.eval a b TCGen.B = (c2353 a b) := rfl
theorem p7567 : (c2353 a b) * TCGen.eval a b TCGen.b = (c2352 a b) := tc_inv a b (p7566 a b)
theorem p7568 : (c2353 a b) * TCGen.eval a b TCGen.a = (c2354 a b) := rfl
theorem p7569 : (c2354 a b) * TCGen.eval a b TCGen.A = (c2353 a b) := tc_inv a b (p7568 a b)
theorem p7570 : (c2354 a b) * TCGen.eval a b TCGen.a = (c2355 a b) := rfl
theorem p7571 : (c2355 a b) * TCGen.eval a b TCGen.A = (c2354 a b) := tc_inv a b (p7570 a b)
theorem p7572 : (c2355 a b) * TCGen.eval a b TCGen.B = (c2356 a b) := rfl
theorem p7573 : (c2356 a b) * TCGen.eval a b TCGen.b = (c2355 a b) := tc_inv a b (p7572 a b)
theorem p7574 : (c2356 a b) * TCGen.eval a b TCGen.B = (c1173 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p1379 a b)) (p7456 a b)) (p7558 a b)) (p7560 a b)) (p7562 a b)) (p7564 a b)) (p7566 a b)) (p7568 a b)) (p7570 a b)) (p7572 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p102 a b)) (p115 a b)) (p1093 a b)) (p3453 a b)) rfl
theorem p7575 : (c1173 a b) * TCGen.eval a b TCGen.b = (c2356 a b) := tc_inv a b (p7574 a b)
theorem p7576 : (c2150 a b) * TCGen.eval a b TCGen.a = (c2357 a b) := rfl
theorem p7577 : (c2357 a b) * TCGen.eval a b TCGen.A = (c2150 a b) := tc_inv a b (p7576 a b)
theorem p7578 : (c2357 a b) * TCGen.eval a b TCGen.b = (c2358 a b) := rfl
theorem p7579 : (c2358 a b) * TCGen.eval a b TCGen.B = (c2357 a b) := tc_inv a b (p7578 a b)
theorem p7580 : (c2358 a b) * TCGen.eval a b TCGen.a = (c2359 a b) := rfl
theorem p7581 : (c2359 a b) * TCGen.eval a b TCGen.A = (c2358 a b) := tc_inv a b (p7580 a b)
theorem p7582 : (c2359 a b) * TCGen.eval a b TCGen.B = (c2360 a b) := rfl
theorem p7583 : (c2360 a b) * TCGen.eval a b TCGen.b = (c2359 a b) := tc_inv a b (p7582 a b)
theorem p7584 : (c2360 a b) * TCGen.eval a b TCGen.a = (c2361 a b) := rfl
theorem p7585 : (c2361 a b) * TCGen.eval a b TCGen.A = (c2360 a b) := tc_inv a b (p7584 a b)
theorem p7586 : (c2361 a b) * TCGen.eval a b TCGen.b = (c2362 a b) := rfl
theorem p7587 : (c2362 a b) * TCGen.eval a b TCGen.B = (c2361 a b) := tc_inv a b (p7586 a b)
theorem p7588 : (c2362 a b) * TCGen.eval a b TCGen.a = (c2363 a b) := rfl
theorem p7589 : (c2363 a b) * TCGen.eval a b TCGen.A = (c2362 a b) := tc_inv a b (p7588 a b)
theorem p7590 : (c2363 a b) * TCGen.eval a b TCGen.B = (c502 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p3492 a b)) (p7048 a b)) (p6756 a b)) (p7576 a b)) (p7578 a b)) (p7580 a b)) (p7582 a b)) (p7584 a b)) (p7586 a b)) (p7588 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p102 a b)) (p206 a b)) (p204 a b)) (p1413 a b)) rfl
theorem p7591 : (c502 a b) * TCGen.eval a b TCGen.b = (c2363 a b) := tc_inv a b (p7590 a b)
theorem p7592 : (c2348 a b) * TCGen.eval a b TCGen.a = (c2364 a b) := rfl
theorem p7594 : (c2364 a b) * TCGen.eval a b TCGen.b = (c2365 a b) := rfl
theorem p7596 : (c2365 a b) * TCGen.eval a b TCGen.A = (c2366 a b) := rfl
theorem p7597 : (c2366 a b) * TCGen.eval a b TCGen.a = (c2365 a b) := tc_inv a b (p7596 a b)
theorem p7598 : (c2366 a b) * TCGen.eval a b TCGen.b = (c2367 a b) := rfl
theorem p7600 : (c2367 a b) * TCGen.eval a b TCGen.a = (c2368 a b) := rfl
theorem p7601 : (c2368 a b) * TCGen.eval a b TCGen.A = (c2367 a b) := tc_inv a b (p7600 a b)
theorem p7602 : (c2368 a b) * TCGen.eval a b TCGen.b = (c2369 a b) := rfl
theorem p7603 : (c2369 a b) * TCGen.eval a b TCGen.B = (c2368 a b) := tc_inv a b (p7602 a b)
theorem p7604 : (c2369 a b) * TCGen.eval a b TCGen.A = (c2285 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p3492 a b)) (p3494 a b)) (p7557 a b)) (p7592 a b)) (p7594 a b)) (p7596 a b)) (p7598 a b)) (p7600 a b)) (p7602 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p101 a b)) (p6480 a b)) (p6496 a b)) (p7103 a b)) (p7260 a b)) rfl
theorem p7605 : (c2285 a b) * TCGen.eval a b TCGen.a = (c2369 a b) := tc_inv a b (p7604 a b)
theorem p7606 : (c2248 a b) * TCGen.eval a b TCGen.b = (c2370 a b) := rfl
theorem p7607 : (c2370 a b) * TCGen.eval a b TCGen.B = (c2248 a b) := tc_inv a b (p7606 a b)
theorem p7608 : (c2370 a b) * TCGen.eval a b TCGen.b = (c2371 a b) := rfl
theorem p7609 : (c2371 a b) * TCGen.eval a b TCGen.B = (c2370 a b) := tc_inv a b (p7608 a b)
theorem p7610 : (c2371 a b) * TCGen.eval a b TCGen.a = (c2372 a b) := rfl
theorem p7611 : (c2372 a b) * TCGen.eval a b TCGen.A = (c2371 a b) := tc_inv a b (p7610 a b)
theorem p7612 : (c2372 a b) * TCGen.eval a b TCGen.b = (c79 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p1377 a b)) (p3492 a b)) (p7051 a b)) (p7468 a b)) (p7121 a b)) (p7123 a b)) (p7606 a b)) (p7608 a b)) (p7610 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c40 a b)) (p101 a b)) (p6313 a b)) (p114 a b)) (p206 a b)) (p204 a b)) (p202 a b)) rfl
theorem p7613 : (c79 a b) * TCGen.eval a b TCGen.B = (c2372 a b) := tc_inv a b (p7612 a b)
theorem p7614 : (c2247 a b) * TCGen.eval a b TCGen.a = (c2373 a b) := rfl
theorem p7615 : (c2373 a b) * TCGen.eval a b TCGen.A = (c2247 a b) := tc_inv a b (p7614 a b)
theorem p7617 : (c410 a b) * TCGen.eval a b TCGen.B = (c2374 a b) := rfl
theorem p7618 : (c2374 a b) * TCGen.eval a b TCGen.b = (c410 a b) := tc_inv a b (p7617 a b)
theorem p7620 : (c536 a b) * TCGen.eval a b TCGen.b = (c2375 a b) := rfl
theorem p7622 : (c2375 a b) * TCGen.eval a b TCGen.a = (c2345 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c41 a b)) (p104 a b)) (p118 a b)) (p877 a b)) (p1327 a b)) (p1494 a b)) (p7620 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c41 a b)) (p103 a b)) (p1243 a b)) (p7363 a b)) (p7456 a b)) (p7548 a b)) rfl
theorem p7624 : (c534 a b) * TCGen.eval a b TCGen.B = (c2376 a b) := rfl
theorem p7626 : (c2376 a b) * TCGen.eval a b TCGen.a = (c2377 a b) := rfl
theorem p7627 : (c2377 a b) * TCGen.eval a b TCGen.A = (c2376 a b) := tc_inv a b (p7626 a b)
theorem p7628 : (c2377 a b) * TCGen.eval a b TCGen.a = (c2356 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c41 a b)) (p104 a b)) (p118 a b)) (p887 a b)) (p1331 a b)) (p1489 a b)) (p7624 a b)) (p7626 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c41 a b)) (p115 a b)) (p1093 a b)) (p3453 a b)) (p7575 a b)) rfl
theorem p7629 : (c2356 a b) * TCGen.eval a b TCGen.A = (c2377 a b) := tc_inv a b (p7628 a b)
theorem p7630 : (c480 a b) * TCGen.eval a b TCGen.a = (c2378 a b) := rfl
theorem p7632 : (c2378 a b) * TCGen.eval a b TCGen.b = (c2379 a b) := rfl
theorem p7634 : (c2379 a b) * TCGen.eval a b TCGen.a = (c2337 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c41 a b)) (p104 a b)) (p118 a b)) (p1307 a b)) (p246 a b)) (p1337 a b)) (p1339 a b)) (p7630 a b)) (p7632 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c41 a b)) (p103 a b)) (p1243 a b)) (p7363 a b)) (p1380 a b)) (p7119 a b)) (p7337 a b)) (p7527 a b)) rfl
theorem p7636 : (c483 a b) * TCGen.eval a b TCGen.a = (c2380 a b) := rfl
theorem p7637 : (c2380 a b) * TCGen.eval a b TCGen.A = (c483 a b) := tc_inv a b (p7636 a b)
theorem p7638 : (c2380 a b) * TCGen.eval a b TCGen.B = (c2381 a b) := rfl
theorem p7640 : (c2381 a b) * TCGen.eval a b TCGen.a = (c2382 a b) := rfl
theorem p7641 : (c2382 a b) * TCGen.eval a b TCGen.A = (c2381 a b) := tc_inv a b (p7640 a b)
theorem p7642 : (c2382 a b) * TCGen.eval a b TCGen.a = (c2383 a b) := rfl
theorem p7643 : (c2383 a b) * TCGen.eval a b TCGen.A = (c2382 a b) := tc_inv a b (p7642 a b)
theorem p7644 : (c2383 a b) * TCGen.eval a b TCGen.a = (c2384 a b) := rfl
theorem p7645 : (c2384 a b) * TCGen.eval a b TCGen.A = (c2383 a b) := tc_inv a b (p7644 a b)
theorem p7646 : (c2384 a b) * TCGen.eval a b TCGen.B = (c2282 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c41 a b)) (p104 a b)) (p118 a b)) (p1307 a b)) (p204 a b)) (p1345 a b)) (p1347 a b)) (p7636 a b)) (p7638 a b)) (p7640 a b)) (p7642 a b)) (p7644 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c41 a b)) (p115 a b)) (p1093 a b)) (p3453 a b)) (p7241 a b)) rfl
theorem p7647 : (c2282 a b) * TCGen.eval a b TCGen.b = (c2384 a b) := tc_inv a b (p7646 a b)
theorem p7648 : (c337 a b) * TCGen.eval a b TCGen.a = (c2385 a b) := rfl
theorem p7649 : (c2385 a b) * TCGen.eval a b TCGen.A = (c337 a b) := tc_inv a b (p7648 a b)
theorem p7650 : (c2385 a b) * TCGen.eval a b TCGen.b = (c2386 a b) := rfl
theorem p7652 : (c2386 a b) * TCGen.eval a b TCGen.b = (c2387 a b) := rfl
theorem p7654 : (c2387 a b) * TCGen.eval a b TCGen.a = (c2100 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c41 a b)) (p104 a b)) (p118 a b)) (p877 a b)) (p879 a b)) (p881 a b)) (p7648 a b)) (p7650 a b)) (p7652 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c41 a b)) (p103 a b)) (p101 a b)) (p99 a b)) (p6281 a b)) (p6642 a b)) (p6640 a b)) (p6638 a b)) rfl
theorem p7662 : (c394 a b) * TCGen.eval a b TCGen.a = (c2390 a b) := rfl
theorem p7663 : (c2390 a b) * TCGen.eval a b TCGen.A = (c394 a b) := tc_inv a b (p7662 a b)
theorem p7664 : (c2390 a b) * TCGen.eval a b TCGen.B = (c2391 a b) := rfl
theorem p7665 : (c2391 a b) * TCGen.eval a b TCGen.b = (c2390 a b) := tc_inv a b (p7664 a b)
theorem p7666 : (c2391 a b) * TCGen.eval a b TCGen.a = (c2392 a b) := rfl
theorem p7667 : (c2392 a b) * TCGen.eval a b TCGen.A = (c2391 a b) := tc_inv a b (p7666 a b)
theorem p7668 : (c2392 a b) * TCGen.eval a b TCGen.b = (c2393 a b) := rfl
theorem p7669 : (c2393 a b) * TCGen.eval a b TCGen.B = (c2392 a b) := tc_inv a b (p7668 a b)
theorem p7670 : (c2393 a b) * TCGen.eval a b TCGen.a = (c2321 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c41 a b)) (p104 a b)) (p12 a b)) (p120 a b)) (p1547 a b)) (p1540 a b)) (p1590 a b)) (p7662 a b)) (p7664 a b)) (p7666 a b)) (p7668 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c41 a b)) (p115 a b)) (p1093 a b)) (p6333 a b)) (p7102 a b)) (p7345 a b)) rfl
theorem p7671 : (c2321 a b) * TCGen.eval a b TCGen.A = (c2393 a b) := tc_inv a b (p7670 a b)
theorem p7672 : (c1419 a b) * TCGen.eval a b TCGen.b = (c2394 a b) := rfl
theorem p7674 : (c2394 a b) * TCGen.eval a b TCGen.a = (c2395 a b) := rfl
theorem p7675 : (c2395 a b) * TCGen.eval a b TCGen.A = (c2394 a b) := tc_inv a b (p7674 a b)
theorem p7676 : (c2395 a b) * TCGen.eval a b TCGen.b = (c2396 a b) := rfl
theorem p7677 : (c2396 a b) * TCGen.eval a b TCGen.B = (c2395 a b) := tc_inv a b (p7676 a b)
theorem p7678 : (c2396 a b) * TCGen.eval a b TCGen.A = (c2335 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c41 a b)) (p104 a b)) (p12 a b)) (p27 a b)) (p334 a b)) (p1491 a b)) (p2208 a b)) (p4255 a b)) (p7672 a b)) (p7674 a b)) (p7676 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c41 a b)) (p103 a b)) (p1377 a b)) (p7119 a b)) (p7337 a b)) (p7530 a b)) rfl
theorem p7679 : (c2335 a b) * TCGen.eval a b TCGen.a = (c2396 a b) := tc_inv a b (p7678 a b)
theorem p7680 : (c2277 a b) * TCGen.eval a b TCGen.a = (c42 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p6146 a b)) (p6386 a b)) (p7228 a b)) (path_nil a b (c42 a b)) rfl
theorem p7681 : (c2277 a b) = (c653 a b) := tc_col_i a b (p7680 a b) (p1953 a b) rfl
theorem p7682 : (c653 a b) = (c2277 a b) := tc_sym (p7681 a b)
theorem p7683 : (c2277 a b) = (c653 a b) := tc_sym (p7682 a b)
theorem p7684 : (c653 a b) = (c2277 a b) := tc_sym (p7683 a b)
theorem p7685 : (c914 a b) = (c2027 a b) := tc_col a b (p7684 a b) (p6265 a b) (p7229 a b)
theorem p7686 : (c2027 a b) = (c914 a b) := tc_sym (p7685 a b)
theorem p7687 : (c653 a b) = (c2277 a b) := tc_sym (p7683 a b)
theorem p7688 : (c652 a b) = (c2278 a b) := tc_col a b (p7687 a b) (p1951 a b) (p7230 a b)
theorem p7689 : (c2278 a b) = (c652 a b) := tc_sym (p7688 a b)
theorem p7690 : (c914 a b) = (c2027 a b) := tc_sym (p7686 a b)
theorem p7691 : (c913 a b) = (c1979 a b) := tc_col a b (p7690 a b) (p2736 a b) (p6387 a b)
theorem p7692 : (c1979 a b) = (c913 a b) := tc_sym (p7691 a b)
theorem p7693 : (c914 a b) = (c2027 a b) := tc_sym (p7686 a b)
theorem p7694 : (c2095 a b) = (c2032 a b) := tc_col a b (p7693 a b) (p6595 a b) (p6441 a b)
theorem p7695 : (c2032 a b) = (c2095 a b) := tc_sym (p7694 a b)
theorem p7696 : (c2095 a b) = (c2032 a b) := tc_sym (p7695 a b)
theorem p7697 : (c652 a b) = (c2278 a b) := tc_sym (p7689 a b)
theorem p7698 : (c651 a b) = (c2279 a b) := tc_col a b (p7697 a b) (p1949 a b) (p7232 a b)
theorem p7699 : (c2279 a b) = (c651 a b) := tc_sym (p7698 a b)
theorem p7700 : (c913 a b) = (c1979 a b) := tc_sym (p7692 a b)
theorem p7701 : (c913 a b) * TCGen.eval a b TCGen.A = (c42 a b) := tc_cong a b (p7700 a b) (p6147 a b) rfl
theorem p7702 : (c42 a b) * TCGen.eval a b TCGen.a = (c913 a b) := tc_inv a b (p7701 a b)
theorem p7703 : (c913 a b) = (c1979 a b) := tc_sym (p7692 a b)
theorem p7704 : (c2240 a b) = (c1980 a b) := tc_col a b (p7703 a b) (p7096 a b) (p6148 a b)
theorem p7705 : (c1980 a b) = (c2240 a b) := tc_sym (p7704 a b)
theorem p7706 : (c2240 a b) = (c1980 a b) := tc_sym (p7705 a b)
theorem p7707 : (c913 a b) = (c1979 a b) := tc_sym (p7692 a b)
theorem p7708 : (c912 a b) = (c970 a b) := tc_col a b (p7707 a b) (p2734 a b) (p6267 a b)
theorem p7709 : (c970 a b) = (c912 a b) := tc_sym (p7708 a b)
theorem p7710 : (c2032 a b) = (c2095 a b) := tc_sym (p7696 a b)
theorem p7711 : (c2032 a b) * TCGen.eval a b TCGen.A = (c2094 a b) := tc_cong a b (p7710 a b) (p6593 a b) rfl
theorem p7712 : (c2094 a b) * TCGen.eval a b TCGen.a = (c2032 a b) := tc_inv a b (p7711 a b)
theorem p7713 : (c2032 a b) = (c2095 a b) := tc_sym (p7696 a b)
theorem p7714 : (c2032 a b) * TCGen.eval a b TCGen.b = (c914 a b) := tc_cong a b (p7713 a b) (p6594 a b) rfl
theorem p7715 : (c914 a b) * TCGen.eval a b TCGen.B = (c2032 a b) := tc_inv a b (p7714 a b)
theorem p7716 : (c2032 a b) = (c2095 a b) := tc_sym (p7696 a b)
theorem p7717 : (c2032 a b) * TCGen.eval a b TCGen.B = (c2191 a b) := tc_cong a b (p7716 a b) (p6923 a b) rfl
theorem p7719 : (c651 a b) = (c2279 a b) := tc_sym (p7699 a b)
theorem p7720 : (c651 a b) * TCGen.eval a b TCGen.a = (c2280 a b) := tc_cong a b (p7719 a b) (p7234 a b) rfl
theorem p7721 : (c2280 a b) * TCGen.eval a b TCGen.A = (c651 a b) := tc_inv a b (p7720 a b)
theorem p7722 : (c1980 a b) = (c2240 a b) := tc_sym (p7706 a b)
theorem p7723 : (c1980 a b) * TCGen.eval a b TCGen.A = (c2239 a b) := tc_cong a b (p7722 a b) (p7094 a b) rfl
theorem p7724 : (c2239 a b) * TCGen.eval a b TCGen.a = (c1980 a b) := tc_inv a b (p7723 a b)
theorem p7725 : (c1980 a b) = (c2240 a b) := tc_sym (p7706 a b)
theorem p7726 : (c1980 a b) * TCGen.eval a b TCGen.B = (c913 a b) := tc_cong a b (p7725 a b) (p7095 a b) rfl
theorem p7727 : (c913 a b) * TCGen.eval a b TCGen.b = (c1980 a b) := tc_inv a b (p7726 a b)
theorem p7728 : (c912 a b) = (c970 a b) := tc_sym (p7709 a b)
theorem p7729 : (c912 a b) * TCGen.eval a b TCGen.a = (c236 a b) := tc_cong a b (p7728 a b) (p2912 a b) rfl
theorem p7730 : (c236 a b) * TCGen.eval a b TCGen.A = (c912 a b) := tc_inv a b (p7729 a b)
theorem p7731 : (c912 a b) = (c970 a b) := tc_sym (p7709 a b)
theorem p7732 : (c911 a b) = (c1035 a b) := tc_col a b (p7731 a b) (p2732 a b) (p3078 a b)
theorem p7733 : (c1035 a b) = (c911 a b) := tc_sym (p7732 a b)
theorem p7734 : (c912 a b) = (c970 a b) := tc_sym (p7709 a b)
theorem p7735 : (c912 a b) * TCGen.eval a b TCGen.B = (c1615 a b) := tc_cong a b (p7734 a b) (p5011 a b) rfl
theorem p7736 : (c1615 a b) * TCGen.eval a b TCGen.b = (c912 a b) := tc_inv a b (p7735 a b)
theorem p7737 : (c911 a b) = (c1035 a b) := tc_sym (p7733 a b)
theorem p7738 : (c585 a b) = (c2081 a b) := tc_col a b (p7737 a b) (p2730 a b) (p6561 a b)
theorem p7739 : (c2081 a b) = (c585 a b) := tc_sym (p7738 a b)
theorem p7740 : (c911 a b) = (c1035 a b) := tc_sym (p7733 a b)
theorem p7741 : (c951 a b) = (c1034 a b) := tc_col a b (p7740 a b) (p2834 a b) (p3076 a b)
theorem p7742 : (c1034 a b) = (c951 a b) := tc_sym (p7741 a b)
theorem p7743 : (c911 a b) = (c1035 a b) := tc_sym (p7733 a b)
theorem p7744 : (c911 a b) * TCGen.eval a b TCGen.B = (c2136 a b) := tc_cong a b (p7743 a b) (p6724 a b) rfl
theorem p7745 : (c2136 a b) * TCGen.eval a b TCGen.b = (c911 a b) := tc_inv a b (p7744 a b)
theorem p7746 : (c585 a b) = (c2081 a b) := tc_sym (p7739 a b)
theorem p7747 : (c971 a b) = (c2080 a b) := tc_col a b (p7746 a b) (p2913 a b) (p6559 a b)
theorem p7748 : (c2080 a b) = (c971 a b) := tc_sym (p7747 a b)
theorem p7749 : (c951 a b) = (c1034 a b) := tc_sym (p7742 a b)
theorem p7750 : (c952 a b) = (c2262 a b) := tc_col a b (p7749 a b) (p2836 a b) (p7158 a b)
theorem p7751 : (c2262 a b) = (c952 a b) := tc_sym (p7750 a b)
theorem p7752 : (c951 a b) = (c1034 a b) := tc_sym (p7742 a b)
theorem p7753 : (c951 a b) * TCGen.eval a b TCGen.A = (c1033 a b) := tc_cong a b (p7752 a b) (p3074 a b) rfl
theorem p7754 : (c1033 a b) * TCGen.eval a b TCGen.a = (c951 a b) := tc_inv a b (p7753 a b)
theorem p7755 : (c971 a b) = (c2080 a b) := tc_sym (p7748 a b)
theorem p7756 : (c972 a b) = (c2079 a b) := tc_col a b (p7755 a b) (p2915 a b) (p6557 a b)
theorem p7757 : (c2079 a b) = (c972 a b) := tc_sym (p7756 a b)
theorem p7758 : (c952 a b) = (c2262 a b) := tc_sym (p7751 a b)
theorem p7759 : (c1113 a b) = (c826 a b) := tc_col a b (p7758 a b) (p3298 a b) (p7435 a b)
theorem p7760 : (c826 a b) = (c1113 a b) := tc_sym (p7759 a b)
theorem p7761 : (c1113 a b) = (c826 a b) := tc_sym (p7760 a b)
theorem p7762 : (c972 a b) = (c2079 a b) := tc_sym (p7757 a b)
theorem p7763 : (c972 a b) * TCGen.eval a b TCGen.A = (c2078 a b) := tc_cong a b (p7762 a b) (p6555 a b) rfl
theorem p7764 : (c2078 a b) * TCGen.eval a b TCGen.a = (c972 a b) := tc_inv a b (p7763 a b)
theorem p7765 : (c826 a b) = (c1113 a b) := tc_sym (p7761 a b)
theorem p7766 : (c824 a b) = (c1111 a b) := tc_col a b (p7765 a b) (p2437 a b) (p3296 a b)
theorem p7767 : (c1111 a b) = (c824 a b) := tc_sym (p7766 a b)
theorem p7768 : (c826 a b) = (c1113 a b) := tc_sym (p7761 a b)
theorem p7769 : (c826 a b) * TCGen.eval a b TCGen.b = (c952 a b) := tc_cong a b (p7768 a b) (p3297 a b) rfl
theorem p7770 : (c952 a b) * TCGen.eval a b TCGen.B = (c826 a b) := tc_inv a b (p7769 a b)
theorem p7774 : (c824 a b) = (c1111 a b) := tc_sym (p7767 a b)
theorem p7775 : (c2217 a b) = (c1039 a b) := tc_col a b (p7774 a b) (p6982 a b) (p3292 a b)
theorem p7776 : (c1039 a b) = (c2217 a b) := tc_sym (p7775 a b)
theorem p7777 : (c2217 a b) = (c1039 a b) := tc_sym (p7776 a b)
theorem p7778 : (c1039 a b) = (c2217 a b) := tc_sym (p7777 a b)
theorem p7779 : (c1040 a b) = (c1158 a b) := tc_col a b (p7778 a b) (p3091 a b) (p6984 a b)
theorem p7780 : (c1158 a b) = (c1040 a b) := tc_sym (p7779 a b)
theorem p7781 : (c1039 a b) = (c2217 a b) := tc_sym (p7777 a b)
theorem p7782 : (c1039 a b) * TCGen.eval a b TCGen.b = (c824 a b) := tc_cong a b (p7781 a b) (p6983 a b) rfl
theorem p7783 : (c824 a b) * TCGen.eval a b TCGen.B = (c1039 a b) := tc_inv a b (p7782 a b)
theorem p7784 : (c1040 a b) = (c1158 a b) := tc_sym (p7780 a b)
theorem p7785 : (c1041 a b) = (c1110 a b) := tc_col a b (p7784 a b) (p3093 a b) (p3417 a b)
theorem p7786 : (c1110 a b) = (c1041 a b) := tc_sym (p7785 a b)
theorem p7787 : (c1040 a b) = (c1158 a b) := tc_sym (p7780 a b)
theorem p7788 : (c428 a b) = (c473 a b) := tc_col a b (p7787 a b) (p3236 a b) (p3416 a b)
theorem p7789 : (c473 a b) = (c428 a b) := tc_sym (p7788 a b)
theorem p7790 : (c1041 a b) = (c1110 a b) := tc_sym (p7786 a b)
theorem p7791 : (c1041 a b) * TCGen.eval a b TCGen.a = (c1022 a b) := tc_cong a b (p7790 a b) (p3290 a b) rfl
theorem p7792 : (c1022 a b) * TCGen.eval a b TCGen.A = (c1041 a b) := tc_inv a b (p7791 a b)
theorem p7793 : (c428 a b) = (c473 a b) := tc_sym (p7789 a b)
theorem p7794 : (c123 a b) = (c1947 a b) := tc_col a b (p7793 a b) (p1178 a b) (p6064 a b)
theorem p7795 : (c1947 a b) = (c123 a b) := tc_sym (p7794 a b)
theorem p7796 : (c428 a b) = (c473 a b) := tc_sym (p7789 a b)
theorem p7797 : (c489 a b) = (c368 a b) := tc_col a b (p7796 a b) (p1376 a b) (p1285 a b)
theorem p7798 : (c368 a b) = (c489 a b) := tc_sym (p7797 a b)
theorem p7799 : (c489 a b) = (c368 a b) := tc_sym (p7798 a b)
theorem p7800 : (c123 a b) = (c1947 a b) := tc_sym (p7795 a b)
theorem p7801 : (c426 a b) = (c1948 a b) := tc_col a b (p7800 a b) (p1180 a b) (p6066 a b)
theorem p7802 : (c1948 a b) = (c426 a b) := tc_sym (p7801 a b)
theorem p7803 : (c368 a b) = (c489 a b) := tc_sym (p7799 a b)
theorem p7804 : (c368 a b) * TCGen.eval a b TCGen.a = (c428 a b) := tc_cong a b (p7803 a b) (p1375 a b) rfl
theorem p7805 : (c428 a b) * TCGen.eval a b TCGen.A = (c368 a b) := tc_inv a b (p7804 a b)
theorem p7806 : (c368 a b) = (c489 a b) := tc_sym (p7799 a b)
theorem p7807 : (c405 a b) = (c488 a b) := tc_col a b (p7806 a b) (p1090 a b) (p1374 a b)
theorem p7808 : (c488 a b) = (c405 a b) := tc_sym (p7807 a b)
theorem p7809 : (c426 a b) = (c1948 a b) := tc_sym (p7802 a b)
theorem p7810 : (c518 a b) = (c1905 a b) := tc_col a b (p7809 a b) (p1452 a b) (p6068 a b)
theorem p7811 : (c1905 a b) = (c518 a b) := tc_sym (p7810 a b)
theorem p7812 : (c405 a b) = (c488 a b) := tc_sym (p7808 a b)
theorem p7813 : (c1173 a b) = (c487 a b) := tc_col a b (p7812 a b) (p3453 a b) (p1372 a b)
theorem p7814 : (c487 a b) = (c1173 a b) := tc_sym (p7813 a b)
theorem p7815 : (c1173 a b) = (c487 a b) := tc_sym (p7814 a b)
theorem p7816 : (c518 a b) = (c1905 a b) := tc_sym (p7811 a b)
theorem p7817 : (c1775 a b) = (c425 a b) := tc_col a b (p7816 a b) (p5509 a b) (p5958 a b)
theorem p7818 : (c425 a b) = (c1775 a b) := tc_sym (p7817 a b)
theorem p7819 : (c1775 a b) = (c425 a b) := tc_sym (p7818 a b)
theorem p7820 : (c487 a b) = (c1173 a b) := tc_sym (p7815 a b)
theorem p7821 : (c487 a b) * TCGen.eval a b TCGen.a = (c405 a b) := tc_cong a b (p7820 a b) (p3454 a b) rfl
theorem p7822 : (c405 a b) * TCGen.eval a b TCGen.A = (c487 a b) := tc_inv a b (p7821 a b)
theorem p7823 : (c487 a b) = (c1173 a b) := tc_sym (p7815 a b)
theorem p7824 : (c474 a b) = (c2282 a b) := tc_col a b (p7823 a b) (p1370 a b) (p7241 a b)
theorem p7825 : (c2282 a b) = (c474 a b) := tc_sym (p7824 a b)
theorem p7826 : (c487 a b) = (c1173 a b) := tc_sym (p7815 a b)
theorem p7827 : (c487 a b) * TCGen.eval a b TCGen.b = (c2356 a b) := tc_cong a b (p7826 a b) (p7575 a b) rfl
theorem p7828 : (c2356 a b) * TCGen.eval a b TCGen.B = (c487 a b) := tc_inv a b (p7827 a b)
theorem p7829 : (c487 a b) = (c1173 a b) := tc_sym (p7815 a b)
theorem p7830 : (c487 a b) * TCGen.eval a b TCGen.B = (c2272 a b) := tc_cong a b (p7829 a b) (p7185 a b) rfl
theorem p7831 : (c2272 a b) * TCGen.eval a b TCGen.b = (c487 a b) := tc_inv a b (p7830 a b)
theorem p7832 : (c425 a b) = (c1775 a b) := tc_sym (p7819 a b)
theorem p7833 : (c425 a b) * TCGen.eval a b TCGen.A = (c518 a b) := tc_cong a b (p7832 a b) (p5510 a b) rfl
theorem p7834 : (c518 a b) * TCGen.eval a b TCGen.a = (c425 a b) := tc_inv a b (p7833 a b)
theorem p7835 : (c425 a b) = (c1775 a b) := tc_sym (p7819 a b)
theorem p7836 : (c1903 a b) = (c1776 a b) := tc_col a b (p7835 a b) (p5960 a b) (p5511 a b)
theorem p7837 : (c1776 a b) = (c1903 a b) := tc_sym (p7836 a b)
theorem p7838 : (c1903 a b) = (c1776 a b) := tc_sym (p7837 a b)
theorem p7839 : (c474 a b) = (c2282 a b) := tc_sym (p7825 a b)
theorem p7840 : (c1182 a b) = (c2384 a b) := tc_col a b (p7839 a b) (p3476 a b) (p7647 a b)
theorem p7841 : (c2384 a b) = (c1182 a b) := tc_sym (p7840 a b)
theorem p7842 : (c474 a b) = (c2282 a b) := tc_sym (p7825 a b)
theorem p7843 : (c855 a b) = (c2281 a b) := tc_col a b (p7842 a b) (p2505 a b) (p7239 a b)
theorem p7844 : (c2281 a b) = (c855 a b) := tc_sym (p7843 a b)
theorem p7845 : (c1776 a b) = (c1903 a b) := tc_sym (p7838 a b)
theorem p7846 : (c1777 a b) = (c1920 a b) := tc_col a b (p7845 a b) (p5513 a b) (p5994 a b)
theorem p7847 : (c1920 a b) = (c1777 a b) := tc_sym (p7846 a b)
theorem p7848 : (c1776 a b) = (c1903 a b) := tc_sym (p7838 a b)
theorem p7849 : (c1776 a b) * TCGen.eval a b TCGen.A = (c1645 a b) := tc_cong a b (p7848 a b) (p5947 a b) rfl
theorem p7850 : (c1645 a b) * TCGen.eval a b TCGen.a = (c1776 a b) := tc_inv a b (p7849 a b)
theorem p7851 : (c1776 a b) = (c1903 a b) := tc_sym (p7838 a b)
theorem p7852 : (c1776 a b) * TCGen.eval a b TCGen.B = (c425 a b) := tc_cong a b (p7851 a b) (p5961 a b) rfl
theorem p7853 : (c425 a b) * TCGen.eval a b TCGen.b = (c1776 a b) := tc_inv a b (p7852 a b)
theorem p7854 : (c1182 a b) = (c2384 a b) := tc_sym (p7841 a b)
theorem p7855 : (c1183 a b) = (c2383 a b) := tc_col a b (p7854 a b) (p3478 a b) (p7645 a b)
theorem p7856 : (c2383 a b) = (c1183 a b) := tc_sym (p7855 a b)
theorem p7857 : (c855 a b) = (c2281 a b) := tc_sym (p7844 a b)
theorem p7858 : (c854 a b) = (c2280 a b) := tc_col a b (p7857 a b) (p2503 a b) (p7237 a b)
theorem p7859 : (c2280 a b) = (c854 a b) := tc_sym (p7858 a b)
theorem p7860 : (c1777 a b) = (c1920 a b) := tc_sym (p7847 a b)
theorem p7861 : (c1777 a b) * TCGen.eval a b TCGen.b = (c1921 a b) := tc_cong a b (p7860 a b) (p5996 a b) rfl
theorem p7862 : (c1921 a b) * TCGen.eval a b TCGen.B = (c1777 a b) := tc_inv a b (p7861 a b)
theorem p7863 : (c1183 a b) = (c2383 a b) := tc_sym (p7856 a b)
theorem p7864 : (c1183 a b) * TCGen.eval a b TCGen.A = (c2382 a b) := tc_cong a b (p7863 a b) (p7643 a b) rfl
theorem p7865 : (c2382 a b) * TCGen.eval a b TCGen.a = (c1183 a b) := tc_inv a b (p7864 a b)
theorem p7866 : (c854 a b) = (c2280 a b) := tc_sym (p7859 a b)
theorem p7867 : (c854 a b) * TCGen.eval a b TCGen.A = (c651 a b) := tc_cong a b (p7866 a b) (p7721 a b) rfl
theorem p7868 : (c651 a b) * TCGen.eval a b TCGen.a = (c854 a b) := tc_inv a b (p7867 a b)
theorem p7869 : (c1981 a b) * TCGen.eval a b TCGen.b = (c2210 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p7702 a b)) (p7727 a b)) (p6150 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p6291 a b)) (p6281 a b)) (p6642 a b)) (p6967 a b)) rfl
theorem p7870 : (c2210 a b) * TCGen.eval a b TCGen.B = (c1981 a b) := tc_inv a b (p7869 a b)
theorem p7871 : (c2203 a b) * TCGen.eval a b TCGen.a = (c2397 a b) := rfl
theorem p7873 : (c2397 a b) * TCGen.eval a b TCGen.a = (c2398 a b) := rfl
theorem p7875 : (c2398 a b) * TCGen.eval a b TCGen.b = (c2287 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p7702 a b)) (p2735 a b)) (p6951 a b)) (p7871 a b)) (p7873 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p6291 a b)) (p6281 a b)) (p7007 a b)) (p6496 a b)) (p7103 a b)) (p7257 a b)) rfl
theorem p7876 : (c2287 a b) * TCGen.eval a b TCGen.B = (c2398 a b) := tc_inv a b (p7875 a b)
theorem p7877 : (c1615 a b) * TCGen.eval a b TCGen.a = (c2399 a b) := rfl
theorem p7878 : (c2399 a b) * TCGen.eval a b TCGen.A = (c1615 a b) := tc_inv a b (p7877 a b)
theorem p7879 : (c2399 a b) * TCGen.eval a b TCGen.b = (c2400 a b) := rfl
theorem p7880 : (c2400 a b) * TCGen.eval a b TCGen.B = (c2399 a b) := tc_inv a b (p7879 a b)
theorem p7881 : (c2400 a b) * TCGen.eval a b TCGen.b = (c2401 a b) := rfl
theorem p7883 : (c2401 a b) * TCGen.eval a b TCGen.a = (c2150 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p7702 a b)) (p7727 a b)) (p6384 a b)) (p7877 a b)) (p7879 a b)) (p7881 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p6291 a b)) (p97 a b)) (p6253 a b)) (p6370 a b)) (p6756 a b)) rfl
theorem p7884 : (c2150 a b) * TCGen.eval a b TCGen.A = (c2401 a b) := tc_inv a b (p7883 a b)
theorem p7885 : (c2399 a b) * TCGen.eval a b TCGen.B = (c2402 a b) := rfl
theorem p7887 : (c2402 a b) * TCGen.eval a b TCGen.B = (c2401 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p7702 a b)) (p2734 a b)) (p7735 a b)) (p7877 a b)) (p7885 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p107 a b)) (p94 a b)) (p6253 a b)) (p6347 a b)) (p7487 a b)) (p7884 a b)) rfl
theorem p7888 : (c2401 a b) * TCGen.eval a b TCGen.b = (c2402 a b) := tc_inv a b (p7887 a b)
theorem p7889 : (c937 a b) * TCGen.eval a b TCGen.a = (c2403 a b) := rfl
theorem p7890 : (c2403 a b) * TCGen.eval a b TCGen.A = (c937 a b) := tc_inv a b (p7889 a b)
theorem p7891 : (c2403 a b) * TCGen.eval a b TCGen.a = (c2404 a b) := rfl
theorem p7892 : (c2404 a b) * TCGen.eval a b TCGen.A = (c2403 a b) := tc_inv a b (p7891 a b)
theorem p7893 : (c2404 a b) * TCGen.eval a b TCGen.B = (c2405 a b) := rfl
theorem p7894 : (c2405 a b) * TCGen.eval a b TCGen.b = (c2404 a b) := tc_inv a b (p7893 a b)
theorem p7895 : (c2405 a b) * TCGen.eval a b TCGen.a = (c594 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p7702 a b)) (p2735 a b)) (p6266 a b)) (p2804 a b)) (p2802 a b)) (p7889 a b)) (p7891 a b)) (p7893 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p107 a b)) (p93 a b)) (p76 a b)) (p483 a b)) (p523 a b)) (p1762 a b)) (p1760 a b)) rfl
theorem p7896 : (c594 a b) * TCGen.eval a b TCGen.A = (c2405 a b) := tc_inv a b (p7895 a b)
theorem p7897 : (c2397 a b) * TCGen.eval a b TCGen.b = (c2406 a b) := rfl
theorem p7899 : (c2406 a b) * TCGen.eval a b TCGen.A = (c2407 a b) := rfl
theorem p7900 : (c2407 a b) * TCGen.eval a b TCGen.a = (c2406 a b) := tc_inv a b (p7899 a b)
theorem p7901 : (c2406 a b) * TCGen.eval a b TCGen.a = (c2136 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p7702 a b)) (p2735 a b)) (p6951 a b)) (p7072 a b)) (p7071 a b)) (p7871 a b)) (p7897 a b)) (p7899 a b)) (p7900 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p7702 a b)) (p2734 a b)) (p2732 a b)) (p2730 a b)) (p2729 a b)) (p7744 a b)) rfl
theorem p7903 : (c2202 a b) * TCGen.eval a b TCGen.a = (c2408 a b) := rfl
theorem p7905 : (c2408 a b) * TCGen.eval a b TCGen.a = (c2409 a b) := rfl
theorem p7906 : (c2409 a b) * TCGen.eval a b TCGen.A = (c2408 a b) := tc_inv a b (p7905 a b)
theorem p7907 : (c2409 a b) * TCGen.eval a b TCGen.b = (c2410 a b) := rfl
theorem p7909 : (c2410 a b) * TCGen.eval a b TCGen.b = (c2411 a b) := rfl
theorem p7911 : (c2411 a b) * TCGen.eval a b TCGen.a = (c2412 a b) := rfl
theorem p7912 : (c2412 a b) * TCGen.eval a b TCGen.A = (c2411 a b) := tc_inv a b (p7911 a b)
theorem p7913 : (c2412 a b) * TCGen.eval a b TCGen.a = (c2196 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p7702 a b)) (p2735 a b)) (p6951 a b)) (p6949 a b)) (p7903 a b)) (p7905 a b)) (p7907 a b)) (p7909 a b)) (p7911 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p6291 a b)) (p97 a b)) (p6253 a b)) (p1833 a b)) (p6838 a b)) (p6934 a b)) rfl
theorem p7914 : (c2196 a b) * TCGen.eval a b TCGen.A = (c2412 a b) := tc_inv a b (p7913 a b)
theorem p7915 : (c2033 a b) * TCGen.eval a b TCGen.B = (c2413 a b) := rfl
theorem p7917 : (c2413 a b) * TCGen.eval a b TCGen.A = (c2414 a b) := rfl
theorem p7918 : (c2414 a b) * TCGen.eval a b TCGen.a = (c2413 a b) := tc_inv a b (p7917 a b)
theorem p7919 : (c2413 a b) * TCGen.eval a b TCGen.a = (c2415 a b) := rfl
theorem p7921 : (c2415 a b) * TCGen.eval a b TCGen.B = (c2239 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p7702 a b)) (p2735 a b)) (p7715 a b)) (p7711 a b)) (p7712 a b)) (p6443 a b)) (p7915 a b)) (p7917 a b)) (p7918 a b)) (p7919 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p7702 a b)) (p7727 a b)) (p7723 a b)) (p7092 a b)) (p7091 a b)) rfl
theorem p7922 : (c2239 a b) * TCGen.eval a b TCGen.b = (c2415 a b) := tc_inv a b (p7921 a b)
theorem p7923 : (c2191 a b) * TCGen.eval a b TCGen.a = (c2416 a b) := rfl
theorem p7925 : (c2416 a b) * TCGen.eval a b TCGen.a = (c2417 a b) := rfl
theorem p7927 : (c2417 a b) * TCGen.eval a b TCGen.B = (c2418 a b) := rfl
theorem p7929 : (c2418 a b) * TCGen.eval a b TCGen.B = (c2419 a b) := rfl
theorem p7930 : (c2419 a b) * TCGen.eval a b TCGen.b = (c2418 a b) := tc_inv a b (p7929 a b)
theorem p7931 : (c2419 a b) * TCGen.eval a b TCGen.a = (c2420 a b) := rfl
theorem p7932 : (c2420 a b) * TCGen.eval a b TCGen.A = (c2419 a b) := tc_inv a b (p7931 a b)
theorem p7933 : (c2420 a b) * TCGen.eval a b TCGen.a = (c2185 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p7702 a b)) (p2735 a b)) (p7715 a b)) (p7717 a b)) (p7923 a b)) (p7925 a b)) (p7927 a b)) (p7929 a b)) (p7931 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p107 a b)) (p94 a b)) (p6253 a b)) (p1833 a b)) (p6805 a b)) (p6908 a b)) rfl
theorem p7934 : (c2185 a b) * TCGen.eval a b TCGen.A = (c2420 a b) := tc_inv a b (p7933 a b)
theorem p7935 : (c2415 a b) * TCGen.eval a b TCGen.a = (c2421 a b) := rfl
theorem p7936 : (c2421 a b) * TCGen.eval a b TCGen.A = (c2415 a b) := tc_inv a b (p7935 a b)
theorem p7937 : (c2421 a b) * TCGen.eval a b TCGen.b = (c2422 a b) := rfl
theorem p7938 : (c2422 a b) * TCGen.eval a b TCGen.B = (c2421 a b) := tc_inv a b (p7937 a b)
theorem p7939 : (c2422 a b) * TCGen.eval a b TCGen.A = (c2423 a b) := rfl
theorem p7940 : (c2423 a b) * TCGen.eval a b TCGen.a = (c2422 a b) := tc_inv a b (p7939 a b)
theorem p7941 : (c2423 a b) * TCGen.eval a b TCGen.b = (c2424 a b) := rfl
theorem p7942 : (c2424 a b) * TCGen.eval a b TCGen.B = (c2423 a b) := tc_inv a b (p7941 a b)
theorem p7943 : (c2424 a b) * TCGen.eval a b TCGen.a = (c2425 a b) := rfl
theorem p7944 : (c2425 a b) * TCGen.eval a b TCGen.A = (c2424 a b) := tc_inv a b (p7943 a b)
theorem p7945 : (c2425 a b) * TCGen.eval a b TCGen.b = (c2322 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p7702 a b)) (p7727 a b)) (p7723 a b)) (p7922 a b)) (p7935 a b)) (p7937 a b)) (p7939 a b)) (p7941 a b)) (p7943 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p6291 a b)) (p98 a b)) (p6313 a b)) (p1093 a b)) (p6333 a b)) (p7346 a b)) rfl
theorem p7946 : (c2322 a b) * TCGen.eval a b TCGen.B = (c2425 a b) := tc_inv a b (p7945 a b)
theorem p7947 : (c2239 a b) * TCGen.eval a b TCGen.B = (c2426 a b) := rfl
theorem p7948 : (c2426 a b) * TCGen.eval a b TCGen.b = (c2239 a b) := tc_inv a b (p7947 a b)
theorem p7949 : (c2426 a b) * TCGen.eval a b TCGen.a = (c2427 a b) := rfl
theorem p7950 : (c2427 a b) * TCGen.eval a b TCGen.A = (c2426 a b) := tc_inv a b (p7949 a b)
theorem p7951 : (c2427 a b) * TCGen.eval a b TCGen.b = (c2428 a b) := rfl
theorem p7952 : (c2428 a b) * TCGen.eval a b TCGen.B = (c2427 a b) := tc_inv a b (p7951 a b)
theorem p7953 : (c2428 a b) * TCGen.eval a b TCGen.A = (c2429 a b) := rfl
theorem p7955 : (c2429 a b) * TCGen.eval a b TCGen.B = (c2430 a b) := rfl
theorem p7957 : (c2430 a b) * TCGen.eval a b TCGen.a = (c2431 a b) := rfl
theorem p7959 : (c2431 a b) * TCGen.eval a b TCGen.b = (c2432 a b) := rfl
theorem p7961 : (c2432 a b) * TCGen.eval a b TCGen.A = (c2433 a b) := rfl
theorem p7962 : (c2433 a b) * TCGen.eval a b TCGen.a = (c2432 a b) := tc_inv a b (p7961 a b)
theorem p7963 : (c2433 a b) * TCGen.eval a b TCGen.B = (c903 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p7702 a b)) (p7727 a b)) (p7723 a b)) (p7947 a b)) (p7949 a b)) (p7951 a b)) (p7953 a b)) (p7955 a b)) (p7957 a b)) (p7959 a b)) (p7961 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p107 a b)) (p6232 a b)) (p481 a b)) (p2672 a b)) rfl
theorem p7964 : (c903 a b) * TCGen.eval a b TCGen.b = (c2433 a b) := tc_inv a b (p7963 a b)
theorem p7965 : (c1982 a b) * TCGen.eval a b TCGen.B = (c2434 a b) := rfl
theorem p7966 : (c2434 a b) * TCGen.eval a b TCGen.b = (c1982 a b) := tc_inv a b (p7965 a b)
theorem p7967 : (c2434 a b) * TCGen.eval a b TCGen.B = (c2435 a b) := rfl
theorem p7968 : (c2435 a b) * TCGen.eval a b TCGen.b = (c2434 a b) := tc_inv a b (p7967 a b)
theorem p7969 : (c2435 a b) * TCGen.eval a b TCGen.a = (c2436 a b) := rfl
theorem p7970 : (c2436 a b) * TCGen.eval a b TCGen.A = (c2435 a b) := tc_inv a b (p7969 a b)
theorem p7971 : (c2436 a b) * TCGen.eval a b TCGen.B = (c2105 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p7702 a b)) (p2734 a b)) (p7735 a b)) (p6385 a b)) (p6150 a b)) (p6152 a b)) (p7965 a b)) (p7967 a b)) (p7969 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c42 a b)) (p107 a b)) (p94 a b)) (p96 a b)) (p6281 a b)) (p6652 a b)) (p6650 a b)) rfl
theorem p7972 : (c2105 a b) * TCGen.eval a b TCGen.b = (c2436 a b) := tc_inv a b (p7971 a b)
theorem p7973 : (c1981 a b) * TCGen.eval a b TCGen.a = (c2437 a b) := rfl
theorem p7974 : (c2437 a b) * TCGen.eval a b TCGen.A = (c1981 a b) := tc_inv a b (p7973 a b)
theorem p7976 : (c1182 a b) * TCGen.eval a b TCGen.a = (c2438 a b) := rfl
theorem p7977 : (c2438 a b) * TCGen.eval a b TCGen.A = (c1182 a b) := tc_inv a b (p7976 a b)
theorem p7978 : (c2438 a b) * TCGen.eval a b TCGen.b = (c502 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p1286 a b)) (p3476 a b)) (p7976 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p114 a b)) (p206 a b)) (p204 a b)) (p1413 a b)) rfl
theorem p7979 : (c502 a b) * TCGen.eval a b TCGen.B = (c2438 a b) := tc_inv a b (p7978 a b)
theorem p7980 : (c2356 a b) * TCGen.eval a b TCGen.a = (c2439 a b) := rfl
theorem p7981 : (c2439 a b) * TCGen.eval a b TCGen.A = (c2356 a b) := tc_inv a b (p7980 a b)
theorem p7982 : (c2439 a b) * TCGen.eval a b TCGen.a = (c2440 a b) := rfl
theorem p7983 : (c2440 a b) * TCGen.eval a b TCGen.A = (c2439 a b) := tc_inv a b (p7982 a b)
theorem p7984 : (c2440 a b) * TCGen.eval a b TCGen.b = (c501 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p1286 a b)) (p1369 a b)) (p7827 a b)) (p7980 a b)) (p7982 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p114 a b)) (p206 a b)) (p1308 a b)) (p887 a b)) (p1275 a b)) (p1408 a b)) rfl
theorem p7985 : (c501 a b) * TCGen.eval a b TCGen.B = (c2440 a b) := tc_inv a b (p7984 a b)
theorem p7986 : (c2272 a b) * TCGen.eval a b TCGen.a = (c2441 a b) := rfl
theorem p7987 : (c2441 a b) * TCGen.eval a b TCGen.A = (c2272 a b) := tc_inv a b (p7986 a b)
theorem p7988 : (c2441 a b) * TCGen.eval a b TCGen.a = (c2442 a b) := rfl
theorem p7989 : (c2442 a b) * TCGen.eval a b TCGen.A = (c2441 a b) := tc_inv a b (p7988 a b)
theorem p7990 : (c2442 a b) * TCGen.eval a b TCGen.B = (c2443 a b) := rfl
theorem p7991 : (c2443 a b) * TCGen.eval a b TCGen.b = (c2442 a b) := tc_inv a b (p7990 a b)
theorem p7992 : (c2443 a b) * TCGen.eval a b TCGen.a = (c2159 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p1286 a b)) (p1369 a b)) (p7830 a b)) (p7986 a b)) (p7988 a b)) (p7990 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p6312 a b)) (p99 a b)) (p6281 a b)) (p6652 a b)) (p6837 a b)) rfl
theorem p7993 : (c2159 a b) * TCGen.eval a b TCGen.A = (c2443 a b) := tc_inv a b (p7992 a b)
theorem p7994 : (c2263 a b) * TCGen.eval a b TCGen.A = (c2444 a b) := rfl
theorem p7995 : (c2444 a b) * TCGen.eval a b TCGen.a = (c2263 a b) := tc_inv a b (p7994 a b)
theorem p7996 : (c2444 a b) * TCGen.eval a b TCGen.a = (c2269 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p1286 a b)) (p3476 a b)) (p3478 a b)) (p3479 a b)) (p7159 a b)) (p7994 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p1286 a b)) (p2505 a b)) (p2503 a b)) (p2502 a b)) (p7175 a b)) rfl
theorem p7997 : (c2263 a b) = (c2269 a b) := tc_col a b rfl (p7995 a b) (p7996 a b)
theorem p7998 : (c2269 a b) = (c2263 a b) := tc_sym (p7997 a b)
theorem p7999 : (c2263 a b) = (c2269 a b) := tc_sym (p7998 a b)
theorem p8000 : (c2264 a b) = (c855 a b) := tc_col a b (p7999 a b) (p7161 a b) (p7176 a b)
theorem p8001 : (c855 a b) = (c2264 a b) := tc_sym (p8000 a b)
theorem p8002 : (c2264 a b) = (c855 a b) := tc_sym (p8001 a b)
theorem p8003 : (c855 a b) = (c2264 a b) := tc_sym (p8002 a b)
theorem p8004 : (c652 a b) = (c2265 a b) := tc_col a b (p8003 a b) (p7053 a b) (p7163 a b)
theorem p8005 : (c2265 a b) = (c652 a b) := tc_sym (p8004 a b)
theorem p8006 : (c855 a b) = (c2264 a b) := tc_sym (p8002 a b)
theorem p8007 : (c855 a b) * TCGen.eval a b TCGen.B = (c2263 a b) := tc_cong a b (p8006 a b) (p7162 a b) rfl
theorem p8008 : (c2263 a b) * TCGen.eval a b TCGen.b = (c855 a b) := tc_inv a b (p8007 a b)
theorem p8009 : (c652 a b) = (c2265 a b) := tc_sym (p8005 a b)
theorem p8010 : (c2154 a b) = (c2156 a b) := tc_col a b (p8009 a b) (p6766 a b) (p7165 a b)
theorem p8011 : (c2156 a b) = (c2154 a b) := tc_sym (p8010 a b)
theorem p8012 : (c2154 a b) = (c2156 a b) := tc_sym (p8011 a b)
theorem p8013 : (c2169 a b) = (c2167 a b) := tc_col a b (p8012 a b) (p6863 a b) (p6857 a b)
theorem p8014 : (c2167 a b) = (c2169 a b) := tc_sym (p8013 a b)
theorem p8015 : (c2169 a b) = (c2167 a b) := tc_sym (p8014 a b)
theorem p8016 : (c2154 a b) = (c2156 a b) := tc_sym (p8011 a b)
theorem p8017 : (c2153 a b) = (c938 a b) := tc_col a b (p8016 a b) (p6764 a b) (p6771 a b)
theorem p8018 : (c938 a b) = (c2153 a b) := tc_sym (p8017 a b)
theorem p8019 : (c2153 a b) = (c938 a b) := tc_sym (p8018 a b)
theorem p8020 : (c2167 a b) = (c2169 a b) := tc_sym (p8015 a b)
theorem p8021 : (c2167 a b) * TCGen.eval a b TCGen.a = (c2154 a b) := tc_cong a b (p8020 a b) (p6862 a b) rfl
theorem p8022 : (c2154 a b) * TCGen.eval a b TCGen.A = (c2167 a b) := tc_inv a b (p8021 a b)
theorem p8023 : (c2167 a b) = (c2169 a b) := tc_sym (p8015 a b)
theorem p8024 : (c2167 a b) * TCGen.eval a b TCGen.b = (c2168 a b) := tc_cong a b (p8023 a b) (p6861 a b) rfl
theorem p8025 : (c2168 a b) * TCGen.eval a b TCGen.B = (c2167 a b) := tc_inv a b (p8024 a b)
theorem p8026 : (c938 a b) = (c2153 a b) := tc_sym (p8019 a b)
theorem p8027 : (c2007 a b) = (c2152 a b) := tc_col a b (p8026 a b) (p6339 a b) (p6762 a b)
theorem p8028 : (c2152 a b) = (c2007 a b) := tc_sym (p8027 a b)
theorem p8029 : (c938 a b) = (c2153 a b) := tc_sym (p8019 a b)
theorem p8030 : (c938 a b) * TCGen.eval a b TCGen.B = (c2154 a b) := tc_cong a b (p8029 a b) (p6763 a b) rfl
theorem p8031 : (c2154 a b) * TCGen.eval a b TCGen.b = (c938 a b) := tc_inv a b (p8030 a b)
theorem p8032 : (c2007 a b) = (c2152 a b) := tc_sym (p8028 a b)
theorem p8033 : (c2157 a b) = (c2151 a b) := tc_col a b (p8032 a b) (p6773 a b) (p6760 a b)
theorem p8034 : (c2151 a b) = (c2157 a b) := tc_sym (p8033 a b)
theorem p8035 : (c2157 a b) = (c2151 a b) := tc_sym (p8034 a b)
theorem p8036 : (c2151 a b) = (c2157 a b) := tc_sym (p8035 a b)
theorem p8037 : (c2151 a b) * TCGen.eval a b TCGen.A = (c2252 a b) := tc_cong a b (p8036 a b) (p7134 a b) rfl
theorem p8038 : (c2252 a b) * TCGen.eval a b TCGen.a = (c2151 a b) := tc_inv a b (p8037 a b)
theorem p8039 : (c2151 a b) = (c2157 a b) := tc_sym (p8035 a b)
theorem p8040 : (c2151 a b) * TCGen.eval a b TCGen.B = (c2007 a b) := tc_cong a b (p8039 a b) (p6774 a b) rfl
theorem p8041 : (c2007 a b) * TCGen.eval a b TCGen.b = (c2151 a b) := tc_inv a b (p8040 a b)
theorem p8042 : (c2263 a b) * TCGen.eval a b TCGen.a = (c2445 a b) := rfl
theorem p8043 : (c2445 a b) * TCGen.eval a b TCGen.A = (c2263 a b) := tc_inv a b (p8042 a b)
theorem p8044 : (c2445 a b) * TCGen.eval a b TCGen.b = (c2446 a b) := rfl
theorem p8045 : (c2446 a b) * TCGen.eval a b TCGen.B = (c2445 a b) := tc_inv a b (p8044 a b)
theorem p8046 : (c2446 a b) * TCGen.eval a b TCGen.b = (c2447 a b) := rfl
theorem p8047 : (c2447 a b) * TCGen.eval a b TCGen.B = (c2446 a b) := tc_inv a b (p8046 a b)
theorem p8048 : (c2447 a b) * TCGen.eval a b TCGen.a = (c566 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p1286 a b)) (p3476 a b)) (p7159 a b)) (p8042 a b)) (p8044 a b)) (p8046 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p114 a b)) (p103 a b)) (p1243 a b)) (p7378 a b)) (p7380 a b)) rfl
theorem p8049 : (c566 a b) * TCGen.eval a b TCGen.A = (c2447 a b) := tc_inv a b (p8048 a b)
theorem p8050 : (c2445 a b) * TCGen.eval a b TCGen.B = (c2448 a b) := rfl
theorem p8051 : (c2448 a b) * TCGen.eval a b TCGen.b = (c2445 a b) := tc_inv a b (p8050 a b)
theorem p8052 : (c2448 a b) * TCGen.eval a b TCGen.B = (c2447 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p1286 a b)) (p2505 a b)) (p8007 a b)) (p8042 a b)) (p8050 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p6312 a b)) (p100 a b)) (p1243 a b)) (p1241 a b)) (p6329 a b)) (p8049 a b)) rfl
theorem p8053 : (c2447 a b) * TCGen.eval a b TCGen.b = (c2448 a b) := tc_inv a b (p8052 a b)
theorem p8054 : (c2322 a b) * TCGen.eval a b TCGen.a = (c2449 a b) := rfl
theorem p8055 : (c2449 a b) * TCGen.eval a b TCGen.A = (c2322 a b) := tc_inv a b (p8054 a b)
theorem p8056 : (c2449 a b) * TCGen.eval a b TCGen.a = (c2450 a b) := rfl
theorem p8057 : (c2450 a b) * TCGen.eval a b TCGen.A = (c2449 a b) := tc_inv a b (p8056 a b)
theorem p8058 : (c2450 a b) * TCGen.eval a b TCGen.B = (c2451 a b) := rfl
theorem p8060 : (c2451 a b) * TCGen.eval a b TCGen.a = (c2163 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p1286 a b)) (p1369 a b)) (p7821 a b)) (p6333 a b)) (p7346 a b)) (p8054 a b)) (p8056 a b)) (p8058 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p6312 a b)) (p99 a b)) (p6281 a b)) (p7007 a b)) (p6482 a b)) (p7021 a b)) (p6847 a b)) rfl
theorem p8062 : (c2439 a b) * TCGen.eval a b TCGen.b = (c2452 a b) := rfl
theorem p8063 : (c2452 a b) * TCGen.eval a b TCGen.B = (c2439 a b) := tc_inv a b (p8062 a b)
theorem p8064 : (c2452 a b) * TCGen.eval a b TCGen.A = (c2453 a b) := rfl
theorem p8065 : (c2453 a b) * TCGen.eval a b TCGen.a = (c2452 a b) := tc_inv a b (p8064 a b)
theorem p8066 : (c2452 a b) * TCGen.eval a b TCGen.a = (c2310 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p1286 a b)) (p1369 a b)) (p7827 a b)) (p7629 a b)) (p7628 a b)) (p7980 a b)) (p8062 a b)) (p8064 a b)) (p8065 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p1286 a b)) (p2505 a b)) (p2503 a b)) (p7867 a b)) (p7868 a b)) (p7317 a b)) rfl
theorem p8067 : (c2310 a b) * TCGen.eval a b TCGen.A = (c2452 a b) := tc_inv a b (p8066 a b)
theorem p8068 : (c2355 a b) * TCGen.eval a b TCGen.a = (c2454 a b) := rfl
theorem p8070 : (c2454 a b) * TCGen.eval a b TCGen.a = (c2455 a b) := rfl
theorem p8071 : (c2455 a b) * TCGen.eval a b TCGen.A = (c2454 a b) := tc_inv a b (p8070 a b)
theorem p8072 : (c2455 a b) * TCGen.eval a b TCGen.b = (c2456 a b) := rfl
theorem p8074 : (c2456 a b) * TCGen.eval a b TCGen.b = (c2457 a b) := rfl
theorem p8076 : (c2457 a b) * TCGen.eval a b TCGen.a = (c2458 a b) := rfl
theorem p8078 : (c2458 a b) * TCGen.eval a b TCGen.a = (c2349 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p1286 a b)) (p1369 a b)) (p7827 a b)) (p7573 a b)) (p8068 a b)) (p8070 a b)) (p8072 a b)) (p8074 a b)) (p8076 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p114 a b)) (p103 a b)) (p1243 a b)) (p7363 a b)) (p7456 a b)) (p7558 a b)) rfl
theorem p8079 : (c2349 a b) * TCGen.eval a b TCGen.A = (c2458 a b) := tc_inv a b (p8078 a b)
theorem p8080 : (c2441 a b) * TCGen.eval a b TCGen.B = (c2459 a b) := rfl
theorem p8081 : (c2459 a b) * TCGen.eval a b TCGen.b = (c2441 a b) := tc_inv a b (p8080 a b)
theorem p8082 : (c2459 a b) * TCGen.eval a b TCGen.A = (c2460 a b) := rfl
theorem p8083 : (c2460 a b) * TCGen.eval a b TCGen.a = (c2459 a b) := tc_inv a b (p8082 a b)
theorem p8084 : (c2459 a b) * TCGen.eval a b TCGen.a = (c1184 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p1286 a b)) (p1369 a b)) (p7830 a b)) (p7183 a b)) (p7182 a b)) (p7986 a b)) (p8080 a b)) (p8082 a b)) (p8083 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p1286 a b)) (p3476 a b)) (p3478 a b)) (p7864 a b)) (p7865 a b)) (p3480 a b)) rfl
theorem p8085 : (c1184 a b) * TCGen.eval a b TCGen.A = (c2459 a b) := tc_inv a b (p8084 a b)
theorem p8086 : (c2344 a b) * TCGen.eval a b TCGen.a = (c2461 a b) := rfl
theorem p8087 : (c2461 a b) * TCGen.eval a b TCGen.A = (c2344 a b) := tc_inv a b (p8086 a b)
theorem p8088 : (c2461 a b) * TCGen.eval a b TCGen.a = (c2462 a b) := rfl
theorem p8090 : (c2462 a b) * TCGen.eval a b TCGen.B = (c2463 a b) := rfl
theorem p8092 : (c2463 a b) * TCGen.eval a b TCGen.B = (c2464 a b) := rfl
theorem p8094 : (c2464 a b) * TCGen.eval a b TCGen.a = (c2465 a b) := rfl
theorem p8096 : (c2465 a b) * TCGen.eval a b TCGen.a = (c2338 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p1286 a b)) (p1369 a b)) (p7830 a b)) (p7547 a b)) (p8086 a b)) (p8088 a b)) (p8090 a b)) (p8092 a b)) (p8094 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p6312 a b)) (p100 a b)) (p1243 a b)) (p7363 a b)) (p7368 a b)) (p7532 a b)) rfl
theorem p8097 : (c2338 a b) * TCGen.eval a b TCGen.A = (c2465 a b) := tc_inv a b (p8096 a b)
theorem p8098 : (c2438 a b) * TCGen.eval a b TCGen.B = (c2466 a b) := rfl
theorem p8100 : (c2466 a b) * TCGen.eval a b TCGen.a = (c2467 a b) := rfl
theorem p8101 : (c2467 a b) * TCGen.eval a b TCGen.A = (c2466 a b) := tc_inv a b (p8100 a b)
theorem p8102 : (c2467 a b) * TCGen.eval a b TCGen.b = (c2468 a b) := rfl
theorem p8103 : (c2468 a b) * TCGen.eval a b TCGen.B = (c2467 a b) := tc_inv a b (p8102 a b)
theorem p8104 : (c2468 a b) * TCGen.eval a b TCGen.a = (c2469 a b) := rfl
theorem p8105 : (c2469 a b) * TCGen.eval a b TCGen.A = (c2468 a b) := tc_inv a b (p8104 a b)
theorem p8106 : (c2469 a b) * TCGen.eval a b TCGen.B = (c2470 a b) := rfl
theorem p8107 : (c2470 a b) * TCGen.eval a b TCGen.b = (c2469 a b) := tc_inv a b (p8106 a b)
theorem p8108 : (c2470 a b) * TCGen.eval a b TCGen.a = (c2147 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p1286 a b)) (p3476 a b)) (p7976 a b)) (p8098 a b)) (p8100 a b)) (p8102 a b)) (p8104 a b)) (p8106 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p6312 a b)) (p99 a b)) (p97 a b)) (p6253 a b)) (p6347 a b)) (p6345 a b)) (p7495 a b)) rfl
theorem p8109 : (c2147 a b) * TCGen.eval a b TCGen.A = (c2470 a b) := tc_inv a b (p8108 a b)
theorem p8110 : (c1183 a b) * TCGen.eval a b TCGen.B = (c2471 a b) := rfl
theorem p8111 : (c2471 a b) * TCGen.eval a b TCGen.b = (c1183 a b) := tc_inv a b (p8110 a b)
theorem p8112 : (c2471 a b) * TCGen.eval a b TCGen.a = (c2472 a b) := rfl
theorem p8113 : (c2472 a b) * TCGen.eval a b TCGen.A = (c2471 a b) := tc_inv a b (p8112 a b)
theorem p8114 : (c2472 a b) * TCGen.eval a b TCGen.b = (c2473 a b) := rfl
theorem p8115 : (c2473 a b) * TCGen.eval a b TCGen.B = (c2472 a b) := tc_inv a b (p8114 a b)
theorem p8116 : (c2473 a b) * TCGen.eval a b TCGen.A = (c2474 a b) := rfl
theorem p8117 : (c2474 a b) * TCGen.eval a b TCGen.a = (c2473 a b) := tc_inv a b (p8116 a b)
theorem p8118 : (c2474 a b) * TCGen.eval a b TCGen.B = (c2475 a b) := rfl
theorem p8119 : (c2475 a b) * TCGen.eval a b TCGen.b = (c2474 a b) := tc_inv a b (p8118 a b)
theorem p8120 : (c2475 a b) * TCGen.eval a b TCGen.a = (c2476 a b) := rfl
theorem p8121 : (c2476 a b) * TCGen.eval a b TCGen.A = (c2475 a b) := tc_inv a b (p8120 a b)
theorem p8122 : (c2476 a b) * TCGen.eval a b TCGen.b = (c2477 a b) := rfl
theorem p8123 : (c2477 a b) * TCGen.eval a b TCGen.B = (c2476 a b) := tc_inv a b (p8122 a b)
theorem p8124 : (c2477 a b) * TCGen.eval a b TCGen.A = (c2478 a b) := rfl
theorem p8125 : (c2478 a b) * TCGen.eval a b TCGen.a = (c2477 a b) := tc_inv a b (p8124 a b)
theorem p8126 : (c2478 a b) * TCGen.eval a b TCGen.B = (c2243 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p1286 a b)) (p3476 a b)) (p3478 a b)) (p8110 a b)) (p8112 a b)) (p8114 a b)) (p8116 a b)) (p8118 a b)) (p8120 a b)) (p8122 a b)) (p8124 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p6312 a b)) (p6480 a b)) (p6496 a b)) (p7103 a b)) rfl
theorem p8127 : (c2243 a b) * TCGen.eval a b TCGen.b = (c2478 a b) := tc_inv a b (p8126 a b)
theorem p8128 : (c2466 a b) * TCGen.eval a b TCGen.B = (c2479 a b) := rfl
theorem p8129 : (c2479 a b) * TCGen.eval a b TCGen.b = (c2466 a b) := tc_inv a b (p8128 a b)
theorem p8130 : (c2479 a b) * TCGen.eval a b TCGen.B = (c2480 a b) := rfl
theorem p8131 : (c2480 a b) * TCGen.eval a b TCGen.b = (c2479 a b) := tc_inv a b (p8130 a b)
theorem p8132 : (c2480 a b) * TCGen.eval a b TCGen.a = (c2481 a b) := rfl
theorem p8133 : (c2481 a b) * TCGen.eval a b TCGen.A = (c2480 a b) := tc_inv a b (p8132 a b)
theorem p8134 : (c2481 a b) * TCGen.eval a b TCGen.B = (c94 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p1286 a b)) (p2505 a b)) (p8007 a b)) (p7160 a b)) (p7976 a b)) (p8098 a b)) (p8128 a b)) (p8130 a b)) (p8132 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c45 a b)) (p6312 a b)) (p100 a b)) (p102 a b)) (p206 a b)) (p246 a b)) (p244 a b)) rfl
theorem p8135 : (c94 a b) * TCGen.eval a b TCGen.b = (c2481 a b) := tc_inv a b (p8134 a b)
theorem p8139 : (c417 a b) * TCGen.eval a b TCGen.B = (c2483 a b) := rfl
theorem p8140 : (c2483 a b) * TCGen.eval a b TCGen.b = (c417 a b) := tc_inv a b (p8139 a b)
theorem p8141 : (c2483 a b) * TCGen.eval a b TCGen.a = (c2484 a b) := rfl
theorem p8142 : (c2484 a b) * TCGen.eval a b TCGen.A = (c2483 a b) := tc_inv a b (p8141 a b)
theorem p8143 : (c2484 a b) * TCGen.eval a b TCGen.a = (c2485 a b) := rfl
theorem p8144 : (c2485 a b) * TCGen.eval a b TCGen.A = (c2484 a b) := tc_inv a b (p8143 a b)
theorem p8145 : (c2485 a b) * TCGen.eval a b TCGen.B = (c63 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p1066 a b)) (p70 a b)) (p268 a b)) (p988 a b)) (p1146 a b)) (p8139 a b)) (p8141 a b)) (p8143 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p1089 a b)) (p160 a b)) (p158 a b)) rfl
theorem p8146 : (c63 a b) * TCGen.eval a b TCGen.b = (c2485 a b) := tc_inv a b (p8145 a b)
theorem p8147 : (c1888 a b) * TCGen.eval a b TCGen.a = (c2486 a b) := rfl
theorem p8148 : (c2486 a b) * TCGen.eval a b TCGen.A = (c1888 a b) := tc_inv a b (p8147 a b)
theorem p8149 : (c2486 a b) * TCGen.eval a b TCGen.b = (c2487 a b) := rfl
theorem p8150 : (c2487 a b) * TCGen.eval a b TCGen.B = (c2486 a b) := tc_inv a b (p8149 a b)
theorem p8151 : (c2487 a b) * TCGen.eval a b TCGen.b = (c411 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p1066 a b)) (p69 a b)) (p1182 a b)) (p1184 a b)) (p5531 a b)) (p5876 a b)) (p8147 a b)) (p8149 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p310 a b)) (p1018 a b)) (p1113 a b)) rfl
theorem p8152 : (c411 a b) * TCGen.eval a b TCGen.B = (c2487 a b) := tc_inv a b (p8151 a b)
theorem p8153 : (c1882 a b) * TCGen.eval a b TCGen.a = (c2488 a b) := rfl
theorem p8154 : (c2488 a b) * TCGen.eval a b TCGen.A = (c1882 a b) := tc_inv a b (p8153 a b)
theorem p8155 : (c2488 a b) * TCGen.eval a b TCGen.B = (c2489 a b) := rfl
theorem p8156 : (c2489 a b) * TCGen.eval a b TCGen.b = (c2488 a b) := tc_inv a b (p8155 a b)
theorem p8157 : (c2489 a b) * TCGen.eval a b TCGen.B = (c411 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p1066 a b)) (p1094 a b)) (p5671 a b)) (p1184 a b)) (p5767 a b)) (p5861 a b)) (p8153 a b)) (p8155 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p1089 a b)) (p1123 a b)) (p1113 a b)) rfl
theorem p8158 : (c411 a b) * TCGen.eval a b TCGen.b = (c2489 a b) := tc_inv a b (p8157 a b)
theorem p8159 : (c1093 a b) * TCGen.eval a b TCGen.b = (c2490 a b) := rfl
theorem p8161 : (c2490 a b) * TCGen.eval a b TCGen.b = (c2491 a b) := rfl
theorem p8163 : (c2491 a b) * TCGen.eval a b TCGen.a = (c2492 a b) := rfl
theorem p8165 : (c2492 a b) * TCGen.eval a b TCGen.a = (c2493 a b) := rfl
theorem p8166 : (c2493 a b) * TCGen.eval a b TCGen.A = (c2492 a b) := tc_inv a b (p8165 a b)
theorem p8167 : (c2493 a b) * TCGen.eval a b TCGen.b = (c2494 a b) := rfl
theorem p8168 : (c2494 a b) * TCGen.eval a b TCGen.B = (c2493 a b) := tc_inv a b (p8167 a b)
theorem p8169 : (c2494 a b) * TCGen.eval a b TCGen.b = (c2495 a b) := rfl
theorem p8170 : (c2495 a b) * TCGen.eval a b TCGen.B = (c2494 a b) := tc_inv a b (p8169 a b)
theorem p8171 : (c2495 a b) * TCGen.eval a b TCGen.a = (c411 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p1066 a b)) (p70 a b)) (p37 a b)) (p2702 a b)) (p3055 a b)) (p3228 a b)) (p8159 a b)) (p8161 a b)) (p8163 a b)) (p8165 a b)) (p8167 a b)) (p8169 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p310 a b)) (p1018 a b)) (p1113 a b)) rfl
theorem p8172 : (c411 a b) * TCGen.eval a b TCGen.A = (c2495 a b) := tc_inv a b (p8171 a b)
theorem p8173 : (c1093 a b) * TCGen.eval a b TCGen.B = (c2496 a b) := rfl
theorem p8175 : (c2496 a b) * TCGen.eval a b TCGen.B = (c2497 a b) := rfl
theorem p8177 : (c2497 a b) * TCGen.eval a b TCGen.a = (c2498 a b) := rfl
theorem p8179 : (c2498 a b) * TCGen.eval a b TCGen.a = (c2499 a b) := rfl
theorem p8180 : (c2499 a b) * TCGen.eval a b TCGen.A = (c2498 a b) := tc_inv a b (p8179 a b)
theorem p8181 : (c2499 a b) * TCGen.eval a b TCGen.B = (c2500 a b) := rfl
theorem p8182 : (c2500 a b) * TCGen.eval a b TCGen.b = (c2499 a b) := tc_inv a b (p8181 a b)
theorem p8183 : (c2500 a b) * TCGen.eval a b TCGen.B = (c2495 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p1066 a b)) (p70 a b)) (p268 a b)) (p322 a b)) (p3055 a b)) (p3228 a b)) (p8173 a b)) (p8175 a b)) (p8177 a b)) (p8179 a b)) (p8181 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p1089 a b)) (p1123 a b)) (p1113 a b)) (p8172 a b)) rfl
theorem p8184 : (c2495 a b) * TCGen.eval a b TCGen.b = (c2500 a b) := tc_inv a b (p8183 a b)
theorem p8185 : (c1934 a b) * TCGen.eval a b TCGen.a = (c2501 a b) := rfl
theorem p8186 : (c2501 a b) * TCGen.eval a b TCGen.A = (c1934 a b) := tc_inv a b (p8185 a b)
theorem p8187 : (c2501 a b) * TCGen.eval a b TCGen.B = (c2502 a b) := rfl
theorem p8188 : (c2502 a b) * TCGen.eval a b TCGen.b = (c2501 a b) := tc_inv a b (p8187 a b)
theorem p8189 : (c2502 a b) * TCGen.eval a b TCGen.a = (c2503 a b) := rfl
theorem p8190 : (c2503 a b) * TCGen.eval a b TCGen.A = (c2502 a b) := tc_inv a b (p8189 a b)
theorem p8191 : (c2503 a b) * TCGen.eval a b TCGen.b = (c2504 a b) := rfl
theorem p8192 : (c2504 a b) * TCGen.eval a b TCGen.B = (c2503 a b) := tc_inv a b (p8191 a b)
theorem p8193 : (c2504 a b) * TCGen.eval a b TCGen.a = (c2505 a b) := rfl
theorem p8194 : (c2505 a b) * TCGen.eval a b TCGen.A = (c2504 a b) := tc_inv a b (p8193 a b)
theorem p8195 : (c2505 a b) * TCGen.eval a b TCGen.B = (c2506 a b) := rfl
theorem p8196 : (c2506 a b) * TCGen.eval a b TCGen.b = (c2505 a b) := tc_inv a b (p8195 a b)
theorem p8197 : (c2506 a b) * TCGen.eval a b TCGen.a = (c461 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p1066 a b)) (p69 a b)) (p1073 a b)) (p5143 a b)) (p5448 a b)) (p6026 a b)) (p8185 a b)) (p8187 a b)) (p8189 a b)) (p8191 a b)) (p8193 a b)) (p8195 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p1089 a b)) (p160 a b)) (p1256 a b)) rfl
theorem p8198 : (c461 a b) * TCGen.eval a b TCGen.A = (c2506 a b) := tc_inv a b (p8197 a b)
theorem p8199 : (c1766 a b) * TCGen.eval a b TCGen.A = (c2507 a b) := rfl
theorem p8200 : (c2507 a b) * TCGen.eval a b TCGen.a = (c1766 a b) := tc_inv a b (p8199 a b)
theorem p8201 : (c2507 a b) * TCGen.eval a b TCGen.b = (c2460 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p1066 a b)) (p69 a b)) (p67 a b)) (p4875 a b)) (p3423 a b)) (p5463 a b)) (p8199 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p310 a b)) (p956 a b)) (p1090 a b)) (p7822 a b)) (p7830 a b)) (p7986 a b)) (p8080 a b)) (p8082 a b)) rfl
theorem p8203 : (c1700 a b) * TCGen.eval a b TCGen.A = (c2508 a b) := rfl
theorem p8204 : (c2508 a b) * TCGen.eval a b TCGen.a = (c1700 a b) := tc_inv a b (p8203 a b)
theorem p8205 : (c2508 a b) * TCGen.eval a b TCGen.B = (c2509 a b) := rfl
theorem p8206 : (c2509 a b) * TCGen.eval a b TCGen.b = (c2508 a b) := tc_inv a b (p8205 a b)
theorem p8207 : (c2509 a b) * TCGen.eval a b TCGen.a = (c2510 a b) := rfl
theorem p8209 : (c2510 a b) * TCGen.eval a b TCGen.b = (c2511 a b) := rfl
theorem p8210 : (c2511 a b) * TCGen.eval a b TCGen.B = (c2510 a b) := tc_inv a b (p8209 a b)
theorem p8211 : (c2511 a b) * TCGen.eval a b TCGen.A = (c2512 a b) := rfl
theorem p8212 : (c2512 a b) * TCGen.eval a b TCGen.a = (c2511 a b) := tc_inv a b (p8211 a b)
theorem p8213 : (c2512 a b) * TCGen.eval a b TCGen.B = (c2513 a b) := rfl
theorem p8214 : (c2513 a b) * TCGen.eval a b TCGen.b = (c2512 a b) := tc_inv a b (p8213 a b)
theorem p8215 : (c2513 a b) * TCGen.eval a b TCGen.a = (c398 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p1066 a b)) (p69 a b)) (p67 a b)) (p4978 a b)) (p4982 a b)) (p5494 a b)) (p8203 a b)) (p8205 a b)) (p8207 a b)) (p8209 a b)) (p8211 a b)) (p8213 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p1089 a b)) (p1079 a b)) (p1131 a b)) rfl
theorem p8216 : (c398 a b) * TCGen.eval a b TCGen.A = (c2513 a b) := tc_inv a b (p8215 a b)
theorem p8217 : (c1827 a b) * TCGen.eval a b TCGen.b = (c2514 a b) := rfl
theorem p8218 : (c2514 a b) * TCGen.eval a b TCGen.B = (c1827 a b) := tc_inv a b (p8217 a b)
theorem p8219 : (c2514 a b) * TCGen.eval a b TCGen.a = (c2515 a b) := rfl
theorem p8220 : (c2515 a b) * TCGen.eval a b TCGen.A = (c2514 a b) := tc_inv a b (p8219 a b)
theorem p8221 : (c2515 a b) * TCGen.eval a b TCGen.b = (c2516 a b) := rfl
theorem p8222 : (c2516 a b) * TCGen.eval a b TCGen.B = (c2515 a b) := tc_inv a b (p8221 a b)
theorem p8223 : (c2516 a b) * TCGen.eval a b TCGen.b = (c461 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p1066 a b)) (p69 a b)) (p1182 a b)) (p5670 a b)) (p1096 a b)) (p5693 a b)) (p5695 a b)) (p8217 a b)) (p8219 a b)) (p8221 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c46 a b)) (p310 a b)) (p1018 a b)) (p1124 a b)) (p160 a b)) (p1256 a b)) rfl
theorem p8224 : (c461 a b) * TCGen.eval a b TCGen.B = (c2516 a b) := tc_inv a b (p8223 a b)
theorem p8225 : (c439 a b) * TCGen.eval a b TCGen.b = (c2517 a b) := rfl
theorem p8226 : (c2517 a b) * TCGen.eval a b TCGen.B = (c439 a b) := tc_inv a b (p8225 a b)
theorem p8228 : (c2481 a b) * TCGen.eval a b TCGen.b = (c81 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c47 a b)) (p1307 a b)) (p246 a b)) (p1105 a b)) (p1104 a b)) (p244 a b)) (p242 a b)) (p241 a b)) (p8135 a b)) (p8133 a b)) (p8132 a b)) (path_step a b (path_nil a b (c47 a b)) (p1307 a b)) rfl
theorem p8229 : (c2481 a b) = (c80 a b) := tc_col_i a b (p8228 a b) (p204 a b) rfl
theorem p8230 : (c80 a b) = (c2481 a b) := tc_sym (p8229 a b)
theorem p8231 : (c2481 a b) = (c80 a b) := tc_sym (p8230 a b)
theorem p8232 : (c80 a b) = (c2481 a b) := tc_sym (p8231 a b)
theorem p8233 : (c502 a b) = (c2480 a b) := tc_col a b (p8232 a b) (p1413 a b) (p8133 a b)
theorem p8234 : (c2480 a b) = (c502 a b) := tc_sym (p8233 a b)
theorem p8235 : (c80 a b) = (c2481 a b) := tc_sym (p8231 a b)
theorem p8236 : (c79 a b) = (c94 a b) := tc_col a b (p8235 a b) (p202 a b) (p8134 a b)
theorem p8237 : (c94 a b) = (c79 a b) := tc_sym (p8236 a b)
theorem p8238 : (c502 a b) = (c2480 a b) := tc_sym (p8234 a b)
theorem p8239 : (c2363 a b) = (c2479 a b) := tc_col a b (p8238 a b) (p7591 a b) (p8131 a b)
theorem p8240 : (c2479 a b) = (c2363 a b) := tc_sym (p8239 a b)
theorem p8241 : (c79 a b) = (c94 a b) := tc_sym (p8237 a b)
theorem p8242 : (c286 a b) = (c277 a b) := tc_col a b (p8241 a b) (p1325 a b) (p1322 a b)
theorem p8243 : (c277 a b) = (c286 a b) := tc_sym (p8242 a b)
theorem p8244 : (c286 a b) = (c277 a b) := tc_sym (p8243 a b)
theorem p8245 : (c79 a b) = (c94 a b) := tc_sym (p8237 a b)
theorem p8246 : (c78 a b) = (c93 a b) := tc_col a b (p8245 a b) (p200 a b) (p242 a b)
theorem p8247 : (c93 a b) = (c78 a b) := tc_sym (p8246 a b)
theorem p8248 : (c79 a b) = (c94 a b) := tc_sym (p8237 a b)
theorem p8249 : (c2372 a b) = (c95 a b) := tc_col a b (p8248 a b) (p7613 a b) (p243 a b)
theorem p8250 : (c95 a b) = (c2372 a b) := tc_sym (p8249 a b)
theorem p8251 : (c2372 a b) = (c95 a b) := tc_sym (p8250 a b)
theorem p8252 : (c2363 a b) = (c2479 a b) := tc_sym (p8240 a b)
theorem p8253 : (c2363 a b) * TCGen.eval a b TCGen.b = (c2466 a b) := tc_cong a b (p8252 a b) (p8129 a b) rfl
theorem p8254 : (c2466 a b) * TCGen.eval a b TCGen.B = (c2363 a b) := tc_inv a b (p8253 a b)
theorem p8255 : (c277 a b) = (c286 a b) := tc_sym (p8244 a b)
theorem p8256 : (c278 a b) = (c287 a b) := tc_col a b (p8255 a b) (p730 a b) (p760 a b)
theorem p8257 : (c287 a b) = (c278 a b) := tc_sym (p8256 a b)
theorem p8258 : (c277 a b) = (c286 a b) := tc_sym (p8244 a b)
theorem p8259 : (c277 a b) * TCGen.eval a b TCGen.A = (c79 a b) := tc_cong a b (p8258 a b) (p1326 a b) rfl
theorem p8260 : (c79 a b) * TCGen.eval a b TCGen.a = (c277 a b) := tc_inv a b (p8259 a b)
theorem p8261 : (c78 a b) = (c93 a b) := tc_sym (p8247 a b)
theorem p8262 : (c77 a b) = (c92 a b) := tc_col a b (p8261 a b) (p198 a b) (p240 a b)
theorem p8263 : (c92 a b) = (c77 a b) := tc_sym (p8262 a b)
theorem p8264 : (c78 a b) = (c93 a b) := tc_sym (p8247 a b)
theorem p8265 : (c78 a b) * TCGen.eval a b TCGen.b = (c2276 a b) := tc_cong a b (p8264 a b) (p7227 a b) rfl
theorem p8266 : (c2276 a b) * TCGen.eval a b TCGen.B = (c78 a b) := tc_inv a b (p8265 a b)
theorem p8267 : (c95 a b) = (c2372 a b) := tc_sym (p8251 a b)
theorem p8268 : (c410 a b) = (c2371 a b) := tc_col a b (p8267 a b) (p1105 a b) (p7611 a b)
theorem p8269 : (c2371 a b) = (c410 a b) := tc_sym (p8268 a b)
theorem p8270 : (c95 a b) = (c2372 a b) := tc_sym (p8251 a b)
theorem p8271 : (c95 a b) * TCGen.eval a b TCGen.b = (c79 a b) := tc_cong a b (p8270 a b) (p7612 a b) rfl
theorem p8272 : (c79 a b) * TCGen.eval a b TCGen.B = (c95 a b) := tc_inv a b (p8271 a b)
theorem p8273 : (c278 a b) = (c287 a b) := tc_sym (p8257 a b)
theorem p8274 : (c278 a b) * TCGen.eval a b TCGen.B = (c288 a b) := tc_cong a b (p8273 a b) (p762 a b) rfl
theorem p8275 : (c288 a b) * TCGen.eval a b TCGen.b = (c278 a b) := tc_inv a b (p8274 a b)
theorem p8276 : (c77 a b) = (c92 a b) := tc_sym (p8263 a b)
theorem p8277 : (c77 a b) * TCGen.eval a b TCGen.b = (c91 a b) := tc_cong a b (p8276 a b) (p238 a b) rfl
theorem p8278 : (c91 a b) * TCGen.eval a b TCGen.B = (c77 a b) := tc_inv a b (p8277 a b)
theorem p8279 : (c410 a b) = (c2371 a b) := tc_sym (p8269 a b)
theorem p8280 : (c2374 a b) = (c2370 a b) := tc_col a b (p8279 a b) (p7617 a b) (p7609 a b)
theorem p8281 : (c2370 a b) = (c2374 a b) := tc_sym (p8280 a b)
theorem p8282 : (c2374 a b) = (c2370 a b) := tc_sym (p8281 a b)
theorem p8283 : (c2370 a b) = (c2374 a b) := tc_sym (p8282 a b)
theorem p8284 : (c2370 a b) * TCGen.eval a b TCGen.b = (c410 a b) := tc_cong a b (p8283 a b) (p7618 a b) rfl
theorem p8285 : (c410 a b) * TCGen.eval a b TCGen.B = (c2370 a b) := tc_inv a b (p8284 a b)
theorem p8286 : (c277 a b) * TCGen.eval a b TCGen.b = (c2518 a b) := rfl
theorem p8287 : (c2518 a b) * TCGen.eval a b TCGen.B = (c277 a b) := tc_inv a b (p8286 a b)
theorem p8288 : (c2518 a b) * TCGen.eval a b TCGen.b = (c2519 a b) := rfl
theorem p8289 : (c2519 a b) * TCGen.eval a b TCGen.B = (c2518 a b) := tc_inv a b (p8288 a b)
theorem p8290 : (c2519 a b) * TCGen.eval a b TCGen.a = (c2520 a b) := rfl
theorem p8291 : (c2520 a b) * TCGen.eval a b TCGen.A = (c2519 a b) := tc_inv a b (p8290 a b)
theorem p8292 : (c2520 a b) * TCGen.eval a b TCGen.b = (c2521 a b) := rfl
theorem p8293 : (c2521 a b) * TCGen.eval a b TCGen.B = (c2520 a b) := tc_inv a b (p8292 a b)
theorem p8294 : (c2521 a b) * TCGen.eval a b TCGen.b = (c486 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c47 a b)) (p1307 a b)) (p246 a b)) (p8271 a b)) (p8260 a b)) (p8286 a b)) (p8288 a b)) (p8290 a b)) (p8292 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c47 a b)) (p887 a b)) (p1365 a b)) (p1355 a b)) rfl
theorem p8295 : (c486 a b) * TCGen.eval a b TCGen.B = (c2521 a b) := tc_inv a b (p8294 a b)
theorem p8296 : (c277 a b) * TCGen.eval a b TCGen.B = (c2522 a b) := rfl
theorem p8297 : (c2522 a b) * TCGen.eval a b TCGen.b = (c277 a b) := tc_inv a b (p8296 a b)
theorem p8298 : (c2522 a b) * TCGen.eval a b TCGen.B = (c2523 a b) := rfl
theorem p8299 : (c2523 a b) * TCGen.eval a b TCGen.b = (c2522 a b) := tc_inv a b (p8298 a b)
theorem p8300 : (c2523 a b) * TCGen.eval a b TCGen.a = (c2524 a b) := rfl
theorem p8302 : (c2524 a b) * TCGen.eval a b TCGen.B = (c2525 a b) := rfl
theorem p8304 : (c2525 a b) * TCGen.eval a b TCGen.B = (c486 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c47 a b)) (p1307 a b)) (p204 a b)) (p202 a b)) (p8260 a b)) (p8296 a b)) (p8298 a b)) (p8300 a b)) (p8302 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c47 a b)) (p877 a b)) (p879 a b)) (p1355 a b)) rfl
theorem p8305 : (c486 a b) * TCGen.eval a b TCGen.b = (c2525 a b) := tc_inv a b (p8304 a b)
theorem p8306 : (c479 a b) * TCGen.eval a b TCGen.B = (c2526 a b) := rfl
theorem p8307 : (c2526 a b) * TCGen.eval a b TCGen.b = (c479 a b) := tc_inv a b (p8306 a b)
theorem p8308 : (c2526 a b) * TCGen.eval a b TCGen.a = (c2527 a b) := rfl
theorem p8309 : (c2527 a b) * TCGen.eval a b TCGen.A = (c2526 a b) := tc_inv a b (p8308 a b)
theorem p8310 : (c2527 a b) * TCGen.eval a b TCGen.b = (c2528 a b) := rfl
theorem p8311 : (c2528 a b) * TCGen.eval a b TCGen.B = (c2527 a b) := tc_inv a b (p8310 a b)
theorem p8312 : (c2528 a b) * TCGen.eval a b TCGen.a = (c2529 a b) := rfl
theorem p8313 : (c2529 a b) * TCGen.eval a b TCGen.A = (c2528 a b) := tc_inv a b (p8312 a b)
theorem p8314 : (c2529 a b) * TCGen.eval a b TCGen.B = (c2530 a b) := rfl
theorem p8315 : (c2530 a b) * TCGen.eval a b TCGen.b = (c2529 a b) := tc_inv a b (p8314 a b)
theorem p8316 : (c2530 a b) * TCGen.eval a b TCGen.a = (c2531 a b) := rfl
theorem p8317 : (c2531 a b) * TCGen.eval a b TCGen.A = (c2530 a b) := tc_inv a b (p8316 a b)
theorem p8318 : (c2531 a b) * TCGen.eval a b TCGen.b = (c2532 a b) := rfl
theorem p8319 : (c2532 a b) * TCGen.eval a b TCGen.B = (c2531 a b) := tc_inv a b (p8318 a b)
theorem p8320 : (c2532 a b) * TCGen.eval a b TCGen.a = (c2533 a b) := rfl
theorem p8321 : (c2533 a b) * TCGen.eval a b TCGen.A = (c2532 a b) := tc_inv a b (p8320 a b)
theorem p8322 : (c2533 a b) * TCGen.eval a b TCGen.B = (c2534 a b) := rfl
theorem p8323 : (c2534 a b) * TCGen.eval a b TCGen.b = (c2533 a b) := tc_inv a b (p8322 a b)
theorem p8324 : (c2534 a b) * TCGen.eval a b TCGen.a = (c519 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c47 a b)) (p1307 a b)) (p246 a b)) (p1337 a b)) (p8306 a b)) (p8308 a b)) (p8310 a b)) (p8312 a b)) (p8314 a b)) (p8316 a b)) (p8318 a b)) (p8320 a b)) (p8322 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c47 a b)) (p877 a b)) (p1319 a b)) (p1453 a b)) rfl
theorem p8325 : (c519 a b) * TCGen.eval a b TCGen.A = (c2534 a b) := tc_inv a b (p8324 a b)
theorem p8326 : (c2373 a b) * TCGen.eval a b TCGen.b = (c2535 a b) := rfl
theorem p8328 : (c2535 a b) * TCGen.eval a b TCGen.A = (c2536 a b) := rfl
theorem p8329 : (c2536 a b) * TCGen.eval a b TCGen.a = (c2535 a b) := tc_inv a b (p8328 a b)
theorem p8330 : (c2536 a b) * TCGen.eval a b TCGen.b = (c2537 a b) := rfl
theorem p8331 : (c2537 a b) * TCGen.eval a b TCGen.B = (c2536 a b) := tc_inv a b (p8330 a b)
theorem p8332 : (c2537 a b) * TCGen.eval a b TCGen.a = (c2538 a b) := rfl
theorem p8333 : (c2538 a b) * TCGen.eval a b TCGen.A = (c2537 a b) := tc_inv a b (p8332 a b)
theorem p8334 : (c2538 a b) * TCGen.eval a b TCGen.b = (c2539 a b) := rfl
theorem p8335 : (c2539 a b) * TCGen.eval a b TCGen.B = (c2538 a b) := tc_inv a b (p8334 a b)
theorem p8336 : (c2539 a b) * TCGen.eval a b TCGen.A = (c822 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c47 a b)) (p1307 a b)) (p246 a b)) (p1105 a b)) (p7449 a b)) (p7614 a b)) (p8326 a b)) (p8328 a b)) (p8330 a b)) (p8332 a b)) (p8334 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c47 a b)) (p887 a b)) (p1331 a b)) (p1333 a b)) (p2431 a b)) (p2429 a b)) rfl
theorem p8337 : (c822 a b) * TCGen.eval a b TCGen.a = (c2539 a b) := tc_inv a b (p8336 a b)
theorem p8338 : (c2370 a b) * TCGen.eval a b TCGen.a = (c2540 a b) := rfl
theorem p8339 : (c2540 a b) * TCGen.eval a b TCGen.A = (c2370 a b) := tc_inv a b (p8338 a b)
theorem p8340 : (c2540 a b) * TCGen.eval a b TCGen.b = (c2541 a b) := rfl
theorem p8341 : (c2541 a b) * TCGen.eval a b TCGen.B = (c2540 a b) := tc_inv a b (p8340 a b)
theorem p8342 : (c2541 a b) * TCGen.eval a b TCGen.A = (c2542 a b) := rfl
theorem p8343 : (c2542 a b) * TCGen.eval a b TCGen.a = (c2541 a b) := tc_inv a b (p8342 a b)
theorem p8344 : (c2542 a b) * TCGen.eval a b TCGen.B = (c2543 a b) := rfl
theorem p8345 : (c2543 a b) * TCGen.eval a b TCGen.b = (c2542 a b) := tc_inv a b (p8344 a b)
theorem p8346 : (c2543 a b) * TCGen.eval a b TCGen.a = (c2544 a b) := rfl
theorem p8347 : (c2544 a b) * TCGen.eval a b TCGen.A = (c2543 a b) := tc_inv a b (p8346 a b)
theorem p8348 : (c2544 a b) * TCGen.eval a b TCGen.b = (c2545 a b) := rfl
theorem p8349 : (c2545 a b) * TCGen.eval a b TCGen.B = (c2544 a b) := tc_inv a b (p8348 a b)
theorem p8350 : (c2545 a b) * TCGen.eval a b TCGen.A = (c1102 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c47 a b)) (p1307 a b)) (p246 a b)) (p1105 a b)) (p8285 a b)) (p8338 a b)) (p8340 a b)) (p8342 a b)) (p8344 a b)) (p8346 a b)) (p8348 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c47 a b)) (p877 a b)) (p1327 a b)) (p1423 a b)) (p3268 a b)) (p3272 a b)) rfl
theorem p8351 : (c1102 a b) * TCGen.eval a b TCGen.a = (c2545 a b) := tc_inv a b (p8350 a b)
theorem p8352 : (c482 a b) * TCGen.eval a b TCGen.b = (c2546 a b) := rfl
theorem p8353 : (c2546 a b) * TCGen.eval a b TCGen.B = (c482 a b) := tc_inv a b (p8352 a b)
theorem p8354 : (c2546 a b) * TCGen.eval a b TCGen.b = (c2547 a b) := rfl
theorem p8355 : (c2547 a b) * TCGen.eval a b TCGen.B = (c2546 a b) := tc_inv a b (p8354 a b)
theorem p8356 : (c2547 a b) * TCGen.eval a b TCGen.b = (c2548 a b) := rfl
theorem p8357 : (c2548 a b) * TCGen.eval a b TCGen.B = (c2547 a b) := tc_inv a b (p8356 a b)
theorem p8358 : (c2548 a b) * TCGen.eval a b TCGen.a = (c2549 a b) := rfl
theorem p8360 : (c2549 a b) * TCGen.eval a b TCGen.b = (c2550 a b) := rfl
theorem p8362 : (c2550 a b) * TCGen.eval a b TCGen.b = (c519 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c47 a b)) (p1307 a b)) (p246 a b)) (p8271 a b)) (p201 a b)) (p1345 a b)) (p8352 a b)) (p8354 a b)) (p8356 a b)) (p8358 a b)) (p8360 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c47 a b)) (p887 a b)) (p1365 a b)) (p880 a b)) (p1319 a b)) (p1453 a b)) rfl
theorem p8363 : (c519 a b) * TCGen.eval a b TCGen.B = (c2550 a b) := tc_inv a b (p8362 a b)
theorem p8364 : (c2526 a b) * TCGen.eval a b TCGen.B = (c2551 a b) := rfl
theorem p8365 : (c2551 a b) * TCGen.eval a b TCGen.b = (c2526 a b) := tc_inv a b (p8364 a b)
theorem p8366 : (c2551 a b) * TCGen.eval a b TCGen.B = (c2552 a b) := rfl
theorem p8367 : (c2552 a b) * TCGen.eval a b TCGen.b = (c2551 a b) := tc_inv a b (p8366 a b)
theorem p8368 : (c2552 a b) * TCGen.eval a b TCGen.a = (c2553 a b) := rfl
theorem p8370 : (c2553 a b) * TCGen.eval a b TCGen.B = (c2554 a b) := rfl
theorem p8372 : (c2554 a b) * TCGen.eval a b TCGen.B = (c468 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c47 a b)) (p1307 a b)) (p204 a b)) (p202 a b)) (p8272 a b)) (p1337 a b)) (p8306 a b)) (p8364 a b)) (p8366 a b)) (p8368 a b)) (p8370 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c47 a b)) (p877 a b)) (p879 a b)) (p1364 a b)) (p1275 a b)) (p1273 a b)) rfl
theorem p8373 : (c468 a b) * TCGen.eval a b TCGen.b = (c2554 a b) := tc_inv a b (p8372 a b)
theorem p8374 : (c503 a b) * TCGen.eval a b TCGen.B = (c2555 a b) := rfl
theorem p8375 : (c2555 a b) * TCGen.eval a b TCGen.b = (c503 a b) := tc_inv a b (p8374 a b)
theorem p8377 : (c499 a b) * TCGen.eval a b TCGen.B = (c2556 a b) := rfl
theorem p8378 : (c2556 a b) * TCGen.eval a b TCGen.b = (c499 a b) := tc_inv a b (p8377 a b)
theorem p8380 : (c497 a b) * TCGen.eval a b TCGen.b = (c2557 a b) := rfl
theorem p8381 : (c2557 a b) * TCGen.eval a b TCGen.B = (c497 a b) := tc_inv a b (p8380 a b)
theorem p8383 : (c505 a b) * TCGen.eval a b TCGen.b = (c2558 a b) := rfl
theorem p8384 : (c2558 a b) * TCGen.eval a b TCGen.B = (c505 a b) := tc_inv a b (p8383 a b)
theorem p8386 : (c548 a b) * TCGen.eval a b TCGen.b = (c2559 a b) := rfl
theorem p8387 : (c2559 a b) * TCGen.eval a b TCGen.B = (c548 a b) := tc_inv a b (p8386 a b)
theorem p8388 : (c2559 a b) * TCGen.eval a b TCGen.a = (c2560 a b) := rfl
theorem p8389 : (c2560 a b) * TCGen.eval a b TCGen.A = (c2559 a b) := tc_inv a b (p8388 a b)
theorem p8390 : (c2560 a b) * TCGen.eval a b TCGen.a = (c2561 a b) := rfl
theorem p8391 : (c2561 a b) * TCGen.eval a b TCGen.A = (c2560 a b) := tc_inv a b (p8390 a b)
theorem p8392 : (c2561 a b) * TCGen.eval a b TCGen.b = (c55 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1521 a b)) (p54 a b)) (p334 a b)) (p1491 a b)) (p1605 a b)) (p8386 a b)) (p8388 a b)) (p8390 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1547 a b)) (p142 a b)) (p140 a b)) rfl
theorem p8393 : (c55 a b) * TCGen.eval a b TCGen.B = (c2561 a b) := tc_inv a b (p8392 a b)
theorem p8394 : (c1507 a b) * TCGen.eval a b TCGen.a = (c2562 a b) := rfl
theorem p8395 : (c2562 a b) * TCGen.eval a b TCGen.A = (c1507 a b) := tc_inv a b (p8394 a b)
theorem p8396 : (c2562 a b) * TCGen.eval a b TCGen.b = (c2303 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1521 a b)) (p1225 a b)) (p4418 a b)) (p4404 a b)) (p4535 a b)) (p4537 a b)) (p8394 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1547 a b)) (p1582 a b)) (p1569 a b)) (p7301 a b)) rfl
theorem p8397 : (c2303 a b) * TCGen.eval a b TCGen.B = (c2562 a b) := tc_inv a b (p8396 a b)
theorem p8398 : (c1511 a b) * TCGen.eval a b TCGen.a = (c2563 a b) := rfl
theorem p8400 : (c2563 a b) * TCGen.eval a b TCGen.B = (c2564 a b) := rfl
theorem p8401 : (c2564 a b) * TCGen.eval a b TCGen.b = (c2563 a b) := tc_inv a b (p8400 a b)
theorem p8402 : (c2564 a b) * TCGen.eval a b TCGen.B = (c542 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1521 a b)) (p53 a b)) (p1197 a b)) (p4404 a b)) (p4406 a b)) (p4584 a b)) (p8398 a b)) (p8400 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1006 a b)) (p1008 a b)) (p1569 a b)) rfl
theorem p8403 : (c542 a b) * TCGen.eval a b TCGen.b = (c2564 a b) := tc_inv a b (p8402 a b)
theorem p8404 : (c796 a b) * TCGen.eval a b TCGen.b = (c2565 a b) := rfl
theorem p8406 : (c2565 a b) * TCGen.eval a b TCGen.b = (c2566 a b) := rfl
theorem p8408 : (c2566 a b) * TCGen.eval a b TCGen.a = (c2567 a b) := rfl
theorem p8410 : (c2567 a b) * TCGen.eval a b TCGen.a = (c2568 a b) := rfl
theorem p8411 : (c2568 a b) * TCGen.eval a b TCGen.A = (c2567 a b) := tc_inv a b (p8410 a b)
theorem p8412 : (c2568 a b) * TCGen.eval a b TCGen.b = (c2569 a b) := rfl
theorem p8413 : (c2569 a b) * TCGen.eval a b TCGen.B = (c2568 a b) := tc_inv a b (p8412 a b)
theorem p8414 : (c2569 a b) * TCGen.eval a b TCGen.b = (c2570 a b) := rfl
theorem p8415 : (c2570 a b) * TCGen.eval a b TCGen.B = (c2569 a b) := tc_inv a b (p8414 a b)
theorem p8416 : (c2570 a b) * TCGen.eval a b TCGen.a = (c542 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1521 a b)) (p54 a b)) (p334 a b)) (p332 a b)) (p1904 a b)) (p2337 a b)) (p8404 a b)) (p8406 a b)) (p8408 a b)) (p8410 a b)) (p8412 a b)) (p8414 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1547 a b)) (p1582 a b)) (p1569 a b)) rfl
theorem p8417 : (c542 a b) * TCGen.eval a b TCGen.A = (c2570 a b) := tc_inv a b (p8416 a b)
theorem p8418 : (c796 a b) * TCGen.eval a b TCGen.B = (c2571 a b) := rfl
theorem p8420 : (c2571 a b) * TCGen.eval a b TCGen.B = (c2572 a b) := rfl
theorem p8422 : (c2572 a b) * TCGen.eval a b TCGen.a = (c2573 a b) := rfl
theorem p8424 : (c2573 a b) * TCGen.eval a b TCGen.a = (c2574 a b) := rfl
theorem p8425 : (c2574 a b) * TCGen.eval a b TCGen.A = (c2573 a b) := tc_inv a b (p8424 a b)
theorem p8426 : (c2574 a b) * TCGen.eval a b TCGen.B = (c2575 a b) := rfl
theorem p8427 : (c2575 a b) * TCGen.eval a b TCGen.b = (c2574 a b) := tc_inv a b (p8426 a b)
theorem p8428 : (c2575 a b) * TCGen.eval a b TCGen.B = (c2570 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1521 a b)) (p54 a b)) (p25 a b)) (p1790 a b)) (p1904 a b)) (p2337 a b)) (p8418 a b)) (p8420 a b)) (p8422 a b)) (p8424 a b)) (p8426 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1006 a b)) (p1008 a b)) (p1569 a b)) (p8417 a b)) rfl
theorem p8429 : (c2570 a b) * TCGen.eval a b TCGen.b = (c2575 a b) := tc_inv a b (p8428 a b)
theorem p8430 : (c1469 a b) * TCGen.eval a b TCGen.a = (c2576 a b) := rfl
theorem p8431 : (c2576 a b) * TCGen.eval a b TCGen.A = (c1469 a b) := tc_inv a b (p8430 a b)
theorem p8432 : (c2576 a b) * TCGen.eval a b TCGen.b = (c2577 a b) := rfl
theorem p8433 : (c2577 a b) * TCGen.eval a b TCGen.B = (c2576 a b) := tc_inv a b (p8432 a b)
theorem p8434 : (c2577 a b) * TCGen.eval a b TCGen.a = (c2578 a b) := rfl
theorem p8435 : (c2578 a b) * TCGen.eval a b TCGen.A = (c2577 a b) := tc_inv a b (p8434 a b)
theorem p8436 : (c2578 a b) * TCGen.eval a b TCGen.B = (c2579 a b) := rfl
theorem p8437 : (c2579 a b) * TCGen.eval a b TCGen.b = (c2578 a b) := tc_inv a b (p8436 a b)
theorem p8438 : (c2579 a b) * TCGen.eval a b TCGen.a = (c2580 a b) := rfl
theorem p8439 : (c2580 a b) * TCGen.eval a b TCGen.A = (c2579 a b) := tc_inv a b (p8438 a b)
theorem p8440 : (c2580 a b) * TCGen.eval a b TCGen.b = (c2581 a b) := rfl
theorem p8441 : (c2581 a b) * TCGen.eval a b TCGen.B = (c2580 a b) := tc_inv a b (p8440 a b)
theorem p8442 : (c2581 a b) * TCGen.eval a b TCGen.a = (c2582 a b) := rfl
theorem p8443 : (c2582 a b) * TCGen.eval a b TCGen.A = (c2581 a b) := tc_inv a b (p8442 a b)
theorem p8444 : (c2582 a b) * TCGen.eval a b TCGen.B = (c2583 a b) := rfl
theorem p8445 : (c2583 a b) * TCGen.eval a b TCGen.b = (c2582 a b) := tc_inv a b (p8444 a b)
theorem p8446 : (c2583 a b) * TCGen.eval a b TCGen.a = (c579 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1521 a b)) (p1225 a b)) (p1561 a b)) (p4447 a b)) (p8430 a b)) (p8432 a b)) (p8434 a b)) (p8436 a b)) (p8438 a b)) (p8440 a b)) (p8442 a b)) (p8444 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1006 a b)) (p1537 a b)) (p1681 a b)) rfl
theorem p8447 : (c579 a b) * TCGen.eval a b TCGen.A = (c2583 a b) := tc_inv a b (p8446 a b)
theorem p8448 : (c745 a b) * TCGen.eval a b TCGen.b = (c2584 a b) := rfl
theorem p8449 : (c2584 a b) * TCGen.eval a b TCGen.B = (c745 a b) := tc_inv a b (p8448 a b)
theorem p8450 : (c2584 a b) * TCGen.eval a b TCGen.A = (c2585 a b) := rfl
theorem p8451 : (c2585 a b) * TCGen.eval a b TCGen.a = (c2584 a b) := tc_inv a b (p8450 a b)
theorem p8452 : (c2585 a b) * TCGen.eval a b TCGen.b = (c2586 a b) := rfl
theorem p8453 : (c2586 a b) * TCGen.eval a b TCGen.B = (c2585 a b) := tc_inv a b (p8452 a b)
theorem p8454 : (c2586 a b) * TCGen.eval a b TCGen.a = (c2587 a b) := rfl
theorem p8455 : (c2587 a b) * TCGen.eval a b TCGen.A = (c2586 a b) := tc_inv a b (p8454 a b)
theorem p8456 : (c2587 a b) * TCGen.eval a b TCGen.b = (c2588 a b) := rfl
theorem p8457 : (c2588 a b) * TCGen.eval a b TCGen.B = (c2587 a b) := tc_inv a b (p8456 a b)
theorem p8458 : (c2588 a b) * TCGen.eval a b TCGen.A = (c2589 a b) := rfl
theorem p8459 : (c2589 a b) * TCGen.eval a b TCGen.a = (c2588 a b) := tc_inv a b (p8458 a b)
theorem p8460 : (c2589 a b) * TCGen.eval a b TCGen.b = (c283 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1521 a b)) (p1225 a b)) (p1354 a b)) (p2286 a b)) (p2200 a b)) (p8448 a b)) (p8450 a b)) (p8452 a b)) (p8454 a b)) (p8456 a b)) (p8458 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1547 a b)) (p1540 a b)) (p753 a b)) (p749 a b)) rfl
theorem p8461 : (c283 a b) * TCGen.eval a b TCGen.B = (c2589 a b) := tc_inv a b (p8460 a b)
theorem p8462 : (c857 a b) * TCGen.eval a b TCGen.a = (c2590 a b) := rfl
theorem p8463 : (c2590 a b) * TCGen.eval a b TCGen.A = (c857 a b) := tc_inv a b (p8462 a b)
theorem p8464 : (c2590 a b) * TCGen.eval a b TCGen.b = (c2591 a b) := rfl
theorem p8466 : (c2591 a b) * TCGen.eval a b TCGen.A = (c2592 a b) := rfl
theorem p8468 : (c2592 a b) * TCGen.eval a b TCGen.B = (c2593 a b) := rfl
theorem p8470 : (c2593 a b) * TCGen.eval a b TCGen.a = (c2594 a b) := rfl
theorem p8472 : (c2594 a b) * TCGen.eval a b TCGen.b = (c2595 a b) := rfl
theorem p8474 : (c2595 a b) * TCGen.eval a b TCGen.A = (c2448 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1521 a b)) (p1225 a b)) (p1354 a b)) (p4438 a b)) (p8462 a b)) (p8464 a b)) (p8466 a b)) (p8468 a b)) (p8470 a b)) (p8472 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1006 a b)) (p7375 a b)) (p7380 a b)) (p8049 a b)) (p8053 a b)) rfl
theorem p8476 : (c1470 a b) * TCGen.eval a b TCGen.B = (c2596 a b) := rfl
theorem p8477 : (c2596 a b) * TCGen.eval a b TCGen.b = (c1470 a b) := tc_inv a b (p8476 a b)
theorem p8478 : (c2596 a b) * TCGen.eval a b TCGen.a = (c2597 a b) := rfl
theorem p8479 : (c2597 a b) * TCGen.eval a b TCGen.A = (c2596 a b) := tc_inv a b (p8478 a b)
theorem p8480 : (c2597 a b) * TCGen.eval a b TCGen.B = (c2598 a b) := rfl
theorem p8481 : (c2598 a b) * TCGen.eval a b TCGen.b = (c2597 a b) := tc_inv a b (p8480 a b)
theorem p8482 : (c2598 a b) * TCGen.eval a b TCGen.B = (c526 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1521 a b)) (p53 a b)) (p1197 a b)) (p4419 a b)) (p1561 a b)) (p4447 a b)) (p4449 a b)) (p8476 a b)) (p8478 a b)) (p8480 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c48 a b)) (p1006 a b)) (p1008 a b)) (p1583 a b)) (p142 a b)) (p1552 a b)) rfl
theorem p8483 : (c526 a b) * TCGen.eval a b TCGen.b = (c2598 a b) := tc_inv a b (p8482 a b)
theorem p8484 : (c112 a b) * TCGen.eval a b TCGen.B = (c2599 a b) := rfl
theorem p8485 : (c2599 a b) * TCGen.eval a b TCGen.b = (c112 a b) := tc_inv a b (p8484 a b)
theorem p8487 : (c61 a b) * TCGen.eval a b TCGen.a = (c49 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p147 a b)) (p149 a b)) (p151 a b)) (path_nil a b (c49 a b)) rfl
theorem p8488 : (c61 a b) = (c187 a b) := tc_col_i a b (p8487 a b) (p484 a b) rfl
theorem p8489 : (c187 a b) = (c61 a b) := tc_sym (p8488 a b)
theorem p8490 : (c61 a b) = (c187 a b) := tc_sym (p8489 a b)
theorem p8491 : (c61 a b) * TCGen.eval a b TCGen.a = (c49 a b) := tc_cong a b (p8490 a b) (p485 a b) rfl
theorem p8492 : (c49 a b) * TCGen.eval a b TCGen.A = (c61 a b) := tc_inv a b (p8491 a b)
theorem p8493 : (c61 a b) = (c187 a b) := tc_sym (p8489 a b)
theorem p8494 : (c60 a b) = (c273 a b) := tc_col a b (p8493 a b) (p152 a b) (p717 a b)
theorem p8495 : (c273 a b) = (c60 a b) := tc_sym (p8494 a b)
theorem p8496 : (c61 a b) = (c187 a b) := tc_sym (p8489 a b)
theorem p8497 : (c61 a b) * TCGen.eval a b TCGen.b = (c399 a b) := tc_cong a b (p8496 a b) (p1029 a b) rfl
theorem p8498 : (c399 a b) * TCGen.eval a b TCGen.B = (c61 a b) := tc_inv a b (p8497 a b)
theorem p8499 : (c61 a b) = (c187 a b) := tc_sym (p8489 a b)
theorem p8500 : (c62 a b) = (c271 a b) := tc_col a b (p8499 a b) (p153 a b) (p720 a b)
theorem p8501 : (c271 a b) = (c62 a b) := tc_sym (p8500 a b)
theorem p8502 : (c60 a b) = (c273 a b) := tc_sym (p8495 a b)
theorem p8503 : (c59 a b) = (c348 a b) := tc_col a b (p8502 a b) (p150 a b) (p910 a b)
theorem p8504 : (c348 a b) = (c59 a b) := tc_sym (p8503 a b)
theorem p8505 : (c60 a b) = (c273 a b) := tc_sym (p8495 a b)
theorem p8506 : (c146 a b) = (c331 a b) := tc_col a b (p8505 a b) (p365 a b) (p868 a b)
theorem p8507 : (c331 a b) = (c146 a b) := tc_sym (p8506 a b)
theorem p8508 : (c62 a b) = (c271 a b) := tc_sym (p8501 a b)
theorem p8509 : (c63 a b) = (c400 a b) := tc_col a b (p8508 a b) (p155 a b) (p1030 a b)
theorem p8510 : (c400 a b) = (c63 a b) := tc_sym (p8509 a b)
theorem p8511 : (c62 a b) = (c271 a b) := tc_sym (p8501 a b)
theorem p8512 : (c62 a b) * TCGen.eval a b TCGen.A = (c65 a b) := tc_cong a b (p8511 a b) (p1080 a b) rfl
theorem p8513 : (c65 a b) * TCGen.eval a b TCGen.a = (c62 a b) := tc_inv a b (p8512 a b)
theorem p8514 : (c62 a b) = (c271 a b) := tc_sym (p8501 a b)
theorem p8515 : (c62 a b) * TCGen.eval a b TCGen.B = (c398 a b) := tc_cong a b (p8514 a b) (p1131 a b) rfl
theorem p8516 : (c398 a b) * TCGen.eval a b TCGen.b = (c62 a b) := tc_inv a b (p8515 a b)
theorem p8517 : (c59 a b) = (c348 a b) := tc_sym (p8504 a b)
theorem p8518 : (c188 a b) = (c347 a b) := tc_col a b (p8517 a b) (p486 a b) (p908 a b)
theorem p8519 : (c347 a b) = (c188 a b) := tc_sym (p8518 a b)
theorem p8520 : (c146 a b) = (c331 a b) := tc_sym (p8507 a b)
theorem p8521 : (c147 a b) = (c1959 a b) := tc_col a b (p8520 a b) (p367 a b) (p6098 a b)
theorem p8522 : (c1959 a b) = (c147 a b) := tc_sym (p8521 a b)
theorem p8523 : (c146 a b) = (c331 a b) := tc_sym (p8507 a b)
theorem p8524 : (c146 a b) * TCGen.eval a b TCGen.A = (c330 a b) := tc_cong a b (p8523 a b) (p866 a b) rfl
theorem p8525 : (c330 a b) * TCGen.eval a b TCGen.a = (c146 a b) := tc_inv a b (p8524 a b)
theorem p8526 : (c63 a b) = (c400 a b) := tc_sym (p8510 a b)
theorem p8527 : (c64 a b) = (c1941 a b) := tc_col a b (p8526 a b) (p157 a b) (p6050 a b)
theorem p8528 : (c1941 a b) = (c64 a b) := tc_sym (p8527 a b)
theorem p8529 : (c63 a b) = (c400 a b) := tc_sym (p8510 a b)
theorem p8530 : (c2485 a b) = (c1156 a b) := tc_col a b (p8529 a b) (p8146 a b) (p3409 a b)
theorem p8531 : (c1156 a b) = (c2485 a b) := tc_sym (p8530 a b)
theorem p8532 : (c2485 a b) = (c1156 a b) := tc_sym (p8531 a b)
theorem p8533 : (c63 a b) = (c400 a b) := tc_sym (p8510 a b)
theorem p8534 : (c63 a b) * TCGen.eval a b TCGen.B = (c1247 a b) := tc_cong a b (p8533 a b) (p3731 a b) rfl
theorem p8535 : (c1247 a b) * TCGen.eval a b TCGen.b = (c63 a b) := tc_inv a b (p8534 a b)
theorem p8536 : (c188 a b) = (c347 a b) := tc_sym (p8519 a b)
theorem p8537 : (c189 a b) = (c346 a b) := tc_col a b (p8536 a b) (p488 a b) (p906 a b)
theorem p8538 : (c346 a b) = (c189 a b) := tc_sym (p8537 a b)
theorem p8539 : (c147 a b) = (c1959 a b) := tc_sym (p8522 a b)
theorem p8540 : (c693 a b) = (c1960 a b) := tc_col a b (p8539 a b) (p2076 a b) (p6100 a b)
theorem p8541 : (c1960 a b) = (c693 a b) := tc_sym (p8540 a b)
theorem p8542 : (c64 a b) = (c1941 a b) := tc_sym (p8528 a b)
theorem p8543 : (c439 a b) = (c1942 a b) := tc_col a b (p8542 a b) (p1207 a b) (p6052 a b)
theorem p8544 : (c1942 a b) = (c439 a b) := tc_sym (p8543 a b)
theorem p8545 : (c1156 a b) = (c2485 a b) := tc_sym (p8532 a b)
theorem p8546 : (c1156 a b) * TCGen.eval a b TCGen.A = (c2484 a b) := tc_cong a b (p8545 a b) (p8144 a b) rfl
theorem p8547 : (c2484 a b) * TCGen.eval a b TCGen.a = (c1156 a b) := tc_inv a b (p8546 a b)
theorem p8548 : (c1156 a b) = (c2485 a b) := tc_sym (p8532 a b)
theorem p8549 : (c1156 a b) * TCGen.eval a b TCGen.B = (c63 a b) := tc_cong a b (p8548 a b) (p8145 a b) rfl
theorem p8550 : (c63 a b) * TCGen.eval a b TCGen.b = (c1156 a b) := tc_inv a b (p8549 a b)
theorem p8551 : (c189 a b) = (c346 a b) := tc_sym (p8538 a b)
theorem p8552 : (c189 a b) * TCGen.eval a b TCGen.A = (c210 a b) := tc_cong a b (p8551 a b) (p3540 a b) rfl
theorem p8553 : (c210 a b) * TCGen.eval a b TCGen.a = (c189 a b) := tc_inv a b (p8552 a b)
theorem p8554 : (c189 a b) = (c346 a b) := tc_sym (p8538 a b)
theorem p8555 : (c189 a b) * TCGen.eval a b TCGen.b = (c1261 a b) := tc_cong a b (p8554 a b) (p3764 a b) rfl
theorem p8556 : (c1261 a b) * TCGen.eval a b TCGen.B = (c189 a b) := tc_inv a b (p8555 a b)
theorem p8557 : (c693 a b) = (c1960 a b) := tc_sym (p8541 a b)
theorem p8558 : (c710 a b) = (c1961 a b) := tc_col a b (p8557 a b) (p2113 a b) (p6102 a b)
theorem p8559 : (c1961 a b) = (c710 a b) := tc_sym (p8558 a b)
theorem p8560 : (c439 a b) = (c1942 a b) := tc_sym (p8544 a b)
theorem p8561 : (c456 a b) = (c1943 a b) := tc_col a b (p8560 a b) (p1244 a b) (p6054 a b)
theorem p8562 : (c1943 a b) = (c456 a b) := tc_sym (p8561 a b)
theorem p8563 : (c710 a b) = (c1961 a b) := tc_sym (p8559 a b)
theorem p8564 : (c710 a b) * TCGen.eval a b TCGen.a = (c692 a b) := tc_cong a b (p8563 a b) (p6833 a b) rfl
theorem p8565 : (c692 a b) * TCGen.eval a b TCGen.A = (c710 a b) := tc_inv a b (p8564 a b)
theorem p8566 : (c456 a b) = (c1943 a b) := tc_sym (p8562 a b)
theorem p8567 : (c456 a b) * TCGen.eval a b TCGen.a = (c1944 a b) := tc_cong a b (p8566 a b) (p6056 a b) rfl
theorem p8568 : (c1944 a b) * TCGen.eval a b TCGen.A = (c456 a b) := tc_inv a b (p8567 a b)
theorem p8569 : (c314 a b) * TCGen.eval a b TCGen.a = (c2600 a b) := rfl
theorem p8570 : (c2600 a b) * TCGen.eval a b TCGen.A = (c314 a b) := tc_inv a b (p8569 a b)
theorem p8571 : (c2600 a b) * TCGen.eval a b TCGen.b = (c2601 a b) := rfl
theorem p8572 : (c2601 a b) * TCGen.eval a b TCGen.B = (c2600 a b) := tc_inv a b (p8571 a b)
theorem p8573 : (c2601 a b) * TCGen.eval a b TCGen.a = (c338 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p147 a b)) (p822 a b)) (p8569 a b)) (p8571 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p647 a b)) (p637 a b)) (p886 a b)) rfl
theorem p8574 : (c338 a b) * TCGen.eval a b TCGen.A = (c2601 a b) := tc_inv a b (p8573 a b)
theorem p8575 : (c1375 a b) * TCGen.eval a b TCGen.a = (c2602 a b) := rfl
theorem p8576 : (c2602 a b) * TCGen.eval a b TCGen.A = (c1375 a b) := tc_inv a b (p8575 a b)
theorem p8577 : (c2602 a b) * TCGen.eval a b TCGen.a = (c2603 a b) := rfl
theorem p8578 : (c2603 a b) * TCGen.eval a b TCGen.A = (c2602 a b) := tc_inv a b (p8577 a b)
theorem p8579 : (c2603 a b) * TCGen.eval a b TCGen.b = (c2604 a b) := rfl
theorem p8580 : (c2604 a b) * TCGen.eval a b TCGen.B = (c2603 a b) := tc_inv a b (p8579 a b)
theorem p8581 : (c2604 a b) * TCGen.eval a b TCGen.a = (c2605 a b) := rfl
theorem p8582 : (c2605 a b) * TCGen.eval a b TCGen.A = (c2604 a b) := tc_inv a b (p8581 a b)
theorem p8583 : (c2605 a b) * TCGen.eval a b TCGen.a = (c361 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p147 a b)) (p149 a b)) (p4119 a b)) (p8575 a b)) (p8577 a b)) (p8579 a b)) (p8581 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p647 a b)) (p637 a b)) (p943 a b)) (p941 a b)) rfl
theorem p8584 : (c361 a b) * TCGen.eval a b TCGen.A = (c2605 a b) := tc_inv a b (p8583 a b)
theorem p8585 : (c315 a b) * TCGen.eval a b TCGen.A = (c2606 a b) := rfl
theorem p8586 : (c2606 a b) * TCGen.eval a b TCGen.a = (c315 a b) := tc_inv a b (p8585 a b)
theorem p8588 : (c1382 a b) * TCGen.eval a b TCGen.b = (c1500 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p147 a b)) (p822 a b)) (p824 a b)) (p4133 a b)) (p4135 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p647 a b)) (p465 a b)) (p442 a b)) (p802 a b)) (p1017 a b)) (p4521 a b)) rfl
theorem p8589 : (c1382 a b) = (c1501 a b) := tc_col_i a b (p8588 a b) (p4523 a b) rfl
theorem p8590 : (c1501 a b) = (c1382 a b) := tc_sym (p8589 a b)
theorem p8591 : (c1382 a b) = (c1501 a b) := tc_sym (p8590 a b)
theorem p8592 : (c1382 a b) * TCGen.eval a b TCGen.a = (c1502 a b) := tc_cong a b (p8591 a b) (p4525 a b) rfl
theorem p8593 : (c1502 a b) * TCGen.eval a b TCGen.A = (c1382 a b) := tc_inv a b (p8592 a b)
theorem p8594 : (c1382 a b) = (c1501 a b) := tc_sym (p8590 a b)
theorem p8595 : (c1382 a b) * TCGen.eval a b TCGen.b = (c1500 a b) := tc_cong a b (p8594 a b) (p4524 a b) rfl
theorem p8596 : (c1500 a b) * TCGen.eval a b TCGen.B = (c1382 a b) := tc_inv a b (p8595 a b)
theorem p8597 : (c1381 a b) * TCGen.eval a b TCGen.B = (c2607 a b) := rfl
theorem p8598 : (c2607 a b) * TCGen.eval a b TCGen.b = (c1381 a b) := tc_inv a b (p8597 a b)
theorem p8599 : (c2607 a b) * TCGen.eval a b TCGen.B = (c1500 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p147 a b)) (p486 a b)) (p4022 a b)) (p4133 a b)) (p8597 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p124 a b)) (p126 a b)) (p442 a b)) (p752 a b)) (p1590 a b)) (p4521 a b)) rfl
theorem p8600 : (c1500 a b) * TCGen.eval a b TCGen.b = (c2607 a b) := tc_inv a b (p8599 a b)
theorem p8601 : (c1629 a b) * TCGen.eval a b TCGen.a = (c2608 a b) := rfl
theorem p8602 : (c2608 a b) * TCGen.eval a b TCGen.A = (c1629 a b) := tc_inv a b (p8601 a b)
theorem p8603 : (c2608 a b) * TCGen.eval a b TCGen.a = (c2609 a b) := rfl
theorem p8604 : (c2609 a b) * TCGen.eval a b TCGen.A = (c2608 a b) := tc_inv a b (p8603 a b)
theorem p8605 : (c2609 a b) * TCGen.eval a b TCGen.b = (c2610 a b) := rfl
theorem p8607 : (c2610 a b) * TCGen.eval a b TCGen.a = (c2611 a b) := rfl
theorem p8608 : (c2611 a b) * TCGen.eval a b TCGen.A = (c2610 a b) := tc_inv a b (p8607 a b)
theorem p8609 : (c2611 a b) * TCGen.eval a b TCGen.a = (c2612 a b) := rfl
theorem p8610 : (c2612 a b) * TCGen.eval a b TCGen.A = (c2611 a b) := tc_inv a b (p8609 a b)
theorem p8611 : (c2612 a b) * TCGen.eval a b TCGen.a = (c2613 a b) := rfl
theorem p8612 : (c2613 a b) * TCGen.eval a b TCGen.A = (c2612 a b) := tc_inv a b (p8611 a b)
theorem p8613 : (c2613 a b) * TCGen.eval a b TCGen.b = (c2614 a b) := rfl
theorem p8614 : (c2614 a b) * TCGen.eval a b TCGen.B = (c2613 a b) := tc_inv a b (p8613 a b)
theorem p8615 : (c2614 a b) * TCGen.eval a b TCGen.a = (c362 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p147 a b)) (p149 a b)) (p151 a b)) (p8497 a b)) (p5043 a b)) (p8601 a b)) (p8603 a b)) (p8605 a b)) (p8607 a b)) (p8609 a b)) (p8611 a b)) (p8613 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p647 a b)) (p637 a b)) (p943 a b)) rfl
theorem p8616 : (c362 a b) * TCGen.eval a b TCGen.A = (c2614 a b) := tc_inv a b (p8615 a b)
theorem p8617 : (c2602 a b) * TCGen.eval a b TCGen.b = (c2615 a b) := rfl
theorem p8618 : (c2615 a b) * TCGen.eval a b TCGen.B = (c2602 a b) := tc_inv a b (p8617 a b)
theorem p8619 : (c2615 a b) * TCGen.eval a b TCGen.A = (c2616 a b) := rfl
theorem p8620 : (c2616 a b) * TCGen.eval a b TCGen.a = (c2615 a b) := tc_inv a b (p8619 a b)
theorem p8621 : (c2615 a b) * TCGen.eval a b TCGen.a = (c381 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p147 a b)) (p149 a b)) (p4119 a b)) (p4121 a b)) (p4122 a b)) (p8575 a b)) (p8617 a b)) (p8619 a b)) (p8620 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p147 a b)) (p486 a b)) (p488 a b)) (p8552 a b)) (p8553 a b)) (p987 a b)) rfl
theorem p8622 : (c381 a b) * TCGen.eval a b TCGen.A = (c2615 a b) := tc_inv a b (p8621 a b)
theorem p8623 : (c1375 a b) * TCGen.eval a b TCGen.b = (c2617 a b) := rfl
theorem p8624 : (c2617 a b) * TCGen.eval a b TCGen.B = (c1375 a b) := tc_inv a b (p8623 a b)
theorem p8625 : (c2617 a b) * TCGen.eval a b TCGen.a = (c2618 a b) := rfl
theorem p8626 : (c2618 a b) * TCGen.eval a b TCGen.A = (c2617 a b) := tc_inv a b (p8625 a b)
theorem p8627 : (c2618 a b) * TCGen.eval a b TCGen.a = (c2619 a b) := rfl
theorem p8628 : (c2619 a b) * TCGen.eval a b TCGen.A = (c2618 a b) := tc_inv a b (p8627 a b)
theorem p8629 : (c2619 a b) * TCGen.eval a b TCGen.b = (c2620 a b) := rfl
theorem p8630 : (c2620 a b) * TCGen.eval a b TCGen.B = (c2619 a b) := tc_inv a b (p8629 a b)
theorem p8631 : (c2620 a b) * TCGen.eval a b TCGen.b = (c2621 a b) := rfl
theorem p8632 : (c2621 a b) * TCGen.eval a b TCGen.B = (c2620 a b) := tc_inv a b (p8631 a b)
theorem p8633 : (c2621 a b) * TCGen.eval a b TCGen.a = (c2622 a b) := rfl
theorem p8634 : (c2622 a b) * TCGen.eval a b TCGen.A = (c2621 a b) := tc_inv a b (p8633 a b)
theorem p8635 : (c2622 a b) * TCGen.eval a b TCGen.a = (c2623 a b) := rfl
theorem p8636 : (c2623 a b) * TCGen.eval a b TCGen.A = (c2622 a b) := tc_inv a b (p8635 a b)
theorem p8637 : (c2623 a b) * TCGen.eval a b TCGen.b = (c2589 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p147 a b)) (p149 a b)) (p4119 a b)) (p8623 a b)) (p8625 a b)) (p8627 a b)) (p8629 a b)) (p8631 a b)) (p8633 a b)) (p8635 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p647 a b)) (p465 a b)) (p442 a b)) (p749 a b)) (p8461 a b)) rfl
theorem p8638 : (c2589 a b) * TCGen.eval a b TCGen.B = (c2623 a b) := tc_inv a b (p8637 a b)
theorem p8639 : (c718 a b) * TCGen.eval a b TCGen.A = (c2624 a b) := rfl
theorem p8640 : (c2624 a b) * TCGen.eval a b TCGen.a = (c718 a b) := tc_inv a b (p8639 a b)
theorem p8641 : (c719 a b) * TCGen.eval a b TCGen.B = (c2625 a b) := rfl
theorem p8642 : (c2625 a b) * TCGen.eval a b TCGen.b = (c719 a b) := tc_inv a b (p8641 a b)
theorem p8643 : (c2625 a b) * TCGen.eval a b TCGen.A = (c2626 a b) := rfl
theorem p8644 : (c2626 a b) * TCGen.eval a b TCGen.a = (c2625 a b) := tc_inv a b (p8643 a b)
theorem p8645 : (c2626 a b) * TCGen.eval a b TCGen.a = (c894 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p147 a b)) (p149 a b)) (p365 a b)) (p8524 a b)) (p8525 a b)) (p367 a b)) (p2131 a b)) (p8639 a b)) (p8640 a b)) (p2133 a b)) (p8641 a b)) (p8643 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p147 a b)) (p822 a b)) (p2605 a b)) rfl
theorem p8646 : (c2625 a b) = (c894 a b) := tc_col a b rfl (p8644 a b) (p8645 a b)
theorem p8647 : (c894 a b) = (c2625 a b) := tc_sym (p8646 a b)
theorem p8648 : (c2625 a b) = (c894 a b) := tc_sym (p8647 a b)
theorem p8649 : (c894 a b) = (c2625 a b) := tc_sym (p8648 a b)
theorem p8650 : (c894 a b) * TCGen.eval a b TCGen.A = (c2626 a b) := tc_cong a b (p8649 a b) (p8643 a b) rfl
theorem p8651 : (c2626 a b) * TCGen.eval a b TCGen.a = (c894 a b) := tc_inv a b (p8650 a b)
theorem p8652 : (c894 a b) = (c2625 a b) := tc_sym (p8648 a b)
theorem p8653 : (c894 a b) * TCGen.eval a b TCGen.b = (c719 a b) := tc_cong a b (p8652 a b) (p8642 a b) rfl
theorem p8654 : (c719 a b) * TCGen.eval a b TCGen.B = (c894 a b) := tc_inv a b (p8653 a b)
theorem p8655 : (c146 a b) * TCGen.eval a b TCGen.B = (c2627 a b) := rfl
theorem p8656 : (c2627 a b) * TCGen.eval a b TCGen.b = (c146 a b) := tc_inv a b (p8655 a b)
theorem p8657 : (c2627 a b) * TCGen.eval a b TCGen.a = (c2628 a b) := rfl
theorem p8659 : (c2628 a b) * TCGen.eval a b TCGen.a = (c2629 a b) := rfl
theorem p8661 : (c2629 a b) * TCGen.eval a b TCGen.B = (c2630 a b) := rfl
theorem p8663 : (c2630 a b) * TCGen.eval a b TCGen.B = (c2631 a b) := rfl
theorem p8664 : (c2631 a b) * TCGen.eval a b TCGen.b = (c2630 a b) := tc_inv a b (p8663 a b)
theorem p8665 : (c2631 a b) * TCGen.eval a b TCGen.a = (c2632 a b) := rfl
theorem p8666 : (c2632 a b) * TCGen.eval a b TCGen.A = (c2631 a b) := tc_inv a b (p8665 a b)
theorem p8667 : (c2632 a b) * TCGen.eval a b TCGen.a = (c2633 a b) := rfl
theorem p8668 : (c2633 a b) * TCGen.eval a b TCGen.A = (c2632 a b) := tc_inv a b (p8667 a b)
theorem p8669 : (c2633 a b) * TCGen.eval a b TCGen.B = (c334 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p147 a b)) (p149 a b)) (p365 a b)) (p8655 a b)) (p8657 a b)) (p8659 a b)) (p8661 a b)) (p8663 a b)) (p8665 a b)) (p8667 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p124 a b)) (p126 a b)) (p442 a b)) (p749 a b)) (p876 a b)) rfl
theorem p8670 : (c334 a b) * TCGen.eval a b TCGen.b = (c2633 a b) := tc_inv a b (p8669 a b)
theorem p8671 : (c2600 a b) * TCGen.eval a b TCGen.B = (c2634 a b) := rfl
theorem p8672 : (c2634 a b) * TCGen.eval a b TCGen.b = (c2600 a b) := tc_inv a b (p8671 a b)
theorem p8673 : (c2634 a b) * TCGen.eval a b TCGen.a = (c2635 a b) := rfl
theorem p8674 : (c2635 a b) * TCGen.eval a b TCGen.A = (c2634 a b) := tc_inv a b (p8673 a b)
theorem p8675 : (c2635 a b) * TCGen.eval a b TCGen.b = (c2636 a b) := rfl
theorem p8676 : (c2636 a b) * TCGen.eval a b TCGen.B = (c2635 a b) := tc_inv a b (p8675 a b)
theorem p8677 : (c2636 a b) * TCGen.eval a b TCGen.a = (c2637 a b) := rfl
theorem p8678 : (c2637 a b) * TCGen.eval a b TCGen.A = (c2636 a b) := tc_inv a b (p8677 a b)
theorem p8679 : (c2637 a b) * TCGen.eval a b TCGen.B = (c2638 a b) := rfl
theorem p8680 : (c2638 a b) * TCGen.eval a b TCGen.b = (c2637 a b) := tc_inv a b (p8679 a b)
theorem p8681 : (c2638 a b) * TCGen.eval a b TCGen.a = (c1743 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p147 a b)) (p822 a b)) (p8569 a b)) (p8671 a b)) (p8673 a b)) (p8675 a b)) (p8677 a b)) (p8679 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p124 a b)) (p5 a b)) (p56 a b)) (p207 a b)) (p845 a b)) (p5134 a b)) (p5406 a b)) rfl
theorem p8682 : (c1743 a b) * TCGen.eval a b TCGen.A = (c2638 a b) := tc_inv a b (p8681 a b)
theorem p8683 : (c719 a b) * TCGen.eval a b TCGen.a = (c2639 a b) := rfl
theorem p8684 : (c2639 a b) * TCGen.eval a b TCGen.A = (c719 a b) := tc_inv a b (p8683 a b)
theorem p8685 : (c2639 a b) * TCGen.eval a b TCGen.b = (c2640 a b) := rfl
theorem p8687 : (c2640 a b) * TCGen.eval a b TCGen.A = (c2641 a b) := rfl
theorem p8688 : (c2641 a b) * TCGen.eval a b TCGen.a = (c2640 a b) := tc_inv a b (p8687 a b)
theorem p8689 : (c2641 a b) * TCGen.eval a b TCGen.b = (c2642 a b) := rfl
theorem p8690 : (c2642 a b) * TCGen.eval a b TCGen.B = (c2641 a b) := tc_inv a b (p8689 a b)
theorem p8691 : (c2642 a b) * TCGen.eval a b TCGen.a = (c2643 a b) := rfl
theorem p8692 : (c2643 a b) * TCGen.eval a b TCGen.A = (c2642 a b) := tc_inv a b (p8691 a b)
theorem p8693 : (c2643 a b) * TCGen.eval a b TCGen.b = (c2644 a b) := rfl
theorem p8694 : (c2644 a b) * TCGen.eval a b TCGen.B = (c2643 a b) := tc_inv a b (p8693 a b)
theorem p8695 : (c2644 a b) * TCGen.eval a b TCGen.A = (c2645 a b) := rfl
theorem p8696 : (c2645 a b) * TCGen.eval a b TCGen.a = (c2644 a b) := tc_inv a b (p8695 a b)
theorem p8697 : (c2645 a b) * TCGen.eval a b TCGen.b = (c2646 a b) := rfl
theorem p8698 : (c2646 a b) * TCGen.eval a b TCGen.B = (c2645 a b) := tc_inv a b (p8697 a b)
theorem p8699 : (c2646 a b) * TCGen.eval a b TCGen.a = (c253 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p147 a b)) (p822 a b)) (p2605 a b)) (p8653 a b)) (p8683 a b)) (p8685 a b)) (p8687 a b)) (p8689 a b)) (p8691 a b)) (p8693 a b)) (p8695 a b)) (p8697 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p647 a b)) (p466 a b)) (p664 a b)) rfl
theorem p8700 : (c253 a b) * TCGen.eval a b TCGen.A = (c2646 a b) := tc_inv a b (p8699 a b)
theorem p8701 : (c2634 a b) * TCGen.eval a b TCGen.B = (c2647 a b) := rfl
theorem p8702 : (c2647 a b) * TCGen.eval a b TCGen.b = (c2634 a b) := tc_inv a b (p8701 a b)
theorem p8703 : (c2647 a b) * TCGen.eval a b TCGen.B = (c2601 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p147 a b)) (p486 a b)) (p4022 a b)) (p825 a b)) (p8569 a b)) (p8671 a b)) (p8701 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c49 a b)) (p124 a b)) (p126 a b)) (p464 a b)) (p637 a b)) (p896 a b)) (p1368 a b)) (p883 a b)) (p8574 a b)) rfl
theorem p8704 : (c2601 a b) * TCGen.eval a b TCGen.b = (c2647 a b) := tc_inv a b (p8703 a b)
theorem p8705 : (c2600 a b) * TCGen.eval a b TCGen.a = (c2648 a b) := rfl
theorem p8706 : (c2648 a b) * TCGen.eval a b TCGen.A = (c2600 a b) := tc_inv a b (p8705 a b)
theorem p8707 : (c338 a b) * TCGen.eval a b TCGen.a = (c2649 a b) := rfl
theorem p8708 : (c2649 a b) * TCGen.eval a b TCGen.A = (c338 a b) := tc_inv a b (p8707 a b)
theorem p8710 : (c53 a b) * TCGen.eval a b TCGen.a = (c50 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p129 a b)) (p131 a b)) (p133 a b)) (path_nil a b (c50 a b)) rfl
theorem p8711 : (c53 a b) = (c172 a b) := tc_col_i a b (p8710 a b) (p442 a b) rfl
theorem p8712 : (c172 a b) = (c53 a b) := tc_sym (p8711 a b)
theorem p8713 : (c53 a b) = (c172 a b) := tc_sym (p8712 a b)
theorem p8714 : (c53 a b) * TCGen.eval a b TCGen.a = (c50 a b) := tc_cong a b (p8713 a b) (p443 a b) rfl
theorem p8715 : (c50 a b) * TCGen.eval a b TCGen.A = (c53 a b) := tc_inv a b (p8714 a b)
theorem p8716 : (c53 a b) = (c172 a b) := tc_sym (p8712 a b)
theorem p8717 : (c52 a b) = (c283 a b) := tc_col a b (p8716 a b) (p134 a b) (p749 a b)
theorem p8718 : (c283 a b) = (c52 a b) := tc_sym (p8717 a b)
theorem p8719 : (c53 a b) = (c172 a b) := tc_sym (p8712 a b)
theorem p8720 : (c54 a b) = (c281 a b) := tc_col a b (p8719 a b) (p135 a b) (p752 a b)
theorem p8721 : (c281 a b) = (c54 a b) := tc_sym (p8720 a b)
theorem p8722 : (c53 a b) = (c172 a b) := tc_sym (p8712 a b)
theorem p8723 : (c53 a b) * TCGen.eval a b TCGen.B = (c305 a b) := tc_cong a b (p8722 a b) (p802 a b) rfl
theorem p8724 : (c305 a b) * TCGen.eval a b TCGen.b = (c53 a b) := tc_inv a b (p8723 a b)
theorem p8725 : (c52 a b) = (c283 a b) := tc_sym (p8718 a b)
theorem p8726 : (c51 a b) = (c354 a b) := tc_col a b (p8725 a b) (p132 a b) (p924 a b)
theorem p8727 : (c354 a b) = (c51 a b) := tc_sym (p8726 a b)
theorem p8728 : (c52 a b) = (c283 a b) := tc_sym (p8718 a b)
theorem p8729 : (c143 a b) = (c334 a b) := tc_col a b (p8728 a b) (p357 a b) (p876 a b)
theorem p8730 : (c334 a b) = (c143 a b) := tc_sym (p8729 a b)
theorem p8731 : (c52 a b) = (c283 a b) := tc_sym (p8718 a b)
theorem p8732 : (c52 a b) * TCGen.eval a b TCGen.B = (c2589 a b) := tc_cong a b (p8731 a b) (p8461 a b) rfl
theorem p8733 : (c2589 a b) * TCGen.eval a b TCGen.b = (c52 a b) := tc_inv a b (p8732 a b)
theorem p8734 : (c54 a b) = (c281 a b) := tc_sym (p8721 a b)
theorem p8735 : (c55 a b) = (c298 a b) := tc_col a b (p8734 a b) (p137 a b) (p786 a b)
theorem p8736 : (c298 a b) = (c55 a b) := tc_sym (p8735 a b)
theorem p8737 : (c54 a b) = (c281 a b) := tc_sym (p8721 a b)
theorem p8738 : (c54 a b) * TCGen.eval a b TCGen.A = (c57 a b) := tc_cong a b (p8737 a b) (p1541 a b) rfl
theorem p8739 : (c57 a b) * TCGen.eval a b TCGen.a = (c54 a b) := tc_inv a b (p8738 a b)
theorem p8740 : (c54 a b) = (c281 a b) := tc_sym (p8721 a b)
theorem p8741 : (c54 a b) * TCGen.eval a b TCGen.b = (c394 a b) := tc_cong a b (p8740 a b) (p1590 a b) rfl
theorem p8742 : (c394 a b) * TCGen.eval a b TCGen.B = (c54 a b) := tc_inv a b (p8741 a b)
theorem p8743 : (c51 a b) = (c354 a b) := tc_sym (p8727 a b)
theorem p8744 : (c173 a b) = (c353 a b) := tc_col a b (p8743 a b) (p444 a b) (p922 a b)
theorem p8745 : (c353 a b) = (c173 a b) := tc_sym (p8744 a b)
theorem p8746 : (c143 a b) = (c334 a b) := tc_sym (p8730 a b)
theorem p8747 : (c144 a b) = (c2076 a b) := tc_col a b (p8746 a b) (p359 a b) (p6548 a b)
theorem p8748 : (c2076 a b) = (c144 a b) := tc_sym (p8747 a b)
theorem p8749 : (c143 a b) = (c334 a b) := tc_sym (p8730 a b)
theorem p8750 : (c143 a b) * TCGen.eval a b TCGen.A = (c333 a b) := tc_cong a b (p8749 a b) (p874 a b) rfl
theorem p8751 : (c333 a b) * TCGen.eval a b TCGen.a = (c143 a b) := tc_inv a b (p8750 a b)
theorem p8752 : (c143 a b) = (c334 a b) := tc_sym (p8730 a b)
theorem p8753 : (c143 a b) * TCGen.eval a b TCGen.b = (c2633 a b) := tc_cong a b (p8752 a b) (p8670 a b) rfl
theorem p8754 : (c2633 a b) * TCGen.eval a b TCGen.B = (c143 a b) := tc_inv a b (p8753 a b)
theorem p8755 : (c55 a b) = (c298 a b) := tc_sym (p8736 a b)
theorem p8756 : (c56 a b) = (c1559 a b) := tc_col a b (p8755 a b) (p139 a b) (p4757 a b)
theorem p8757 : (c1559 a b) = (c56 a b) := tc_sym (p8756 a b)
theorem p8758 : (c55 a b) = (c298 a b) := tc_sym (p8736 a b)
theorem p8759 : (c55 a b) * TCGen.eval a b TCGen.b = (c299 a b) := tc_cong a b (p8758 a b) (p788 a b) rfl
theorem p8760 : (c299 a b) * TCGen.eval a b TCGen.B = (c55 a b) := tc_inv a b (p8759 a b)
theorem p8761 : (c55 a b) = (c298 a b) := tc_sym (p8736 a b)
theorem p8762 : (c2561 a b) = (c864 a b) := tc_col a b (p8761 a b) (p8393 a b) (p2530 a b)
theorem p8763 : (c864 a b) = (c2561 a b) := tc_sym (p8762 a b)
theorem p8764 : (c2561 a b) = (c864 a b) := tc_sym (p8763 a b)
theorem p8765 : (c173 a b) = (c353 a b) := tc_sym (p8745 a b)
theorem p8766 : (c174 a b) = (c352 a b) := tc_col a b (p8765 a b) (p446 a b) (p920 a b)
theorem p8767 : (c352 a b) = (c174 a b) := tc_sym (p8766 a b)
theorem p8768 : (c144 a b) = (c2076 a b) := tc_sym (p8748 a b)
theorem p8769 : (c973 a b) = (c2077 a b) := tc_col a b (p8768 a b) (p2920 a b) (p6550 a b)
theorem p8770 : (c2077 a b) = (c973 a b) := tc_sym (p8769 a b)
theorem p8771 : (c56 a b) = (c1559 a b) := tc_sym (p8757 a b)
theorem p8772 : (c112 a b) = (c1560 a b) := tc_col a b (p8771 a b) (p1555 a b) (p4759 a b)
theorem p8773 : (c1560 a b) = (c112 a b) := tc_sym (p8772 a b)
theorem p8774 : (c864 a b) = (c2561 a b) := tc_sym (p8764 a b)
theorem p8775 : (c864 a b) * TCGen.eval a b TCGen.A = (c2560 a b) := tc_cong a b (p8774 a b) (p8391 a b) rfl
theorem p8776 : (c2560 a b) * TCGen.eval a b TCGen.a = (c864 a b) := tc_inv a b (p8775 a b)
theorem p8777 : (c864 a b) = (c2561 a b) := tc_sym (p8764 a b)
theorem p8778 : (c864 a b) * TCGen.eval a b TCGen.b = (c55 a b) := tc_cong a b (p8777 a b) (p8392 a b) rfl
theorem p8779 : (c55 a b) * TCGen.eval a b TCGen.B = (c864 a b) := tc_inv a b (p8778 a b)
theorem p8780 : (c174 a b) = (c352 a b) := tc_sym (p8767 a b)
theorem p8781 : (c174 a b) * TCGen.eval a b TCGen.A = (c324 a b) := tc_cong a b (p8780 a b) (p4867 a b) rfl
theorem p8782 : (c324 a b) * TCGen.eval a b TCGen.a = (c174 a b) := tc_inv a b (p8781 a b)
theorem p8783 : (c174 a b) = (c352 a b) := tc_sym (p8767 a b)
theorem p8784 : (c174 a b) * TCGen.eval a b TCGen.B = (c1638 a b) := tc_cong a b (p8783 a b) (p5065 a b) rfl
theorem p8785 : (c1638 a b) * TCGen.eval a b TCGen.b = (c174 a b) := tc_inv a b (p8784 a b)
theorem p8786 : (c973 a b) = (c2077 a b) := tc_sym (p8770 a b)
theorem p8787 : (c973 a b) * TCGen.eval a b TCGen.a = (c2078 a b) := tc_cong a b (p8786 a b) (p6552 a b) rfl
theorem p8788 : (c2078 a b) * TCGen.eval a b TCGen.A = (c973 a b) := tc_inv a b (p8787 a b)
theorem p8789 : (c112 a b) = (c1560 a b) := tc_sym (p8773 a b)
theorem p8790 : (c111 a b) = (c1561 a b) := tc_col a b (p8789 a b) (p282 a b) (p4761 a b)
theorem p8791 : (c1561 a b) = (c111 a b) := tc_sym (p8790 a b)
theorem p8792 : (c111 a b) = (c1561 a b) := tc_sym (p8791 a b)
theorem p8793 : (c111 a b) * TCGen.eval a b TCGen.a = (c1562 a b) := tc_cong a b (p8792 a b) (p4763 a b) rfl
theorem p8794 : (c1562 a b) * TCGen.eval a b TCGen.A = (c111 a b) := tc_inv a b (p8793 a b)
theorem p8795 : (c290 a b) * TCGen.eval a b TCGen.B = (c2650 a b) := rfl
theorem p8796 : (c2650 a b) * TCGen.eval a b TCGen.b = (c290 a b) := tc_inv a b (p8795 a b)
theorem p8797 : (c2650 a b) * TCGen.eval a b TCGen.a = (c342 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p129 a b)) (p766 a b)) (p768 a b)) (p8795 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p464 a b)) (p637 a b)) (p896 a b)) rfl
theorem p8798 : (c342 a b) * TCGen.eval a b TCGen.A = (c2650 a b) := tc_inv a b (p8797 a b)
theorem p8799 : (c2588 a b) * TCGen.eval a b TCGen.a = (c2651 a b) := rfl
theorem p8800 : (c2651 a b) * TCGen.eval a b TCGen.A = (c2588 a b) := tc_inv a b (p8799 a b)
theorem p8801 : (c2651 a b) * TCGen.eval a b TCGen.B = (c2652 a b) := rfl
theorem p8802 : (c2652 a b) * TCGen.eval a b TCGen.b = (c2651 a b) := tc_inv a b (p8801 a b)
theorem p8803 : (c2652 a b) * TCGen.eval a b TCGen.a = (c2653 a b) := rfl
theorem p8804 : (c2653 a b) * TCGen.eval a b TCGen.A = (c2652 a b) := tc_inv a b (p8803 a b)
theorem p8805 : (c2653 a b) * TCGen.eval a b TCGen.a = (c367 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p129 a b)) (p131 a b)) (p8732 a b)) (p8459 a b)) (p8799 a b)) (p8801 a b)) (p8803 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p464 a b)) (p637 a b)) (p943 a b)) (p955 a b)) rfl
theorem p8806 : (c367 a b) * TCGen.eval a b TCGen.A = (c2653 a b) := tc_inv a b (p8805 a b)
theorem p8807 : (c319 a b) * TCGen.eval a b TCGen.A = (c2654 a b) := rfl
theorem p8808 : (c2654 a b) * TCGen.eval a b TCGen.a = (c319 a b) := tc_inv a b (p8807 a b)
theorem p8810 : (c1814 a b) * TCGen.eval a b TCGen.b = (c2655 a b) := rfl
theorem p8811 : (c2655 a b) * TCGen.eval a b TCGen.B = (c1814 a b) := tc_inv a b (p8810 a b)
theorem p8812 : (c2655 a b) * TCGen.eval a b TCGen.b = (c2513 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p129 a b)) (p444 a b)) (p5307 a b)) (p5610 a b)) (p8810 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p127 a b)) (p123 a b)) (p8492 a b)) (p153 a b)) (p8515 a b)) (p8216 a b)) rfl
theorem p8813 : (c2513 a b) * TCGen.eval a b TCGen.B = (c2655 a b) := tc_inv a b (p8812 a b)
theorem p8814 : (c1813 a b) * TCGen.eval a b TCGen.B = (c2513 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p129 a b)) (p766 a b)) (p834 a b)) (p5610 a b)) (p5608 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p464 a b)) (p646 a b)) (p8492 a b)) (p8497 a b)) (p1027 a b)) (p8216 a b)) rfl
theorem p8815 : (c1813 a b) = (c2512 a b) := tc_col_i a b (p8814 a b) (p8214 a b) rfl
theorem p8816 : (c2512 a b) = (c1813 a b) := tc_sym (p8815 a b)
theorem p8817 : (c1813 a b) = (c2512 a b) := tc_sym (p8816 a b)
theorem p8818 : (c1813 a b) * TCGen.eval a b TCGen.a = (c2511 a b) := tc_cong a b (p8817 a b) (p8212 a b) rfl
theorem p8819 : (c2511 a b) * TCGen.eval a b TCGen.A = (c1813 a b) := tc_inv a b (p8818 a b)
theorem p8820 : (c1813 a b) = (c2512 a b) := tc_sym (p8816 a b)
theorem p8821 : (c1813 a b) * TCGen.eval a b TCGen.B = (c2513 a b) := tc_cong a b (p8820 a b) (p8213 a b) rfl
theorem p8822 : (c2513 a b) * TCGen.eval a b TCGen.b = (c1813 a b) := tc_inv a b (p8821 a b)
theorem p8823 : (c306 a b) * TCGen.eval a b TCGen.a = (c2656 a b) := rfl
theorem p8824 : (c2656 a b) * TCGen.eval a b TCGen.A = (c306 a b) := tc_inv a b (p8823 a b)
theorem p8825 : (c2656 a b) * TCGen.eval a b TCGen.a = (c2657 a b) := rfl
theorem p8826 : (c2657 a b) * TCGen.eval a b TCGen.A = (c2656 a b) := tc_inv a b (p8825 a b)
theorem p8827 : (c2657 a b) * TCGen.eval a b TCGen.B = (c2658 a b) := rfl
theorem p8828 : (c2658 a b) * TCGen.eval a b TCGen.b = (c2657 a b) := tc_inv a b (p8827 a b)
theorem p8829 : (c2658 a b) * TCGen.eval a b TCGen.a = (c2659 a b) := rfl
theorem p8830 : (c2659 a b) * TCGen.eval a b TCGen.A = (c2658 a b) := tc_inv a b (p8829 a b)
theorem p8831 : (c2659 a b) * TCGen.eval a b TCGen.a = (c2660 a b) := rfl
theorem p8832 : (c2660 a b) * TCGen.eval a b TCGen.A = (c2659 a b) := tc_inv a b (p8831 a b)
theorem p8833 : (c2660 a b) * TCGen.eval a b TCGen.a = (c2661 a b) := rfl
theorem p8834 : (c2661 a b) * TCGen.eval a b TCGen.A = (c2660 a b) := tc_inv a b (p8833 a b)
theorem p8835 : (c2661 a b) * TCGen.eval a b TCGen.B = (c2614 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p129 a b)) (p131 a b)) (p133 a b)) (p8723 a b)) (p804 a b)) (p8823 a b)) (p8825 a b)) (p8827 a b)) (p8829 a b)) (p8831 a b)) (p8833 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p464 a b)) (p637 a b)) (p943 a b)) (p8616 a b)) rfl
theorem p8836 : (c2614 a b) * TCGen.eval a b TCGen.b = (c2661 a b) := tc_inv a b (p8835 a b)
theorem p8837 : (c1089 a b) * TCGen.eval a b TCGen.A = (c2662 a b) := rfl
theorem p8838 : (c2662 a b) * TCGen.eval a b TCGen.a = (c1089 a b) := tc_inv a b (p8837 a b)
theorem p8839 : (c1088 a b) * TCGen.eval a b TCGen.b = (c2663 a b) := rfl
theorem p8840 : (c2663 a b) * TCGen.eval a b TCGen.B = (c1088 a b) := tc_inv a b (p8839 a b)
theorem p8841 : (c2663 a b) * TCGen.eval a b TCGen.A = (c2664 a b) := rfl
theorem p8842 : (c2664 a b) * TCGen.eval a b TCGen.a = (c2663 a b) := tc_inv a b (p8841 a b)
theorem p8843 : (c2664 a b) * TCGen.eval a b TCGen.a = (c389 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p129 a b)) (p131 a b)) (p357 a b)) (p8750 a b)) (p8751 a b)) (p359 a b)) (p3219 a b)) (p8837 a b)) (p8838 a b)) (p3217 a b)) (p8839 a b)) (p8841 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p129 a b)) (p766 a b)) (p1005 a b)) rfl
theorem p8844 : (c2663 a b) = (c389 a b) := tc_col a b rfl (p8842 a b) (p8843 a b)
theorem p8845 : (c389 a b) = (c2663 a b) := tc_sym (p8844 a b)
theorem p8846 : (c2663 a b) = (c389 a b) := tc_sym (p8845 a b)
theorem p8847 : (c389 a b) = (c2663 a b) := tc_sym (p8846 a b)
theorem p8848 : (c389 a b) * TCGen.eval a b TCGen.A = (c2664 a b) := tc_cong a b (p8847 a b) (p8841 a b) rfl
theorem p8849 : (c2664 a b) * TCGen.eval a b TCGen.a = (c389 a b) := tc_inv a b (p8848 a b)
theorem p8850 : (c389 a b) = (c2663 a b) := tc_sym (p8846 a b)
theorem p8851 : (c389 a b) * TCGen.eval a b TCGen.B = (c1088 a b) := tc_cong a b (p8850 a b) (p8840 a b) rfl
theorem p8852 : (c1088 a b) * TCGen.eval a b TCGen.b = (c389 a b) := tc_inv a b (p8851 a b)
theorem p8853 : (c2633 a b) * TCGen.eval a b TCGen.a = (c2665 a b) := rfl
theorem p8855 : (c2665 a b) * TCGen.eval a b TCGen.a = (c2666 a b) := rfl
theorem p8856 : (c2666 a b) * TCGen.eval a b TCGen.A = (c2665 a b) := tc_inv a b (p8855 a b)
theorem p8857 : (c2666 a b) * TCGen.eval a b TCGen.b = (c2667 a b) := rfl
theorem p8858 : (c2667 a b) * TCGen.eval a b TCGen.B = (c2666 a b) := tc_inv a b (p8857 a b)
theorem p8859 : (c2667 a b) * TCGen.eval a b TCGen.b = (c2668 a b) := rfl
theorem p8860 : (c2668 a b) * TCGen.eval a b TCGen.B = (c2667 a b) := tc_inv a b (p8859 a b)
theorem p8861 : (c2668 a b) * TCGen.eval a b TCGen.a = (c2669 a b) := rfl
theorem p8862 : (c2669 a b) * TCGen.eval a b TCGen.A = (c2668 a b) := tc_inv a b (p8861 a b)
theorem p8863 : (c2669 a b) * TCGen.eval a b TCGen.a = (c2627 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p129 a b)) (p131 a b)) (p357 a b)) (p8753 a b)) (p8853 a b)) (p8855 a b)) (p8857 a b)) (p8859 a b)) (p8861 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p127 a b)) (p123 a b)) (p8492 a b)) (p152 a b)) (p365 a b)) (p8655 a b)) rfl
theorem p8864 : (c2627 a b) * TCGen.eval a b TCGen.A = (c2669 a b) := tc_inv a b (p8863 a b)
theorem p8865 : (c2589 a b) * TCGen.eval a b TCGen.A = (c2670 a b) := rfl
theorem p8866 : (c2670 a b) * TCGen.eval a b TCGen.a = (c2589 a b) := tc_inv a b (p8865 a b)
theorem p8867 : (c2587 a b) * TCGen.eval a b TCGen.a = (c891 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p129 a b)) (p131 a b)) (p8732 a b)) (p8865 a b)) (p8866 a b)) (p8459 a b)) (p8457 a b)) (p8455 a b)) (p8454 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p129 a b)) (p444 a b)) (p446 a b)) (p8781 a b)) (p8782 a b)) (p2597 a b)) rfl
theorem p8868 : (c891 a b) * TCGen.eval a b TCGen.A = (c2587 a b) := tc_inv a b (p8867 a b)
theorem p8869 : (c2623 a b) * TCGen.eval a b TCGen.a = (c2671 a b) := rfl
theorem p8870 : (c2671 a b) * TCGen.eval a b TCGen.A = (c2623 a b) := tc_inv a b (p8869 a b)
theorem p8871 : (c2671 a b) * TCGen.eval a b TCGen.a = (c2672 a b) := rfl
theorem p8873 : (c2672 a b) * TCGen.eval a b TCGen.B = (c2673 a b) := rfl
theorem p8875 : (c2673 a b) * TCGen.eval a b TCGen.B = (c2674 a b) := rfl
theorem p8877 : (c2674 a b) * TCGen.eval a b TCGen.a = (c2675 a b) := rfl
theorem p8879 : (c2675 a b) * TCGen.eval a b TCGen.a = (c2617 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p129 a b)) (p131 a b)) (p8732 a b)) (p8638 a b)) (p8869 a b)) (p8871 a b)) (p8873 a b)) (p8875 a b)) (p8877 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p464 a b)) (p646 a b)) (p8492 a b)) (p152 a b)) (p4119 a b)) (p8623 a b)) rfl
theorem p8880 : (c2617 a b) * TCGen.eval a b TCGen.A = (c2675 a b) := tc_inv a b (p8879 a b)
theorem p8881 : (c1711 a b) * TCGen.eval a b TCGen.a = (c2676 a b) := rfl
theorem p8882 : (c2676 a b) * TCGen.eval a b TCGen.A = (c1711 a b) := tc_inv a b (p8881 a b)
theorem p8883 : (c2676 a b) * TCGen.eval a b TCGen.B = (c2677 a b) := rfl
theorem p8884 : (c2677 a b) * TCGen.eval a b TCGen.b = (c2676 a b) := tc_inv a b (p8883 a b)
theorem p8885 : (c2677 a b) * TCGen.eval a b TCGen.a = (c2678 a b) := rfl
theorem p8886 : (c2678 a b) * TCGen.eval a b TCGen.A = (c2677 a b) := tc_inv a b (p8885 a b)
theorem p8887 : (c2678 a b) * TCGen.eval a b TCGen.b = (c2679 a b) := rfl
theorem p8888 : (c2679 a b) * TCGen.eval a b TCGen.B = (c2678 a b) := tc_inv a b (p8887 a b)
theorem p8889 : (c2679 a b) * TCGen.eval a b TCGen.a = (c2647 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p129 a b)) (p444 a b)) (p448 a b)) (p5304 a b)) (p5144 a b)) (p5320 a b)) (p8881 a b)) (p8883 a b)) (p8885 a b)) (p8887 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p464 a b)) (p637 a b)) (p886 a b)) (p8574 a b)) (p8704 a b)) rfl
theorem p8890 : (c2647 a b) * TCGen.eval a b TCGen.A = (c2679 a b) := tc_inv a b (p8889 a b)
theorem p8891 : (c1639 a b) * TCGen.eval a b TCGen.b = (c2680 a b) := rfl
theorem p8892 : (c2680 a b) * TCGen.eval a b TCGen.B = (c1639 a b) := tc_inv a b (p8891 a b)
theorem p8893 : (c2680 a b) * TCGen.eval a b TCGen.A = (c2681 a b) := rfl
theorem p8894 : (c2681 a b) * TCGen.eval a b TCGen.a = (c2680 a b) := tc_inv a b (p8893 a b)
theorem p8895 : (c2681 a b) * TCGen.eval a b TCGen.B = (c2682 a b) := rfl
theorem p8896 : (c2682 a b) * TCGen.eval a b TCGen.b = (c2681 a b) := tc_inv a b (p8895 a b)
theorem p8897 : (c2682 a b) * TCGen.eval a b TCGen.a = (c2683 a b) := rfl
theorem p8899 : (c2683 a b) * TCGen.eval a b TCGen.b = (c2684 a b) := rfl
theorem p8901 : (c2684 a b) * TCGen.eval a b TCGen.A = (c2685 a b) := rfl
theorem p8903 : (c2685 a b) * TCGen.eval a b TCGen.B = (c2646 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p129 a b)) (p444 a b)) (p446 a b)) (p8784 a b)) (p5067 a b)) (p8891 a b)) (p8893 a b)) (p8895 a b)) (p8897 a b)) (p8899 a b)) (p8901 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p464 a b)) (p466 a b)) (p664 a b)) (p8700 a b)) rfl
theorem p8904 : (c2646 a b) * TCGen.eval a b TCGen.b = (c2685 a b) := tc_inv a b (p8903 a b)
theorem p8905 : (c291 a b) * TCGen.eval a b TCGen.b = (c2686 a b) := rfl
theorem p8906 : (c2686 a b) * TCGen.eval a b TCGen.B = (c291 a b) := tc_inv a b (p8905 a b)
theorem p8907 : (c2686 a b) * TCGen.eval a b TCGen.b = (c2650 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p129 a b)) (p444 a b)) (p5307 a b)) (p835 a b)) (p768 a b)) (p770 a b)) (p8905 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c50 a b)) (p127 a b)) (p123 a b)) (p647 a b)) (p637 a b)) (p886 a b)) (p884 a b)) (p1367 a b)) (p8798 a b)) rfl
theorem p8908 : (c2650 a b) * TCGen.eval a b TCGen.B = (c2686 a b) := tc_inv a b (p8907 a b)
theorem p8909 : (c290 a b) * TCGen.eval a b TCGen.a = (c2687 a b) := rfl
theorem p8910 : (c2687 a b) * TCGen.eval a b TCGen.A = (c290 a b) := tc_inv a b (p8909 a b)
theorem p8911 : (c342 a b) * TCGen.eval a b TCGen.a = (c2688 a b) := rfl
theorem p8912 : (c2688 a b) * TCGen.eval a b TCGen.A = (c342 a b) := tc_inv a b (p8911 a b)
theorem p8914 : (c525 a b) * TCGen.eval a b TCGen.a = (c2689 a b) := rfl
theorem p8915 : (c2689 a b) * TCGen.eval a b TCGen.A = (c525 a b) := tc_inv a b (p8914 a b)
theorem p8916 : (c2689 a b) * TCGen.eval a b TCGen.b = (c2664 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p133 a b)) (p135 a b)) (p137 a b)) (p139 a b)) (p1552 a b)) (p1468 a b)) (p8914 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p766 a b)) (p1005 a b)) (p8848 a b)) rfl
theorem p8918 : (c2656 a b) * TCGen.eval a b TCGen.B = (c2690 a b) := rfl
theorem p8919 : (c2690 a b) * TCGen.eval a b TCGen.b = (c2656 a b) := tc_inv a b (p8918 a b)
theorem p8920 : (c2690 a b) * TCGen.eval a b TCGen.a = (c2691 a b) := rfl
theorem p8921 : (c2691 a b) * TCGen.eval a b TCGen.A = (c2690 a b) := tc_inv a b (p8920 a b)
theorem p8922 : (c2691 a b) * TCGen.eval a b TCGen.a = (c1752 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p133 a b)) (p8723 a b)) (p804 a b)) (p8823 a b)) (p8918 a b)) (p8920 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p444 a b)) (p446 a b)) (p8781 a b)) (p5426 a b)) rfl
theorem p8923 : (c1752 a b) * TCGen.eval a b TCGen.A = (c2691 a b) := tc_inv a b (p8922 a b)
theorem p8924 : (c2633 a b) * TCGen.eval a b TCGen.b = (c2589 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p357 a b)) (p8750 a b)) (p8751 a b)) (p8753 a b)) (p8668 a b)) (p8667 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p8732 a b)) (p8865 a b)) (p8866 a b)) rfl
theorem p8925 : (c2633 a b) = (c2623 a b) := tc_col_i a b (p8924 a b) (p8638 a b) rfl
theorem p8926 : (c2623 a b) = (c2633 a b) := tc_sym (p8925 a b)
theorem p8927 : (c2633 a b) = (c2623 a b) := tc_sym (p8926 a b)
theorem p8928 : (c2623 a b) = (c2633 a b) := tc_sym (p8927 a b)
theorem p8929 : (c2671 a b) = (c2665 a b) := tc_col a b (p8928 a b) (p8869 a b) (p8853 a b)
theorem p8930 : (c2665 a b) = (c2671 a b) := tc_sym (p8929 a b)
theorem p8931 : (c2671 a b) = (c2665 a b) := tc_sym (p8930 a b)
theorem p8932 : (c2623 a b) = (c2633 a b) := tc_sym (p8927 a b)
theorem p8933 : (c2622 a b) = (c2632 a b) := tc_col a b (p8932 a b) (p8636 a b) (p8668 a b)
theorem p8934 : (c2632 a b) = (c2622 a b) := tc_sym (p8933 a b)
theorem p8935 : (c2623 a b) = (c2633 a b) := tc_sym (p8927 a b)
theorem p8936 : (c2623 a b) * TCGen.eval a b TCGen.B = (c143 a b) := tc_cong a b (p8935 a b) (p8754 a b) rfl
theorem p8937 : (c143 a b) * TCGen.eval a b TCGen.b = (c2623 a b) := tc_inv a b (p8936 a b)
theorem p8941 : (c2665 a b) = (c2671 a b) := tc_sym (p8931 a b)
theorem p8942 : (c2665 a b) * TCGen.eval a b TCGen.A = (c2623 a b) := tc_cong a b (p8941 a b) (p8870 a b) rfl
theorem p8943 : (c2623 a b) * TCGen.eval a b TCGen.a = (c2665 a b) := tc_inv a b (p8942 a b)
theorem p8944 : (c2622 a b) = (c2632 a b) := tc_sym (p8934 a b)
theorem p8945 : (c2621 a b) = (c2631 a b) := tc_col a b (p8944 a b) (p8634 a b) (p8666 a b)
theorem p8946 : (c2631 a b) = (c2621 a b) := tc_sym (p8945 a b)
theorem p8950 : (c2621 a b) = (c2631 a b) := tc_sym (p8946 a b)
theorem p8951 : (c2621 a b) * TCGen.eval a b TCGen.b = (c2630 a b) := tc_cong a b (p8950 a b) (p8664 a b) rfl
theorem p8952 : (c2630 a b) * TCGen.eval a b TCGen.B = (c2621 a b) := tc_inv a b (p8951 a b)
theorem p8953 : (c2665 a b) * TCGen.eval a b TCGen.b = (c2692 a b) := rfl
theorem p8954 : (c2692 a b) * TCGen.eval a b TCGen.B = (c2665 a b) := tc_inv a b (p8953 a b)
theorem p8955 : (c2692 a b) * TCGen.eval a b TCGen.b = (c2693 a b) := rfl
theorem p8956 : (c2693 a b) * TCGen.eval a b TCGen.B = (c2692 a b) := tc_inv a b (p8955 a b)
theorem p8957 : (c2693 a b) * TCGen.eval a b TCGen.a = (c2694 a b) := rfl
theorem p8958 : (c2694 a b) * TCGen.eval a b TCGen.A = (c2693 a b) := tc_inv a b (p8957 a b)
theorem p8959 : (c2694 a b) * TCGen.eval a b TCGen.b = (c2695 a b) := rfl
theorem p8960 : (c2695 a b) * TCGen.eval a b TCGen.B = (c2694 a b) := tc_inv a b (p8959 a b)
theorem p8961 : (c2695 a b) * TCGen.eval a b TCGen.b = (c2654 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p357 a b)) (p8937 a b)) (p8943 a b)) (p8953 a b)) (p8955 a b)) (p8957 a b)) (p8959 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p766 a b)) (p834 a b)) (p8807 a b)) rfl
theorem p8962 : (c2654 a b) * TCGen.eval a b TCGen.B = (c2695 a b) := tc_inv a b (p8961 a b)
theorem p8963 : (c2665 a b) * TCGen.eval a b TCGen.B = (c2696 a b) := rfl
theorem p8964 : (c2696 a b) * TCGen.eval a b TCGen.b = (c2665 a b) := tc_inv a b (p8963 a b)
theorem p8965 : (c2696 a b) * TCGen.eval a b TCGen.B = (c2697 a b) := rfl
theorem p8966 : (c2697 a b) * TCGen.eval a b TCGen.b = (c2696 a b) := tc_inv a b (p8965 a b)
theorem p8967 : (c2697 a b) * TCGen.eval a b TCGen.a = (c2698 a b) := rfl
theorem p8968 : (c2698 a b) * TCGen.eval a b TCGen.A = (c2697 a b) := tc_inv a b (p8967 a b)
theorem p8969 : (c2698 a b) * TCGen.eval a b TCGen.B = (c2699 a b) := rfl
theorem p8970 : (c2699 a b) * TCGen.eval a b TCGen.b = (c2698 a b) := tc_inv a b (p8969 a b)
theorem p8971 : (c2699 a b) * TCGen.eval a b TCGen.B = (c2654 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p8732 a b)) (p8638 a b)) (p8943 a b)) (p8963 a b)) (p8965 a b)) (p8967 a b)) (p8969 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p444 a b)) (p5307 a b)) (p8807 a b)) rfl
theorem p8972 : (c2654 a b) * TCGen.eval a b TCGen.b = (c2699 a b) := tc_inv a b (p8971 a b)
theorem p8973 : (c180 a b) * TCGen.eval a b TCGen.a = (c2700 a b) := rfl
theorem p8974 : (c2700 a b) * TCGen.eval a b TCGen.A = (c180 a b) := tc_inv a b (p8973 a b)
theorem p8975 : (c2700 a b) * TCGen.eval a b TCGen.b = (c2701 a b) := rfl
theorem p8977 : (c2701 a b) * TCGen.eval a b TCGen.a = (c2702 a b) := rfl
theorem p8979 : (c2702 a b) * TCGen.eval a b TCGen.a = (c2703 a b) := rfl
theorem p8981 : (c2703 a b) * TCGen.eval a b TCGen.a = (c2704 a b) := rfl
theorem p8983 : (c2704 a b) * TCGen.eval a b TCGen.b = (c2705 a b) := rfl
theorem p8985 : (c2705 a b) * TCGen.eval a b TCGen.a = (c2664 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p133 a b)) (p8714 a b)) (p464 a b)) (p466 a b)) (p468 a b)) (p8973 a b)) (p8975 a b)) (p8977 a b)) (p8979 a b)) (p8981 a b)) (p8983 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p766 a b)) (p1005 a b)) (p8848 a b)) rfl
theorem p8987 : (c299 a b) * TCGen.eval a b TCGen.a = (c2706 a b) := rfl
theorem p8988 : (c2706 a b) * TCGen.eval a b TCGen.A = (c299 a b) := tc_inv a b (p8987 a b)
theorem p8989 : (c2706 a b) * TCGen.eval a b TCGen.b = (c2707 a b) := rfl
theorem p8990 : (c2707 a b) * TCGen.eval a b TCGen.B = (c2706 a b) := tc_inv a b (p8989 a b)
theorem p8991 : (c2707 a b) * TCGen.eval a b TCGen.A = (c2708 a b) := rfl
theorem p8992 : (c2708 a b) * TCGen.eval a b TCGen.a = (c2707 a b) := tc_inv a b (p8991 a b)
theorem p8993 : (c2708 a b) * TCGen.eval a b TCGen.a = (c2670 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p133 a b)) (p135 a b)) (p8738 a b)) (p8739 a b)) (p137 a b)) (p8759 a b)) (p790 a b)) (p791 a b)) (p8987 a b)) (p8989 a b)) (p8991 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p8732 a b)) (p8865 a b)) rfl
theorem p8994 : (c2707 a b) = (c2670 a b) := tc_col a b rfl (p8992 a b) (p8993 a b)
theorem p8995 : (c2670 a b) = (c2707 a b) := tc_sym (p8994 a b)
theorem p8996 : (c2707 a b) = (c2670 a b) := tc_sym (p8995 a b)
theorem p8997 : (c2670 a b) = (c2707 a b) := tc_sym (p8996 a b)
theorem p8998 : (c2670 a b) * TCGen.eval a b TCGen.A = (c2708 a b) := tc_cong a b (p8997 a b) (p8991 a b) rfl
theorem p8999 : (c2708 a b) * TCGen.eval a b TCGen.a = (c2670 a b) := tc_inv a b (p8998 a b)
theorem p9000 : (c2670 a b) = (c2707 a b) := tc_sym (p8996 a b)
theorem p9001 : (c2670 a b) * TCGen.eval a b TCGen.B = (c2706 a b) := tc_cong a b (p9000 a b) (p8990 a b) rfl
theorem p9002 : (c2706 a b) * TCGen.eval a b TCGen.b = (c2670 a b) := tc_inv a b (p9001 a b)
theorem p9003 : (c2390 a b) * TCGen.eval a b TCGen.a = (c2709 a b) := rfl
theorem p9004 : (c2709 a b) * TCGen.eval a b TCGen.A = (c2390 a b) := tc_inv a b (p9003 a b)
theorem p9005 : (c2709 a b) * TCGen.eval a b TCGen.b = (c2710 a b) := rfl
theorem p9007 : (c2710 a b) * TCGen.eval a b TCGen.b = (c2711 a b) := rfl
theorem p9008 : (c2711 a b) * TCGen.eval a b TCGen.B = (c2710 a b) := tc_inv a b (p9007 a b)
theorem p9009 : (c2711 a b) * TCGen.eval a b TCGen.a = (c2712 a b) := rfl
theorem p9010 : (c2712 a b) * TCGen.eval a b TCGen.A = (c2711 a b) := tc_inv a b (p9009 a b)
theorem p9011 : (c2712 a b) * TCGen.eval a b TCGen.a = (c2713 a b) := rfl
theorem p9012 : (c2713 a b) * TCGen.eval a b TCGen.A = (c2712 a b) := tc_inv a b (p9011 a b)
theorem p9013 : (c2713 a b) * TCGen.eval a b TCGen.b = (c2714 a b) := rfl
theorem p9014 : (c2714 a b) * TCGen.eval a b TCGen.B = (c2713 a b) := tc_inv a b (p9013 a b)
theorem p9015 : (c2714 a b) * TCGen.eval a b TCGen.b = (c2715 a b) := rfl
theorem p9016 : (c2715 a b) * TCGen.eval a b TCGen.B = (c2714 a b) := tc_inv a b (p9015 a b)
theorem p9017 : (c2715 a b) * TCGen.eval a b TCGen.a = (c2654 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p133 a b)) (p135 a b)) (p8741 a b)) (p7662 a b)) (p9003 a b)) (p9005 a b)) (p9007 a b)) (p9009 a b)) (p9011 a b)) (p9013 a b)) (p9015 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p766 a b)) (p834 a b)) (p8807 a b)) rfl
theorem p9018 : (c2654 a b) * TCGen.eval a b TCGen.A = (c2715 a b) := tc_inv a b (p9017 a b)
theorem p9019 : (c306 a b) * TCGen.eval a b TCGen.B = (c2716 a b) := rfl
theorem p9020 : (c2716 a b) * TCGen.eval a b TCGen.b = (c306 a b) := tc_inv a b (p9019 a b)
theorem p9021 : (c2716 a b) * TCGen.eval a b TCGen.A = (c2717 a b) := rfl
theorem p9022 : (c2717 a b) * TCGen.eval a b TCGen.a = (c2716 a b) := tc_inv a b (p9021 a b)
theorem p9023 : (c2716 a b) * TCGen.eval a b TCGen.a = (c1013 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p133 a b)) (p8723 a b)) (p973 a b)) (p972 a b)) (p804 a b)) (p9019 a b)) (p9021 a b)) (p9022 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p357 a b)) (p8750 a b)) (p2647 a b)) (p2646 a b)) (p3019 a b)) rfl
theorem p9024 : (c1013 a b) * TCGen.eval a b TCGen.A = (c2716 a b) := tc_inv a b (p9023 a b)
theorem p9025 : (c2709 a b) * TCGen.eval a b TCGen.B = (c2718 a b) := rfl
theorem p9027 : (c2718 a b) * TCGen.eval a b TCGen.B = (c2719 a b) := rfl
theorem p9029 : (c2719 a b) * TCGen.eval a b TCGen.a = (c2720 a b) := rfl
theorem p9031 : (c2720 a b) * TCGen.eval a b TCGen.a = (c2721 a b) := rfl
theorem p9033 : (c2721 a b) * TCGen.eval a b TCGen.B = (c2722 a b) := rfl
theorem p9034 : (c2722 a b) * TCGen.eval a b TCGen.b = (c2721 a b) := tc_inv a b (p9033 a b)
theorem p9035 : (c2722 a b) * TCGen.eval a b TCGen.B = (c2715 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p133 a b)) (p8723 a b)) (p1017 a b)) (p7662 a b)) (p9003 a b)) (p9025 a b)) (p9027 a b)) (p9029 a b)) (p9031 a b)) (p9033 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p444 a b)) (p5307 a b)) (p8807 a b)) (p9018 a b)) rfl
theorem p9036 : (c2715 a b) * TCGen.eval a b TCGen.b = (c2722 a b) := tc_inv a b (p9035 a b)
theorem p9037 : (c2078 a b) * TCGen.eval a b TCGen.b = (c2723 a b) := rfl
theorem p9038 : (c2723 a b) * TCGen.eval a b TCGen.B = (c2078 a b) := tc_inv a b (p9037 a b)
theorem p9039 : (c2723 a b) * TCGen.eval a b TCGen.a = (c2724 a b) := rfl
theorem p9040 : (c2724 a b) * TCGen.eval a b TCGen.A = (c2723 a b) := tc_inv a b (p9039 a b)
theorem p9041 : (c2724 a b) * TCGen.eval a b TCGen.B = (c2725 a b) := rfl
theorem p9042 : (c2725 a b) * TCGen.eval a b TCGen.b = (c2724 a b) := tc_inv a b (p9041 a b)
theorem p9043 : (c2725 a b) * TCGen.eval a b TCGen.a = (c2726 a b) := rfl
theorem p9044 : (c2726 a b) * TCGen.eval a b TCGen.A = (c2725 a b) := tc_inv a b (p9043 a b)
theorem p9045 : (c2726 a b) * TCGen.eval a b TCGen.b = (c2727 a b) := rfl
theorem p9046 : (c2727 a b) * TCGen.eval a b TCGen.B = (c2726 a b) := tc_inv a b (p9045 a b)
theorem p9047 : (c2727 a b) * TCGen.eval a b TCGen.a = (c2728 a b) := rfl
theorem p9048 : (c2728 a b) * TCGen.eval a b TCGen.A = (c2727 a b) := tc_inv a b (p9047 a b)
theorem p9049 : (c2728 a b) * TCGen.eval a b TCGen.B = (c2729 a b) := rfl
theorem p9050 : (c2729 a b) * TCGen.eval a b TCGen.b = (c2728 a b) := tc_inv a b (p9049 a b)
theorem p9051 : (c2729 a b) * TCGen.eval a b TCGen.a = (c1638 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p357 a b)) (p359 a b)) (p2920 a b)) (p8787 a b)) (p9037 a b)) (p9039 a b)) (p9041 a b)) (p9043 a b)) (p9045 a b)) (p9047 a b)) (p9049 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p444 a b)) (p446 a b)) (p8784 a b)) rfl
theorem p9052 : (c1638 a b) * TCGen.eval a b TCGen.A = (c2729 a b) := tc_inv a b (p9051 a b)
theorem p9053 : (c1013 a b) * TCGen.eval a b TCGen.a = (c2730 a b) := rfl
theorem p9054 : (c2730 a b) * TCGen.eval a b TCGen.A = (c1013 a b) := tc_inv a b (p9053 a b)
theorem p9055 : (c2730 a b) * TCGen.eval a b TCGen.b = (c2731 a b) := rfl
theorem p9056 : (c2731 a b) * TCGen.eval a b TCGen.B = (c2730 a b) := tc_inv a b (p9055 a b)
theorem p9057 : (c2731 a b) * TCGen.eval a b TCGen.A = (c2732 a b) := rfl
theorem p9058 : (c2732 a b) * TCGen.eval a b TCGen.a = (c2731 a b) := tc_inv a b (p9057 a b)
theorem p9059 : (c2732 a b) * TCGen.eval a b TCGen.b = (c2733 a b) := rfl
theorem p9060 : (c2733 a b) * TCGen.eval a b TCGen.B = (c2732 a b) := tc_inv a b (p9059 a b)
theorem p9061 : (c2733 a b) * TCGen.eval a b TCGen.a = (c2734 a b) := rfl
theorem p9062 : (c2734 a b) * TCGen.eval a b TCGen.A = (c2733 a b) := tc_inv a b (p9061 a b)
theorem p9063 : (c2734 a b) * TCGen.eval a b TCGen.b = (c2735 a b) := rfl
theorem p9064 : (c2735 a b) * TCGen.eval a b TCGen.B = (c2734 a b) := tc_inv a b (p9063 a b)
theorem p9065 : (c2735 a b) * TCGen.eval a b TCGen.A = (c2736 a b) := rfl
theorem p9066 : (c2736 a b) * TCGen.eval a b TCGen.a = (c2735 a b) := tc_inv a b (p9065 a b)
theorem p9067 : (c2736 a b) * TCGen.eval a b TCGen.b = (c2737 a b) := rfl
theorem p9068 : (c2737 a b) * TCGen.eval a b TCGen.B = (c2736 a b) := tc_inv a b (p9067 a b)
theorem p9069 : (c2737 a b) * TCGen.eval a b TCGen.a = (c2650 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p357 a b)) (p8750 a b)) (p3019 a b)) (p9053 a b)) (p9055 a b)) (p9057 a b)) (p9059 a b)) (p9061 a b)) (p9063 a b)) (p9065 a b)) (p9067 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p766 a b)) (p768 a b)) (p8795 a b)) rfl
theorem p9070 : (c2650 a b) * TCGen.eval a b TCGen.A = (c2737 a b) := tc_inv a b (p9069 a b)
theorem p9071 : (c383 a b) * TCGen.eval a b TCGen.a = (c2738 a b) := rfl
theorem p9072 : (c2738 a b) * TCGen.eval a b TCGen.A = (c383 a b) := tc_inv a b (p9071 a b)
theorem p9073 : (c2738 a b) * TCGen.eval a b TCGen.b = (c2739 a b) := rfl
theorem p9074 : (c2739 a b) * TCGen.eval a b TCGen.B = (c2738 a b) := tc_inv a b (p9073 a b)
theorem p9075 : (c2739 a b) * TCGen.eval a b TCGen.A = (c1205 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p357 a b)) (p8750 a b)) (p2761 a b)) (p2765 a b)) (p5849 a b)) (p3082 a b)) (p3080 a b)) (p9071 a b)) (p9073 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p444 a b)) (p448 a b)) (p5304 a b)) (p5313 a b)) (p5315 a b)) rfl
theorem p9076 : (c1205 a b) * TCGen.eval a b TCGen.a = (c2739 a b) := tc_inv a b (p9075 a b)
theorem p9077 : (c2588 a b) * TCGen.eval a b TCGen.b = (c2740 a b) := rfl
theorem p9078 : (c2740 a b) * TCGen.eval a b TCGen.B = (c2588 a b) := tc_inv a b (p9077 a b)
theorem p9079 : (c2740 a b) * TCGen.eval a b TCGen.b = (c2741 a b) := rfl
theorem p9080 : (c2741 a b) * TCGen.eval a b TCGen.B = (c2740 a b) := tc_inv a b (p9079 a b)
theorem p9081 : (c2741 a b) * TCGen.eval a b TCGen.b = (c2742 a b) := rfl
theorem p9082 : (c2742 a b) * TCGen.eval a b TCGen.B = (c2741 a b) := tc_inv a b (p9081 a b)
theorem p9083 : (c2742 a b) * TCGen.eval a b TCGen.a = (c2743 a b) := rfl
theorem p9084 : (c2743 a b) * TCGen.eval a b TCGen.A = (c2742 a b) := tc_inv a b (p9083 a b)
theorem p9085 : (c2743 a b) * TCGen.eval a b TCGen.b = (c2744 a b) := rfl
theorem p9086 : (c2744 a b) * TCGen.eval a b TCGen.B = (c2743 a b) := tc_inv a b (p9085 a b)
theorem p9087 : (c2744 a b) * TCGen.eval a b TCGen.b = (c1638 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p357 a b)) (p8937 a b)) (p8637 a b)) (p8459 a b)) (p9077 a b)) (p9079 a b)) (p9081 a b)) (p9083 a b)) (p9085 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p766 a b)) (p834 a b)) (p5306 a b)) (p446 a b)) (p8784 a b)) rfl
theorem p9088 : (c1638 a b) * TCGen.eval a b TCGen.B = (c2744 a b) := tc_inv a b (p9087 a b)
theorem p9089 : (c973 a b) * TCGen.eval a b TCGen.B = (c2745 a b) := rfl
theorem p9090 : (c2745 a b) * TCGen.eval a b TCGen.b = (c973 a b) := tc_inv a b (p9089 a b)
theorem p9091 : (c2745 a b) * TCGen.eval a b TCGen.B = (c2746 a b) := rfl
theorem p9092 : (c2746 a b) * TCGen.eval a b TCGen.b = (c2745 a b) := tc_inv a b (p9091 a b)
theorem p9093 : (c2746 a b) * TCGen.eval a b TCGen.a = (c2747 a b) := rfl
theorem p9095 : (c2747 a b) * TCGen.eval a b TCGen.B = (c2748 a b) := rfl
theorem p9097 : (c2748 a b) * TCGen.eval a b TCGen.B = (c388 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p131 a b)) (p8732 a b)) (p8638 a b)) (p8936 a b)) (p359 a b)) (p2920 a b)) (p9089 a b)) (p9091 a b)) (p9093 a b)) (p9095 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c51 a b)) (p444 a b)) (p5307 a b)) (p835 a b)) (p1005 a b)) (p1003 a b)) rfl
theorem p9099 : (c1088 a b) * TCGen.eval a b TCGen.a = (c2749 a b) := rfl
theorem p9100 : (c2749 a b) * TCGen.eval a b TCGen.A = (c1088 a b) := tc_inv a b (p9099 a b)
theorem p9102 : (c2587 a b) * TCGen.eval a b TCGen.B = (c2750 a b) := rfl
theorem p9103 : (c2750 a b) * TCGen.eval a b TCGen.b = (c2587 a b) := tc_inv a b (p9102 a b)
theorem p9105 : (c1089 a b) * TCGen.eval a b TCGen.b = (c2751 a b) := rfl
theorem p9106 : (c2751 a b) * TCGen.eval a b TCGen.B = (c1089 a b) := tc_inv a b (p9105 a b)
theorem p9108 : (c891 a b) * TCGen.eval a b TCGen.b = (c2752 a b) := rfl
theorem p9109 : (c2752 a b) * TCGen.eval a b TCGen.B = (c891 a b) := tc_inv a b (p9108 a b)
theorem p9111 : (c181 a b) * TCGen.eval a b TCGen.a = (c2753 a b) := rfl
theorem p9112 : (c2753 a b) * TCGen.eval a b TCGen.A = (c181 a b) := tc_inv a b (p9111 a b)
theorem p9113 : (c2753 a b) * TCGen.eval a b TCGen.a = (c2754 a b) := rfl
theorem p9114 : (c2754 a b) * TCGen.eval a b TCGen.A = (c2753 a b) := tc_inv a b (p9113 a b)
theorem p9115 : (c2754 a b) * TCGen.eval a b TCGen.b = (c2708 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p133 a b)) (p8714 a b)) (p464 a b)) (p466 a b)) (p468 a b)) (p470 a b)) (p9111 a b)) (p9113 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p8732 a b)) (p8865 a b)) (p8998 a b)) rfl
theorem p9116 : (c2708 a b) * TCGen.eval a b TCGen.B = (c2754 a b) := tc_inv a b (p9115 a b)
theorem p9117 : (c2390 a b) * TCGen.eval a b TCGen.b = (c2755 a b) := rfl
theorem p9118 : (c2755 a b) * TCGen.eval a b TCGen.B = (c2390 a b) := tc_inv a b (p9117 a b)
theorem p9119 : (c2755 a b) * TCGen.eval a b TCGen.b = (c2756 a b) := rfl
theorem p9121 : (c2756 a b) * TCGen.eval a b TCGen.a = (c2757 a b) := rfl
theorem p9123 : (c2757 a b) * TCGen.eval a b TCGen.b = (c2758 a b) := rfl
theorem p9124 : (c2758 a b) * TCGen.eval a b TCGen.B = (c2757 a b) := tc_inv a b (p9123 a b)
theorem p9125 : (c2758 a b) * TCGen.eval a b TCGen.b = (c2622 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p133 a b)) (p135 a b)) (p8741 a b)) (p7662 a b)) (p9117 a b)) (p9119 a b)) (p9121 a b)) (p9123 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p8732 a b)) (p8638 a b)) (p8636 a b)) rfl
theorem p9126 : (c2622 a b) * TCGen.eval a b TCGen.B = (c2758 a b) := tc_inv a b (p9125 a b)
theorem p9127 : (c2391 a b) * TCGen.eval a b TCGen.B = (c2759 a b) := rfl
theorem p9128 : (c2759 a b) * TCGen.eval a b TCGen.b = (c2391 a b) := tc_inv a b (p9127 a b)
theorem p9129 : (c2759 a b) * TCGen.eval a b TCGen.a = (c2760 a b) := rfl
theorem p9131 : (c2760 a b) * TCGen.eval a b TCGen.B = (c2761 a b) := rfl
theorem p9133 : (c2761 a b) * TCGen.eval a b TCGen.B = (c2622 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p133 a b)) (p8723 a b)) (p1017 a b)) (p7662 a b)) (p7664 a b)) (p9127 a b)) (p9129 a b)) (p9131 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p357 a b)) (p8937 a b)) (p8636 a b)) rfl
theorem p9134 : (c2622 a b) * TCGen.eval a b TCGen.b = (c2761 a b) := tc_inv a b (p9133 a b)
theorem p9135 : (c892 a b) * TCGen.eval a b TCGen.a = (c2762 a b) := rfl
theorem p9136 : (c2762 a b) * TCGen.eval a b TCGen.A = (c892 a b) := tc_inv a b (p9135 a b)
theorem p9137 : (c2762 a b) * TCGen.eval a b TCGen.a = (c2763 a b) := rfl
theorem p9138 : (c2763 a b) * TCGen.eval a b TCGen.A = (c2762 a b) := tc_inv a b (p9137 a b)
theorem p9139 : (c2763 a b) * TCGen.eval a b TCGen.b = (c2764 a b) := rfl
theorem p9140 : (c2764 a b) * TCGen.eval a b TCGen.B = (c2763 a b) := tc_inv a b (p9139 a b)
theorem p9141 : (c2764 a b) * TCGen.eval a b TCGen.a = (c2708 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p133 a b)) (p8714 a b)) (p129 a b)) (p444 a b)) (p448 a b)) (p846 a b)) (p8782 a b)) (p2597 a b)) (p2599 a b)) (p9135 a b)) (p9137 a b)) (p9139 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p8732 a b)) (p8865 a b)) (p8998 a b)) rfl
theorem p9142 : (c2708 a b) * TCGen.eval a b TCGen.A = (c2764 a b) := tc_inv a b (p9141 a b)
theorem p9143 : (c2687 a b) * TCGen.eval a b TCGen.a = (c2765 a b) := rfl
theorem p9145 : (c2765 a b) * TCGen.eval a b TCGen.B = (c2766 a b) := rfl
theorem p9147 : (c2766 a b) * TCGen.eval a b TCGen.a = (c2767 a b) := rfl
theorem p9149 : (c2767 a b) * TCGen.eval a b TCGen.a = (c2662 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p133 a b)) (p8714 a b)) (p129 a b)) (p766 a b)) (p768 a b)) (p8909 a b)) (p9143 a b)) (p9145 a b)) (p9147 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p357 a b)) (p8750 a b)) (p2647 a b)) (p362 a b)) (p3219 a b)) (p8837 a b)) rfl
theorem p9150 : (c2662 a b) * TCGen.eval a b TCGen.A = (c2767 a b) := tc_inv a b (p9149 a b)
theorem p9151 : (c249 a b) * TCGen.eval a b TCGen.A = (c2768 a b) := rfl
theorem p9152 : (c2768 a b) * TCGen.eval a b TCGen.a = (c249 a b) := tc_inv a b (p9151 a b)
theorem p9153 : (c249 a b) * TCGen.eval a b TCGen.a = (c2769 a b) := rfl
theorem p9154 : (c2769 a b) * TCGen.eval a b TCGen.A = (c249 a b) := tc_inv a b (p9153 a b)
theorem p9155 : (c2769 a b) * TCGen.eval a b TCGen.b = (c2770 a b) := rfl
theorem p9156 : (c2770 a b) * TCGen.eval a b TCGen.B = (c2769 a b) := tc_inv a b (p9155 a b)
theorem p9157 : (c2770 a b) * TCGen.eval a b TCGen.A = (c2771 a b) := rfl
theorem p9158 : (c2771 a b) * TCGen.eval a b TCGen.a = (c2770 a b) := tc_inv a b (p9157 a b)
theorem p9159 : (c2771 a b) * TCGen.eval a b TCGen.a = (c375 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p133 a b)) (p8714 a b)) (p464 a b)) (p637 a b)) (p638 a b)) (p466 a b)) (p654 a b)) (p9151 a b)) (p9152 a b)) (p9153 a b)) (p9155 a b)) (p9157 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p133 a b)) (p8723 a b)) (p973 a b)) rfl
theorem p9160 : (c2770 a b) = (c375 a b) := tc_col a b rfl (p9158 a b) (p9159 a b)
theorem p9161 : (c375 a b) = (c2770 a b) := tc_sym (p9160 a b)
theorem p9162 : (c2770 a b) = (c375 a b) := tc_sym (p9161 a b)
theorem p9163 : (c375 a b) = (c2770 a b) := tc_sym (p9162 a b)
theorem p9164 : (c375 a b) * TCGen.eval a b TCGen.A = (c2771 a b) := tc_cong a b (p9163 a b) (p9157 a b) rfl
theorem p9165 : (c2771 a b) * TCGen.eval a b TCGen.a = (c375 a b) := tc_inv a b (p9164 a b)
theorem p9166 : (c375 a b) = (c2770 a b) := tc_sym (p9162 a b)
theorem p9167 : (c375 a b) * TCGen.eval a b TCGen.B = (c2769 a b) := tc_cong a b (p9166 a b) (p9156 a b) rfl
theorem p9168 : (c2769 a b) * TCGen.eval a b TCGen.b = (c375 a b) := tc_inv a b (p9167 a b)
theorem p9169 : (c865 a b) * TCGen.eval a b TCGen.b = (c2772 a b) := rfl
theorem p9170 : (c2772 a b) * TCGen.eval a b TCGen.B = (c865 a b) := tc_inv a b (p9169 a b)
theorem p9171 : (c2772 a b) * TCGen.eval a b TCGen.a = (c2773 a b) := rfl
theorem p9172 : (c2773 a b) * TCGen.eval a b TCGen.A = (c2772 a b) := tc_inv a b (p9171 a b)
theorem p9173 : (c2773 a b) * TCGen.eval a b TCGen.B = (c2774 a b) := rfl
theorem p9174 : (c2774 a b) * TCGen.eval a b TCGen.b = (c2773 a b) := tc_inv a b (p9173 a b)
theorem p9175 : (c2774 a b) * TCGen.eval a b TCGen.a = (c2775 a b) := rfl
theorem p9176 : (c2775 a b) * TCGen.eval a b TCGen.A = (c2774 a b) := tc_inv a b (p9175 a b)
theorem p9177 : (c2775 a b) * TCGen.eval a b TCGen.b = (c2776 a b) := rfl
theorem p9178 : (c2776 a b) * TCGen.eval a b TCGen.B = (c2775 a b) := tc_inv a b (p9177 a b)
theorem p9179 : (c2776 a b) * TCGen.eval a b TCGen.a = (c2777 a b) := rfl
theorem p9180 : (c2777 a b) * TCGen.eval a b TCGen.A = (c2776 a b) := tc_inv a b (p9179 a b)
theorem p9181 : (c2777 a b) * TCGen.eval a b TCGen.B = (c925 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p133 a b)) (p135 a b)) (p137 a b)) (p8779 a b)) (p2532 a b)) (p9169 a b)) (p9171 a b)) (p9173 a b)) (p9175 a b)) (p9177 a b)) (p9179 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p357 a b)) (p8750 a b)) (p2761 a b)) (p2763 a b)) rfl
theorem p9182 : (c925 a b) * TCGen.eval a b TCGen.b = (c2777 a b) := tc_inv a b (p9181 a b)
theorem p9183 : (c1140 a b) * TCGen.eval a b TCGen.B = (c2778 a b) := rfl
theorem p9184 : (c2778 a b) * TCGen.eval a b TCGen.b = (c1140 a b) := tc_inv a b (p9183 a b)
theorem p9185 : (c2778 a b) * TCGen.eval a b TCGen.a = (c2779 a b) := rfl
theorem p9186 : (c2779 a b) * TCGen.eval a b TCGen.A = (c2778 a b) := tc_inv a b (p9185 a b)
theorem p9187 : (c2779 a b) * TCGen.eval a b TCGen.b = (c2780 a b) := rfl
theorem p9188 : (c2780 a b) * TCGen.eval a b TCGen.B = (c2779 a b) := tc_inv a b (p9187 a b)
theorem p9189 : (c2780 a b) * TCGen.eval a b TCGen.A = (c2781 a b) := rfl
theorem p9190 : (c2781 a b) * TCGen.eval a b TCGen.a = (c2780 a b) := tc_inv a b (p9189 a b)
theorem p9191 : (c2781 a b) * TCGen.eval a b TCGen.B = (c971 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p133 a b)) (p135 a b)) (p8738 a b)) (p1582 a b)) (p1591 a b)) (p1593 a b)) (p3371 a b)) (p9183 a b)) (p9185 a b)) (p9187 a b)) (p9189 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p357 a b)) (p359 a b)) (p2920 a b)) (p2918 a b)) rfl
theorem p9192 : (c971 a b) * TCGen.eval a b TCGen.b = (c2781 a b) := tc_inv a b (p9191 a b)
theorem p9193 : (c307 a b) * TCGen.eval a b TCGen.b = (c2782 a b) := rfl
theorem p9194 : (c2782 a b) * TCGen.eval a b TCGen.B = (c307 a b) := tc_inv a b (p9193 a b)
theorem p9195 : (c2782 a b) * TCGen.eval a b TCGen.b = (c2716 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p133 a b)) (p135 a b)) (p8741 a b)) (p1016 a b)) (p804 a b)) (p806 a b)) (p9193 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p8732 a b)) (p8638 a b)) (p8936 a b)) (p8750 a b)) (p2761 a b)) (p5860 a b)) (p3022 a b)) (p9024 a b)) rfl
theorem p9197 : (c864 a b) * TCGen.eval a b TCGen.B = (c2783 a b) := rfl
theorem p9198 : (c2783 a b) * TCGen.eval a b TCGen.b = (c864 a b) := tc_inv a b (p9197 a b)
theorem p9199 : (c2783 a b) * TCGen.eval a b TCGen.B = (c2784 a b) := rfl
theorem p9200 : (c2784 a b) * TCGen.eval a b TCGen.b = (c2783 a b) := tc_inv a b (p9199 a b)
theorem p9201 : (c2784 a b) * TCGen.eval a b TCGen.a = (c2785 a b) := rfl
theorem p9203 : (c2785 a b) * TCGen.eval a b TCGen.B = (c2786 a b) := rfl
theorem p9205 : (c2786 a b) * TCGen.eval a b TCGen.B = (c2787 a b) := rfl
theorem p9206 : (c2787 a b) * TCGen.eval a b TCGen.b = (c2786 a b) := tc_inv a b (p9205 a b)
theorem p9207 : (c2787 a b) * TCGen.eval a b TCGen.B = (c2670 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p133 a b)) (p8723 a b)) (p1017 a b)) (p8742 a b)) (p137 a b)) (p8779 a b)) (p9197 a b)) (p9199 a b)) (p9201 a b)) (p9203 a b)) (p9205 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c52 a b)) (p357 a b)) (p8937 a b)) (p8637 a b)) (p8865 a b)) rfl
theorem p9208 : (c2670 a b) * TCGen.eval a b TCGen.b = (c2787 a b) := tc_inv a b (p9207 a b)
theorem p9209 : (c2706 a b) * TCGen.eval a b TCGen.a = (c2788 a b) := rfl
theorem p9210 : (c2788 a b) * TCGen.eval a b TCGen.A = (c2706 a b) := tc_inv a b (p9209 a b)
theorem p9212 : (c2706 a b) * TCGen.eval a b TCGen.B = (c2789 a b) := rfl
theorem p9213 : (c2789 a b) * TCGen.eval a b TCGen.b = (c2706 a b) := tc_inv a b (p9212 a b)
theorem p9215 : (c299 a b) * TCGen.eval a b TCGen.b = (c2790 a b) := rfl
theorem p9216 : (c2790 a b) * TCGen.eval a b TCGen.B = (c299 a b) := tc_inv a b (p9215 a b)
theorem p9218 : (c1752 a b) * TCGen.eval a b TCGen.a = (c2791 a b) := rfl
theorem p9219 : (c2791 a b) * TCGen.eval a b TCGen.A = (c1752 a b) := tc_inv a b (p9218 a b)
theorem p9220 : (c2791 a b) * TCGen.eval a b TCGen.a = (c2792 a b) := rfl
theorem p9221 : (c2792 a b) * TCGen.eval a b TCGen.A = (c2791 a b) := tc_inv a b (p9220 a b)
theorem p9222 : (c2792 a b) * TCGen.eval a b TCGen.b = (c2771 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p8714 a b)) (p129 a b)) (p444 a b)) (p448 a b)) (p846 a b)) (p5426 a b)) (p9218 a b)) (p9220 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p8723 a b)) (p973 a b)) (p9164 a b)) rfl
theorem p9223 : (c2771 a b) * TCGen.eval a b TCGen.B = (c2792 a b) := tc_inv a b (p9222 a b)
theorem p9224 : (c2687 a b) * TCGen.eval a b TCGen.B = (c2793 a b) := rfl
theorem p9225 : (c2793 a b) * TCGen.eval a b TCGen.b = (c2687 a b) := tc_inv a b (p9224 a b)
theorem p9226 : (c2793 a b) * TCGen.eval a b TCGen.a = (c1542 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p8714 a b)) (p129 a b)) (p766 a b)) (p768 a b)) (p8909 a b)) (p9224 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p135 a b)) (p8738 a b)) (p142 a b)) (p1552 a b)) (p4709 a b)) rfl
theorem p9227 : (c1542 a b) * TCGen.eval a b TCGen.A = (c2793 a b) := tc_inv a b (p9226 a b)
theorem p9228 : (c2730 a b) * TCGen.eval a b TCGen.a = (c2794 a b) := rfl
theorem p9229 : (c2794 a b) * TCGen.eval a b TCGen.A = (c2730 a b) := tc_inv a b (p9228 a b)
theorem p9230 : (c2794 a b) * TCGen.eval a b TCGen.a = (c2795 a b) := rfl
theorem p9231 : (c2795 a b) * TCGen.eval a b TCGen.A = (c2794 a b) := tc_inv a b (p9230 a b)
theorem p9232 : (c2795 a b) * TCGen.eval a b TCGen.b = (c2796 a b) := rfl
theorem p9233 : (c2796 a b) * TCGen.eval a b TCGen.B = (c2795 a b) := tc_inv a b (p9232 a b)
theorem p9234 : (c2796 a b) * TCGen.eval a b TCGen.a = (c2771 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p8714 a b)) (p129 a b)) (p131 a b)) (p357 a b)) (p359 a b)) (p361 a b)) (p2646 a b)) (p3019 a b)) (p9053 a b)) (p9228 a b)) (p9230 a b)) (p9232 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p8723 a b)) (p973 a b)) (p9164 a b)) rfl
theorem p9235 : (c2771 a b) * TCGen.eval a b TCGen.A = (c2796 a b) := tc_inv a b (p9234 a b)
theorem p9236 : (c2651 a b) * TCGen.eval a b TCGen.a = (c2797 a b) := rfl
theorem p9237 : (c2797 a b) * TCGen.eval a b TCGen.A = (c2651 a b) := tc_inv a b (p9236 a b)
theorem p9238 : (c2797 a b) * TCGen.eval a b TCGen.B = (c2798 a b) := rfl
theorem p9239 : (c2798 a b) * TCGen.eval a b TCGen.b = (c2797 a b) := tc_inv a b (p9238 a b)
theorem p9240 : (c2798 a b) * TCGen.eval a b TCGen.a = (c2799 a b) := rfl
theorem p9241 : (c2799 a b) * TCGen.eval a b TCGen.A = (c2798 a b) := tc_inv a b (p9240 a b)
theorem p9242 : (c2799 a b) * TCGen.eval a b TCGen.a = (c300 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p8714 a b)) (p129 a b)) (p131 a b)) (p8732 a b)) (p8459 a b)) (p8799 a b)) (p9236 a b)) (p9238 a b)) (p9240 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p135 a b)) (p8738 a b)) (p142 a b)) (p140 a b)) (p8759 a b)) (p790 a b)) rfl
theorem p9243 : (c300 a b) * TCGen.eval a b TCGen.A = (c2799 a b) := tc_inv a b (p9242 a b)
theorem p9244 : (c1814 a b) * TCGen.eval a b TCGen.a = (c2800 a b) := rfl
theorem p9245 : (c2800 a b) * TCGen.eval a b TCGen.A = (c1814 a b) := tc_inv a b (p9244 a b)
theorem p9246 : (c2800 a b) * TCGen.eval a b TCGen.b = (c2801 a b) := rfl
theorem p9248 : (c2801 a b) * TCGen.eval a b TCGen.b = (c2802 a b) := rfl
theorem p9250 : (c2802 a b) * TCGen.eval a b TCGen.a = (c2803 a b) := rfl
theorem p9252 : (c2803 a b) * TCGen.eval a b TCGen.a = (c2804 a b) := rfl
theorem p9253 : (c2804 a b) * TCGen.eval a b TCGen.A = (c2803 a b) := tc_inv a b (p9252 a b)
theorem p9254 : (c2804 a b) * TCGen.eval a b TCGen.b = (c2805 a b) := rfl
theorem p9255 : (c2805 a b) * TCGen.eval a b TCGen.B = (c2804 a b) := tc_inv a b (p9254 a b)
theorem p9256 : (c2805 a b) * TCGen.eval a b TCGen.b = (c2806 a b) := rfl
theorem p9257 : (c2806 a b) * TCGen.eval a b TCGen.B = (c2805 a b) := tc_inv a b (p9256 a b)
theorem p9258 : (c2806 a b) * TCGen.eval a b TCGen.a = (c1500 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p8714 a b)) (p129 a b)) (p444 a b)) (p5307 a b)) (p5610 a b)) (p9244 a b)) (p9246 a b)) (p9248 a b)) (p9250 a b)) (p9252 a b)) (p9254 a b)) (p9256 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p8723 a b)) (p1017 a b)) (p4521 a b)) rfl
theorem p9259 : (c1500 a b) * TCGen.eval a b TCGen.A = (c2806 a b) := tc_inv a b (p9258 a b)
theorem p9260 : (c2800 a b) * TCGen.eval a b TCGen.B = (c2807 a b) := rfl
theorem p9262 : (c2807 a b) * TCGen.eval a b TCGen.B = (c2808 a b) := rfl
theorem p9264 : (c2808 a b) * TCGen.eval a b TCGen.a = (c2809 a b) := rfl
theorem p9266 : (c2809 a b) * TCGen.eval a b TCGen.a = (c2810 a b) := rfl
theorem p9267 : (c2810 a b) * TCGen.eval a b TCGen.A = (c2809 a b) := tc_inv a b (p9266 a b)
theorem p9268 : (c2810 a b) * TCGen.eval a b TCGen.B = (c2811 a b) := rfl
theorem p9269 : (c2811 a b) * TCGen.eval a b TCGen.b = (c2810 a b) := tc_inv a b (p9268 a b)
theorem p9270 : (c2811 a b) * TCGen.eval a b TCGen.B = (c2806 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p8714 a b)) (p129 a b)) (p766 a b)) (p834 a b)) (p5610 a b)) (p9244 a b)) (p9260 a b)) (p9262 a b)) (p9264 a b)) (p9266 a b)) (p9268 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p135 a b)) (p8741 a b)) (p4521 a b)) (p9259 a b)) rfl
theorem p9271 : (c2806 a b) * TCGen.eval a b TCGen.b = (c2811 a b) := tc_inv a b (p9270 a b)
theorem p9272 : (c253 a b) * TCGen.eval a b TCGen.a = (c2812 a b) := rfl
theorem p9273 : (c2812 a b) * TCGen.eval a b TCGen.A = (c253 a b) := tc_inv a b (p9272 a b)
theorem p9274 : (c2812 a b) * TCGen.eval a b TCGen.b = (c2813 a b) := rfl
theorem p9276 : (c2813 a b) * TCGen.eval a b TCGen.a = (c2814 a b) := rfl
theorem p9277 : (c2814 a b) * TCGen.eval a b TCGen.A = (c2813 a b) := tc_inv a b (p9276 a b)
theorem p9278 : (c2814 a b) * TCGen.eval a b TCGen.B = (c2815 a b) := rfl
theorem p9279 : (c2815 a b) * TCGen.eval a b TCGen.b = (c2814 a b) := tc_inv a b (p9278 a b)
theorem p9280 : (c2815 a b) * TCGen.eval a b TCGen.a = (c2816 a b) := rfl
theorem p9281 : (c2816 a b) * TCGen.eval a b TCGen.A = (c2815 a b) := tc_inv a b (p9280 a b)
theorem p9282 : (c2816 a b) * TCGen.eval a b TCGen.b = (c2817 a b) := rfl
theorem p9283 : (c2817 a b) * TCGen.eval a b TCGen.B = (c2816 a b) := tc_inv a b (p9282 a b)
theorem p9284 : (c2817 a b) * TCGen.eval a b TCGen.a = (c2564 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p8714 a b)) (p464 a b)) (p466 a b)) (p664 a b)) (p9272 a b)) (p9274 a b)) (p9276 a b)) (p9278 a b)) (p9280 a b)) (p9282 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p135 a b)) (p8738 a b)) (p1582 a b)) (p1569 a b)) (p8403 a b)) rfl
theorem p9285 : (c2564 a b) * TCGen.eval a b TCGen.A = (c2817 a b) := tc_inv a b (p9284 a b)
theorem p9286 : (c2688 a b) * TCGen.eval a b TCGen.b = (c2818 a b) := rfl
theorem p9287 : (c2818 a b) * TCGen.eval a b TCGen.B = (c2688 a b) := tc_inv a b (p9286 a b)
theorem p9288 : (c2818 a b) * TCGen.eval a b TCGen.A = (c2819 a b) := rfl
theorem p9289 : (c2819 a b) * TCGen.eval a b TCGen.a = (c2818 a b) := tc_inv a b (p9288 a b)
theorem p9290 : (c2819 a b) * TCGen.eval a b TCGen.b = (c2820 a b) := rfl
theorem p9291 : (c2820 a b) * TCGen.eval a b TCGen.B = (c2819 a b) := tc_inv a b (p9290 a b)
theorem p9292 : (c2820 a b) * TCGen.eval a b TCGen.a = (c2821 a b) := rfl
theorem p9293 : (c2821 a b) * TCGen.eval a b TCGen.A = (c2820 a b) := tc_inv a b (p9292 a b)
theorem p9294 : (c2821 a b) * TCGen.eval a b TCGen.b = (c2822 a b) := rfl
theorem p9295 : (c2822 a b) * TCGen.eval a b TCGen.B = (c2821 a b) := tc_inv a b (p9294 a b)
theorem p9296 : (c2822 a b) * TCGen.eval a b TCGen.A = (c2823 a b) := rfl
theorem p9297 : (c2823 a b) * TCGen.eval a b TCGen.a = (c2822 a b) := tc_inv a b (p9296 a b)
theorem p9298 : (c2823 a b) * TCGen.eval a b TCGen.b = (c2717 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p8714 a b)) (p464 a b)) (p637 a b)) (p896 a b)) (p8911 a b)) (p9286 a b)) (p9288 a b)) (p9290 a b)) (p9292 a b)) (p9294 a b)) (p9296 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p8723 a b)) (p804 a b)) (p9019 a b)) (p9021 a b)) rfl
theorem p9299 : (c2717 a b) * TCGen.eval a b TCGen.B = (c2823 a b) := tc_inv a b (p9298 a b)
theorem p9300 : (c2649 a b) * TCGen.eval a b TCGen.b = (c2824 a b) := rfl
theorem p9301 : (c2824 a b) * TCGen.eval a b TCGen.B = (c2649 a b) := tc_inv a b (p9300 a b)
theorem p9302 : (c2824 a b) * TCGen.eval a b TCGen.A = (c2825 a b) := rfl
theorem p9303 : (c2825 a b) * TCGen.eval a b TCGen.a = (c2824 a b) := tc_inv a b (p9302 a b)
theorem p9304 : (c2825 a b) * TCGen.eval a b TCGen.B = (c2826 a b) := rfl
theorem p9305 : (c2826 a b) * TCGen.eval a b TCGen.b = (c2825 a b) := tc_inv a b (p9304 a b)
theorem p9306 : (c2826 a b) * TCGen.eval a b TCGen.a = (c2827 a b) := rfl
theorem p9307 : (c2827 a b) * TCGen.eval a b TCGen.A = (c2826 a b) := tc_inv a b (p9306 a b)
theorem p9308 : (c2827 a b) * TCGen.eval a b TCGen.b = (c2828 a b) := rfl
theorem p9309 : (c2828 a b) * TCGen.eval a b TCGen.B = (c2827 a b) := tc_inv a b (p9308 a b)
theorem p9310 : (c2828 a b) * TCGen.eval a b TCGen.A = (c2829 a b) := rfl
theorem p9311 : (c2829 a b) * TCGen.eval a b TCGen.a = (c2828 a b) := tc_inv a b (p9310 a b)
theorem p9312 : (c2829 a b) * TCGen.eval a b TCGen.B = (c2560 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p8714 a b)) (p464 a b)) (p637 a b)) (p886 a b)) (p8707 a b)) (p9300 a b)) (p9302 a b)) (p9304 a b)) (p9306 a b)) (p9308 a b)) (p9310 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p135 a b)) (p137 a b)) (p8779 a b)) (p8775 a b)) rfl
theorem p9313 : (c2560 a b) * TCGen.eval a b TCGen.b = (c2829 a b) := tc_inv a b (p9312 a b)
theorem p9314 : (c254 a b) * TCGen.eval a b TCGen.B = (c2830 a b) := rfl
theorem p9316 : (c2830 a b) * TCGen.eval a b TCGen.a = (c2831 a b) := rfl
theorem p9318 : (c2831 a b) * TCGen.eval a b TCGen.B = (c2832 a b) := rfl
theorem p9320 : (c2832 a b) * TCGen.eval a b TCGen.B = (c374 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p8714 a b)) (p127 a b)) (p123 a b)) (p647 a b)) (p466 a b)) (p664 a b)) (p666 a b)) (p9314 a b)) (p9316 a b)) (p9318 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c53 a b)) (p135 a b)) (p8741 a b)) (p1016 a b)) (p973 a b)) (p971 a b)) rfl
theorem p9321 : (c374 a b) * TCGen.eval a b TCGen.b = (c2832 a b) := tc_inv a b (p9320 a b)
theorem p9322 : (c2769 a b) * TCGen.eval a b TCGen.a = (c2833 a b) := rfl
theorem p9323 : (c2833 a b) * TCGen.eval a b TCGen.A = (c2769 a b) := tc_inv a b (p9322 a b)
theorem p9325 : (c2769 a b) * TCGen.eval a b TCGen.B = (c2834 a b) := rfl
theorem p9326 : (c2834 a b) * TCGen.eval a b TCGen.b = (c2769 a b) := tc_inv a b (p9325 a b)
theorem p9328 : (c865 a b) * TCGen.eval a b TCGen.B = (c2835 a b) := rfl
theorem p9329 : (c2835 a b) * TCGen.eval a b TCGen.b = (c865 a b) := tc_inv a b (p9328 a b)
theorem p9330 : (c2835 a b) * TCGen.eval a b TCGen.a = (c2607 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p137 a b)) (p8779 a b)) (p2532 a b)) (p9328 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p8741 a b)) (p4521 a b)) (p8600 a b)) rfl
theorem p9331 : (c2607 a b) * TCGen.eval a b TCGen.A = (c2835 a b) := tc_inv a b (p9330 a b)
theorem p9332 : (c1562 a b) * TCGen.eval a b TCGen.B = (c2836 a b) := rfl
theorem p9334 : (c2836 a b) * TCGen.eval a b TCGen.a = (c2837 a b) := rfl
theorem p9335 : (c2837 a b) * TCGen.eval a b TCGen.A = (c2836 a b) := tc_inv a b (p9334 a b)
theorem p9336 : (c2837 a b) * TCGen.eval a b TCGen.a = (c2811 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p137 a b)) (p139 a b)) (p1555 a b)) (p282 a b)) (p8793 a b)) (p9332 a b)) (p9334 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p8741 a b)) (p4521 a b)) (p9259 a b)) (p9271 a b)) rfl
theorem p9337 : (c2811 a b) * TCGen.eval a b TCGen.A = (c2837 a b) := tc_inv a b (p9336 a b)
theorem p9338 : (c2790 a b) * TCGen.eval a b TCGen.A = (c2838 a b) := rfl
theorem p9339 : (c2838 a b) * TCGen.eval a b TCGen.a = (c2790 a b) := tc_inv a b (p9338 a b)
theorem p9340 : (c2838 a b) * TCGen.eval a b TCGen.a = (c2783 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p137 a b)) (p8759 a b)) (p790 a b)) (p791 a b)) (p9215 a b)) (p9338 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p137 a b)) (p8779 a b)) (p8775 a b)) (p8776 a b)) (p9197 a b)) rfl
theorem p9341 : (c2790 a b) = (c2783 a b) := tc_col a b rfl (p9339 a b) (p9340 a b)
theorem p9342 : (c2783 a b) = (c2790 a b) := tc_sym (p9341 a b)
theorem p9343 : (c2790 a b) = (c2783 a b) := tc_sym (p9342 a b)
theorem p9344 : (c2783 a b) = (c2790 a b) := tc_sym (p9343 a b)
theorem p9345 : (c2783 a b) * TCGen.eval a b TCGen.A = (c2838 a b) := tc_cong a b (p9344 a b) (p9338 a b) rfl
theorem p9346 : (c2838 a b) * TCGen.eval a b TCGen.a = (c2783 a b) := tc_inv a b (p9345 a b)
theorem p9347 : (c2783 a b) = (c2790 a b) := tc_sym (p9343 a b)
theorem p9348 : (c2784 a b) = (c299 a b) := tc_col a b (p9347 a b) (p9199 a b) (p9216 a b)
theorem p9349 : (c299 a b) = (c2784 a b) := tc_sym (p9348 a b)
theorem p9350 : (c2784 a b) = (c299 a b) := tc_sym (p9349 a b)
theorem p9351 : (c299 a b) = (c2784 a b) := tc_sym (p9350 a b)
theorem p9352 : (c2706 a b) = (c2785 a b) := tc_col a b (p9351 a b) (p8987 a b) (p9201 a b)
theorem p9353 : (c2785 a b) = (c2706 a b) := tc_sym (p9352 a b)
theorem p9354 : (c299 a b) = (c2784 a b) := tc_sym (p9350 a b)
theorem p9355 : (c299 a b) * TCGen.eval a b TCGen.b = (c2783 a b) := tc_cong a b (p9354 a b) (p9200 a b) rfl
theorem p9356 : (c2783 a b) * TCGen.eval a b TCGen.B = (c299 a b) := tc_inv a b (p9355 a b)
theorem p9357 : (c2706 a b) = (c2785 a b) := tc_sym (p9353 a b)
theorem p9358 : (c2789 a b) = (c2786 a b) := tc_col a b (p9357 a b) (p9212 a b) (p9203 a b)
theorem p9359 : (c2786 a b) = (c2789 a b) := tc_sym (p9358 a b)
theorem p9360 : (c2789 a b) = (c2786 a b) := tc_sym (p9359 a b)
theorem p9361 : (c2786 a b) = (c2789 a b) := tc_sym (p9360 a b)
theorem p9362 : (c2786 a b) * TCGen.eval a b TCGen.b = (c2706 a b) := tc_cong a b (p9361 a b) (p9213 a b) rfl
theorem p9363 : (c2706 a b) * TCGen.eval a b TCGen.B = (c2786 a b) := tc_inv a b (p9362 a b)
theorem p9364 : (c2783 a b) * TCGen.eval a b TCGen.a = (c2839 a b) := rfl
theorem p9365 : (c2839 a b) * TCGen.eval a b TCGen.A = (c2783 a b) := tc_inv a b (p9364 a b)
theorem p9366 : (c2839 a b) * TCGen.eval a b TCGen.b = (c2840 a b) := rfl
theorem p9367 : (c2840 a b) * TCGen.eval a b TCGen.B = (c2839 a b) := tc_inv a b (p9366 a b)
theorem p9368 : (c2840 a b) * TCGen.eval a b TCGen.b = (c2841 a b) := rfl
theorem p9369 : (c2841 a b) * TCGen.eval a b TCGen.B = (c2840 a b) := tc_inv a b (p9368 a b)
theorem p9370 : (c2841 a b) * TCGen.eval a b TCGen.a = (c2834 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p137 a b)) (p8759 a b)) (p9355 a b)) (p9364 a b)) (p9366 a b)) (p9368 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p136 a b)) (p8723 a b)) (p973 a b)) (p9167 a b)) (p9325 a b)) rfl
theorem p9371 : (c2834 a b) * TCGen.eval a b TCGen.A = (c2841 a b) := tc_inv a b (p9370 a b)
theorem p9372 : (c2839 a b) * TCGen.eval a b TCGen.B = (c2842 a b) := rfl
theorem p9373 : (c2842 a b) * TCGen.eval a b TCGen.b = (c2839 a b) := tc_inv a b (p9372 a b)
theorem p9374 : (c2842 a b) * TCGen.eval a b TCGen.B = (c2843 a b) := rfl
theorem p9375 : (c2843 a b) * TCGen.eval a b TCGen.b = (c2842 a b) := tc_inv a b (p9374 a b)
theorem p9376 : (c2843 a b) * TCGen.eval a b TCGen.a = (c2832 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p137 a b)) (p8779 a b)) (p9197 a b)) (p9364 a b)) (p9372 a b)) (p9374 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p8741 a b)) (p1016 a b)) (p973 a b)) (p971 a b)) (p9321 a b)) rfl
theorem p9377 : (c2832 a b) * TCGen.eval a b TCGen.A = (c2843 a b) := tc_inv a b (p9376 a b)
theorem p9378 : (c875 a b) * TCGen.eval a b TCGen.a = (c2844 a b) := rfl
theorem p9379 : (c2844 a b) * TCGen.eval a b TCGen.A = (c875 a b) := tc_inv a b (p9378 a b)
theorem p9380 : (c2844 a b) * TCGen.eval a b TCGen.B = (c2845 a b) := rfl
theorem p9382 : (c2845 a b) * TCGen.eval a b TCGen.a = (c2846 a b) := rfl
theorem p9384 : (c2846 a b) * TCGen.eval a b TCGen.a = (c2847 a b) := rfl
theorem p9385 : (c2847 a b) * TCGen.eval a b TCGen.A = (c2846 a b) := tc_inv a b (p9384 a b)
theorem p9386 : (c2847 a b) * TCGen.eval a b TCGen.a = (c2848 a b) := rfl
theorem p9387 : (c2848 a b) * TCGen.eval a b TCGen.A = (c2847 a b) := tc_inv a b (p9386 a b)
theorem p9388 : (c2848 a b) * TCGen.eval a b TCGen.B = (c2849 a b) := rfl
theorem p9389 : (c2849 a b) * TCGen.eval a b TCGen.b = (c2848 a b) := tc_inv a b (p9388 a b)
theorem p9390 : (c2849 a b) * TCGen.eval a b TCGen.a = (c2806 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p137 a b)) (p139 a b)) (p141 a b)) (p1582 a b)) (p1591 a b)) (p2559 a b)) (p9378 a b)) (p9380 a b)) (p9382 a b)) (p9384 a b)) (p9386 a b)) (p9388 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p8741 a b)) (p4521 a b)) (p9259 a b)) rfl
theorem p9391 : (c2806 a b) * TCGen.eval a b TCGen.A = (c2849 a b) := tc_inv a b (p9390 a b)
theorem p9392 : (c525 a b) * TCGen.eval a b TCGen.b = (c2850 a b) := rfl
theorem p9393 : (c2850 a b) * TCGen.eval a b TCGen.B = (c525 a b) := tc_inv a b (p9392 a b)
theorem p9394 : (c2850 a b) * TCGen.eval a b TCGen.A = (c2851 a b) := rfl
theorem p9395 : (c2851 a b) * TCGen.eval a b TCGen.a = (c2850 a b) := tc_inv a b (p9394 a b)
theorem p9396 : (c2850 a b) * TCGen.eval a b TCGen.a = (c2852 a b) := rfl
theorem p9397 : (c2852 a b) * TCGen.eval a b TCGen.A = (c2850 a b) := tc_inv a b (p9396 a b)
theorem p9398 : (c2852 a b) * TCGen.eval a b TCGen.b = (c2560 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p137 a b)) (p139 a b)) (p1552 a b)) (p4709 a b)) (p4708 a b)) (p1468 a b)) (p9392 a b)) (p9394 a b)) (p9395 a b)) (p9396 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p137 a b)) (p8779 a b)) (p8775 a b)) (p8389 a b)) (p8388 a b)) rfl
theorem p9399 : (c2560 a b) * TCGen.eval a b TCGen.B = (c2852 a b) := tc_inv a b (p9398 a b)
theorem p9400 : (c2598 a b) * TCGen.eval a b TCGen.a = (c2853 a b) := rfl
theorem p9401 : (c2853 a b) * TCGen.eval a b TCGen.A = (c2598 a b) := tc_inv a b (p9400 a b)
theorem p9402 : (c2853 a b) * TCGen.eval a b TCGen.a = (c2854 a b) := rfl
theorem p9403 : (c2854 a b) * TCGen.eval a b TCGen.A = (c2853 a b) := tc_inv a b (p9402 a b)
theorem p9404 : (c2854 a b) * TCGen.eval a b TCGen.b = (c2855 a b) := rfl
theorem p9405 : (c2855 a b) * TCGen.eval a b TCGen.B = (c2854 a b) := tc_inv a b (p9404 a b)
theorem p9406 : (c2855 a b) * TCGen.eval a b TCGen.b = (c2856 a b) := rfl
theorem p9407 : (c2856 a b) * TCGen.eval a b TCGen.B = (c2855 a b) := tc_inv a b (p9406 a b)
theorem p9408 : (c2856 a b) * TCGen.eval a b TCGen.a = (c2857 a b) := rfl
theorem p9409 : (c2857 a b) * TCGen.eval a b TCGen.A = (c2856 a b) := tc_inv a b (p9408 a b)
theorem p9410 : (c2857 a b) * TCGen.eval a b TCGen.a = (c2858 a b) := rfl
theorem p9411 : (c2858 a b) * TCGen.eval a b TCGen.A = (c2857 a b) := tc_inv a b (p9410 a b)
theorem p9412 : (c2858 a b) * TCGen.eval a b TCGen.b = (c2792 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p137 a b)) (p139 a b)) (p1552 a b)) (p8483 a b)) (p9400 a b)) (p9402 a b)) (p9404 a b)) (p9406 a b)) (p9408 a b)) (p9410 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p136 a b)) (p8723 a b)) (p973 a b)) (p9164 a b)) (p9223 a b)) rfl
theorem p9413 : (c2792 a b) * TCGen.eval a b TCGen.B = (c2858 a b) := tc_inv a b (p9412 a b)
theorem p9414 : (c110 a b) * TCGen.eval a b TCGen.a = (c301 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p137 a b)) (p139 a b)) (p1555 a b)) (p1618 a b)) (p1617 a b)) (p282 a b)) (p280 a b)) (p278 a b)) (p277 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p137 a b)) (p8759 a b)) (p790 a b)) (p9243 a b)) (p9242 a b)) (p792 a b)) rfl
theorem p9415 : (c301 a b) * TCGen.eval a b TCGen.A = (c110 a b) := tc_inv a b (p9414 a b)
theorem p9416 : (c2599 a b) * TCGen.eval a b TCGen.a = (c2859 a b) := rfl
theorem p9418 : (c2859 a b) * TCGen.eval a b TCGen.a = (c2860 a b) := rfl
theorem p9420 : (c2860 a b) * TCGen.eval a b TCGen.B = (c2861 a b) := rfl
theorem p9422 : (c2861 a b) * TCGen.eval a b TCGen.B = (c2862 a b) := rfl
theorem p9423 : (c2862 a b) * TCGen.eval a b TCGen.b = (c2861 a b) := tc_inv a b (p9422 a b)
theorem p9424 : (c2862 a b) * TCGen.eval a b TCGen.a = (c2863 a b) := rfl
theorem p9425 : (c2863 a b) * TCGen.eval a b TCGen.A = (c2862 a b) := tc_inv a b (p9424 a b)
theorem p9426 : (c2863 a b) * TCGen.eval a b TCGen.a = (c2864 a b) := rfl
theorem p9427 : (c2864 a b) * TCGen.eval a b TCGen.A = (c2863 a b) := tc_inv a b (p9426 a b)
theorem p9428 : (c2864 a b) * TCGen.eval a b TCGen.B = (c2865 a b) := rfl
theorem p9429 : (c2865 a b) * TCGen.eval a b TCGen.b = (c2864 a b) := tc_inv a b (p9428 a b)
theorem p9430 : (c2865 a b) * TCGen.eval a b TCGen.B = (c2771 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p137 a b)) (p139 a b)) (p1555 a b)) (p8484 a b)) (p9416 a b)) (p9418 a b)) (p9420 a b)) (p9422 a b)) (p9424 a b)) (p9426 a b)) (p9428 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p8741 a b)) (p1016 a b)) (p973 a b)) (p9164 a b)) rfl
theorem p9431 : (c2771 a b) * TCGen.eval a b TCGen.b = (c2865 a b) := tc_inv a b (p9430 a b)
theorem p9432 : (c2786 a b) * TCGen.eval a b TCGen.a = (c2866 a b) := rfl
theorem p9434 : (c2866 a b) * TCGen.eval a b TCGen.b = (c2867 a b) := rfl
theorem p9436 : (c2867 a b) * TCGen.eval a b TCGen.a = (c2868 a b) := rfl
theorem p9438 : (c2868 a b) * TCGen.eval a b TCGen.B = (c2869 a b) := rfl
theorem p9439 : (c2869 a b) * TCGen.eval a b TCGen.b = (c2868 a b) := tc_inv a b (p9438 a b)
theorem p9440 : (c2869 a b) * TCGen.eval a b TCGen.a = (c2870 a b) := rfl
theorem p9441 : (c2870 a b) * TCGen.eval a b TCGen.A = (c2869 a b) := tc_inv a b (p9440 a b)
theorem p9442 : (c2870 a b) * TCGen.eval a b TCGen.b = (c2871 a b) := rfl
theorem p9443 : (c2871 a b) * TCGen.eval a b TCGen.B = (c2870 a b) := tc_inv a b (p9442 a b)
theorem p9444 : (c2871 a b) * TCGen.eval a b TCGen.a = (c2872 a b) := rfl
theorem p9445 : (c2872 a b) * TCGen.eval a b TCGen.A = (c2871 a b) := tc_inv a b (p9444 a b)
theorem p9446 : (c2872 a b) * TCGen.eval a b TCGen.B = (c1383 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p137 a b)) (p8759 a b)) (p8987 a b)) (p9363 a b)) (p9432 a b)) (p9434 a b)) (p9436 a b)) (p9438 a b)) (p9440 a b)) (p9442 a b)) (p9444 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p8741 a b)) (p4521 a b)) (p8596 a b)) (p4137 a b)) rfl
theorem p9447 : (c1383 a b) * TCGen.eval a b TCGen.b = (c2872 a b) := tc_inv a b (p9446 a b)
theorem p9448 : (c300 a b) * TCGen.eval a b TCGen.B = (c2873 a b) := rfl
theorem p9449 : (c2873 a b) * TCGen.eval a b TCGen.b = (c300 a b) := tc_inv a b (p9448 a b)
theorem p9450 : (c2873 a b) * TCGen.eval a b TCGen.a = (c2874 a b) := rfl
theorem p9451 : (c2874 a b) * TCGen.eval a b TCGen.A = (c2873 a b) := tc_inv a b (p9450 a b)
theorem p9452 : (c2874 a b) * TCGen.eval a b TCGen.b = (c2875 a b) := rfl
theorem p9453 : (c2875 a b) * TCGen.eval a b TCGen.B = (c2874 a b) := tc_inv a b (p9452 a b)
theorem p9454 : (c2875 a b) * TCGen.eval a b TCGen.A = (c2876 a b) := rfl
theorem p9456 : (c2876 a b) * TCGen.eval a b TCGen.B = (c2877 a b) := rfl
theorem p9458 : (c2877 a b) * TCGen.eval a b TCGen.a = (c2878 a b) := rfl
theorem p9460 : (c2878 a b) * TCGen.eval a b TCGen.b = (c2879 a b) := rfl
theorem p9462 : (c2879 a b) * TCGen.eval a b TCGen.A = (c2880 a b) := rfl
theorem p9464 : (c2880 a b) * TCGen.eval a b TCGen.B = (c2881 a b) := rfl
theorem p9466 : (c2881 a b) * TCGen.eval a b TCGen.a = (c2391 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p137 a b)) (p8759 a b)) (p790 a b)) (p9448 a b)) (p9450 a b)) (p9452 a b)) (p9454 a b)) (p9456 a b)) (p9458 a b)) (p9460 a b)) (p9462 a b)) (p9464 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p8741 a b)) (p7662 a b)) (p7664 a b)) rfl
theorem p9468 : (c2772 a b) * TCGen.eval a b TCGen.b = (c2882 a b) := rfl
theorem p9469 : (c2882 a b) * TCGen.eval a b TCGen.B = (c2772 a b) := tc_inv a b (p9468 a b)
theorem p9470 : (c2882 a b) * TCGen.eval a b TCGen.b = (c2835 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p137 a b)) (p8759 a b)) (p9355 a b)) (p9198 a b)) (p2532 a b)) (p9169 a b)) (p9468 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c54 a b)) (p136 a b)) (p8723 a b)) (p1017 a b)) (p4521 a b)) (p8596 a b)) (p4136 a b)) (p8597 a b)) (p9331 a b)) rfl
theorem p9471 : (c2835 a b) * TCGen.eval a b TCGen.B = (c2882 a b) := tc_inv a b (p9470 a b)
theorem p9472 : (c2607 a b) * TCGen.eval a b TCGen.a = (c2883 a b) := rfl
theorem p9473 : (c2883 a b) * TCGen.eval a b TCGen.A = (c2607 a b) := tc_inv a b (p9472 a b)
theorem p9475 : (c880 a b) * TCGen.eval a b TCGen.a = (c2884 a b) := rfl
theorem p9476 : (c2884 a b) * TCGen.eval a b TCGen.A = (c880 a b) := tc_inv a b (p9475 a b)
theorem p9477 : (c2884 a b) * TCGen.eval a b TCGen.a = (c2885 a b) := rfl
theorem p9478 : (c2885 a b) * TCGen.eval a b TCGen.A = (c2884 a b) := tc_inv a b (p9477 a b)
theorem p9479 : (c2885 a b) * TCGen.eval a b TCGen.B = (c2799 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p139 a b)) (p141 a b)) (p1582 a b)) (p1591 a b)) (p2559 a b)) (p2571 a b)) (p9475 a b)) (p9477 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p8759 a b)) (p790 a b)) (p9243 a b)) rfl
theorem p9480 : (c2799 a b) * TCGen.eval a b TCGen.b = (c2885 a b) := tc_inv a b (p9479 a b)
theorem p9481 : (c2598 a b) * TCGen.eval a b TCGen.A = (c2886 a b) := rfl
theorem p9482 : (c2886 a b) * TCGen.eval a b TCGen.a = (c2598 a b) := tc_inv a b (p9481 a b)
theorem p9483 : (c2886 a b) * TCGen.eval a b TCGen.a = (c2599 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p139 a b)) (p1552 a b)) (p4709 a b)) (p4708 a b)) (p8483 a b)) (p9481 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p139 a b)) (p1555 a b)) (p1618 a b)) (p1617 a b)) (p8484 a b)) rfl
theorem p9484 : (c2598 a b) = (c2599 a b) := tc_col a b rfl (p9482 a b) (p9483 a b)
theorem p9485 : (c2599 a b) = (c2598 a b) := tc_sym (p9484 a b)
theorem p9486 : (c2598 a b) = (c2599 a b) := tc_sym (p9485 a b)
theorem p9487 : (c2853 a b) = (c2859 a b) := tc_col a b (p9486 a b) (p9400 a b) (p9416 a b)
theorem p9488 : (c2859 a b) = (c2853 a b) := tc_sym (p9487 a b)
theorem p9489 : (c2598 a b) = (c2599 a b) := tc_sym (p9485 a b)
theorem p9490 : (c2597 a b) = (c112 a b) := tc_col a b (p9489 a b) (p8481 a b) (p8485 a b)
theorem p9491 : (c112 a b) = (c2597 a b) := tc_sym (p9490 a b)
theorem p9492 : (c2597 a b) = (c112 a b) := tc_sym (p9491 a b)
theorem p9493 : (c2853 a b) = (c2859 a b) := tc_sym (p9488 a b)
theorem p9494 : (c2854 a b) = (c2860 a b) := tc_col a b (p9493 a b) (p9402 a b) (p9418 a b)
theorem p9495 : (c2860 a b) = (c2854 a b) := tc_sym (p9494 a b)
theorem p9496 : (c112 a b) = (c2597 a b) := tc_sym (p9492 a b)
theorem p9497 : (c551 a b) = (c2596 a b) := tc_col a b (p9496 a b) (p1618 a b) (p8479 a b)
theorem p9498 : (c2596 a b) = (c551 a b) := tc_sym (p9497 a b)
theorem p9499 : (c112 a b) = (c2597 a b) := tc_sym (p9492 a b)
theorem p9500 : (c112 a b) * TCGen.eval a b TCGen.B = (c2598 a b) := tc_cong a b (p9499 a b) (p8480 a b) rfl
theorem p9501 : (c2598 a b) * TCGen.eval a b TCGen.b = (c112 a b) := tc_inv a b (p9500 a b)
theorem p9502 : (c2854 a b) = (c2860 a b) := tc_sym (p9495 a b)
theorem p9503 : (c2854 a b) * TCGen.eval a b TCGen.B = (c2861 a b) := tc_cong a b (p9502 a b) (p9420 a b) rfl
theorem p9504 : (c2861 a b) * TCGen.eval a b TCGen.b = (c2854 a b) := tc_inv a b (p9503 a b)
theorem p9505 : (c551 a b) = (c2596 a b) := tc_sym (p9498 a b)
theorem p9506 : (c1466 a b) = (c1470 a b) := tc_col a b (p9505 a b) (p4439 a b) (p8477 a b)
theorem p9507 : (c1470 a b) = (c1466 a b) := tc_sym (p9506 a b)
theorem p9508 : (c1466 a b) = (c1470 a b) := tc_sym (p9507 a b)
theorem p9509 : (c1467 a b) = (c1471 a b) := tc_col a b (p9508 a b) (p4441 a b) (p4451 a b)
theorem p9510 : (c1471 a b) = (c1467 a b) := tc_sym (p9509 a b)
theorem p9511 : (c1466 a b) = (c1470 a b) := tc_sym (p9507 a b)
theorem p9512 : (c1466 a b) * TCGen.eval a b TCGen.b = (c1469 a b) := tc_cong a b (p9511 a b) (p4450 a b) rfl
theorem p9513 : (c1469 a b) * TCGen.eval a b TCGen.B = (c1466 a b) := tc_inv a b (p9512 a b)
theorem p9514 : (c1467 a b) = (c1471 a b) := tc_sym (p9510 a b)
theorem p9515 : (c1467 a b) * TCGen.eval a b TCGen.B = (c1472 a b) := tc_cong a b (p9514 a b) (p4453 a b) rfl
theorem p9516 : (c1472 a b) * TCGen.eval a b TCGen.b = (c1467 a b) := tc_inv a b (p9515 a b)
theorem p9517 : (c2853 a b) * TCGen.eval a b TCGen.b = (c2887 a b) := rfl
theorem p9518 : (c2887 a b) * TCGen.eval a b TCGen.B = (c2853 a b) := tc_inv a b (p9517 a b)
theorem p9519 : (c2887 a b) * TCGen.eval a b TCGen.b = (c2888 a b) := rfl
theorem p9520 : (c2888 a b) * TCGen.eval a b TCGen.B = (c2887 a b) := tc_inv a b (p9519 a b)
theorem p9521 : (c2888 a b) * TCGen.eval a b TCGen.a = (c2889 a b) := rfl
theorem p9522 : (c2889 a b) * TCGen.eval a b TCGen.A = (c2888 a b) := tc_inv a b (p9521 a b)
theorem p9523 : (c2889 a b) * TCGen.eval a b TCGen.b = (c2890 a b) := rfl
theorem p9524 : (c2890 a b) * TCGen.eval a b TCGen.B = (c2889 a b) := tc_inv a b (p9523 a b)
theorem p9525 : (c2890 a b) * TCGen.eval a b TCGen.b = (c2838 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p139 a b)) (p1552 a b)) (p8483 a b)) (p9400 a b)) (p9517 a b)) (p9519 a b)) (p9521 a b)) (p9523 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p8779 a b)) (p9197 a b)) (p9345 a b)) rfl
theorem p9526 : (c2838 a b) * TCGen.eval a b TCGen.B = (c2890 a b) := tc_inv a b (p9525 a b)
theorem p9527 : (c2853 a b) * TCGen.eval a b TCGen.B = (c2891 a b) := rfl
theorem p9528 : (c2891 a b) * TCGen.eval a b TCGen.b = (c2853 a b) := tc_inv a b (p9527 a b)
theorem p9529 : (c2891 a b) * TCGen.eval a b TCGen.B = (c2892 a b) := rfl
theorem p9530 : (c2892 a b) * TCGen.eval a b TCGen.b = (c2891 a b) := tc_inv a b (p9529 a b)
theorem p9531 : (c2892 a b) * TCGen.eval a b TCGen.a = (c2893 a b) := rfl
theorem p9532 : (c2893 a b) * TCGen.eval a b TCGen.A = (c2892 a b) := tc_inv a b (p9531 a b)
theorem p9533 : (c2893 a b) * TCGen.eval a b TCGen.B = (c2894 a b) := rfl
theorem p9534 : (c2894 a b) * TCGen.eval a b TCGen.b = (c2893 a b) := tc_inv a b (p9533 a b)
theorem p9535 : (c2894 a b) * TCGen.eval a b TCGen.B = (c2838 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p139 a b)) (p1555 a b)) (p9500 a b)) (p9400 a b)) (p9527 a b)) (p9529 a b)) (p9531 a b)) (p9533 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p8759 a b)) (p9355 a b)) (p9345 a b)) rfl
theorem p9536 : (c2838 a b) * TCGen.eval a b TCGen.b = (c2894 a b) := tc_inv a b (p9535 a b)
theorem p9537 : (c2709 a b) * TCGen.eval a b TCGen.a = (c2895 a b) := rfl
theorem p9538 : (c2895 a b) * TCGen.eval a b TCGen.A = (c2709 a b) := tc_inv a b (p9537 a b)
theorem p9539 : (c2895 a b) * TCGen.eval a b TCGen.b = (c2896 a b) := rfl
theorem p9540 : (c2896 a b) * TCGen.eval a b TCGen.B = (c2895 a b) := tc_inv a b (p9539 a b)
theorem p9541 : (c2896 a b) * TCGen.eval a b TCGen.a = (c2897 a b) := rfl
theorem p9542 : (c2897 a b) * TCGen.eval a b TCGen.A = (c2896 a b) := tc_inv a b (p9541 a b)
theorem p9543 : (c2897 a b) * TCGen.eval a b TCGen.a = (c2898 a b) := rfl
theorem p9544 : (c2898 a b) * TCGen.eval a b TCGen.A = (c2897 a b) := tc_inv a b (p9543 a b)
theorem p9545 : (c2898 a b) * TCGen.eval a b TCGen.a = (c2899 a b) := rfl
theorem p9546 : (c2899 a b) * TCGen.eval a b TCGen.A = (c2898 a b) := tc_inv a b (p9545 a b)
theorem p9547 : (c2899 a b) * TCGen.eval a b TCGen.b = (c2900 a b) := rfl
theorem p9548 : (c2900 a b) * TCGen.eval a b TCGen.B = (c2899 a b) := tc_inv a b (p9547 a b)
theorem p9549 : (c2900 a b) * TCGen.eval a b TCGen.a = (c2559 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p139 a b)) (p141 a b)) (p8739 a b)) (p8741 a b)) (p7662 a b)) (p9003 a b)) (p9537 a b)) (p9539 a b)) (p9541 a b)) (p9543 a b)) (p9545 a b)) (p9547 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p8779 a b)) (p8775 a b)) (p8389 a b)) rfl
theorem p9550 : (c2559 a b) * TCGen.eval a b TCGen.A = (c2900 a b) := tc_inv a b (p9549 a b)
theorem p9551 : (c755 a b) * TCGen.eval a b TCGen.b = (c2901 a b) := rfl
theorem p9552 : (c2901 a b) * TCGen.eval a b TCGen.B = (c755 a b) := tc_inv a b (p9551 a b)
theorem p9553 : (c2901 a b) * TCGen.eval a b TCGen.a = (c2902 a b) := rfl
theorem p9555 : (c2902 a b) * TCGen.eval a b TCGen.a = (c2903 a b) := rfl
theorem p9556 : (c2903 a b) * TCGen.eval a b TCGen.A = (c2902 a b) := tc_inv a b (p9555 a b)
theorem p9557 : (c2903 a b) * TCGen.eval a b TCGen.b = (c2904 a b) := rfl
theorem p9558 : (c2904 a b) * TCGen.eval a b TCGen.B = (c2903 a b) := tc_inv a b (p9557 a b)
theorem p9559 : (c2904 a b) * TCGen.eval a b TCGen.b = (c2905 a b) := rfl
theorem p9560 : (c2905 a b) * TCGen.eval a b TCGen.B = (c2904 a b) := tc_inv a b (p9559 a b)
theorem p9561 : (c2905 a b) * TCGen.eval a b TCGen.a = (c2838 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p139 a b)) (p141 a b)) (p1546 a b)) (p1006 a b)) (p7375 a b)) (p1385 a b)) (p2354 a b)) (p9551 a b)) (p9553 a b)) (p9555 a b)) (p9557 a b)) (p9559 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p8779 a b)) (p9197 a b)) (p9345 a b)) rfl
theorem p9562 : (c2838 a b) * TCGen.eval a b TCGen.A = (c2905 a b) := tc_inv a b (p9561 a b)
theorem p9563 : (c1075 a b) * TCGen.eval a b TCGen.B = (c1542 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p139 a b)) (p141 a b)) (p1582 a b)) (p1569 a b)) (p1570 a b)) (p1591 a b)) (p1599 a b)) (p3156 a b)) (p3157 a b)) (p3186 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p139 a b)) (p1552 a b)) (p4709 a b)) (p9227 a b)) (p9226 a b)) rfl
theorem p9564 : (c1542 a b) * TCGen.eval a b TCGen.b = (c1075 a b) := tc_inv a b (p9563 a b)
theorem p9565 : (c494 a b) * TCGen.eval a b TCGen.B = (c2906 a b) := rfl
theorem p9566 : (c2906 a b) * TCGen.eval a b TCGen.b = (c494 a b) := tc_inv a b (p9565 a b)
theorem p9567 : (c2906 a b) * TCGen.eval a b TCGen.B = (c2907 a b) := rfl
theorem p9568 : (c2907 a b) * TCGen.eval a b TCGen.b = (c2906 a b) := tc_inv a b (p9567 a b)
theorem p9569 : (c2907 a b) * TCGen.eval a b TCGen.a = (c2908 a b) := rfl
theorem p9571 : (c2908 a b) * TCGen.eval a b TCGen.a = (c2909 a b) := rfl
theorem p9573 : (c2909 a b) * TCGen.eval a b TCGen.B = (c2910 a b) := rfl
theorem p9575 : (c2910 a b) * TCGen.eval a b TCGen.B = (c2905 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p139 a b)) (p141 a b)) (p1582 a b)) (p1009 a b)) (p7375 a b)) (p1385 a b)) (p9565 a b)) (p9567 a b)) (p9569 a b)) (p9571 a b)) (p9573 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p8759 a b)) (p9355 a b)) (p9345 a b)) (p9562 a b)) rfl
theorem p9576 : (c2905 a b) * TCGen.eval a b TCGen.b = (c2910 a b) := tc_inv a b (p9575 a b)
theorem p9577 : (c524 a b) * TCGen.eval a b TCGen.a = (c2911 a b) := rfl
theorem p9578 : (c2911 a b) * TCGen.eval a b TCGen.A = (c524 a b) := tc_inv a b (p9577 a b)
theorem p9579 : (c2911 a b) * TCGen.eval a b TCGen.b = (c2912 a b) := rfl
theorem p9581 : (c2912 a b) * TCGen.eval a b TCGen.a = (c2913 a b) := rfl
theorem p9583 : (c2913 a b) * TCGen.eval a b TCGen.B = (c2914 a b) := rfl
theorem p9584 : (c2914 a b) * TCGen.eval a b TCGen.b = (c2913 a b) := tc_inv a b (p9583 a b)
theorem p9585 : (c2914 a b) * TCGen.eval a b TCGen.a = (c2915 a b) := rfl
theorem p9587 : (c2915 a b) * TCGen.eval a b TCGen.b = (c2916 a b) := rfl
theorem p9589 : (c2916 a b) * TCGen.eval a b TCGen.a = (c2917 a b) := rfl
theorem p9590 : (c2917 a b) * TCGen.eval a b TCGen.A = (c2916 a b) := tc_inv a b (p9589 a b)
theorem p9591 : (c2917 a b) * TCGen.eval a b TCGen.B = (c2918 a b) := rfl
theorem p9592 : (c2918 a b) * TCGen.eval a b TCGen.b = (c2917 a b) := tc_inv a b (p9591 a b)
theorem p9593 : (c2918 a b) * TCGen.eval a b TCGen.a = (c2873 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p139 a b)) (p1552 a b)) (p1468 a b)) (p1466 a b)) (p9577 a b)) (p9579 a b)) (p9581 a b)) (p9583 a b)) (p9585 a b)) (p9587 a b)) (p9589 a b)) (p9591 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p8759 a b)) (p790 a b)) (p9448 a b)) rfl
theorem p9594 : (c2873 a b) * TCGen.eval a b TCGen.A = (c2918 a b) := tc_inv a b (p9593 a b)
theorem p9595 : (c1075 a b) * TCGen.eval a b TCGen.a = (c2919 a b) := rfl
theorem p9596 : (c2919 a b) * TCGen.eval a b TCGen.A = (c1075 a b) := tc_inv a b (p9595 a b)
theorem p9597 : (c2919 a b) * TCGen.eval a b TCGen.b = (c2920 a b) := rfl
theorem p9599 : (c2920 a b) * TCGen.eval a b TCGen.A = (c2921 a b) := rfl
theorem p9600 : (c2921 a b) * TCGen.eval a b TCGen.a = (c2920 a b) := tc_inv a b (p9599 a b)
theorem p9601 : (c2921 a b) * TCGen.eval a b TCGen.b = (c2922 a b) := rfl
theorem p9602 : (c2922 a b) * TCGen.eval a b TCGen.B = (c2921 a b) := tc_inv a b (p9601 a b)
theorem p9603 : (c2922 a b) * TCGen.eval a b TCGen.a = (c2923 a b) := rfl
theorem p9604 : (c2923 a b) * TCGen.eval a b TCGen.A = (c2922 a b) := tc_inv a b (p9603 a b)
theorem p9605 : (c2923 a b) * TCGen.eval a b TCGen.b = (c2924 a b) := rfl
theorem p9606 : (c2924 a b) * TCGen.eval a b TCGen.B = (c2923 a b) := tc_inv a b (p9605 a b)
theorem p9607 : (c2924 a b) * TCGen.eval a b TCGen.A = (c2925 a b) := rfl
theorem p9608 : (c2925 a b) * TCGen.eval a b TCGen.a = (c2924 a b) := tc_inv a b (p9607 a b)
theorem p9609 : (c2925 a b) * TCGen.eval a b TCGen.b = (c2926 a b) := rfl
theorem p9610 : (c2926 a b) * TCGen.eval a b TCGen.B = (c2925 a b) := tc_inv a b (p9609 a b)
theorem p9611 : (c2926 a b) * TCGen.eval a b TCGen.a = (c2835 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p139 a b)) (p1552 a b)) (p4709 a b)) (p9564 a b)) (p9595 a b)) (p9597 a b)) (p9599 a b)) (p9601 a b)) (p9603 a b)) (p9605 a b)) (p9607 a b)) (p9609 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p8779 a b)) (p2532 a b)) (p9328 a b)) rfl
theorem p9612 : (c2835 a b) * TCGen.eval a b TCGen.A = (c2926 a b) := tc_inv a b (p9611 a b)
theorem p9613 : (c1541 a b) * TCGen.eval a b TCGen.a = (c2927 a b) := rfl
theorem p9614 : (c2927 a b) * TCGen.eval a b TCGen.A = (c1541 a b) := tc_inv a b (p9613 a b)
theorem p9615 : (c2927 a b) * TCGen.eval a b TCGen.b = (c2928 a b) := rfl
theorem p9616 : (c2928 a b) * TCGen.eval a b TCGen.B = (c2927 a b) := tc_inv a b (p9615 a b)
theorem p9617 : (c2928 a b) * TCGen.eval a b TCGen.A = (c2929 a b) := rfl
theorem p9618 : (c2929 a b) * TCGen.eval a b TCGen.a = (c2928 a b) := tc_inv a b (p9617 a b)
theorem p9619 : (c2929 a b) * TCGen.eval a b TCGen.B = (c2930 a b) := rfl
theorem p9620 : (c2930 a b) * TCGen.eval a b TCGen.b = (c2929 a b) := tc_inv a b (p9619 a b)
theorem p9621 : (c2930 a b) * TCGen.eval a b TCGen.a = (c2931 a b) := rfl
theorem p9622 : (c2931 a b) * TCGen.eval a b TCGen.A = (c2930 a b) := tc_inv a b (p9621 a b)
theorem p9623 : (c2931 a b) * TCGen.eval a b TCGen.b = (c2932 a b) := rfl
theorem p9624 : (c2932 a b) * TCGen.eval a b TCGen.B = (c2931 a b) := tc_inv a b (p9623 a b)
theorem p9625 : (c2932 a b) * TCGen.eval a b TCGen.A = (c2933 a b) := rfl
theorem p9626 : (c2933 a b) * TCGen.eval a b TCGen.a = (c2932 a b) := tc_inv a b (p9625 a b)
theorem p9627 : (c2933 a b) * TCGen.eval a b TCGen.B = (c2934 a b) := rfl
theorem p9628 : (c2934 a b) * TCGen.eval a b TCGen.b = (c2933 a b) := tc_inv a b (p9627 a b)
theorem p9629 : (c2934 a b) * TCGen.eval a b TCGen.a = (c2786 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p139 a b)) (p1552 a b)) (p4709 a b)) (p4707 a b)) (p9613 a b)) (p9615 a b)) (p9617 a b)) (p9619 a b)) (p9621 a b)) (p9623 a b)) (p9625 a b)) (p9627 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p8759 a b)) (p8987 a b)) (p9363 a b)) rfl
theorem p9630 : (c2786 a b) * TCGen.eval a b TCGen.A = (c2934 a b) := tc_inv a b (p9629 a b)
theorem p9631 : (c111 a b) * TCGen.eval a b TCGen.b = (c2935 a b) := rfl
theorem p9632 : (c2935 a b) * TCGen.eval a b TCGen.B = (c111 a b) := tc_inv a b (p9631 a b)
theorem p9633 : (c2935 a b) * TCGen.eval a b TCGen.b = (c2936 a b) := rfl
theorem p9634 : (c2936 a b) * TCGen.eval a b TCGen.B = (c2935 a b) := tc_inv a b (p9633 a b)
theorem p9635 : (c2936 a b) * TCGen.eval a b TCGen.b = (c2937 a b) := rfl
theorem p9636 : (c2937 a b) * TCGen.eval a b TCGen.B = (c2936 a b) := tc_inv a b (p9635 a b)
theorem p9637 : (c2937 a b) * TCGen.eval a b TCGen.a = (c2938 a b) := rfl
theorem p9639 : (c2938 a b) * TCGen.eval a b TCGen.b = (c2939 a b) := rfl
theorem p9641 : (c2939 a b) * TCGen.eval a b TCGen.b = (c2873 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p139 a b)) (p1552 a b)) (p8483 a b)) (p9501 a b)) (p282 a b)) (p9631 a b)) (p9633 a b)) (p9635 a b)) (p9637 a b)) (p9639 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c55 a b)) (p8779 a b)) (p9197 a b)) (p9356 a b)) (p790 a b)) (p9448 a b)) rfl
theorem p9642 : (c2873 a b) * TCGen.eval a b TCGen.B = (c2939 a b) := tc_inv a b (p9641 a b)
theorem p9643 : (c524 a b) * TCGen.eval a b TCGen.B = (c2940 a b) := rfl
theorem p9645 : (c2940 a b) * TCGen.eval a b TCGen.B = (c2941 a b) := rfl
theorem p9647 : (c2941 a b) * TCGen.eval a b TCGen.a = (c2942 a b) := rfl
theorem p9648 : (c2942 a b) * TCGen.eval a b TCGen.A = (c2941 a b) := tc_inv a b (p9647 a b)
theorem p9649 : (c2942 a b) * TCGen.eval a b TCGen.B = (c2943 a b) := rfl
theorem p9650 : (c2943 a b) * TCGen.eval a b TCGen.b = (c2942 a b) := tc_inv a b (p9649 a b)
theorem p9653 : (c2852 a b) * TCGen.eval a b TCGen.a = (c2944 a b) := rfl
theorem p9654 : (c2944 a b) * TCGen.eval a b TCGen.A = (c2852 a b) := tc_inv a b (p9653 a b)
theorem p9656 : (c110 a b) * TCGen.eval a b TCGen.B = (c2945 a b) := rfl
theorem p9657 : (c2945 a b) * TCGen.eval a b TCGen.b = (c110 a b) := tc_inv a b (p9656 a b)
theorem p9659 : (c2852 a b) * TCGen.eval a b TCGen.B = (c2946 a b) := rfl
theorem p9660 : (c2946 a b) * TCGen.eval a b TCGen.b = (c2852 a b) := tc_inv a b (p9659 a b)
theorem p9662 : (c2850 a b) * TCGen.eval a b TCGen.b = (c2947 a b) := rfl
theorem p9663 : (c2947 a b) * TCGen.eval a b TCGen.B = (c2850 a b) := tc_inv a b (p9662 a b)
theorem p9665 : (c301 a b) * TCGen.eval a b TCGen.b = (c2948 a b) := rfl
theorem p9666 : (c2948 a b) * TCGen.eval a b TCGen.B = (c301 a b) := tc_inv a b (p9665 a b)
theorem p9668 : (c2710 a b) * TCGen.eval a b TCGen.a = (c2949 a b) := rfl
theorem p9669 : (c2949 a b) * TCGen.eval a b TCGen.A = (c2710 a b) := tc_inv a b (p9668 a b)
theorem p9670 : (c2949 a b) * TCGen.eval a b TCGen.a = (c2950 a b) := rfl
theorem p9671 : (c2950 a b) * TCGen.eval a b TCGen.A = (c2949 a b) := tc_inv a b (p9670 a b)
theorem p9672 : (c2950 a b) * TCGen.eval a b TCGen.b = (c552 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p141 a b)) (p8739 a b)) (p8741 a b)) (p7662 a b)) (p9003 a b)) (p9005 a b)) (p9668 a b)) (p9670 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p1555 a b)) (p1618 a b)) (p1615 a b)) rfl
theorem p9673 : (c552 a b) * TCGen.eval a b TCGen.B = (c2950 a b) := tc_inv a b (p9672 a b)
theorem p9674 : (c2254 a b) * TCGen.eval a b TCGen.b = (c2886 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p141 a b)) (p1546 a b)) (p1006 a b)) (p7375 a b)) (p7377 a b)) (p1241 a b)) (p7135 a b)) (p7137 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p1555 a b)) (p9500 a b)) (p9481 a b)) rfl
theorem p9675 : (c2886 a b) * TCGen.eval a b TCGen.B = (c2254 a b) := tc_inv a b (p9674 a b)
theorem p9676 : (c2253 a b) * TCGen.eval a b TCGen.B = (c2951 a b) := rfl
theorem p9677 : (c2951 a b) * TCGen.eval a b TCGen.b = (c2253 a b) := tc_inv a b (p9676 a b)
theorem p9678 : (c2951 a b) * TCGen.eval a b TCGen.B = (c2886 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p141 a b)) (p1582 a b)) (p1009 a b)) (p7375 a b)) (p7380 a b)) (p6330 a b)) (p7135 a b)) (p9676 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p1552 a b)) (p8483 a b)) (p9481 a b)) rfl
theorem p9679 : (c2886 a b) * TCGen.eval a b TCGen.b = (c2951 a b) := tc_inv a b (p9678 a b)
theorem p9680 : (c2788 a b) * TCGen.eval a b TCGen.a = (c2952 a b) := rfl
theorem p9681 : (c2952 a b) * TCGen.eval a b TCGen.A = (c2788 a b) := tc_inv a b (p9680 a b)
theorem p9682 : (c2952 a b) * TCGen.eval a b TCGen.b = (c2953 a b) := rfl
theorem p9683 : (c2953 a b) * TCGen.eval a b TCGen.B = (c2952 a b) := tc_inv a b (p9682 a b)
theorem p9684 : (c2953 a b) * TCGen.eval a b TCGen.a = (c2954 a b) := rfl
theorem p9685 : (c2954 a b) * TCGen.eval a b TCGen.A = (c2953 a b) := tc_inv a b (p9684 a b)
theorem p9686 : (c2954 a b) * TCGen.eval a b TCGen.a = (c2955 a b) := rfl
theorem p9687 : (c2955 a b) * TCGen.eval a b TCGen.A = (c2954 a b) := tc_inv a b (p9686 a b)
theorem p9688 : (c2955 a b) * TCGen.eval a b TCGen.a = (c2956 a b) := rfl
theorem p9689 : (c2956 a b) * TCGen.eval a b TCGen.A = (c2955 a b) := tc_inv a b (p9688 a b)
theorem p9690 : (c2956 a b) * TCGen.eval a b TCGen.b = (c2957 a b) := rfl
theorem p9691 : (c2957 a b) * TCGen.eval a b TCGen.B = (c2956 a b) := tc_inv a b (p9690 a b)
theorem p9692 : (c2957 a b) * TCGen.eval a b TCGen.a = (c552 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p141 a b)) (p8739 a b)) (p137 a b)) (p8759 a b)) (p8987 a b)) (p9209 a b)) (p9680 a b)) (p9682 a b)) (p9684 a b)) (p9686 a b)) (p9688 a b)) (p9690 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p1555 a b)) (p1618 a b)) (p1615 a b)) rfl
theorem p9693 : (c552 a b) * TCGen.eval a b TCGen.A = (c2957 a b) := tc_inv a b (p9692 a b)
theorem p9694 : (c833 a b) * TCGen.eval a b TCGen.a = (c2958 a b) := rfl
theorem p9695 : (c2958 a b) * TCGen.eval a b TCGen.A = (c833 a b) := tc_inv a b (p9694 a b)
theorem p9696 : (c2958 a b) * TCGen.eval a b TCGen.B = (c2959 a b) := rfl
theorem p9698 : (c2959 a b) * TCGen.eval a b TCGen.a = (c2960 a b) := rfl
theorem p9700 : (c2960 a b) * TCGen.eval a b TCGen.a = (c2961 a b) := rfl
theorem p9702 : (c2961 a b) * TCGen.eval a b TCGen.a = (c2962 a b) := rfl
theorem p9703 : (c2962 a b) * TCGen.eval a b TCGen.A = (c2961 a b) := tc_inv a b (p9702 a b)
theorem p9704 : (c2962 a b) * TCGen.eval a b TCGen.B = (c2963 a b) := rfl
theorem p9705 : (c2963 a b) * TCGen.eval a b TCGen.b = (c2962 a b) := tc_inv a b (p9704 a b)
theorem p9706 : (c2963 a b) * TCGen.eval a b TCGen.a = (c2793 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p141 a b)) (p8739 a b)) (p137 a b)) (p8779 a b)) (p2532 a b)) (p2534 a b)) (p9694 a b)) (p9696 a b)) (p9698 a b)) (p9700 a b)) (p9702 a b)) (p9704 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p1552 a b)) (p4709 a b)) (p9227 a b)) rfl
theorem p9707 : (c2793 a b) * TCGen.eval a b TCGen.A = (c2963 a b) := tc_inv a b (p9706 a b)
theorem p9708 : (c2755 a b) * TCGen.eval a b TCGen.A = (c2964 a b) := rfl
theorem p9709 : (c2964 a b) * TCGen.eval a b TCGen.a = (c2755 a b) := tc_inv a b (p9708 a b)
theorem p9710 : (c2964 a b) * TCGen.eval a b TCGen.a = (c2302 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p141 a b)) (p8739 a b)) (p8741 a b)) (p4521 a b)) (p4522 a b)) (p7662 a b)) (p9117 a b)) (p9708 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p141 a b)) (p1582 a b)) (p1569 a b)) (p8417 a b)) (p8416 a b)) (p7301 a b)) (p7299 a b)) rfl
theorem p9711 : (c2755 a b) = (c2302 a b) := tc_col a b rfl (p9709 a b) (p9710 a b)
theorem p9712 : (c2302 a b) = (c2755 a b) := tc_sym (p9711 a b)
theorem p9713 : (c2755 a b) = (c2302 a b) := tc_sym (p9712 a b)
theorem p9714 : (c2302 a b) = (c2755 a b) := tc_sym (p9713 a b)
theorem p9715 : (c2302 a b) * TCGen.eval a b TCGen.A = (c2964 a b) := tc_cong a b (p9714 a b) (p9708 a b) rfl
theorem p9716 : (c2964 a b) * TCGen.eval a b TCGen.a = (c2302 a b) := tc_inv a b (p9715 a b)
theorem p9717 : (c2302 a b) = (c2755 a b) := tc_sym (p9713 a b)
theorem p9718 : (c2301 a b) = (c2756 a b) := tc_col a b (p9717 a b) (p7297 a b) (p9119 a b)
theorem p9719 : (c2756 a b) = (c2301 a b) := tc_sym (p9718 a b)
theorem p9720 : (c2302 a b) = (c2755 a b) := tc_sym (p9713 a b)
theorem p9721 : (c2302 a b) * TCGen.eval a b TCGen.B = (c2390 a b) := tc_cong a b (p9720 a b) (p9118 a b) rfl
theorem p9722 : (c2390 a b) * TCGen.eval a b TCGen.b = (c2302 a b) := tc_inv a b (p9721 a b)
theorem p9723 : (c2301 a b) = (c2756 a b) := tc_sym (p9719 a b)
theorem p9724 : (c2301 a b) * TCGen.eval a b TCGen.a = (c2757 a b) := tc_cong a b (p9723 a b) (p9121 a b) rfl
theorem p9725 : (c2757 a b) * TCGen.eval a b TCGen.A = (c2301 a b) := tc_inv a b (p9724 a b)
theorem p9726 : (c2656 a b) * TCGen.eval a b TCGen.b = (c2965 a b) := rfl
theorem p9727 : (c2965 a b) * TCGen.eval a b TCGen.B = (c2656 a b) := tc_inv a b (p9726 a b)
theorem p9728 : (c2965 a b) * TCGen.eval a b TCGen.b = (c2966 a b) := rfl
theorem p9730 : (c2966 a b) * TCGen.eval a b TCGen.a = (c2967 a b) := rfl
theorem p9731 : (c2967 a b) * TCGen.eval a b TCGen.A = (c2966 a b) := tc_inv a b (p9730 a b)
theorem p9732 : (c2967 a b) * TCGen.eval a b TCGen.a = (c2968 a b) := rfl
theorem p9733 : (c2968 a b) * TCGen.eval a b TCGen.A = (c2967 a b) := tc_inv a b (p9732 a b)
theorem p9734 : (c2968 a b) * TCGen.eval a b TCGen.b = (c2969 a b) := rfl
theorem p9736 : (c2969 a b) * TCGen.eval a b TCGen.b = (c2970 a b) := rfl
theorem p9737 : (c2970 a b) * TCGen.eval a b TCGen.B = (c2969 a b) := tc_inv a b (p9736 a b)
theorem p9738 : (c2970 a b) * TCGen.eval a b TCGen.a = (c2886 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p141 a b)) (p8739 a b)) (p8741 a b)) (p1016 a b)) (p804 a b)) (p8823 a b)) (p9726 a b)) (p9728 a b)) (p9730 a b)) (p9732 a b)) (p9734 a b)) (p9736 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c56 a b)) (p1555 a b)) (p9500 a b)) (p9481 a b)) rfl
theorem p9739 : (c2886 a b) * TCGen.eval a b TCGen.A = (c2970 a b) := tc_inv a b (p9738 a b)
theorem p9740 : (c2690 a b) * TCGen.eval a b TCGen.B = (c2971 a b) := rfl
theorem p9741 : (c2971 a b) * TCGen.eval a b TCGen.b = (c2690 a b) := tc_inv a b (p9740 a b)
theorem p9742 : (c2971 a b) * TCGen.eval a b TCGen.a = (c2972 a b) := rfl

end BurnsideFiniteness.B24
