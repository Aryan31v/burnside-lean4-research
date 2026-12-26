import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf4

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p16440 : (c4786 a b) * TCGen.eval a b TCGen.A = (c4785 a b) := tc_inv a b (p16439 a b)
theorem p16441 : (c4786 a b) * TCGen.eval a b TCGen.a = (c4787 a b) := rfl
theorem p16442 : (c4787 a b) * TCGen.eval a b TCGen.A = (c4786 a b) := tc_inv a b (p16441 a b)
theorem p16443 : (c4787 a b) * TCGen.eval a b TCGen.b = (c4788 a b) := rfl
theorem p16444 : (c4788 a b) * TCGen.eval a b TCGen.B = (c4787 a b) := tc_inv a b (p16443 a b)
theorem p16445 : (c4788 a b) * TCGen.eval a b TCGen.a = (c4777 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p274 a b)) (p2035 a b)) (p2312 a b)) (p12954 a b)) (p12956 a b)) (p12958 a b)) (p16433 a b)) (p16435 a b)) (p16437 a b)) (p16439 a b)) (p16441 a b)) (p16443 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p13347 a b)) (p16164 a b)) (p16415 a b)) rfl
theorem p16446 : (c4777 a b) * TCGen.eval a b TCGen.A = (c4788 a b) := tc_inv a b (p16445 a b)
theorem p16447 : (c4718 a b) * TCGen.eval a b TCGen.a = (c783 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p274 a b)) (p2035 a b)) (p2312 a b)) (p2310 a b)) (p16234 a b)) (p16236 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p275 a b)) (p13266 a b)) (p795 a b)) (p9415 a b)) (p279 a b)) (p281 a b)) (p1618 a b)) (p1615 a b)) (p2305 a b)) rfl
theorem p16448 : (c783 a b) * TCGen.eval a b TCGen.A = (c4718 a b) := tc_inv a b (p16447 a b)
theorem p16449 : (c4173 a b) * TCGen.eval a b TCGen.a = (c4789 a b) := rfl
theorem p16451 : (c4789 a b) * TCGen.eval a b TCGen.b = (c4790 a b) := rfl
theorem p16453 : (c4790 a b) * TCGen.eval a b TCGen.b = (c4791 a b) := rfl
theorem p16455 : (c4791 a b) * TCGen.eval a b TCGen.a = (c4792 a b) := rfl
theorem p16456 : (c4792 a b) * TCGen.eval a b TCGen.A = (c4791 a b) := tc_inv a b (p16455 a b)
theorem p16457 : (c4792 a b) * TCGen.eval a b TCGen.a = (c4793 a b) := rfl
theorem p16458 : (c4793 a b) * TCGen.eval a b TCGen.A = (c4792 a b) := tc_inv a b (p16457 a b)
theorem p16459 : (c4793 a b) * TCGen.eval a b TCGen.b = (c4794 a b) := rfl
theorem p16460 : (c4794 a b) * TCGen.eval a b TCGen.B = (c4793 a b) := tc_inv a b (p16459 a b)
theorem p16461 : (c4794 a b) * TCGen.eval a b TCGen.b = (c4795 a b) := rfl
theorem p16462 : (c4795 a b) * TCGen.eval a b TCGen.B = (c4794 a b) := tc_inv a b (p16461 a b)
theorem p16463 : (c4795 a b) * TCGen.eval a b TCGen.a = (c4781 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p274 a b)) (p2035 a b)) (p2050 a b)) (p13374 a b)) (p14279 a b)) (p16449 a b)) (p16451 a b)) (p16453 a b)) (p16455 a b)) (p16457 a b)) (p16459 a b)) (p16461 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p13347 a b)) (p16204 a b)) (p16427 a b)) rfl
theorem p16464 : (c4781 a b) * TCGen.eval a b TCGen.A = (c4795 a b) := tc_inv a b (p16463 a b)
theorem p16465 : (c4716 a b) * TCGen.eval a b TCGen.A = (c4796 a b) := rfl
theorem p16466 : (c4796 a b) * TCGen.eval a b TCGen.a = (c4716 a b) := tc_inv a b (p16465 a b)
theorem p16468 : (c4789 a b) * TCGen.eval a b TCGen.B = (c4797 a b) := rfl
theorem p16470 : (c4797 a b) * TCGen.eval a b TCGen.B = (c4798 a b) := rfl
theorem p16472 : (c4798 a b) * TCGen.eval a b TCGen.a = (c4799 a b) := rfl
theorem p16474 : (c4799 a b) * TCGen.eval a b TCGen.a = (c4800 a b) := rfl
theorem p16476 : (c4800 a b) * TCGen.eval a b TCGen.B = (c4801 a b) := rfl
theorem p16477 : (c4801 a b) * TCGen.eval a b TCGen.b = (c4800 a b) := tc_inv a b (p16476 a b)
theorem p16478 : (c4801 a b) * TCGen.eval a b TCGen.B = (c4795 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p274 a b)) (p2035 a b)) (p13329 a b)) (p13371 a b)) (p14279 a b)) (p16449 a b)) (p16468 a b)) (p16470 a b)) (p16472 a b)) (p16474 a b)) (p16476 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p275 a b)) (p16397 a b)) (p16427 a b)) (p16464 a b)) rfl
theorem p16479 : (c4795 a b) * TCGen.eval a b TCGen.b = (c4801 a b) := tc_inv a b (p16478 a b)
theorem p16480 : (c2143 a b) * TCGen.eval a b TCGen.b = (c4802 a b) := rfl
theorem p16481 : (c4802 a b) * TCGen.eval a b TCGen.B = (c2143 a b) := tc_inv a b (p16480 a b)
theorem p16482 : (c4802 a b) * TCGen.eval a b TCGen.a = (c4803 a b) := rfl
theorem p16483 : (c4803 a b) * TCGen.eval a b TCGen.A = (c4802 a b) := tc_inv a b (p16482 a b)
theorem p16484 : (c4803 a b) * TCGen.eval a b TCGen.B = (c4804 a b) := rfl
theorem p16485 : (c4804 a b) * TCGen.eval a b TCGen.b = (c4803 a b) := tc_inv a b (p16484 a b)
theorem p16486 : (c4804 a b) * TCGen.eval a b TCGen.a = (c4805 a b) := rfl
theorem p16487 : (c4805 a b) * TCGen.eval a b TCGen.A = (c4804 a b) := tc_inv a b (p16486 a b)
theorem p16488 : (c4805 a b) * TCGen.eval a b TCGen.b = (c4806 a b) := rfl
theorem p16489 : (c4806 a b) * TCGen.eval a b TCGen.B = (c4805 a b) := tc_inv a b (p16488 a b)
theorem p16490 : (c4806 a b) * TCGen.eval a b TCGen.a = (c4807 a b) := rfl
theorem p16491 : (c4807 a b) * TCGen.eval a b TCGen.A = (c4806 a b) := tc_inv a b (p16490 a b)
theorem p16492 : (c4807 a b) * TCGen.eval a b TCGen.B = (c4808 a b) := rfl
theorem p16493 : (c4808 a b) * TCGen.eval a b TCGen.b = (c4807 a b) := tc_inv a b (p16492 a b)
theorem p16494 : (c4808 a b) * TCGen.eval a b TCGen.a = (c4703 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p274 a b)) (p13002 a b)) (p13004 a b)) (p13227 a b)) (p6740 a b)) (p16480 a b)) (p16482 a b)) (p16484 a b)) (p16486 a b)) (p16488 a b)) (p16490 a b)) (p16492 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p275 a b)) (p13266 a b)) (p16405 a b)) rfl
theorem p16495 : (c4703 a b) * TCGen.eval a b TCGen.A = (c4808 a b) := tc_inv a b (p16494 a b)
theorem p16496 : (c4773 a b) * TCGen.eval a b TCGen.b = (c4809 a b) := rfl
theorem p16498 : (c4809 a b) * TCGen.eval a b TCGen.A = (c4810 a b) := rfl
theorem p16500 : (c4810 a b) * TCGen.eval a b TCGen.b = (c4811 a b) := rfl
theorem p16502 : (c4811 a b) * TCGen.eval a b TCGen.a = (c4812 a b) := rfl
theorem p16503 : (c4812 a b) * TCGen.eval a b TCGen.A = (c4811 a b) := tc_inv a b (p16502 a b)
theorem p16504 : (c4812 a b) * TCGen.eval a b TCGen.b = (c4813 a b) := rfl
theorem p16505 : (c4813 a b) * TCGen.eval a b TCGen.B = (c4812 a b) := tc_inv a b (p16504 a b)
theorem p16506 : (c4813 a b) * TCGen.eval a b TCGen.A = (c4814 a b) := rfl
theorem p16507 : (c4814 a b) * TCGen.eval a b TCGen.a = (c4813 a b) := tc_inv a b (p16506 a b)
theorem p16508 : (c4814 a b) * TCGen.eval a b TCGen.b = (c4815 a b) := rfl
theorem p16509 : (c4815 a b) * TCGen.eval a b TCGen.B = (c4814 a b) := tc_inv a b (p16508 a b)
theorem p16510 : (c4815 a b) * TCGen.eval a b TCGen.a = (c4816 a b) := rfl
theorem p16511 : (c4816 a b) * TCGen.eval a b TCGen.A = (c4815 a b) := tc_inv a b (p16510 a b)
theorem p16512 : (c4816 a b) * TCGen.eval a b TCGen.b = (c4030 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p274 a b)) (p13002 a b)) (p13208 a b)) (p16112 a b)) (p16379 a b)) (p16496 a b)) (p16498 a b)) (p16500 a b)) (p16502 a b)) (p16504 a b)) (p16506 a b)) (p16508 a b)) (p16510 a b)) (path_step a b (path_step a b (path_nil a b (c108 a b)) (p13347 a b)) (p13349 a b)) rfl
theorem p16513 : (c4030 a b) * TCGen.eval a b TCGen.B = (c4816 a b) := tc_inv a b (p16512 a b)
theorem p16514 : (c4663 a b) * TCGen.eval a b TCGen.a = (c4817 a b) := rfl
theorem p16515 : (c4817 a b) * TCGen.eval a b TCGen.A = (c4663 a b) := tc_inv a b (p16514 a b)
theorem p16516 : (c4817 a b) * TCGen.eval a b TCGen.b = (c4818 a b) := rfl
theorem p16517 : (c4818 a b) * TCGen.eval a b TCGen.B = (c4817 a b) := tc_inv a b (p16516 a b)
theorem p16518 : (c4818 a b) * TCGen.eval a b TCGen.A = (c4819 a b) := rfl
theorem p16519 : (c4819 a b) * TCGen.eval a b TCGen.a = (c4818 a b) := tc_inv a b (p16518 a b)
theorem p16520 : (c4819 a b) * TCGen.eval a b TCGen.B = (c4820 a b) := rfl
theorem p16521 : (c4820 a b) * TCGen.eval a b TCGen.b = (c4819 a b) := tc_inv a b (p16520 a b)
theorem p16522 : (c4820 a b) * TCGen.eval a b TCGen.a = (c4821 a b) := rfl
theorem p16523 : (c4821 a b) * TCGen.eval a b TCGen.A = (c4820 a b) := tc_inv a b (p16522 a b)
theorem p16524 : (c4821 a b) * TCGen.eval a b TCGen.b = (c4822 a b) := rfl
theorem p16525 : (c4822 a b) * TCGen.eval a b TCGen.B = (c4821 a b) := tc_inv a b (p16524 a b)
theorem p16526 : (c4822 a b) * TCGen.eval a b TCGen.A = (c4823 a b) := rfl
theorem p16527 : (c4823 a b) * TCGen.eval a b TCGen.a = (c4822 a b) := tc_inv a b (p16526 a b)
theorem p16528 : (c4823 a b) * TCGen.eval a b TCGen.B = (c4824 a b) := rfl
theorem p16529 : (c4824 a b) * TCGen.eval a b TCGen.b = (c4823 a b) := tc_inv a b (p16528 a b)
theorem p16530 : (c4824 a b) * TCGen.eval a b TCGen.a = (c2945 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p274 a b)) (p13002 a b)) (p13208 a b)) (p16102 a b)) (p16514 a b)) (p16516 a b)) (p16518 a b)) (p16520 a b)) (p16522 a b)) (p16524 a b)) (p16526 a b)) (p16528 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p275 a b)) (p277 a b)) (p9656 a b)) rfl
theorem p16531 : (c2945 a b) * TCGen.eval a b TCGen.A = (c4824 a b) := tc_inv a b (p16530 a b)
theorem p16532 : (c2257 a b) * TCGen.eval a b TCGen.B = (c4688 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p274 a b)) (p272 a b)) (p5064 a b)) (p13218 a b)) (p13004 a b)) (p13227 a b)) (p6741 a b)) (p6906 a b)) (p7148 a b)) (p7146 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c108 a b)) (p275 a b)) (p16397 a b)) (p16203 a b)) (p16164 a b)) (p16162 a b)) rfl
theorem p16533 : (c4688 a b) * TCGen.eval a b TCGen.b = (c2257 a b) := tc_inv a b (p16532 a b)
theorem p16534 : (c2258 a b) * TCGen.eval a b TCGen.a = (c4825 a b) := rfl
theorem p16535 : (c4825 a b) * TCGen.eval a b TCGen.A = (c2258 a b) := tc_inv a b (p16534 a b)
theorem p16537 : (c2945 a b) * TCGen.eval a b TCGen.a = (c4826 a b) := rfl
theorem p16539 : (c4826 a b) * TCGen.eval a b TCGen.B = (c1078 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p277 a b)) (p9656 a b)) (p16537 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p16397 a b)) (p16427 a b)) (p16429 a b)) (p3195 a b)) rfl
theorem p16540 : (c1078 a b) * TCGen.eval a b TCGen.b = (c4826 a b) := tc_inv a b (p16539 a b)
theorem p16541 : (c2948 a b) * TCGen.eval a b TCGen.a = (c4827 a b) := rfl
theorem p16543 : (c4827 a b) * TCGen.eval a b TCGen.a = (c4828 a b) := rfl
theorem p16544 : (c4828 a b) * TCGen.eval a b TCGen.A = (c4827 a b) := tc_inv a b (p16543 a b)
theorem p16545 : (c4828 a b) * TCGen.eval a b TCGen.b = (c4736 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p277 a b)) (p9414 a b)) (p9665 a b)) (p16541 a b)) (p16543 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p276 a b)) (p13687 a b)) (p2311 a b)) (p13329 a b)) (p16192 a b)) (p16288 a b)) rfl
theorem p16546 : (c4736 a b) * TCGen.eval a b TCGen.B = (c4828 a b) := tc_inv a b (p16545 a b)
theorem p16547 : (c2866 a b) * TCGen.eval a b TCGen.a = (c4801 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p277 a b)) (p9414 a b)) (p793 a b)) (p791 a b)) (p8987 a b)) (p9363 a b)) (p9432 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p16397 a b)) (p16427 a b)) (p16464 a b)) (p16479 a b)) rfl
theorem p16549 : (c2935 a b) * TCGen.eval a b TCGen.A = (c4829 a b) := rfl
theorem p16550 : (c4829 a b) * TCGen.eval a b TCGen.a = (c2935 a b) := tc_inv a b (p16549 a b)
theorem p16551 : (c2935 a b) * TCGen.eval a b TCGen.b = (c2945 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p277 a b)) (p279 a b)) (p281 a b)) (p282 a b)) (p9631 a b)) (p16549 a b)) (p16550 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p277 a b)) (p9656 a b)) (p16531 a b)) (p16530 a b)) rfl
theorem p16552 : (c2936 a b) = (c2945 a b) := tc_col a b rfl (p9633 a b) (p16551 a b)
theorem p16553 : (c2945 a b) = (c2936 a b) := tc_sym (p16552 a b)
theorem p16554 : (c2936 a b) = (c2945 a b) := tc_sym (p16553 a b)
theorem p16555 : (c2936 a b) * TCGen.eval a b TCGen.a = (c4826 a b) := tc_cong a b (p16554 a b) (p16537 a b) rfl
theorem p16557 : (c2936 a b) = (c2945 a b) := tc_sym (p16553 a b)
theorem p16558 : (c2936 a b) * TCGen.eval a b TCGen.A = (c4824 a b) := tc_cong a b (p16557 a b) (p16531 a b) rfl
theorem p16560 : (c2936 a b) = (c2945 a b) := tc_sym (p16553 a b)
theorem p16561 : (c2937 a b) = (c110 a b) := tc_col a b (p16560 a b) (p9635 a b) (p9657 a b)
theorem p16562 : (c110 a b) = (c2937 a b) := tc_sym (p16561 a b)
theorem p16563 : (c2937 a b) = (c110 a b) := tc_sym (p16562 a b)
theorem p16564 : (c110 a b) = (c2937 a b) := tc_sym (p16563 a b)
theorem p16565 : (c301 a b) = (c2938 a b) := tc_col a b (p16564 a b) (p9414 a b) (p9637 a b)
theorem p16566 : (c2938 a b) = (c301 a b) := tc_sym (p16565 a b)
theorem p16567 : (c110 a b) = (c2937 a b) := tc_sym (p16563 a b)
theorem p16568 : (c110 a b) * TCGen.eval a b TCGen.B = (c2936 a b) := tc_cong a b (p16567 a b) (p9636 a b) rfl
theorem p16569 : (c2936 a b) * TCGen.eval a b TCGen.b = (c110 a b) := tc_inv a b (p16568 a b)
theorem p16570 : (c301 a b) = (c2938 a b) := tc_sym (p16566 a b)
theorem p16571 : (c2948 a b) = (c2939 a b) := tc_col a b (p16570 a b) (p9665 a b) (p9639 a b)
theorem p16572 : (c2939 a b) = (c2948 a b) := tc_sym (p16571 a b)
theorem p16573 : (c2948 a b) = (c2939 a b) := tc_sym (p16572 a b)
theorem p16574 : (c2939 a b) = (c2948 a b) := tc_sym (p16573 a b)
theorem p16575 : (c2939 a b) * TCGen.eval a b TCGen.a = (c4827 a b) := tc_cong a b (p16574 a b) (p16541 a b) rfl
theorem p16576 : (c4827 a b) * TCGen.eval a b TCGen.A = (c2939 a b) := tc_inv a b (p16575 a b)
theorem p16577 : (c2939 a b) = (c2948 a b) := tc_sym (p16573 a b)
theorem p16578 : (c2939 a b) * TCGen.eval a b TCGen.A = (c4779 a b) := tc_cong a b (p16577 a b) (p16421 a b) rfl
theorem p16579 : (c4779 a b) * TCGen.eval a b TCGen.a = (c2939 a b) := tc_inv a b (p16578 a b)
theorem p16580 : (c2939 a b) = (c2948 a b) := tc_sym (p16573 a b)
theorem p16581 : (c2939 a b) * TCGen.eval a b TCGen.B = (c301 a b) := tc_cong a b (p16580 a b) (p9666 a b) rfl
theorem p16582 : (c301 a b) * TCGen.eval a b TCGen.b = (c2939 a b) := tc_inv a b (p16581 a b)
theorem p16583 : (c2935 a b) * TCGen.eval a b TCGen.a = (c4830 a b) := rfl
theorem p16585 : (c4830 a b) * TCGen.eval a b TCGen.b = (c2255 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p277 a b)) (p279 a b)) (p9631 a b)) (p16583 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p276 a b)) (p13347 a b)) (p16164 a b)) (p16407 a b)) (p7146 a b)) (p7144 a b)) (p7142 a b)) rfl
theorem p16586 : (c2255 a b) * TCGen.eval a b TCGen.B = (c4830 a b) := tc_inv a b (p16585 a b)
theorem p16587 : (c4830 a b) * TCGen.eval a b TCGen.B = (c4831 a b) := rfl
theorem p16589 : (c4831 a b) * TCGen.eval a b TCGen.B = (c2256 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p277 a b)) (p16568 a b)) (p9634 a b)) (p16583 a b)) (p16587 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p16397 a b)) (p16203 a b)) (p16164 a b)) (p16162 a b)) (p16533 a b)) (p7144 a b)) rfl
theorem p16591 : (c4703 a b) * TCGen.eval a b TCGen.a = (c4832 a b) := rfl
theorem p16592 : (c4832 a b) * TCGen.eval a b TCGen.A = (c4703 a b) := tc_inv a b (p16591 a b)
theorem p16593 : (c4832 a b) * TCGen.eval a b TCGen.a = (c4833 a b) := rfl
theorem p16594 : (c4833 a b) * TCGen.eval a b TCGen.A = (c4832 a b) := tc_inv a b (p16593 a b)
theorem p16595 : (c4833 a b) * TCGen.eval a b TCGen.a = (c4834 a b) := rfl
theorem p16596 : (c4834 a b) * TCGen.eval a b TCGen.A = (c4833 a b) := tc_inv a b (p16595 a b)
theorem p16597 : (c4834 a b) * TCGen.eval a b TCGen.B = (c4835 a b) := rfl
theorem p16599 : (c4835 a b) * TCGen.eval a b TCGen.a = (c4836 a b) := rfl
theorem p16601 : (c4836 a b) * TCGen.eval a b TCGen.a = (c4837 a b) := rfl
theorem p16602 : (c4837 a b) * TCGen.eval a b TCGen.A = (c4836 a b) := tc_inv a b (p16601 a b)
theorem p16603 : (c4837 a b) * TCGen.eval a b TCGen.a = (c4838 a b) := rfl
theorem p16604 : (c4838 a b) * TCGen.eval a b TCGen.A = (c4837 a b) := tc_inv a b (p16603 a b)
theorem p16605 : (c4838 a b) * TCGen.eval a b TCGen.B = (c4839 a b) := rfl
theorem p16606 : (c4839 a b) * TCGen.eval a b TCGen.b = (c4838 a b) := tc_inv a b (p16605 a b)
theorem p16607 : (c4839 a b) * TCGen.eval a b TCGen.a = (c4795 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p277 a b)) (p9414 a b)) (p794 a b)) (p16405 a b)) (p16591 a b)) (p16593 a b)) (p16595 a b)) (p16597 a b)) (p16599 a b)) (p16601 a b)) (p16603 a b)) (p16605 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p16397 a b)) (p16427 a b)) (p16464 a b)) rfl
theorem p16608 : (c4795 a b) * TCGen.eval a b TCGen.A = (c4839 a b) := tc_inv a b (p16607 a b)
theorem p16609 : (c4827 a b) * TCGen.eval a b TCGen.b = (c4840 a b) := rfl
theorem p16611 : (c4840 a b) * TCGen.eval a b TCGen.A = (c4841 a b) := rfl
theorem p16612 : (c4841 a b) * TCGen.eval a b TCGen.a = (c4840 a b) := tc_inv a b (p16611 a b)
theorem p16613 : (c4840 a b) * TCGen.eval a b TCGen.a = (c4842 a b) := rfl
theorem p16614 : (c4842 a b) * TCGen.eval a b TCGen.A = (c4840 a b) := tc_inv a b (p16613 a b)
theorem p16615 : (c4842 a b) * TCGen.eval a b TCGen.b = (c4843 a b) := rfl
theorem p16616 : (c4843 a b) * TCGen.eval a b TCGen.B = (c4842 a b) := tc_inv a b (p16615 a b)
theorem p16617 : (c4843 a b) * TCGen.eval a b TCGen.A = (c4844 a b) := rfl
theorem p16618 : (c4844 a b) * TCGen.eval a b TCGen.a = (c4843 a b) := tc_inv a b (p16617 a b)
theorem p16619 : (c4844 a b) * TCGen.eval a b TCGen.a = (c4824 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p277 a b)) (p9414 a b)) (p16582 a b)) (p16578 a b)) (p16579 a b)) (p16575 a b)) (p16609 a b)) (p16611 a b)) (p16612 a b)) (p16613 a b)) (p16615 a b)) (p16617 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p277 a b)) (p16568 a b)) (p16558 a b)) rfl
theorem p16620 : (c4843 a b) = (c4824 a b) := tc_col a b rfl (p16618 a b) (p16619 a b)
theorem p16621 : (c4824 a b) = (c4843 a b) := tc_sym (p16620 a b)
theorem p16622 : (c4843 a b) = (c4824 a b) := tc_sym (p16621 a b)
theorem p16623 : (c4824 a b) = (c4843 a b) := tc_sym (p16622 a b)
theorem p16624 : (c4824 a b) * TCGen.eval a b TCGen.A = (c4844 a b) := tc_cong a b (p16623 a b) (p16617 a b) rfl
theorem p16626 : (c4824 a b) = (c4843 a b) := tc_sym (p16622 a b)
theorem p16627 : (c4824 a b) * TCGen.eval a b TCGen.B = (c4842 a b) := tc_cong a b (p16626 a b) (p16616 a b) rfl
theorem p16629 : (c2874 a b) * TCGen.eval a b TCGen.a = (c4845 a b) := rfl
theorem p16630 : (c4845 a b) * TCGen.eval a b TCGen.A = (c2874 a b) := tc_inv a b (p16629 a b)
theorem p16631 : (c4845 a b) * TCGen.eval a b TCGen.b = (c4846 a b) := rfl
theorem p16632 : (c4846 a b) * TCGen.eval a b TCGen.B = (c4845 a b) := tc_inv a b (p16631 a b)
theorem p16633 : (c4846 a b) * TCGen.eval a b TCGen.b = (c4847 a b) := rfl
theorem p16634 : (c4847 a b) * TCGen.eval a b TCGen.B = (c4846 a b) := tc_inv a b (p16633 a b)
theorem p16635 : (c4847 a b) * TCGen.eval a b TCGen.a = (c4848 a b) := rfl
theorem p16636 : (c4848 a b) * TCGen.eval a b TCGen.A = (c4847 a b) := tc_inv a b (p16635 a b)
theorem p16637 : (c4848 a b) * TCGen.eval a b TCGen.a = (c4849 a b) := rfl
theorem p16638 : (c4849 a b) * TCGen.eval a b TCGen.A = (c4848 a b) := tc_inv a b (p16637 a b)
theorem p16639 : (c4849 a b) * TCGen.eval a b TCGen.b = (c4776 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p277 a b)) (p9414 a b)) (p16582 a b)) (p9641 a b)) (p9450 a b)) (p16629 a b)) (p16631 a b)) (p16633 a b)) (p16635 a b)) (p16637 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p276 a b)) (p13347 a b)) (p16164 a b)) (p16415 a b)) (p16413 a b)) rfl
theorem p16640 : (c4776 a b) * TCGen.eval a b TCGen.B = (c4849 a b) := tc_inv a b (p16639 a b)
theorem p16641 : (c4845 a b) * TCGen.eval a b TCGen.B = (c4850 a b) := rfl
theorem p16643 : (c4850 a b) * TCGen.eval a b TCGen.B = (c4851 a b) := rfl
theorem p16645 : (c4851 a b) * TCGen.eval a b TCGen.a = (c4852 a b) := rfl
theorem p16646 : (c4852 a b) * TCGen.eval a b TCGen.A = (c4851 a b) := tc_inv a b (p16645 a b)
theorem p16647 : (c4852 a b) * TCGen.eval a b TCGen.a = (c4853 a b) := rfl
theorem p16649 : (c4853 a b) * TCGen.eval a b TCGen.B = (c4854 a b) := rfl
theorem p16651 : (c4854 a b) * TCGen.eval a b TCGen.B = (c4777 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p277 a b)) (p9414 a b)) (p793 a b)) (p9448 a b)) (p9450 a b)) (p16629 a b)) (p16641 a b)) (p16643 a b)) (p16645 a b)) (p16647 a b)) (p16649 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p16397 a b)) (p16203 a b)) (p16164 a b)) (p16415 a b)) rfl
theorem p16652 : (c4777 a b) * TCGen.eval a b TCGen.b = (c4854 a b) := tc_inv a b (p16651 a b)
theorem p16653 : (c2837 a b) * TCGen.eval a b TCGen.b = (c4855 a b) := rfl
theorem p16654 : (c4855 a b) * TCGen.eval a b TCGen.B = (c2837 a b) := tc_inv a b (p16653 a b)
theorem p16655 : (c4855 a b) * TCGen.eval a b TCGen.a = (c4856 a b) := rfl
theorem p16657 : (c4856 a b) * TCGen.eval a b TCGen.B = (c4857 a b) := rfl
theorem p16658 : (c4857 a b) * TCGen.eval a b TCGen.b = (c4856 a b) := tc_inv a b (p16657 a b)
theorem p16659 : (c4857 a b) * TCGen.eval a b TCGen.a = (c4858 a b) := rfl
theorem p16660 : (c4858 a b) * TCGen.eval a b TCGen.A = (c4857 a b) := tc_inv a b (p16659 a b)
theorem p16661 : (c4858 a b) * TCGen.eval a b TCGen.b = (c4859 a b) := rfl
theorem p16662 : (c4859 a b) * TCGen.eval a b TCGen.B = (c4858 a b) := tc_inv a b (p16661 a b)
theorem p16663 : (c4859 a b) * TCGen.eval a b TCGen.a = (c4860 a b) := rfl
theorem p16664 : (c4860 a b) * TCGen.eval a b TCGen.A = (c4859 a b) := tc_inv a b (p16663 a b)
theorem p16665 : (c4860 a b) * TCGen.eval a b TCGen.B = (c4861 a b) := rfl
theorem p16666 : (c4861 a b) * TCGen.eval a b TCGen.b = (c4860 a b) := tc_inv a b (p16665 a b)
theorem p16667 : (c4861 a b) * TCGen.eval a b TCGen.a = (c4780 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p277 a b)) (p279 a b)) (p12077 a b)) (p12087 a b)) (p9334 a b)) (p16653 a b)) (p16655 a b)) (p16657 a b)) (p16659 a b)) (p16661 a b)) (p16663 a b)) (p16665 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p16397 a b)) (p16427 a b)) (p16425 a b)) rfl
theorem p16668 : (c4780 a b) * TCGen.eval a b TCGen.A = (c4861 a b) := tc_inv a b (p16667 a b)
theorem p16669 : (c2887 a b) * TCGen.eval a b TCGen.A = (c4862 a b) := rfl
theorem p16670 : (c4862 a b) * TCGen.eval a b TCGen.a = (c2887 a b) := tc_inv a b (p16669 a b)
theorem p16671 : (c4862 a b) * TCGen.eval a b TCGen.B = (c4863 a b) := rfl
theorem p16672 : (c4863 a b) * TCGen.eval a b TCGen.b = (c4862 a b) := tc_inv a b (p16671 a b)
theorem p16673 : (c4863 a b) * TCGen.eval a b TCGen.a = (c4864 a b) := rfl
theorem p16674 : (c4864 a b) * TCGen.eval a b TCGen.A = (c4863 a b) := tc_inv a b (p16673 a b)
theorem p16675 : (c4864 a b) * TCGen.eval a b TCGen.b = (c4865 a b) := rfl
theorem p16676 : (c4865 a b) * TCGen.eval a b TCGen.B = (c4864 a b) := tc_inv a b (p16675 a b)
theorem p16677 : (c4865 a b) * TCGen.eval a b TCGen.A = (c4866 a b) := rfl
theorem p16678 : (c4866 a b) * TCGen.eval a b TCGen.a = (c4865 a b) := tc_inv a b (p16677 a b)
theorem p16679 : (c4866 a b) * TCGen.eval a b TCGen.B = (c4867 a b) := rfl
theorem p16680 : (c4867 a b) * TCGen.eval a b TCGen.b = (c4866 a b) := tc_inv a b (p16679 a b)
theorem p16681 : (c4867 a b) * TCGen.eval a b TCGen.a = (c4868 a b) := rfl
theorem p16682 : (c4868 a b) * TCGen.eval a b TCGen.A = (c4867 a b) := tc_inv a b (p16681 a b)
theorem p16683 : (c4868 a b) * TCGen.eval a b TCGen.b = (c4782 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p277 a b)) (p279 a b)) (p281 a b)) (p9500 a b)) (p9400 a b)) (p9517 a b)) (p16669 a b)) (p16671 a b)) (p16673 a b)) (p16675 a b)) (p16677 a b)) (p16679 a b)) (p16681 a b)) (path_step a b (path_step a b (path_nil a b (c109 a b)) (p16397 a b)) (p16430 a b)) rfl
theorem p16684 : (c4782 a b) * TCGen.eval a b TCGen.B = (c4868 a b) := tc_inv a b (p16683 a b)
theorem p16685 : (c4826 a b) * TCGen.eval a b TCGen.b = (c4869 a b) := rfl
theorem p16686 : (c4869 a b) * TCGen.eval a b TCGen.B = (c4826 a b) := tc_inv a b (p16685 a b)
theorem p16687 : (c4869 a b) * TCGen.eval a b TCGen.b = (c1077 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p277 a b)) (p279 a b)) (p9631 a b)) (p9633 a b)) (p16555 a b)) (p16685 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p276 a b)) (p13347 a b)) (p16204 a b)) (p16427 a b)) (p16425 a b)) (p16423 a b)) (p3197 a b)) (p3195 a b)) (p3193 a b)) rfl
theorem p16688 : (c1077 a b) * TCGen.eval a b TCGen.B = (c4869 a b) := tc_inv a b (p16687 a b)
theorem p16689 : (c2836 a b) * TCGen.eval a b TCGen.B = (c4870 a b) := rfl
theorem p16690 : (c4870 a b) * TCGen.eval a b TCGen.b = (c2836 a b) := tc_inv a b (p16689 a b)
theorem p16691 : (c4870 a b) * TCGen.eval a b TCGen.B = (c4871 a b) := rfl
theorem p16692 : (c4871 a b) * TCGen.eval a b TCGen.b = (c4870 a b) := tc_inv a b (p16691 a b)
theorem p16693 : (c4871 a b) * TCGen.eval a b TCGen.a = (c4872 a b) := rfl
theorem p16695 : (c4872 a b) * TCGen.eval a b TCGen.B = (c4737 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p277 a b)) (p16568 a b)) (p9634 a b)) (p9632 a b)) (p12077 a b)) (p12087 a b)) (p16689 a b)) (p16691 a b)) (p16693 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c109 a b)) (p16397 a b)) (p16203 a b)) (p13348 a b)) (p13687 a b)) (p12954 a b)) (p16293 a b)) rfl
theorem p16697 : (c4826 a b) * TCGen.eval a b TCGen.a = (c4873 a b) := rfl
theorem p16698 : (c4873 a b) * TCGen.eval a b TCGen.A = (c4826 a b) := tc_inv a b (p16697 a b)
theorem p16699 : (c1079 a b) * TCGen.eval a b TCGen.a = (c4874 a b) := rfl
theorem p16700 : (c4874 a b) * TCGen.eval a b TCGen.A = (c1079 a b) := tc_inv a b (p16699 a b)
theorem p16702 : (c783 a b) * TCGen.eval a b TCGen.b = (c4875 a b) := rfl
theorem p16703 : (c4875 a b) * TCGen.eval a b TCGen.B = (c783 a b) := tc_inv a b (p16702 a b)
theorem p16705 : (c1701 a b) * TCGen.eval a b TCGen.a = (c4876 a b) := rfl
theorem p16706 : (c4876 a b) * TCGen.eval a b TCGen.A = (c1701 a b) := tc_inv a b (p16705 a b)
theorem p16707 : (c4876 a b) * TCGen.eval a b TCGen.a = (c4877 a b) := rfl
theorem p16708 : (c4877 a b) * TCGen.eval a b TCGen.A = (c4876 a b) := tc_inv a b (p16707 a b)
theorem p16709 : (c4877 a b) * TCGen.eval a b TCGen.b = (c4844 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p9414 a b)) (p794 a b)) (p796 a b)) (p13589 a b)) (p4975 a b)) (p13116 a b)) (p16705 a b)) (p16707 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p16568 a b)) (p16558 a b)) (p16624 a b)) rfl
theorem p16710 : (c4844 a b) * TCGen.eval a b TCGen.B = (c4877 a b) := tc_inv a b (p16709 a b)
theorem p16711 : (c4833 a b) * TCGen.eval a b TCGen.B = (c4878 a b) := rfl
theorem p16712 : (c4878 a b) * TCGen.eval a b TCGen.b = (c4833 a b) := tc_inv a b (p16711 a b)
theorem p16713 : (c4878 a b) * TCGen.eval a b TCGen.a = (c4879 a b) := rfl
theorem p16714 : (c4879 a b) * TCGen.eval a b TCGen.A = (c4878 a b) := tc_inv a b (p16713 a b)
theorem p16715 : (c4879 a b) * TCGen.eval a b TCGen.a = (c1466 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p9414 a b)) (p794 a b)) (p16405 a b)) (p16591 a b)) (p16593 a b)) (p16711 a b)) (p16713 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p279 a b)) (p281 a b)) (p1618 a b)) (p4439 a b)) rfl
theorem p16716 : (c1466 a b) * TCGen.eval a b TCGen.A = (c4879 a b) := tc_inv a b (p16715 a b)
theorem p16717 : (c2875 a b) * TCGen.eval a b TCGen.b = (c4880 a b) := rfl
theorem p16719 : (c4880 a b) * TCGen.eval a b TCGen.a = (c4881 a b) := rfl
theorem p16720 : (c4881 a b) * TCGen.eval a b TCGen.A = (c4880 a b) := tc_inv a b (p16719 a b)
theorem p16721 : (c4881 a b) * TCGen.eval a b TCGen.b = (c4882 a b) := rfl
theorem p16722 : (c4882 a b) * TCGen.eval a b TCGen.B = (c4881 a b) := tc_inv a b (p16721 a b)
theorem p16723 : (c4882 a b) * TCGen.eval a b TCGen.b = (c4829 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p9414 a b)) (p16582 a b)) (p9641 a b)) (p9450 a b)) (p9452 a b)) (p16717 a b)) (p16719 a b)) (p16721 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p16568 a b)) (p9634 a b)) (p16549 a b)) rfl
theorem p16724 : (c4829 a b) * TCGen.eval a b TCGen.B = (c4882 a b) := tc_inv a b (p16723 a b)
theorem p16725 : (c2874 a b) * TCGen.eval a b TCGen.B = (c4883 a b) := rfl
theorem p16726 : (c4883 a b) * TCGen.eval a b TCGen.b = (c2874 a b) := tc_inv a b (p16725 a b)
theorem p16727 : (c4883 a b) * TCGen.eval a b TCGen.B = (c4884 a b) := rfl
theorem p16728 : (c4884 a b) * TCGen.eval a b TCGen.b = (c4883 a b) := tc_inv a b (p16727 a b)
theorem p16729 : (c4884 a b) * TCGen.eval a b TCGen.a = (c4885 a b) := rfl
theorem p16730 : (c4885 a b) * TCGen.eval a b TCGen.A = (c4884 a b) := tc_inv a b (p16729 a b)
theorem p16731 : (c4885 a b) * TCGen.eval a b TCGen.B = (c4886 a b) := rfl
theorem p16732 : (c4886 a b) * TCGen.eval a b TCGen.b = (c4885 a b) := tc_inv a b (p16731 a b)
theorem p16733 : (c4886 a b) * TCGen.eval a b TCGen.B = (c4829 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p9414 a b)) (p793 a b)) (p9448 a b)) (p9450 a b)) (p16725 a b)) (p16727 a b)) (p16729 a b)) (p16731 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p279 a b)) (p9631 a b)) (p16549 a b)) rfl
theorem p16734 : (c4829 a b) * TCGen.eval a b TCGen.b = (c4886 a b) := tc_inv a b (p16733 a b)
theorem p16735 : (c4782 a b) * TCGen.eval a b TCGen.a = (c4887 a b) := rfl
theorem p16737 : (c4887 a b) * TCGen.eval a b TCGen.a = (c4888 a b) := rfl
theorem p16739 : (c4888 a b) * TCGen.eval a b TCGen.b = (c4889 a b) := rfl
theorem p16741 : (c4889 a b) * TCGen.eval a b TCGen.a = (c4890 a b) := rfl
theorem p16743 : (c4890 a b) * TCGen.eval a b TCGen.a = (c4891 a b) := rfl
theorem p16745 : (c4891 a b) * TCGen.eval a b TCGen.a = (c4892 a b) := rfl
theorem p16746 : (c4892 a b) * TCGen.eval a b TCGen.A = (c4891 a b) := tc_inv a b (p16745 a b)
theorem p16747 : (c4892 a b) * TCGen.eval a b TCGen.b = (c4893 a b) := rfl
theorem p16749 : (c4893 a b) * TCGen.eval a b TCGen.a = (c4844 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p9414 a b)) (p794 a b)) (p13265 a b)) (p16397 a b)) (p16430 a b)) (p16735 a b)) (p16737 a b)) (p16739 a b)) (p16741 a b)) (p16743 a b)) (p16745 a b)) (p16747 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p16568 a b)) (p16558 a b)) (p16624 a b)) rfl
theorem p16750 : (c4844 a b) * TCGen.eval a b TCGen.A = (c4893 a b) := tc_inv a b (p16749 a b)
theorem p16751 : (c1604 a b) * TCGen.eval a b TCGen.b = (c4894 a b) := rfl
theorem p16752 : (c4894 a b) * TCGen.eval a b TCGen.B = (c1604 a b) := tc_inv a b (p16751 a b)
theorem p16753 : (c4894 a b) * TCGen.eval a b TCGen.A = (c4895 a b) := rfl
theorem p16754 : (c4895 a b) * TCGen.eval a b TCGen.a = (c4894 a b) := tc_inv a b (p16753 a b)
theorem p16755 : (c4894 a b) * TCGen.eval a b TCGen.a = (c4896 a b) := rfl
theorem p16756 : (c4896 a b) * TCGen.eval a b TCGen.A = (c4894 a b) := tc_inv a b (p16755 a b)
theorem p16757 : (c4896 a b) * TCGen.eval a b TCGen.b = (c2788 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p9414 a b)) (p794 a b)) (p796 a b)) (p798 a b)) (p799 a b)) (p13589 a b)) (p16751 a b)) (p16753 a b)) (p16754 a b)) (p16755 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p9414 a b)) (p793 a b)) (p13279 a b)) (p9210 a b)) (p9209 a b)) rfl
theorem p16758 : (c2788 a b) * TCGen.eval a b TCGen.B = (c4896 a b) := tc_inv a b (p16757 a b)
theorem p16759 : (c4702 a b) * TCGen.eval a b TCGen.a = (c4897 a b) := rfl
theorem p16760 : (c4897 a b) * TCGen.eval a b TCGen.A = (c4702 a b) := tc_inv a b (p16759 a b)
theorem p16761 : (c4897 a b) * TCGen.eval a b TCGen.a = (c4898 a b) := rfl
theorem p16762 : (c4898 a b) * TCGen.eval a b TCGen.A = (c4897 a b) := tc_inv a b (p16761 a b)
theorem p16763 : (c4898 a b) * TCGen.eval a b TCGen.b = (c4899 a b) := rfl
theorem p16764 : (c4899 a b) * TCGen.eval a b TCGen.B = (c4898 a b) := tc_inv a b (p16763 a b)
theorem p16765 : (c4899 a b) * TCGen.eval a b TCGen.b = (c4900 a b) := rfl
theorem p16766 : (c4900 a b) * TCGen.eval a b TCGen.B = (c4899 a b) := tc_inv a b (p16765 a b)
theorem p16767 : (c4900 a b) * TCGen.eval a b TCGen.a = (c4901 a b) := rfl
theorem p16768 : (c4901 a b) * TCGen.eval a b TCGen.A = (c4900 a b) := tc_inv a b (p16767 a b)
theorem p16769 : (c4901 a b) * TCGen.eval a b TCGen.a = (c4902 a b) := rfl
theorem p16770 : (c4902 a b) * TCGen.eval a b TCGen.A = (c4901 a b) := tc_inv a b (p16769 a b)
theorem p16771 : (c4902 a b) * TCGen.eval a b TCGen.b = (c4903 a b) := rfl
theorem p16772 : (c4903 a b) * TCGen.eval a b TCGen.B = (c4902 a b) := tc_inv a b (p16771 a b)
theorem p16773 : (c4903 a b) * TCGen.eval a b TCGen.b = (c4904 a b) := rfl
theorem p16774 : (c4904 a b) * TCGen.eval a b TCGen.B = (c4903 a b) := tc_inv a b (p16773 a b)
theorem p16775 : (c4904 a b) * TCGen.eval a b TCGen.a = (c4829 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p9414 a b)) (p794 a b)) (p796 a b)) (p16193 a b)) (p16759 a b)) (p16761 a b)) (p16763 a b)) (p16765 a b)) (p16767 a b)) (p16769 a b)) (p16771 a b)) (p16773 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p16568 a b)) (p9634 a b)) (p16549 a b)) rfl
theorem p16776 : (c4829 a b) * TCGen.eval a b TCGen.A = (c4904 a b) := tc_inv a b (p16775 a b)
theorem p16777 : (c4832 a b) * TCGen.eval a b TCGen.B = (c4905 a b) := rfl
theorem p16778 : (c4905 a b) * TCGen.eval a b TCGen.b = (c4832 a b) := tc_inv a b (p16777 a b)
theorem p16779 : (c4905 a b) * TCGen.eval a b TCGen.A = (c4906 a b) := rfl
theorem p16780 : (c4906 a b) * TCGen.eval a b TCGen.a = (c4905 a b) := tc_inv a b (p16779 a b)
theorem p16781 : (c4905 a b) * TCGen.eval a b TCGen.a = (c4907 a b) := rfl
theorem p16782 : (c4907 a b) * TCGen.eval a b TCGen.A = (c4905 a b) := tc_inv a b (p16781 a b)
theorem p16783 : (c4907 a b) * TCGen.eval a b TCGen.B = (c4779 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p9414 a b)) (p794 a b)) (p16405 a b)) (p16495 a b)) (p16494 a b)) (p16591 a b)) (p16777 a b)) (p16779 a b)) (p16780 a b)) (p16781 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p9414 a b)) (p16582 a b)) (p16578 a b)) (p16419 a b)) (p16418 a b)) rfl
theorem p16784 : (c4779 a b) * TCGen.eval a b TCGen.b = (c4907 a b) := tc_inv a b (p16783 a b)
theorem p16785 : (c4898 a b) * TCGen.eval a b TCGen.B = (c4908 a b) := rfl
theorem p16786 : (c4908 a b) * TCGen.eval a b TCGen.b = (c4898 a b) := tc_inv a b (p16785 a b)
theorem p16787 : (c4908 a b) * TCGen.eval a b TCGen.B = (c4909 a b) := rfl
theorem p16788 : (c4909 a b) * TCGen.eval a b TCGen.b = (c4908 a b) := tc_inv a b (p16787 a b)
theorem p16789 : (c4909 a b) * TCGen.eval a b TCGen.a = (c4910 a b) := rfl
theorem p16790 : (c4910 a b) * TCGen.eval a b TCGen.A = (c4909 a b) := tc_inv a b (p16789 a b)
theorem p16791 : (c4910 a b) * TCGen.eval a b TCGen.a = (c4911 a b) := rfl
theorem p16792 : (c4911 a b) * TCGen.eval a b TCGen.A = (c4910 a b) := tc_inv a b (p16791 a b)
theorem p16793 : (c4911 a b) * TCGen.eval a b TCGen.B = (c4912 a b) := rfl
theorem p16794 : (c4912 a b) * TCGen.eval a b TCGen.b = (c4911 a b) := tc_inv a b (p16793 a b)
theorem p16795 : (c4912 a b) * TCGen.eval a b TCGen.B = (c4904 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p9414 a b)) (p794 a b)) (p16405 a b)) (p16196 a b)) (p16759 a b)) (p16761 a b)) (p16785 a b)) (p16787 a b)) (p16789 a b)) (p16791 a b)) (p16793 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p279 a b)) (p9631 a b)) (p16549 a b)) (p16776 a b)) rfl
theorem p16796 : (c4904 a b) * TCGen.eval a b TCGen.b = (c4912 a b) := tc_inv a b (p16795 a b)
theorem p16797 : (c4827 a b) * TCGen.eval a b TCGen.B = (c4913 a b) := rfl
theorem p16798 : (c4913 a b) * TCGen.eval a b TCGen.b = (c4827 a b) := tc_inv a b (p16797 a b)
theorem p16799 : (c4913 a b) * TCGen.eval a b TCGen.a = (c4914 a b) := rfl
theorem p16800 : (c4914 a b) * TCGen.eval a b TCGen.A = (c4913 a b) := tc_inv a b (p16799 a b)
theorem p16801 : (c4914 a b) * TCGen.eval a b TCGen.b = (c4915 a b) := rfl
theorem p16802 : (c4915 a b) * TCGen.eval a b TCGen.B = (c4914 a b) := tc_inv a b (p16801 a b)
theorem p16803 : (c4915 a b) * TCGen.eval a b TCGen.a = (c4916 a b) := rfl
theorem p16804 : (c4916 a b) * TCGen.eval a b TCGen.A = (c4915 a b) := tc_inv a b (p16803 a b)
theorem p16805 : (c4916 a b) * TCGen.eval a b TCGen.B = (c4917 a b) := rfl
theorem p16806 : (c4917 a b) * TCGen.eval a b TCGen.b = (c4916 a b) := tc_inv a b (p16805 a b)
theorem p16807 : (c4917 a b) * TCGen.eval a b TCGen.a = (c4918 a b) := rfl
theorem p16808 : (c4918 a b) * TCGen.eval a b TCGen.A = (c4917 a b) := tc_inv a b (p16807 a b)
theorem p16809 : (c4918 a b) * TCGen.eval a b TCGen.b = (c3888 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p9414 a b)) (p16582 a b)) (p16575 a b)) (p16797 a b)) (p16799 a b)) (p16801 a b)) (p16803 a b)) (p16805 a b)) (p16807 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p279 a b)) (p281 a b)) (p9500 a b)) (p9481 a b)) (p9679 a b)) (p12844 a b)) rfl
theorem p16810 : (c3888 a b) * TCGen.eval a b TCGen.B = (c4918 a b) := tc_inv a b (p16809 a b)
theorem p16811 : (c4907 a b) * TCGen.eval a b TCGen.a = (c4919 a b) := rfl
theorem p16812 : (c4919 a b) * TCGen.eval a b TCGen.A = (c4907 a b) := tc_inv a b (p16811 a b)
theorem p16813 : (c4919 a b) * TCGen.eval a b TCGen.b = (c4920 a b) := rfl
theorem p16814 : (c4920 a b) * TCGen.eval a b TCGen.B = (c4919 a b) := tc_inv a b (p16813 a b)
theorem p16815 : (c4920 a b) * TCGen.eval a b TCGen.A = (c4921 a b) := rfl
theorem p16816 : (c4921 a b) * TCGen.eval a b TCGen.a = (c4920 a b) := tc_inv a b (p16815 a b)
theorem p16817 : (c4921 a b) * TCGen.eval a b TCGen.b = (c4922 a b) := rfl
theorem p16818 : (c4922 a b) * TCGen.eval a b TCGen.B = (c4921 a b) := tc_inv a b (p16817 a b)
theorem p16819 : (c4922 a b) * TCGen.eval a b TCGen.a = (c4923 a b) := rfl
theorem p16820 : (c4923 a b) * TCGen.eval a b TCGen.A = (c4922 a b) := tc_inv a b (p16819 a b)
theorem p16821 : (c4923 a b) * TCGen.eval a b TCGen.b = (c4924 a b) := rfl
theorem p16822 : (c4924 a b) * TCGen.eval a b TCGen.B = (c4923 a b) := tc_inv a b (p16821 a b)
theorem p16823 : (c4924 a b) * TCGen.eval a b TCGen.A = (c4925 a b) := rfl
theorem p16824 : (c4925 a b) * TCGen.eval a b TCGen.a = (c4924 a b) := tc_inv a b (p16823 a b)
theorem p16825 : (c4925 a b) * TCGen.eval a b TCGen.b = (c4926 a b) := rfl
theorem p16826 : (c4926 a b) * TCGen.eval a b TCGen.B = (c4925 a b) := tc_inv a b (p16825 a b)
theorem p16827 : (c4926 a b) * TCGen.eval a b TCGen.a = (c1078 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p9414 a b)) (p16582 a b)) (p16578 a b)) (p16784 a b)) (p16811 a b)) (p16813 a b)) (p16815 a b)) (p16817 a b)) (p16819 a b)) (p16821 a b)) (p16823 a b)) (p16825 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p16568 a b)) (p16555 a b)) (p16539 a b)) rfl
theorem p16828 : (c1078 a b) * TCGen.eval a b TCGen.A = (c4926 a b) := tc_inv a b (p16827 a b)
theorem p16829 : (c4779 a b) * TCGen.eval a b TCGen.B = (c4927 a b) := rfl
theorem p16831 : (c4927 a b) * TCGen.eval a b TCGen.a = (c4928 a b) := rfl
theorem p16833 : (c4928 a b) * TCGen.eval a b TCGen.b = (c4929 a b) := rfl
theorem p16835 : (c4929 a b) * TCGen.eval a b TCGen.A = (c4930 a b) := rfl
theorem p16836 : (c4930 a b) * TCGen.eval a b TCGen.a = (c4929 a b) := tc_inv a b (p16835 a b)
theorem p16837 : (c4930 a b) * TCGen.eval a b TCGen.B = (c4931 a b) := rfl
theorem p16838 : (c4931 a b) * TCGen.eval a b TCGen.b = (c4930 a b) := tc_inv a b (p16837 a b)
theorem p16839 : (c4931 a b) * TCGen.eval a b TCGen.a = (c4932 a b) := rfl
theorem p16840 : (c4932 a b) * TCGen.eval a b TCGen.A = (c4931 a b) := tc_inv a b (p16839 a b)
theorem p16841 : (c4932 a b) * TCGen.eval a b TCGen.b = (c4933 a b) := rfl
theorem p16842 : (c4933 a b) * TCGen.eval a b TCGen.B = (c4932 a b) := tc_inv a b (p16841 a b)
theorem p16843 : (c4933 a b) * TCGen.eval a b TCGen.A = (c4934 a b) := rfl
theorem p16844 : (c4934 a b) * TCGen.eval a b TCGen.a = (c4933 a b) := tc_inv a b (p16843 a b)
theorem p16845 : (c4934 a b) * TCGen.eval a b TCGen.B = (c2949 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p9414 a b)) (p16582 a b)) (p16578 a b)) (p16829 a b)) (p16831 a b)) (p16833 a b)) (p16835 a b)) (p16837 a b)) (p16839 a b)) (p16841 a b)) (p16843 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p279 a b)) (p12077 a b)) (p12087 a b)) (p12083 a b)) rfl
theorem p16846 : (c2949 a b) * TCGen.eval a b TCGen.b = (c4934 a b) := tc_inv a b (p16845 a b)
theorem p16847 : (c4913 a b) * TCGen.eval a b TCGen.B = (c4935 a b) := rfl
theorem p16849 : (c4935 a b) * TCGen.eval a b TCGen.B = (c4936 a b) := rfl
theorem p16850 : (c4936 a b) * TCGen.eval a b TCGen.b = (c4935 a b) := tc_inv a b (p16849 a b)
theorem p16851 : (c4936 a b) * TCGen.eval a b TCGen.a = (c4937 a b) := rfl
theorem p16852 : (c4937 a b) * TCGen.eval a b TCGen.A = (c4936 a b) := tc_inv a b (p16851 a b)
theorem p16853 : (c4937 a b) * TCGen.eval a b TCGen.B = (c4938 a b) := rfl
theorem p16854 : (c4938 a b) * TCGen.eval a b TCGen.b = (c4937 a b) := tc_inv a b (p16853 a b)
theorem p16855 : (c4938 a b) * TCGen.eval a b TCGen.B = (c4823 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p9414 a b)) (p793 a b)) (p9448 a b)) (p9642 a b)) (p16575 a b)) (p16797 a b)) (p16847 a b)) (p16849 a b)) (p16851 a b)) (p16853 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c110 a b)) (p279 a b)) (p9631 a b)) (p9633 a b)) (p16558 a b)) (p16529 a b)) rfl
theorem p16856 : (c4823 a b) * TCGen.eval a b TCGen.b = (c4938 a b) := tc_inv a b (p16855 a b)
theorem p16857 : (c4842 a b) * TCGen.eval a b TCGen.a = (c4939 a b) := rfl
theorem p16858 : (c4939 a b) * TCGen.eval a b TCGen.A = (c4842 a b) := tc_inv a b (p16857 a b)
theorem p16860 : (c4842 a b) * TCGen.eval a b TCGen.B = (c4940 a b) := rfl
theorem p16863 : (c4840 a b) * TCGen.eval a b TCGen.b = (c4941 a b) := rfl
theorem p16864 : (c4941 a b) * TCGen.eval a b TCGen.B = (c4840 a b) := tc_inv a b (p16863 a b)
theorem p16866 : (c2837 a b) * TCGen.eval a b TCGen.B = (c4942 a b) := rfl
theorem p16867 : (c4942 a b) * TCGen.eval a b TCGen.b = (c2837 a b) := tc_inv a b (p16866 a b)
theorem p16868 : (c4942 a b) * TCGen.eval a b TCGen.a = (c4886 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p12087 a b)) (p9334 a b)) (p16866 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p9631 a b)) (p16549 a b)) (p16734 a b)) rfl
theorem p16869 : (c4886 a b) * TCGen.eval a b TCGen.A = (c4942 a b) := tc_inv a b (p16868 a b)
theorem p16870 : (c1467 a b) * TCGen.eval a b TCGen.a = (c4943 a b) := rfl
theorem p16871 : (c4943 a b) * TCGen.eval a b TCGen.A = (c1467 a b) := tc_inv a b (p16870 a b)
theorem p16872 : (c4943 a b) * TCGen.eval a b TCGen.b = (c4944 a b) := rfl
theorem p16873 : (c4944 a b) * TCGen.eval a b TCGen.B = (c4943 a b) := tc_inv a b (p16872 a b)
theorem p16874 : (c4944 a b) * TCGen.eval a b TCGen.a = (c4808 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p1616 a b)) (p4439 a b)) (p4441 a b)) (p16870 a b)) (p16872 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p280 a b)) (p278 a b)) (p13266 a b)) (p16405 a b)) (p16495 a b)) rfl
theorem p16875 : (c4808 a b) * TCGen.eval a b TCGen.A = (c4944 a b) := tc_inv a b (p16874 a b)
theorem p16876 : (c3878 a b) * TCGen.eval a b TCGen.B = (c4904 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p1616 a b)) (p1614 a b)) (p12045 a b)) (p1351 a b)) (p4438 a b)) (p8462 a b)) (p12819 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p9631 a b)) (p16549 a b)) (p16776 a b)) rfl
theorem p16877 : (c3878 a b) = (c4912 a b) := tc_col_i a b (p16876 a b) (p16796 a b) rfl
theorem p16878 : (c4912 a b) = (c3878 a b) := tc_sym (p16877 a b)
theorem p16879 : (c3878 a b) = (c4912 a b) := tc_sym (p16878 a b)
theorem p16880 : (c3879 a b) = (c4911 a b) := tc_col a b (p16879 a b) (p12821 a b) (p16794 a b)
theorem p16881 : (c4911 a b) = (c3879 a b) := tc_sym (p16880 a b)
theorem p16882 : (c3878 a b) = (c4912 a b) := tc_sym (p16878 a b)
theorem p16883 : (c3878 a b) * TCGen.eval a b TCGen.B = (c4904 a b) := tc_cong a b (p16882 a b) (p16795 a b) rfl
theorem p16885 : (c3879 a b) = (c4911 a b) := tc_sym (p16881 a b)
theorem p16886 : (c3880 a b) = (c4910 a b) := tc_col a b (p16885 a b) (p12823 a b) (p16792 a b)
theorem p16887 : (c4910 a b) = (c3880 a b) := tc_sym (p16886 a b)
theorem p16888 : (c3880 a b) = (c4910 a b) := tc_sym (p16887 a b)
theorem p16889 : (c3880 a b) * TCGen.eval a b TCGen.A = (c4909 a b) := tc_cong a b (p16888 a b) (p16790 a b) rfl
theorem p16890 : (c4909 a b) * TCGen.eval a b TCGen.a = (c3880 a b) := tc_inv a b (p16889 a b)
theorem p16891 : (c4875 a b) * TCGen.eval a b TCGen.A = (c4945 a b) := rfl
theorem p16892 : (c4945 a b) * TCGen.eval a b TCGen.a = (c4875 a b) := tc_inv a b (p16891 a b)
theorem p16893 : (c4945 a b) * TCGen.eval a b TCGen.a = (c4870 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p2305 a b)) (p16448 a b)) (p16447 a b)) (p16702 a b)) (p16891 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p12087 a b)) (p12083 a b)) (p12084 a b)) (p16689 a b)) rfl
theorem p16894 : (c4875 a b) = (c4870 a b) := tc_col a b rfl (p16892 a b) (p16893 a b)
theorem p16895 : (c4870 a b) = (c4875 a b) := tc_sym (p16894 a b)
theorem p16896 : (c4875 a b) = (c4870 a b) := tc_sym (p16895 a b)
theorem p16897 : (c4870 a b) = (c4875 a b) := tc_sym (p16896 a b)
theorem p16898 : (c4870 a b) * TCGen.eval a b TCGen.A = (c4945 a b) := tc_cong a b (p16897 a b) (p16891 a b) rfl
theorem p16900 : (c4870 a b) = (c4875 a b) := tc_sym (p16896 a b)
theorem p16901 : (c4871 a b) = (c783 a b) := tc_col a b (p16900 a b) (p16691 a b) (p16703 a b)
theorem p16902 : (c783 a b) = (c4871 a b) := tc_sym (p16901 a b)
theorem p16903 : (c4871 a b) = (c783 a b) := tc_sym (p16902 a b)
theorem p16904 : (c783 a b) = (c4871 a b) := tc_sym (p16903 a b)
theorem p16905 : (c784 a b) = (c4872 a b) := tc_col a b (p16904 a b) (p2307 a b) (p16693 a b)
theorem p16906 : (c4872 a b) = (c784 a b) := tc_sym (p16905 a b)
theorem p16907 : (c783 a b) = (c4871 a b) := tc_sym (p16903 a b)
theorem p16908 : (c783 a b) * TCGen.eval a b TCGen.b = (c4870 a b) := tc_cong a b (p16907 a b) (p16692 a b) rfl
theorem p16909 : (c4870 a b) * TCGen.eval a b TCGen.B = (c783 a b) := tc_inv a b (p16908 a b)
theorem p16910 : (c784 a b) = (c4872 a b) := tc_sym (p16906 a b)
theorem p16911 : (c4747 a b) = (c4737 a b) := tc_col a b (p16910 a b) (p16317 a b) (p16695 a b)
theorem p16912 : (c4737 a b) = (c4747 a b) := tc_sym (p16911 a b)
theorem p16913 : (c4747 a b) = (c4737 a b) := tc_sym (p16912 a b)
theorem p16914 : (c4737 a b) = (c4747 a b) := tc_sym (p16913 a b)
theorem p16915 : (c4738 a b) = (c4748 a b) := tc_col a b (p16914 a b) (p16295 a b) (p16319 a b)
theorem p16916 : (c4748 a b) = (c4738 a b) := tc_sym (p16915 a b)
theorem p16917 : (c4737 a b) = (c4747 a b) := tc_sym (p16913 a b)
theorem p16918 : (c4737 a b) * TCGen.eval a b TCGen.b = (c784 a b) := tc_cong a b (p16917 a b) (p16318 a b) rfl
theorem p16919 : (c784 a b) * TCGen.eval a b TCGen.B = (c4737 a b) := tc_inv a b (p16918 a b)
theorem p16920 : (c4738 a b) = (c4748 a b) := tc_sym (p16916 a b)
theorem p16921 : (c4739 a b) = (c4749 a b) := tc_col a b (p16920 a b) (p16297 a b) (p16321 a b)
theorem p16922 : (c4749 a b) = (c4739 a b) := tc_sym (p16921 a b)
theorem p16923 : (c4739 a b) = (c4749 a b) := tc_sym (p16922 a b)
theorem p16924 : (c4739 a b) * TCGen.eval a b TCGen.B = (c4750 a b) := tc_cong a b (p16923 a b) (p16323 a b) rfl
theorem p16925 : (c4750 a b) * TCGen.eval a b TCGen.b = (c4739 a b) := tc_inv a b (p16924 a b)
theorem p16926 : (c4870 a b) * TCGen.eval a b TCGen.a = (c4946 a b) := rfl
theorem p16927 : (c4946 a b) * TCGen.eval a b TCGen.A = (c4870 a b) := tc_inv a b (p16926 a b)
theorem p16928 : (c4946 a b) * TCGen.eval a b TCGen.b = (c4947 a b) := rfl
theorem p16930 : (c4947 a b) * TCGen.eval a b TCGen.b = (c4948 a b) := rfl
theorem p16931 : (c4948 a b) * TCGen.eval a b TCGen.B = (c4947 a b) := tc_inv a b (p16930 a b)
theorem p16932 : (c4948 a b) * TCGen.eval a b TCGen.a = (c4940 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p2305 a b)) (p16908 a b)) (p16926 a b)) (p16928 a b)) (p16930 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p280 a b)) (p16568 a b)) (p16558 a b)) (p16627 a b)) (p16860 a b)) rfl
theorem p16933 : (c4940 a b) * TCGen.eval a b TCGen.A = (c4948 a b) := tc_inv a b (p16932 a b)
theorem p16934 : (c4946 a b) * TCGen.eval a b TCGen.B = (c4949 a b) := rfl
theorem p16936 : (c4949 a b) * TCGen.eval a b TCGen.B = (c4950 a b) := rfl
theorem p16938 : (c4950 a b) * TCGen.eval a b TCGen.a = (c4938 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p12087 a b)) (p16689 a b)) (p16926 a b)) (p16934 a b)) (p16936 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p9631 a b)) (p9633 a b)) (p16558 a b)) (p16529 a b)) (p16856 a b)) rfl
theorem p16939 : (c4938 a b) * TCGen.eval a b TCGen.A = (c4950 a b) := tc_inv a b (p16938 a b)
theorem p16940 : (c2854 a b) * TCGen.eval a b TCGen.a = (c4951 a b) := rfl
theorem p16941 : (c4951 a b) * TCGen.eval a b TCGen.A = (c2854 a b) := tc_inv a b (p16940 a b)
theorem p16942 : (c4951 a b) * TCGen.eval a b TCGen.B = (c4952 a b) := rfl
theorem p16944 : (c4952 a b) * TCGen.eval a b TCGen.a = (c4953 a b) := rfl
theorem p16946 : (c4953 a b) * TCGen.eval a b TCGen.a = (c4954 a b) := rfl
theorem p16947 : (c4954 a b) * TCGen.eval a b TCGen.A = (c4953 a b) := tc_inv a b (p16946 a b)
theorem p16948 : (c4954 a b) * TCGen.eval a b TCGen.a = (c4955 a b) := rfl
theorem p16949 : (c4955 a b) * TCGen.eval a b TCGen.A = (c4954 a b) := tc_inv a b (p16948 a b)
theorem p16950 : (c4955 a b) * TCGen.eval a b TCGen.B = (c4956 a b) := rfl
theorem p16951 : (c4956 a b) * TCGen.eval a b TCGen.b = (c4955 a b) := tc_inv a b (p16950 a b)
theorem p16952 : (c4956 a b) * TCGen.eval a b TCGen.a = (c4904 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p1616 a b)) (p1617 a b)) (p9500 a b)) (p9400 a b)) (p9402 a b)) (p16940 a b)) (p16942 a b)) (p16944 a b)) (p16946 a b)) (p16948 a b)) (p16950 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p9631 a b)) (p16549 a b)) (p16776 a b)) rfl
theorem p16953 : (c4904 a b) * TCGen.eval a b TCGen.A = (c4956 a b) := tc_inv a b (p16952 a b)
theorem p16954 : (c1468 a b) * TCGen.eval a b TCGen.A = (c4957 a b) := rfl
theorem p16955 : (c4957 a b) * TCGen.eval a b TCGen.a = (c1468 a b) := tc_inv a b (p16954 a b)
theorem p16956 : (c1468 a b) * TCGen.eval a b TCGen.a = (c4958 a b) := rfl
theorem p16957 : (c4958 a b) * TCGen.eval a b TCGen.A = (c1468 a b) := tc_inv a b (p16956 a b)
theorem p16958 : (c4958 a b) * TCGen.eval a b TCGen.b = (c2949 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p1616 a b)) (p4439 a b)) (p16716 a b)) (p16715 a b)) (p4441 a b)) (p4443 a b)) (p16954 a b)) (p16955 a b)) (p16956 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p12087 a b)) (p12083 a b)) (p9669 a b)) (p9668 a b)) rfl
theorem p16959 : (c2949 a b) * TCGen.eval a b TCGen.B = (c4958 a b) := tc_inv a b (p16958 a b)
theorem p16960 : (c2576 a b) * TCGen.eval a b TCGen.a = (c4959 a b) := rfl
theorem p16961 : (c4959 a b) * TCGen.eval a b TCGen.A = (c2576 a b) := tc_inv a b (p16960 a b)
theorem p16962 : (c4959 a b) * TCGen.eval a b TCGen.b = (c4960 a b) := rfl
theorem p16964 : (c4960 a b) * TCGen.eval a b TCGen.b = (c4961 a b) := rfl
theorem p16966 : (c4961 a b) * TCGen.eval a b TCGen.a = (c4962 a b) := rfl
theorem p16967 : (c4962 a b) * TCGen.eval a b TCGen.A = (c4961 a b) := tc_inv a b (p16966 a b)
theorem p16968 : (c4962 a b) * TCGen.eval a b TCGen.a = (c4963 a b) := rfl
theorem p16969 : (c4963 a b) * TCGen.eval a b TCGen.A = (c4962 a b) := tc_inv a b (p16968 a b)
theorem p16970 : (c4963 a b) * TCGen.eval a b TCGen.b = (c4877 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p1616 a b)) (p4439 a b)) (p9512 a b)) (p8430 a b)) (p16960 a b)) (p16962 a b)) (p16964 a b)) (p16966 a b)) (p16968 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p280 a b)) (p16568 a b)) (p16558 a b)) (p16624 a b)) (p16710 a b)) rfl
theorem p16971 : (c4877 a b) * TCGen.eval a b TCGen.B = (c4963 a b) := tc_inv a b (p16970 a b)
theorem p16972 : (c3868 a b) * TCGen.eval a b TCGen.B = (c4718 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p1616 a b)) (p1614 a b)) (p1562 a b)) (p1561 a b)) (p12045 a b)) (p12052 a b)) (p14002 a b)) (p14001 a b)) (p12795 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p2305 a b)) (p16448 a b)) (p16237 a b)) (p16236 a b)) rfl
theorem p16973 : (c4718 a b) * TCGen.eval a b TCGen.b = (c3868 a b) := tc_inv a b (p16972 a b)
theorem p16974 : (c4959 a b) * TCGen.eval a b TCGen.B = (c4964 a b) := rfl
theorem p16976 : (c4964 a b) * TCGen.eval a b TCGen.B = (c4965 a b) := rfl
theorem p16977 : (c4965 a b) * TCGen.eval a b TCGen.b = (c4964 a b) := tc_inv a b (p16976 a b)
theorem p16978 : (c4965 a b) * TCGen.eval a b TCGen.a = (c4966 a b) := rfl
theorem p16980 : (c4966 a b) * TCGen.eval a b TCGen.a = (c4967 a b) := rfl
theorem p16982 : (c4967 a b) * TCGen.eval a b TCGen.B = (c4968 a b) := rfl
theorem p16984 : (c4968 a b) * TCGen.eval a b TCGen.B = (c4844 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p1616 a b)) (p1614 a b)) (p4447 a b)) (p8430 a b)) (p16960 a b)) (p16974 a b)) (p16976 a b)) (p16978 a b)) (p16980 a b)) (p16982 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p9631 a b)) (p9633 a b)) (p16558 a b)) (p16624 a b)) rfl
theorem p16985 : (c4844 a b) * TCGen.eval a b TCGen.b = (c4968 a b) := tc_inv a b (p16984 a b)
theorem p16986 : (c4738 a b) * TCGen.eval a b TCGen.b = (c4969 a b) := rfl
theorem p16987 : (c4969 a b) * TCGen.eval a b TCGen.B = (c4738 a b) := tc_inv a b (p16986 a b)
theorem p16988 : (c4969 a b) * TCGen.eval a b TCGen.a = (c4970 a b) := rfl
theorem p16989 : (c4970 a b) * TCGen.eval a b TCGen.A = (c4969 a b) := tc_inv a b (p16988 a b)
theorem p16990 : (c4970 a b) * TCGen.eval a b TCGen.B = (c4971 a b) := rfl
theorem p16991 : (c4971 a b) * TCGen.eval a b TCGen.b = (c4970 a b) := tc_inv a b (p16990 a b)
theorem p16992 : (c4971 a b) * TCGen.eval a b TCGen.a = (c4972 a b) := rfl
theorem p16993 : (c4972 a b) * TCGen.eval a b TCGen.A = (c4971 a b) := tc_inv a b (p16992 a b)
theorem p16994 : (c4972 a b) * TCGen.eval a b TCGen.b = (c4973 a b) := rfl
theorem p16995 : (c4973 a b) * TCGen.eval a b TCGen.B = (c4972 a b) := tc_inv a b (p16994 a b)
theorem p16996 : (c4973 a b) * TCGen.eval a b TCGen.a = (c4974 a b) := rfl
theorem p16997 : (c4974 a b) * TCGen.eval a b TCGen.A = (c4973 a b) := tc_inv a b (p16996 a b)
theorem p16998 : (c4974 a b) * TCGen.eval a b TCGen.B = (c4975 a b) := rfl
theorem p16999 : (c4975 a b) * TCGen.eval a b TCGen.b = (c4974 a b) := tc_inv a b (p16998 a b)
theorem p17000 : (c4975 a b) * TCGen.eval a b TCGen.a = (c4882 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p2305 a b)) (p2307 a b)) (p16919 a b)) (p16295 a b)) (p16986 a b)) (p16988 a b)) (p16990 a b)) (p16992 a b)) (p16994 a b)) (p16996 a b)) (p16998 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p9631 a b)) (p16549 a b)) (p16724 a b)) rfl
theorem p17001 : (c4882 a b) * TCGen.eval a b TCGen.A = (c4975 a b) := tc_inv a b (p17000 a b)
theorem p17002 : (c3869 a b) * TCGen.eval a b TCGen.b = (c4976 a b) := rfl
theorem p17004 : (c4976 a b) * TCGen.eval a b TCGen.A = (c4977 a b) := rfl
theorem p17006 : (c4977 a b) * TCGen.eval a b TCGen.b = (c4978 a b) := rfl
theorem p17008 : (c4978 a b) * TCGen.eval a b TCGen.a = (c4979 a b) := rfl
theorem p17009 : (c4979 a b) * TCGen.eval a b TCGen.A = (c4978 a b) := tc_inv a b (p17008 a b)
theorem p17010 : (c4979 a b) * TCGen.eval a b TCGen.b = (c4980 a b) := rfl
theorem p17011 : (c4980 a b) * TCGen.eval a b TCGen.B = (c4979 a b) := tc_inv a b (p17010 a b)
theorem p17012 : (c4980 a b) * TCGen.eval a b TCGen.A = (c4896 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p2305 a b)) (p16448 a b)) (p16973 a b)) (p12797 a b)) (p17002 a b)) (p17004 a b)) (p17006 a b)) (p17008 a b)) (p17010 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p280 a b)) (p9414 a b)) (p793 a b)) (p13279 a b)) (p16758 a b)) rfl
theorem p17013 : (c4896 a b) * TCGen.eval a b TCGen.a = (c4980 a b) := tc_inv a b (p17012 a b)
theorem p17014 : (c4720 a b) * TCGen.eval a b TCGen.b = (c4981 a b) := rfl
theorem p17015 : (c4981 a b) * TCGen.eval a b TCGen.B = (c4720 a b) := tc_inv a b (p17014 a b)
theorem p17016 : (c4981 a b) * TCGen.eval a b TCGen.A = (c4982 a b) := rfl
theorem p17017 : (c4982 a b) * TCGen.eval a b TCGen.a = (c4981 a b) := tc_inv a b (p17016 a b)
theorem p17018 : (c4982 a b) * TCGen.eval a b TCGen.B = (c4983 a b) := rfl
theorem p17019 : (c4983 a b) * TCGen.eval a b TCGen.b = (c4982 a b) := tc_inv a b (p17018 a b)
theorem p17020 : (c4983 a b) * TCGen.eval a b TCGen.a = (c4984 a b) := rfl
theorem p17022 : (c4984 a b) * TCGen.eval a b TCGen.b = (c4985 a b) := rfl
theorem p17024 : (c4985 a b) * TCGen.eval a b TCGen.A = (c4986 a b) := rfl
theorem p17026 : (c4986 a b) * TCGen.eval a b TCGen.B = (c4987 a b) := rfl
theorem p17027 : (c4987 a b) * TCGen.eval a b TCGen.b = (c4986 a b) := tc_inv a b (p17026 a b)
theorem p17028 : (c4987 a b) * TCGen.eval a b TCGen.a = (c4831 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p2305 a b)) (p16448 a b)) (p16238 a b)) (p16240 a b)) (p17014 a b)) (p17016 a b)) (p17018 a b)) (p17020 a b)) (p17022 a b)) (p17024 a b)) (p17026 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p9631 a b)) (p16583 a b)) (p16587 a b)) rfl
theorem p17029 : (c4831 a b) * TCGen.eval a b TCGen.A = (c4987 a b) := tc_inv a b (p17028 a b)
theorem p17030 : (c4855 a b) * TCGen.eval a b TCGen.b = (c4988 a b) := rfl
theorem p17032 : (c4988 a b) * TCGen.eval a b TCGen.b = (c4989 a b) := rfl
theorem p17033 : (c4989 a b) * TCGen.eval a b TCGen.B = (c4988 a b) := tc_inv a b (p17032 a b)
theorem p17034 : (c4989 a b) * TCGen.eval a b TCGen.a = (c4990 a b) := rfl
theorem p17035 : (c4990 a b) * TCGen.eval a b TCGen.A = (c4989 a b) := tc_inv a b (p17034 a b)
theorem p17036 : (c4990 a b) * TCGen.eval a b TCGen.b = (c4881 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p12077 a b)) (p2305 a b)) (p16908 a b)) (p16690 a b)) (p9334 a b)) (p16653 a b)) (p17030 a b)) (p17032 a b)) (p17034 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c111 a b)) (p280 a b)) (p16568 a b)) (p9634 a b)) (p16549 a b)) (p16724 a b)) (p16722 a b)) rfl
theorem p17037 : (c4881 a b) * TCGen.eval a b TCGen.B = (c4990 a b) := tc_inv a b (p17036 a b)
theorem p17038 : (c4886 a b) * TCGen.eval a b TCGen.a = (c4991 a b) := rfl
theorem p17039 : (c4991 a b) * TCGen.eval a b TCGen.A = (c4886 a b) := tc_inv a b (p17038 a b)
theorem p17041 : (c4942 a b) * TCGen.eval a b TCGen.B = (c4992 a b) := rfl
theorem p17042 : (c4992 a b) * TCGen.eval a b TCGen.b = (c4942 a b) := tc_inv a b (p17041 a b)
theorem p17044 : (c4717 a b) * TCGen.eval a b TCGen.b = (c4993 a b) := rfl
theorem p17045 : (c4993 a b) * TCGen.eval a b TCGen.B = (c4717 a b) := tc_inv a b (p17044 a b)
theorem p17046 : (c4993 a b) * TCGen.eval a b TCGen.a = (c4994 a b) := rfl
theorem p17047 : (c4994 a b) * TCGen.eval a b TCGen.A = (c4993 a b) := tc_inv a b (p17046 a b)
theorem p17048 : (c4994 a b) * TCGen.eval a b TCGen.a = (c2969 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c112 a b)) (p282 a b)) (p12077 a b)) (p2305 a b)) (p2307 a b)) (p16234 a b)) (p17044 a b)) (p17046 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c112 a b)) (p9500 a b)) (p9481 a b)) (p9739 a b)) (p9737 a b)) rfl
theorem p17049 : (c2969 a b) * TCGen.eval a b TCGen.A = (c4994 a b) := tc_inv a b (p17048 a b)
theorem p17050 : (c4943 a b) * TCGen.eval a b TCGen.a = (c4995 a b) := rfl
theorem p17051 : (c4995 a b) * TCGen.eval a b TCGen.A = (c4943 a b) := tc_inv a b (p17050 a b)
theorem p17052 : (c4995 a b) * TCGen.eval a b TCGen.b = (c4996 a b) := rfl
theorem p17053 : (c4996 a b) * TCGen.eval a b TCGen.B = (c4995 a b) := tc_inv a b (p17052 a b)
theorem p17054 : (c4996 a b) * TCGen.eval a b TCGen.a = (c4997 a b) := rfl
theorem p17055 : (c4997 a b) * TCGen.eval a b TCGen.A = (c4996 a b) := tc_inv a b (p17054 a b)
theorem p17056 : (c4997 a b) * TCGen.eval a b TCGen.a = (c4998 a b) := rfl
theorem p17057 : (c4998 a b) * TCGen.eval a b TCGen.A = (c4997 a b) := tc_inv a b (p17056 a b)
theorem p17058 : (c4998 a b) * TCGen.eval a b TCGen.a = (c4999 a b) := rfl
theorem p17059 : (c4999 a b) * TCGen.eval a b TCGen.A = (c4998 a b) := tc_inv a b (p17058 a b)
theorem p17060 : (c4999 a b) * TCGen.eval a b TCGen.b = (c5000 a b) := rfl
theorem p17061 : (c5000 a b) * TCGen.eval a b TCGen.B = (c4999 a b) := tc_inv a b (p17060 a b)
theorem p17062 : (c5000 a b) * TCGen.eval a b TCGen.a = (c2970 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c112 a b)) (p282 a b)) (p12077 a b)) (p1616 a b)) (p4439 a b)) (p4441 a b)) (p16870 a b)) (p17050 a b)) (p17052 a b)) (p17054 a b)) (p17056 a b)) (p17058 a b)) (p17060 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c112 a b)) (p9500 a b)) (p9481 a b)) (p9739 a b)) rfl
theorem p17063 : (c2970 a b) * TCGen.eval a b TCGen.A = (c5000 a b) := tc_inv a b (p17062 a b)
theorem p17064 : (c4946 a b) * TCGen.eval a b TCGen.a = (c5001 a b) := rfl
theorem p17065 : (c5001 a b) * TCGen.eval a b TCGen.A = (c4946 a b) := tc_inv a b (p17064 a b)
theorem p17066 : (c5001 a b) * TCGen.eval a b TCGen.b = (c5002 a b) := rfl
theorem p17068 : (c5002 a b) * TCGen.eval a b TCGen.b = (c5003 a b) := rfl
theorem p17070 : (c5003 a b) * TCGen.eval a b TCGen.a = (c5004 a b) := rfl
theorem p17071 : (c5004 a b) * TCGen.eval a b TCGen.A = (c5003 a b) := tc_inv a b (p17070 a b)
theorem p17072 : (c5004 a b) * TCGen.eval a b TCGen.a = (c5005 a b) := rfl
theorem p17073 : (c5005 a b) * TCGen.eval a b TCGen.A = (c5004 a b) := tc_inv a b (p17072 a b)
theorem p17074 : (c5005 a b) * TCGen.eval a b TCGen.b = (c5006 a b) := rfl
theorem p17075 : (c5006 a b) * TCGen.eval a b TCGen.B = (c5005 a b) := tc_inv a b (p17074 a b)
theorem p17076 : (c5006 a b) * TCGen.eval a b TCGen.b = (c2793 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c112 a b)) (p282 a b)) (p12077 a b)) (p2305 a b)) (p16908 a b)) (p16926 a b)) (p17064 a b)) (p17066 a b)) (p17068 a b)) (p17070 a b)) (p17072 a b)) (p17074 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c112 a b)) (p9500 a b)) (p8482 a b)) (p4709 a b)) (p9227 a b)) rfl
theorem p17077 : (c2793 a b) * TCGen.eval a b TCGen.B = (c5006 a b) := tc_inv a b (p17076 a b)
theorem p17078 : (c4942 a b) * TCGen.eval a b TCGen.A = (c5007 a b) := rfl
theorem p17079 : (c5007 a b) * TCGen.eval a b TCGen.a = (c4942 a b) := tc_inv a b (p17078 a b)
theorem p17081 : (c5001 a b) * TCGen.eval a b TCGen.B = (c5008 a b) := rfl
theorem p17082 : (c5008 a b) * TCGen.eval a b TCGen.b = (c5001 a b) := tc_inv a b (p17081 a b)
theorem p17083 : (c5008 a b) * TCGen.eval a b TCGen.B = (c5009 a b) := rfl
theorem p17084 : (c5009 a b) * TCGen.eval a b TCGen.b = (c5008 a b) := tc_inv a b (p17083 a b)
theorem p17085 : (c5009 a b) * TCGen.eval a b TCGen.a = (c5010 a b) := rfl
theorem p17086 : (c5010 a b) * TCGen.eval a b TCGen.A = (c5009 a b) := tc_inv a b (p17085 a b)
theorem p17087 : (c5010 a b) * TCGen.eval a b TCGen.a = (c5011 a b) := rfl
theorem p17088 : (c5011 a b) * TCGen.eval a b TCGen.A = (c5010 a b) := tc_inv a b (p17087 a b)
theorem p17089 : (c5011 a b) * TCGen.eval a b TCGen.B = (c2687 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c112 a b)) (p282 a b)) (p12077 a b)) (p12087 a b)) (p16689 a b)) (p16926 a b)) (p17064 a b)) (p17081 a b)) (p17083 a b)) (p17085 a b)) (p17087 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c112 a b)) (p1556 a b)) (p1552 a b)) (p4709 a b)) (p9227 a b)) (p9225 a b)) rfl
theorem p17090 : (c2687 a b) * TCGen.eval a b TCGen.b = (c5011 a b) := tc_inv a b (p17089 a b)
theorem p17091 : (c4831 a b) * TCGen.eval a b TCGen.a = (c5012 a b) := rfl
theorem p17093 : (c5012 a b) * TCGen.eval a b TCGen.b = (c5013 a b) := rfl
theorem p17095 : (c5013 a b) * TCGen.eval a b TCGen.a = (c5014 a b) := rfl
theorem p17096 : (c5014 a b) * TCGen.eval a b TCGen.A = (c5013 a b) := tc_inv a b (p17095 a b)
theorem p17097 : (c5014 a b) * TCGen.eval a b TCGen.B = (c5015 a b) := rfl
theorem p17098 : (c5015 a b) * TCGen.eval a b TCGen.b = (c5014 a b) := tc_inv a b (p17097 a b)
theorem p17099 : (c5015 a b) * TCGen.eval a b TCGen.a = (c5016 a b) := rfl
theorem p17100 : (c5016 a b) * TCGen.eval a b TCGen.A = (c5015 a b) := tc_inv a b (p17099 a b)
theorem p17101 : (c5016 a b) * TCGen.eval a b TCGen.b = (c5017 a b) := rfl
theorem p17102 : (c5017 a b) * TCGen.eval a b TCGen.B = (c5016 a b) := tc_inv a b (p17101 a b)
theorem p17103 : (c5017 a b) * TCGen.eval a b TCGen.a = (c2829 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c112 a b)) (p282 a b)) (p9631 a b)) (p16583 a b)) (p16587 a b)) (p17091 a b)) (p17093 a b)) (p17095 a b)) (p17097 a b)) (p17099 a b)) (p17101 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c112 a b)) (p1556 a b)) (p140 a b)) (p8779 a b)) (p8775 a b)) (p9313 a b)) rfl
theorem p17104 : (c2829 a b) * TCGen.eval a b TCGen.A = (c5017 a b) := tc_inv a b (p17103 a b)
theorem p17105 : (c4991 a b) * TCGen.eval a b TCGen.b = (c5018 a b) := rfl
theorem p17106 : (c5018 a b) * TCGen.eval a b TCGen.B = (c4991 a b) := tc_inv a b (p17105 a b)
theorem p17107 : (c5018 a b) * TCGen.eval a b TCGen.A = (c5019 a b) := rfl
theorem p17108 : (c5019 a b) * TCGen.eval a b TCGen.a = (c5018 a b) := tc_inv a b (p17107 a b)
theorem p17109 : (c5019 a b) * TCGen.eval a b TCGen.b = (c5020 a b) := rfl
theorem p17110 : (c5020 a b) * TCGen.eval a b TCGen.B = (c5019 a b) := tc_inv a b (p17109 a b)
theorem p17111 : (c5020 a b) * TCGen.eval a b TCGen.a = (c5021 a b) := rfl
theorem p17112 : (c5021 a b) * TCGen.eval a b TCGen.A = (c5020 a b) := tc_inv a b (p17111 a b)
theorem p17113 : (c5021 a b) * TCGen.eval a b TCGen.b = (c5022 a b) := rfl
theorem p17114 : (c5022 a b) * TCGen.eval a b TCGen.B = (c5021 a b) := tc_inv a b (p17113 a b)
theorem p17115 : (c5022 a b) * TCGen.eval a b TCGen.A = (c5023 a b) := rfl
theorem p17116 : (c5023 a b) * TCGen.eval a b TCGen.a = (c5022 a b) := tc_inv a b (p17115 a b)
theorem p17117 : (c5023 a b) * TCGen.eval a b TCGen.b = (c5024 a b) := rfl
theorem p17118 : (c5024 a b) * TCGen.eval a b TCGen.B = (c5023 a b) := tc_inv a b (p17117 a b)
theorem p17119 : (c5024 a b) * TCGen.eval a b TCGen.a = (c2891 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c112 a b)) (p282 a b)) (p9631 a b)) (p16549 a b)) (p16734 a b)) (p17038 a b)) (p17105 a b)) (p17107 a b)) (p17109 a b)) (p17111 a b)) (p17113 a b)) (p17115 a b)) (p17117 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c112 a b)) (p9500 a b)) (p9400 a b)) (p9527 a b)) rfl
theorem p17120 : (c2891 a b) * TCGen.eval a b TCGen.A = (c5024 a b) := tc_inv a b (p17119 a b)
theorem p17121 : (c4882 a b) * TCGen.eval a b TCGen.a = (c5025 a b) := rfl
theorem p17122 : (c5025 a b) * TCGen.eval a b TCGen.A = (c4882 a b) := tc_inv a b (p17121 a b)
theorem p17123 : (c5025 a b) * TCGen.eval a b TCGen.b = (c5026 a b) := rfl
theorem p17125 : (c5026 a b) * TCGen.eval a b TCGen.A = (c5027 a b) := rfl
theorem p17127 : (c5027 a b) * TCGen.eval a b TCGen.B = (c5028 a b) := rfl
theorem p17129 : (c5028 a b) * TCGen.eval a b TCGen.a = (c5029 a b) := rfl
theorem p17131 : (c5029 a b) * TCGen.eval a b TCGen.b = (c5030 a b) := rfl
theorem p17133 : (c5030 a b) * TCGen.eval a b TCGen.A = (c2564 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c112 a b)) (p282 a b)) (p9631 a b)) (p16549 a b)) (p16724 a b)) (p17121 a b)) (p17123 a b)) (p17125 a b)) (p17127 a b)) (p17129 a b)) (p17131 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c112 a b)) (p1556 a b)) (p141 a b)) (p1582 a b)) (p1569 a b)) (p8403 a b)) rfl
theorem p17134 : (c2564 a b) * TCGen.eval a b TCGen.a = (c5030 a b) := tc_inv a b (p17133 a b)
theorem p17135 : (c4830 a b) * TCGen.eval a b TCGen.a = (c5031 a b) := rfl
theorem p17137 : (c2254 a b) * TCGen.eval a b TCGen.a = (c5032 a b) := rfl
theorem p17138 : (c5032 a b) * TCGen.eval a b TCGen.A = (c2254 a b) := tc_inv a b (p17137 a b)
theorem p17140 : (c2511 a b) * TCGen.eval a b TCGen.a = (c907 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c115 a b)) (p291 a b)) (p293 a b)) (p12964 a b)) (p8209 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c115 a b)) (p593 a b)) (p2722 a b)) (p2720 a b)) rfl
theorem p17141 : (c2511 a b) = (c1953 a b) := tc_col_i a b (p17140 a b) (p6080 a b) rfl
theorem p17142 : (c1953 a b) = (c2511 a b) := tc_sym (p17141 a b)
theorem p17143 : (c2511 a b) = (c1953 a b) := tc_sym (p17142 a b)
theorem p17144 : (c1953 a b) = (c2511 a b) := tc_sym (p17143 a b)
theorem p17145 : (c1953 a b) * TCGen.eval a b TCGen.A = (c1813 a b) := tc_cong a b (p17144 a b) (p8819 a b) rfl
theorem p17147 : (c1953 a b) = (c2511 a b) := tc_sym (p17143 a b)
theorem p17148 : (c1954 a b) = (c2510 a b) := tc_col a b (p17147 a b) (p6082 a b) (p8210 a b)
theorem p17149 : (c2510 a b) = (c1954 a b) := tc_sym (p17148 a b)
theorem p17150 : (c1954 a b) = (c2510 a b) := tc_sym (p17149 a b)
theorem p17151 : (c1954 a b) * TCGen.eval a b TCGen.A = (c117 a b) := tc_cong a b (p17150 a b) (p12965 a b) rfl
theorem p17152 : (c117 a b) * TCGen.eval a b TCGen.a = (c1954 a b) := tc_inv a b (p17151 a b)
theorem p17153 : (c2211 a b) * TCGen.eval a b TCGen.a = (c5033 a b) := rfl
theorem p17154 : (c5033 a b) * TCGen.eval a b TCGen.A = (c2211 a b) := tc_inv a b (p17153 a b)
theorem p17155 : (c5033 a b) * TCGen.eval a b TCGen.b = (c5034 a b) := rfl
theorem p17157 : (c5034 a b) * TCGen.eval a b TCGen.a = (c5035 a b) := rfl
theorem p17159 : (c5035 a b) * TCGen.eval a b TCGen.a = (c1972 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c115 a b)) (p291 a b)) (p1824 a b)) (p6933 a b)) (p6968 a b)) (p17153 a b)) (p17155 a b)) (p17157 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c115 a b)) (p593 a b)) (p2722 a b)) (p6133 a b)) (p6131 a b)) rfl
theorem p17160 : (c1972 a b) * TCGen.eval a b TCGen.A = (c5035 a b) := tc_inv a b (p17159 a b)
theorem p17161 : (c2508 a b) * TCGen.eval a b TCGen.A = (c5036 a b) := rfl
theorem p17162 : (c5036 a b) * TCGen.eval a b TCGen.a = (c2508 a b) := tc_inv a b (p17161 a b)
theorem p17164 : (c2165 a b) * TCGen.eval a b TCGen.a = (c5037 a b) := rfl
theorem p17165 : (c5037 a b) * TCGen.eval a b TCGen.A = (c2165 a b) := tc_inv a b (p17164 a b)
theorem p17166 : (c5037 a b) * TCGen.eval a b TCGen.a = (c5038 a b) := rfl
theorem p17167 : (c5038 a b) * TCGen.eval a b TCGen.A = (c5037 a b) := tc_inv a b (p17166 a b)
theorem p17168 : (c5038 a b) * TCGen.eval a b TCGen.b = (c5039 a b) := rfl
theorem p17170 : (c5039 a b) * TCGen.eval a b TCGen.a = (c5040 a b) := rfl
theorem p17171 : (c5040 a b) * TCGen.eval a b TCGen.A = (c5039 a b) := tc_inv a b (p17170 a b)
theorem p17172 : (c5040 a b) * TCGen.eval a b TCGen.a = (c5041 a b) := rfl
theorem p17173 : (c5041 a b) * TCGen.eval a b TCGen.A = (c5040 a b) := tc_inv a b (p17172 a b)
theorem p17174 : (c5041 a b) * TCGen.eval a b TCGen.a = (c5042 a b) := rfl
theorem p17175 : (c5042 a b) * TCGen.eval a b TCGen.A = (c5041 a b) := tc_inv a b (p17174 a b)
theorem p17176 : (c5042 a b) * TCGen.eval a b TCGen.b = (c4010 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c115 a b)) (p291 a b)) (p1824 a b)) (p6814 a b)) (p541 a b)) (p6850 a b)) (p17164 a b)) (p17166 a b)) (p17168 a b)) (p17170 a b)) (p17172 a b)) (p17174 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c115 a b)) (p593 a b)) (p2722 a b)) (p6133 a b)) (p13242 a b)) rfl
theorem p17177 : (c4010 a b) * TCGen.eval a b TCGen.B = (c5042 a b) := tc_inv a b (p17176 a b)
theorem p17178 : (c2212 a b) * TCGen.eval a b TCGen.a = (c1990 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c115 a b)) (p291 a b)) (p1824 a b)) (p6933 a b)) (p6931 a b)) (p6930 a b)) (p6968 a b)) (p6970 a b)) (p6972 a b)) (p6973 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c115 a b)) (p291 a b)) (p2069 a b)) (p2071 a b)) (p8565 a b)) (p8564 a b)) (p6173 a b)) rfl
theorem p17179 : (c1990 a b) * TCGen.eval a b TCGen.A = (c2212 a b) := tc_inv a b (p17178 a b)
theorem p17180 : (c850 a b) * TCGen.eval a b TCGen.A = (c5043 a b) := rfl
theorem p17181 : (c5043 a b) * TCGen.eval a b TCGen.a = (c850 a b) := tc_inv a b (p17180 a b)
theorem p17182 : (c851 a b) * TCGen.eval a b TCGen.B = (c5044 a b) := rfl
theorem p17183 : (c5044 a b) * TCGen.eval a b TCGen.b = (c851 a b) := tc_inv a b (p17182 a b)
theorem p17184 : (c5044 a b) * TCGen.eval a b TCGen.A = (c5045 a b) := rfl
theorem p17185 : (c5045 a b) * TCGen.eval a b TCGen.a = (c5044 a b) := tc_inv a b (p17184 a b)
theorem p17186 : (c5045 a b) * TCGen.eval a b TCGen.a = (c118 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c115 a b)) (p291 a b)) (p1824 a b)) (p1978 a b)) (p6826 a b)) (p6827 a b)) (p1980 a b)) (p2492 a b)) (p17180 a b)) (p17181 a b)) (p2494 a b)) (p17182 a b)) (p17184 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c115 a b)) (p291 a b)) (p293 a b)) (p295 a b)) rfl
theorem p17187 : (c5044 a b) = (c118 a b) := tc_col a b rfl (p17185 a b) (p17186 a b)
theorem p17188 : (c118 a b) = (c5044 a b) := tc_sym (p17187 a b)
theorem p17189 : (c5044 a b) = (c118 a b) := tc_sym (p17188 a b)
theorem p17190 : (c118 a b) = (c5044 a b) := tc_sym (p17189 a b)
theorem p17191 : (c118 a b) * TCGen.eval a b TCGen.A = (c5045 a b) := tc_cong a b (p17190 a b) (p17184 a b) rfl
theorem p17192 : (c5045 a b) * TCGen.eval a b TCGen.a = (c118 a b) := tc_inv a b (p17191 a b)
theorem p17193 : (c118 a b) = (c5044 a b) := tc_sym (p17189 a b)
theorem p17194 : (c118 a b) * TCGen.eval a b TCGen.b = (c851 a b) := tc_cong a b (p17193 a b) (p17183 a b) rfl
theorem p17195 : (c851 a b) * TCGen.eval a b TCGen.B = (c118 a b) := tc_inv a b (p17194 a b)
theorem p17196 : (c1954 a b) * TCGen.eval a b TCGen.B = (c5046 a b) := rfl
theorem p17197 : (c5046 a b) * TCGen.eval a b TCGen.b = (c1954 a b) := tc_inv a b (p17196 a b)
theorem p17198 : (c5046 a b) * TCGen.eval a b TCGen.a = (c5047 a b) := rfl
theorem p17199 : (c5047 a b) * TCGen.eval a b TCGen.A = (c5046 a b) := tc_inv a b (p17198 a b)
theorem p17200 : (c5047 a b) * TCGen.eval a b TCGen.b = (c5048 a b) := rfl
theorem p17202 : (c5048 a b) * TCGen.eval a b TCGen.a = (c5049 a b) := rfl
theorem p17204 : (c5049 a b) * TCGen.eval a b TCGen.B = (c5050 a b) := rfl
theorem p17206 : (c5050 a b) * TCGen.eval a b TCGen.a = (c5051 a b) := rfl
theorem p17208 : (c5051 a b) * TCGen.eval a b TCGen.b = (c4721 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c115 a b)) (p291 a b)) (p293 a b)) (p17152 a b)) (p17196 a b)) (p17198 a b)) (p17200 a b)) (p17202 a b)) (p17204 a b)) (p17206 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c115 a b)) (p290 a b)) (p224 a b)) (p1751 a b)) (p1876 a b)) (p13374 a b)) (p16244 a b)) rfl
theorem p17210 : (c851 a b) * TCGen.eval a b TCGen.a = (c5052 a b) := rfl
theorem p17212 : (c5052 a b) * TCGen.eval a b TCGen.b = (c5053 a b) := rfl
theorem p17214 : (c5053 a b) * TCGen.eval a b TCGen.A = (c5054 a b) := rfl
theorem p17216 : (c5054 a b) * TCGen.eval a b TCGen.b = (c5055 a b) := rfl
theorem p17218 : (c5055 a b) * TCGen.eval a b TCGen.a = (c5056 a b) := rfl
theorem p17220 : (c5056 a b) * TCGen.eval a b TCGen.b = (c5057 a b) := rfl
theorem p17222 : (c5057 a b) * TCGen.eval a b TCGen.A = (c5058 a b) := rfl
theorem p17224 : (c5058 a b) * TCGen.eval a b TCGen.b = (c4037 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c115 a b)) (p291 a b)) (p293 a b)) (p295 a b)) (p17194 a b)) (p17210 a b)) (p17212 a b)) (p17214 a b)) (p17216 a b)) (p17218 a b)) (p17220 a b)) (p17222 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c115 a b)) (p593 a b)) (p4939 a b)) (p13048 a b)) (p13366 a b)) rfl
theorem p17226 : (c5046 a b) * TCGen.eval a b TCGen.B = (c4028 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c115 a b)) (p291 a b)) (p2069 a b)) (p12981 a b)) (p12968 a b)) (p17152 a b)) (p17196 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c115 a b)) (p290 a b)) (p227 a b)) (p4933 a b)) (p2722 a b)) (p4941 a b)) (p2724 a b)) (p2717 a b)) (p6080 a b)) (p13346 a b)) rfl
theorem p17228 : (c5037 a b) * TCGen.eval a b TCGen.b = (c5059 a b) := rfl
theorem p17229 : (c5059 a b) * TCGen.eval a b TCGen.B = (c5037 a b) := tc_inv a b (p17228 a b)
theorem p17230 : (c5059 a b) * TCGen.eval a b TCGen.a = (c5060 a b) := rfl
theorem p17231 : (c5060 a b) * TCGen.eval a b TCGen.A = (c5059 a b) := tc_inv a b (p17230 a b)
theorem p17232 : (c5060 a b) * TCGen.eval a b TCGen.a = (c5061 a b) := rfl
theorem p17233 : (c5061 a b) * TCGen.eval a b TCGen.A = (c5060 a b) := tc_inv a b (p17232 a b)
theorem p17234 : (c5061 a b) * TCGen.eval a b TCGen.b = (c710 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p1824 a b)) (p6814 a b)) (p541 a b)) (p6850 a b)) (p17164 a b)) (p17228 a b)) (p17230 a b)) (p17232 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p2069 a b)) (p2071 a b)) (p8565 a b)) rfl
theorem p17235 : (c710 a b) * TCGen.eval a b TCGen.B = (c5061 a b) := tc_inv a b (p17234 a b)
theorem p17236 : (c1192 a b) * TCGen.eval a b TCGen.a = (c117 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p1824 a b)) (p6814 a b)) (p6811 a b)) (p1830 a b)) (p1832 a b)) (p6370 a b)) (p6372 a b)) (p7406 a b)) (p3496 a b)) (p3498 a b)) (path_step a b (path_nil a b (c116 a b)) (p293 a b)) rfl
theorem p17237 : (c1192 a b) = (c118 a b) := tc_col_i a b (p17236 a b) (p295 a b) rfl
theorem p17238 : (c118 a b) = (c1192 a b) := tc_sym (p17237 a b)
theorem p17239 : (c1192 a b) = (c118 a b) := tc_sym (p17238 a b)
theorem p17240 : (c118 a b) = (c1192 a b) := tc_sym (p17239 a b)
theorem p17241 : (c5045 a b) = (c1191 a b) := tc_col a b (p17240 a b) (p17191 a b) (p3499 a b)
theorem p17242 : (c1191 a b) = (c5045 a b) := tc_sym (p17241 a b)
theorem p17243 : (c5045 a b) = (c1191 a b) := tc_sym (p17242 a b)
theorem p17244 : (c118 a b) = (c1192 a b) := tc_sym (p17239 a b)
theorem p17245 : (c851 a b) = (c1193 a b) := tc_col a b (p17244 a b) (p17194 a b) (p3500 a b)
theorem p17246 : (c1193 a b) = (c851 a b) := tc_sym (p17245 a b)
theorem p17247 : (c1191 a b) = (c5045 a b) := tc_sym (p17243 a b)
theorem p17248 : (c1191 a b) * TCGen.eval a b TCGen.a = (c118 a b) := tc_cong a b (p17247 a b) (p17192 a b) rfl
theorem p17249 : (c118 a b) * TCGen.eval a b TCGen.A = (c1191 a b) := tc_inv a b (p17248 a b)
theorem p17250 : (c851 a b) = (c1193 a b) := tc_sym (p17246 a b)
theorem p17251 : (c850 a b) = (c1194 a b) := tc_col a b (p17250 a b) (p2495 a b) (p3502 a b)
theorem p17252 : (c1194 a b) = (c850 a b) := tc_sym (p17251 a b)
theorem p17253 : (c850 a b) = (c1194 a b) := tc_sym (p17252 a b)
theorem p17254 : (c850 a b) * TCGen.eval a b TCGen.B = (c952 a b) := tc_cong a b (p17253 a b) (p3504 a b) rfl
theorem p17255 : (c952 a b) * TCGen.eval a b TCGen.b = (c850 a b) := tc_inv a b (p17254 a b)
theorem p17256 : (c3991 a b) * TCGen.eval a b TCGen.b = (c663 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p1824 a b)) (p6933 a b)) (p6931 a b)) (p6930 a b)) (p13173 a b)) (p13328 a b)) (p13327 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p1824 a b)) (p1978 a b)) (p6826 a b)) (p6827 a b)) rfl
theorem p17257 : (c3991 a b) = (c3996 a b) := tc_col_i a b (p17256 a b) (p13185 a b) rfl
theorem p17258 : (c3996 a b) = (c3991 a b) := tc_sym (p17257 a b)
theorem p17262 : (c3991 a b) = (c3996 a b) := tc_sym (p17258 a b)
theorem p17263 : (c4020 a b) = (c4017 a b) := tc_col a b (p17262 a b) (p13328 a b) (p13260 a b)
theorem p17264 : (c4017 a b) = (c4020 a b) := tc_sym (p17263 a b)
theorem p17265 : (c4020 a b) = (c4017 a b) := tc_sym (p17264 a b)
theorem p17266 : (c3991 a b) = (c3996 a b) := tc_sym (p17258 a b)
theorem p17267 : (c3991 a b) * TCGen.eval a b TCGen.b = (c663 a b) := tc_cong a b (p17266 a b) (p13186 a b) rfl
theorem p17268 : (c663 a b) * TCGen.eval a b TCGen.B = (c3991 a b) := tc_inv a b (p17267 a b)
theorem p17272 : (c4017 a b) = (c4020 a b) := tc_sym (p17265 a b)
theorem p17273 : (c4017 a b) * TCGen.eval a b TCGen.a = (c3991 a b) := tc_cong a b (p17272 a b) (p13327 a b) rfl
theorem p17274 : (c3991 a b) * TCGen.eval a b TCGen.A = (c4017 a b) := tc_inv a b (p17273 a b)
theorem p17284 : (c3992 a b) * TCGen.eval a b TCGen.b = (c5062 a b) := rfl
theorem p17286 : (c5062 a b) * TCGen.eval a b TCGen.b = (c5063 a b) := rfl
theorem p17288 : (c5063 a b) * TCGen.eval a b TCGen.a = (c5064 a b) := rfl
theorem p17290 : (c5064 a b) * TCGen.eval a b TCGen.b = (c5065 a b) := rfl
theorem p17292 : (c5065 a b) * TCGen.eval a b TCGen.b = (c5036 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p1824 a b)) (p6933 a b)) (p13173 a b)) (p13175 a b)) (p17284 a b)) (p17286 a b)) (p17288 a b)) (p17290 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p2069 a b)) (p12981 a b)) (p17161 a b)) rfl
theorem p17294 : (c3992 a b) * TCGen.eval a b TCGen.B = (c5066 a b) := rfl
theorem p17296 : (c5066 a b) * TCGen.eval a b TCGen.B = (c5067 a b) := rfl
theorem p17298 : (c5067 a b) * TCGen.eval a b TCGen.a = (c5068 a b) := rfl
theorem p17300 : (c5068 a b) * TCGen.eval a b TCGen.B = (c5069 a b) := rfl
theorem p17302 : (c5069 a b) * TCGen.eval a b TCGen.B = (c5036 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p1824 a b)) (p1978 a b)) (p17268 a b)) (p13175 a b)) (p17294 a b)) (p17296 a b)) (p17298 a b)) (p17300 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p293 a b)) (p12967 a b)) (p17161 a b)) rfl
theorem p17303 : (c5036 a b) * TCGen.eval a b TCGen.b = (c5069 a b) := tc_inv a b (p17302 a b)
theorem p17304 : (c4668 a b) * TCGen.eval a b TCGen.B = (c5070 a b) := rfl
theorem p17305 : (c5070 a b) * TCGen.eval a b TCGen.b = (c4668 a b) := tc_inv a b (p17304 a b)
theorem p17306 : (c5070 a b) * TCGen.eval a b TCGen.a = (c5071 a b) := rfl
theorem p17307 : (c5071 a b) * TCGen.eval a b TCGen.A = (c5070 a b) := tc_inv a b (p17306 a b)
theorem p17308 : (c5071 a b) * TCGen.eval a b TCGen.a = (c5072 a b) := rfl
theorem p17309 : (c5072 a b) * TCGen.eval a b TCGen.A = (c5071 a b) := tc_inv a b (p17308 a b)
theorem p17310 : (c5072 a b) * TCGen.eval a b TCGen.a = (c5073 a b) := rfl
theorem p17311 : (c5073 a b) * TCGen.eval a b TCGen.A = (c5072 a b) := tc_inv a b (p17310 a b)
theorem p17312 : (c5073 a b) * TCGen.eval a b TCGen.B = (c5074 a b) := rfl
theorem p17313 : (c5074 a b) * TCGen.eval a b TCGen.b = (c5073 a b) := tc_inv a b (p17312 a b)
theorem p17314 : (c5074 a b) * TCGen.eval a b TCGen.a = (c1191 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p1824 a b)) (p6814 a b)) (p542 a b)) (p593 a b)) (p4939 a b)) (p2053 a b)) (p16113 a b)) (p17304 a b)) (p17306 a b)) (p17308 a b)) (p17310 a b)) (p17312 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p293 a b)) (p295 a b)) (p17249 a b)) rfl
theorem p17315 : (c1191 a b) * TCGen.eval a b TCGen.A = (c5074 a b) := tc_inv a b (p17314 a b)
theorem p17316 : (c2166 a b) * TCGen.eval a b TCGen.A = (c5075 a b) := rfl
theorem p17317 : (c5075 a b) * TCGen.eval a b TCGen.a = (c2166 a b) := tc_inv a b (p17316 a b)
theorem p17318 : (c2166 a b) * TCGen.eval a b TCGen.a = (c834 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p1824 a b)) (p6814 a b)) (p541 a b)) (p539 a b)) (p538 a b)) (p6850 a b)) (p6852 a b)) (p17316 a b)) (p17317 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p1824 a b)) (p1978 a b)) (p6826 a b)) (p2189 a b)) (p2188 a b)) (p2456 a b)) rfl
theorem p17319 : (c834 a b) * TCGen.eval a b TCGen.A = (c2166 a b) := tc_inv a b (p17318 a b)
theorem p17320 : (c2221 a b) * TCGen.eval a b TCGen.b = (c5076 a b) := rfl
theorem p17322 : (c5076 a b) * TCGen.eval a b TCGen.b = (c5077 a b) := rfl
theorem p17323 : (c5077 a b) * TCGen.eval a b TCGen.B = (c5076 a b) := tc_inv a b (p17322 a b)
theorem p17324 : (c5077 a b) * TCGen.eval a b TCGen.a = (c5078 a b) := rfl
theorem p17326 : (c5078 a b) * TCGen.eval a b TCGen.a = (c5079 a b) := rfl
theorem p17328 : (c5079 a b) * TCGen.eval a b TCGen.b = (c5080 a b) := rfl
theorem p17329 : (c5080 a b) * TCGen.eval a b TCGen.B = (c5079 a b) := tc_inv a b (p17328 a b)
theorem p17330 : (c5080 a b) * TCGen.eval a b TCGen.b = (c5081 a b) := rfl
theorem p17331 : (c5081 a b) * TCGen.eval a b TCGen.B = (c5080 a b) := tc_inv a b (p17330 a b)
theorem p17332 : (c5081 a b) * TCGen.eval a b TCGen.a = (c5036 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p1824 a b)) (p6814 a b)) (p541 a b)) (p6195 a b)) (p6348 a b)) (p6994 a b)) (p17320 a b)) (p17322 a b)) (p17324 a b)) (p17326 a b)) (p17328 a b)) (p17330 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p2069 a b)) (p12981 a b)) (p17161 a b)) rfl
theorem p17333 : (c5036 a b) * TCGen.eval a b TCGen.A = (c5081 a b) := tc_inv a b (p17332 a b)
theorem p17334 : (c2221 a b) * TCGen.eval a b TCGen.B = (c5082 a b) := rfl
theorem p17336 : (c5082 a b) * TCGen.eval a b TCGen.B = (c5083 a b) := rfl
theorem p17337 : (c5083 a b) * TCGen.eval a b TCGen.b = (c5082 a b) := tc_inv a b (p17336 a b)
theorem p17338 : (c5083 a b) * TCGen.eval a b TCGen.a = (c5084 a b) := rfl
theorem p17339 : (c5084 a b) * TCGen.eval a b TCGen.A = (c5083 a b) := tc_inv a b (p17338 a b)
theorem p17340 : (c5084 a b) * TCGen.eval a b TCGen.a = (c5085 a b) := rfl
theorem p17341 : (c5085 a b) * TCGen.eval a b TCGen.A = (c5084 a b) := tc_inv a b (p17340 a b)
theorem p17342 : (c5085 a b) * TCGen.eval a b TCGen.B = (c5086 a b) := rfl
theorem p17343 : (c5086 a b) * TCGen.eval a b TCGen.b = (c5085 a b) := tc_inv a b (p17342 a b)
theorem p17344 : (c5086 a b) * TCGen.eval a b TCGen.B = (c5081 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p1824 a b)) (p6814 a b)) (p6811 a b)) (p6798 a b)) (p6348 a b)) (p6994 a b)) (p17334 a b)) (p17336 a b)) (p17338 a b)) (p17340 a b)) (p17342 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p293 a b)) (p12967 a b)) (p17161 a b)) (p17333 a b)) rfl
theorem p17345 : (c5081 a b) * TCGen.eval a b TCGen.b = (c5086 a b) := tc_inv a b (p17344 a b)
theorem p17346 : (c2211 a b) * TCGen.eval a b TCGen.B = (c5087 a b) := rfl
theorem p17347 : (c5087 a b) * TCGen.eval a b TCGen.b = (c2211 a b) := tc_inv a b (p17346 a b)
theorem p17348 : (c5087 a b) * TCGen.eval a b TCGen.a = (c5088 a b) := rfl
theorem p17350 : (c5088 a b) * TCGen.eval a b TCGen.b = (c5089 a b) := rfl
theorem p17351 : (c5089 a b) * TCGen.eval a b TCGen.B = (c5088 a b) := tc_inv a b (p17350 a b)
theorem p17352 : (c5089 a b) * TCGen.eval a b TCGen.a = (c5090 a b) := rfl
theorem p17353 : (c5090 a b) * TCGen.eval a b TCGen.A = (c5089 a b) := tc_inv a b (p17352 a b)
theorem p17354 : (c5090 a b) * TCGen.eval a b TCGen.B = (c5091 a b) := rfl
theorem p17355 : (c5091 a b) * TCGen.eval a b TCGen.b = (c5090 a b) := tc_inv a b (p17354 a b)
theorem p17356 : (c5091 a b) * TCGen.eval a b TCGen.a = (c5092 a b) := rfl
theorem p17357 : (c5092 a b) * TCGen.eval a b TCGen.A = (c5091 a b) := tc_inv a b (p17356 a b)
theorem p17358 : (c5092 a b) * TCGen.eval a b TCGen.b = (c5093 a b) := rfl
theorem p17359 : (c5093 a b) * TCGen.eval a b TCGen.B = (c5092 a b) := tc_inv a b (p17358 a b)
theorem p17360 : (c5093 a b) * TCGen.eval a b TCGen.a = (c5094 a b) := rfl
theorem p17361 : (c5094 a b) * TCGen.eval a b TCGen.A = (c5093 a b) := tc_inv a b (p17360 a b)
theorem p17362 : (c5094 a b) * TCGen.eval a b TCGen.B = (c5095 a b) := rfl
theorem p17363 : (c5095 a b) * TCGen.eval a b TCGen.b = (c5094 a b) := tc_inv a b (p17362 a b)
theorem p17364 : (c5095 a b) * TCGen.eval a b TCGen.a = (c119 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p1824 a b)) (p6933 a b)) (p6968 a b)) (p17346 a b)) (p17348 a b)) (p17350 a b)) (p17352 a b)) (p17354 a b)) (p17356 a b)) (p17358 a b)) (p17360 a b)) (p17362 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p293 a b)) (p295 a b)) (p297 a b)) rfl
theorem p17365 : (c119 a b) * TCGen.eval a b TCGen.A = (c5095 a b) := tc_inv a b (p17364 a b)
theorem p17366 : (c2162 a b) * TCGen.eval a b TCGen.b = (c5096 a b) := rfl
theorem p17368 : (c5096 a b) * TCGen.eval a b TCGen.A = (c5097 a b) := rfl
theorem p17370 : (c5097 a b) * TCGen.eval a b TCGen.b = (c5098 a b) := rfl
theorem p17371 : (c5098 a b) * TCGen.eval a b TCGen.B = (c5097 a b) := tc_inv a b (p17370 a b)
theorem p17372 : (c5098 a b) * TCGen.eval a b TCGen.a = (c3005 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p1824 a b)) (p6933 a b)) (p6931 a b)) (p6927 a b)) (p6842 a b)) (p17366 a b)) (p17368 a b)) (p17370 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p2069 a b)) (p2073 a b)) (p2075 a b)) (p368 a b)) (p9850 a b)) (p8625 a b)) (p9876 a b)) rfl
theorem p17373 : (c3005 a b) * TCGen.eval a b TCGen.A = (c5098 a b) := tc_inv a b (p17372 a b)
theorem p17374 : (c2193 a b) * TCGen.eval a b TCGen.B = (c5099 a b) := rfl
theorem p17375 : (c5099 a b) * TCGen.eval a b TCGen.b = (c2193 a b) := tc_inv a b (p17374 a b)
theorem p17376 : (c5099 a b) * TCGen.eval a b TCGen.a = (c5100 a b) := rfl
theorem p17377 : (c5100 a b) * TCGen.eval a b TCGen.A = (c5099 a b) := tc_inv a b (p17376 a b)
theorem p17378 : (c5100 a b) * TCGen.eval a b TCGen.b = (c5101 a b) := rfl
theorem p17379 : (c5101 a b) * TCGen.eval a b TCGen.B = (c5100 a b) := tc_inv a b (p17378 a b)
theorem p17380 : (c5101 a b) * TCGen.eval a b TCGen.A = (c5102 a b) := rfl
theorem p17381 : (c5102 a b) * TCGen.eval a b TCGen.a = (c5101 a b) := tc_inv a b (p17380 a b)
theorem p17382 : (c5102 a b) * TCGen.eval a b TCGen.B = (c5103 a b) := rfl
theorem p17383 : (c5103 a b) * TCGen.eval a b TCGen.b = (c5102 a b) := tc_inv a b (p17382 a b)
theorem p17384 : (c5103 a b) * TCGen.eval a b TCGen.a = (c5104 a b) := rfl
theorem p17385 : (c5104 a b) * TCGen.eval a b TCGen.A = (c5103 a b) := tc_inv a b (p17384 a b)
theorem p17386 : (c5104 a b) * TCGen.eval a b TCGen.b = (c5105 a b) := rfl
theorem p17387 : (c5105 a b) * TCGen.eval a b TCGen.B = (c5104 a b) := tc_inv a b (p17386 a b)
theorem p17388 : (c5105 a b) * TCGen.eval a b TCGen.A = (c5106 a b) := rfl
theorem p17389 : (c5106 a b) * TCGen.eval a b TCGen.a = (c5105 a b) := tc_inv a b (p17388 a b)
theorem p17390 : (c5106 a b) * TCGen.eval a b TCGen.B = (c5107 a b) := rfl
theorem p17391 : (c5107 a b) * TCGen.eval a b TCGen.b = (c5106 a b) := tc_inv a b (p17390 a b)
theorem p17392 : (c5107 a b) * TCGen.eval a b TCGen.a = (c5046 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p1824 a b)) (p6933 a b)) (p6931 a b)) (p17374 a b)) (p17376 a b)) (p17378 a b)) (p17380 a b)) (p17382 a b)) (p17384 a b)) (p17386 a b)) (p17388 a b)) (p17390 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p293 a b)) (p17152 a b)) (p17196 a b)) rfl
theorem p17393 : (c5046 a b) * TCGen.eval a b TCGen.A = (c5107 a b) := tc_inv a b (p17392 a b)
theorem p17394 : (c852 a b) * TCGen.eval a b TCGen.b = (c119 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p1824 a b)) (p6933 a b)) (p13173 a b)) (p17267 a b)) (p1980 a b)) (p2439 a b)) (p7769 a b)) (p17255 a b)) (p2494 a b)) (p2496 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p2069 a b)) (p12981 a b)) (p12968 a b)) (p295 a b)) (p297 a b)) rfl
theorem p17395 : (c119 a b) * TCGen.eval a b TCGen.B = (c852 a b) := tc_inv a b (p17394 a b)
theorem p17396 : (c5087 a b) * TCGen.eval a b TCGen.B = (c5108 a b) := rfl
theorem p17398 : (c5108 a b) * TCGen.eval a b TCGen.B = (c5109 a b) := rfl
theorem p17399 : (c5109 a b) * TCGen.eval a b TCGen.b = (c5108 a b) := tc_inv a b (p17398 a b)
theorem p17400 : (c5109 a b) * TCGen.eval a b TCGen.a = (c5110 a b) := rfl
theorem p17401 : (c5110 a b) * TCGen.eval a b TCGen.A = (c5109 a b) := tc_inv a b (p17400 a b)
theorem p17402 : (c5110 a b) * TCGen.eval a b TCGen.B = (c5111 a b) := rfl
theorem p17403 : (c5111 a b) * TCGen.eval a b TCGen.b = (c5110 a b) := tc_inv a b (p17402 a b)
theorem p17404 : (c5111 a b) * TCGen.eval a b TCGen.B = (c5112 a b) := rfl
theorem p17405 : (c5112 a b) * TCGen.eval a b TCGen.b = (c5111 a b) := tc_inv a b (p17404 a b)
theorem p17406 : (c5112 a b) * TCGen.eval a b TCGen.B = (c692 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p1824 a b)) (p1978 a b)) (p17268 a b)) (p13174 a b)) (p6968 a b)) (p17346 a b)) (p17396 a b)) (p17398 a b)) (p17400 a b)) (p17402 a b)) (p17404 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c116 a b)) (p293 a b)) (p12967 a b)) (p12980 a b)) (p2071 a b)) rfl
theorem p17407 : (c692 a b) * TCGen.eval a b TCGen.b = (c5112 a b) := tc_inv a b (p17406 a b)
theorem p17408 : (c1990 a b) * TCGen.eval a b TCGen.B = (c5113 a b) := rfl
theorem p17409 : (c5113 a b) * TCGen.eval a b TCGen.b = (c1990 a b) := tc_inv a b (p17408 a b)
theorem p17411 : (c2212 a b) * TCGen.eval a b TCGen.b = (c5114 a b) := rfl
theorem p17412 : (c5114 a b) * TCGen.eval a b TCGen.B = (c2212 a b) := tc_inv a b (p17411 a b)
theorem p17414 : (c1955 a b) * TCGen.eval a b TCGen.a = (c118 a b) := tc_ded a b [TCGen.a, TCGen.a] [TCGen.A] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_nil a b (c117 a b)) (p17152 a b)) (p6084 a b)) (path_step a b (path_nil a b (c117 a b)) (p295 a b)) rfl
theorem p17415 : (c1955 a b) = (c1191 a b) := tc_col_i a b (p17414 a b) (p17249 a b) rfl
theorem p17416 : (c1191 a b) = (c1955 a b) := tc_sym (p17415 a b)
theorem p17417 : (c1955 a b) = (c1191 a b) := tc_sym (p17416 a b)
theorem p17418 : (c1191 a b) = (c1955 a b) := tc_sym (p17417 a b)
theorem p17419 : (c5074 a b) = (c1954 a b) := tc_col a b (p17418 a b) (p17315 a b) (p6085 a b)
theorem p17420 : (c1954 a b) = (c5074 a b) := tc_sym (p17419 a b)
theorem p17421 : (c5074 a b) = (c1954 a b) := tc_sym (p17420 a b)
theorem p17422 : (c1191 a b) = (c1955 a b) := tc_sym (p17417 a b)
theorem p17423 : (c1190 a b) = (c1956 a b) := tc_col a b (p17422 a b) (p3497 a b) (p6086 a b)
theorem p17424 : (c1956 a b) = (c1190 a b) := tc_sym (p17423 a b)
theorem p17425 : (c1954 a b) = (c5074 a b) := tc_sym (p17421 a b)
theorem p17426 : (c1954 a b) * TCGen.eval a b TCGen.a = (c1191 a b) := tc_cong a b (p17425 a b) (p17314 a b) rfl
theorem p17427 : (c1191 a b) * TCGen.eval a b TCGen.A = (c1954 a b) := tc_inv a b (p17426 a b)
theorem p17428 : (c1954 a b) = (c5074 a b) := tc_sym (p17421 a b)
theorem p17429 : (c1953 a b) = (c5073 a b) := tc_col a b (p17428 a b) (p6083 a b) (p17313 a b)
theorem p17430 : (c5073 a b) = (c1953 a b) := tc_sym (p17429 a b)
theorem p17431 : (c1190 a b) = (c1956 a b) := tc_sym (p17424 a b)
theorem p17432 : (c2022 a b) = (c1757 a b) := tc_col a b (p17431 a b) (p7405 a b) (p6088 a b)
theorem p17433 : (c1757 a b) = (c2022 a b) := tc_sym (p17432 a b)
theorem p17434 : (c2022 a b) = (c1757 a b) := tc_sym (p17433 a b)
theorem p17435 : (c1953 a b) = (c5073 a b) := tc_sym (p17430 a b)
theorem p17436 : (c1813 a b) = (c5072 a b) := tc_col a b (p17435 a b) (p17145 a b) (p17311 a b)
theorem p17437 : (c5072 a b) = (c1813 a b) := tc_sym (p17436 a b)
theorem p17438 : (c1757 a b) = (c2022 a b) := tc_sym (p17434 a b)
theorem p17439 : (c1757 a b) * TCGen.eval a b TCGen.a = (c1190 a b) := tc_cong a b (p17438 a b) (p7406 a b) rfl
theorem p17440 : (c1190 a b) * TCGen.eval a b TCGen.A = (c1757 a b) := tc_inv a b (p17439 a b)
theorem p17441 : (c1757 a b) = (c2022 a b) := tc_sym (p17434 a b)
theorem p17442 : (c1757 a b) * TCGen.eval a b TCGen.A = (c2021 a b) := tc_cong a b (p17441 a b) (p6373 a b) rfl
theorem p17444 : (c1757 a b) = (c2022 a b) := tc_sym (p17434 a b)
theorem p17445 : (c944 a b) = (c2023 a b) := tc_col a b (p17444 a b) (p5439 a b) (p6374 a b)
theorem p17446 : (c2023 a b) = (c944 a b) := tc_sym (p17445 a b)
theorem p17447 : (c1813 a b) = (c5072 a b) := tc_sym (p17437 a b)
theorem p17448 : (c1812 a b) = (c5071 a b) := tc_col a b (p17447 a b) (p5606 a b) (p17309 a b)
theorem p17449 : (c5071 a b) = (c1812 a b) := tc_sym (p17448 a b)
theorem p17450 : (c944 a b) = (c2023 a b) := tc_sym (p17446 a b)
theorem p17451 : (c943 a b) = (c2024 a b) := tc_col a b (p17450 a b) (p2816 a b) (p6376 a b)
theorem p17452 : (c2024 a b) = (c943 a b) := tc_sym (p17451 a b)
theorem p17453 : (c1812 a b) = (c5071 a b) := tc_sym (p17449 a b)
theorem p17454 : (c1812 a b) * TCGen.eval a b TCGen.A = (c5070 a b) := tc_cong a b (p17453 a b) (p17307 a b) rfl
theorem p17455 : (c5070 a b) * TCGen.eval a b TCGen.a = (c1812 a b) := tc_inv a b (p17454 a b)
theorem p17456 : (c943 a b) = (c2024 a b) := tc_sym (p17452 a b)
theorem p17457 : (c943 a b) * TCGen.eval a b TCGen.B = (c2025 a b) := tc_cong a b (p17456 a b) (p6378 a b) rfl
theorem p17458 : (c2025 a b) * TCGen.eval a b TCGen.b = (c943 a b) := tc_inv a b (p17457 a b)
theorem p17459 : (c5047 a b) * TCGen.eval a b TCGen.B = (c5115 a b) := rfl
theorem p17460 : (c5115 a b) * TCGen.eval a b TCGen.b = (c5047 a b) := tc_inv a b (p17459 a b)
theorem p17461 : (c5115 a b) * TCGen.eval a b TCGen.a = (c5069 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p17152 a b)) (p17196 a b)) (p17198 a b)) (p17459 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p12967 a b)) (p17161 a b)) (p17303 a b)) rfl
theorem p17462 : (c5069 a b) * TCGen.eval a b TCGen.A = (c5115 a b) := tc_inv a b (p17461 a b)
theorem p17463 : (c1191 a b) * TCGen.eval a b TCGen.B = (c5116 a b) := rfl
theorem p17464 : (c5116 a b) * TCGen.eval a b TCGen.b = (c1191 a b) := tc_inv a b (p17463 a b)
theorem p17465 : (c5116 a b) * TCGen.eval a b TCGen.a = (c5117 a b) := rfl
theorem p17467 : (c5117 a b) * TCGen.eval a b TCGen.a = (c5118 a b) := rfl
theorem p17469 : (c5118 a b) * TCGen.eval a b TCGen.B = (c5119 a b) := rfl
theorem p17471 : (c5119 a b) * TCGen.eval a b TCGen.a = (c5120 a b) := rfl
theorem p17473 : (c5120 a b) * TCGen.eval a b TCGen.a = (c5086 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p17152 a b)) (p17426 a b)) (p17463 a b)) (p17465 a b)) (p17467 a b)) (p17469 a b)) (p17471 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p12967 a b)) (p17161 a b)) (p17333 a b)) (p17345 a b)) rfl
theorem p17474 : (c5086 a b) * TCGen.eval a b TCGen.A = (c5120 a b) := tc_inv a b (p17473 a b)
theorem p17475 : (c4028 a b) * TCGen.eval a b TCGen.a = (c5121 a b) := rfl
theorem p17477 : (c5121 a b) * TCGen.eval a b TCGen.b = (c5122 a b) := rfl
theorem p17479 : (c5122 a b) * TCGen.eval a b TCGen.b = (c5123 a b) := rfl
theorem p17480 : (c5123 a b) * TCGen.eval a b TCGen.B = (c5122 a b) := tc_inv a b (p17479 a b)
theorem p17481 : (c5123 a b) * TCGen.eval a b TCGen.a = (c5113 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p17152 a b)) (p6083 a b)) (p13346 a b)) (p17475 a b)) (p17477 a b)) (p17479 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p294 a b)) (p2069 a b)) (p2071 a b)) (p6173 a b)) (p17408 a b)) rfl
theorem p17482 : (c5113 a b) * TCGen.eval a b TCGen.A = (c5123 a b) := tc_inv a b (p17481 a b)
theorem p17483 : (c5121 a b) * TCGen.eval a b TCGen.B = (c5124 a b) := rfl
theorem p17485 : (c5124 a b) * TCGen.eval a b TCGen.B = (c5125 a b) := rfl
theorem p17487 : (c5125 a b) * TCGen.eval a b TCGen.a = (c5111 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p17152 a b)) (p17196 a b)) (p17226 a b)) (p17475 a b)) (p17483 a b)) (p17485 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p12967 a b)) (p12980 a b)) (p2071 a b)) (p17407 a b)) (p17405 a b)) rfl
theorem p17488 : (c5111 a b) * TCGen.eval a b TCGen.A = (c5125 a b) := tc_inv a b (p17487 a b)
theorem p17489 : (c5052 a b) * TCGen.eval a b TCGen.a = (c5043 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p17152 a b)) (p17426 a b)) (p17248 a b)) (p17194 a b)) (p17210 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p294 a b)) (p292 a b)) (p543 a b)) (p6815 a b)) (p1978 a b)) (p6826 a b)) (p2189 a b)) (p1983 a b)) (p2492 a b)) (p17180 a b)) rfl
theorem p17490 : (c5043 a b) * TCGen.eval a b TCGen.A = (c5052 a b) := tc_inv a b (p17489 a b)
theorem p17491 : (c120 a b) * TCGen.eval a b TCGen.a = (c5126 a b) := rfl
theorem p17492 : (c5126 a b) * TCGen.eval a b TCGen.A = (c120 a b) := tc_inv a b (p17491 a b)
theorem p17493 : (c5126 a b) * TCGen.eval a b TCGen.a = (c5127 a b) := rfl
theorem p17494 : (c5127 a b) * TCGen.eval a b TCGen.A = (c5126 a b) := tc_inv a b (p17493 a b)
theorem p17495 : (c5127 a b) * TCGen.eval a b TCGen.B = (c5128 a b) := rfl
theorem p17497 : (c5128 a b) * TCGen.eval a b TCGen.a = (c5129 a b) := rfl
theorem p17499 : (c5129 a b) * TCGen.eval a b TCGen.a = (c5130 a b) := rfl
theorem p17500 : (c5130 a b) * TCGen.eval a b TCGen.A = (c5129 a b) := tc_inv a b (p17499 a b)
theorem p17501 : (c5130 a b) * TCGen.eval a b TCGen.a = (c5131 a b) := rfl
theorem p17502 : (c5131 a b) * TCGen.eval a b TCGen.A = (c5130 a b) := tc_inv a b (p17501 a b)
theorem p17503 : (c5131 a b) * TCGen.eval a b TCGen.B = (c5132 a b) := rfl
theorem p17504 : (c5132 a b) * TCGen.eval a b TCGen.b = (c5131 a b) := tc_inv a b (p17503 a b)
theorem p17505 : (c5132 a b) * TCGen.eval a b TCGen.a = (c5081 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p17152 a b)) (p17426 a b)) (p17248 a b)) (p297 a b)) (p299 a b)) (p17491 a b)) (p17493 a b)) (p17495 a b)) (p17497 a b)) (p17499 a b)) (p17501 a b)) (p17503 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p12967 a b)) (p17161 a b)) (p17333 a b)) rfl
theorem p17506 : (c5081 a b) * TCGen.eval a b TCGen.A = (c5132 a b) := tc_inv a b (p17505 a b)
theorem p17507 : (c2329 a b) * TCGen.eval a b TCGen.A = (c5133 a b) := rfl
theorem p17508 : (c5133 a b) * TCGen.eval a b TCGen.a = (c2329 a b) := tc_inv a b (p17507 a b)
theorem p17509 : (c5133 a b) * TCGen.eval a b TCGen.a = (c5107 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p17152 a b)) (p17426 a b)) (p3497 a b)) (p17440 a b)) (p17439 a b)) (p3495 a b)) (p7051 a b)) (p6704 a b)) (p6703 a b)) (p7496 a b)) (p7498 a b)) (p17507 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p17152 a b)) (p17196 a b)) (p17393 a b)) rfl
theorem p17510 : (c2329 a b) = (c5107 a b) := tc_col a b rfl (p17508 a b) (p17509 a b)
theorem p17511 : (c5107 a b) = (c2329 a b) := tc_sym (p17510 a b)
theorem p17512 : (c2329 a b) = (c5107 a b) := tc_sym (p17511 a b)
theorem p17513 : (c2329 a b) * TCGen.eval a b TCGen.a = (c5046 a b) := tc_cong a b (p17512 a b) (p17392 a b) rfl
theorem p17514 : (c5046 a b) * TCGen.eval a b TCGen.A = (c2329 a b) := tc_inv a b (p17513 a b)
theorem p17515 : (c2329 a b) = (c5107 a b) := tc_sym (p17511 a b)
theorem p17516 : (c2330 a b) = (c5106 a b) := tc_col a b (p17515 a b) (p7500 a b) (p17391 a b)
theorem p17517 : (c5106 a b) = (c2330 a b) := tc_sym (p17516 a b)
theorem p17518 : (c2330 a b) = (c5106 a b) := tc_sym (p17517 a b)
theorem p17519 : (c369 a b) = (c5105 a b) := tc_col a b (p17518 a b) (p7502 a b) (p17389 a b)
theorem p17520 : (c5105 a b) = (c369 a b) := tc_sym (p17519 a b)
theorem p17521 : (c369 a b) = (c5105 a b) := tc_sym (p17520 a b)
theorem p17522 : (c368 a b) = (c5104 a b) := tc_col a b (p17521 a b) (p959 a b) (p17387 a b)
theorem p17523 : (c5104 a b) = (c368 a b) := tc_sym (p17522 a b)
theorem p17524 : (c368 a b) = (c5104 a b) := tc_sym (p17523 a b)
theorem p17525 : (c124 a b) = (c5103 a b) := tc_col a b (p17524 a b) (p957 a b) (p17385 a b)
theorem p17526 : (c5103 a b) = (c124 a b) := tc_sym (p17525 a b)
theorem p17527 : (c124 a b) = (c5103 a b) := tc_sym (p17526 a b)
theorem p17528 : (c46 a b) = (c5102 a b) := tc_col a b (p17527 a b) (p309 a b) (p17383 a b)
theorem p17529 : (c5102 a b) = (c46 a b) := tc_sym (p17528 a b)
theorem p17530 : (c46 a b) = (c5102 a b) := tc_sym (p17529 a b)
theorem p17531 : (c30 a b) = (c5101 a b) := tc_col a b (p17530 a b) (p1066 a b) (p17381 a b)
theorem p17532 : (c5101 a b) = (c30 a b) := tc_sym (p17531 a b)
theorem p17533 : (c30 a b) = (c5101 a b) := tc_sym (p17532 a b)
theorem p17534 : (c406 a b) = (c5100 a b) := tc_col a b (p17533 a b) (p1094 a b) (p17379 a b)
theorem p17535 : (c5100 a b) = (c406 a b) := tc_sym (p17534 a b)
theorem p17536 : (c406 a b) = (c5100 a b) := tc_sym (p17535 a b)
theorem p17537 : (c436 a b) = (c5099 a b) := tc_col a b (p17536 a b) (p1198 a b) (p17377 a b)
theorem p17538 : (c5099 a b) = (c436 a b) := tc_sym (p17537 a b)
theorem p17539 : (c436 a b) = (c5099 a b) := tc_sym (p17538 a b)
theorem p17540 : (c1152 a b) = (c2193 a b) := tc_col a b (p17539 a b) (p5677 a b) (p17375 a b)
theorem p17541 : (c2193 a b) = (c1152 a b) := tc_sym (p17540 a b)
theorem p17542 : (c1152 a b) = (c2193 a b) := tc_sym (p17541 a b)
theorem p17543 : (c3838 a b) = (c2195 a b) := tc_col a b (p17542 a b) (p13989 a b) (p6930 a b)
theorem p17544 : (c2195 a b) = (c3838 a b) := tc_sym (p17543 a b)
theorem p17545 : (c3838 a b) = (c2195 a b) := tc_sym (p17544 a b)
theorem p17546 : (c1152 a b) = (c2193 a b) := tc_sym (p17541 a b)
theorem p17547 : (c4100 a b) = (c2194 a b) := tc_col a b (p17546 a b) (p13987 a b) (p6928 a b)
theorem p17548 : (c2194 a b) = (c4100 a b) := tc_sym (p17547 a b)
theorem p17549 : (c4100 a b) = (c2194 a b) := tc_sym (p17548 a b)
theorem p17550 : (c1152 a b) = (c2193 a b) := tc_sym (p17541 a b)
theorem p17551 : (c1132 a b) = (c2161 a b) := tc_col a b (p17550 a b) (p3399 a b) (p6927 a b)
theorem p17552 : (c2161 a b) = (c1132 a b) := tc_sym (p17551 a b)
theorem p17553 : (c2195 a b) = (c3838 a b) := tc_sym (p17545 a b)
theorem p17554 : (c2211 a b) = (c3837 a b) := tc_col a b (p17553 a b) (p6968 a b) (p12672 a b)
theorem p17555 : (c3837 a b) = (c2211 a b) := tc_sym (p17554 a b)
theorem p17556 : (c2195 a b) = (c3838 a b) := tc_sym (p17545 a b)
theorem p17557 : (c2195 a b) * TCGen.eval a b TCGen.A = (c1152 a b) := tc_cong a b (p17556 a b) (p13990 a b) rfl
theorem p17558 : (c1152 a b) * TCGen.eval a b TCGen.a = (c2195 a b) := tc_inv a b (p17557 a b)
theorem p17559 : (c2195 a b) = (c3838 a b) := tc_sym (p17545 a b)
theorem p17560 : (c3991 a b) = (c3722 a b) := tc_col a b (p17559 a b) (p13173 a b) (p12673 a b)
theorem p17561 : (c3722 a b) = (c3991 a b) := tc_sym (p17560 a b)
theorem p17562 : (c3991 a b) = (c3722 a b) := tc_sym (p17561 a b)
theorem p17563 : (c2194 a b) = (c4100 a b) := tc_sym (p17549 a b)
theorem p17564 : (c2194 a b) * TCGen.eval a b TCGen.a = (c1152 a b) := tc_cong a b (p17563 a b) (p13988 a b) rfl
theorem p17565 : (c1152 a b) * TCGen.eval a b TCGen.A = (c2194 a b) := tc_inv a b (p17564 a b)
theorem p17566 : (c2194 a b) = (c4100 a b) := tc_sym (p17549 a b)
theorem p17567 : (c2194 a b) * TCGen.eval a b TCGen.B = (c4652 a b) := tc_cong a b (p17566 a b) (p16072 a b) rfl
theorem p17568 : (c4652 a b) * TCGen.eval a b TCGen.b = (c2194 a b) := tc_inv a b (p17567 a b)
theorem p17569 : (c1132 a b) = (c2161 a b) := tc_sym (p17552 a b)
theorem p17570 : (c1133 a b) = (c2162 a b) := tc_col a b (p17569 a b) (p3354 a b) (p6842 a b)
theorem p17571 : (c2162 a b) = (c1133 a b) := tc_sym (p17570 a b)
theorem p17572 : (c1132 a b) = (c2161 a b) := tc_sym (p17552 a b)
theorem p17573 : (c1892 a b) = (c2160 a b) := tc_col a b (p17572 a b) (p5919 a b) (p6841 a b)
theorem p17574 : (c2160 a b) = (c1892 a b) := tc_sym (p17573 a b)
theorem p17575 : (c2211 a b) = (c3837 a b) := tc_sym (p17555 a b)
theorem p17576 : (c5087 a b) = (c3836 a b) := tc_col a b (p17575 a b) (p17346 a b) (p12670 a b)
theorem p17577 : (c3836 a b) = (c5087 a b) := tc_sym (p17576 a b)
theorem p17578 : (c5087 a b) = (c3836 a b) := tc_sym (p17577 a b)
theorem p17579 : (c3722 a b) = (c3991 a b) := tc_sym (p17562 a b)
theorem p17580 : (c2526 a b) = (c3992 a b) := tc_col a b (p17579 a b) (p12331 a b) (p13175 a b)
theorem p17581 : (c3992 a b) = (c2526 a b) := tc_sym (p17580 a b)
theorem p17582 : (c3722 a b) = (c3991 a b) := tc_sym (p17562 a b)
theorem p17583 : (c3815 a b) = (c4017 a b) := tc_col a b (p17582 a b) (p13632 a b) (p17274 a b)
theorem p17584 : (c4017 a b) = (c3815 a b) := tc_sym (p17583 a b)
theorem p17585 : (c3722 a b) = (c3991 a b) := tc_sym (p17562 a b)
theorem p17586 : (c3908 a b) = (c663 a b) := tc_col a b (p17585 a b) (p12894 a b) (p17267 a b)
theorem p17587 : (c663 a b) = (c3908 a b) := tc_sym (p17586 a b)
theorem p17588 : (c3908 a b) = (c663 a b) := tc_sym (p17587 a b)
theorem p17589 : (c3722 a b) = (c3991 a b) := tc_sym (p17562 a b)
theorem p17590 : (c3722 a b) * TCGen.eval a b TCGen.B = (c2195 a b) := tc_cong a b (p17589 a b) (p13174 a b) rfl
theorem p17591 : (c2195 a b) * TCGen.eval a b TCGen.b = (c3722 a b) := tc_inv a b (p17590 a b)
theorem p17592 : (c1133 a b) = (c2162 a b) := tc_sym (p17571 a b)
theorem p17593 : (c1134 a b) = (c5096 a b) := tc_col a b (p17592 a b) (p3356 a b) (p17366 a b)
theorem p17594 : (c5096 a b) = (c1134 a b) := tc_sym (p17593 a b)
theorem p17595 : (c1133 a b) = (c2162 a b) := tc_sym (p17571 a b)
theorem p17596 : (c1133 a b) * TCGen.eval a b TCGen.B = (c2163 a b) := tc_cong a b (p17595 a b) (p6844 a b) rfl
theorem p17597 : (c2163 a b) * TCGen.eval a b TCGen.b = (c1133 a b) := tc_inv a b (p17596 a b)
theorem p17598 : (c1892 a b) = (c2160 a b) := tc_sym (p17574 a b)
theorem p17599 : (c1892 a b) * TCGen.eval a b TCGen.A = (c2192 a b) := tc_cong a b (p17598 a b) (p6924 a b) rfl
theorem p17600 : (c2192 a b) * TCGen.eval a b TCGen.a = (c1892 a b) := tc_inv a b (p17599 a b)
theorem p17601 : (c1892 a b) = (c2160 a b) := tc_sym (p17574 a b)
theorem p17602 : (c1893 a b) = (c604 a b) := tc_col a b (p17601 a b) (p5923 a b) (p6839 a b)
theorem p17603 : (c604 a b) = (c1893 a b) := tc_sym (p17602 a b)
theorem p17604 : (c1893 a b) = (c604 a b) := tc_sym (p17603 a b)
theorem p17605 : (c1892 a b) = (c2160 a b) := tc_sym (p17574 a b)
theorem p17606 : (c1891 a b) = (c2196 a b) := tc_col a b (p17605 a b) (p5917 a b) (p6934 a b)
theorem p17607 : (c2196 a b) = (c1891 a b) := tc_sym (p17606 a b)
theorem p17608 : (c3836 a b) = (c5087 a b) := tc_sym (p17578 a b)
theorem p17609 : (c3836 a b) * TCGen.eval a b TCGen.a = (c5088 a b) := tc_cong a b (p17608 a b) (p17348 a b) rfl
theorem p17610 : (c5088 a b) * TCGen.eval a b TCGen.A = (c3836 a b) := tc_inv a b (p17609 a b)
theorem p17611 : (c3836 a b) = (c5087 a b) := tc_sym (p17578 a b)
theorem p17612 : (c3836 a b) * TCGen.eval a b TCGen.b = (c2211 a b) := tc_cong a b (p17611 a b) (p17347 a b) rfl
theorem p17613 : (c2211 a b) * TCGen.eval a b TCGen.B = (c3836 a b) := tc_inv a b (p17612 a b)
theorem p17614 : (c3836 a b) = (c5087 a b) := tc_sym (p17578 a b)
theorem p17615 : (c3836 a b) * TCGen.eval a b TCGen.B = (c5108 a b) := tc_cong a b (p17614 a b) (p17396 a b) rfl
theorem p17616 : (c5108 a b) * TCGen.eval a b TCGen.b = (c3836 a b) := tc_inv a b (p17615 a b)
theorem p17617 : (c2526 a b) = (c3992 a b) := tc_sym (p17581 a b)
theorem p17618 : (c2527 a b) = (c3993 a b) := tc_col a b (p17617 a b) (p8308 a b) (p13177 a b)
theorem p17619 : (c3993 a b) = (c2527 a b) := tc_sym (p17618 a b)
theorem p17620 : (c2526 a b) = (c3992 a b) := tc_sym (p17581 a b)
theorem p17621 : (c479 a b) = (c5062 a b) := tc_col a b (p17620 a b) (p8307 a b) (p17284 a b)
theorem p17622 : (c5062 a b) = (c479 a b) := tc_sym (p17621 a b)
theorem p17623 : (c2526 a b) = (c3992 a b) := tc_sym (p17581 a b)
theorem p17624 : (c2551 a b) = (c5066 a b) := tc_col a b (p17623 a b) (p8364 a b) (p17294 a b)
theorem p17625 : (c5066 a b) = (c2551 a b) := tc_sym (p17624 a b)
theorem p17626 : (c3815 a b) = (c4017 a b) := tc_sym (p17584 a b)
theorem p17627 : (c3814 a b) = (c4016 a b) := tc_col a b (p17626 a b) (p12609 a b) (p13258 a b)
theorem p17628 : (c4016 a b) = (c3814 a b) := tc_sym (p17627 a b)
theorem p17629 : (c663 a b) = (c3908 a b) := tc_sym (p17588 a b)
theorem p17630 : (c664 a b) = (c3907 a b) := tc_col a b (p17629 a b) (p1980 a b) (p12892 a b)
theorem p17631 : (c3907 a b) = (c664 a b) := tc_sym (p17630 a b)
theorem p17632 : (c663 a b) = (c3908 a b) := tc_sym (p17588 a b)
theorem p17633 : (c663 a b) * TCGen.eval a b TCGen.B = (c3722 a b) := tc_cong a b (p17632 a b) (p12893 a b) rfl
theorem p17634 : (c3722 a b) * TCGen.eval a b TCGen.b = (c663 a b) := tc_inv a b (p17633 a b)
theorem p17635 : (c1134 a b) = (c5096 a b) := tc_sym (p17594 a b)
theorem p17636 : (c1134 a b) * TCGen.eval a b TCGen.A = (c5097 a b) := tc_cong a b (p17635 a b) (p17368 a b) rfl
theorem p17637 : (c5097 a b) * TCGen.eval a b TCGen.a = (c1134 a b) := tc_inv a b (p17636 a b)
theorem p17638 : (c604 a b) = (c1893 a b) := tc_sym (p17604 a b)
theorem p17639 : (c2028 a b) = (c1839 a b) := tc_col a b (p17638 a b) (p6805 a b) (p5921 a b)
theorem p17640 : (c1839 a b) = (c2028 a b) := tc_sym (p17639 a b)
theorem p17641 : (c2028 a b) = (c1839 a b) := tc_sym (p17640 a b)
theorem p17642 : (c604 a b) = (c1893 a b) := tc_sym (p17604 a b)
theorem p17643 : (c604 a b) * TCGen.eval a b TCGen.B = (c1892 a b) := tc_cong a b (p17642 a b) (p5922 a b) rfl
theorem p17644 : (c1892 a b) * TCGen.eval a b TCGen.b = (c604 a b) := tc_inv a b (p17643 a b)
theorem p17645 : (c1891 a b) = (c2196 a b) := tc_sym (p17607 a b)
theorem p17646 : (c1891 a b) * TCGen.eval a b TCGen.a = (c2197 a b) := tc_cong a b (p17645 a b) (p6936 a b) rfl
theorem p17647 : (c2197 a b) * TCGen.eval a b TCGen.A = (c1891 a b) := tc_inv a b (p17646 a b)
theorem p17648 : (c1891 a b) = (c2196 a b) := tc_sym (p17607 a b)
theorem p17649 : (c1891 a b) * TCGen.eval a b TCGen.A = (c2412 a b) := tc_cong a b (p17648 a b) (p7914 a b) rfl
theorem p17650 : (c2412 a b) * TCGen.eval a b TCGen.a = (c1891 a b) := tc_inv a b (p17649 a b)
theorem p17651 : (c2527 a b) = (c3993 a b) := tc_sym (p17619 a b)
theorem p17652 : (c2528 a b) = (c3994 a b) := tc_col a b (p17651 a b) (p8310 a b) (p13179 a b)
theorem p17653 : (c3994 a b) = (c2528 a b) := tc_sym (p17652 a b)
theorem p17657 : (c479 a b) = (c5062 a b) := tc_sym (p17622 a b)
theorem p17658 : (c497 a b) = (c5063 a b) := tc_col a b (p17657 a b) (p1393 a b) (p17286 a b)
theorem p17659 : (c5063 a b) = (c497 a b) := tc_sym (p17658 a b)
theorem p17660 : (c2551 a b) = (c5066 a b) := tc_sym (p17625 a b)
theorem p17661 : (c497 a b) = (c5067 a b) := tc_col a b (p17660 a b) (p13953 a b) (p17296 a b)
theorem p17662 : (c5067 a b) = (c497 a b) := tc_sym (p17661 a b)
theorem p17666 : (c3814 a b) = (c4016 a b) := tc_sym (p17628 a b)
theorem p17667 : (c3813 a b) = (c4015 a b) := tc_col a b (p17666 a b) (p12607 a b) (p13256 a b)
theorem p17668 : (c4015 a b) = (c3813 a b) := tc_sym (p17667 a b)
theorem p17669 : (c664 a b) = (c3907 a b) := tc_sym (p17631 a b)
theorem p17670 : (c850 a b) = (c3906 a b) := tc_col a b (p17669 a b) (p2492 a b) (p12890 a b)
theorem p17671 : (c3906 a b) = (c850 a b) := tc_sym (p17670 a b)
theorem p17672 : (c1839 a b) = (c2028 a b) := tc_sym (p17641 a b)
theorem p17673 : (c1840 a b) = (c2029 a b) := tc_col a b (p17672 a b) (p5727 a b) (p6433 a b)
theorem p17674 : (c2029 a b) = (c1840 a b) := tc_sym (p17673 a b)
theorem p17675 : (c1839 a b) = (c2028 a b) := tc_sym (p17641 a b)
theorem p17676 : (c1760 a b) = (c2097 a b) := tc_col a b (p17675 a b) (p5726 a b) (p6801 a b)
theorem p17677 : (c2097 a b) = (c1760 a b) := tc_sym (p17676 a b)
theorem p17678 : (c1839 a b) = (c2028 a b) := tc_sym (p17641 a b)
theorem p17679 : (c1891 a b) = (c2185 a b) := tc_col a b (p17678 a b) (p5914 a b) (p6908 a b)
theorem p17680 : (c2185 a b) = (c1891 a b) := tc_sym (p17679 a b)
theorem p17681 : (c1839 a b) = (c2028 a b) := tc_sym (p17641 a b)
theorem p17682 : (c1839 a b) * TCGen.eval a b TCGen.B = (c604 a b) := tc_cong a b (p17681 a b) (p6804 a b) rfl
theorem p17683 : (c604 a b) * TCGen.eval a b TCGen.b = (c1839 a b) := tc_inv a b (p17682 a b)
theorem p17684 : (c2528 a b) = (c3994 a b) := tc_sym (p17653 a b)
theorem p17685 : (c3736 a b) = (c3995 a b) := tc_col a b (p17684 a b) (p13962 a b) (p13181 a b)
theorem p17686 : (c3995 a b) = (c3736 a b) := tc_sym (p17685 a b)
theorem p17687 : (c497 a b) = (c5063 a b) := tc_sym (p17659 a b)
theorem p17688 : (c499 a b) = (c5064 a b) := tc_col a b (p17687 a b) (p1397 a b) (p17288 a b)
theorem p17689 : (c5064 a b) = (c499 a b) := tc_sym (p17688 a b)
theorem p17690 : (c497 a b) = (c5067 a b) := tc_sym (p17662 a b)
theorem p17691 : (c499 a b) = (c5068 a b) := tc_col a b (p17690 a b) (p1397 a b) (p17298 a b)
theorem p17692 : (c5068 a b) = (c499 a b) := tc_sym (p17691 a b)
theorem p17693 : (c3813 a b) = (c4015 a b) := tc_sym (p17668 a b)
theorem p17694 : (c3813 a b) * TCGen.eval a b TCGen.B = (c4014 a b) := tc_cong a b (p17693 a b) (p13254 a b) rfl
theorem p17695 : (c4014 a b) * TCGen.eval a b TCGen.b = (c3813 a b) := tc_inv a b (p17694 a b)
theorem p17696 : (c850 a b) = (c3906 a b) := tc_sym (p17671 a b)
theorem p17697 : (c5043 a b) = (c3905 a b) := tc_col a b (p17696 a b) (p17180 a b) (p12888 a b)
theorem p17698 : (c3905 a b) = (c5043 a b) := tc_sym (p17697 a b)
theorem p17699 : (c5043 a b) = (c3905 a b) := tc_sym (p17698 a b)
theorem p17700 : (c1840 a b) = (c2029 a b) := tc_sym (p17674 a b)
theorem p17701 : (c1840 a b) * TCGen.eval a b TCGen.a = (c2030 a b) := tc_cong a b (p17700 a b) (p6435 a b) rfl
theorem p17702 : (c2030 a b) * TCGen.eval a b TCGen.A = (c1840 a b) := tc_inv a b (p17701 a b)
theorem p17703 : (c1840 a b) = (c2029 a b) := tc_sym (p17674 a b)
theorem p17704 : (c1841 a b) = (c2180 a b) := tc_col a b (p17703 a b) (p5729 a b) (p6888 a b)
theorem p17705 : (c2180 a b) = (c1841 a b) := tc_sym (p17704 a b)
theorem p17706 : (c1760 a b) = (c2097 a b) := tc_sym (p17677 a b)
theorem p17707 : (c1890 a b) = (c2096 a b) := tc_col a b (p17706 a b) (p5883 a b) (p6599 a b)
theorem p17708 : (c2096 a b) = (c1890 a b) := tc_sym (p17707 a b)
theorem p17709 : (c1891 a b) = (c2185 a b) := tc_sym (p17680 a b)
theorem p17710 : (c2197 a b) = (c2186 a b) := tc_col a b (p17709 a b) (p17646 a b) (p6910 a b)
theorem p17711 : (c2186 a b) = (c2197 a b) := tc_sym (p17710 a b)
theorem p17712 : (c2197 a b) = (c2186 a b) := tc_sym (p17711 a b)
theorem p17713 : (c1891 a b) = (c2185 a b) := tc_sym (p17680 a b)
theorem p17714 : (c2412 a b) = (c2420 a b) := tc_col a b (p17713 a b) (p17649 a b) (p7934 a b)
theorem p17715 : (c2420 a b) = (c2412 a b) := tc_sym (p17714 a b)
theorem p17716 : (c3736 a b) = (c3995 a b) := tc_sym (p17686 a b)
theorem p17717 : (c3737 a b) = (c3975 a b) := tc_col a b (p17716 a b) (p12366 a b) (p13183 a b)
theorem p17718 : (c3975 a b) = (c3737 a b) := tc_sym (p17717 a b)
theorem p17719 : (c499 a b) = (c5064 a b) := tc_sym (p17689 a b)
theorem p17720 : (c469 a b) = (c5065 a b) := tc_col a b (p17719 a b) (p1412 a b) (p17290 a b)
theorem p17721 : (c5065 a b) = (c469 a b) := tc_sym (p17720 a b)
theorem p17722 : (c499 a b) = (c5068 a b) := tc_sym (p17692 a b)
theorem p17723 : (c2554 a b) = (c5069 a b) := tc_col a b (p17722 a b) (p13966 a b) (p17300 a b)
theorem p17724 : (c5069 a b) = (c2554 a b) := tc_sym (p17723 a b)
theorem p17725 : (c3905 a b) = (c5043 a b) := tc_sym (p17699 a b)
theorem p17726 : (c3905 a b) * TCGen.eval a b TCGen.a = (c850 a b) := tc_cong a b (p17725 a b) (p17181 a b) rfl
theorem p17727 : (c850 a b) * TCGen.eval a b TCGen.A = (c3905 a b) := tc_inv a b (p17726 a b)
theorem p17728 : (c3905 a b) = (c5043 a b) := tc_sym (p17699 a b)
theorem p17729 : (c3905 a b) * TCGen.eval a b TCGen.A = (c5052 a b) := tc_cong a b (p17728 a b) (p17490 a b) rfl
theorem p17730 : (c5052 a b) * TCGen.eval a b TCGen.a = (c3905 a b) := tc_inv a b (p17729 a b)
theorem p17731 : (c1841 a b) = (c2180 a b) := tc_sym (p17705 a b)
theorem p17732 : (c1841 a b) * TCGen.eval a b TCGen.a = (c2182 a b) := tc_cong a b (p17731 a b) (p6892 a b) rfl
theorem p17733 : (c2182 a b) * TCGen.eval a b TCGen.A = (c1841 a b) := tc_inv a b (p17732 a b)
theorem p17734 : (c1841 a b) = (c2180 a b) := tc_sym (p17705 a b)
theorem p17735 : (c1841 a b) * TCGen.eval a b TCGen.A = (c2181 a b) := tc_cong a b (p17734 a b) (p6890 a b) rfl
theorem p17736 : (c2181 a b) * TCGen.eval a b TCGen.a = (c1841 a b) := tc_inv a b (p17735 a b)
theorem p17737 : (c1890 a b) = (c2096 a b) := tc_sym (p17708 a b)
theorem p17738 : (c1890 a b) * TCGen.eval a b TCGen.b = (c967 a b) := tc_cong a b (p17737 a b) (p6597 a b) rfl
theorem p17739 : (c967 a b) * TCGen.eval a b TCGen.B = (c1890 a b) := tc_inv a b (p17738 a b)
theorem p17740 : (c2186 a b) = (c2197 a b) := tc_sym (p17712 a b)
theorem p17741 : (c2187 a b) = (c2198 a b) := tc_col a b (p17740 a b) (p6912 a b) (p6938 a b)
theorem p17742 : (c2198 a b) = (c2187 a b) := tc_sym (p17741 a b)
theorem p17743 : (c2186 a b) = (c2197 a b) := tc_sym (p17712 a b)
theorem p17744 : (c2186 a b) * TCGen.eval a b TCGen.A = (c1891 a b) := tc_cong a b (p17743 a b) (p17647 a b) rfl
theorem p17745 : (c1891 a b) * TCGen.eval a b TCGen.a = (c2186 a b) := tc_inv a b (p17744 a b)
theorem p17746 : (c2412 a b) = (c2420 a b) := tc_sym (p17715 a b)
theorem p17747 : (c2411 a b) = (c2419 a b) := tc_col a b (p17746 a b) (p7912 a b) (p7932 a b)
theorem p17748 : (c2419 a b) = (c2411 a b) := tc_sym (p17747 a b)
theorem p17749 : (c3737 a b) = (c3975 a b) := tc_sym (p17718 a b)
theorem p17750 : (c3737 a b) * TCGen.eval a b TCGen.a = (c1704 a b) := tc_cong a b (p17749 a b) (p13133 a b) rfl
theorem p17751 : (c1704 a b) * TCGen.eval a b TCGen.A = (c3737 a b) := tc_inv a b (p17750 a b)
theorem p17752 : (c3737 a b) = (c3975 a b) := tc_sym (p17718 a b)
theorem p17753 : (c3738 a b) = (c3976 a b) := tc_col a b (p17752 a b) (p12368 a b) (p13138 a b)
theorem p17754 : (c3976 a b) = (c3738 a b) := tc_sym (p17753 a b)
theorem p17755 : (c3737 a b) = (c3975 a b) := tc_sym (p17718 a b)
theorem p17756 : (c3737 a b) * TCGen.eval a b TCGen.B = (c3974 a b) := tc_cong a b (p17755 a b) (p13132 a b) rfl
theorem p17757 : (c3974 a b) * TCGen.eval a b TCGen.b = (c3737 a b) := tc_inv a b (p17756 a b)
theorem p17758 : (c469 a b) = (c5065 a b) := tc_sym (p17721 a b)
theorem p17759 : (c468 a b) = (c5036 a b) := tc_col a b (p17758 a b) (p1273 a b) (p17292 a b)
theorem p17760 : (c5036 a b) = (c468 a b) := tc_sym (p17759 a b)
theorem p17761 : (c2554 a b) = (c5069 a b) := tc_sym (p17724 a b)
theorem p17762 : (c3229 a b) = (c5115 a b) := tc_col a b (p17761 a b) (p15622 a b) (p17462 a b)
theorem p17763 : (c5115 a b) = (c3229 a b) := tc_sym (p17762 a b)
theorem p17764 : (c2187 a b) = (c2198 a b) := tc_sym (p17742 a b)
theorem p17765 : (c2187 a b) * TCGen.eval a b TCGen.B = (c2199 a b) := tc_cong a b (p17764 a b) (p6940 a b) rfl
theorem p17766 : (c2199 a b) * TCGen.eval a b TCGen.b = (c2187 a b) := tc_inv a b (p17765 a b)
theorem p17767 : (c2411 a b) = (c2419 a b) := tc_sym (p17748 a b)
theorem p17768 : (c2411 a b) * TCGen.eval a b TCGen.b = (c2418 a b) := tc_cong a b (p17767 a b) (p7930 a b) rfl
theorem p17770 : (c3738 a b) = (c3976 a b) := tc_sym (p17754 a b)
theorem p17771 : (c3739 a b) = (c4091 a b) := tc_col a b (p17770 a b) (p12370 a b) (p13926 a b)
theorem p17772 : (c4091 a b) = (c3739 a b) := tc_sym (p17771 a b)
theorem p17773 : (c3738 a b) = (c3976 a b) := tc_sym (p17754 a b)
theorem p17774 : (c3738 a b) * TCGen.eval a b TCGen.b = (c3973 a b) := tc_cong a b (p17773 a b) (p13136 a b) rfl
theorem p17775 : (c3973 a b) * TCGen.eval a b TCGen.B = (c3738 a b) := tc_inv a b (p17774 a b)
theorem p17776 : (c468 a b) = (c5036 a b) := tc_sym (p17760 a b)
theorem p17777 : (c467 a b) = (c2508 a b) := tc_col a b (p17776 a b) (p1271 a b) (p17162 a b)
theorem p17778 : (c2508 a b) = (c467 a b) := tc_sym (p17777 a b)
theorem p17779 : (c468 a b) = (c5036 a b) := tc_sym (p17760 a b)
theorem p17780 : (c3226 a b) = (c5081 a b) := tc_col a b (p17779 a b) (p15642 a b) (p17333 a b)
theorem p17781 : (c5081 a b) = (c3226 a b) := tc_sym (p17780 a b)
theorem p17782 : (c3229 a b) = (c5115 a b) := tc_sym (p17763 a b)
theorem p17783 : (c4515 a b) = (c5047 a b) := tc_col a b (p17782 a b) (p15606 a b) (p17460 a b)
theorem p17784 : (c5047 a b) = (c4515 a b) := tc_sym (p17783 a b)
theorem p17785 : (c3739 a b) = (c4091 a b) := tc_sym (p17772 a b)
theorem p17786 : (c3739 a b) * TCGen.eval a b TCGen.b = (c4090 a b) := tc_cong a b (p17785 a b) (p13924 a b) rfl
theorem p17787 : (c4090 a b) * TCGen.eval a b TCGen.B = (c3739 a b) := tc_inv a b (p17786 a b)
theorem p17788 : (c467 a b) = (c2508 a b) := tc_sym (p17778 a b)
theorem p17789 : (c467 a b) * TCGen.eval a b TCGen.a = (c1700 a b) := tc_cong a b (p17788 a b) (p8204 a b) rfl
theorem p17790 : (c1700 a b) * TCGen.eval a b TCGen.A = (c467 a b) := tc_inv a b (p17789 a b)
theorem p17791 : (c467 a b) = (c2508 a b) := tc_sym (p17778 a b)
theorem p17792 : (c467 a b) * TCGen.eval a b TCGen.b = (c691 a b) := tc_cong a b (p17791 a b) (p12980 a b) rfl
theorem p17793 : (c691 a b) * TCGen.eval a b TCGen.B = (c467 a b) := tc_inv a b (p17792 a b)
theorem p17794 : (c467 a b) = (c2508 a b) := tc_sym (p17778 a b)
theorem p17795 : (c466 a b) = (c117 a b) := tc_col a b (p17794 a b) (p1269 a b) (p12968 a b)
theorem p17796 : (c117 a b) = (c466 a b) := tc_sym (p17795 a b)
theorem p17797 : (c466 a b) = (c117 a b) := tc_sym (p17796 a b)
theorem p17798 : (c3226 a b) = (c5081 a b) := tc_sym (p17781 a b)
theorem p17799 : (c3226 a b) * TCGen.eval a b TCGen.A = (c5132 a b) := tc_cong a b (p17798 a b) (p17506 a b) rfl
theorem p17801 : (c3226 a b) = (c5081 a b) := tc_sym (p17781 a b)
theorem p17802 : (c3225 a b) = (c5086 a b) := tc_col a b (p17801 a b) (p10508 a b) (p17345 a b)
theorem p17803 : (c5086 a b) = (c3225 a b) := tc_sym (p17802 a b)
theorem p17804 : (c3226 a b) = (c5081 a b) := tc_sym (p17781 a b)
theorem p17805 : (c3876 a b) = (c5080 a b) := tc_col a b (p17804 a b) (p15644 a b) (p17331 a b)
theorem p17806 : (c5080 a b) = (c3876 a b) := tc_sym (p17805 a b)
theorem p17807 : (c4515 a b) = (c5047 a b) := tc_sym (p17784 a b)
theorem p17808 : (c4534 a b) = (c5046 a b) := tc_col a b (p17807 a b) (p15455 a b) (p17199 a b)
theorem p17809 : (c5046 a b) = (c4534 a b) := tc_sym (p17808 a b)
theorem p17810 : (c4515 a b) = (c5047 a b) := tc_sym (p17784 a b)
theorem p17811 : (c4414 a b) = (c5048 a b) := tc_col a b (p17810 a b) (p15395 a b) (p17200 a b)
theorem p17812 : (c5048 a b) = (c4414 a b) := tc_sym (p17811 a b)
theorem p17813 : (c117 a b) = (c466 a b) := tc_sym (p17797 a b)
theorem p17814 : (c118 a b) = (c465 a b) := tc_col a b (p17813 a b) (p295 a b) (p1267 a b)
theorem p17815 : (c465 a b) = (c118 a b) := tc_sym (p17814 a b)
theorem p17816 : (c117 a b) = (c466 a b) := tc_sym (p17797 a b)
theorem p17817 : (c117 a b) * TCGen.eval a b TCGen.b = (c467 a b) := tc_cong a b (p17816 a b) (p1268 a b) rfl
theorem p17818 : (c467 a b) * TCGen.eval a b TCGen.B = (c117 a b) := tc_inv a b (p17817 a b)
theorem p17819 : (c3225 a b) = (c5086 a b) := tc_sym (p17803 a b)
theorem p17820 : (c3225 a b) * TCGen.eval a b TCGen.A = (c5120 a b) := tc_cong a b (p17819 a b) (p17474 a b) rfl
theorem p17821 : (c5120 a b) * TCGen.eval a b TCGen.a = (c3225 a b) := tc_inv a b (p17820 a b)
theorem p17822 : (c3225 a b) = (c5086 a b) := tc_sym (p17803 a b)
theorem p17823 : (c3225 a b) * TCGen.eval a b TCGen.b = (c5085 a b) := tc_cong a b (p17822 a b) (p17343 a b) rfl
theorem p17825 : (c3876 a b) = (c5080 a b) := tc_sym (p17806 a b)
theorem p17826 : (c3876 a b) * TCGen.eval a b TCGen.B = (c5079 a b) := tc_cong a b (p17825 a b) (p17329 a b) rfl
theorem p17827 : (c5079 a b) * TCGen.eval a b TCGen.b = (c3876 a b) := tc_inv a b (p17826 a b)
theorem p17828 : (c4534 a b) = (c5046 a b) := tc_sym (p17809 a b)
theorem p17829 : (c4578 a b) = (c2329 a b) := tc_col a b (p17828 a b) (p15671 a b) (p17514 a b)
theorem p17830 : (c2329 a b) = (c4578 a b) := tc_sym (p17829 a b)
theorem p17831 : (c4578 a b) = (c2329 a b) := tc_sym (p17830 a b)
theorem p17832 : (c4534 a b) = (c5046 a b) := tc_sym (p17809 a b)
theorem p17833 : (c4632 a b) = (c1954 a b) := tc_col a b (p17832 a b) (p16012 a b) (p17197 a b)
theorem p17834 : (c1954 a b) = (c4632 a b) := tc_sym (p17833 a b)
theorem p17835 : (c4632 a b) = (c1954 a b) := tc_sym (p17834 a b)
theorem p17836 : (c4534 a b) = (c5046 a b) := tc_sym (p17809 a b)
theorem p17837 : (c1879 a b) = (c4028 a b) := tc_col a b (p17836 a b) (p15674 a b) (p17226 a b)
theorem p17838 : (c4028 a b) = (c1879 a b) := tc_sym (p17837 a b)
theorem p17839 : (c4414 a b) = (c5048 a b) := tc_sym (p17812 a b)
theorem p17840 : (c4388 a b) = (c5049 a b) := tc_col a b (p17839 a b) (p15086 a b) (p17202 a b)
theorem p17841 : (c5049 a b) = (c4388 a b) := tc_sym (p17840 a b)
theorem p17842 : (c118 a b) = (c465 a b) := tc_sym (p17815 a b)
theorem p17843 : (c851 a b) = (c464 a b) := tc_col a b (p17842 a b) (p17194 a b) (p1265 a b)
theorem p17844 : (c464 a b) = (c851 a b) := tc_sym (p17843 a b)
theorem p17845 : (c851 a b) = (c464 a b) := tc_sym (p17844 a b)
theorem p17846 : (c2329 a b) = (c4578 a b) := tc_sym (p17831 a b)
theorem p17847 : (c2329 a b) * TCGen.eval a b TCGen.a = (c4534 a b) := tc_cong a b (p17846 a b) (p15672 a b) rfl
theorem p17848 : (c4534 a b) * TCGen.eval a b TCGen.A = (c2329 a b) := tc_inv a b (p17847 a b)
theorem p17849 : (c1954 a b) = (c4632 a b) := tc_sym (p17835 a b)
theorem p17850 : (c1191 a b) = (c4631 a b) := tc_col a b (p17849 a b) (p17426 a b) (p16010 a b)
theorem p17851 : (c4631 a b) = (c1191 a b) := tc_sym (p17850 a b)
theorem p17852 : (c1954 a b) = (c4632 a b) := tc_sym (p17835 a b)
theorem p17853 : (c1954 a b) * TCGen.eval a b TCGen.B = (c4534 a b) := tc_cong a b (p17852 a b) (p16011 a b) rfl
theorem p17854 : (c4534 a b) * TCGen.eval a b TCGen.b = (c1954 a b) := tc_inv a b (p17853 a b)
theorem p17855 : (c1879 a b) = (c4028 a b) := tc_sym (p17838 a b)
theorem p17856 : (c1879 a b) * TCGen.eval a b TCGen.a = (c5121 a b) := tc_cong a b (p17855 a b) (p17475 a b) rfl
theorem p17857 : (c5121 a b) * TCGen.eval a b TCGen.A = (c1879 a b) := tc_inv a b (p17856 a b)
theorem p17858 : (c1879 a b) = (c4028 a b) := tc_sym (p17838 a b)
theorem p17859 : (c1880 a b) = (c4027 a b) := tc_col a b (p17858 a b) (p5817 a b) (p13344 a b)
theorem p17860 : (c4027 a b) = (c1880 a b) := tc_sym (p17859 a b)
theorem p17861 : (c1879 a b) = (c4028 a b) := tc_sym (p17838 a b)
theorem p17862 : (c1878 a b) = (c1953 a b) := tc_col a b (p17861 a b) (p5816 a b) (p13345 a b)
theorem p17863 : (c1953 a b) = (c1878 a b) := tc_sym (p17862 a b)
theorem p17864 : (c4388 a b) = (c5049 a b) := tc_sym (p17841 a b)
theorem p17865 : (c4430 a b) = (c5050 a b) := tc_col a b (p17864 a b) (p15124 a b) (p17204 a b)
theorem p17866 : (c5050 a b) = (c4430 a b) := tc_sym (p17865 a b)
theorem p17867 : (c464 a b) = (c851 a b) := tc_sym (p17845 a b)
theorem p17868 : (c463 a b) = (c5052 a b) := tc_col a b (p17867 a b) (p1263 a b) (p17210 a b)
theorem p17869 : (c5052 a b) = (c463 a b) := tc_sym (p17868 a b)
theorem p17870 : (c464 a b) = (c851 a b) := tc_sym (p17845 a b)
theorem p17871 : (c464 a b) * TCGen.eval a b TCGen.A = (c850 a b) := tc_cong a b (p17870 a b) (p2495 a b) rfl
theorem p17872 : (c850 a b) * TCGen.eval a b TCGen.a = (c464 a b) := tc_inv a b (p17871 a b)
theorem p17873 : (c464 a b) = (c851 a b) := tc_sym (p17845 a b)
theorem p17874 : (c464 a b) * TCGen.eval a b TCGen.b = (c852 a b) := tc_cong a b (p17873 a b) (p2496 a b) rfl
theorem p17875 : (c852 a b) * TCGen.eval a b TCGen.B = (c464 a b) := tc_inv a b (p17874 a b)
theorem p17876 : (c464 a b) = (c851 a b) := tc_sym (p17845 a b)
theorem p17877 : (c464 a b) * TCGen.eval a b TCGen.B = (c118 a b) := tc_cong a b (p17876 a b) (p17195 a b) rfl
theorem p17878 : (c118 a b) * TCGen.eval a b TCGen.b = (c464 a b) := tc_inv a b (p17877 a b)
theorem p17879 : (c1191 a b) = (c4631 a b) := tc_sym (p17851 a b)
theorem p17880 : (c5116 a b) = (c4630 a b) := tc_col a b (p17879 a b) (p17463 a b) (p16008 a b)
theorem p17881 : (c4630 a b) = (c5116 a b) := tc_sym (p17880 a b)
theorem p17882 : (c5116 a b) = (c4630 a b) := tc_sym (p17881 a b)
theorem p17883 : (c1880 a b) = (c4027 a b) := tc_sym (p17860 a b)
theorem p17884 : (c1881 a b) = (c4026 a b) := tc_col a b (p17883 a b) (p5819 a b) (p13342 a b)
theorem p17885 : (c4026 a b) = (c1881 a b) := tc_sym (p17884 a b)
theorem p17886 : (c1878 a b) = (c1953 a b) := tc_sym (p17863 a b)
theorem p17887 : (c1878 a b) * TCGen.eval a b TCGen.a = (c907 a b) := tc_cong a b (p17886 a b) (p6081 a b) rfl
theorem p17888 : (c907 a b) * TCGen.eval a b TCGen.A = (c1878 a b) := tc_inv a b (p17887 a b)
theorem p17889 : (c1878 a b) = (c1953 a b) := tc_sym (p17863 a b)
theorem p17890 : (c1877 a b) = (c1813 a b) := tc_col a b (p17889 a b) (p5814 a b) (p17145 a b)
theorem p17891 : (c1813 a b) = (c1877 a b) := tc_sym (p17890 a b)
theorem p17892 : (c1877 a b) = (c1813 a b) := tc_sym (p17891 a b)
theorem p17893 : (c1878 a b) = (c1953 a b) := tc_sym (p17863 a b)
theorem p17894 : (c1878 a b) * TCGen.eval a b TCGen.B = (c1954 a b) := tc_cong a b (p17893 a b) (p6082 a b) rfl
theorem p17895 : (c1954 a b) * TCGen.eval a b TCGen.b = (c1878 a b) := tc_inv a b (p17894 a b)
theorem p17896 : (c4430 a b) = (c5050 a b) := tc_sym (p17866 a b)
theorem p17897 : (c4431 a b) = (c5051 a b) := tc_col a b (p17896 a b) (p15126 a b) (p17206 a b)
theorem p17898 : (c5051 a b) = (c4431 a b) := tc_sym (p17897 a b)
theorem p17899 : (c463 a b) = (c5052 a b) := tc_sym (p17869 a b)
theorem p17900 : (c463 a b) * TCGen.eval a b TCGen.a = (c3905 a b) := tc_cong a b (p17899 a b) (p17730 a b) rfl
theorem p17901 : (c3905 a b) * TCGen.eval a b TCGen.A = (c463 a b) := tc_inv a b (p17900 a b)
theorem p17902 : (c463 a b) = (c5052 a b) := tc_sym (p17869 a b)
theorem p17903 : (c3231 a b) = (c5053 a b) := tc_col a b (p17902 a b) (p10519 a b) (p17212 a b)
theorem p17904 : (c5053 a b) = (c3231 a b) := tc_sym (p17903 a b)
theorem p17905 : (c4630 a b) = (c5116 a b) := tc_sym (p17882 a b)
theorem p17906 : (c4630 a b) * TCGen.eval a b TCGen.a = (c5117 a b) := tc_cong a b (p17905 a b) (p17465 a b) rfl
theorem p17907 : (c5117 a b) * TCGen.eval a b TCGen.A = (c4630 a b) := tc_inv a b (p17906 a b)
theorem p17908 : (c4630 a b) = (c5116 a b) := tc_sym (p17882 a b)
theorem p17909 : (c4630 a b) * TCGen.eval a b TCGen.b = (c1191 a b) := tc_cong a b (p17908 a b) (p17464 a b) rfl
theorem p17910 : (c1191 a b) * TCGen.eval a b TCGen.B = (c4630 a b) := tc_inv a b (p17909 a b)
theorem p17911 : (c1881 a b) = (c4026 a b) := tc_sym (p17885 a b)
theorem p17912 : (c4412 a b) = (c4025 a b) := tc_col a b (p17911 a b) (p15419 a b) (p13340 a b)
theorem p17913 : (c4025 a b) = (c4412 a b) := tc_sym (p17912 a b)
theorem p17914 : (c4412 a b) = (c4025 a b) := tc_sym (p17913 a b)
theorem p17915 : (c1813 a b) = (c1877 a b) := tc_sym (p17892 a b)
theorem p17916 : (c1813 a b) * TCGen.eval a b TCGen.a = (c1878 a b) := tc_cong a b (p17915 a b) (p5813 a b) rfl
theorem p17917 : (c1878 a b) * TCGen.eval a b TCGen.A = (c1813 a b) := tc_inv a b (p17916 a b)
theorem p17918 : (c1813 a b) = (c1877 a b) := tc_sym (p17892 a b)
theorem p17919 : (c1814 a b) = (c1876 a b) := tc_col a b (p17918 a b) (p5607 a b) (p5812 a b)
theorem p17920 : (c1876 a b) = (c1814 a b) := tc_sym (p17919 a b)
theorem p17921 : (c4431 a b) = (c5051 a b) := tc_sym (p17898 a b)
theorem p17922 : (c4432 a b) = (c4721 a b) := tc_col a b (p17921 a b) (p15128 a b) (p17208 a b)
theorem p17923 : (c4721 a b) = (c4432 a b) := tc_sym (p17922 a b)
theorem p17924 : (c3231 a b) = (c5053 a b) := tc_sym (p17904 a b)
theorem p17925 : (c3231 a b) * TCGen.eval a b TCGen.A = (c5054 a b) := tc_cong a b (p17924 a b) (p17214 a b) rfl
theorem p17927 : (c4025 a b) = (c4412 a b) := tc_sym (p17914 a b)
theorem p17928 : (c4025 a b) * TCGen.eval a b TCGen.a = (c1881 a b) := tc_cong a b (p17927 a b) (p15420 a b) rfl
theorem p17929 : (c1881 a b) * TCGen.eval a b TCGen.A = (c4025 a b) := tc_inv a b (p17928 a b)
theorem p17930 : (c4025 a b) = (c4412 a b) := tc_sym (p17914 a b)
theorem p17931 : (c4025 a b) * TCGen.eval a b TCGen.A = (c1797 a b) := tc_cong a b (p17930 a b) (p15075 a b) rfl
theorem p17932 : (c1797 a b) * TCGen.eval a b TCGen.a = (c4025 a b) := tc_inv a b (p17931 a b)
theorem p17933 : (c4025 a b) = (c4412 a b) := tc_sym (p17914 a b)
theorem p17934 : (c4024 a b) = (c4514 a b) := tc_col a b (p17933 a b) (p13338 a b) (p15361 a b)
theorem p17935 : (c4514 a b) = (c4024 a b) := tc_sym (p17934 a b)
theorem p17936 : (c4025 a b) = (c4412 a b) := tc_sym (p17914 a b)
theorem p17937 : (c4025 a b) * TCGen.eval a b TCGen.B = (c4388 a b) := tc_cong a b (p17936 a b) (p15089 a b) rfl
theorem p17938 : (c4388 a b) * TCGen.eval a b TCGen.b = (c4025 a b) := tc_inv a b (p17937 a b)
theorem p17939 : (c1814 a b) = (c1876 a b) := tc_sym (p17920 a b)
theorem p17940 : (c2800 a b) = (c1875 a b) := tc_col a b (p17939 a b) (p9244 a b) (p5810 a b)
theorem p17941 : (c1875 a b) = (c2800 a b) := tc_sym (p17940 a b)
theorem p17942 : (c2800 a b) = (c1875 a b) := tc_sym (p17941 a b)
theorem p17943 : (c4432 a b) = (c4721 a b) := tc_sym (p17923 a b)
theorem p17944 : (c4432 a b) * TCGen.eval a b TCGen.a = (c4039 a b) := tc_cong a b (p17943 a b) (p16245 a b) rfl
theorem p17945 : (c4039 a b) * TCGen.eval a b TCGen.A = (c4432 a b) := tc_inv a b (p17944 a b)
theorem p17946 : (c4024 a b) = (c4514 a b) := tc_sym (p17935 a b)
theorem p17947 : (c4024 a b) * TCGen.eval a b TCGen.a = (c4579 a b) := tc_cong a b (p17946 a b) (p15676 a b) rfl
theorem p17948 : (c4579 a b) * TCGen.eval a b TCGen.A = (c4024 a b) := tc_inv a b (p17947 a b)
theorem p17949 : (c1875 a b) = (c2800 a b) := tc_sym (p17942 a b)
theorem p17950 : (c1875 a b) * TCGen.eval a b TCGen.A = (c1814 a b) := tc_cong a b (p17949 a b) (p9245 a b) rfl
theorem p17951 : (c1814 a b) * TCGen.eval a b TCGen.a = (c1875 a b) := tc_inv a b (p17950 a b)
theorem p17952 : (c1875 a b) = (c2800 a b) := tc_sym (p17942 a b)
theorem p17953 : (c1875 a b) * TCGen.eval a b TCGen.b = (c2801 a b) := tc_cong a b (p17952 a b) (p9246 a b) rfl
theorem p17954 : (c2801 a b) * TCGen.eval a b TCGen.B = (c1875 a b) := tc_inv a b (p17953 a b)
theorem p17955 : (c1875 a b) = (c2800 a b) := tc_sym (p17942 a b)
theorem p17956 : (c1874 a b) = (c2807 a b) := tc_col a b (p17955 a b) (p5808 a b) (p9260 a b)
theorem p17957 : (c2807 a b) = (c1874 a b) := tc_sym (p17956 a b)
theorem p17958 : (c1874 a b) = (c2807 a b) := tc_sym (p17957 a b)
theorem p17959 : (c1874 a b) * TCGen.eval a b TCGen.B = (c2808 a b) := tc_cong a b (p17958 a b) (p9262 a b) rfl
theorem p17960 : (c2808 a b) * TCGen.eval a b TCGen.b = (c1874 a b) := tc_inv a b (p17959 a b)
theorem p17961 : (c2364 a b) * TCGen.eval a b TCGen.a = (c5134 a b) := rfl
theorem p17962 : (c5134 a b) * TCGen.eval a b TCGen.A = (c2364 a b) := tc_inv a b (p17961 a b)
theorem p17963 : (c5134 a b) * TCGen.eval a b TCGen.b = (c5135 a b) := rfl
theorem p17965 : (c5135 a b) * TCGen.eval a b TCGen.b = (c5136 a b) := rfl
theorem p17966 : (c5136 a b) * TCGen.eval a b TCGen.B = (c5135 a b) := tc_inv a b (p17965 a b)
theorem p17967 : (c5136 a b) * TCGen.eval a b TCGen.a = (c5137 a b) := rfl
theorem p17969 : (c5137 a b) * TCGen.eval a b TCGen.a = (c5138 a b) := rfl
theorem p17970 : (c5138 a b) * TCGen.eval a b TCGen.A = (c5137 a b) := tc_inv a b (p17969 a b)
theorem p17971 : (c5138 a b) * TCGen.eval a b TCGen.b = (c5061 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p17152 a b)) (p17426 a b)) (p3497 a b)) (p7557 a b)) (p7592 a b)) (p17961 a b)) (p17963 a b)) (p17965 a b)) (p17967 a b)) (p17969 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p294 a b)) (p2069 a b)) (p2071 a b)) (p8565 a b)) (p17235 a b)) rfl
theorem p17972 : (c5061 a b) * TCGen.eval a b TCGen.B = (c5138 a b) := tc_inv a b (p17971 a b)
theorem p17973 : (c5117 a b) * TCGen.eval a b TCGen.B = (c319 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p17152 a b)) (p17426 a b)) (p17910 a b)) (p16006 a b)) (p16005 a b)) (p17906 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p17152 a b)) (p17895 a b)) (p17917 a b)) (p5606 a b)) (p5605 a b)) (p5607 a b)) (p5609 a b)) (p8807 a b)) (p8808 a b)) rfl
theorem p17974 : (c5117 a b) = (c289 a b) := tc_col_i a b (p17973 a b) (p835 a b) rfl
theorem p17975 : (c289 a b) = (c5117 a b) := tc_sym (p17974 a b)
theorem p17976 : (c5117 a b) = (c289 a b) := tc_sym (p17975 a b)
theorem p17977 : (c289 a b) = (c5117 a b) := tc_sym (p17976 a b)
theorem p17978 : (c290 a b) = (c5118 a b) := tc_col a b (p17977 a b) (p768 a b) (p17467 a b)
theorem p17979 : (c5118 a b) = (c290 a b) := tc_sym (p17978 a b)
theorem p17980 : (c289 a b) = (c5117 a b) := tc_sym (p17976 a b)
theorem p17981 : (c389 a b) = (c4630 a b) := tc_col a b (p17980 a b) (p1005 a b) (p17907 a b)
theorem p17982 : (c4630 a b) = (c389 a b) := tc_sym (p17981 a b)
theorem p17983 : (c290 a b) = (c5118 a b) := tc_sym (p17979 a b)
theorem p17984 : (c2650 a b) = (c5119 a b) := tc_col a b (p17983 a b) (p8795 a b) (p17469 a b)
theorem p17985 : (c5119 a b) = (c2650 a b) := tc_sym (p17984 a b)
theorem p17986 : (c389 a b) = (c4630 a b) := tc_sym (p17982 a b)
theorem p17987 : (c2664 a b) = (c4629 a b) := tc_col a b (p17986 a b) (p8848 a b) (p16006 a b)
theorem p17988 : (c4629 a b) = (c2664 a b) := tc_sym (p17987 a b)
theorem p17989 : (c389 a b) = (c4630 a b) := tc_sym (p17982 a b)
theorem p17990 : (c388 a b) = (c1191 a b) := tc_col a b (p17989 a b) (p1003 a b) (p17909 a b)
theorem p17991 : (c1191 a b) = (c388 a b) := tc_sym (p17990 a b)
theorem p17992 : (c2650 a b) = (c5119 a b) := tc_sym (p17985 a b)
theorem p17993 : (c342 a b) = (c5120 a b) := tc_col a b (p17992 a b) (p8797 a b) (p17471 a b)
theorem p17994 : (c5120 a b) = (c342 a b) := tc_sym (p17993 a b)
theorem p17995 : (c2664 a b) = (c4629 a b) := tc_sym (p17988 a b)
theorem p17996 : (c2664 a b) * TCGen.eval a b TCGen.b = (c4628 a b) := tc_cong a b (p17995 a b) (p16004 a b) rfl
theorem p17997 : (c4628 a b) * TCGen.eval a b TCGen.B = (c2664 a b) := tc_inv a b (p17996 a b)
theorem p17998 : (c388 a b) = (c1191 a b) := tc_sym (p17991 a b)
theorem p17999 : (c387 a b) = (c118 a b) := tc_col a b (p17998 a b) (p1001 a b) (p17248 a b)
theorem p18000 : (c118 a b) = (c387 a b) := tc_sym (p17999 a b)
theorem p18001 : (c387 a b) = (c118 a b) := tc_sym (p18000 a b)
theorem p18002 : (c388 a b) = (c1191 a b) := tc_sym (p17991 a b)
theorem p18003 : (c388 a b) * TCGen.eval a b TCGen.A = (c1954 a b) := tc_cong a b (p18002 a b) (p17427 a b) rfl
theorem p18004 : (c1954 a b) * TCGen.eval a b TCGen.a = (c388 a b) := tc_inv a b (p18003 a b)
theorem p18005 : (c388 a b) = (c1191 a b) := tc_sym (p17991 a b)
theorem p18006 : (c1087 a b) = (c1190 a b) := tc_col a b (p18005 a b) (p11305 a b) (p3497 a b)
theorem p18007 : (c1190 a b) = (c1087 a b) := tc_sym (p18006 a b)
theorem p18008 : (c342 a b) = (c5120 a b) := tc_sym (p17994 a b)
theorem p18009 : (c2688 a b) = (c3225 a b) := tc_col a b (p18008 a b) (p8911 a b) (p17821 a b)
theorem p18010 : (c3225 a b) = (c2688 a b) := tc_sym (p18009 a b)
theorem p18011 : (c118 a b) = (c387 a b) := tc_sym (p18001 a b)
theorem p18012 : (c118 a b) * TCGen.eval a b TCGen.A = (c388 a b) := tc_cong a b (p18011 a b) (p1000 a b) rfl
theorem p18013 : (c388 a b) * TCGen.eval a b TCGen.a = (c118 a b) := tc_inv a b (p18012 a b)
theorem p18014 : (c118 a b) = (c387 a b) := tc_sym (p18001 a b)
theorem p18015 : (c119 a b) = (c386 a b) := tc_col a b (p18014 a b) (p297 a b) (p999 a b)
theorem p18016 : (c386 a b) = (c119 a b) := tc_sym (p18015 a b)
theorem p18017 : (c1087 a b) = (c1190 a b) := tc_sym (p18007 a b)
theorem p18018 : (c1087 a b) * TCGen.eval a b TCGen.a = (c1189 a b) := tc_cong a b (p18017 a b) (p3495 a b) rfl
theorem p18019 : (c1189 a b) * TCGen.eval a b TCGen.A = (c1087 a b) := tc_inv a b (p18018 a b)
theorem p18020 : (c1087 a b) = (c1190 a b) := tc_sym (p18007 a b)
theorem p18021 : (c1086 a b) = (c1757 a b) := tc_col a b (p18020 a b) (p3213 a b) (p17440 a b)
theorem p18022 : (c1757 a b) = (c1086 a b) := tc_sym (p18021 a b)
theorem p18023 : (c1087 a b) = (c1190 a b) := tc_sym (p18007 a b)
theorem p18024 : (c1088 a b) = (c2348 a b) := tc_col a b (p18023 a b) (p3214 a b) (p7557 a b)
theorem p18025 : (c2348 a b) = (c1088 a b) := tc_sym (p18024 a b)
theorem p18026 : (c2688 a b) = (c3225 a b) := tc_sym (p18010 a b)
theorem p18027 : (c2688 a b) * TCGen.eval a b TCGen.a = (c1829 a b) := tc_cong a b (p18026 a b) (p10506 a b) rfl
theorem p18028 : (c1829 a b) * TCGen.eval a b TCGen.A = (c2688 a b) := tc_inv a b (p18027 a b)
theorem p18029 : (c2688 a b) = (c3225 a b) := tc_sym (p18010 a b)
theorem p18030 : (c2818 a b) = (c5085 a b) := tc_col a b (p18029 a b) (p9286 a b) (p17823 a b)
theorem p18031 : (c5085 a b) = (c2818 a b) := tc_sym (p18030 a b)
theorem p18032 : (c2688 a b) = (c3225 a b) := tc_sym (p18010 a b)
theorem p18033 : (c3181 a b) = (c3226 a b) := tc_col a b (p18032 a b) (p10354 a b) (p10507 a b)
theorem p18034 : (c3226 a b) = (c3181 a b) := tc_sym (p18033 a b)
theorem p18035 : (c119 a b) = (c386 a b) := tc_sym (p18016 a b)
theorem p18036 : (c5095 a b) = (c385 a b) := tc_col a b (p18035 a b) (p17365 a b) (p997 a b)
theorem p18037 : (c385 a b) = (c5095 a b) := tc_sym (p18036 a b)
theorem p18038 : (c5095 a b) = (c385 a b) := tc_sym (p18037 a b)
theorem p18039 : (c1086 a b) = (c1757 a b) := tc_sym (p18022 a b)
theorem p18040 : (c1086 a b) * TCGen.eval a b TCGen.A = (c2021 a b) := tc_cong a b (p18039 a b) (p17442 a b) rfl
theorem p18041 : (c2021 a b) * TCGen.eval a b TCGen.a = (c1086 a b) := tc_inv a b (p18040 a b)
theorem p18042 : (c1086 a b) = (c1757 a b) := tc_sym (p18022 a b)
theorem p18043 : (c1085 a b) = (c944 a b) := tc_col a b (p18042 a b) (p3211 a b) (p5439 a b)
theorem p18044 : (c944 a b) = (c1085 a b) := tc_sym (p18043 a b)
theorem p18045 : (c1085 a b) = (c944 a b) := tc_sym (p18044 a b)
theorem p18046 : (c1086 a b) = (c1757 a b) := tc_sym (p18022 a b)
theorem p18047 : (c1086 a b) * TCGen.eval a b TCGen.B = (c1655 a b) := tc_cong a b (p18046 a b) (p5912 a b) rfl
theorem p18048 : (c1655 a b) * TCGen.eval a b TCGen.b = (c1086 a b) := tc_inv a b (p18047 a b)
theorem p18049 : (c1088 a b) = (c2348 a b) := tc_sym (p18025 a b)
theorem p18050 : (c2749 a b) = (c2364 a b) := tc_col a b (p18049 a b) (p9099 a b) (p7592 a b)
theorem p18051 : (c2364 a b) = (c2749 a b) := tc_sym (p18050 a b)
theorem p18052 : (c2749 a b) = (c2364 a b) := tc_sym (p18051 a b)
theorem p18053 : (c1088 a b) = (c2348 a b) := tc_sym (p18025 a b)
theorem p18054 : (c1089 a b) = (c2346 a b) := tc_col a b (p18053 a b) (p3216 a b) (p7555 a b)
theorem p18055 : (c2346 a b) = (c1089 a b) := tc_sym (p18054 a b)
theorem p18056 : (c2818 a b) = (c5085 a b) := tc_sym (p18031 a b)
theorem p18057 : (c2819 a b) = (c5084 a b) := tc_col a b (p18056 a b) (p9288 a b) (p17341 a b)
theorem p18058 : (c5084 a b) = (c2819 a b) := tc_sym (p18057 a b)
theorem p18059 : (c3181 a b) = (c3226 a b) := tc_sym (p18034 a b)
theorem p18060 : (c3181 a b) * TCGen.eval a b TCGen.a = (c468 a b) := tc_cong a b (p18059 a b) (p15641 a b) rfl
theorem p18061 : (c468 a b) * TCGen.eval a b TCGen.A = (c3181 a b) := tc_inv a b (p18060 a b)
theorem p18062 : (c3181 a b) = (c3226 a b) := tc_sym (p18034 a b)
theorem p18063 : (c3180 a b) = (c5132 a b) := tc_col a b (p18062 a b) (p10352 a b) (p17799 a b)
theorem p18064 : (c5132 a b) = (c3180 a b) := tc_sym (p18063 a b)
theorem p18065 : (c3181 a b) = (c3226 a b) := tc_sym (p18034 a b)
theorem p18066 : (c3181 a b) * TCGen.eval a b TCGen.B = (c3876 a b) := tc_cong a b (p18065 a b) (p15644 a b) rfl
theorem p18067 : (c3876 a b) * TCGen.eval a b TCGen.b = (c3181 a b) := tc_inv a b (p18066 a b)
theorem p18068 : (c385 a b) = (c5095 a b) := tc_sym (p18038 a b)
theorem p18069 : (c385 a b) * TCGen.eval a b TCGen.a = (c119 a b) := tc_cong a b (p18068 a b) (p17364 a b) rfl
theorem p18070 : (c119 a b) * TCGen.eval a b TCGen.A = (c385 a b) := tc_inv a b (p18069 a b)
theorem p18071 : (c385 a b) = (c5095 a b) := tc_sym (p18038 a b)
theorem p18072 : (c384 a b) = (c5094 a b) := tc_col a b (p18071 a b) (p995 a b) (p17363 a b)
theorem p18073 : (c5094 a b) = (c384 a b) := tc_sym (p18072 a b)
theorem p18074 : (c944 a b) = (c1085 a b) := tc_sym (p18045 a b)
theorem p18075 : (c1728 a b) = (c1084 a b) := tc_col a b (p18074 a b) (p5372 a b) (p3209 a b)
theorem p18076 : (c1084 a b) = (c1728 a b) := tc_sym (p18075 a b)
theorem p18077 : (c1728 a b) = (c1084 a b) := tc_sym (p18076 a b)
theorem p18078 : (c944 a b) = (c1085 a b) := tc_sym (p18045 a b)
theorem p18079 : (c944 a b) * TCGen.eval a b TCGen.B = (c1086 a b) := tc_cong a b (p18078 a b) (p3210 a b) rfl
theorem p18080 : (c1086 a b) * TCGen.eval a b TCGen.b = (c944 a b) := tc_inv a b (p18079 a b)
theorem p18081 : (c2364 a b) = (c2749 a b) := tc_sym (p18052 a b)
theorem p18082 : (c2364 a b) * TCGen.eval a b TCGen.A = (c1088 a b) := tc_cong a b (p18081 a b) (p9100 a b) rfl
theorem p18083 : (c1088 a b) * TCGen.eval a b TCGen.a = (c2364 a b) := tc_inv a b (p18082 a b)
theorem p18084 : (c1089 a b) = (c2346 a b) := tc_sym (p18055 a b)
theorem p18085 : (c2662 a b) = (c2347 a b) := tc_col a b (p18084 a b) (p8837 a b) (p7552 a b)
theorem p18086 : (c2347 a b) = (c2662 a b) := tc_sym (p18085 a b)
theorem p18087 : (c2662 a b) = (c2347 a b) := tc_sym (p18086 a b)
theorem p18088 : (c1089 a b) = (c2346 a b) := tc_sym (p18055 a b)
theorem p18089 : (c2745 a b) = (c2326 a b) := tc_col a b (p18088 a b) (p11302 a b) (p7551 a b)
theorem p18090 : (c2326 a b) = (c2745 a b) := tc_sym (p18089 a b)
theorem p18091 : (c2745 a b) = (c2326 a b) := tc_sym (p18090 a b)
theorem p18092 : (c2819 a b) = (c5084 a b) := tc_sym (p18058 a b)
theorem p18093 : (c2819 a b) * TCGen.eval a b TCGen.A = (c5083 a b) := tc_cong a b (p18092 a b) (p17339 a b) rfl
theorem p18094 : (c5083 a b) * TCGen.eval a b TCGen.a = (c2819 a b) := tc_inv a b (p18093 a b)
theorem p18095 : (c3180 a b) = (c5132 a b) := tc_sym (p18064 a b)
theorem p18096 : (c3179 a b) = (c5131 a b) := tc_col a b (p18095 a b) (p10350 a b) (p17504 a b)
theorem p18097 : (c5131 a b) = (c3179 a b) := tc_sym (p18096 a b)
theorem p18098 : (c384 a b) = (c5094 a b) := tc_sym (p18073 a b)
theorem p18099 : (c4643 a b) = (c5093 a b) := tc_col a b (p18098 a b) (p16046 a b) (p17361 a b)
theorem p18100 : (c5093 a b) = (c4643 a b) := tc_sym (p18099 a b)
theorem p18101 : (c1084 a b) = (c1728 a b) := tc_sym (p18077 a b)
theorem p18102 : (c1084 a b) * TCGen.eval a b TCGen.A = (c944 a b) := tc_cong a b (p18101 a b) (p5373 a b) rfl
theorem p18103 : (c944 a b) * TCGen.eval a b TCGen.a = (c1084 a b) := tc_inv a b (p18102 a b)
theorem p18104 : (c1084 a b) = (c1728 a b) := tc_sym (p18077 a b)
theorem p18105 : (c1084 a b) * TCGen.eval a b TCGen.b = (c1729 a b) := tc_cong a b (p18104 a b) (p5374 a b) rfl
theorem p18107 : (c2347 a b) = (c2662 a b) := tc_sym (p18087 a b)
theorem p18108 : (c2347 a b) * TCGen.eval a b TCGen.a = (c1089 a b) := tc_cong a b (p18107 a b) (p8838 a b) rfl
theorem p18109 : (c1089 a b) * TCGen.eval a b TCGen.A = (c2347 a b) := tc_inv a b (p18108 a b)
theorem p18110 : (c2347 a b) = (c2662 a b) := tc_sym (p18087 a b)
theorem p18111 : (c2347 a b) * TCGen.eval a b TCGen.A = (c2767 a b) := tc_cong a b (p18110 a b) (p9150 a b) rfl
theorem p18112 : (c2767 a b) * TCGen.eval a b TCGen.a = (c2347 a b) := tc_inv a b (p18111 a b)
theorem p18113 : (c2347 a b) = (c2662 a b) := tc_sym (p18087 a b)
theorem p18114 : (c2347 a b) * TCGen.eval a b TCGen.B = (c3472 a b) := tc_cong a b (p18113 a b) (p11198 a b) rfl
theorem p18115 : (c3472 a b) * TCGen.eval a b TCGen.b = (c2347 a b) := tc_inv a b (p18114 a b)
theorem p18116 : (c2326 a b) = (c2745 a b) := tc_sym (p18091 a b)
theorem p18117 : (c2326 a b) * TCGen.eval a b TCGen.b = (c973 a b) := tc_cong a b (p18116 a b) (p9090 a b) rfl
theorem p18118 : (c973 a b) * TCGen.eval a b TCGen.B = (c2326 a b) := tc_inv a b (p18117 a b)
theorem p18119 : (c2326 a b) = (c2745 a b) := tc_sym (p18091 a b)
theorem p18120 : (c2326 a b) * TCGen.eval a b TCGen.B = (c1089 a b) := tc_cong a b (p18119 a b) (p11301 a b) rfl
theorem p18121 : (c1089 a b) * TCGen.eval a b TCGen.b = (c2326 a b) := tc_inv a b (p18120 a b)
theorem p18122 : (c3179 a b) = (c5131 a b) := tc_sym (p18097 a b)
theorem p18123 : (c3179 a b) * TCGen.eval a b TCGen.A = (c5130 a b) := tc_cong a b (p18122 a b) (p17502 a b) rfl
theorem p18125 : (c4643 a b) = (c5093 a b) := tc_sym (p18100 a b)
theorem p18126 : (c4643 a b) * TCGen.eval a b TCGen.B = (c5092 a b) := tc_cong a b (p18125 a b) (p17359 a b) rfl
theorem p18128 : (c5134 a b) * TCGen.eval a b TCGen.B = (c5139 a b) := rfl
theorem p18130 : (c5139 a b) * TCGen.eval a b TCGen.B = (c5140 a b) := rfl
theorem p18132 : (c5140 a b) * TCGen.eval a b TCGen.a = (c5141 a b) := rfl
theorem p18134 : (c5141 a b) * TCGen.eval a b TCGen.a = (c5142 a b) := rfl
theorem p18136 : (c5142 a b) * TCGen.eval a b TCGen.B = (c711 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p17152 a b)) (p18004 a b)) (p1002 a b)) (p8851 a b)) (p18083 a b)) (p17961 a b)) (p18128 a b)) (p18130 a b)) (p18132 a b)) (p18134 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p17817 a b)) (p17792 a b)) (p2071 a b)) (p8565 a b)) (p2115 a b)) rfl
theorem p18138 : (c2082 a b) * TCGen.eval a b TCGen.a = (c5143 a b) := rfl
theorem p18140 : (c5143 a b) * TCGen.eval a b TCGen.B = (c5144 a b) := rfl
theorem p18141 : (c5144 a b) * TCGen.eval a b TCGen.b = (c5143 a b) := tc_inv a b (p18140 a b)
theorem p18142 : (c5144 a b) * TCGen.eval a b TCGen.a = (c5145 a b) := rfl
theorem p18143 : (c5145 a b) * TCGen.eval a b TCGen.A = (c5144 a b) := tc_inv a b (p18142 a b)
theorem p18144 : (c5145 a b) * TCGen.eval a b TCGen.b = (c5146 a b) := rfl
theorem p18145 : (c5146 a b) * TCGen.eval a b TCGen.B = (c5145 a b) := tc_inv a b (p18144 a b)
theorem p18146 : (c5146 a b) * TCGen.eval a b TCGen.a = (c5147 a b) := rfl
theorem p18147 : (c5147 a b) * TCGen.eval a b TCGen.A = (c5146 a b) := tc_inv a b (p18146 a b)
theorem p18148 : (c5147 a b) * TCGen.eval a b TCGen.B = (c501 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p17152 a b)) (p17895 a b)) (p17887 a b)) (p2718 a b)) (p3273 a b)) (p6562 a b)) (p18138 a b)) (p18140 a b)) (p18142 a b)) (p18144 a b)) (p18146 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p17817 a b)) (p1270 a b)) (p1272 a b)) (p1408 a b)) rfl
theorem p18149 : (c501 a b) * TCGen.eval a b TCGen.b = (c5147 a b) := tc_inv a b (p18148 a b)
theorem p18150 : (c2801 a b) * TCGen.eval a b TCGen.A = (c5148 a b) := rfl
theorem p18152 : (c5148 a b) * TCGen.eval a b TCGen.b = (c5149 a b) := rfl
theorem p18153 : (c5149 a b) * TCGen.eval a b TCGen.B = (c5148 a b) := tc_inv a b (p18152 a b)
theorem p18154 : (c5149 a b) * TCGen.eval a b TCGen.a = (c5150 a b) := rfl
theorem p18155 : (c5150 a b) * TCGen.eval a b TCGen.A = (c5149 a b) := tc_inv a b (p18154 a b)
theorem p18156 : (c5150 a b) * TCGen.eval a b TCGen.b = (c835 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p17152 a b)) (p17895 a b)) (p17917 a b)) (p5607 a b)) (p17951 a b)) (p17953 a b)) (p18150 a b)) (p18152 a b)) (p18154 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c117 a b)) (p294 a b)) (p1824 a b)) (p1978 a b)) (p6826 a b)) (p2456 a b)) (p2458 a b)) rfl
theorem p18157 : (c835 a b) * TCGen.eval a b TCGen.B = (c5150 a b) := tc_inv a b (p18156 a b)
theorem p18158 : (c1625 a b) * TCGen.eval a b TCGen.a = (c119 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b, TCGen.a, TCGen.b] [TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c118 a b)) (p296 a b)) (p17817 a b)) (p17789 a b)) (p5250 a b)) (p5030 a b)) (p5032 a b)) (path_step a b (path_nil a b (c118 a b)) (p297 a b)) rfl
theorem p18159 : (c1625 a b) = (c385 a b) := tc_col_i a b (p18158 a b) (p18070 a b) rfl
theorem p18160 : (c385 a b) = (c1625 a b) := tc_sym (p18159 a b)
theorem p18161 : (c1625 a b) = (c385 a b) := tc_sym (p18160 a b)
theorem p18162 : (c385 a b) = (c1625 a b) := tc_sym (p18161 a b)
theorem p18163 : (c385 a b) * TCGen.eval a b TCGen.A = (c1626 a b) := tc_cong a b (p18162 a b) (p5034 a b) rfl
theorem p18164 : (c1626 a b) * TCGen.eval a b TCGen.a = (c385 a b) := tc_inv a b (p18163 a b)
theorem p18165 : (c385 a b) = (c1625 a b) := tc_sym (p18161 a b)
theorem p18166 : (c385 a b) * TCGen.eval a b TCGen.B = (c1624 a b) := tc_cong a b (p18165 a b) (p5033 a b) rfl
theorem p18167 : (c1624 a b) * TCGen.eval a b TCGen.b = (c385 a b) := tc_inv a b (p18166 a b)
theorem p18168 : (c3077 a b) * TCGen.eval a b TCGen.a = (c5151 a b) := rfl
theorem p18169 : (c5151 a b) * TCGen.eval a b TCGen.A = (c3077 a b) := tc_inv a b (p18168 a b)
theorem p18170 : (c5151 a b) * TCGen.eval a b TCGen.a = (c1627 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c118 a b)) (p296 a b)) (p17152 a b)) (p17895 a b)) (p17887 a b)) (p13078 a b)) (p13080 a b)) (p18168 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c118 a b)) (p297 a b)) (p18070 a b)) (p18163 a b)) (p5036 a b)) rfl
theorem p18171 : (c1627 a b) * TCGen.eval a b TCGen.A = (c5151 a b) := tc_inv a b (p18170 a b)
theorem p18172 : (c2544 a b) * TCGen.eval a b TCGen.a = (c850 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c118 a b)) (p296 a b)) (p17152 a b)) (p17853 a b)) (p15456 a b)) (p15396 a b)) (p15457 a b)) (p15461 a b)) (p8351 a b)) (p8349 a b)) (path_step a b (path_step a b (path_nil a b (c118 a b)) (p17878 a b)) (p17871 a b)) rfl
theorem p18173 : (c2544 a b) = (c3905 a b) := tc_col_i a b (p18172 a b) (p17727 a b) rfl
theorem p18174 : (c3905 a b) = (c2544 a b) := tc_sym (p18173 a b)
theorem p18175 : (c2544 a b) = (c3905 a b) := tc_sym (p18174 a b)
theorem p18176 : (c2544 a b) * TCGen.eval a b TCGen.a = (c850 a b) := tc_cong a b (p18175 a b) (p17726 a b) rfl
theorem p18177 : (c850 a b) * TCGen.eval a b TCGen.A = (c2544 a b) := tc_inv a b (p18176 a b)
theorem p18178 : (c2544 a b) = (c3905 a b) := tc_sym (p18174 a b)
theorem p18179 : (c2543 a b) = (c463 a b) := tc_col a b (p18178 a b) (p8347 a b) (p17901 a b)
theorem p18180 : (c463 a b) = (c2543 a b) := tc_sym (p18179 a b)
theorem p18181 : (c2543 a b) = (c463 a b) := tc_sym (p18180 a b)
theorem p18182 : (c2544 a b) = (c3905 a b) := tc_sym (p18174 a b)
theorem p18183 : (c2545 a b) = (c3904 a b) := tc_col a b (p18182 a b) (p8348 a b) (p12886 a b)
theorem p18184 : (c3904 a b) = (c2545 a b) := tc_sym (p18183 a b)
theorem p18185 : (c463 a b) = (c2543 a b) := tc_sym (p18181 a b)
theorem p18186 : (c463 a b) * TCGen.eval a b TCGen.a = (c2544 a b) := tc_cong a b (p18185 a b) (p8346 a b) rfl
theorem p18187 : (c2544 a b) * TCGen.eval a b TCGen.A = (c463 a b) := tc_inv a b (p18186 a b)
theorem p18188 : (c463 a b) = (c2543 a b) := tc_sym (p18181 a b)
theorem p18189 : (c3231 a b) = (c2542 a b) := tc_col a b (p18188 a b) (p10519 a b) (p8345 a b)
theorem p18190 : (c2542 a b) = (c3231 a b) := tc_sym (p18189 a b)
theorem p18191 : (c3231 a b) = (c2542 a b) := tc_sym (p18190 a b)
theorem p18192 : (c2545 a b) = (c3904 a b) := tc_sym (p18184 a b)
theorem p18193 : (c2545 a b) * TCGen.eval a b TCGen.a = (c3246 a b) := tc_cong a b (p18192 a b) (p12884 a b) rfl
theorem p18194 : (c3246 a b) * TCGen.eval a b TCGen.A = (c2545 a b) := tc_inv a b (p18193 a b)
theorem p18195 : (c2542 a b) = (c3231 a b) := tc_sym (p18191 a b)
theorem p18196 : (c2542 a b) * TCGen.eval a b TCGen.A = (c5054 a b) := tc_cong a b (p18195 a b) (p17925 a b) rfl
theorem p18198 : (c2542 a b) = (c3231 a b) := tc_sym (p18191 a b)
theorem p18199 : (c2542 a b) * TCGen.eval a b TCGen.b = (c3232 a b) := tc_cong a b (p18198 a b) (p10521 a b) rfl
theorem p18201 : (c2542 a b) = (c3231 a b) := tc_sym (p18191 a b)
theorem p18202 : (c2542 a b) * TCGen.eval a b TCGen.B = (c463 a b) := tc_cong a b (p18201 a b) (p10520 a b) rfl
theorem p18203 : (c463 a b) * TCGen.eval a b TCGen.b = (c2542 a b) := tc_inv a b (p18202 a b)
theorem p18204 : (c897 a b) * TCGen.eval a b TCGen.b = (c118 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c118 a b)) (p296 a b)) (p17817 a b)) (p17792 a b)) (p2073 a b)) (p9991 a b)) (p13428 a b)) (p2133 a b)) (p2135 a b)) (p13431 a b)) (p2609 a b)) (p2611 a b)) (path_nil a b (c118 a b)) rfl
theorem p18205 : (c897 a b) = (c119 a b) := tc_col_i a b (p18204 a b) (p297 a b) rfl
theorem p18206 : (c119 a b) = (c897 a b) := tc_sym (p18205 a b)
theorem p18207 : (c897 a b) = (c119 a b) := tc_sym (p18206 a b)
theorem p18208 : (c119 a b) = (c897 a b) := tc_sym (p18207 a b)
theorem p18209 : (c385 a b) = (c898 a b) := tc_col a b (p18208 a b) (p18070 a b) (p2613 a b)
theorem p18210 : (c898 a b) = (c385 a b) := tc_sym (p18209 a b)
theorem p18211 : (c119 a b) = (c897 a b) := tc_sym (p18207 a b)
theorem p18212 : (c852 a b) = (c896 a b) := tc_col a b (p18211 a b) (p17395 a b) (p2612 a b)
theorem p18213 : (c896 a b) = (c852 a b) := tc_sym (p18212 a b)
theorem p18214 : (c385 a b) = (c898 a b) := tc_sym (p18210 a b)
theorem p18215 : (c1624 a b) = (c899 a b) := tc_col a b (p18214 a b) (p18166 a b) (p2615 a b)
theorem p18216 : (c899 a b) = (c1624 a b) := tc_sym (p18215 a b)
theorem p18217 : (c1624 a b) = (c899 a b) := tc_sym (p18216 a b)
theorem p18218 : (c852 a b) = (c896 a b) := tc_sym (p18213 a b)
theorem p18219 : (c853 a b) = (c895 a b) := tc_col a b (p18218 a b) (p2498 a b) (p2610 a b)
theorem p18220 : (c895 a b) = (c853 a b) := tc_sym (p18219 a b)
theorem p18221 : (c899 a b) = (c1624 a b) := tc_sym (p18217 a b)
theorem p18222 : (c899 a b) * TCGen.eval a b TCGen.A = (c1623 a b) := tc_cong a b (p18221 a b) (p5031 a b) rfl
theorem p18223 : (c1623 a b) * TCGen.eval a b TCGen.a = (c899 a b) := tc_inv a b (p18222 a b)
theorem p18224 : (c899 a b) = (c1624 a b) := tc_sym (p18217 a b)
theorem p18225 : (c899 a b) * TCGen.eval a b TCGen.b = (c385 a b) := tc_cong a b (p18224 a b) (p18167 a b) rfl
theorem p18226 : (c385 a b) * TCGen.eval a b TCGen.B = (c899 a b) := tc_inv a b (p18225 a b)
theorem p18227 : (c853 a b) = (c895 a b) := tc_sym (p18220 a b)
theorem p18228 : (c853 a b) * TCGen.eval a b TCGen.A = (c3039 a b) := tc_cong a b (p18227 a b) (p9970 a b) rfl
theorem p18230 : (c853 a b) = (c895 a b) := tc_sym (p18220 a b)
theorem p18231 : (c853 a b) * TCGen.eval a b TCGen.b = (c894 a b) := tc_cong a b (p18230 a b) (p2608 a b) rfl
theorem p18233 : (c853 a b) = (c895 a b) := tc_sym (p18220 a b)
theorem p18234 : (c854 a b) = (c720 a b) := tc_col a b (p18233 a b) (p2500 a b) (p13432 a b)
theorem p18235 : (c720 a b) = (c854 a b) := tc_sym (p18234 a b)
theorem p18236 : (c854 a b) = (c720 a b) := tc_sym (p18235 a b)
theorem p18237 : (c720 a b) = (c854 a b) := tc_sym (p18236 a b)
theorem p18238 : (c720 a b) * TCGen.eval a b TCGen.a = (c855 a b) := tc_cong a b (p18237 a b) (p2502 a b) rfl
theorem p18239 : (c855 a b) * TCGen.eval a b TCGen.A = (c720 a b) := tc_inv a b (p18238 a b)
theorem p18240 : (c720 a b) = (c854 a b) := tc_sym (p18236 a b)
theorem p18241 : (c721 a b) = (c651 a b) := tc_col a b (p18240 a b) (p2137 a b) (p7867 a b)
theorem p18242 : (c651 a b) = (c721 a b) := tc_sym (p18241 a b)
theorem p18243 : (c721 a b) = (c651 a b) := tc_sym (p18242 a b)
theorem p18244 : (c720 a b) = (c854 a b) := tc_sym (p18236 a b)
theorem p18245 : (c720 a b) * TCGen.eval a b TCGen.b = (c853 a b) := tc_cong a b (p18244 a b) (p2501 a b) rfl
theorem p18246 : (c853 a b) * TCGen.eval a b TCGen.B = (c720 a b) := tc_inv a b (p18245 a b)
theorem p18247 : (c720 a b) = (c854 a b) := tc_sym (p18236 a b)
theorem p18248 : (c719 a b) = (c2310 a b) := tc_col a b (p18247 a b) (p2136 a b) (p7317 a b)
theorem p18249 : (c2310 a b) = (c719 a b) := tc_sym (p18248 a b)
theorem p18250 : (c651 a b) = (c721 a b) := tc_sym (p18243 a b)
theorem p18251 : (c651 a b) * TCGen.eval a b TCGen.a = (c720 a b) := tc_cong a b (p18250 a b) (p2138 a b) rfl
theorem p18252 : (c720 a b) * TCGen.eval a b TCGen.A = (c651 a b) := tc_inv a b (p18251 a b)
theorem p18253 : (c651 a b) = (c721 a b) := tc_sym (p18243 a b)
theorem p18254 : (c650 a b) = (c722 a b) := tc_col a b (p18253 a b) (p1947 a b) (p2139 a b)
theorem p18255 : (c722 a b) = (c650 a b) := tc_sym (p18254 a b)
theorem p18256 : (c719 a b) = (c2310 a b) := tc_sym (p18249 a b)
theorem p18257 : (c2639 a b) = (c2309 a b) := tc_col a b (p18256 a b) (p8683 a b) (p7315 a b)
theorem p18258 : (c2309 a b) = (c2639 a b) := tc_sym (p18257 a b)
theorem p18259 : (c2639 a b) = (c2309 a b) := tc_sym (p18258 a b)
theorem p18260 : (c719 a b) = (c2310 a b) := tc_sym (p18249 a b)
theorem p18261 : (c718 a b) = (c2452 a b) := tc_col a b (p18260 a b) (p2134 a b) (p8067 a b)
theorem p18262 : (c2452 a b) = (c718 a b) := tc_sym (p18261 a b)
theorem p18263 : (c650 a b) = (c722 a b) := tc_sym (p18255 a b)
theorem p18264 : (c650 a b) * TCGen.eval a b TCGen.a = (c723 a b) := tc_cong a b (p18263 a b) (p2141 a b) rfl
theorem p18266 : (c2309 a b) = (c2639 a b) := tc_sym (p18259 a b)
theorem p18267 : (c2309 a b) * TCGen.eval a b TCGen.A = (c719 a b) := tc_cong a b (p18266 a b) (p8684 a b) rfl
theorem p18268 : (c719 a b) * TCGen.eval a b TCGen.a = (c2309 a b) := tc_inv a b (p18267 a b)
theorem p18269 : (c2309 a b) = (c2639 a b) := tc_sym (p18259 a b)
theorem p18270 : (c2309 a b) * TCGen.eval a b TCGen.b = (c2640 a b) := tc_cong a b (p18269 a b) (p8685 a b) rfl
theorem p18271 : (c2640 a b) * TCGen.eval a b TCGen.B = (c2309 a b) := tc_inv a b (p18270 a b)
theorem p18272 : (c718 a b) = (c2452 a b) := tc_sym (p18262 a b)
theorem p18273 : (c2624 a b) = (c2453 a b) := tc_col a b (p18272 a b) (p8639 a b) (p8064 a b)
theorem p18274 : (c2453 a b) = (c2624 a b) := tc_sym (p18273 a b)
theorem p18275 : (c2624 a b) = (c2453 a b) := tc_sym (p18274 a b)
theorem p18276 : (c718 a b) = (c2452 a b) := tc_sym (p18262 a b)
theorem p18277 : (c3049 a b) = (c2439 a b) := tc_col a b (p18276 a b) (p13429 a b) (p8063 a b)
theorem p18278 : (c2439 a b) = (c3049 a b) := tc_sym (p18277 a b)
theorem p18279 : (c3049 a b) = (c2439 a b) := tc_sym (p18278 a b)
theorem p18280 : (c2453 a b) = (c2624 a b) := tc_sym (p18275 a b)
theorem p18281 : (c2453 a b) * TCGen.eval a b TCGen.a = (c718 a b) := tc_cong a b (p18280 a b) (p8640 a b) rfl
theorem p18282 : (c718 a b) * TCGen.eval a b TCGen.A = (c2453 a b) := tc_inv a b (p18281 a b)
theorem p18283 : (c2453 a b) = (c2624 a b) := tc_sym (p18275 a b)
theorem p18284 : (c2453 a b) * TCGen.eval a b TCGen.A = (c3071 a b) := tc_cong a b (p18283 a b) (p10051 a b) rfl
theorem p18285 : (c3071 a b) * TCGen.eval a b TCGen.a = (c2453 a b) := tc_inv a b (p18284 a b)
theorem p18286 : (c2453 a b) = (c2624 a b) := tc_sym (p18275 a b)
theorem p18287 : (c2453 a b) * TCGen.eval a b TCGen.b = (c4051 a b) := tc_cong a b (p18286 a b) (p13406 a b) rfl
theorem p18288 : (c4051 a b) * TCGen.eval a b TCGen.B = (c2453 a b) := tc_inv a b (p18287 a b)
theorem p18289 : (c2453 a b) = (c2624 a b) := tc_sym (p18275 a b)
theorem p18290 : (c2453 a b) * TCGen.eval a b TCGen.B = (c3091 a b) := tc_cong a b (p18289 a b) (p10107 a b) rfl
theorem p18291 : (c3091 a b) * TCGen.eval a b TCGen.b = (c2453 a b) := tc_inv a b (p18290 a b)
theorem p18292 : (c2439 a b) = (c3049 a b) := tc_sym (p18279 a b)
theorem p18293 : (c2439 a b) * TCGen.eval a b TCGen.b = (c718 a b) := tc_cong a b (p18292 a b) (p13428 a b) rfl
theorem p18294 : (c718 a b) * TCGen.eval a b TCGen.B = (c2439 a b) := tc_inv a b (p18293 a b)
theorem p18295 : (c2439 a b) = (c3049 a b) := tc_sym (p18279 a b)
theorem p18296 : (c2439 a b) * TCGen.eval a b TCGen.B = (c693 a b) := tc_cong a b (p18295 a b) (p9992 a b) rfl
theorem p18297 : (c693 a b) * TCGen.eval a b TCGen.b = (c2439 a b) := tc_inv a b (p18296 a b)
theorem p18301 : (c1084 a b) * TCGen.eval a b TCGen.a = (c5153 a b) := rfl
theorem p18302 : (c5153 a b) * TCGen.eval a b TCGen.A = (c1084 a b) := tc_inv a b (p18301 a b)
theorem p18303 : (c5153 a b) * TCGen.eval a b TCGen.a = (c5154 a b) := rfl
theorem p18304 : (c5154 a b) * TCGen.eval a b TCGen.A = (c5153 a b) := tc_inv a b (p18303 a b)
theorem p18305 : (c5154 a b) * TCGen.eval a b TCGen.b = (c5155 a b) := rfl
theorem p18306 : (c5155 a b) * TCGen.eval a b TCGen.B = (c5154 a b) := tc_inv a b (p18305 a b)
theorem p18307 : (c5155 a b) * TCGen.eval a b TCGen.a = (c1626 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c118 a b)) (p296 a b)) (p17152 a b)) (p18004 a b)) (p11305 a b)) (p18018 a b)) (p7048 a b)) (p18041 a b)) (p18080 a b)) (p18103 a b)) (p18301 a b)) (p18303 a b)) (p18305 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c118 a b)) (p297 a b)) (p18070 a b)) (p18163 a b)) rfl
theorem p18308 : (c1626 a b) * TCGen.eval a b TCGen.A = (c5155 a b) := tc_inv a b (p18307 a b)
theorem p18309 : (c2911 a b) * TCGen.eval a b TCGen.a = (c850 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c118 a b)) (p296 a b)) (p17152 a b)) (p18004 a b)) (p1002 a b)) (p1004 a b)) (p768 a b)) (p8909 a b)) (p9224 a b)) (p9226 a b)) (p4708 a b)) (p1468 a b)) (p1466 a b)) (p9577 a b)) (path_step a b (path_step a b (path_nil a b (c118 a b)) (p17878 a b)) (p17871 a b)) rfl
theorem p18310 : (c2911 a b) = (c2544 a b) := tc_col_i a b (p18309 a b) (p18177 a b) rfl
theorem p18311 : (c2544 a b) = (c2911 a b) := tc_sym (p18310 a b)
theorem p18312 : (c2911 a b) = (c2544 a b) := tc_sym (p18311 a b)
theorem p18313 : (c2544 a b) = (c2911 a b) := tc_sym (p18312 a b)
theorem p18314 : (c463 a b) = (c524 a b) := tc_col a b (p18313 a b) (p18187 a b) (p9578 a b)
theorem p18315 : (c524 a b) = (c463 a b) := tc_sym (p18314 a b)
theorem p18316 : (c2544 a b) = (c2911 a b) := tc_sym (p18312 a b)
theorem p18317 : (c2545 a b) = (c2912 a b) := tc_col a b (p18316 a b) (p8348 a b) (p9579 a b)
theorem p18318 : (c2912 a b) = (c2545 a b) := tc_sym (p18317 a b)
theorem p18319 : (c463 a b) = (c524 a b) := tc_sym (p18315 a b)
theorem p18320 : (c464 a b) = (c523 a b) := tc_col a b (p18319 a b) (p1262 a b) (p1464 a b)
theorem p18321 : (c523 a b) = (c464 a b) := tc_sym (p18320 a b)
theorem p18322 : (c463 a b) = (c524 a b) := tc_sym (p18315 a b)
theorem p18323 : (c2542 a b) = (c525 a b) := tc_col a b (p18322 a b) (p18203 a b) (p1465 a b)
theorem p18324 : (c525 a b) = (c2542 a b) := tc_sym (p18323 a b)
theorem p18325 : (c2542 a b) = (c525 a b) := tc_sym (p18324 a b)
theorem p18326 : (c463 a b) = (c524 a b) := tc_sym (p18315 a b)
theorem p18327 : (c462 a b) = (c2940 a b) := tc_col a b (p18326 a b) (p1261 a b) (p9643 a b)
theorem p18328 : (c2940 a b) = (c462 a b) := tc_sym (p18327 a b)
theorem p18329 : (c2545 a b) = (c2912 a b) := tc_sym (p18318 a b)
theorem p18330 : (c3246 a b) = (c2913 a b) := tc_col a b (p18329 a b) (p18193 a b) (p9581 a b)
theorem p18331 : (c2913 a b) = (c3246 a b) := tc_sym (p18330 a b)
theorem p18332 : (c3246 a b) = (c2913 a b) := tc_sym (p18331 a b)
theorem p18333 : (c464 a b) = (c523 a b) := tc_sym (p18321 a b)
theorem p18334 : (c852 a b) = (c522 a b) := tc_col a b (p18333 a b) (p17874 a b) (p1462 a b)
theorem p18335 : (c522 a b) = (c852 a b) := tc_sym (p18334 a b)
theorem p18336 : (c852 a b) = (c522 a b) := tc_sym (p18335 a b)
theorem p18337 : (c525 a b) = (c2542 a b) := tc_sym (p18325 a b)
theorem p18338 : (c2689 a b) = (c2541 a b) := tc_col a b (p18337 a b) (p8914 a b) (p8343 a b)
theorem p18339 : (c2541 a b) = (c2689 a b) := tc_sym (p18338 a b)
theorem p18340 : (c2689 a b) = (c2541 a b) := tc_sym (p18339 a b)
theorem p18341 : (c525 a b) = (c2542 a b) := tc_sym (p18325 a b)
theorem p18342 : (c526 a b) = (c5054 a b) := tc_col a b (p18341 a b) (p1467 a b) (p18196 a b)
theorem p18343 : (c5054 a b) = (c526 a b) := tc_sym (p18342 a b)
theorem p18344 : (c525 a b) = (c2542 a b) := tc_sym (p18325 a b)
theorem p18345 : (c2850 a b) = (c3232 a b) := tc_col a b (p18344 a b) (p9392 a b) (p18199 a b)
theorem p18346 : (c3232 a b) = (c2850 a b) := tc_sym (p18345 a b)
theorem p18347 : (c525 a b) = (c2542 a b) := tc_sym (p18325 a b)
theorem p18348 : (c525 a b) * TCGen.eval a b TCGen.B = (c463 a b) := tc_cong a b (p18347 a b) (p18202 a b) rfl
theorem p18349 : (c463 a b) * TCGen.eval a b TCGen.b = (c525 a b) := tc_inv a b (p18348 a b)
theorem p18350 : (c462 a b) = (c2940 a b) := tc_sym (p18328 a b)
theorem p18351 : (c3153 a b) = (c2941 a b) := tc_col a b (p18350 a b) (p10287 a b) (p9645 a b)
theorem p18352 : (c2941 a b) = (c3153 a b) := tc_sym (p18351 a b)
theorem p18353 : (c3153 a b) = (c2941 a b) := tc_sym (p18352 a b)
theorem p18354 : (c2913 a b) = (c3246 a b) := tc_sym (p18332 a b)
theorem p18355 : (c2913 a b) * TCGen.eval a b TCGen.A = (c2545 a b) := tc_cong a b (p18354 a b) (p18194 a b) rfl
theorem p18356 : (c2545 a b) * TCGen.eval a b TCGen.a = (c2913 a b) := tc_inv a b (p18355 a b)
theorem p18357 : (c2913 a b) = (c3246 a b) := tc_sym (p18332 a b)
theorem p18358 : (c2913 a b) * TCGen.eval a b TCGen.b = (c3186 a b) := tc_cong a b (p18357 a b) (p10561 a b) rfl
theorem p18359 : (c3186 a b) * TCGen.eval a b TCGen.B = (c2913 a b) := tc_inv a b (p18358 a b)
theorem p18360 : (c2913 a b) = (c3246 a b) := tc_sym (p18332 a b)
theorem p18361 : (c2914 a b) = (c2322 a b) := tc_col a b (p18360 a b) (p9583 a b) (p10560 a b)
theorem p18362 : (c2322 a b) = (c2914 a b) := tc_sym (p18361 a b)
theorem p18363 : (c2914 a b) = (c2322 a b) := tc_sym (p18362 a b)
theorem p18367 : (c522 a b) = (c852 a b) := tc_sym (p18336 a b)
theorem p18368 : (c522 a b) * TCGen.eval a b TCGen.A = (c853 a b) := tc_cong a b (p18367 a b) (p2498 a b) rfl
theorem p18369 : (c853 a b) * TCGen.eval a b TCGen.a = (c522 a b) := tc_inv a b (p18368 a b)
theorem p18370 : (c522 a b) = (c852 a b) := tc_sym (p18336 a b)
theorem p18371 : (c522 a b) * TCGen.eval a b TCGen.b = (c119 a b) := tc_cong a b (p18370 a b) (p17394 a b) rfl
theorem p18372 : (c119 a b) * TCGen.eval a b TCGen.B = (c522 a b) := tc_inv a b (p18371 a b)
theorem p18373 : (c522 a b) = (c852 a b) := tc_sym (p18336 a b)
theorem p18374 : (c522 a b) * TCGen.eval a b TCGen.B = (c464 a b) := tc_cong a b (p18373 a b) (p17875 a b) rfl
theorem p18375 : (c464 a b) * TCGen.eval a b TCGen.b = (c522 a b) := tc_inv a b (p18374 a b)
theorem p18376 : (c2541 a b) = (c2689 a b) := tc_sym (p18340 a b)
theorem p18377 : (c2541 a b) * TCGen.eval a b TCGen.a = (c2977 a b) := tc_cong a b (p18376 a b) (p9775 a b) rfl
theorem p18378 : (c2977 a b) * TCGen.eval a b TCGen.A = (c2541 a b) := tc_inv a b (p18377 a b)
theorem p18379 : (c2541 a b) = (c2689 a b) := tc_sym (p18340 a b)
theorem p18380 : (c2541 a b) * TCGen.eval a b TCGen.A = (c525 a b) := tc_cong a b (p18379 a b) (p8915 a b) rfl
theorem p18381 : (c525 a b) * TCGen.eval a b TCGen.a = (c2541 a b) := tc_inv a b (p18380 a b)
theorem p18382 : (c2541 a b) = (c2689 a b) := tc_sym (p18340 a b)
theorem p18383 : (c2541 a b) * TCGen.eval a b TCGen.b = (c2664 a b) := tc_cong a b (p18382 a b) (p8916 a b) rfl
theorem p18384 : (c2664 a b) * TCGen.eval a b TCGen.B = (c2541 a b) := tc_inv a b (p18383 a b)
theorem p18385 : (c526 a b) = (c5054 a b) := tc_sym (p18343 a b)
theorem p18386 : (c2598 a b) = (c5055 a b) := tc_col a b (p18385 a b) (p8483 a b) (p17216 a b)
theorem p18387 : (c5055 a b) = (c2598 a b) := tc_sym (p18386 a b)
theorem p18388 : (c2850 a b) = (c3232 a b) := tc_sym (p18346 a b)
theorem p18389 : (c2852 a b) = (c3233 a b) := tc_col a b (p18388 a b) (p9396 a b) (p10523 a b)
theorem p18390 : (c3233 a b) = (c2852 a b) := tc_sym (p18389 a b)
theorem p18391 : (c2941 a b) = (c3153 a b) := tc_sym (p18353 a b)
theorem p18392 : (c2942 a b) = (c3155 a b) := tc_col a b (p18391 a b) (p9647 a b) (p10291 a b)
theorem p18393 : (c3155 a b) = (c2942 a b) := tc_sym (p18392 a b)
theorem p18394 : (c2941 a b) = (c3153 a b) := tc_sym (p18353 a b)
theorem p18395 : (c2941 a b) * TCGen.eval a b TCGen.A = (c3154 a b) := tc_cong a b (p18394 a b) (p10289 a b) rfl
theorem p18397 : (c2941 a b) = (c3153 a b) := tc_sym (p18353 a b)
theorem p18398 : (c2941 a b) * TCGen.eval a b TCGen.b = (c462 a b) := tc_cong a b (p18397 a b) (p10288 a b) rfl
theorem p18399 : (c462 a b) * TCGen.eval a b TCGen.B = (c2941 a b) := tc_inv a b (p18398 a b)
theorem p18403 : (c2322 a b) = (c2914 a b) := tc_sym (p18363 a b)
theorem p18404 : (c2449 a b) = (c2915 a b) := tc_col a b (p18403 a b) (p8054 a b) (p9585 a b)
theorem p18405 : (c2915 a b) = (c2449 a b) := tc_sym (p18404 a b)
theorem p18406 : (c2322 a b) = (c2914 a b) := tc_sym (p18363 a b)
theorem p18407 : (c2322 a b) * TCGen.eval a b TCGen.b = (c2913 a b) := tc_cong a b (p18406 a b) (p9584 a b) rfl
theorem p18408 : (c2913 a b) * TCGen.eval a b TCGen.B = (c2322 a b) := tc_inv a b (p18407 a b)
theorem p18409 : (c2598 a b) = (c5055 a b) := tc_sym (p18387 a b)
theorem p18410 : (c2853 a b) = (c5056 a b) := tc_col a b (p18409 a b) (p9400 a b) (p17218 a b)
theorem p18411 : (c5056 a b) = (c2853 a b) := tc_sym (p18410 a b)
theorem p18412 : (c2852 a b) = (c3233 a b) := tc_sym (p18390 a b)
theorem p18413 : (c2560 a b) = (c3234 a b) := tc_col a b (p18412 a b) (p9398 a b) (p10525 a b)
theorem p18414 : (c3234 a b) = (c2560 a b) := tc_sym (p18413 a b)
theorem p18415 : (c2942 a b) = (c3155 a b) := tc_sym (p18393 a b)
theorem p18416 : (c2942 a b) * TCGen.eval a b TCGen.a = (c3168 a b) := tc_cong a b (p18415 a b) (p10323 a b) rfl
theorem p18418 : (c2942 a b) = (c3155 a b) := tc_sym (p18393 a b)
theorem p18419 : (c2942 a b) * TCGen.eval a b TCGen.b = (c3243 a b) := tc_cong a b (p18418 a b) (p10550 a b) rfl
theorem p18420 : (c3243 a b) * TCGen.eval a b TCGen.B = (c2942 a b) := tc_inv a b (p18419 a b)
theorem p18421 : (c2942 a b) = (c3155 a b) := tc_sym (p18393 a b)
theorem p18422 : (c2943 a b) = (c2484 a b) := tc_col a b (p18421 a b) (p9649 a b) (p10293 a b)
theorem p18423 : (c2484 a b) = (c2943 a b) := tc_sym (p18422 a b)
theorem p18424 : (c2943 a b) = (c2484 a b) := tc_sym (p18423 a b)
theorem p18425 : (c2449 a b) = (c2915 a b) := tc_sym (p18405 a b)
theorem p18426 : (c2449 a b) * TCGen.eval a b TCGen.b = (c2916 a b) := tc_cong a b (p18425 a b) (p9587 a b) rfl
theorem p18428 : (c2853 a b) = (c5056 a b) := tc_sym (p18411 a b)
theorem p18429 : (c2887 a b) = (c5057 a b) := tc_col a b (p18428 a b) (p9517 a b) (p17220 a b)
theorem p18430 : (c5057 a b) = (c2887 a b) := tc_sym (p18429 a b)
theorem p18431 : (c2560 a b) = (c3234 a b) := tc_sym (p18414 a b)
theorem p18432 : (c2829 a b) = (c3176 a b) := tc_col a b (p18431 a b) (p9313 a b) (p10527 a b)
theorem p18433 : (c3176 a b) = (c2829 a b) := tc_sym (p18432 a b)
theorem p18434 : (c2484 a b) = (c2943 a b) := tc_sym (p18424 a b)
theorem p18435 : (c2484 a b) * TCGen.eval a b TCGen.b = (c2942 a b) := tc_cong a b (p18434 a b) (p9650 a b) rfl
theorem p18436 : (c2942 a b) * TCGen.eval a b TCGen.B = (c2484 a b) := tc_inv a b (p18435 a b)
theorem p18437 : (c2484 a b) * TCGen.eval a b TCGen.B = (c2829 a b) := tc_cong a b rfl (p10341 a b) (p18433 a b)
theorem p18438 : (c2829 a b) * TCGen.eval a b TCGen.b = (c2484 a b) := tc_inv a b (p18437 a b)
theorem p18439 : (c2887 a b) = (c5057 a b) := tc_sym (p18430 a b)
theorem p18440 : (c4862 a b) = (c5058 a b) := tc_col a b (p18439 a b) (p16669 a b) (p17222 a b)
theorem p18441 : (c5058 a b) = (c4862 a b) := tc_sym (p18440 a b)
theorem p18442 : (c2829 a b) = (c3176 a b) := tc_sym (p18433 a b)
theorem p18443 : (c2828 a b) = (c3177 a b) := tc_col a b (p18442 a b) (p9311 a b) (p10343 a b)
theorem p18444 : (c3177 a b) = (c2828 a b) := tc_sym (p18443 a b)
theorem p18445 : (c2829 a b) = (c3176 a b) := tc_sym (p18433 a b)
theorem p18446 : (c5017 a b) = (c3219 a b) := tc_col a b (p18445 a b) (p17104 a b) (p10492 a b)
theorem p18447 : (c3219 a b) = (c5017 a b) := tc_sym (p18446 a b)
theorem p18448 : (c5017 a b) = (c3219 a b) := tc_sym (p18447 a b)
theorem p18449 : (c2484 a b) * TCGen.eval a b TCGen.B = (c2829 a b) := tc_inv a b (p18438 a b)
theorem p18450 : (c4862 a b) = (c5058 a b) := tc_sym (p18441 a b)
theorem p18451 : (c4862 a b) * TCGen.eval a b TCGen.b = (c4037 a b) := tc_cong a b (p18450 a b) (p17224 a b) rfl
theorem p18452 : (c4037 a b) * TCGen.eval a b TCGen.B = (c4862 a b) := tc_inv a b (p18451 a b)
theorem p18453 : (c2828 a b) = (c3177 a b) := tc_sym (p18444 a b)
theorem p18454 : (c2828 a b) * TCGen.eval a b TCGen.a = (c4653 a b) := tc_cong a b (p18453 a b) (p16073 a b) rfl
theorem p18455 : (c4653 a b) * TCGen.eval a b TCGen.A = (c2828 a b) := tc_inv a b (p18454 a b)
theorem p18456 : (c2828 a b) = (c3177 a b) := tc_sym (p18444 a b)
theorem p18457 : (c2828 a b) * TCGen.eval a b TCGen.b = (c3178 a b) := tc_cong a b (p18456 a b) (p10345 a b) rfl
theorem p18458 : (c3178 a b) * TCGen.eval a b TCGen.B = (c2828 a b) := tc_inv a b (p18457 a b)
theorem p18459 : (c2828 a b) = (c3177 a b) := tc_sym (p18444 a b)
theorem p18460 : (c2827 a b) = (c384 a b) := tc_col a b (p18459 a b) (p9309 a b) (p16050 a b)
theorem p18461 : (c384 a b) = (c2827 a b) := tc_sym (p18460 a b)
theorem p18462 : (c2827 a b) = (c384 a b) := tc_sym (p18461 a b)
theorem p18463 : (c3219 a b) = (c5017 a b) := tc_sym (p18448 a b)
theorem p18464 : (c3219 a b) * TCGen.eval a b TCGen.a = (c2829 a b) := tc_cong a b (p18463 a b) (p17103 a b) rfl
theorem p18465 : (c2829 a b) * TCGen.eval a b TCGen.A = (c3219 a b) := tc_inv a b (p18464 a b)
theorem p18466 : (c3219 a b) = (c5017 a b) := tc_sym (p18448 a b)
theorem p18467 : (c3219 a b) * TCGen.eval a b TCGen.B = (c5016 a b) := tc_cong a b (p18466 a b) (p17102 a b) rfl
theorem p18468 : (c5016 a b) * TCGen.eval a b TCGen.b = (c3219 a b) := tc_inv a b (p18467 a b)
theorem p18469 : (c384 a b) = (c2827 a b) := tc_sym (p18462 a b)
theorem p18470 : (c4643 a b) = (c2826 a b) := tc_col a b (p18469 a b) (p16046 a b) (p9307 a b)
theorem p18471 : (c2826 a b) = (c4643 a b) := tc_sym (p18470 a b)
theorem p18472 : (c4643 a b) = (c2826 a b) := tc_sym (p18471 a b)
theorem p18473 : (c384 a b) = (c2827 a b) := tc_sym (p18462 a b)
theorem p18474 : (c384 a b) * TCGen.eval a b TCGen.b = (c2828 a b) := tc_cong a b (p18473 a b) (p9308 a b) rfl
theorem p18476 : (c2826 a b) = (c4643 a b) := tc_sym (p18472 a b)
theorem p18477 : (c2826 a b) * TCGen.eval a b TCGen.a = (c384 a b) := tc_cong a b (p18476 a b) (p16047 a b) rfl
theorem p18478 : (c384 a b) * TCGen.eval a b TCGen.A = (c2826 a b) := tc_inv a b (p18477 a b)
theorem p18479 : (c2826 a b) = (c4643 a b) := tc_sym (p18472 a b)
theorem p18480 : (c2826 a b) * TCGen.eval a b TCGen.B = (c5092 a b) := tc_cong a b (p18479 a b) (p18126 a b) rfl
theorem p18482 : (c5121 a b) * TCGen.eval a b TCGen.a = (c5156 a b) := rfl
theorem p18484 : (c5156 a b) * TCGen.eval a b TCGen.b = (c5157 a b) := rfl
theorem p18485 : (c5157 a b) * TCGen.eval a b TCGen.B = (c5156 a b) := tc_inv a b (p18484 a b)
theorem p18486 : (c5157 a b) * TCGen.eval a b TCGen.b = (c5158 a b) := rfl
theorem p18487 : (c5158 a b) * TCGen.eval a b TCGen.B = (c5157 a b) := tc_inv a b (p18486 a b)
theorem p18488 : (c5158 a b) * TCGen.eval a b TCGen.a = (c5159 a b) := rfl
theorem p18489 : (c5159 a b) * TCGen.eval a b TCGen.A = (c5158 a b) := tc_inv a b (p18488 a b)
theorem p18490 : (c5159 a b) * TCGen.eval a b TCGen.a = (c5160 a b) := rfl
theorem p18491 : (c5160 a b) * TCGen.eval a b TCGen.A = (c5159 a b) := tc_inv a b (p18490 a b)
theorem p18492 : (c5160 a b) * TCGen.eval a b TCGen.b = (c5161 a b) := rfl
theorem p18493 : (c5161 a b) * TCGen.eval a b TCGen.B = (c5160 a b) := tc_inv a b (p18492 a b)
theorem p18494 : (c5161 a b) * TCGen.eval a b TCGen.b = (c3039 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c118 a b)) (p296 a b)) (p17152 a b)) (p17895 a b)) (p5815 a b)) (p17856 a b)) (p18482 a b)) (p18484 a b)) (p18486 a b)) (p18488 a b)) (p18490 a b)) (p18492 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c118 a b)) (p297 a b)) (p18372 a b)) (p18368 a b)) (p18228 a b)) rfl
theorem p18495 : (c3039 a b) * TCGen.eval a b TCGen.B = (c5161 a b) := tc_inv a b (p18494 a b)
theorem p18496 : (c5156 a b) * TCGen.eval a b TCGen.B = (c5162 a b) := rfl
theorem p18498 : (c5162 a b) * TCGen.eval a b TCGen.B = (c5163 a b) := rfl
theorem p18499 : (c5163 a b) * TCGen.eval a b TCGen.b = (c5162 a b) := tc_inv a b (p18498 a b)
theorem p18500 : (c5163 a b) * TCGen.eval a b TCGen.a = (c5164 a b) := rfl
theorem p18501 : (c5164 a b) * TCGen.eval a b TCGen.A = (c5163 a b) := tc_inv a b (p18500 a b)
theorem p18502 : (c5164 a b) * TCGen.eval a b TCGen.a = (c5165 a b) := rfl
theorem p18503 : (c5165 a b) * TCGen.eval a b TCGen.A = (c5164 a b) := tc_inv a b (p18502 a b)
theorem p18504 : (c5165 a b) * TCGen.eval a b TCGen.B = (c3038 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c118 a b)) (p296 a b)) (p17152 a b)) (p17853 a b)) (p15674 a b)) (p17856 a b)) (p18482 a b)) (p18496 a b)) (p18498 a b)) (p18500 a b)) (p18502 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c118 a b)) (p17878 a b)) (p18375 a b)) (p18368 a b)) (p18228 a b)) (p9968 a b)) rfl
theorem p18505 : (c3038 a b) * TCGen.eval a b TCGen.b = (c5165 a b) := tc_inv a b (p18504 a b)
theorem p18506 : (c1617 a b) * TCGen.eval a b TCGen.a = (c5166 a b) := rfl
theorem p18507 : (c5166 a b) * TCGen.eval a b TCGen.A = (c1617 a b) := tc_inv a b (p18506 a b)
theorem p18508 : (c5166 a b) * TCGen.eval a b TCGen.B = (c5167 a b) := rfl
theorem p18509 : (c5167 a b) * TCGen.eval a b TCGen.b = (c5166 a b) := tc_inv a b (p18508 a b)
theorem p18510 : (c5167 a b) * TCGen.eval a b TCGen.a = (c5168 a b) := rfl
theorem p18511 : (c5168 a b) * TCGen.eval a b TCGen.A = (c5167 a b) := tc_inv a b (p18510 a b)
theorem p18512 : (c5168 a b) * TCGen.eval a b TCGen.b = (c3466 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c118 a b)) (p296 a b)) (p17817 a b)) (p17789 a b)) (p5493 a b)) (p5012 a b)) (p5014 a b)) (p18506 a b)) (p18508 a b)) (p18510 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c118 a b)) (p17878 a b)) (p17871 a b)) (p17254 a b)) (p2837 a b)) (p11034 a b)) (p11184 a b)) rfl
theorem p18513 : (c3466 a b) * TCGen.eval a b TCGen.B = (c5168 a b) := tc_inv a b (p18512 a b)
theorem p18514 : (c4115 a b) * TCGen.eval a b TCGen.A = (c5169 a b) := rfl
theorem p18515 : (c5169 a b) * TCGen.eval a b TCGen.a = (c4115 a b) := tc_inv a b (p18514 a b)
theorem p18516 : (c5169 a b) * TCGen.eval a b TCGen.b = (c5170 a b) := rfl
theorem p18517 : (c5170 a b) * TCGen.eval a b TCGen.B = (c5169 a b) := tc_inv a b (p18516 a b)
theorem p18518 : (c5170 a b) * TCGen.eval a b TCGen.a = (c5171 a b) := rfl
theorem p18519 : (c5171 a b) * TCGen.eval a b TCGen.A = (c5170 a b) := tc_inv a b (p18518 a b)
theorem p18520 : (c5171 a b) * TCGen.eval a b TCGen.b = (c5172 a b) := rfl
theorem p18521 : (c5172 a b) * TCGen.eval a b TCGen.B = (c5171 a b) := tc_inv a b (p18520 a b)
theorem p18522 : (c5172 a b) * TCGen.eval a b TCGen.A = (c5173 a b) := rfl
theorem p18523 : (c5173 a b) * TCGen.eval a b TCGen.a = (c5172 a b) := tc_inv a b (p18522 a b)
theorem p18524 : (c5173 a b) * TCGen.eval a b TCGen.b = (c5174 a b) := rfl
theorem p18525 : (c5174 a b) * TCGen.eval a b TCGen.B = (c5173 a b) := tc_inv a b (p18524 a b)
theorem p18526 : (c5174 a b) * TCGen.eval a b TCGen.a = (c5175 a b) := rfl
theorem p18527 : (c5175 a b) * TCGen.eval a b TCGen.A = (c5174 a b) := tc_inv a b (p18526 a b)
theorem p18528 : (c5175 a b) * TCGen.eval a b TCGen.b = (c120 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c118 a b)) (p296 a b)) (p17817 a b)) (p1270 a b)) (p8373 a b)) (p14023 a b)) (p14025 a b)) (p18514 a b)) (p18516 a b)) (p18518 a b)) (p18520 a b)) (p18522 a b)) (p18524 a b)) (p18526 a b)) (path_step a b (path_step a b (path_nil a b (c118 a b)) (p297 a b)) (p299 a b)) rfl
theorem p18529 : (c120 a b) * TCGen.eval a b TCGen.B = (c5175 a b) := tc_inv a b (p18528 a b)
theorem p18530 : (c899 a b) * TCGen.eval a b TCGen.B = (c2828 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c118 a b)) (p296 a b)) (p294 a b)) (p2069 a b)) (p17793 a b)) (p17789 a b)) (p5493 a b)) (p4997 a b)) (p5028 a b)) (p18223 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c118 a b)) (p17878 a b)) (p18375 a b)) (p18371 a b)) (p18070 a b)) (p995 a b)) (p18474 a b)) rfl
theorem p18531 : (c899 a b) = (c3178 a b) := tc_col_i a b (p18530 a b) (p18457 a b) rfl
theorem p18532 : (c3178 a b) = (c899 a b) := tc_sym (p18531 a b)
theorem p18533 : (c899 a b) = (c3178 a b) := tc_sym (p18532 a b)
theorem p18534 : (c1623 a b) = (c3179 a b) := tc_col a b (p18533 a b) (p18222 a b) (p10347 a b)
theorem p18535 : (c3179 a b) = (c1623 a b) := tc_sym (p18534 a b)
theorem p18536 : (c899 a b) = (c3178 a b) := tc_sym (p18532 a b)
theorem p18537 : (c899 a b) * TCGen.eval a b TCGen.B = (c2828 a b) := tc_cong a b (p18536 a b) (p18458 a b) rfl
theorem p18538 : (c2828 a b) * TCGen.eval a b TCGen.b = (c899 a b) := tc_inv a b (p18537 a b)
theorem p18539 : (c1623 a b) = (c3179 a b) := tc_sym (p18535 a b)
theorem p18540 : (c1684 a b) = (c5130 a b) := tc_col a b (p18539 a b) (p5213 a b) (p18123 a b)
theorem p18541 : (c5130 a b) = (c1684 a b) := tc_sym (p18540 a b)
theorem p18542 : (c1623 a b) = (c3179 a b) := tc_sym (p18535 a b)
theorem p18543 : (c1700 a b) = (c3180 a b) := tc_col a b (p18542 a b) (p5251 a b) (p10349 a b)
theorem p18544 : (c3180 a b) = (c1700 a b) := tc_sym (p18543 a b)
theorem p18545 : (c1684 a b) = (c5130 a b) := tc_sym (p18541 a b)
theorem p18546 : (c1684 a b) * TCGen.eval a b TCGen.A = (c5129 a b) := tc_cong a b (p18545 a b) (p17500 a b) rfl
theorem p18547 : (c5129 a b) * TCGen.eval a b TCGen.a = (c1684 a b) := tc_inv a b (p18546 a b)
theorem p18548 : (c1700 a b) = (c3180 a b) := tc_sym (p18544 a b)
theorem p18549 : (c1700 a b) * TCGen.eval a b TCGen.a = (c3181 a b) := tc_cong a b (p18548 a b) (p10351 a b) rfl
theorem p18550 : (c3181 a b) * TCGen.eval a b TCGen.A = (c1700 a b) := tc_inv a b (p18549 a b)
theorem p18551 : (c5127 a b) * TCGen.eval a b TCGen.a = (c119 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a] [] [TCGen.a] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p299 a b)) (p17491 a b)) (p17493 a b)) (path_nil a b (c119 a b)) rfl
theorem p18552 : (c5127 a b) = (c385 a b) := tc_col_i a b (p18551 a b) (p18070 a b) rfl
theorem p18553 : (c385 a b) = (c5127 a b) := tc_sym (p18552 a b)
theorem p18554 : (c5127 a b) = (c385 a b) := tc_sym (p18553 a b)
theorem p18555 : (c385 a b) = (c5127 a b) := tc_sym (p18554 a b)
theorem p18556 : (c1626 a b) = (c5126 a b) := tc_col a b (p18555 a b) (p18163 a b) (p17494 a b)
theorem p18557 : (c5126 a b) = (c1626 a b) := tc_sym (p18556 a b)
theorem p18558 : (c385 a b) = (c5127 a b) := tc_sym (p18554 a b)
theorem p18559 : (c899 a b) = (c5128 a b) := tc_col a b (p18558 a b) (p18226 a b) (p17495 a b)
theorem p18560 : (c5128 a b) = (c899 a b) := tc_sym (p18559 a b)
theorem p18561 : (c1626 a b) = (c5126 a b) := tc_sym (p18557 a b)
theorem p18562 : (c5155 a b) = (c120 a b) := tc_col a b (p18561 a b) (p18308 a b) (p17492 a b)
theorem p18563 : (c120 a b) = (c5155 a b) := tc_sym (p18562 a b)
theorem p18564 : (c5155 a b) = (c120 a b) := tc_sym (p18563 a b)
theorem p18565 : (c899 a b) = (c5128 a b) := tc_sym (p18560 a b)
theorem p18566 : (c750 a b) = (c5129 a b) := tc_col a b (p18565 a b) (p2617 a b) (p17497 a b)
theorem p18567 : (c5129 a b) = (c750 a b) := tc_sym (p18566 a b)
theorem p18568 : (c120 a b) = (c5155 a b) := tc_sym (p18564 a b)
theorem p18569 : (c120 a b) * TCGen.eval a b TCGen.a = (c1626 a b) := tc_cong a b (p18568 a b) (p18307 a b) rfl
theorem p18570 : (c1626 a b) * TCGen.eval a b TCGen.A = (c120 a b) := tc_inv a b (p18569 a b)
theorem p18571 : (c120 a b) = (c5155 a b) := tc_sym (p18564 a b)
theorem p18572 : (c5175 a b) = (c5154 a b) := tc_col a b (p18571 a b) (p18529 a b) (p18306 a b)
theorem p18573 : (c5154 a b) = (c5175 a b) := tc_sym (p18572 a b)
theorem p18574 : (c5175 a b) = (c5154 a b) := tc_sym (p18573 a b)
theorem p18575 : (c750 a b) = (c5129 a b) := tc_sym (p18567 a b)
theorem p18576 : (c1565 a b) = (c1684 a b) := tc_col a b (p18575 a b) (p4771 a b) (p18547 a b)
theorem p18577 : (c1684 a b) = (c1565 a b) := tc_sym (p18576 a b)
theorem p18578 : (c5154 a b) = (c5175 a b) := tc_sym (p18574 a b)
theorem p18579 : (c5153 a b) = (c5174 a b) := tc_col a b (p18578 a b) (p18304 a b) (p18527 a b)
theorem p18580 : (c5174 a b) = (c5153 a b) := tc_sym (p18579 a b)
theorem p18581 : (c5154 a b) = (c5175 a b) := tc_sym (p18574 a b)
theorem p18582 : (c5154 a b) * TCGen.eval a b TCGen.b = (c120 a b) := tc_cong a b (p18581 a b) (p18528 a b) rfl
theorem p18583 : (c120 a b) * TCGen.eval a b TCGen.B = (c5154 a b) := tc_inv a b (p18582 a b)
theorem p18584 : (c1565 a b) = (c1684 a b) := tc_sym (p18577 a b)
theorem p18585 : (c1565 a b) * TCGen.eval a b TCGen.a = (c1623 a b) := tc_cong a b (p18584 a b) (p5212 a b) rfl
theorem p18586 : (c1623 a b) * TCGen.eval a b TCGen.A = (c1565 a b) := tc_inv a b (p18585 a b)
theorem p18587 : (c1565 a b) = (c1684 a b) := tc_sym (p18577 a b)
theorem p18588 : (c1566 a b) = (c1683 a b) := tc_col a b (p18587 a b) (p4773 a b) (p5211 a b)
theorem p18589 : (c1683 a b) = (c1566 a b) := tc_sym (p18588 a b)
theorem p18590 : (c1565 a b) = (c1684 a b) := tc_sym (p18577 a b)
theorem p18591 : (c1565 a b) * TCGen.eval a b TCGen.B = (c3319 a b) := tc_cong a b (p18590 a b) (p12986 a b) rfl
theorem p18592 : (c3319 a b) * TCGen.eval a b TCGen.b = (c1565 a b) := tc_inv a b (p18591 a b)
theorem p18593 : (c5153 a b) = (c5174 a b) := tc_sym (p18580 a b)
theorem p18594 : (c5153 a b) * TCGen.eval a b TCGen.B = (c5173 a b) := tc_cong a b (p18593 a b) (p18525 a b) rfl
theorem p18595 : (c5173 a b) * TCGen.eval a b TCGen.b = (c5153 a b) := tc_inv a b (p18594 a b)
theorem p18596 : (c1566 a b) = (c1683 a b) := tc_sym (p18589 a b)
theorem p18597 : (c1566 a b) * TCGen.eval a b TCGen.A = (c1682 a b) := tc_cong a b (p18596 a b) (p5209 a b) rfl
theorem p18598 : (c1682 a b) * TCGen.eval a b TCGen.a = (c1566 a b) := tc_inv a b (p18597 a b)
theorem p18599 : (c121 a b) * TCGen.eval a b TCGen.a = (c650 a b) := tc_ded a b [TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_nil a b (c119 a b)) (p299 a b)) (p301 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p18372 a b)) (p18368 a b)) (p18246 a b)) (p18252 a b)) (p1947 a b)) rfl
theorem p18600 : (c121 a b) = (c649 a b) := tc_col_i a b (p18599 a b) (p1945 a b) rfl
theorem p18601 : (c649 a b) = (c121 a b) := tc_sym (p18600 a b)
theorem p18602 : (c121 a b) = (c649 a b) := tc_sym (p18601 a b)
theorem p18603 : (c121 a b) * TCGen.eval a b TCGen.a = (c650 a b) := tc_cong a b (p18602 a b) (p1944 a b) rfl
theorem p18604 : (c650 a b) * TCGen.eval a b TCGen.A = (c121 a b) := tc_inv a b (p18603 a b)
theorem p18605 : (c121 a b) = (c649 a b) := tc_sym (p18601 a b)
theorem p18606 : (c121 a b) * TCGen.eval a b TCGen.b = (c648 a b) := tc_cong a b (p18605 a b) (p1943 a b) rfl
theorem p18607 : (c648 a b) * TCGen.eval a b TCGen.B = (c121 a b) := tc_inv a b (p18606 a b)
theorem p18608 : (c5154 a b) * TCGen.eval a b TCGen.a = (c944 a b) := tc_ded a b [TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_nil a b (c119 a b)) (p299 a b)) (p18583 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p298 a b)) (p18012 a b)) (p11305 a b)) (p3213 a b)) (p18080 a b)) rfl
theorem p18609 : (c5154 a b) = (c943 a b) := tc_col_i a b (p18608 a b) (p2816 a b) rfl
theorem p18610 : (c943 a b) = (c5154 a b) := tc_sym (p18609 a b)
theorem p18611 : (c5154 a b) = (c943 a b) := tc_sym (p18610 a b)
theorem p18612 : (c943 a b) = (c5154 a b) := tc_sym (p18611 a b)
theorem p18613 : (c943 a b) * TCGen.eval a b TCGen.A = (c5153 a b) := tc_cong a b (p18612 a b) (p18304 a b) rfl
theorem p18614 : (c5153 a b) * TCGen.eval a b TCGen.a = (c943 a b) := tc_inv a b (p18613 a b)
theorem p18615 : (c943 a b) = (c5154 a b) := tc_sym (p18611 a b)
theorem p18616 : (c942 a b) = (c120 a b) := tc_col a b (p18615 a b) (p2814 a b) (p18582 a b)
theorem p18617 : (c120 a b) = (c942 a b) := tc_sym (p18616 a b)
theorem p18618 : (c942 a b) = (c120 a b) := tc_sym (p18617 a b)
theorem p18619 : (c120 a b) = (c942 a b) := tc_sym (p18618 a b)
theorem p18620 : (c1626 a b) = (c941 a b) := tc_col a b (p18619 a b) (p18569 a b) (p2812 a b)
theorem p18621 : (c941 a b) = (c1626 a b) := tc_sym (p18620 a b)
theorem p18622 : (c1626 a b) = (c941 a b) := tc_sym (p18621 a b)
theorem p18623 : (c120 a b) = (c942 a b) := tc_sym (p18618 a b)
theorem p18624 : (c120 a b) * TCGen.eval a b TCGen.B = (c943 a b) := tc_cong a b (p18623 a b) (p2813 a b) rfl
theorem p18625 : (c943 a b) * TCGen.eval a b TCGen.b = (c120 a b) := tc_inv a b (p18624 a b)
theorem p18626 : (c941 a b) = (c1626 a b) := tc_sym (p18622 a b)
theorem p18627 : (c941 a b) * TCGen.eval a b TCGen.a = (c385 a b) := tc_cong a b (p18626 a b) (p18164 a b) rfl
theorem p18629 : (c941 a b) = (c1626 a b) := tc_sym (p18622 a b)
theorem p18630 : (c941 a b) * TCGen.eval a b TCGen.A = (c120 a b) := tc_cong a b (p18629 a b) (p18570 a b) rfl
theorem p18631 : (c120 a b) * TCGen.eval a b TCGen.a = (c941 a b) := tc_inv a b (p18630 a b)
theorem p18632 : (c941 a b) = (c1626 a b) := tc_sym (p18622 a b)
theorem p18633 : (c940 a b) = (c1627 a b) := tc_col a b (p18632 a b) (p2810 a b) (p5036 a b)
theorem p18634 : (c1627 a b) = (c940 a b) := tc_sym (p18633 a b)
theorem p18635 : (c940 a b) = (c1627 a b) := tc_sym (p18634 a b)
theorem p18636 : (c940 a b) * TCGen.eval a b TCGen.a = (c1628 a b) := tc_cong a b (p18635 a b) (p5038 a b) rfl
theorem p18637 : (c1628 a b) * TCGen.eval a b TCGen.A = (c940 a b) := tc_inv a b (p18636 a b)
theorem p18638 : (c940 a b) = (c1627 a b) := tc_sym (p18634 a b)
theorem p18639 : (c939 a b) = (c5151 a b) := tc_col a b (p18638 a b) (p2808 a b) (p18171 a b)
theorem p18640 : (c5151 a b) = (c939 a b) := tc_sym (p18639 a b)
theorem p18641 : (c939 a b) = (c5151 a b) := tc_sym (p18640 a b)
theorem p18642 : (c1000 a b) = (c3077 a b) := tc_col a b (p18641 a b) (p2990 a b) (p18169 a b)
theorem p18643 : (c3077 a b) = (c1000 a b) := tc_sym (p18642 a b)
theorem p18644 : (c1000 a b) = (c3077 a b) := tc_sym (p18643 a b)
theorem p18645 : (c1000 a b) * TCGen.eval a b TCGen.A = (c1628 a b) := tc_cong a b (p18644 a b) (p10075 a b) rfl
theorem p18646 : (c1628 a b) * TCGen.eval a b TCGen.a = (c1000 a b) := tc_inv a b (p18645 a b)
theorem p18647 : (c1000 a b) = (c3077 a b) := tc_sym (p18643 a b)
theorem p18648 : (c999 a b) = (c3078 a b) := tc_col a b (p18647 a b) (p2988 a b) (p10076 a b)
theorem p18649 : (c3078 a b) = (c999 a b) := tc_sym (p18648 a b)
theorem p18650 : (c1000 a b) = (c3077 a b) := tc_sym (p18643 a b)
theorem p18651 : (c1812 a b) = (c3964 a b) := tc_col a b (p18650 a b) (p5852 a b) (p13081 a b)
theorem p18652 : (c3964 a b) = (c1812 a b) := tc_sym (p18651 a b)
theorem p18653 : (c999 a b) = (c3078 a b) := tc_sym (p18649 a b)
theorem p18654 : (c999 a b) * TCGen.eval a b TCGen.a = (c3079 a b) := tc_cong a b (p18653 a b) (p10078 a b) rfl
theorem p18655 : (c3079 a b) * TCGen.eval a b TCGen.A = (c999 a b) := tc_inv a b (p18654 a b)
theorem p18656 : (c1812 a b) = (c3964 a b) := tc_sym (p18652 a b)
theorem p18657 : (c5070 a b) = (c907 a b) := tc_col a b (p18656 a b) (p17454 a b) (p13079 a b)
theorem p18658 : (c907 a b) = (c5070 a b) := tc_sym (p18657 a b)
theorem p18659 : (c5070 a b) = (c907 a b) := tc_sym (p18658 a b)
theorem p18660 : (c907 a b) = (c5070 a b) := tc_sym (p18659 a b)
theorem p18661 : (c907 a b) * TCGen.eval a b TCGen.a = (c1812 a b) := tc_cong a b (p18660 a b) (p17455 a b) rfl
theorem p18662 : (c1812 a b) * TCGen.eval a b TCGen.A = (c907 a b) := tc_inv a b (p18661 a b)
theorem p18663 : (c907 a b) = (c5070 a b) := tc_sym (p18659 a b)
theorem p18664 : (c908 a b) = (c4668 a b) := tc_col a b (p18663 a b) (p2719 a b) (p17305 a b)
theorem p18665 : (c4668 a b) = (c908 a b) := tc_sym (p18664 a b)
theorem p18666 : (c908 a b) = (c4668 a b) := tc_sym (p18665 a b)
theorem p18667 : (c1973 a b) = (c684 a b) := tc_col a b (p18666 a b) (p6133 a b) (p16114 a b)
theorem p18668 : (c684 a b) = (c1973 a b) := tc_sym (p18667 a b)
theorem p18669 : (c1973 a b) = (c684 a b) := tc_sym (p18668 a b)
theorem p18670 : (c908 a b) = (c4668 a b) := tc_sym (p18665 a b)
theorem p18671 : (c909 a b) = (c4669 a b) := tc_col a b (p18670 a b) (p4941 a b) (p16115 a b)
theorem p18672 : (c4669 a b) = (c909 a b) := tc_sym (p18671 a b)
theorem p18673 : (c684 a b) = (c1973 a b) := tc_sym (p18669 a b)
theorem p18674 : (c684 a b) * TCGen.eval a b TCGen.a = (c908 a b) := tc_cong a b (p18673 a b) (p6132 a b) rfl
theorem p18675 : (c908 a b) * TCGen.eval a b TCGen.A = (c684 a b) := tc_inv a b (p18674 a b)
theorem p18676 : (c684 a b) = (c1973 a b) := tc_sym (p18669 a b)
theorem p18677 : (c683 a b) = (c4010 a b) := tc_col a b (p18676 a b) (p2054 a b) (p13242 a b)
theorem p18678 : (c4010 a b) = (c683 a b) := tc_sym (p18677 a b)
theorem p18679 : (c684 a b) = (c1973 a b) := tc_sym (p18669 a b)
theorem p18680 : (c685 a b) = (c1978 a b) := tc_col a b (p18679 a b) (p2055 a b) (p6145 a b)
theorem p18681 : (c1978 a b) = (c685 a b) := tc_sym (p18680 a b)
theorem p18682 : (c684 a b) = (c1973 a b) := tc_sym (p18669 a b)
theorem p18683 : (c696 a b) = (c1972 a b) := tc_col a b (p18682 a b) (p4944 a b) (p6131 a b)
theorem p18684 : (c1972 a b) = (c696 a b) := tc_sym (p18683 a b)
theorem p18685 : (c909 a b) = (c4669 a b) := tc_sym (p18672 a b)
theorem p18686 : (c3956 a b) = (c4670 a b) := tc_col a b (p18685 a b) (p13060 a b) (p16117 a b)
theorem p18687 : (c4670 a b) = (c3956 a b) := tc_sym (p18686 a b)
theorem p18688 : (c683 a b) = (c4010 a b) := tc_sym (p18678 a b)
theorem p18689 : (c2204 a b) = (c4009 a b) := tc_col a b (p18688 a b) (p6952 a b) (p13240 a b)
theorem p18690 : (c4009 a b) = (c2204 a b) := tc_sym (p18689 a b)
theorem p18691 : (c683 a b) = (c4010 a b) := tc_sym (p18678 a b)
theorem p18692 : (c3951 a b) = (c5042 a b) := tc_col a b (p18691 a b) (p13048 a b) (p17177 a b)
theorem p18693 : (c5042 a b) = (c3951 a b) := tc_sym (p18692 a b)
theorem p18694 : (c685 a b) = (c1978 a b) := tc_sym (p18681 a b)
theorem p18695 : (c685 a b) * TCGen.eval a b TCGen.A = (c4003 a b) := tc_cong a b (p18694 a b) (p13207 a b) rfl
theorem p18696 : (c4003 a b) * TCGen.eval a b TCGen.a = (c685 a b) := tc_inv a b (p18695 a b)
theorem p18697 : (c685 a b) = (c1978 a b) := tc_sym (p18681 a b)
theorem p18698 : (c686 a b) = (c1977 a b) := tc_col a b (p18697 a b) (p2057 a b) (p6143 a b)
theorem p18699 : (c1977 a b) = (c686 a b) := tc_sym (p18698 a b)
theorem p18700 : (c696 a b) = (c1972 a b) := tc_sym (p18684 a b)
theorem p18701 : (c696 a b) * TCGen.eval a b TCGen.A = (c5035 a b) := tc_cong a b (p18700 a b) (p17160 a b) rfl
theorem p18702 : (c5035 a b) * TCGen.eval a b TCGen.a = (c696 a b) := tc_inv a b (p18701 a b)
theorem p18703 : (c696 a b) = (c1972 a b) := tc_sym (p18684 a b)
theorem p18704 : (c697 a b) = (c1971 a b) := tc_col a b (p18703 a b) (p2083 a b) (p6129 a b)
theorem p18705 : (c1971 a b) = (c697 a b) := tc_sym (p18704 a b)
theorem p18706 : (c3956 a b) = (c4670 a b) := tc_sym (p18687 a b)
theorem p18707 : (c3956 a b) * TCGen.eval a b TCGen.a = (c4671 a b) := tc_cong a b (p18706 a b) (p16119 a b) rfl
theorem p18708 : (c4671 a b) * TCGen.eval a b TCGen.A = (c3956 a b) := tc_inv a b (p18707 a b)
theorem p18709 : (c2204 a b) = (c4009 a b) := tc_sym (p18690 a b)
theorem p18710 : (c3990 a b) = (c4008 a b) := tc_col a b (p18709 a b) (p13170 a b) (p13238 a b)
theorem p18711 : (c4008 a b) = (c3990 a b) := tc_sym (p18710 a b)
theorem p18712 : (c3951 a b) = (c5042 a b) := tc_sym (p18693 a b)
theorem p18713 : (c4037 a b) = (c5041 a b) := tc_col a b (p18712 a b) (p13366 a b) (p17175 a b)
theorem p18714 : (c5041 a b) = (c4037 a b) := tc_sym (p18713 a b)
theorem p18715 : (c686 a b) = (c1977 a b) := tc_sym (p18699 a b)
theorem p18716 : (c686 a b) * TCGen.eval a b TCGen.A = (c1976 a b) := tc_cong a b (p18715 a b) (p6141 a b) rfl
theorem p18717 : (c1976 a b) * TCGen.eval a b TCGen.a = (c686 a b) := tc_inv a b (p18716 a b)
theorem p18718 : (c697 a b) = (c1971 a b) := tc_sym (p18705 a b)
theorem p18719 : (c697 a b) * TCGen.eval a b TCGen.A = (c1970 a b) := tc_cong a b (p18718 a b) (p6127 a b) rfl
theorem p18720 : (c1970 a b) * TCGen.eval a b TCGen.a = (c697 a b) := tc_inv a b (p18719 a b)
theorem p18721 : (c3990 a b) = (c4008 a b) := tc_sym (p18711 a b)
theorem p18722 : (c3990 a b) * TCGen.eval a b TCGen.A = (c4007 a b) := tc_cong a b (p18721 a b) (p13236 a b) rfl
theorem p18723 : (c4007 a b) * TCGen.eval a b TCGen.a = (c3990 a b) := tc_inv a b (p18722 a b)
theorem p18724 : (c4037 a b) = (c5041 a b) := tc_sym (p18714 a b)
theorem p18725 : (c4037 a b) * TCGen.eval a b TCGen.A = (c5040 a b) := tc_cong a b (p18724 a b) (p17173 a b) rfl
theorem p18727 : (c941 a b) * TCGen.eval a b TCGen.b = (c5176 a b) := rfl
theorem p18728 : (c5176 a b) * TCGen.eval a b TCGen.B = (c941 a b) := tc_inv a b (p18727 a b)
theorem p18729 : (c5176 a b) * TCGen.eval a b TCGen.a = (c5177 a b) := rfl
theorem p18731 : (c5177 a b) * TCGen.eval a b TCGen.a = (c5178 a b) := rfl
theorem p18733 : (c5178 a b) * TCGen.eval a b TCGen.b = (c5179 a b) := rfl
theorem p18735 : (c5179 a b) * TCGen.eval a b TCGen.a = (c5180 a b) := rfl
theorem p18737 : (c5180 a b) * TCGen.eval a b TCGen.a = (c5161 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p299 a b)) (p18631 a b)) (p18727 a b)) (p18729 a b)) (p18731 a b)) (p18733 a b)) (p18735 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p18372 a b)) (p18368 a b)) (p18228 a b)) (p18495 a b)) rfl
theorem p18739 : (c648 a b) * TCGen.eval a b TCGen.A = (c5181 a b) := rfl
theorem p18740 : (c5181 a b) * TCGen.eval a b TCGen.a = (c648 a b) := tc_inv a b (p18739 a b)
theorem p18741 : (c5181 a b) * TCGen.eval a b TCGen.a = (c2025 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p299 a b)) (p301 a b)) (p303 a b)) (p304 a b)) (p18606 a b)) (p18739 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p299 a b)) (p18624 a b)) (p18613 a b)) (p18614 a b)) (p17457 a b)) rfl
theorem p18742 : (c648 a b) = (c2025 a b) := tc_col a b rfl (p18740 a b) (p18741 a b)
theorem p18743 : (c2025 a b) = (c648 a b) := tc_sym (p18742 a b)
theorem p18744 : (c648 a b) = (c2025 a b) := tc_sym (p18743 a b)
theorem p18745 : (c647 a b) = (c2026 a b) := tc_col a b (p18744 a b) (p1941 a b) (p6380 a b)
theorem p18746 : (c2026 a b) = (c647 a b) := tc_sym (p18745 a b)
theorem p18747 : (c648 a b) = (c2025 a b) := tc_sym (p18743 a b)
theorem p18748 : (c648 a b) * TCGen.eval a b TCGen.b = (c943 a b) := tc_cong a b (p18747 a b) (p17458 a b) rfl
theorem p18749 : (c943 a b) * TCGen.eval a b TCGen.B = (c648 a b) := tc_inv a b (p18748 a b)
theorem p18750 : (c647 a b) = (c2026 a b) := tc_sym (p18746 a b)
theorem p18751 : (c647 a b) * TCGen.eval a b TCGen.b = (c1039 a b) := tc_cong a b (p18750 a b) (p6382 a b) rfl
theorem p18752 : (c1039 a b) * TCGen.eval a b TCGen.B = (c647 a b) := tc_inv a b (p18751 a b)
theorem p18753 : (c521 a b) * TCGen.eval a b TCGen.a = (c3039 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p299 a b)) (p18631 a b)) (p18627 a b)) (p995 a b)) (p993 a b)) (p9071 a b)) (p15961 a b)) (p3962 a b)) (p4304 a b)) (p15969 a b)) (p1455 a b)) (p1457 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p18372 a b)) (p18368 a b)) (p18228 a b)) rfl
theorem p18754 : (c3039 a b) * TCGen.eval a b TCGen.A = (c521 a b) := tc_inv a b (p18753 a b)
theorem p18755 : (c5176 a b) * TCGen.eval a b TCGen.A = (c5182 a b) := rfl
theorem p18756 : (c5182 a b) * TCGen.eval a b TCGen.a = (c5176 a b) := tc_inv a b (p18755 a b)
theorem p18757 : (c5177 a b) * TCGen.eval a b TCGen.b = (c5183 a b) := rfl
theorem p18759 : (c5183 a b) * TCGen.eval a b TCGen.A = (c5184 a b) := rfl
theorem p18760 : (c5184 a b) * TCGen.eval a b TCGen.a = (c5183 a b) := tc_inv a b (p18759 a b)
theorem p18761 : (c5183 a b) * TCGen.eval a b TCGen.a = (c5173 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p299 a b)) (p18631 a b)) (p18727 a b)) (p18755 a b)) (p18756 a b)) (p18729 a b)) (p18757 a b)) (p18759 a b)) (p18760 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p299 a b)) (p18624 a b)) (p18613 a b)) (p18302 a b)) (p18301 a b)) (p18594 a b)) rfl
theorem p18763 : (c5176 a b) * TCGen.eval a b TCGen.b = (c5185 a b) := rfl
theorem p18765 : (c5185 a b) * TCGen.eval a b TCGen.a = (c5186 a b) := rfl
theorem p18767 : (c5186 a b) * TCGen.eval a b TCGen.a = (c5187 a b) := rfl
theorem p18769 : (c5187 a b) * TCGen.eval a b TCGen.b = (c5188 a b) := rfl
theorem p18771 : (c5188 a b) * TCGen.eval a b TCGen.b = (c5189 a b) := rfl
theorem p18773 : (c5189 a b) * TCGen.eval a b TCGen.a = (c5190 a b) := rfl
theorem p18774 : (c5190 a b) * TCGen.eval a b TCGen.A = (c5189 a b) := tc_inv a b (p18773 a b)
theorem p18775 : (c5190 a b) * TCGen.eval a b TCGen.a = (c5191 a b) := rfl
theorem p18776 : (c5191 a b) * TCGen.eval a b TCGen.A = (c5190 a b) := tc_inv a b (p18775 a b)
theorem p18777 : (c5191 a b) * TCGen.eval a b TCGen.b = (c5192 a b) := rfl
theorem p18778 : (c5192 a b) * TCGen.eval a b TCGen.B = (c5191 a b) := tc_inv a b (p18777 a b)
theorem p18779 : (c5192 a b) * TCGen.eval a b TCGen.b = (c2544 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p299 a b)) (p18631 a b)) (p18727 a b)) (p18763 a b)) (p18765 a b)) (p18767 a b)) (p18769 a b)) (p18771 a b)) (p18773 a b)) (p18775 a b)) (p18777 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p18372 a b)) (p18374 a b)) (p17871 a b)) (p18177 a b)) rfl
theorem p18780 : (c2544 a b) * TCGen.eval a b TCGen.B = (c5192 a b) := tc_inv a b (p18779 a b)
theorem p18781 : (c3104 a b) * TCGen.eval a b TCGen.A = (c5193 a b) := rfl
theorem p18782 : (c5193 a b) * TCGen.eval a b TCGen.a = (c3104 a b) := tc_inv a b (p18781 a b)
theorem p18784 : (c940 a b) * TCGen.eval a b TCGen.B = (c5194 a b) := rfl
theorem p18785 : (c5194 a b) * TCGen.eval a b TCGen.b = (c940 a b) := tc_inv a b (p18784 a b)
theorem p18786 : (c5194 a b) * TCGen.eval a b TCGen.a = (c5195 a b) := rfl
theorem p18788 : (c5195 a b) * TCGen.eval a b TCGen.a = (c5196 a b) := rfl
theorem p18790 : (c5196 a b) * TCGen.eval a b TCGen.B = (c5197 a b) := rfl
theorem p18792 : (c5197 a b) * TCGen.eval a b TCGen.B = (c5198 a b) := rfl
theorem p18794 : (c5198 a b) * TCGen.eval a b TCGen.a = (c4554 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p299 a b)) (p18631 a b)) (p2810 a b)) (p18784 a b)) (p18786 a b)) (p18788 a b)) (p18790 a b)) (p18792 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p298 a b)) (p17878 a b)) (p17871 a b)) (p18177 a b)) (p8348 a b)) (p15499 a b)) (p15501 a b)) rfl
theorem p18796 : (c650 a b) * TCGen.eval a b TCGen.B = (c5199 a b) := rfl
theorem p18798 : (c5199 a b) * TCGen.eval a b TCGen.a = (c5200 a b) := rfl
theorem p18800 : (c5200 a b) * TCGen.eval a b TCGen.b = (c5201 a b) := rfl
theorem p18802 : (c5201 a b) * TCGen.eval a b TCGen.a = (c5202 a b) := rfl
theorem p18804 : (c5202 a b) * TCGen.eval a b TCGen.B = (c5203 a b) := rfl
theorem p18806 : (c5203 a b) * TCGen.eval a b TCGen.a = (c5204 a b) := rfl
theorem p18808 : (c5204 a b) * TCGen.eval a b TCGen.b = (c5205 a b) := rfl
theorem p18809 : (c5205 a b) * TCGen.eval a b TCGen.B = (c5204 a b) := tc_inv a b (p18808 a b)
theorem p18810 : (c5205 a b) * TCGen.eval a b TCGen.a = (c4628 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p299 a b)) (p301 a b)) (p18603 a b)) (p18796 a b)) (p18798 a b)) (p18800 a b)) (p18802 a b)) (p18804 a b)) (p18806 a b)) (p18808 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p298 a b)) (p18012 a b)) (p1002 a b)) (p8848 a b)) (p17996 a b)) rfl
theorem p18811 : (c4628 a b) * TCGen.eval a b TCGen.A = (c5205 a b) := tc_inv a b (p18810 a b)
theorem p18812 : (c1913 a b) * TCGen.eval a b TCGen.A = (c5206 a b) := rfl
theorem p18813 : (c5206 a b) * TCGen.eval a b TCGen.a = (c1913 a b) := tc_inv a b (p18812 a b)
theorem p18814 : (c5206 a b) * TCGen.eval a b TCGen.b = (c5207 a b) := rfl
theorem p18816 : (c5207 a b) * TCGen.eval a b TCGen.a = (c3784 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p299 a b)) (p301 a b)) (p303 a b)) (p6039 a b)) (p5976 a b)) (p5978 a b)) (p18812 a b)) (p18814 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p18372 a b)) (p1460 a b)) (p1458 a b)) (p1456 a b)) (p8363 a b)) (p12729 a b)) (p12491 a b)) rfl
theorem p18817 : (c3784 a b) * TCGen.eval a b TCGen.A = (c5207 a b) := tc_inv a b (p18816 a b)
theorem p18818 : (c5199 a b) * TCGen.eval a b TCGen.B = (c5208 a b) := rfl
theorem p18820 : (c5208 a b) * TCGen.eval a b TCGen.B = (c651 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p299 a b)) (p18624 a b)) (p18749 a b)) (p18607 a b)) (p18603 a b)) (p18796 a b)) (p18818 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c119 a b)) (p298 a b)) (p17878 a b)) (p18375 a b)) (p18368 a b)) (p18231 a b)) (p8653 a b)) (p2135 a b)) (p18252 a b)) rfl
theorem p18821 : (c651 a b) * TCGen.eval a b TCGen.b = (c5208 a b) := tc_inv a b (p18820 a b)
theorem p18822 : (c723 a b) * TCGen.eval a b TCGen.a = (c122 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c120 a b)) (p18631 a b)) (p18627 a b)) (p18226 a b)) (p2617 a b)) (p4771 a b)) (p18591 a b)) (p10745 a b)) (p2146 a b)) (p2144 a b)) (path_step a b (path_step a b (path_nil a b (c120 a b)) (p301 a b)) (p303 a b)) rfl
theorem p18823 : (c723 a b) = (c4053 a b) := tc_col_i a b (p18822 a b) (p13412 a b) rfl
theorem p18824 : (c4053 a b) = (c723 a b) := tc_sym (p18823 a b)
theorem p18825 : (c723 a b) = (c4053 a b) := tc_sym (p18824 a b)
theorem p18826 : (c723 a b) * TCGen.eval a b TCGen.a = (c122 a b) := tc_cong a b (p18825 a b) (p13411 a b) rfl
theorem p18827 : (c122 a b) * TCGen.eval a b TCGen.A = (c723 a b) := tc_inv a b (p18826 a b)
theorem p18828 : (c723 a b) = (c4053 a b) := tc_sym (p18824 a b)
theorem p18829 : (c724 a b) = (c4052 a b) := tc_col a b (p18828 a b) (p2143 a b) (p13410 a b)
theorem p18830 : (c4052 a b) = (c724 a b) := tc_sym (p18829 a b)
theorem p18831 : (c724 a b) = (c4052 a b) := tc_sym (p18830 a b)
theorem p18832 : (c724 a b) * TCGen.eval a b TCGen.a = (c1594 a b) := tc_cong a b (p18831 a b) (p13408 a b) rfl
theorem p18833 : (c1594 a b) * TCGen.eval a b TCGen.A = (c724 a b) := tc_inv a b (p18832 a b)
theorem p18834 : (c5185 a b) * TCGen.eval a b TCGen.A = (c5209 a b) := rfl
theorem p18835 : (c5209 a b) * TCGen.eval a b TCGen.a = (c5185 a b) := tc_inv a b (p18834 a b)
theorem p18836 : (c5209 a b) * TCGen.eval a b TCGen.a = (c5194 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c120 a b)) (p18631 a b)) (p18727 a b)) (p18755 a b)) (p18756 a b)) (p18763 a b)) (p18834 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c120 a b)) (p18631 a b)) (p2810 a b)) (p2808 a b)) (p2807 a b)) (p18784 a b)) rfl
theorem p18837 : (c5185 a b) = (c5194 a b) := tc_col a b rfl (p18835 a b) (p18836 a b)
theorem p18838 : (c5194 a b) = (c5185 a b) := tc_sym (p18837 a b)
theorem p18839 : (c5185 a b) = (c5194 a b) := tc_sym (p18838 a b)
theorem p18840 : (c5186 a b) = (c5195 a b) := tc_col a b (p18839 a b) (p18765 a b) (p18786 a b)
theorem p18841 : (c5195 a b) = (c5186 a b) := tc_sym (p18840 a b)
theorem p18842 : (c5185 a b) = (c5194 a b) := tc_sym (p18838 a b)
theorem p18843 : (c5185 a b) * TCGen.eval a b TCGen.b = (c940 a b) := tc_cong a b (p18842 a b) (p18785 a b) rfl
theorem p18845 : (c5186 a b) = (c5195 a b) := tc_sym (p18841 a b)
theorem p18846 : (c5187 a b) = (c5196 a b) := tc_col a b (p18845 a b) (p18767 a b) (p18788 a b)
theorem p18847 : (c5196 a b) = (c5187 a b) := tc_sym (p18846 a b)
theorem p18848 : (c5187 a b) = (c5196 a b) := tc_sym (p18847 a b)
theorem p18849 : (c5187 a b) * TCGen.eval a b TCGen.B = (c5197 a b) := tc_cong a b (p18848 a b) (p18790 a b) rfl
theorem p18851 : (c5186 a b) * TCGen.eval a b TCGen.b = (c5210 a b) := rfl
theorem p18853 : (c5210 a b) * TCGen.eval a b TCGen.b = (c5211 a b) := rfl
theorem p18855 : (c5211 a b) * TCGen.eval a b TCGen.a = (c5212 a b) := rfl
theorem p18857 : (c5212 a b) * TCGen.eval a b TCGen.b = (c5213 a b) := rfl
theorem p18859 : (c5213 a b) * TCGen.eval a b TCGen.b = (c5181 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c120 a b)) (p18631 a b)) (p18727 a b)) (p18763 a b)) (p18765 a b)) (p18851 a b)) (p18853 a b)) (p18855 a b)) (p18857 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c120 a b)) (p18624 a b)) (p18749 a b)) (p18739 a b)) rfl
theorem p18871 : (c4653 a b) * TCGen.eval a b TCGen.a = (c5218 a b) := rfl
theorem p18873 : (c5218 a b) * TCGen.eval a b TCGen.b = (c5219 a b) := rfl
theorem p18875 : (c5219 a b) * TCGen.eval a b TCGen.b = (c5220 a b) := rfl
theorem p18877 : (c5220 a b) * TCGen.eval a b TCGen.a = (c5221 a b) := rfl
theorem p18879 : (c5221 a b) * TCGen.eval a b TCGen.a = (c5222 a b) := rfl
theorem p18880 : (c5222 a b) * TCGen.eval a b TCGen.A = (c5221 a b) := tc_inv a b (p18879 a b)
theorem p18881 : (c5222 a b) * TCGen.eval a b TCGen.b = (c5223 a b) := rfl
theorem p18882 : (c5223 a b) * TCGen.eval a b TCGen.B = (c5222 a b) := tc_inv a b (p18881 a b)
theorem p18883 : (c5223 a b) * TCGen.eval a b TCGen.b = (c5224 a b) := rfl
theorem p18884 : (c5224 a b) * TCGen.eval a b TCGen.B = (c5223 a b) := tc_inv a b (p18883 a b)
theorem p18885 : (c5224 a b) * TCGen.eval a b TCGen.a = (c5181 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c120 a b)) (p18631 a b)) (p18627 a b)) (p995 a b)) (p18474 a b)) (p18454 a b)) (p18871 a b)) (p18873 a b)) (p18875 a b)) (p18877 a b)) (p18879 a b)) (p18881 a b)) (p18883 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c120 a b)) (p18624 a b)) (p18749 a b)) (p18739 a b)) rfl
theorem p18886 : (c5181 a b) * TCGen.eval a b TCGen.A = (c5224 a b) := tc_inv a b (p18885 a b)
theorem p18887 : (c749 a b) * TCGen.eval a b TCGen.A = (c5225 a b) := rfl
theorem p18888 : (c5225 a b) * TCGen.eval a b TCGen.a = (c749 a b) := tc_inv a b (p18887 a b)
theorem p18889 : (c1384 a b) * TCGen.eval a b TCGen.a = (c5182 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c120 a b)) (p18631 a b)) (p18627 a b)) (p18226 a b)) (p18222 a b)) (p18223 a b)) (p2617 a b)) (p4557 a b)) (p18887 a b)) (p18888 a b)) (p4560 a b)) (p2167 a b)) (p4575 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c120 a b)) (p18631 a b)) (p18727 a b)) (p18755 a b)) rfl
theorem p18890 : (c225 a b) = (c5182 a b) := tc_col a b rfl (p4576 a b) (p18889 a b)
theorem p18891 : (c5182 a b) = (c225 a b) := tc_sym (p18890 a b)
theorem p18892 : (c225 a b) = (c5182 a b) := tc_sym (p18891 a b)
theorem p18893 : (c224 a b) = (c5176 a b) := tc_col a b (p18892 a b) (p577 a b) (p18756 a b)
theorem p18894 : (c5176 a b) = (c224 a b) := tc_sym (p18893 a b)
theorem p18895 : (c224 a b) = (c5176 a b) := tc_sym (p18894 a b)
theorem p18896 : (c4141 a b) = (c5177 a b) := tc_col a b (p18895 a b) (p14192 a b) (p18729 a b)
theorem p18897 : (c5177 a b) = (c4141 a b) := tc_sym (p18896 a b)
theorem p18898 : (c224 a b) = (c5176 a b) := tc_sym (p18894 a b)
theorem p18899 : (c3525 a b) = (c5185 a b) := tc_col a b (p18898 a b) (p14375 a b) (p18763 a b)
theorem p18900 : (c5185 a b) = (c3525 a b) := tc_sym (p18899 a b)
theorem p18901 : (c224 a b) = (c5176 a b) := tc_sym (p18894 a b)
theorem p18902 : (c223 a b) = (c941 a b) := tc_col a b (p18901 a b) (p575 a b) (p18728 a b)
theorem p18903 : (c941 a b) = (c223 a b) := tc_sym (p18902 a b)
theorem p18904 : (c4141 a b) = (c5177 a b) := tc_sym (p18897 a b)
theorem p18905 : (c4142 a b) = (c5178 a b) := tc_col a b (p18904 a b) (p14194 a b) (p18731 a b)
theorem p18906 : (c5178 a b) = (c4142 a b) := tc_sym (p18905 a b)
theorem p18907 : (c4141 a b) = (c5177 a b) := tc_sym (p18897 a b)
theorem p18908 : (c4179 a b) = (c5183 a b) := tc_col a b (p18907 a b) (p14293 a b) (p18757 a b)
theorem p18909 : (c5183 a b) = (c4179 a b) := tc_sym (p18908 a b)
theorem p18910 : (c3525 a b) = (c5185 a b) := tc_sym (p18900 a b)
theorem p18911 : (c3526 a b) = (c5186 a b) := tc_col a b (p18910 a b) (p11421 a b) (p18765 a b)
theorem p18912 : (c5186 a b) = (c3526 a b) := tc_sym (p18911 a b)
theorem p18916 : (c3525 a b) = (c5185 a b) := tc_sym (p18900 a b)
theorem p18917 : (c3524 a b) = (c940 a b) := tc_col a b (p18916 a b) (p11420 a b) (p18843 a b)
theorem p18918 : (c940 a b) = (c3524 a b) := tc_sym (p18917 a b)
theorem p18919 : (c3524 a b) = (c940 a b) := tc_sym (p18918 a b)
theorem p18920 : (c223 a b) = (c941 a b) := tc_sym (p18903 a b)
theorem p18921 : (c223 a b) * TCGen.eval a b TCGen.a = (c385 a b) := tc_cong a b (p18920 a b) (p18627 a b) rfl
theorem p18922 : (c385 a b) * TCGen.eval a b TCGen.A = (c223 a b) := tc_inv a b (p18921 a b)
theorem p18923 : (c223 a b) = (c941 a b) := tc_sym (p18903 a b)
theorem p18924 : (c222 a b) = (c120 a b) := tc_col a b (p18923 a b) (p573 a b) (p18630 a b)
theorem p18925 : (c120 a b) = (c222 a b) := tc_sym (p18924 a b)
theorem p18926 : (c222 a b) = (c120 a b) := tc_sym (p18925 a b)
theorem p18927 : (c223 a b) = (c941 a b) := tc_sym (p18903 a b)
theorem p18928 : (c223 a b) * TCGen.eval a b TCGen.B = (c940 a b) := tc_cong a b (p18927 a b) (p2810 a b) rfl
theorem p18929 : (c940 a b) * TCGen.eval a b TCGen.b = (c223 a b) := tc_inv a b (p18928 a b)
theorem p18930 : (c4142 a b) = (c5178 a b) := tc_sym (p18906 a b)
theorem p18931 : (c4143 a b) = (c5179 a b) := tc_col a b (p18930 a b) (p14196 a b) (p18733 a b)
theorem p18932 : (c5179 a b) = (c4143 a b) := tc_sym (p18931 a b)
theorem p18933 : (c4179 a b) = (c5183 a b) := tc_sym (p18909 a b)
theorem p18934 : (c2070 a b) = (c5173 a b) := tc_col a b (p18933 a b) (p14295 a b) (p18761 a b)
theorem p18935 : (c5173 a b) = (c2070 a b) := tc_sym (p18934 a b)
theorem p18939 : (c3526 a b) = (c5186 a b) := tc_sym (p18912 a b)
theorem p18940 : (c4291 a b) = (c5187 a b) := tc_col a b (p18939 a b) (p14706 a b) (p18767 a b)
theorem p18941 : (c5187 a b) = (c4291 a b) := tc_sym (p18940 a b)
theorem p18942 : (c3526 a b) = (c5186 a b) := tc_sym (p18912 a b)
theorem p18943 : (c661 a b) = (c5210 a b) := tc_col a b (p18942 a b) (p11423 a b) (p18851 a b)
theorem p18944 : (c5210 a b) = (c661 a b) := tc_sym (p18943 a b)
theorem p18948 : (c940 a b) = (c3524 a b) := tc_sym (p18919 a b)
theorem p18949 : (c1628 a b) = (c3523 a b) := tc_col a b (p18948 a b) (p18636 a b) (p11418 a b)
theorem p18950 : (c3523 a b) = (c1628 a b) := tc_sym (p18949 a b)
theorem p18951 : (c940 a b) = (c3524 a b) := tc_sym (p18919 a b)
theorem p18952 : (c940 a b) * TCGen.eval a b TCGen.B = (c3525 a b) := tc_cong a b (p18951 a b) (p11419 a b) rfl
theorem p18953 : (c3525 a b) * TCGen.eval a b TCGen.b = (c940 a b) := tc_inv a b (p18952 a b)
theorem p18954 : (c120 a b) = (c222 a b) := tc_sym (p18926 a b)
theorem p18955 : (c120 a b) * TCGen.eval a b TCGen.a = (c223 a b) := tc_cong a b (p18954 a b) (p572 a b) rfl
theorem p18956 : (c223 a b) * TCGen.eval a b TCGen.A = (c120 a b) := tc_inv a b (p18955 a b)
theorem p18957 : (c120 a b) = (c222 a b) := tc_sym (p18926 a b)
theorem p18958 : (c121 a b) = (c221 a b) := tc_col a b (p18957 a b) (p301 a b) (p571 a b)
theorem p18959 : (c221 a b) = (c121 a b) := tc_sym (p18958 a b)
theorem p18960 : (c4143 a b) = (c5179 a b) := tc_sym (p18932 a b)
theorem p18961 : (c4144 a b) = (c5180 a b) := tc_col a b (p18960 a b) (p14198 a b) (p18735 a b)
theorem p18962 : (c5180 a b) = (c4144 a b) := tc_sym (p18961 a b)
theorem p18963 : (c2070 a b) = (c5173 a b) := tc_sym (p18935 a b)
theorem p18964 : (c2071 a b) = (c5172 a b) := tc_col a b (p18963 a b) (p6532 a b) (p18523 a b)
theorem p18965 : (c5172 a b) = (c2071 a b) := tc_sym (p18964 a b)
theorem p18966 : (c2070 a b) = (c5173 a b) := tc_sym (p18935 a b)
theorem p18967 : (c2069 a b) = (c5153 a b) := tc_col a b (p18966 a b) (p6531 a b) (p18595 a b)
theorem p18968 : (c5153 a b) = (c2069 a b) := tc_sym (p18967 a b)
theorem p18969 : (c4291 a b) = (c5187 a b) := tc_sym (p18941 a b)
theorem p18970 : (c4683 a b) = (c5188 a b) := tc_col a b (p18969 a b) (p16149 a b) (p18769 a b)
theorem p18971 : (c5188 a b) = (c4683 a b) := tc_sym (p18970 a b)
theorem p18972 : (c4291 a b) = (c5187 a b) := tc_sym (p18941 a b)
theorem p18973 : (c4290 a b) = (c5197 a b) := tc_col a b (p18972 a b) (p14704 a b) (p18849 a b)
theorem p18974 : (c5197 a b) = (c4290 a b) := tc_sym (p18973 a b)
theorem p18975 : (c661 a b) = (c5210 a b) := tc_sym (p18944 a b)
theorem p18976 : (c3988 a b) = (c5211 a b) := tc_col a b (p18975 a b) (p14147 a b) (p18853 a b)
theorem p18977 : (c5211 a b) = (c3988 a b) := tc_sym (p18976 a b)
theorem p18981 : (c1628 a b) = (c3523 a b) := tc_sym (p18950 a b)
theorem p18982 : (c3104 a b) = (c3522 a b) := tc_col a b (p18981 a b) (p10136 a b) (p11416 a b)
theorem p18983 : (c3522 a b) = (c3104 a b) := tc_sym (p18982 a b)
theorem p18984 : (c121 a b) = (c221 a b) := tc_sym (p18959 a b)
theorem p18985 : (c650 a b) = (c220 a b) := tc_col a b (p18984 a b) (p18603 a b) (p569 a b)
theorem p18986 : (c220 a b) = (c650 a b) := tc_sym (p18985 a b)
theorem p18987 : (c650 a b) = (c220 a b) := tc_sym (p18986 a b)
theorem p18988 : (c4144 a b) = (c5180 a b) := tc_sym (p18962 a b)
theorem p18989 : (c4145 a b) = (c5161 a b) := tc_col a b (p18988 a b) (p14200 a b) (p18737 a b)
theorem p18990 : (c5161 a b) = (c4145 a b) := tc_sym (p18989 a b)
theorem p18991 : (c2071 a b) = (c5172 a b) := tc_sym (p18965 a b)
theorem p18992 : (c4266 a b) = (c5171 a b) := tc_col a b (p18991 a b) (p14648 a b) (p18521 a b)
theorem p18993 : (c5171 a b) = (c4266 a b) := tc_sym (p18992 a b)
theorem p18994 : (c2069 a b) = (c5153 a b) := tc_sym (p18968 a b)
theorem p18995 : (c2068 a b) = (c943 a b) := tc_col a b (p18994 a b) (p6529 a b) (p18614 a b)
theorem p18996 : (c943 a b) = (c2068 a b) := tc_sym (p18995 a b)
theorem p18997 : (c2068 a b) = (c943 a b) := tc_sym (p18996 a b)
theorem p18998 : (c2069 a b) = (c5153 a b) := tc_sym (p18968 a b)
theorem p18999 : (c2069 a b) * TCGen.eval a b TCGen.A = (c1084 a b) := tc_cong a b (p18998 a b) (p18302 a b) rfl
theorem p19001 : (c4683 a b) = (c5188 a b) := tc_sym (p18971 a b)
theorem p19002 : (c4683 a b) * TCGen.eval a b TCGen.b = (c5189 a b) := tc_cong a b (p19001 a b) (p18771 a b) rfl
theorem p19004 : (c4290 a b) = (c5197 a b) := tc_sym (p18974 a b)
theorem p19005 : (c4290 a b) * TCGen.eval a b TCGen.B = (c5198 a b) := tc_cong a b (p19004 a b) (p18792 a b) rfl
theorem p19007 : (c3988 a b) = (c5211 a b) := tc_sym (p18977 a b)
theorem p19008 : (c4013 a b) = (c5212 a b) := tc_col a b (p19007 a b) (p14140 a b) (p18855 a b)
theorem p19009 : (c5212 a b) = (c4013 a b) := tc_sym (p19008 a b)
theorem p19013 : (c3104 a b) = (c3522 a b) := tc_sym (p18983 a b)
theorem p19014 : (c5193 a b) = (c3521 a b) := tc_col a b (p19013 a b) (p18781 a b) (p11414 a b)
theorem p19015 : (c3521 a b) = (c5193 a b) := tc_sym (p19014 a b)
theorem p19016 : (c5193 a b) = (c3521 a b) := tc_sym (p19015 a b)
theorem p19017 : (c220 a b) = (c650 a b) := tc_sym (p18987 a b)
theorem p19018 : (c220 a b) * TCGen.eval a b TCGen.a = (c723 a b) := tc_cong a b (p19017 a b) (p18264 a b) rfl
theorem p19019 : (c723 a b) * TCGen.eval a b TCGen.A = (c220 a b) := tc_inv a b (p19018 a b)
theorem p19020 : (c220 a b) = (c650 a b) := tc_sym (p18987 a b)
theorem p19021 : (c220 a b) * TCGen.eval a b TCGen.A = (c121 a b) := tc_cong a b (p19020 a b) (p18604 a b) rfl
theorem p19022 : (c121 a b) * TCGen.eval a b TCGen.a = (c220 a b) := tc_inv a b (p19021 a b)
theorem p19023 : (c220 a b) = (c650 a b) := tc_sym (p18987 a b)
theorem p19024 : (c788 a b) = (c651 a b) := tc_col a b (p19023 a b) (p4631 a b) (p1946 a b)
theorem p19025 : (c651 a b) = (c788 a b) := tc_sym (p19024 a b)
theorem p19026 : (c788 a b) = (c651 a b) := tc_sym (p19025 a b)
theorem p19027 : (c220 a b) = (c650 a b) := tc_sym (p18987 a b)
theorem p19028 : (c219 a b) = (c5199 a b) := tc_col a b (p19027 a b) (p567 a b) (p18796 a b)
theorem p19029 : (c5199 a b) = (c219 a b) := tc_sym (p19028 a b)
theorem p19030 : (c4145 a b) = (c5161 a b) := tc_sym (p18990 a b)
theorem p19031 : (c4145 a b) * TCGen.eval a b TCGen.b = (c3039 a b) := tc_cong a b (p19030 a b) (p18494 a b) rfl
theorem p19032 : (c3039 a b) * TCGen.eval a b TCGen.B = (c4145 a b) := tc_inv a b (p19031 a b)
theorem p19033 : (c4145 a b) = (c5161 a b) := tc_sym (p18990 a b)
theorem p19034 : (c4145 a b) * TCGen.eval a b TCGen.B = (c5160 a b) := tc_cong a b (p19033 a b) (p18493 a b) rfl
theorem p19036 : (c4266 a b) = (c5171 a b) := tc_sym (p18993 a b)
theorem p19037 : (c4265 a b) = (c5170 a b) := tc_col a b (p19036 a b) (p14646 a b) (p18519 a b)
theorem p19038 : (c5170 a b) = (c4265 a b) := tc_sym (p19037 a b)
theorem p19039 : (c943 a b) = (c2068 a b) := tc_sym (p18997 a b)
theorem p19040 : (c943 a b) * TCGen.eval a b TCGen.A = (c2069 a b) := tc_cong a b (p19039 a b) (p6528 a b) rfl
theorem p19042 : (c943 a b) = (c2068 a b) := tc_sym (p18997 a b)
theorem p19043 : (c648 a b) = (c2067 a b) := tc_col a b (p19042 a b) (p18749 a b) (p6527 a b)
theorem p19044 : (c2067 a b) = (c648 a b) := tc_sym (p19043 a b)
theorem p19045 : (c4013 a b) = (c5212 a b) := tc_sym (p19009 a b)
theorem p19046 : (c1636 a b) = (c5213 a b) := tc_col a b (p19045 a b) (p13249 a b) (p18857 a b)
theorem p19047 : (c5213 a b) = (c1636 a b) := tc_sym (p19046 a b)
theorem p19051 : (c3521 a b) = (c5193 a b) := tc_sym (p19016 a b)
theorem p19052 : (c3521 a b) * TCGen.eval a b TCGen.a = (c3104 a b) := tc_cong a b (p19051 a b) (p18782 a b) rfl
theorem p19053 : (c3104 a b) * TCGen.eval a b TCGen.A = (c3521 a b) := tc_inv a b (p19052 a b)
theorem p19054 : (c651 a b) = (c788 a b) := tc_sym (p19026 a b)
theorem p19055 : (c720 a b) = (c789 a b) := tc_col a b (p19054 a b) (p18251 a b) (p2319 a b)
theorem p19056 : (c789 a b) = (c720 a b) := tc_sym (p19055 a b)
theorem p19057 : (c651 a b) = (c788 a b) := tc_sym (p19026 a b)
theorem p19058 : (c5208 a b) = (c787 a b) := tc_col a b (p19057 a b) (p18821 a b) (p2318 a b)
theorem p19059 : (c787 a b) = (c5208 a b) := tc_sym (p19058 a b)
theorem p19060 : (c5208 a b) = (c787 a b) := tc_sym (p19059 a b)
theorem p19061 : (c651 a b) = (c788 a b) := tc_sym (p19026 a b)
theorem p19062 : (c651 a b) * TCGen.eval a b TCGen.B = (c220 a b) := tc_cong a b (p19061 a b) (p4630 a b) rfl
theorem p19063 : (c220 a b) * TCGen.eval a b TCGen.b = (c651 a b) := tc_inv a b (p19062 a b)
theorem p19064 : (c219 a b) = (c5199 a b) := tc_sym (p19029 a b)
theorem p19065 : (c1207 a b) = (c5200 a b) := tc_col a b (p19064 a b) (p3628 a b) (p18798 a b)
theorem p19066 : (c5200 a b) = (c1207 a b) := tc_sym (p19065 a b)
theorem p19067 : (c4265 a b) = (c5170 a b) := tc_sym (p19038 a b)
theorem p19068 : (c4265 a b) * TCGen.eval a b TCGen.B = (c5169 a b) := tc_cong a b (p19067 a b) (p18517 a b) rfl
theorem p19070 : (c648 a b) = (c2067 a b) := tc_sym (p19044 a b)
theorem p19071 : (c5181 a b) = (c2066 a b) := tc_col a b (p19070 a b) (p18739 a b) (p6525 a b)
theorem p19072 : (c2066 a b) = (c5181 a b) := tc_sym (p19071 a b)
theorem p19073 : (c5181 a b) = (c2066 a b) := tc_sym (p19072 a b)
theorem p19074 : (c1636 a b) = (c5213 a b) := tc_sym (p19047 a b)
theorem p19075 : (c1996 a b) = (c5181 a b) := tc_col a b (p19074 a b) (p6187 a b) (p18859 a b)
theorem p19076 : (c1996 a b) = (c2066 a b) := tc_trans (p19075 a b) (p19073 a b)
theorem p19077 : (c2066 a b) = (c1996 a b) := tc_sym (p19076 a b)
theorem p19078 : (c5181 a b) = (c1996 a b) := tc_trans (p19073 a b) (p19077 a b)
theorem p19079 : (c720 a b) = (c789 a b) := tc_sym (p19056 a b)
theorem p19080 : (c853 a b) = (c790 a b) := tc_col a b (p19079 a b) (p18245 a b) (p2321 a b)
theorem p19081 : (c790 a b) = (c853 a b) := tc_sym (p19080 a b)
theorem p19082 : (c853 a b) = (c790 a b) := tc_sym (p19081 a b)
theorem p19083 : (c787 a b) = (c5208 a b) := tc_sym (p19060 a b)
theorem p19084 : (c787 a b) * TCGen.eval a b TCGen.B = (c651 a b) := tc_cong a b (p19083 a b) (p18820 a b) rfl
theorem p19085 : (c651 a b) * TCGen.eval a b TCGen.b = (c787 a b) := tc_inv a b (p19084 a b)
theorem p19086 : (c1207 a b) = (c5200 a b) := tc_sym (p19066 a b)
theorem p19087 : (c1543 a b) = (c5201 a b) := tc_col a b (p19086 a b) (p4710 a b) (p18800 a b)
theorem p19088 : (c5201 a b) = (c1543 a b) := tc_sym (p19087 a b)
theorem p19089 : (c1996 a b) = (c5181 a b) := tc_sym (p19078 a b)
theorem p19090 : (c1995 a b) = (c648 a b) := tc_col a b (p19089 a b) (p6185 a b) (p18740 a b)
theorem p19091 : (c648 a b) = (c1995 a b) := tc_sym (p19090 a b)
theorem p19092 : (c1995 a b) = (c648 a b) := tc_sym (p19091 a b)
theorem p19093 : (c1996 a b) = (c5181 a b) := tc_sym (p19078 a b)
theorem p19094 : (c1996 a b) * TCGen.eval a b TCGen.A = (c5224 a b) := tc_cong a b (p19093 a b) (p18886 a b) rfl
theorem p19095 : (c5224 a b) * TCGen.eval a b TCGen.a = (c1996 a b) := tc_inv a b (p19094 a b)
theorem p19096 : (c1996 a b) = (c2066 a b) := tc_sym (p19077 a b)
theorem p19097 : (c4710 a b) = (c1265 a b) := tc_col a b (p19096 a b) (p16214 a b) (p6523 a b)
theorem p19098 : (c1265 a b) = (c4710 a b) := tc_sym (p19097 a b)
theorem p19099 : (c4710 a b) = (c1265 a b) := tc_sym (p19098 a b)
theorem p19100 : (c790 a b) = (c853 a b) := tc_sym (p19082 a b)
theorem p19101 : (c790 a b) * TCGen.eval a b TCGen.a = (c522 a b) := tc_cong a b (p19100 a b) (p18369 a b) rfl
theorem p19102 : (c522 a b) * TCGen.eval a b TCGen.A = (c790 a b) := tc_inv a b (p19101 a b)
theorem p19103 : (c790 a b) = (c853 a b) := tc_sym (p19082 a b)
theorem p19104 : (c791 a b) = (c3039 a b) := tc_col a b (p19103 a b) (p2323 a b) (p18228 a b)
theorem p19105 : (c3039 a b) = (c791 a b) := tc_sym (p19104 a b)
theorem p19106 : (c790 a b) = (c853 a b) := tc_sym (p19082 a b)
theorem p19107 : (c790 a b) * TCGen.eval a b TCGen.b = (c894 a b) := tc_cong a b (p19106 a b) (p18231 a b) rfl
theorem p19108 : (c894 a b) * TCGen.eval a b TCGen.B = (c790 a b) := tc_inv a b (p19107 a b)
theorem p19109 : (c790 a b) = (c853 a b) := tc_sym (p19082 a b)
theorem p19110 : (c790 a b) * TCGen.eval a b TCGen.B = (c720 a b) := tc_cong a b (p19109 a b) (p18246 a b) rfl
theorem p19111 : (c720 a b) * TCGen.eval a b TCGen.b = (c790 a b) := tc_inv a b (p19110 a b)
theorem p19112 : (c1543 a b) = (c5201 a b) := tc_sym (p19088 a b)
theorem p19113 : (c1543 a b) * TCGen.eval a b TCGen.a = (c5202 a b) := tc_cong a b (p19112 a b) (p18802 a b) rfl
theorem p19114 : (c5202 a b) * TCGen.eval a b TCGen.A = (c1543 a b) := tc_inv a b (p19113 a b)
theorem p19115 : (c648 a b) = (c1995 a b) := tc_sym (p19092 a b)
theorem p19116 : (c648 a b) * TCGen.eval a b TCGen.A = (c1996 a b) := tc_cong a b (p19115 a b) (p6184 a b) rfl
theorem p19117 : (c1996 a b) * TCGen.eval a b TCGen.a = (c648 a b) := tc_inv a b (p19116 a b)
theorem p19118 : (c648 a b) = (c1995 a b) := tc_sym (p19092 a b)
theorem p19119 : (c121 a b) = (c1994 a b) := tc_col a b (p19118 a b) (p18607 a b) (p6183 a b)
theorem p19120 : (c1994 a b) = (c121 a b) := tc_sym (p19119 a b)
theorem p19121 : (c1265 a b) = (c4710 a b) := tc_sym (p19099 a b)
theorem p19122 : (c1264 a b) = (c4724 a b) := tc_col a b (p19121 a b) (p3775 a b) (p16256 a b)
theorem p19123 : (c4724 a b) = (c1264 a b) := tc_sym (p19122 a b)
theorem p19124 : (c1265 a b) = (c4710 a b) := tc_sym (p19099 a b)
theorem p19125 : (c3463 a b) = (c4709 a b) := tc_col a b (p19124 a b) (p11176 a b) (p16212 a b)
theorem p19126 : (c4709 a b) = (c3463 a b) := tc_sym (p19125 a b)
theorem p19127 : (c1265 a b) = (c4710 a b) := tc_sym (p19099 a b)
theorem p19128 : (c1265 a b) * TCGen.eval a b TCGen.B = (c1996 a b) := tc_cong a b (p19127 a b) (p16213 a b) rfl
theorem p19129 : (c1996 a b) * TCGen.eval a b TCGen.b = (c1265 a b) := tc_inv a b (p19128 a b)
theorem p19130 : (c791 a b) = (c3039 a b) := tc_sym (p19105 a b)
theorem p19131 : (c791 a b) * TCGen.eval a b TCGen.A = (c521 a b) := tc_cong a b (p19130 a b) (p18754 a b) rfl
theorem p19132 : (c521 a b) * TCGen.eval a b TCGen.a = (c791 a b) := tc_inv a b (p19131 a b)
theorem p19133 : (c791 a b) = (c3039 a b) := tc_sym (p19105 a b)
theorem p19134 : (c791 a b) * TCGen.eval a b TCGen.b = (c3038 a b) := tc_cong a b (p19133 a b) (p9968 a b) rfl
theorem p19135 : (c3038 a b) * TCGen.eval a b TCGen.B = (c791 a b) := tc_inv a b (p19134 a b)
theorem p19136 : (c791 a b) = (c3039 a b) := tc_sym (p19105 a b)
theorem p19137 : (c792 a b) = (c4145 a b) := tc_col a b (p19136 a b) (p2325 a b) (p19032 a b)
theorem p19138 : (c4145 a b) = (c792 a b) := tc_sym (p19137 a b)
theorem p19139 : (c121 a b) = (c1994 a b) := tc_sym (p19120 a b)
theorem p19140 : (c122 a b) = (c1993 a b) := tc_col a b (p19139 a b) (p303 a b) (p6181 a b)
theorem p19141 : (c1993 a b) = (c122 a b) := tc_sym (p19140 a b)
theorem p19142 : (c1264 a b) = (c4724 a b) := tc_sym (p19123 a b)
theorem p19143 : (c1207 a b) = (c4172 a b) := tc_col a b (p19142 a b) (p3773 a b) (p16254 a b)
theorem p19144 : (c4172 a b) = (c1207 a b) := tc_sym (p19143 a b)
theorem p19145 : (c3463 a b) = (c4709 a b) := tc_sym (p19126 a b)
theorem p19146 : (c3438 a b) = (c4708 a b) := tc_col a b (p19145 a b) (p11174 a b) (p16210 a b)
theorem p19147 : (c4708 a b) = (c3438 a b) := tc_sym (p19146 a b)
theorem p19148 : (c792 a b) = (c4145 a b) := tc_sym (p19138 a b)
theorem p19149 : (c599 a b) = (c4146 a b) := tc_col a b (p19148 a b) (p2327 a b) (p14202 a b)
theorem p19150 : (c4146 a b) = (c599 a b) := tc_sym (p19149 a b)
theorem p19151 : (c792 a b) = (c4145 a b) := tc_sym (p19138 a b)
theorem p19152 : (c792 a b) * TCGen.eval a b TCGen.A = (c4144 a b) := tc_cong a b (p19151 a b) (p14201 a b) rfl
theorem p19153 : (c4144 a b) * TCGen.eval a b TCGen.a = (c792 a b) := tc_inv a b (p19152 a b)
theorem p19154 : (c792 a b) = (c4145 a b) := tc_sym (p19138 a b)
theorem p19155 : (c4166 a b) = (c5160 a b) := tc_col a b (p19154 a b) (p14263 a b) (p19034 a b)
theorem p19156 : (c5160 a b) = (c4166 a b) := tc_sym (p19155 a b)
theorem p19157 : (c122 a b) = (c1993 a b) := tc_sym (p19141 a b)
theorem p19158 : (c1911 a b) = (c1992 a b) := tc_col a b (p19157 a b) (p6039 a b) (p6179 a b)
theorem p19159 : (c1992 a b) = (c1911 a b) := tc_sym (p19158 a b)
theorem p19160 : (c1207 a b) = (c4172 a b) := tc_sym (p19144 a b)
theorem p19161 : (c219 a b) = (c4171 a b) := tc_col a b (p19160 a b) (p3629 a b) (p14275 a b)
theorem p19162 : (c4171 a b) = (c219 a b) := tc_sym (p19161 a b)
theorem p19163 : (c1207 a b) = (c4172 a b) := tc_sym (p19144 a b)
theorem p19164 : (c1543 a b) = (c4173 a b) := tc_col a b (p19163 a b) (p4710 a b) (p14276 a b)
theorem p19165 : (c4173 a b) = (c1543 a b) := tc_sym (p19164 a b)
theorem p19166 : (c3438 a b) = (c4708 a b) := tc_sym (p19147 a b)
theorem p19167 : (c955 a b) = (c4707 a b) := tc_col a b (p19166 a b) (p11091 a b) (p16208 a b)
theorem p19168 : (c4707 a b) = (c955 a b) := tc_sym (p19167 a b)
theorem p19169 : (c599 a b) = (c4146 a b) := tc_sym (p19150 a b)
theorem p19170 : (c596 a b) = (c761 a b) := tc_col a b (p19169 a b) (p1819 a b) (p14204 a b)
theorem p19171 : (c761 a b) = (c596 a b) := tc_sym (p19170 a b)
theorem p19172 : (c4166 a b) = (c5160 a b) := tc_sym (p19156 a b)
theorem p19173 : (c4166 a b) * TCGen.eval a b TCGen.A = (c5159 a b) := tc_cong a b (p19172 a b) (p18491 a b) rfl
theorem p19174 : (c5159 a b) * TCGen.eval a b TCGen.a = (c4166 a b) := tc_inv a b (p19173 a b)
theorem p19175 : (c1911 a b) = (c1992 a b) := tc_sym (p19159 a b)
theorem p19176 : (c1912 a b) = (c1991 a b) := tc_col a b (p19175 a b) (p5976 a b) (p6177 a b)
theorem p19177 : (c1991 a b) = (c1912 a b) := tc_sym (p19176 a b)
theorem p19178 : (c219 a b) = (c4171 a b) := tc_sym (p19162 a b)
theorem p19179 : (c220 a b) = (c4170 a b) := tc_col a b (p19178 a b) (p566 a b) (p14273 a b)
theorem p19180 : (c4170 a b) = (c220 a b) := tc_sym (p19179 a b)
theorem p19181 : (c1543 a b) = (c4173 a b) := tc_sym (p19165 a b)
theorem p19182 : (c5202 a b) = (c4789 a b) := tc_col a b (p19181 a b) (p19113 a b) (p16449 a b)
theorem p19183 : (c4789 a b) = (c5202 a b) := tc_sym (p19182 a b)
theorem p19184 : (c5202 a b) = (c4789 a b) := tc_sym (p19183 a b)
theorem p19185 : (c1543 a b) = (c4173 a b) := tc_sym (p19165 a b)
theorem p19186 : (c1544 a b) = (c4039 a b) := tc_col a b (p19185 a b) (p4712 a b) (p14278 a b)
theorem p19187 : (c4039 a b) = (c1544 a b) := tc_sym (p19186 a b)
theorem p19188 : (c1543 a b) = (c4173 a b) := tc_sym (p19165 a b)
theorem p19189 : (c1543 a b) * TCGen.eval a b TCGen.b = (c4722 a b) := tc_cong a b (p19188 a b) (p16247 a b) rfl
theorem p19190 : (c4722 a b) * TCGen.eval a b TCGen.B = (c1543 a b) := tc_inv a b (p19189 a b)
theorem p19191 : (c955 a b) = (c4707 a b) := tc_sym (p19168 a b)
theorem p19192 : (c1248 a b) = (c3526 a b) := tc_col a b (p19191 a b) (p3732 a b) (p16206 a b)
theorem p19193 : (c3526 a b) = (c1248 a b) := tc_sym (p19192 a b)
theorem p19194 : (c596 a b) = (c761 a b) := tc_sym (p19171 a b)
theorem p19195 : (c806 a b) = (c690 a b) := tc_col a b (p19194 a b) (p2382 a b) (p2242 a b)
theorem p19196 : (c690 a b) = (c806 a b) := tc_sym (p19195 a b)
theorem p19197 : (c806 a b) = (c690 a b) := tc_sym (p19196 a b)
theorem p19198 : (c596 a b) = (c761 a b) := tc_sym (p19171 a b)
theorem p19199 : (c597 a b) = (c760 a b) := tc_col a b (p19198 a b) (p1812 a b) (p2241 a b)
theorem p19200 : (c760 a b) = (c597 a b) := tc_sym (p19199 a b)
theorem p19201 : (c1912 a b) = (c1991 a b) := tc_sym (p19177 a b)
theorem p19202 : (c1912 a b) * TCGen.eval a b TCGen.B = (c950 a b) := tc_cong a b (p19201 a b) (p6175 a b) rfl
theorem p19203 : (c950 a b) * TCGen.eval a b TCGen.b = (c1912 a b) := tc_inv a b (p19202 a b)
theorem p19204 : (c220 a b) = (c4170 a b) := tc_sym (p19180 a b)
theorem p19205 : (c723 a b) = (c4169 a b) := tc_col a b (p19204 a b) (p19018 a b) (p14271 a b)
theorem p19206 : (c4169 a b) = (c723 a b) := tc_sym (p19205 a b)
theorem p19207 : (c4789 a b) = (c5202 a b) := tc_sym (p19184 a b)
theorem p19208 : (c4789 a b) * TCGen.eval a b TCGen.A = (c1543 a b) := tc_cong a b (p19207 a b) (p19114 a b) rfl
theorem p19209 : (c1543 a b) * TCGen.eval a b TCGen.a = (c4789 a b) := tc_inv a b (p19208 a b)
theorem p19210 : (c4789 a b) = (c5202 a b) := tc_sym (p19184 a b)
theorem p19211 : (c4797 a b) = (c5203 a b) := tc_col a b (p19210 a b) (p16468 a b) (p18804 a b)
theorem p19212 : (c5203 a b) = (c4797 a b) := tc_sym (p19211 a b)
theorem p19213 : (c1544 a b) = (c4039 a b) := tc_sym (p19187 a b)
theorem p19214 : (c1544 a b) * TCGen.eval a b TCGen.A = (c4432 a b) := tc_cong a b (p19213 a b) (p17945 a b) rfl
theorem p19215 : (c4432 a b) * TCGen.eval a b TCGen.a = (c1544 a b) := tc_inv a b (p19214 a b)
theorem p19216 : (c1544 a b) = (c4039 a b) := tc_sym (p19187 a b)
theorem p19217 : (c1545 a b) = (c4021 a b) := tc_col a b (p19216 a b) (p4714 a b) (p13372 a b)
theorem p19218 : (c4021 a b) = (c1545 a b) := tc_sym (p19217 a b)
theorem p19219 : (c1544 a b) = (c4039 a b) := tc_sym (p19187 a b)
theorem p19220 : (c1544 a b) * TCGen.eval a b TCGen.B = (c620 a b) := tc_cong a b (p19219 a b) (p13373 a b) rfl
theorem p19221 : (c620 a b) * TCGen.eval a b TCGen.b = (c1544 a b) := tc_inv a b (p19220 a b)
theorem p19222 : (c1248 a b) = (c3526 a b) := tc_sym (p19193 a b)
theorem p19223 : (c1248 a b) * TCGen.eval a b TCGen.a = (c4291 a b) := tc_cong a b (p19222 a b) (p14706 a b) rfl
theorem p19224 : (c4291 a b) * TCGen.eval a b TCGen.A = (c1248 a b) := tc_inv a b (p19223 a b)
theorem p19225 : (c1248 a b) = (c3526 a b) := tc_sym (p19193 a b)
theorem p19226 : (c1249 a b) = (c3525 a b) := tc_col a b (p19225 a b) (p3734 a b) (p11422 a b)
theorem p19227 : (c3525 a b) = (c1249 a b) := tc_sym (p19226 a b)
theorem p19228 : (c1248 a b) = (c3526 a b) := tc_sym (p19193 a b)
theorem p19229 : (c1248 a b) * TCGen.eval a b TCGen.b = (c661 a b) := tc_cong a b (p19228 a b) (p11423 a b) rfl
theorem p19230 : (c661 a b) * TCGen.eval a b TCGen.B = (c1248 a b) := tc_inv a b (p19229 a b)
theorem p19231 : (c690 a b) = (c806 a b) := tc_sym (p19197 a b)
theorem p19232 : (c512 a b) = (c807 a b) := tc_col a b (p19231 a b) (p2067 a b) (p2384 a b)
theorem p19233 : (c807 a b) = (c512 a b) := tc_sym (p19232 a b)
theorem p19234 : (c690 a b) = (c806 a b) := tc_sym (p19197 a b)
theorem p19235 : (c690 a b) * TCGen.eval a b TCGen.A = (c596 a b) := tc_cong a b (p19234 a b) (p2383 a b) rfl
theorem p19236 : (c596 a b) * TCGen.eval a b TCGen.a = (c690 a b) := tc_inv a b (p19235 a b)
theorem p19237 : (c690 a b) = (c806 a b) := tc_sym (p19197 a b)
theorem p19238 : (c700 a b) = (c1968 a b) := tc_col a b (p19237 a b) (p2092 a b) (p6120 a b)
theorem p19239 : (c1968 a b) = (c700 a b) := tc_sym (p19238 a b)
theorem p19240 : (c690 a b) = (c806 a b) := tc_sym (p19197 a b)
theorem p19241 : (c689 a b) = (c1974 a b) := tc_col a b (p19240 a b) (p2066 a b) (p6134 a b)
theorem p19242 : (c1974 a b) = (c689 a b) := tc_sym (p19241 a b)
theorem p19243 : (c597 a b) = (c760 a b) := tc_sym (p19200 a b)
theorem p19244 : (c3368 a b) = (c759 a b) := tc_col a b (p19243 a b) (p10899 a b) (p2239 a b)
theorem p19245 : (c759 a b) = (c3368 a b) := tc_sym (p19244 a b)
theorem p19246 : (c3368 a b) = (c759 a b) := tc_sym (p19245 a b)
theorem p19247 : (c723 a b) = (c4169 a b) := tc_sym (p19206 a b)
theorem p19248 : (c723 a b) * TCGen.eval a b TCGen.B = (c4168 a b) := tc_cong a b (p19247 a b) (p14269 a b) rfl
theorem p19249 : (c4168 a b) * TCGen.eval a b TCGen.b = (c723 a b) := tc_inv a b (p19248 a b)
theorem p19250 : (c4797 a b) = (c5203 a b) := tc_sym (p19212 a b)
theorem p19251 : (c4797 a b) * TCGen.eval a b TCGen.a = (c5204 a b) := tc_cong a b (p19250 a b) (p18806 a b) rfl
theorem p19253 : (c1545 a b) = (c4021 a b) := tc_sym (p19218 a b)
theorem p19254 : (c1546 a b) = (c4022 a b) := tc_col a b (p19253 a b) (p4716 a b) (p13331 a b)
theorem p19255 : (c4022 a b) = (c1546 a b) := tc_sym (p19254 a b)
theorem p19256 : (c1545 a b) = (c4021 a b) := tc_sym (p19218 a b)
theorem p19257 : (c1545 a b) * TCGen.eval a b TCGen.A = (c4701 a b) := tc_cong a b (p19256 a b) (p16192 a b) rfl
theorem p19258 : (c4701 a b) * TCGen.eval a b TCGen.a = (c1545 a b) := tc_inv a b (p19257 a b)
theorem p19259 : (c1545 a b) = (c4021 a b) := tc_sym (p19218 a b)
theorem p19260 : (c1545 a b) * TCGen.eval a b TCGen.b = (c680 a b) := tc_cong a b (p19259 a b) (p13330 a b) rfl
theorem p19261 : (c680 a b) * TCGen.eval a b TCGen.B = (c1545 a b) := tc_inv a b (p19260 a b)
theorem p19262 : (c1249 a b) = (c3525 a b) := tc_sym (p19227 a b)
theorem p19263 : (c1249 a b) * TCGen.eval a b TCGen.A = (c4195 a b) := tc_cong a b (p19262 a b) (p14371 a b) rfl
theorem p19264 : (c4195 a b) * TCGen.eval a b TCGen.a = (c1249 a b) := tc_inv a b (p19263 a b)
theorem p19265 : (c1249 a b) = (c3525 a b) := tc_sym (p19227 a b)
theorem p19266 : (c1249 a b) * TCGen.eval a b TCGen.b = (c940 a b) := tc_cong a b (p19265 a b) (p18953 a b) rfl
theorem p19267 : (c940 a b) * TCGen.eval a b TCGen.B = (c1249 a b) := tc_inv a b (p19266 a b)
theorem p19268 : (c1249 a b) = (c3525 a b) := tc_sym (p19227 a b)
theorem p19269 : (c1250 a b) = (c224 a b) := tc_col a b (p19268 a b) (p3736 a b) (p14374 a b)
theorem p19270 : (c224 a b) = (c1250 a b) := tc_sym (p19269 a b)
theorem p19271 : (c1250 a b) = (c224 a b) := tc_sym (p19270 a b)
theorem p19272 : (c512 a b) = (c807 a b) := tc_sym (p19233 a b)
theorem p19273 : (c673 a b) = (c808 a b) := tc_col a b (p19272 a b) (p2020 a b) (p2386 a b)
theorem p19274 : (c808 a b) = (c673 a b) := tc_sym (p19273 a b)
theorem p19275 : (c512 a b) = (c807 a b) := tc_sym (p19233 a b)
theorem p19276 : (c511 a b) = (c4189 a b) := tc_col a b (p19275 a b) (p1436 a b) (p14350 a b)
theorem p19277 : (c4189 a b) = (c511 a b) := tc_sym (p19276 a b)
theorem p19278 : (c700 a b) = (c1968 a b) := tc_sym (p19239 a b)
theorem p19279 : (c699 a b) = (c1969 a b) := tc_col a b (p19278 a b) (p2090 a b) (p6122 a b)
theorem p19280 : (c1969 a b) = (c699 a b) := tc_sym (p19279 a b)
theorem p19281 : (c689 a b) = (c1974 a b) := tc_sym (p19242 a b)
theorem p19282 : (c688 a b) = (c1975 a b) := tc_col a b (p19281 a b) (p2064 a b) (p6136 a b)
theorem p19283 : (c1975 a b) = (c688 a b) := tc_sym (p19282 a b)
theorem p19284 : (c759 a b) = (c3368 a b) := tc_sym (p19246 a b)
theorem p19285 : (c759 a b) * TCGen.eval a b TCGen.a = (c597 a b) := tc_cong a b (p19284 a b) (p10898 a b) rfl
theorem p19286 : (c597 a b) * TCGen.eval a b TCGen.A = (c759 a b) := tc_inv a b (p19285 a b)
theorem p19290 : (c759 a b) = (c3368 a b) := tc_sym (p19246 a b)
theorem p19291 : (c759 a b) * TCGen.eval a b TCGen.b = (c3481 a b) := tc_cong a b (p19290 a b) (p11222 a b) rfl
theorem p19292 : (c3481 a b) * TCGen.eval a b TCGen.B = (c759 a b) := tc_inv a b (p19291 a b)
theorem p19293 : (c759 a b) = (c3368 a b) := tc_sym (p19246 a b)
theorem p19294 : (c759 a b) * TCGen.eval a b TCGen.B = (c3322 a b) := tc_cong a b (p19293 a b) (p10895 a b) rfl
theorem p19295 : (c3322 a b) * TCGen.eval a b TCGen.b = (c759 a b) := tc_inv a b (p19294 a b)
theorem p19296 : (c1546 a b) = (c4022 a b) := tc_sym (p19255 a b)
theorem p19297 : (c1546 a b) * TCGen.eval a b TCGen.a = (c4772 a b) := tc_cong a b (p19296 a b) (p16377 a b) rfl
theorem p19298 : (c4772 a b) * TCGen.eval a b TCGen.A = (c1546 a b) := tc_inv a b (p19297 a b)
theorem p19299 : (c1546 a b) = (c4022 a b) := tc_sym (p19255 a b)
theorem p19300 : (c1547 a b) = (c4023 a b) := tc_col a b (p19299 a b) (p4718 a b) (p13333 a b)
theorem p19301 : (c4023 a b) = (c1547 a b) := tc_sym (p19300 a b)
theorem p19302 : (c1546 a b) = (c4022 a b) := tc_sym (p19255 a b)
theorem p19303 : (c1546 a b) * TCGen.eval a b TCGen.B = (c4716 a b) := tc_cong a b (p19302 a b) (p16230 a b) rfl
theorem p19304 : (c4716 a b) * TCGen.eval a b TCGen.b = (c1546 a b) := tc_inv a b (p19303 a b)
theorem p19305 : (c224 a b) = (c1250 a b) := tc_sym (p19271 a b)
theorem p19306 : (c4141 a b) = (c1251 a b) := tc_col a b (p19305 a b) (p14192 a b) (p3738 a b)
theorem p19307 : (c1251 a b) = (c4141 a b) := tc_sym (p19306 a b)
theorem p19308 : (c4141 a b) = (c1251 a b) := tc_sym (p19307 a b)
theorem p19309 : (c224 a b) = (c1250 a b) := tc_sym (p19271 a b)
theorem p19310 : (c224 a b) * TCGen.eval a b TCGen.b = (c1249 a b) := tc_cong a b (p19309 a b) (p3737 a b) rfl
theorem p19311 : (c1249 a b) * TCGen.eval a b TCGen.B = (c224 a b) := tc_inv a b (p19310 a b)
theorem p19312 : (c673 a b) = (c808 a b) := tc_sym (p19274 a b)
theorem p19313 : (c797 a b) = (c809 a b) := tc_col a b (p19312 a b) (p2339 a b) (p2388 a b)
theorem p19314 : (c809 a b) = (c797 a b) := tc_sym (p19313 a b)
theorem p19315 : (c511 a b) = (c4189 a b) := tc_sym (p19277 a b)
theorem p19316 : (c4178 a b) = (c4190 a b) := tc_col a b (p19315 a b) (p14290 a b) (p14352 a b)
theorem p19317 : (c4190 a b) = (c4178 a b) := tc_sym (p19316 a b)
theorem p19318 : (c699 a b) = (c1969 a b) := tc_sym (p19280 a b)
theorem p19319 : (c699 a b) * TCGen.eval a b TCGen.a = (c1970 a b) := tc_cong a b (p19318 a b) (p6124 a b) rfl
theorem p19320 : (c1970 a b) * TCGen.eval a b TCGen.A = (c699 a b) := tc_inv a b (p19319 a b)
theorem p19321 : (c688 a b) = (c1975 a b) := tc_sym (p19283 a b)
theorem p19322 : (c688 a b) * TCGen.eval a b TCGen.a = (c1976 a b) := tc_cong a b (p19321 a b) (p6138 a b) rfl
theorem p19323 : (c1976 a b) * TCGen.eval a b TCGen.A = (c688 a b) := tc_inv a b (p19322 a b)
theorem p19324 : (c1547 a b) = (c4023 a b) := tc_sym (p19301 a b)
theorem p19325 : (c1547 a b) * TCGen.eval a b TCGen.a = (c4024 a b) := tc_cong a b (p19324 a b) (p13335 a b) rfl
theorem p19326 : (c4024 a b) * TCGen.eval a b TCGen.A = (c1547 a b) := tc_inv a b (p19325 a b)
theorem p19327 : (c1547 a b) = (c4023 a b) := tc_sym (p19301 a b)
theorem p19328 : (c1547 a b) * TCGen.eval a b TCGen.b = (c4769 a b) := tc_cong a b (p19327 a b) (p16369 a b) rfl
theorem p19329 : (c4769 a b) * TCGen.eval a b TCGen.B = (c1547 a b) := tc_inv a b (p19328 a b)
theorem p19330 : (c1251 a b) = (c4141 a b) := tc_sym (p19308 a b)
theorem p19331 : (c1251 a b) * TCGen.eval a b TCGen.a = (c4142 a b) := tc_cong a b (p19330 a b) (p14194 a b) rfl
theorem p19333 : (c1251 a b) = (c4141 a b) := tc_sym (p19308 a b)
theorem p19334 : (c1251 a b) * TCGen.eval a b TCGen.A = (c224 a b) := tc_cong a b (p19333 a b) (p14193 a b) rfl
theorem p19335 : (c224 a b) * TCGen.eval a b TCGen.a = (c1251 a b) := tc_inv a b (p19334 a b)
theorem p19336 : (c1251 a b) = (c4141 a b) := tc_sym (p19308 a b)
theorem p19337 : (c1252 a b) = (c4179 a b) := tc_col a b (p19336 a b) (p3740 a b) (p14293 a b)
theorem p19338 : (c4179 a b) = (c1252 a b) := tc_sym (p19337 a b)
theorem p19339 : (c797 a b) = (c809 a b) := tc_sym (p19314 a b)
theorem p19340 : (c797 a b) * TCGen.eval a b TCGen.a = (c810 a b) := tc_cong a b (p19339 a b) (p2390 a b) rfl
theorem p19341 : (c810 a b) * TCGen.eval a b TCGen.A = (c797 a b) := tc_inv a b (p19340 a b)
theorem p19342 : (c4178 a b) = (c4190 a b) := tc_sym (p19317 a b)
theorem p19343 : (c4178 a b) * TCGen.eval a b TCGen.a = (c4191 a b) := tc_cong a b (p19342 a b) (p14354 a b) rfl
theorem p19345 : (c4178 a b) = (c4190 a b) := tc_sym (p19317 a b)
theorem p19346 : (c4178 a b) * TCGen.eval a b TCGen.b = (c4310 a b) := tc_cong a b (p19345 a b) (p14753 a b) rfl
theorem p19347 : (c4310 a b) * TCGen.eval a b TCGen.B = (c4178 a b) := tc_inv a b (p19346 a b)
theorem p19348 : (c4178 a b) = (c4190 a b) := tc_sym (p19317 a b)
theorem p19349 : (c4178 a b) * TCGen.eval a b TCGen.B = (c4411 a b) := tc_cong a b (p19348 a b) (p15073 a b) rfl
theorem p19351 : (c1252 a b) = (c4179 a b) := tc_sym (p19338 a b)
theorem p19352 : (c1252 a b) * TCGen.eval a b TCGen.a = (c2070 a b) := tc_cong a b (p19351 a b) (p14295 a b) rfl
theorem p19353 : (c2070 a b) * TCGen.eval a b TCGen.A = (c1252 a b) := tc_inv a b (p19352 a b)
theorem p19357 : (c5218 a b) * TCGen.eval a b TCGen.B = (c5226 a b) := rfl
theorem p19358 : (c5226 a b) * TCGen.eval a b TCGen.b = (c5218 a b) := tc_inv a b (p19357 a b)
theorem p19359 : (c5226 a b) * TCGen.eval a b TCGen.B = (c5227 a b) := rfl
theorem p19361 : (c5227 a b) * TCGen.eval a b TCGen.a = (c5228 a b) := rfl
theorem p19363 : (c5228 a b) * TCGen.eval a b TCGen.a = (c5229 a b) := rfl
theorem p19364 : (c5229 a b) * TCGen.eval a b TCGen.A = (c5228 a b) := tc_inv a b (p19363 a b)
theorem p19365 : (c5229 a b) * TCGen.eval a b TCGen.B = (c5230 a b) := rfl
theorem p19366 : (c5230 a b) * TCGen.eval a b TCGen.b = (c5229 a b) := tc_inv a b (p19365 a b)
theorem p19367 : (c5230 a b) * TCGen.eval a b TCGen.B = (c5224 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c120 a b)) (p18955 a b)) (p18921 a b)) (p18226 a b)) (p18537 a b)) (p18454 a b)) (p18871 a b)) (p19357 a b)) (p19359 a b)) (p19361 a b)) (p19363 a b)) (p19365 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c120 a b)) (p301 a b)) (p18606 a b)) (p19116 a b)) (p19094 a b)) rfl
theorem p19368 : (c5224 a b) * TCGen.eval a b TCGen.b = (c5230 a b) := tc_inv a b (p19367 a b)
theorem p19369 : (c1251 a b) * TCGen.eval a b TCGen.B = (c5231 a b) := rfl
theorem p19371 : (c5231 a b) * TCGen.eval a b TCGen.a = (c5232 a b) := rfl
theorem p19373 : (c5232 a b) * TCGen.eval a b TCGen.b = (c5233 a b) := rfl
theorem p19375 : (c5233 a b) * TCGen.eval a b TCGen.a = (c5234 a b) := rfl
theorem p19377 : (c5234 a b) * TCGen.eval a b TCGen.B = (c5235 a b) := rfl
theorem p19379 : (c5235 a b) * TCGen.eval a b TCGen.a = (c5236 a b) := rfl
theorem p19381 : (c5236 a b) * TCGen.eval a b TCGen.b = (c3900 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c120 a b)) (p18955 a b)) (p574 a b)) (p19335 a b)) (p19369 a b)) (p19371 a b)) (p19373 a b)) (p19375 a b)) (p19377 a b)) (p19379 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c120 a b)) (p301 a b)) (p303 a b)) (p305 a b)) (p1177 a b)) (p10449 a b)) (p12873 a b)) rfl
theorem p19382 : (c3900 a b) * TCGen.eval a b TCGen.B = (c5236 a b) := tc_inv a b (p19381 a b)
theorem p19383 : (c4196 a b) * TCGen.eval a b TCGen.b = (c5237 a b) := rfl
theorem p19385 : (c5237 a b) * TCGen.eval a b TCGen.A = (c5238 a b) := rfl
theorem p19387 : (c5238 a b) * TCGen.eval a b TCGen.b = (c5239 a b) := rfl
theorem p19389 : (c5239 a b) * TCGen.eval a b TCGen.a = (c5240 a b) := rfl
theorem p19390 : (c5240 a b) * TCGen.eval a b TCGen.A = (c5239 a b) := tc_inv a b (p19389 a b)
theorem p19391 : (c5240 a b) * TCGen.eval a b TCGen.b = (c2357 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c120 a b)) (p18955 a b)) (p574 a b)) (p576 a b)) (p2168 a b)) (p14376 a b)) (p19383 a b)) (p19385 a b)) (p19387 a b)) (p19389 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c120 a b)) (p18624 a b)) (p2815 a b)) (p18079 a b)) (p18040 a b)) (p6756 a b)) (p7576 a b)) rfl
theorem p19392 : (c2357 a b) * TCGen.eval a b TCGen.B = (c5240 a b) := tc_inv a b (p19391 a b)
theorem p19408 : (c1252 a b) * TCGen.eval a b TCGen.b = (c5247 a b) := rfl
theorem p19409 : (c5247 a b) * TCGen.eval a b TCGen.B = (c1252 a b) := tc_inv a b (p19408 a b)
theorem p19411 : (c1594 a b) * TCGen.eval a b TCGen.a = (c3319 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p19022 a b)) (p19018 a b)) (p2143 a b)) (p18832 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p302 a b)) (p300 a b)) (p18070 a b)) (p18226 a b)) (p18222 a b)) (p18586 a b)) (p18591 a b)) rfl
theorem p19412 : (c3319 a b) * TCGen.eval a b TCGen.A = (c1594 a b) := tc_inv a b (p19411 a b)
theorem p19413 : (c4254 a b) * TCGen.eval a b TCGen.B = (c5224 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p19022 a b)) (p19018 a b)) (p19248 a b)) (p14601 a b)) (p14603 a b)) (p14605 a b)) (p14607 a b)) (p14609 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p18606 a b)) (p19116 a b)) (p19094 a b)) rfl
theorem p19414 : (c4254 a b) = (c5230 a b) := tc_col_i a b (p19413 a b) (p19368 a b) rfl
theorem p19415 : (c5230 a b) = (c4254 a b) := tc_sym (p19414 a b)
theorem p19416 : (c4254 a b) = (c5230 a b) := tc_sym (p19415 a b)
theorem p19417 : (c4254 a b) * TCGen.eval a b TCGen.b = (c5229 a b) := tc_cong a b (p19416 a b) (p19366 a b) rfl
theorem p19419 : (c4254 a b) = (c5230 a b) := tc_sym (p19415 a b)
theorem p19420 : (c4254 a b) * TCGen.eval a b TCGen.B = (c5224 a b) := tc_cong a b (p19419 a b) (p19367 a b) rfl
theorem p19421 : (c5224 a b) * TCGen.eval a b TCGen.b = (c4254 a b) := tc_inv a b (p19420 a b)
theorem p19422 : (c581 a b) * TCGen.eval a b TCGen.b = (c121 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p19022 a b)) (p19063 a b)) (p19085 a b)) (p2316 a b)) (p4621 a b)) (p4159 a b)) (p1635 a b)) (p3929 a b)) (p4724 a b)) (p1683 a b)) (p1685 a b)) (path_nil a b (c121 a b)) rfl
theorem p19423 : (c581 a b) = (c120 a b) := tc_col_i a b (p19422 a b) (p302 a b) rfl
theorem p19424 : (c120 a b) = (c581 a b) := tc_sym (p19423 a b)
theorem p19425 : (c581 a b) = (c120 a b) := tc_sym (p19424 a b)
theorem p19426 : (c120 a b) = (c581 a b) := tc_sym (p19425 a b)
theorem p19427 : (c119 a b) = (c582 a b) := tc_col a b (p19426 a b) (p300 a b) (p1687 a b)
theorem p19428 : (c582 a b) = (c119 a b) := tc_sym (p19427 a b)
theorem p19429 : (c120 a b) = (c581 a b) := tc_sym (p19425 a b)
theorem p19430 : (c943 a b) = (c580 a b) := tc_col a b (p19429 a b) (p18624 a b) (p1686 a b)
theorem p19431 : (c580 a b) = (c943 a b) := tc_sym (p19430 a b)
theorem p19432 : (c943 a b) = (c580 a b) := tc_sym (p19431 a b)
theorem p19433 : (c119 a b) = (c582 a b) := tc_sym (p19428 a b)
theorem p19434 : (c522 a b) = (c583 a b) := tc_col a b (p19433 a b) (p18372 a b) (p1689 a b)
theorem p19435 : (c583 a b) = (c522 a b) := tc_sym (p19434 a b)
theorem p19436 : (c580 a b) = (c943 a b) := tc_sym (p19432 a b)
theorem p19437 : (c580 a b) * TCGen.eval a b TCGen.a = (c944 a b) := tc_cong a b (p19436 a b) (p2815 a b) rfl
theorem p19438 : (c944 a b) * TCGen.eval a b TCGen.A = (c580 a b) := tc_inv a b (p19437 a b)
theorem p19439 : (c580 a b) = (c943 a b) := tc_sym (p19432 a b)
theorem p19440 : (c579 a b) = (c2069 a b) := tc_col a b (p19439 a b) (p1684 a b) (p19040 a b)
theorem p19441 : (c2069 a b) = (c579 a b) := tc_sym (p19440 a b)
theorem p19442 : (c580 a b) = (c943 a b) := tc_sym (p19432 a b)
theorem p19443 : (c580 a b) * TCGen.eval a b TCGen.b = (c120 a b) := tc_cong a b (p19442 a b) (p18625 a b) rfl
theorem p19444 : (c120 a b) * TCGen.eval a b TCGen.B = (c580 a b) := tc_inv a b (p19443 a b)
theorem p19445 : (c580 a b) = (c943 a b) := tc_sym (p19432 a b)
theorem p19446 : (c580 a b) * TCGen.eval a b TCGen.B = (c648 a b) := tc_cong a b (p19445 a b) (p18749 a b) rfl
theorem p19447 : (c648 a b) * TCGen.eval a b TCGen.b = (c580 a b) := tc_inv a b (p19446 a b)
theorem p19448 : (c522 a b) = (c583 a b) := tc_sym (p19435 a b)
theorem p19449 : (c521 a b) = (c584 a b) := tc_col a b (p19448 a b) (p1460 a b) (p1691 a b)
theorem p19450 : (c584 a b) = (c521 a b) := tc_sym (p19449 a b)
theorem p19451 : (c579 a b) = (c2069 a b) := tc_sym (p19441 a b)
theorem p19452 : (c2583 a b) = (c1084 a b) := tc_col a b (p19451 a b) (p8447 a b) (p18999 a b)
theorem p19453 : (c1084 a b) = (c2583 a b) := tc_sym (p19452 a b)
theorem p19454 : (c2583 a b) = (c1084 a b) := tc_sym (p19453 a b)
theorem p19458 : (c579 a b) = (c2069 a b) := tc_sym (p19441 a b)
theorem p19459 : (c1317 a b) = (c2070 a b) := tc_col a b (p19458 a b) (p4725 a b) (p6530 a b)
theorem p19460 : (c2070 a b) = (c1317 a b) := tc_sym (p19459 a b)
theorem p19461 : (c521 a b) = (c584 a b) := tc_sym (p19450 a b)
theorem p19462 : (c791 a b) = (c1503 a b) := tc_col a b (p19461 a b) (p19132 a b) (p10875 a b)
theorem p19463 : (c1503 a b) = (c791 a b) := tc_sym (p19462 a b)
theorem p19464 : (c521 a b) = (c584 a b) := tc_sym (p19450 a b)
theorem p19465 : (c521 a b) * TCGen.eval a b TCGen.b = (c585 a b) := tc_cong a b (p19464 a b) (p1693 a b) rfl
theorem p19466 : (c585 a b) * TCGen.eval a b TCGen.B = (c521 a b) := tc_inv a b (p19465 a b)
theorem p19467 : (c521 a b) = (c584 a b) := tc_sym (p19450 a b)
theorem p19468 : (c520 a b) = (c1505 a b) := tc_col a b (p19467 a b) (p1458 a b) (p10878 a b)
theorem p19469 : (c1505 a b) = (c520 a b) := tc_sym (p19468 a b)
theorem p19470 : (c1084 a b) = (c2583 a b) := tc_sym (p19454 a b)
theorem p19471 : (c1084 a b) * TCGen.eval a b TCGen.a = (c579 a b) := tc_cong a b (p19470 a b) (p8446 a b) rfl
theorem p19472 : (c579 a b) * TCGen.eval a b TCGen.A = (c1084 a b) := tc_inv a b (p19471 a b)
theorem p19473 : (c1084 a b) = (c2583 a b) := tc_sym (p19454 a b)
theorem p19474 : (c1729 a b) = (c2582 a b) := tc_col a b (p19473 a b) (p18105 a b) (p8445 a b)
theorem p19475 : (c2582 a b) = (c1729 a b) := tc_sym (p19474 a b)
theorem p19476 : (c1084 a b) = (c2583 a b) := tc_sym (p19454 a b)
theorem p19477 : (c1083 a b) = (c3387 a b) := tc_col a b (p19476 a b) (p3207 a b) (p10940 a b)
theorem p19478 : (c3387 a b) = (c1083 a b) := tc_sym (p19477 a b)
theorem p19482 : (c1317 a b) = (c2070 a b) := tc_sym (p19460 a b)
theorem p19483 : (c1317 a b) * TCGen.eval a b TCGen.a = (c2071 a b) := tc_cong a b (p19482 a b) (p6532 a b) rfl
theorem p19484 : (c2071 a b) * TCGen.eval a b TCGen.A = (c1317 a b) := tc_inv a b (p19483 a b)
theorem p19485 : (c1317 a b) = (c2070 a b) := tc_sym (p19460 a b)
theorem p19486 : (c1318 a b) = (c1252 a b) := tc_col a b (p19485 a b) (p3931 a b) (p19353 a b)
theorem p19487 : (c1252 a b) = (c1318 a b) := tc_sym (p19486 a b)
theorem p19488 : (c1318 a b) = (c1252 a b) := tc_sym (p19487 a b)
theorem p19492 : (c791 a b) = (c1503 a b) := tc_sym (p19463 a b)
theorem p19493 : (c3038 a b) = (c3490 a b) := tc_col a b (p19492 a b) (p19134 a b) (p11246 a b)
theorem p19494 : (c3490 a b) = (c3038 a b) := tc_sym (p19493 a b)
theorem p19495 : (c791 a b) = (c1503 a b) := tc_sym (p19463 a b)
theorem p19496 : (c792 a b) = (c1502 a b) := tc_col a b (p19495 a b) (p2325 a b) (p4528 a b)
theorem p19497 : (c1502 a b) = (c792 a b) := tc_sym (p19496 a b)
theorem p19498 : (c520 a b) = (c1505 a b) := tc_sym (p19469 a b)
theorem p19499 : (c520 a b) * TCGen.eval a b TCGen.a = (c1330 a b) := tc_cong a b (p19498 a b) (p4533 a b) rfl
theorem p19500 : (c1330 a b) * TCGen.eval a b TCGen.A = (c520 a b) := tc_inv a b (p19499 a b)
theorem p19501 : (c520 a b) = (c1505 a b) := tc_sym (p19469 a b)
theorem p19502 : (c520 a b) * TCGen.eval a b TCGen.B = (c971 a b) := tc_cong a b (p19501 a b) (p10866 a b) rfl
theorem p19503 : (c971 a b) * TCGen.eval a b TCGen.b = (c520 a b) := tc_inv a b (p19502 a b)
theorem p19504 : (c1729 a b) = (c2582 a b) := tc_sym (p19475 a b)
theorem p19505 : (c1729 a b) * TCGen.eval a b TCGen.A = (c2581 a b) := tc_cong a b (p19504 a b) (p8443 a b) rfl
theorem p19507 : (c1083 a b) = (c3387 a b) := tc_sym (p19478 a b)
theorem p19508 : (c1083 a b) * TCGen.eval a b TCGen.a = (c1205 a b) := tc_cong a b (p19507 a b) (p10942 a b) rfl
theorem p19509 : (c1205 a b) * TCGen.eval a b TCGen.A = (c1083 a b) := tc_inv a b (p19508 a b)
theorem p19513 : (c1252 a b) = (c1318 a b) := tc_sym (p19488 a b)
theorem p19514 : (c1252 a b) * TCGen.eval a b TCGen.a = (c1317 a b) := tc_cong a b (p19513 a b) (p3932 a b) rfl
theorem p19515 : (c1317 a b) * TCGen.eval a b TCGen.A = (c1252 a b) := tc_inv a b (p19514 a b)
theorem p19516 : (c1252 a b) = (c1318 a b) := tc_sym (p19488 a b)
theorem p19517 : (c5247 a b) = (c2716 a b) := tc_col a b (p19516 a b) (p19408 a b) (p9763 a b)
theorem p19518 : (c2716 a b) = (c5247 a b) := tc_sym (p19517 a b)
theorem p19519 : (c5247 a b) = (c2716 a b) := tc_sym (p19518 a b)
theorem p19520 : (c1252 a b) = (c1318 a b) := tc_sym (p19488 a b)
theorem p19521 : (c1251 a b) = (c307 a b) := tc_col a b (p19520 a b) (p3741 a b) (p9774 a b)
theorem p19522 : (c307 a b) = (c1251 a b) := tc_sym (p19521 a b)
theorem p19523 : (c1251 a b) = (c307 a b) := tc_sym (p19522 a b)
theorem p19524 : (c3038 a b) = (c3490 a b) := tc_sym (p19494 a b)
theorem p19525 : (c3038 a b) * TCGen.eval a b TCGen.a = (c3491 a b) := tc_cong a b (p19524 a b) (p11248 a b) rfl
theorem p19527 : (c792 a b) = (c1502 a b) := tc_sym (p19497 a b)
theorem p19528 : (c4144 a b) = (c1382 a b) := tc_col a b (p19527 a b) (p19152 a b) (p8593 a b)
theorem p19529 : (c1382 a b) = (c4144 a b) := tc_sym (p19528 a b)
theorem p19530 : (c4144 a b) = (c1382 a b) := tc_sym (p19529 a b)
theorem p19534 : (c2716 a b) = (c5247 a b) := tc_sym (p19519 a b)
theorem p19535 : (c2716 a b) * TCGen.eval a b TCGen.B = (c1252 a b) := tc_cong a b (p19534 a b) (p19409 a b) rfl
theorem p19536 : (c1252 a b) * TCGen.eval a b TCGen.b = (c2716 a b) := tc_inv a b (p19535 a b)
theorem p19537 : (c307 a b) = (c1251 a b) := tc_sym (p19523 a b)
theorem p19538 : (c1320 a b) = (c4142 a b) := tc_col a b (p19537 a b) (p9770 a b) (p19331 a b)
theorem p19539 : (c4142 a b) = (c1320 a b) := tc_sym (p19538 a b)
theorem p19540 : (c307 a b) = (c1251 a b) := tc_sym (p19523 a b)
theorem p19541 : (c308 a b) = (c224 a b) := tc_col a b (p19540 a b) (p808 a b) (p19334 a b)
theorem p19542 : (c224 a b) = (c308 a b) := tc_sym (p19541 a b)
theorem p19543 : (c308 a b) = (c224 a b) := tc_sym (p19542 a b)
theorem p19544 : (c307 a b) = (c1251 a b) := tc_sym (p19523 a b)
theorem p19545 : (c307 a b) * TCGen.eval a b TCGen.b = (c1252 a b) := tc_cong a b (p19544 a b) (p3740 a b) rfl
theorem p19546 : (c1252 a b) * TCGen.eval a b TCGen.B = (c307 a b) := tc_inv a b (p19545 a b)
theorem p19547 : (c307 a b) = (c1251 a b) := tc_sym (p19523 a b)
theorem p19548 : (c306 a b) = (c5231 a b) := tc_col a b (p19547 a b) (p807 a b) (p19369 a b)
theorem p19549 : (c5231 a b) = (c306 a b) := tc_sym (p19548 a b)
theorem p19550 : (c1382 a b) = (c4144 a b) := tc_sym (p19530 a b)
theorem p19551 : (c1382 a b) * TCGen.eval a b TCGen.a = (c792 a b) := tc_cong a b (p19550 a b) (p19153 a b) rfl
theorem p19552 : (c792 a b) * TCGen.eval a b TCGen.A = (c1382 a b) := tc_inv a b (p19551 a b)
theorem p19553 : (c1382 a b) = (c4144 a b) := tc_sym (p19530 a b)
theorem p19554 : (c1383 a b) = (c4143 a b) := tc_col a b (p19553 a b) (p4137 a b) (p14199 a b)
theorem p19555 : (c4143 a b) = (c1383 a b) := tc_sym (p19554 a b)
theorem p19559 : (c1320 a b) = (c4142 a b) := tc_sym (p19539 a b)
theorem p19560 : (c1321 a b) = (c4143 a b) := tc_col a b (p19559 a b) (p3937 a b) (p14196 a b)
theorem p19561 : (c1321 a b) = (c1383 a b) := tc_trans (p19560 a b) (p19555 a b)
theorem p19562 : (c1383 a b) = (c1321 a b) := tc_sym (p19561 a b)
theorem p19563 : (c224 a b) = (c308 a b) := tc_sym (p19543 a b)
theorem p19564 : (c224 a b) * TCGen.eval a b TCGen.a = (c307 a b) := tc_cong a b (p19563 a b) (p809 a b) rfl
theorem p19565 : (c307 a b) * TCGen.eval a b TCGen.A = (c224 a b) := tc_inv a b (p19564 a b)
theorem p19566 : (c224 a b) = (c308 a b) := tc_sym (p19543 a b)
theorem p19567 : (c223 a b) = (c309 a b) := tc_col a b (p19566 a b) (p575 a b) (p810 a b)
theorem p19568 : (c309 a b) = (c223 a b) := tc_sym (p19567 a b)
theorem p19569 : (c306 a b) = (c5231 a b) := tc_sym (p19549 a b)
theorem p19570 : (c2656 a b) = (c5232 a b) := tc_col a b (p19569 a b) (p8823 a b) (p19371 a b)
theorem p19571 : (c5232 a b) = (c2656 a b) := tc_sym (p19570 a b)
theorem p19572 : (c1321 a b) = (c1383 a b) := tc_sym (p19562 a b)
theorem p19573 : (c1321 a b) * TCGen.eval a b TCGen.a = (c1382 a b) := tc_cong a b (p19572 a b) (p4138 a b) rfl
theorem p19574 : (c1382 a b) * TCGen.eval a b TCGen.A = (c1321 a b) := tc_inv a b (p19573 a b)
theorem p19575 : (c1321 a b) = (c1383 a b) := tc_sym (p19562 a b)
theorem p19576 : (c1321 a b) * TCGen.eval a b TCGen.b = (c2872 a b) := tc_cong a b (p19575 a b) (p9447 a b) rfl
theorem p19577 : (c2872 a b) * TCGen.eval a b TCGen.B = (c1321 a b) := tc_inv a b (p19576 a b)
theorem p19578 : (c1321 a b) = (c1383 a b) := tc_sym (p19562 a b)
theorem p19579 : (c1320 a b) = (c1384 a b) := tc_col a b (p19578 a b) (p3938 a b) (p4139 a b)
theorem p19580 : (c1384 a b) = (c1320 a b) := tc_sym (p19579 a b)
theorem p19581 : (c223 a b) = (c309 a b) := tc_sym (p19568 a b)
theorem p19582 : (c385 a b) = (c310 a b) := tc_col a b (p19581 a b) (p18921 a b) (p812 a b)
theorem p19583 : (c310 a b) = (c385 a b) := tc_sym (p19582 a b)
theorem p19584 : (c385 a b) = (c310 a b) := tc_sym (p19583 a b)
theorem p19585 : (c2656 a b) = (c5232 a b) := tc_sym (p19571 a b)
theorem p19586 : (c2965 a b) = (c5233 a b) := tc_col a b (p19585 a b) (p9726 a b) (p19373 a b)
theorem p19587 : (c5233 a b) = (c2965 a b) := tc_sym (p19586 a b)
theorem p19588 : (c1320 a b) = (c1384 a b) := tc_sym (p19580 a b)
theorem p19589 : (c1320 a b) * TCGen.eval a b TCGen.a = (c225 a b) := tc_cong a b (p19588 a b) (p4576 a b) rfl
theorem p19590 : (c225 a b) * TCGen.eval a b TCGen.A = (c1320 a b) := tc_inv a b (p19589 a b)
theorem p19591 : (c310 a b) = (c385 a b) := tc_sym (p19584 a b)
theorem p19592 : (c310 a b) * TCGen.eval a b TCGen.a = (c119 a b) := tc_cong a b (p19591 a b) (p18069 a b) rfl
theorem p19593 : (c119 a b) * TCGen.eval a b TCGen.A = (c310 a b) := tc_inv a b (p19592 a b)
theorem p19594 : (c310 a b) = (c385 a b) := tc_sym (p19584 a b)
theorem p19595 : (c310 a b) * TCGen.eval a b TCGen.A = (c223 a b) := tc_cong a b (p19594 a b) (p18922 a b) rfl
theorem p19596 : (c223 a b) * TCGen.eval a b TCGen.a = (c310 a b) := tc_inv a b (p19595 a b)
theorem p19597 : (c310 a b) = (c385 a b) := tc_sym (p19584 a b)
theorem p19598 : (c311 a b) = (c384 a b) := tc_col a b (p19597 a b) (p814 a b) (p995 a b)
theorem p19599 : (c384 a b) = (c311 a b) := tc_sym (p19598 a b)
theorem p19600 : (c310 a b) = (c385 a b) := tc_sym (p19584 a b)
theorem p19601 : (c310 a b) * TCGen.eval a b TCGen.B = (c899 a b) := tc_cong a b (p19600 a b) (p18226 a b) rfl
theorem p19602 : (c899 a b) * TCGen.eval a b TCGen.b = (c310 a b) := tc_inv a b (p19601 a b)
theorem p19603 : (c2965 a b) = (c5233 a b) := tc_sym (p19587 a b)
theorem p19604 : (c2965 a b) * TCGen.eval a b TCGen.a = (c5234 a b) := tc_cong a b (p19603 a b) (p19375 a b) rfl
theorem p19605 : (c5234 a b) * TCGen.eval a b TCGen.A = (c2965 a b) := tc_inv a b (p19604 a b)
theorem p19606 : (c311 a b) = (c384 a b) := tc_sym (p19599 a b)
theorem p19607 : (c311 a b) * TCGen.eval a b TCGen.a = (c383 a b) := tc_cong a b (p19606 a b) (p993 a b) rfl
theorem p19608 : (c383 a b) * TCGen.eval a b TCGen.A = (c311 a b) := tc_inv a b (p19607 a b)
theorem p19609 : (c311 a b) = (c384 a b) := tc_sym (p19599 a b)
theorem p19610 : (c312 a b) = (c2826 a b) := tc_col a b (p19609 a b) (p816 a b) (p18478 a b)
theorem p19611 : (c2826 a b) = (c312 a b) := tc_sym (p19610 a b)
theorem p19612 : (c311 a b) = (c384 a b) := tc_sym (p19599 a b)
theorem p19613 : (c311 a b) * TCGen.eval a b TCGen.b = (c2828 a b) := tc_cong a b (p19612 a b) (p18474 a b) rfl
theorem p19614 : (c2828 a b) * TCGen.eval a b TCGen.B = (c311 a b) := tc_inv a b (p19613 a b)
theorem p19615 : (c312 a b) = (c2826 a b) := tc_sym (p19611 a b)
theorem p19616 : (c1330 a b) = (c2825 a b) := tc_col a b (p19615 a b) (p3962 a b) (p9305 a b)
theorem p19617 : (c2825 a b) = (c1330 a b) := tc_sym (p19616 a b)
theorem p19618 : (c312 a b) = (c2826 a b) := tc_sym (p19611 a b)
theorem p19619 : (c313 a b) = (c5092 a b) := tc_col a b (p19618 a b) (p818 a b) (p18480 a b)
theorem p19620 : (c5092 a b) = (c313 a b) := tc_sym (p19619 a b)
theorem p19621 : (c1330 a b) = (c2825 a b) := tc_sym (p19617 a b)
theorem p19622 : (c1433 a b) = (c2824 a b) := tc_col a b (p19621 a b) (p4304 a b) (p9303 a b)
theorem p19623 : (c2824 a b) = (c1433 a b) := tc_sym (p19622 a b)
theorem p19624 : (c313 a b) = (c5092 a b) := tc_sym (p19620 a b)
theorem p19625 : (c1216 a b) = (c5091 a b) := tc_col a b (p19624 a b) (p3655 a b) (p17357 a b)
theorem p19626 : (c5091 a b) = (c1216 a b) := tc_sym (p19625 a b)
theorem p19627 : (c1433 a b) = (c2824 a b) := tc_sym (p19623 a b)
theorem p19628 : (c1433 a b) * TCGen.eval a b TCGen.B = (c2649 a b) := tc_cong a b (p19627 a b) (p9301 a b) rfl
theorem p19629 : (c2649 a b) * TCGen.eval a b TCGen.b = (c1433 a b) := tc_inv a b (p19628 a b)
theorem p19630 : (c1216 a b) = (c5091 a b) := tc_sym (p19626 a b)
theorem p19631 : (c3384 a b) = (c5090 a b) := tc_col a b (p19630 a b) (p10933 a b) (p17355 a b)
theorem p19632 : (c5090 a b) = (c3384 a b) := tc_sym (p19631 a b)
theorem p19633 : (c3384 a b) = (c5090 a b) := tc_sym (p19632 a b)
theorem p19634 : (c3384 a b) * TCGen.eval a b TCGen.A = (c5089 a b) := tc_cong a b (p19633 a b) (p17353 a b) rfl
theorem p19635 : (c5089 a b) * TCGen.eval a b TCGen.a = (c3384 a b) := tc_inv a b (p19634 a b)
theorem p19636 : (c1912 a b) * TCGen.eval a b TCGen.a = (c3521 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p19022 a b)) (p19018 a b)) (p18826 a b)) (p6039 a b)) (p5976 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p302 a b)) (p300 a b)) (p19593 a b)) (p19595 a b)) (p18928 a b)) (p2808 a b)) (p2990 a b)) (p18645 a b)) (p10136 a b)) (p19053 a b)) rfl
theorem p19637 : (c1912 a b) = (c3560 a b) := tc_col_i a b (p19636 a b) (p11508 a b) rfl
theorem p19638 : (c3560 a b) = (c1912 a b) := tc_sym (p19637 a b)
theorem p19639 : (c1912 a b) = (c3560 a b) := tc_sym (p19638 a b)
theorem p19640 : (c1912 a b) * TCGen.eval a b TCGen.a = (c3521 a b) := tc_cong a b (p19639 a b) (p11507 a b) rfl
theorem p19641 : (c3521 a b) * TCGen.eval a b TCGen.A = (c1912 a b) := tc_inv a b (p19640 a b)
theorem p19642 : (c1912 a b) = (c3560 a b) := tc_sym (p19638 a b)
theorem p19643 : (c1913 a b) = (c3559 a b) := tc_col a b (p19642 a b) (p5978 a b) (p11506 a b)
theorem p19644 : (c3559 a b) = (c1913 a b) := tc_sym (p19643 a b)
theorem p19645 : (c1913 a b) = (c3559 a b) := tc_sym (p19644 a b)
theorem p19646 : (c5206 a b) = (c3558 a b) := tc_col a b (p19645 a b) (p18812 a b) (p11504 a b)
theorem p19647 : (c3558 a b) = (c5206 a b) := tc_sym (p19646 a b)
theorem p19648 : (c5206 a b) = (c3558 a b) := tc_sym (p19647 a b)
theorem p19649 : (c3558 a b) = (c5206 a b) := tc_sym (p19648 a b)
theorem p19650 : (c3558 a b) * TCGen.eval a b TCGen.a = (c1913 a b) := tc_cong a b (p19649 a b) (p18813 a b) rfl
theorem p19651 : (c1913 a b) * TCGen.eval a b TCGen.A = (c3558 a b) := tc_inv a b (p19650 a b)
theorem p19652 : (c3558 a b) = (c5206 a b) := tc_sym (p19648 a b)
theorem p19653 : (c3558 a b) * TCGen.eval a b TCGen.b = (c5207 a b) := tc_cong a b (p19652 a b) (p18814 a b) rfl
theorem p19654 : (c5207 a b) * TCGen.eval a b TCGen.B = (c3558 a b) := tc_inv a b (p19653 a b)
theorem p19655 : (c647 a b) * TCGen.eval a b TCGen.a = (c5224 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p19022 a b)) (p19018 a b)) (p18826 a b)) (p305 a b)) (p307 a b)) (p956 a b)) (p7804 a b)) (p3237 a b)) (p3093 a b)) (p7791 a b)) (p3089 a b)) (p18752 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p18606 a b)) (p19116 a b)) (p19094 a b)) rfl
theorem p19656 : (c5224 a b) * TCGen.eval a b TCGen.A = (c647 a b) := tc_inv a b (p19655 a b)
theorem p19657 : (c3270 a b) * TCGen.eval a b TCGen.a = (c5248 a b) := rfl
theorem p19658 : (c5248 a b) * TCGen.eval a b TCGen.A = (c3270 a b) := tc_inv a b (p19657 a b)
theorem p19659 : (c5248 a b) * TCGen.eval a b TCGen.b = (c5249 a b) := rfl
theorem p19661 : (c5249 a b) * TCGen.eval a b TCGen.b = (c5250 a b) := rfl
theorem p19663 : (c5250 a b) * TCGen.eval a b TCGen.a = (c4601 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p19022 a b)) (p19018 a b)) (p2143 a b)) (p10619 a b)) (p10621 a b)) (p19657 a b)) (p19659 a b)) (p19661 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p302 a b)) (p19444 a b)) (p1684 a b)) (p19472 a b)) (p3207 a b)) (p15733 a b)) (p15731 a b)) rfl
theorem p19664 : (c4601 a b) * TCGen.eval a b TCGen.A = (c5250 a b) := tc_inv a b (p19663 a b)
theorem p19665 : (c4308 a b) * TCGen.eval a b TCGen.A = (c5251 a b) := rfl
theorem p19666 : (c5251 a b) * TCGen.eval a b TCGen.a = (c4308 a b) := tc_inv a b (p19665 a b)
theorem p19667 : (c5251 a b) * TCGen.eval a b TCGen.a = (c2167 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p19022 a b)) (p19018 a b)) (p19248 a b)) (p14267 a b)) (p14266 a b)) (p14601 a b)) (p14746 a b)) (p19665 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p19022 a b)) (p19063 a b)) (p1948 a b)) (p7054 a b)) (p7053 a b)) (p6766 a b)) (p8022 a b)) rfl
theorem p19668 : (c4308 a b) = (c2167 a b) := tc_col a b rfl (p19666 a b) (p19667 a b)
theorem p19669 : (c2167 a b) = (c4308 a b) := tc_sym (p19668 a b)
theorem p19670 : (c4308 a b) = (c2167 a b) := tc_sym (p19669 a b)
theorem p19671 : (c2167 a b) = (c4308 a b) := tc_sym (p19670 a b)
theorem p19672 : (c2154 a b) = (c4309 a b) := tc_col a b (p19671 a b) (p8021 a b) (p14748 a b)
theorem p19673 : (c4309 a b) = (c2154 a b) := tc_sym (p19672 a b)
theorem p19674 : (c2167 a b) = (c4308 a b) := tc_sym (p19670 a b)
theorem p19675 : (c2167 a b) * TCGen.eval a b TCGen.A = (c5251 a b) := tc_cong a b (p19674 a b) (p19665 a b) rfl
theorem p19676 : (c5251 a b) * TCGen.eval a b TCGen.a = (c2167 a b) := tc_inv a b (p19675 a b)
theorem p19677 : (c2167 a b) = (c4308 a b) := tc_sym (p19670 a b)
theorem p19678 : (c2168 a b) = (c4250 a b) := tc_col a b (p19677 a b) (p8024 a b) (p14747 a b)
theorem p19679 : (c4250 a b) = (c2168 a b) := tc_sym (p19678 a b)
theorem p19680 : (c2154 a b) = (c4309 a b) := tc_sym (p19673 a b)
theorem p19681 : (c3896 a b) = (c4310 a b) := tc_col a b (p19680 a b) (p12863 a b) (p14750 a b)
theorem p19682 : (c4310 a b) = (c3896 a b) := tc_sym (p19681 a b)
theorem p19683 : (c2168 a b) = (c4250 a b) := tc_sym (p19679 a b)
theorem p19684 : (c2168 a b) * TCGen.eval a b TCGen.a = (c4251 a b) := tc_cong a b (p19683 a b) (p14603 a b) rfl
theorem p19685 : (c4251 a b) * TCGen.eval a b TCGen.A = (c2168 a b) := tc_inv a b (p19684 a b)
theorem p19686 : (c2168 a b) = (c4250 a b) := tc_sym (p19679 a b)
theorem p19687 : (c2168 a b) * TCGen.eval a b TCGen.A = (c4168 a b) := tc_cong a b (p19686 a b) (p14602 a b) rfl
theorem p19688 : (c4168 a b) * TCGen.eval a b TCGen.a = (c2168 a b) := tc_inv a b (p19687 a b)
theorem p19689 : (c3896 a b) = (c4310 a b) := tc_sym (p19682 a b)
theorem p19690 : (c3896 a b) * TCGen.eval a b TCGen.b = (c4421 a b) := tc_cong a b (p19689 a b) (p15105 a b) rfl
theorem p19691 : (c4421 a b) * TCGen.eval a b TCGen.B = (c3896 a b) := tc_inv a b (p19690 a b)
theorem p19692 : (c3896 a b) = (c4310 a b) := tc_sym (p19682 a b)
theorem p19693 : (c3897 a b) = (c4178 a b) := tc_col a b (p19692 a b) (p12865 a b) (p19347 a b)
theorem p19694 : (c4178 a b) = (c3897 a b) := tc_sym (p19693 a b)
theorem p19695 : (c3897 a b) = (c4178 a b) := tc_sym (p19694 a b)
theorem p19696 : (c3898 a b) = (c4191 a b) := tc_col a b (p19695 a b) (p12867 a b) (p19343 a b)
theorem p19697 : (c4191 a b) = (c3898 a b) := tc_sym (p19696 a b)
theorem p19698 : (c3897 a b) = (c4178 a b) := tc_sym (p19694 a b)
theorem p19699 : (c3897 a b) * TCGen.eval a b TCGen.A = (c511 a b) := tc_cong a b (p19698 a b) (p14291 a b) rfl
theorem p19700 : (c511 a b) * TCGen.eval a b TCGen.a = (c3897 a b) := tc_inv a b (p19699 a b)
theorem p19701 : (c3897 a b) = (c4178 a b) := tc_sym (p19694 a b)
theorem p19702 : (c3897 a b) * TCGen.eval a b TCGen.B = (c4411 a b) := tc_cong a b (p19701 a b) (p19349 a b) rfl
theorem p19703 : (c4411 a b) * TCGen.eval a b TCGen.b = (c3897 a b) := tc_inv a b (p19702 a b)
theorem p19704 : (c3898 a b) = (c4191 a b) := tc_sym (p19697 a b)
theorem p19705 : (c3898 a b) * TCGen.eval a b TCGen.a = (c510 a b) := tc_cong a b (p19704 a b) (p14506 a b) rfl
theorem p19706 : (c510 a b) * TCGen.eval a b TCGen.A = (c3898 a b) := tc_inv a b (p19705 a b)
theorem p19707 : (c3898 a b) = (c4191 a b) := tc_sym (p19697 a b)
theorem p19708 : (c3899 a b) = (c4270 a b) := tc_col a b (p19707 a b) (p12869 a b) (p14658 a b)
theorem p19709 : (c4270 a b) = (c3899 a b) := tc_sym (p19708 a b)
theorem p19710 : (c3898 a b) = (c4191 a b) := tc_sym (p19697 a b)
theorem p19711 : (c3898 a b) * TCGen.eval a b TCGen.B = (c4292 a b) := tc_cong a b (p19710 a b) (p14707 a b) rfl
theorem p19712 : (c4292 a b) * TCGen.eval a b TCGen.b = (c3898 a b) := tc_inv a b (p19711 a b)
theorem p19713 : (c3899 a b) = (c4270 a b) := tc_sym (p19709 a b)
theorem p19714 : (c3847 a b) = (c4286 a b) := tc_col a b (p19713 a b) (p12871 a b) (p14693 a b)
theorem p19715 : (c4286 a b) = (c3847 a b) := tc_sym (p19714 a b)
theorem p19716 : (c3899 a b) = (c4270 a b) := tc_sym (p19709 a b)
theorem p19717 : (c3899 a b) * TCGen.eval a b TCGen.A = (c4268 a b) := tc_cong a b (p19716 a b) (p14656 a b) rfl
theorem p19718 : (c4268 a b) * TCGen.eval a b TCGen.a = (c3899 a b) := tc_inv a b (p19717 a b)
theorem p19719 : (c3899 a b) = (c4270 a b) := tc_sym (p19709 a b)
theorem p19720 : (c3899 a b) * TCGen.eval a b TCGen.b = (c4382 a b) := tc_cong a b (p19719 a b) (p14947 a b) rfl
theorem p19721 : (c4382 a b) * TCGen.eval a b TCGen.B = (c3899 a b) := tc_inv a b (p19720 a b)
theorem p19722 : (c3847 a b) = (c4286 a b) := tc_sym (p19715 a b)
theorem p19723 : (c3827 a b) = (c4287 a b) := tc_col a b (p19722 a b) (p12696 a b) (p14695 a b)
theorem p19724 : (c4287 a b) = (c3827 a b) := tc_sym (p19723 a b)
theorem p19725 : (c3827 a b) = (c4287 a b) := tc_sym (p19724 a b)
theorem p19726 : (c3827 a b) * TCGen.eval a b TCGen.A = (c4288 a b) := tc_cong a b (p19725 a b) (p14697 a b) rfl
theorem p19727 : (c4288 a b) * TCGen.eval a b TCGen.a = (c3827 a b) := tc_inv a b (p19726 a b)
theorem p19728 : (c4354 a b) * TCGen.eval a b TCGen.B = (c5252 a b) := rfl
theorem p19729 : (c5252 a b) * TCGen.eval a b TCGen.b = (c4354 a b) := tc_inv a b (p19728 a b)
theorem p19730 : (c5252 a b) * TCGen.eval a b TCGen.B = (c5253 a b) := rfl
theorem p19731 : (c5253 a b) * TCGen.eval a b TCGen.b = (c5252 a b) := tc_inv a b (p19730 a b)
theorem p19732 : (c5253 a b) * TCGen.eval a b TCGen.a = (c5254 a b) := rfl
theorem p19733 : (c5254 a b) * TCGen.eval a b TCGen.A = (c5253 a b) := tc_inv a b (p19732 a b)
theorem p19734 : (c5254 a b) * TCGen.eval a b TCGen.a = (c5255 a b) := rfl
theorem p19735 : (c5255 a b) * TCGen.eval a b TCGen.A = (c5254 a b) := tc_inv a b (p19734 a b)
theorem p19736 : (c5255 a b) * TCGen.eval a b TCGen.B = (c1729 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p19022 a b)) (p19018 a b)) (p19248 a b)) (p14839 a b)) (p14843 a b)) (p14879 a b)) (p19728 a b)) (p19730 a b)) (p19732 a b)) (p19734 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p18606 a b)) (p19447 a b)) (p1684 a b)) (p19472 a b)) (p18105 a b)) rfl
theorem p19737 : (c1729 a b) * TCGen.eval a b TCGen.b = (c5255 a b) := tc_inv a b (p19736 a b)
theorem p19738 : (c2640 a b) * TCGen.eval a b TCGen.a = (c5256 a b) := rfl
theorem p19739 : (c5256 a b) * TCGen.eval a b TCGen.A = (c2640 a b) := tc_inv a b (p19738 a b)
theorem p19740 : (c5256 a b) * TCGen.eval a b TCGen.B = (c5257 a b) := rfl
theorem p19741 : (c5257 a b) * TCGen.eval a b TCGen.b = (c5256 a b) := tc_inv a b (p19740 a b)
theorem p19742 : (c5257 a b) * TCGen.eval a b TCGen.a = (c5258 a b) := rfl
theorem p19743 : (c5258 a b) * TCGen.eval a b TCGen.A = (c5257 a b) := tc_inv a b (p19742 a b)
theorem p19744 : (c5258 a b) * TCGen.eval a b TCGen.b = (c5259 a b) := rfl
theorem p19745 : (c5259 a b) * TCGen.eval a b TCGen.B = (c5258 a b) := tc_inv a b (p19744 a b)
theorem p19746 : (c5259 a b) * TCGen.eval a b TCGen.a = (c4754 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p19022 a b)) (p19063 a b)) (p18251 a b)) (p2136 a b)) (p18268 a b)) (p18270 a b)) (p19738 a b)) (p19740 a b)) (p19742 a b)) (p19744 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p18606 a b)) (p19116 a b)) (p6186 a b)) (p5060 a b)) (p16334 a b)) rfl
theorem p19747 : (c4754 a b) * TCGen.eval a b TCGen.A = (c5259 a b) := tc_inv a b (p19746 a b)
theorem p19748 : (c4420 a b) * TCGen.eval a b TCGen.b = (c5260 a b) := rfl
theorem p19749 : (c5260 a b) * TCGen.eval a b TCGen.B = (c4420 a b) := tc_inv a b (p19748 a b)
theorem p19750 : (c5260 a b) * TCGen.eval a b TCGen.a = (c4624 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p19022 a b)) (p19063 a b)) (p1948 a b)) (p6766 a b)) (p12863 a b)) (p19690 a b)) (p15103 a b)) (p19748 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c121 a b)) (p302 a b)) (p18955 a b)) (p18928 a b)) (p2808 a b)) (p3030 a b)) (p15977 a b)) (p15991 a b)) rfl
theorem p19751 : (c4624 a b) * TCGen.eval a b TCGen.A = (c5260 a b) := tc_inv a b (p19750 a b)
theorem p19752 : (c1264 a b) * TCGen.eval a b TCGen.B = (c5261 a b) := rfl
theorem p19753 : (c5261 a b) * TCGen.eval a b TCGen.b = (c1264 a b) := tc_inv a b (p19752 a b)
theorem p19755 : (c3140 a b) * TCGen.eval a b TCGen.a = (c395 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c122 a b)) (p304 a b)) (p19022 a b)) (p19018 a b)) (p2143 a b)) (p18832 a b)) (p19411 a b)) (p10745 a b)) (p1141 a b)) (p3439 a b)) (p10255 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c122 a b)) (p305 a b)) (p1177 a b)) (p7805 a b)) (p957 a b)) (p1018 a b)) rfl
theorem p19756 : (c3140 a b) = (c411 a b) := tc_col_i a b (p19755 a b) (p1113 a b) rfl
theorem p19757 : (c411 a b) = (c3140 a b) := tc_sym (p19756 a b)
theorem p19758 : (c3140 a b) = (c411 a b) := tc_sym (p19757 a b)
theorem p19759 : (c411 a b) = (c3140 a b) := tc_sym (p19758 a b)
theorem p19760 : (c2495 a b) = (c1167 a b) := tc_col a b (p19759 a b) (p8172 a b) (p10256 a b)
theorem p19761 : (c1167 a b) = (c2495 a b) := tc_sym (p19760 a b)
theorem p19762 : (c2495 a b) = (c1167 a b) := tc_sym (p19761 a b)
theorem p19763 : (c411 a b) = (c3140 a b) := tc_sym (p19758 a b)

end BurnsideFiniteness.B24
